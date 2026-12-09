using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;
using Dalamud.Game.ClientState.Objects.Types;
using FFXIVClientStructs.FFXIV.Client.Graphics.Scene;
using FFXIVClientStructs.Havok.Animation.Rig;
using FFXIVClientStructs.Havok.Common.Base.Math.QsTransform;
using Skeleton = FFXIVClientStructs.FFXIV.Client.Graphics.Render.Skeleton;
using GameCharacter = FFXIVClientStructs.FFXIV.Client.Game.Character.Character;

namespace GrabbySlappy;

// The characters being touched: their springs, and writing them onto the bones every frame.
public sealed partial class Plugin {
    /// <summary>One character's springs and where its bones are in its skeleton.</summary>
    private sealed class Body {
        public nint Actor;
        public nint Skeleton;                      // hkaSkeleton*, to notice a redraw
        public int BoneCount;                      // (and its bone count: a new skeleton can be made where the old one was)
        public readonly Dictionary<string, int> Index = new();
        public readonly BoneSpring?[] Springs = new BoneSpring?[ZoneDef.All.Length];
        public readonly Dictionary<int, Written> Last = new();   // by bone index
        public readonly BoneSpring[][]?[] Links = new BoneSpring[][]?[ZoneDef.All.Length];  // chain parts: a spring per link
        // held: each of the part's bones as it was against its parent when taken (its own animation stops while held)
        public readonly Dictionary<int, hkQsTransformf>?[] PinLocal = new Dictionary<int, hkQsTransformf>?[ZoneDef.All.Length];
        public readonly float[] PinWeight = new float[ZoneDef.All.Length];   // 0..1: eased in when taken, out when let go
        public readonly Dictionary<int, int[]> Subtrees = new();  // a bone and everything under it (hands)
        public Matrix4x4[]? Pre, Delta, Post;      // (Post: the bones as drawn, last frame)            // bones as we left them / what Customize+ & co did to them after us
        public Matrix4x4[]? LocalDelta;            // the same in each bone's own space (against its parent): Customize+'s
                                                   // own per-bone change, whatever the pose - it carries down the chain
        public nint PreSkeleton;
        public hkQsTransformf[]? Drawn;            // (the bones exactly as drawn last frame - after Customize+ & co)
        public int KissPosedFrame = -10;           // (the last frame a kiss - or its crouch, a stance held after it - posed them)
    }

    /// <summary>What was written onto a bone last frame, and what was there before: when the game didn't pose the
    /// bone again since (a frozen pose), the old base is used, so the offset isn't added twice.</summary>
    private struct Written {
        public bool Valid;
        public hkQsTransformf Base, Result;
    }

    private readonly Dictionary<nint, Body> bodies = new();
    private readonly Stopwatch clock = Stopwatch.StartNew();
    private double lastStep;
    private readonly Random random = new();
    // the bounce slider's 100% is 1.5x the parts' own spring speeds (it used to be the 150% setting)
    private const float BounceScale = 1.5f;
    internal readonly HashSet<string> missingBones = new();

    /// <summary>The body's pose (the main skeleton: everything we touch is in it).</summary>
    private static unsafe hkaPose* Pose(nint actor, out Skeleton* skeleton) {
        skeleton = null;
        var draw = ((GameCharacter*)actor)->GameObject.DrawObject;
        if(draw == null || draw->Object.GetObjectType() != ObjectType.CharacterBase) return null;
        var characterBase = (CharacterBase*)draw;
        if(characterBase->GetModelType() != CharacterBase.ModelType.Human) return null;
        skeleton = characterBase->Skeleton;
        if(skeleton == null || skeleton->PartialSkeletons == null || skeleton->PartialSkeletonCount < 1) return null;
        var pose = skeleton->PartialSkeletons[0].GetHavokPose(0);
        if(pose == null || pose->Skeleton == null || pose->Skeleton->Bones.Length > 4096) return null;
        return pose;
    }

    /// <summary>A bone of the pose to change - null when the index isn't one of its bones. (The game's own call doesn't
    /// check: an index from a skeleton that's since been swapped for a smaller one - a pair redrawn by a mod sync, made
    /// again where the old one was - wrote past the pose, into the game's animation data, and the game crashed later.)</summary>
    private static unsafe hkQsTransformf* BoneAt(hkaPose* pose, int index, hkaPose.PropagateOrNot propagate) {
        if(pose == null || index < 0 || pose->Skeleton == null) return null;
        if(index >= pose->ModelPose.Length || index >= pose->LocalPose.Length || index >= pose->Skeleton->Bones.Length) return null;
        return pose->AccessBoneModelSpace(index, propagate);
    }

    private static unsafe int BoneIndex(Body body, hkaPose* pose, string name) {
        if(body.Skeleton != (nint)pose->Skeleton || body.BoneCount != pose->Skeleton->Bones.Length) {
            body.Skeleton = (nint)pose->Skeleton;
            body.BoneCount = pose->Skeleton->Bones.Length;
            body.Index.Clear();
            body.Last.Clear();
            body.Subtrees.Clear();
        }
        if(body.Index.TryGetValue(name, out var index)) return index;
        index = -1;
        var bones = pose->Skeleton->Bones;
        for(var i = 0; i < bones.Length; i++)
            if(string.Equals(bones[i].Name.String, name, StringComparison.Ordinal)) { index = i; break; }
        body.Index[name] = index;
        return index;
    }

    private Body BodyFor(nint actor) {
        if(!bodies.TryGetValue(actor, out var body)) bodies[actor] = body = new Body { Actor = actor };
        return body;
    }

    private BoneSpring SpringFor(Body body, int zone) =>
        ZoneDef.All[zone].Kind is ZoneKind.Skin or ZoneKind.Hand ? new BoneSpring(DefFor(zone))      // (a hand resting on the skin pulls nothing: a spring that goes nowhere)
            : body.Springs[zone] ??= new BoneSpring(DefFor(zone));

    /// <summary>The part as set up now: the Rue belly and thigh jiggle bone options swap in their soft bones.</summary>
    private ZoneDef DefFor(int zone) {
        var def = ZoneDef.All[zone];
        if(def.Kind == ZoneKind.Belly && config.RueBelly) return ZoneDef.RueBelly;
        if(def.Kind == ZoneKind.Thighs && config.ThighJiggleBones)
            return def.Bone.EndsWith("_l", StringComparison.Ordinal) ? ZoneDef.SoftThighs[0] : ZoneDef.SoftThighs[1];
        return def;
    }

    /// <summary>Every frame, after the game has posed everyone: move the springs on and put them on the bones.</summary>
    private unsafe void StepAndApply() {
        var now = clock.Elapsed.TotalSeconds;
        var dt = (float)Math.Clamp(now - lastStep, 0, 0.05);
        lastStep = now;
        lastDt = dt;
        if(bodies.Count == 0) return;
        var alive = new HashSet<nint>();
        foreach(var obj in Objects) alive.Add(obj.Address);
        List<nint>? gone = null;
        foreach(var (actor, body) in bodies) {
            var any = false;
            foreach(var spring in body.Springs) if(spring != null) { any = true; break; }
            if(!alive.Contains(actor) || (!any && Array.IndexOf(deltaActors, actor) < 0)) { (gone ??= new()).Add(actor); continue; }
            if(!any) continue;   // (kept: Customize+ is measured on it - nothing to move)
            var pose = Pose(actor, out _);
            if(pose == null || pose->ModelInSync == 0) continue;
            for(var z = 0; z < body.Springs.Length; z++) {
                if(body.Springs[z] is not { } spring) continue;
                if(dt > 0) {
                    if(spring.Zone.Chains != null && AnyHandOn(actor, z) != null) {
                        // a hand holds it: it goes where it's pulled, smoothly - no bounce (the hand would shake with it)
                        var ease = 1 - MathF.Exp(-dt * 12);
                        spring.Turn += (spring.TurnTarget - spring.Turn) * ease;
                        spring.Offset += (spring.OffsetTarget - spring.Offset) * ease;
                        spring.Spin = spring.Velocity = Vector3.Zero;
                    } else spring.Step(dt, config.Bounce * BounceScale);
                }
                // ears, tail: their bones are in the other skeletons (face, tail...)
                if(spring.Zone.Kind is ZoneKind.Ears or ZoneKind.Tail) {
                    if(!BendLooseChain(actor, spring, dt)) body.Springs[z] = null;
                    continue;
                }
                if(spring.Zone.Chains != null) {
                    if(!ApplyChain(body, pose, z, spring, dt)) { body.Springs[z] = null; body.Links[z] = null; }
                    continue;
                }
                var index = BoneIndex(body, pose, spring.Zone.Bone);
                if(index < 0) {
                    // say so once: this body's skeleton doesn't have that bone
                    if(missingBones.Add(spring.Zone.Bone)) Log.Warning($"{spring.Zone.Bone} isn't in the skeleton of {actor:X} - nothing to move.");
                    body.Springs[z] = null;
                    continue;
                }
                if(!spring.Held && spring.Resting && body.PinWeight[z] <= 0) { body.Springs[z] = null; body.PinLocal[z] = null; continue; }
                var bone = BoneAt(pose, index, hkaPose.PropagateOrNot.DontPropagate);
                if(bone == null) continue;
                // where it and the bones it carries start: as animated - held, as they were when taken (see Pin)
                var pinBones = new List<int> { index };
                foreach(var name in spring.Zone.Carry) { var ci = BoneIndex(body, pose, name); if(ci >= 0 && !pinBones.Contains(ci)) pinBones.Add(ci); }
                pinBones.Sort();
                var animated = new Dictionary<int, hkQsTransformf>();
                foreach(var b in pinBones) { var pb = BoneAt(pose, b, hkaPose.PropagateOrNot.DontPropagate); if(pb != null) animated[b] = StartOf(body, b, *pb); }
                var parentsOf = pose->Skeleton->ParentIndices;
                var poseAddr = (nint)pose;
                var parentCount = parentsOf.Length;
                var starts = Pin(pinBones, animated, b => b >= 0 && b < parentCount ? parentsOf[b] : -1, p => BodyStart(body, (hkaPose*)poseAddr, p),
                    spring.Held, dt, ref body.PinLocal[z], ref body.PinWeight[z]);
                var start = starts[index];
                var turn = spring.Rotation;
                var grow = 1 + spring.Bulge;
                var pivot = ToVector(start.Translation);
                var result = Moved(start, pivot, pivot + spring.Offset, turn, grow);
                *bone = result;
                body.Last[index] = new Written { Valid = true, Base = animated[index], Result = result };
                // the bones hanging off it go along, turning round the same point
                foreach(var name in spring.Zone.Carry) {
                    var childIndex = BoneIndex(body, pose, name);
                    if(childIndex < 0) continue;   // not every skeleton has every soft bone
                    var child = BoneAt(pose, childIndex, hkaPose.PropagateOrNot.DontPropagate);
                    if(child == null) continue;
                    var childAnimated = StartOf(body, childIndex, *child);
                    var childStart = starts.TryGetValue(childIndex, out var pinnedChild) ? pinnedChild : childAnimated;
                    var childResult = Moved(childStart, pivot, pivot + spring.Offset, turn, grow);
                    *child = childResult;
                    body.Last[childIndex] = new Written { Valid = true, Base = childAnimated, Result = childResult };
                }
            }
        }
        if(gone != null) foreach(var actor in gone) bodies.Remove(actor);
    }

    /// <summary>
    /// A chain (the penis): each link has its own spring chasing its share of the part's bend - the links further out
    /// are slower, so the tip trails the base like a snake. Then the chain is posed from the base out: each link turns
    /// with everything before it, plus its own bend. False once it has all settled.
    /// </summary>
    private unsafe bool ApplyChain(Body body, hkaPose* pose, int zone, BoneSpring driver, float dt) {
        var chains = driver.Zone.Chains!;
        var links = body.Links[zone] ??= Array.ConvertAll(chains, chain => {
            var springs = new BoneSpring[chain.Length];
            for(var i = 0; i < chain.Length; i++) {
                var along = chain.Length > 1 ? (float)i / (chain.Length - 1) : 0;
                springs[i] = new BoneSpring(driver.Zone with { Frequency = driver.Zone.Frequency * (1.15f - 0.6f * along), Damping = 0.16f });
            }
            return springs;
        });
        // never past its limits (a slap's swing included); hitting one takes the speed out of that way
        // (ears, tail: as far as the part's own angle, any way)
        if(driver.Zone.Kind != ZoneKind.Penis) {
            var most = driver.Zone.MaxAngle * MathF.PI / 180;
            var angle = driver.Turn.Length();
            if(angle > most) { driver.Turn *= most / angle; driver.Spin *= 0.3f; }
        }
        else if(GrabRules.ClampBend(ref driver.Turn, driver.BendDir, driver.BendUp)) driver.Spin *= 0.3f;
        var moving = !driver.Resting || driver.Held;
        // held in a hand: the shaft up to the hand follows the hand, the rest wiggles on past it
        var grip = AnyHandOn(body.Actor, zone);
        var gripBend = Vector3.Zero;   // the bend (axis * angle) the part up to the hand needs
        var gripLinks = 0f;            // how far along (in links) the hand is
        var chain0Length = chains[0].Length;
        string[]? gripChain = null;
        if(grip != null && Root(body.Actor, out var rootAt, out var rootTurn, out var rootScale)) {
            moving = true;
            // the chain that shows (erect if the skeleton has it)
            var chain0 = Array.Find(chains, c => TryStart(body, pose, c[0], out _) && TryStart(body, pose, c[^1], out _)) ?? chains[0];
            if(TryStart(body, pose, chain0[0], out var baseAt) && TryStart(body, pose, chain0[^1], out var tipAt)) {
                var length = Vector3.Distance(baseAt, tipAt);
                var dir = SafeNormal(tipAt - baseAt, Vector3.UnitZ);
                var bend = Vector3.Transform(grip.BendWorld, Quaternion.Inverse(rootTurn)) / rootScale;
                // (measured from at least a third of the way out: near the base a small pull would swing it wildly)
                var restPoint = dir * length * MathF.Max(grip.GripT, 0.35f);
                var turn = FromTo(restPoint, restPoint + bend);
                var angle = 2 * MathF.Acos(Math.Clamp(turn.W, -1, 1));
                var axisPart = new Vector3(turn.X, turn.Y, turn.Z);
                gripBend = axisPart.LengthSquared() > 1e-12f ? Vector3.Normalize(axisPart) * angle : Vector3.Zero;
                var up = SafeNormal(Vector3.Transform(grip.UpWorld, Quaternion.Inverse(rootTurn)), Vector3.UnitY);
                GrabRules.ClampBend(ref gripBend, dir, up);
                gripBend *= SmoothStep(grip.Weight);
                gripLinks = grip.GripT * chain0.Length;
                chain0Length = chain0.Length;
                gripChain = chain0;
                // the shaft's own scale where the hand is (Customize+ and the like), times the body's
                var gripBone = BoneIndex(body, pose, chain0[Math.Clamp((int)(grip.GripT * chain0.Length), 0, chain0.Length - 1)]);
                var boneScale = 1f;
                if(gripBone >= 0) {
                    var gb = BoneAt(pose, gripBone, hkaPose.PropagateOrNot.DontPropagate);
                    if(gb != null) boneScale = (gb->Scale.X + gb->Scale.Y + gb->Scale.Z) / 3;
                }
                grip.ShaftScale = Math.Clamp(boneScale, 0.2f, 5f) * rootScale.Y;
                grip.RestDirWorld = Vector3.Normalize(Vector3.Transform(dir, rootTurn));
            }
        }
        // (ears, tail: only the first chain this skeleton has - the others are other races' bones, or a second chain
        // that would turn the same ear twice)
        var onlyChain = -1;
        if(driver.Zone.Kind != ZoneKind.Penis)
            for(var c = 0; c < chains.Length && onlyChain < 0; c++) if(BoneIndex(body, pose, chains[c][0]) >= 0) onlyChain = c;
        // held: the chain's own animation stops (each link as it was against the one before when taken)
        var chainBones = new List<int>();
        var chainAnimated = new Dictionary<int, hkQsTransformf>();
        foreach(var names0 in chains)
            foreach(var name in names0) {
                var ci = BoneIndex(body, pose, name);
                if(ci < 0 || chainAnimated.ContainsKey(ci)) continue;
                var cb = BoneAt(pose, ci, hkaPose.PropagateOrNot.DontPropagate);
                if(cb == null) continue;
                chainBones.Add(ci);
                chainAnimated[ci] = StartOf(body, ci, *cb);
            }
        chainBones.Sort();
        var chainParents = pose->Skeleton->ParentIndices;
        var poseAddr = (nint)pose;
        var chainParentCount = chainParents.Length;
        var chainStarts = Pin(chainBones, chainAnimated, b => b >= 0 && b < chainParentCount ? chainParents[b] : -1, p => BodyStart(body, (hkaPose*)poseAddr, p),
            driver.Held, dt, ref body.PinLocal[zone], ref body.PinWeight[zone]);
        if(body.PinWeight[zone] > 0) moving = true;
        for(var c = 0; c < chains.Length; c++) {
            if(onlyChain >= 0 && c != onlyChain) continue;
            var names = chains[c];
            var springs = links[c];
            var share = 1f / names.Length;
            {
                // the shaft moves by its own springs (pulled by the drag); the hand follows it. In a hand: up to the hand
                // it's held still (no wobble there), past it the rest still wobbles
                var heldLinks = grip != null && c == 0 ? Math.Clamp((int)MathF.Ceiling(grip.GripT * names.Length), 0, names.Length) : 0;
                for(var i = 0; i < springs.Length; i++) {
                    var link = springs[i];
                    link.TurnTarget = driver.Turn * share;
                    if(i < heldLinks) { link.Turn = link.TurnTarget; link.Spin = Vector3.Zero; }
                    else if(dt > 0) link.Step(dt, config.Bounce * BounceScale);
                    if(!link.Resting) moving = true;
                }
            }
            var turnBefore = Quaternion.Identity;
            Vector3 startBefore = default, placedBefore = default;
            var placedAll = new List<Vector3>();
            for(var i = 0; i < names.Length; i++) {
                var index = BoneIndex(body, pose, names[i]);
                if(index < 0) break;   // this skeleton's chain is shorter (or missing)
                var bone = BoneAt(pose, index, hkaPose.PropagateOrNot.DontPropagate);
                if(bone == null) break;
                var animatedStart = StartOf(body, index, *bone);
                var start = chainStarts.TryGetValue(index, out var pinnedStart) ? pinnedStart : animatedStart;
                var startAt = ToVector(start.Translation);
                var placed = i == 0 ? startAt : placedBefore + Vector3.Transform(startAt - startBefore, turnBefore);
                var turn = Quaternion.Normalize(turnBefore * springs[i].Rotation);
                var result = start;
                result.Translation.X = placed.X; result.Translation.Y = placed.Y; result.Translation.Z = placed.Z;
                var rotation = Quaternion.Normalize(turn * new Quaternion(start.Rotation.X, start.Rotation.Y, start.Rotation.Z, start.Rotation.W));
                result.Rotation.X = rotation.X; result.Rotation.Y = rotation.Y;
                result.Rotation.Z = rotation.Z; result.Rotation.W = rotation.W;
                *bone = result;
                body.Last[index] = new Written { Valid = true, Base = animatedStart, Result = result };
                turnBefore = turn;
                startBefore = startAt;
                placedBefore = placed;
                placedAll.Add(placed);
            }
            // (the grip point comes from the drawn pose - see GripFromPose - so the hand follows the shaft as shown)
        }
        if(grip != null) grip.LastBend = gripBend;
        return moving;
    }

    // ---------------------------------------------------------------- held parts keep still

    /// <summary>
    /// Held: a part's bones stop following their own animation (a tail swaying, a jiggle in the idle) - each stays as it
    /// was against its parent when taken, so it still moves with the body, just not on its own. Eased in when taken and
    /// back out when let go. <paramref name="bones"/>: parents before children; <paramref name="animated"/>: each as the
    /// game posed it; <paramref name="outside"/>: a bone outside the part as posed (its parent). Returns where each starts.
    /// </summary>
    private static Dictionary<int, hkQsTransformf> Pin(List<int> bones, Dictionary<int, hkQsTransformf> animated, Func<int, int> parentOf,
        Func<int, hkQsTransformf?> outside, bool held, float dt, ref Dictionary<int, hkQsTransformf>? locals, ref float weight) {
        weight = Math.Clamp(weight + (held ? dt * 10 : -dt * 3.5f), 0, 1);
        if(held && locals == null) {
            locals = new Dictionary<int, hkQsTransformf>();
            foreach(var b in bones) {
                if(!animated.TryGetValue(b, out var self)) continue;
                var p = parentOf(b);
                hkQsTransformf? parent = animated.TryGetValue(p, out var inside) ? inside : outside(p);
                if(parent is { } pt) locals[b] = LocalOf(pt, self);
            }
        }
        if(!held && weight <= 0) locals = null;
        if(locals == null || weight <= 0) return animated;
        var w = weight * weight * (3 - 2 * weight);
        var result = new Dictionary<int, hkQsTransformf>(animated);
        var pinned = new Dictionary<int, hkQsTransformf>();
        foreach(var b in bones) {
            if(!animated.TryGetValue(b, out var self) || !locals.TryGetValue(b, out var local)) continue;
            var p = parentOf(b);
            hkQsTransformf? parent = pinned.TryGetValue(p, out var inside) ? inside : outside(p);
            if(parent is not { } pt) continue;
            var full = ComposeWith(pt, local);
            pinned[b] = full;
            result[b] = Blend(self, full, w);
        }
        return result;
    }

    /// <summary>A bone of the body's skeleton as the game posed it (null: none).</summary>
    private static unsafe hkQsTransformf? BodyStart(Body body, hkaPose* pose, int index) {
        if(index < 0) return null;
        var bone = BoneAt(pose, index, hkaPose.PropagateOrNot.DontPropagate);
        return bone == null ? null : StartOf(body, index, *bone);
    }

    private static Quaternion TurnOf(in hkQsTransformf t) => new(t.Rotation.X, t.Rotation.Y, t.Rotation.Z, t.Rotation.W);

    /// <summary>A bone against its parent (both model space).</summary>
    private static hkQsTransformf LocalOf(hkQsTransformf parent, hkQsTransformf child) {
        var undo = Quaternion.Inverse(TurnOf(parent));
        var ps = Vector3.Max(ToVector(parent.Scale), new Vector3(1e-4f));
        var at = Vector3.Transform(ToVector(child.Translation) - ToVector(parent.Translation), undo) / ps;
        var turn = Quaternion.Normalize(undo * TurnOf(child));
        var scale = ToVector(child.Scale) / ps;
        var result = child;
        result.Translation.X = at.X; result.Translation.Y = at.Y; result.Translation.Z = at.Z;
        result.Rotation.X = turn.X; result.Rotation.Y = turn.Y; result.Rotation.Z = turn.Z; result.Rotation.W = turn.W;
        result.Scale.X = scale.X; result.Scale.Y = scale.Y; result.Scale.Z = scale.Z;
        return result;
    }

    /// <summary>A bone put back on its parent (model space) from how it was against it.</summary>
    private static hkQsTransformf ComposeWith(hkQsTransformf parent, hkQsTransformf local) {
        var pt = TurnOf(parent);
        var ps = ToVector(parent.Scale);
        var at = ToVector(parent.Translation) + Vector3.Transform(ToVector(local.Translation) * ps, pt);
        var turn = Quaternion.Normalize(pt * TurnOf(local));
        var scale = ps * ToVector(local.Scale);
        var result = local;
        result.Translation.X = at.X; result.Translation.Y = at.Y; result.Translation.Z = at.Z;
        result.Rotation.X = turn.X; result.Rotation.Y = turn.Y; result.Rotation.Z = turn.Z; result.Rotation.W = turn.W;
        result.Scale.X = scale.X; result.Scale.Y = scale.Y; result.Scale.Z = scale.Z;
        return result;
    }

    /// <summary>A bone's position as the game posed it (before our changes this frame).</summary>
    private static unsafe bool TryStart(Body body, hkaPose* pose, string name, out Vector3 at) {
        at = default;
        var index = BoneIndex(body, pose, name);
        if(index < 0) return false;
        var bone = BoneAt(pose, index, hkaPose.PropagateOrNot.DontPropagate);
        if(bone == null) return false;
        at = ToVector(StartOf(body, index, *bone).Translation);
        return true;
    }

    /// <summary>Where to start from: the bone as the game posed it - or, if the game didn't pose it again since our
    /// last change (a frozen pose), what it was before that change, so the offset isn't added twice.</summary>
    private static hkQsTransformf StartOf(Body body, int index, hkQsTransformf current) {
        if(body.Last.TryGetValue(index, out var last) && last.Valid) {
            if(Same(current, last.Result)) { frozenStartsNow++; return last.Base; }
            // (near, not exactly: a bone the game didn't animate again is worked out again from its parent - the same to a
            // hair, not to the bit)
            if(Near(current, last.Result)) { frozenAfterOthersNow++; return last.Base; }
            // (not posed again by the game since, but changed after us - Customize+ & co: still last frame's bone, as it
            // was drawn. Taken as a new pose from the game, our change went on twice every other frame - the fingers
            // (posed on top of what they're given) shook)
            var drawn = body.Drawn;
            if(drawn != null && index < drawn.Length && Near(current, drawn[index])) { frozenAfterOthersNow++; return last.Base; }
        }
        return current;
    }

    private static Vector3 ToVector(in FFXIVClientStructs.Havok.Common.Base.Math.Vector.hkVector4f v) => new(v.X, v.Y, v.Z);

    /// <summary>A bone turned by <paramref name="turn"/> and grown by <paramref name="grow"/> round
    /// <paramref name="pivot"/>, which itself moves to <paramref name="movedPivot"/>.</summary>
    private static hkQsTransformf Moved(hkQsTransformf start, Vector3 pivot, Vector3 movedPivot, Quaternion turn, float grow) {
        var result = start;
        var at = movedPivot + Vector3.Transform((ToVector(start.Translation) - pivot) * grow, turn);
        result.Translation.X = at.X; result.Translation.Y = at.Y; result.Translation.Z = at.Z;
        var rotation = Quaternion.Normalize(turn * new Quaternion(start.Rotation.X, start.Rotation.Y, start.Rotation.Z, start.Rotation.W));
        result.Rotation.X = rotation.X; result.Rotation.Y = rotation.Y;
        result.Rotation.Z = rotation.Z; result.Rotation.W = rotation.W;
        result.Scale.X *= grow; result.Scale.Y *= grow; result.Scale.Z *= grow;
        return result;
    }

    private static bool Near(in hkQsTransformf a, in hkQsTransformf b) {
        const float at = 2e-4f, size = 1e-4f;
        if(MathF.Abs(a.Translation.X - b.Translation.X) > at || MathF.Abs(a.Translation.Y - b.Translation.Y) > at ||
           MathF.Abs(a.Translation.Z - b.Translation.Z) > at) return false;
        if(MathF.Abs(a.Scale.X - b.Scale.X) > size || MathF.Abs(a.Scale.Y - b.Scale.Y) > size || MathF.Abs(a.Scale.Z - b.Scale.Z) > size) return false;
        var dot = a.Rotation.X * b.Rotation.X + a.Rotation.Y * b.Rotation.Y + a.Rotation.Z * b.Rotation.Z + a.Rotation.W * b.Rotation.W;
        return MathF.Abs(dot) > 1 - 2e-6f;
    }

    private static bool Same(in hkQsTransformf a, in hkQsTransformf b) =>
        a.Translation.X == b.Translation.X && a.Translation.Y == b.Translation.Y && a.Translation.Z == b.Translation.Z &&
        a.Rotation.X == b.Rotation.X && a.Rotation.Y == b.Rotation.Y && a.Rotation.Z == b.Rotation.Z && a.Rotation.W == b.Rotation.W &&
        a.Scale.X == b.Scale.X && a.Scale.Y == b.Scale.Y && a.Scale.Z == b.Scale.Z;

    /// <summary>The character's root (model space to world): position, turn and scale.</summary>
    private static unsafe bool Root(nint actor, out Vector3 position, out Quaternion rotation, out Vector3 scale) {
        position = default; rotation = Quaternion.Identity; scale = Vector3.One;
        if(Pose(actor, out var skeleton) == null || skeleton == null) return false;
        var transform = skeleton->Transform;
        position = (Vector3)transform.Position;
        rotation = transform.Rotation;
        scale = (Vector3)transform.Scale;
        return float.IsFinite(position.X) && float.IsFinite(rotation.W) && scale.Y > 0.01f;
    }

    /// <summary>A bone's model-space transform, only read (nothing in the skeleton is touched or synced).</summary>
    private static unsafe bool PeekModel(hkaPose* pose, int index, out hkQsTransformf t) {
        t = default;
        if(pose == null || index < 0 || index >= pose->ModelPose.Length) return false;
        t = pose->ModelPose[index];
        return float.IsFinite(t.Translation.X);
    }

    /// <summary>A bone's position in model space, as posed now.</summary>
    private static unsafe bool ModelPoint(nint actor, Body body, string name, out Vector3 position) {
        position = default;
        var pose = Pose(actor, out _);
        if(pose == null) return false;
        var index = BoneIndex(body, pose, name);
        if(index < 0) return false;
        // only looked at - never "synced": asked from the UI (the circles, every frame while the key's held), a sync
        // there changed how Customize+ turned the arms afterwards (the hands moved while the key was held)
        if(!PeekModel(pose, index, out var bone)) return false;
        var t = bone.Translation;
        position = new Vector3(t.X, t.Y, t.Z);
        return float.IsFinite(position.X) && float.IsFinite(position.Y) && float.IsFinite(position.Z);
    }

    /// <summary>Lalafell are left out (they look like children) - as they're drawn: a Lalafell made another race with
    /// Glamourer / Mare is drawn as that race (allowed); anyone made a Lalafell that way is drawn as one (left out).</summary>
    /// <summary>You're drawn as a Lalafell: no grabbing, slapping, hand holding or leashing anyone - the phone and a
    /// leash on a minion only.</summary>
    /// private static bool SelfLalafell => Objects.LocalPlayer is { } me && DrawnLalafell(me.Address);
    private static bool SelfLalafell => false;

    private static unsafe bool Allowed(IGameObject obj) {
        if(obj is not ICharacter) return false;
        return !DrawnLalafell(obj.Address);
    }

    /// <summary>Drawn as a Lalafell: by the body it's drawn with (its skeleton's race - 1101 / 1201 / NPCs' 1104 / 1204 -
    /// or the drawn body's own settings); not drawn yet: by the character's settings.</summary>
    private static unsafe bool DrawnLalafell(nint actor) {
    ///    var character = (GameCharacter*)actor;
    ///    var draw = character->GameObject.DrawObject;
    ///    if(draw != null && draw->Object.GetObjectType() == FFXIVClientStructs.FFXIV.Client.Graphics.Scene.ObjectType.CharacterBase) {
    ///        var characterBase = (FFXIVClientStructs.FFXIV.Client.Graphics.Scene.CharacterBase*)draw;
    ///        if(characterBase->GetModelType() == FFXIVClientStructs.FFXIV.Client.Graphics.Scene.CharacterBase.ModelType.Human) {
    ///            var human = (FFXIVClientStructs.FFXIV.Client.Graphics.Scene.Human*)characterBase;
    ///            var code = human->RaceSexId;
    ///            if(code >= 101 && code <= 1899) return code / 100 is 11 or 12;
    ///            return human->Customize.Race == 3;
            return false;
    ///        }
    ///    }
        return character->DrawData.CustomizeData.Race == 3;
    }
}
