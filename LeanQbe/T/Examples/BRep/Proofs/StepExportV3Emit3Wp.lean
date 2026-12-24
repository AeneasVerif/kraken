/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3CoreWp
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Emit1Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs — Tiers 8–10 Faces, Shells, Solids & ABSR (`StepExportV3Emit3Wp.lean`)

Verifies functions `29`–`32` of `BRep/Src/StepExportV3.lean` (`<= std3`, `0 sorry`, `#assert_std3`):
* `brep_stepv3_emit_face_surf_wp` (`29`): Tier 8a (`AXIS2_PLACEMENT_3D` + all 5 analytic surfaces)
* `brep_stepv3_emit_face_one_wp` (`30`): Tier 8b (surface + `ADVANCED_FACE`)
* `brep_stepv3_emit_faces_shells_wp` (`31`): Tiers 8–9 (faces + `CLOSED_SHELL` + AIC 514 `WR5`
  void `ORIENTED_CLOSED_SHELL('',*,#c,.F.)`)
* `brep_stepv3_emit_solids_absr_wp` (`32`): Tier 10 (`MANIFOLD_SOLID_BREP` / `BREP_WITH_VOIDS`,
  multi-solid `ADVANCED_BREP_SHAPE_REPRESENTATION`, `SHAPE_DEFINITION_REPRESENTATION`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Call Combinators, Face/Shell/Solid `BitVec 64` IDs & Chunk Identities -/

public theorem stepV3_wp_call_emit_face_surf {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aFi aBuf aCap aPos : Arg Val i64} {descPtr fiBv buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_face_surf" brepStepV3EmitFaceSurfSpec)
    (hValid : StepV3SceneValid sc) (hFi : fiBv.toNat < sc.faces.length)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hFiEq : aFi.val = fiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3FaceSurfBytes sc fiBv.toNat) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_face_surf" (aDesc, aFi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3FaceSurfBytes sc fiBv.toNat) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitFaceSurfSpec, vals]
  rw [hDesc, hFiEq, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hFi, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_face_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aFi aBuf aCap aPos : Arg Val i64} {descPtr fiBv buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_face_one" brepStepV3EmitFaceOneSpec)
    (hValid : StepV3SceneValid sc) (hFi : fiBv.toNat < sc.faces.length)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hFiEq : aFi.val = fiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3FaceOneBytes sc fiBv.toNat) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_face_one" (aDesc, aFi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3FaceOneBytes sc fiBv.toNat) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitFaceOneSpec, vals]
  rw [hDesc, hFiEq, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hFi, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_faces_shells {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aBuf aCap aPos : Arg Val i64} {descPtr buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_faces_shells" brepStepV3EmitFacesShellsSpec)
    (hValid : StepV3SceneValid sc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hBuf : aBuf.val = buf := by rfl)
    (hCap : aCap.val = cap := by rfl) (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3FacesShellsBytes sc) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_faces_shells" (aDesc, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3FacesShellsBytes sc) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitFacesShellsSpec, vals]
  rw [hDesc, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_solids_absr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aBuf aCap aPos : Arg Val i64} {descPtr buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_solids_absr" brepStepV3EmitSolidsAbsrSpec)
    (hValid : StepV3SceneValid sc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hBuf : aBuf.val = buf := by rfl)
    (hCap : aCap.val = cap := by rfl) (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3SolidsAbsrBytes sc) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_solids_absr" (aDesc, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3SolidsAbsrBytes sc) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitSolidsAbsrSpec, vals]
  rw [hDesc, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hm, fun _ _ h' => h'⟩

private theorem stepV3_bv64_faceBlock {nv nc np2 npc ne nh nl : Nat} {fi : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hfi : fi.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + fi * (6 : BitVec 64)).toNat =
      stepV3FaceBase nv nc np2 npc ne nh nl + 6 * fi.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hF := stepV3_bv64_faceBase hnv hnc hnp2 hnpc hne hnh hnl
  have h6 : (fi * (6 : BitVec 64)).toNat = fi.toNat * 6 :=
    stepV3_bv64_mul_const_toNat (c := 6) (by omega) (by decide)
  rw [stepV3_bv64_add_toNat (by
      rw [hF, h6]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hF, h6]; omega

private theorem stepV3_bv64_faceOff {nv nc np2 npc ne nh nl offN : Nat} {fi off : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hfi : fi.toNat ≤ stepV3MaxCount)
    (hoff : off.toNat = offN) (hoff5 : offN ≤ 5) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + fi * (6 : BitVec 64) + off).toNat =
      stepV3FaceBase nv nc np2 npc ne nh nl + 6 * fi.toNat + offN := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hB := stepV3_bv64_faceBlock hnv hnc hnp2 hnpc hne hnh hnl hfi
  rw [stepV3_bv64_add_toNat (by
      rw [hB, hoff]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hB, hoff]

private theorem stepV3_bv64_faceAf {nv nc np2 npc ne nh nl : Nat} {fi : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hfi : fi.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + fi * (6 : BitVec 64) + (4 : BitVec 64) +
      (1 : BitVec 64)).toNat =
      stepV3FaceBase nv nc np2 npc ne nh nl + 6 * fi.toNat + 5 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hS := stepV3_bv64_faceOff (off := (4 : BitVec 64)) (offN := 4)
    hnv hnc hnp2 hnpc hne hnh hnl hfi rfl (by decide)
  rw [stepV3_bv64_add_toNat (by
      rw [hS, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hS, show (1 : BitVec 64).toNat = 1 from rfl]

private theorem stepV3_face_base_fit3 {nv nc np2 npc ne nh nl : Nat} {fi : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hfi : fi.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + fi * (6 : BitVec 64)).toNat + 3 < 2 ^ 64 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  rw [stepV3_bv64_faceBlock hnv hnc hnp2 hnpc hne hnh hnl hfi]
  unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
    stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega

private theorem stepV3_bv64_fb_idseq {nv nc np2 npc ne nh ls : Nat} {k : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hls32 : ls < 2 ^ 32) (hRng : ls + k.toNat < stepV3MaxCount + 1) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 ls) + k) * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepV3FbId nv nc np2 npc ne nh ls + 2 * k.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hL := stepV3_bv64_loopBase hnv hnc hnp2 hnpc hne hnh
  have hLz := stepV3_bv32_zext64_toNat ls hls32
  have hAdd : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ls) + k).toNat = ls + k.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [hLz]; omega), hLz]
  have h2 : ((BitVec.zeroExtend 64 (BitVec.ofNat 32 ls) + k) * (2 : BitVec 64)).toNat =
      (ls + k.toNat) * 2 := by
    rw [BitVec.toNat_mul, hAdd, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hA : ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 ls) + k) * (2 : BitVec 64)).toNat =
      stepV3LoopBase nv nc np2 npc ne nh + (ls + k.toNat) * 2 := by
    rw [stepV3_bv64_add_toNat (by
      rw [hL, h2]
      unfold stepV3LoopBase stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega), hL, h2]
  unfold stepV3FbId
  rw [stepV3_bv64_add_toNat (by
      rw [hA, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold stepV3LoopBase stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega), hA, show (1 : BitVec 64).toNat = 1 from rfl]; omega

private theorem stepV3_bv64_af_idseq {nv nc np2 npc ne nh nl fs : Nat} {k : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hfs32 : fs < 2 ^ 32) (hRng : fs + k.toNat < stepV3MaxCount + 1) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 fs) + k) * (6 : BitVec 64) + (5 : BitVec 64)).toNat =
      stepV3FaceAfId nv nc np2 npc ne nh nl fs + 6 * k.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hF := stepV3_bv64_faceBase hnv hnc hnp2 hnpc hne hnh hnl
  have hFz := stepV3_bv32_zext64_toNat fs hfs32
  have hAdd : (BitVec.zeroExtend 64 (BitVec.ofNat 32 fs) + k).toNat = fs + k.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [hFz]; omega), hFz]
  have h6 : ((BitVec.zeroExtend 64 (BitVec.ofNat 32 fs) + k) * (6 : BitVec 64)).toNat =
      (fs + k.toNat) * 6 := by
    rw [BitVec.toNat_mul, hAdd, show (6 : BitVec 64).toNat = 6 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hA : ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 fs) + k) * (6 : BitVec 64)).toNat =
      stepV3FaceBase nv nc np2 npc ne nh nl + (fs + k.toNat) * 6 := by
    rw [stepV3_bv64_add_toNat (by
      rw [hF, h6]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega), hF, h6]
  unfold stepV3FaceAfId stepV3FaceSubId
  rw [stepV3_bv64_add_toNat (by
      rw [hA, show (5 : BitVec 64).toNat = 5 from rfl]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hA, show (5 : BitVec 64).toNat = 5 from rfl]; omega

private theorem stepV3_bv64_csId {nv nc np2 npc ne nh nl nf : Nat} {sh : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) (hsh : sh.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      sh * (2 : BitVec 64)).toNat =
      stepV3CsId nv nc np2 npc ne nh nl nf sh.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hSh := stepV3_bv64_shellBase hnv hnc hnp2 hnpc hne hnh hnl hnf
  have h2 : (sh * (2 : BitVec 64)).toNat = sh.toNat * 2 :=
    stepV3_bv64_mul_const_toNat (c := 2) (by omega) (by decide)
  unfold stepV3CsId
  rw [stepV3_bv64_add_toNat (by
      rw [hSh, h2]
      unfold stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hSh, h2]; omega

private theorem stepV3_bv64_ocsId {nv nc np2 npc ne nh nl nf : Nat} {sh : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) (hsh : sh.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      sh * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepV3OcsId nv nc np2 npc ne nh nl nf sh.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hC := stepV3_bv64_csId hnv hnc hnp2 hnpc hne hnh hnl hnf hsh
  unfold stepV3OcsId
  rw [stepV3_bv64_add_toNat (by
      rw [hC, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold stepV3CsId stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hC, show (1 : BitVec 64).toNat = 1 from rfl]
  unfold stepV3CsId; rfl

private theorem stepV3_bv64_ocs_idseq {nv nc np2 npc ne nh nl nf ss : Nat} {v : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount)
    (hss32 : ss < 2 ^ 32) (hRng : ss + 1 + v.toNat < stepV3MaxCount + 1) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v) * (2 : BitVec 64) +
      (1 : BitVec 64)).toNat =
      stepV3OcsId nv nc np2 npc ne nh nl nf (ss + 1) + 2 * v.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hSz := stepV3_bv32_zext64_toNat ss hss32
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64)).toNat = ss + 1 := by
    rw [stepV3_bv64_add_toNat (by rw [hSz, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
      hSz, show (1 : BitVec 64).toNat = 1 from rfl]
  have hAdd : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v).toNat =
      ss + 1 + v.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [h1]; omega), h1]
  have h := stepV3_bv64_ocsId
    (sh := BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v)
    hnv hnc hnp2 hnpc hne hnh hnl hnf (by omega)
  rw [h, hAdd]; unfold stepV3OcsId; omega

private theorem stepV3_bv64_solidId {nv nc np2 npc ne nh nl nf nsh : Nat} {sol : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) (hnsh : nsh ≤ stepV3MaxCount)
    (hsol : sol.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      BitVec.ofNat 64 nsh * (2 : BitVec 64) + sol).toNat =
      stepV3SolidId nv nc np2 npc ne nh nl nf nsh sol.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hS := stepV3_bv64_solidBase hnv hnc hnp2 hnpc hne hnh hnl hnf hnsh
  unfold stepV3SolidId
  rw [stepV3_bv64_add_toNat (by
      rw [hS]
      unfold stepV3SolidBase stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase
        stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega), hS]

private theorem stepV3_bv64_absrId {nv nc np2 npc ne nh nl nf nsh nsol : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) (hnsh : nsh ≤ stepV3MaxCount)
    (hnsol : nsol ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      BitVec.ofNat 64 nsh * (2 : BitVec 64) + BitVec.ofNat 64 nsol).toNat =
      stepV3AbsrId nv nc np2 npc ne nh nl nf nsh nsol := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hN : (BitVec.ofNat 64 nsol).toNat = nsol := stepV3_bv64_ofNat_toNat (by omega)
  have h := stepV3_bv64_solidId (sol := BitVec.ofNat 64 nsol)
    hnv hnc hnp2 hnpc hne hnh hnl hnf hnsh (by omega)
  unfold stepV3SolidId at h; unfold stepV3AbsrId; simpa [hN] using h

private theorem stepV3_bv64_sdrId {nv nc np2 npc ne nh nl nf nsh nsol : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) (hnsh : nsh ≤ stepV3MaxCount)
    (hnsol : nsol ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      BitVec.ofNat 64 nsh * (2 : BitVec 64) + BitVec.ofNat 64 nsol + (1 : BitVec 64)).toNat =
      stepV3SdrId nv nc np2 npc ne nh nl nf nsh nsol := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hA := stepV3_bv64_absrId hnv hnc hnp2 hnpc hne hnh hnl hnf hnsh hnsol
  unfold stepV3SdrId
  rw [stepV3_bv64_add_toNat (by
      rw [hA, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold stepV3AbsrId stepV3SolidBase stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase
        stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hA, show (1 : BitVec 64).toNat = 1 from rfl]

private theorem stepV3_zext_ne_c3 {x : Nat} {c : BitVec 64}
    (hx : x < 2 ^ 32) (h : ¬ BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = c) : x ≠ c.toNat :=
  fun heq => h ((stepV3_zext_eq_iff hx).mpr heq)

private theorem stepV3_c_plane (tl : List UInt8) :
    stepV3ChunkBytesLE (0x2728454E414C503D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x0000000000005F66 : BitVec 64).toNat (2 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=PLANE('f_" ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_cyl (tl : List UInt8) :
    stepV3ChunkBytesLE (0x52444E494C59433D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5255535F4C414349 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F66272845434146 : BitVec 64).toNat (8 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=CYLINDRICAL_SURFACE('f_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_sph (tl : List UInt8) :
    stepV3ChunkBytesLE (0x434952454850533D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x41465255535F4C41 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x00005F6627284543 : BitVec 64).toNat (6 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=SPHERICAL_SURFACE('f_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_cone (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4C4143494E4F433D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x454341465255535F : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x000000005F662728 : BitVec 64).toNat (4 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=CONICAL_SURFACE('f_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_torus (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4144494F524F543D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4341465255535F4C : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000005F66272845 : BitVec 64).toNat (5 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=TOROIDAL_SURFACE('f_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_af (tl : List UInt8) :
    stepV3ChunkBytesLE (0x45434E415644413D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2728454341465F44 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x00000000005F6661 : BitVec 64).toNat (3 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=ADVANCED_FACE('af_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_qcp :
    stepV3ChunkBytesLE (0x0000000000282C27 : BitVec 64).toNat (3 : BitVec 64).toNat =
    stepV3AsciiBytes "',(" := by decide

private theorem stepV3_c_pc :
    stepV3ChunkBytesLE (0x0000000000002C29 : BitVec 64).toNat (2 : BitVec 64).toNat =
    stepV3AsciiBytes ")," := by decide

private theorem stepV3_c_cs (tl : List UInt8) :
    stepV3ChunkBytesLE (0x5F4445534F4C433D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x7327284C4C454853 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000005F74656568 : BitVec 64).toNat (5 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_ocs (tl : List UInt8) :
    stepV3ChunkBytesLE (0x45544E4549524F3D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4445534F4C435F44 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x27284C4C4548535F : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x000000002C2A2C27 : BitVec 64).toNat (4 : BitVec 64).toNat ++ tl))) =
    stepV3AsciiBytes "=ORIENTED_CLOSED_SHELL('',*," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_f_end :
    stepV3ChunkBytesLE (0x000A3B292E462E2C : BitVec 64).toNat (7 : BitVec 64).toNat =
    stepV3AsciiBytes ",.F.);\n" := by decide

private theorem stepV3_c_msb (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4C4F46494E414D3D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F44494C4F535F44 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x6F73272850455242 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x000000005F64696C : BitVec 64).toNat (4 : BitVec 64).toNat ++ tl))) =
    stepV3AsciiBytes "=MANIFOLD_SOLID_BREP('solid_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_bwv (tl : List UInt8) :
    stepV3ChunkBytesLE (0x49575F504552423D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5344494F565F4854 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F64696C6F732728 : BitVec 64).toNat (8 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=BREP_WITH_VOIDS('solid_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_absr_hdr :
    stepV3ChunkBytesLE (0x45434E415644413D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x535F504552425F44 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5045525F45504148 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5441544E45534552 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x65726227284E4F49 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x00373123282C2770 : BitVec 64).toNat (7 : BitVec 64).toNat)))) =
    stepV3AsciiBytes "=ADVANCED_BREP_SHAPE_REPRESENTATION('brep',(#17" := by decide

private theorem stepV3_c_absr_tail :
    stepV3ChunkBytesLE (0x0A3B293331232C29 : BitVec 64).toNat (8 : BitVec 64).toNat =
    stepV3AsciiBytes "),#13);\n" := by decide

private theorem stepV3_c_sdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x445F45504148533D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4F4954494E494645 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5345525045525F4E : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4E4F495441544E45 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x000000002C382328 : BitVec 64).toNat (4 : BitVec 64).toNat ++ tl)))) =
    stepV3AsciiBytes "=SHAPE_DEFINITION_REPRESENTATION(#8," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

/-! ## 2. Function `29`: `brep_stepv3_emit_face_surf_wp` -/

/-- 29. `brep_stepv3_emit_face_surf_wp` (Tier 8a: `AXIS2_PLACEMENT_3D` + all 5 surfaces). -/
public theorem brep_stepv3_emit_face_surf_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hU64Fix : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hAx2 : Γ.Has "brep_stepv3_emit_ax2" brepStepV3EmitAx2Spec) :
    ∀ xs m Q X, brepStepV3EmitFaceSurfSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_face_surf.body xs m Q X := by
  dsimp [brep_stepv3_emit_face_surf]
  rintro ⟨descPtr, fiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hFi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepV3Scene_freeze hm
  have hCnts := hValid.1.1.1
  have hFlMax := hCnts.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNp2Max := hCnts.2.2.2.2.2.1
  have hNpcMax := hCnts.2.2.2.2.2.2.1; have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have hNhMax := hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hNlMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNfMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfiMax := stepV3_le_max_of_lt hFi hNfMax
  have hFb := stepV3_bv64_faceBlock hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hfiMax
  have hFax2 := stepV3_bv64_faceOff (off := (3 : BitVec 64)) (offN := 3)
    hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hfiMax rfl (by decide)
  have hFsurf := stepV3_bv64_faceOff (off := (4 : BitVec 64)) (offN := 4)
    hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hfiMax rfl (by decide)
  have hFit3 := stepV3_face_base_fit3 hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hfiMax
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, fP, _, _,
    _, lnv, _, lnc, _, _, _, lnp2, _, lnpc, _, lne, _, lnh, _, lnl, lfP, _, _, _, _, _, lfl,
    _, _, _, _, _, _, _, _, hFaF, _, _⟩
  rcases hmSc.2 with ⟨_, _, _, _, _, _, _, _, fP', _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lfP', hfNz, _, _, _, _⟩
  have hFP : fP' = fP := Option.some.inj (lfP'.symm.trans lfP); subst fP'
  have hFa := hFaF hfNz
  have hFc := hFa.2 fiBv.toNat hFi; rw [← stepV3_bv64_mul_eq fP fiBv 128] at hFc
  rcases hFc with ⟨_, _, hSk32, _, _, _, hRmaj64, hRmin64,
    _, _, lSk, _, _, _, hFrAt, lRmaj, lRmin⟩
  let fc := sc.faces[fiBv.toNat]'hFi
  clear hCnts hValid lfP' hfNz hFaF hFa hm
  dsimp only [Func.wp, brep_stepv3_emit_face_surf_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lne)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnh)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfP)
    fsteps_nogrp
    ftactic =>
      clear lfl lnv lnc lnp2 lnpc lne lnh lnl lfP
      apply stepV3_wp_call_emit_ax2_fr hAx2 hFlMax hFit3 hFrAt hmF; intro p1 m1 h1
      clear hmF hFrAt hFit3
      sym =>
        fsteps_nogrp
        ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen h1 lSk)
        fsteps_nogrp
        ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h1 lRmaj)
        fsteps_nogrp
        ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h1 lRmin)
        fsteps_nogrp
        ftactic =>
          clear lSk lRmaj lRmin
          apply stepV3_wp_call_put_ref hRef h1; intro p2 m2 h2
          clear h1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hEq1 : (sc.faces[fiBv.toNat]'hFi).surfKind = stepV3SurfPlane :=
                  (stepV3_zext_eq_iff hSk32 (c := 1#64)).mp (by assumption)
                apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                apply hQ p8 m8; refine stepV3Scene_thaw hmSc ?_
                dsimp only [Arg.val] at h8; rw [hFb, hFax2, hFsurf] at h8
                unfold stepV3FaceSurfBytes; rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi]
                dsimp only; rw [ite_eq_left hEq1]
                simpa only [List.append_assoc, stepV3_c_plane, stepV3_c_qc, stepV3_c_end1] using h8
            · ftactic =>
                have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfPlane :=
                  stepV3_zext_ne_c3 (c := 1#64) hSk32 (by assumption)
                have hEq2 : (sc.faces[fiBv.toNat]'hFi).surfKind = stepV3SurfCylinder :=
                  (stepV3_zext_eq_iff hSk32 (c := 2#64)).mp (by assumption)
                apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
                apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h8; intro p9 m9 h9
                apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                apply hQ p10 m10; refine stepV3Scene_thaw hmSc ?_
                dsimp only [Arg.val] at h10
                rw [hFb, hFax2, hFsurf, stepV3_bv64_ofNat_toNat hRmaj64] at h10
                unfold stepV3FaceSurfBytes; rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi]
                dsimp only; rw [ite_eq_right hNe1, ite_eq_left hEq2]
                simpa only [List.append_assoc, stepV3_c_cyl, stepV3_c_qc, stepV3_chunk_comma,
                  stepV3_c_end1] using h10
            · ftactic =>
                have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfPlane :=
                  stepV3_zext_ne_c3 (c := 1#64) hSk32 (by assumption)
                have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfCylinder :=
                  stepV3_zext_ne_c3 (c := 2#64) hSk32 (by assumption)
                have hEq3 : (sc.faces[fiBv.toNat]'hFi).surfKind = stepV3SurfSphere :=
                  (stepV3_zext_eq_iff hSk32 (c := 3#64)).mp (by assumption)
                apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
                apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h8; intro p9 m9 h9
                apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                apply hQ p10 m10; refine stepV3Scene_thaw hmSc ?_
                dsimp only [Arg.val] at h10
                rw [hFb, hFax2, hFsurf, stepV3_bv64_ofNat_toNat hRmaj64] at h10
                unfold stepV3FaceSurfBytes; rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi]
                dsimp only; rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_left hEq3]
                simpa only [List.append_assoc, stepV3_c_sph, stepV3_c_qc, stepV3_chunk_comma,
                  stepV3_c_end1] using h10
            · ftactic =>
                have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfPlane :=
                  stepV3_zext_ne_c3 (c := 1#64) hSk32 (by assumption)
                have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfCylinder :=
                  stepV3_zext_ne_c3 (c := 2#64) hSk32 (by assumption)
                have hNe3 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfSphere :=
                  stepV3_zext_ne_c3 (c := 3#64) hSk32 (by assumption)
                have hEq4 : (sc.faces[fiBv.toNat]'hFi).surfKind = stepV3SurfCone :=
                  (stepV3_zext_eq_iff hSk32 (c := 4#64)).mp (by assumption)
                apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
                apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h8; intro p9 m9 h9
                apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h10; intro p11 m11 h11
                apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
                apply hQ p12 m12; refine stepV3Scene_thaw hmSc ?_
                dsimp only [Arg.val] at h12
                rw [hFb, hFax2, hFsurf, stepV3_bv64_ofNat_toNat hRmaj64,
                  stepV3_bv64_ofNat_toNat hRmin64] at h12
                unfold stepV3FaceSurfBytes; rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi]
                dsimp only
                rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3, ite_eq_left hEq4]
                simpa only [List.append_assoc, stepV3_c_cone, stepV3_c_qc, stepV3_chunk_comma,
                  stepV3_c_end1] using h12
            · ftactic =>
                have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfPlane :=
                  stepV3_zext_ne_c3 (c := 1#64) hSk32 (by assumption)
                have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfCylinder :=
                  stepV3_zext_ne_c3 (c := 2#64) hSk32 (by assumption)
                have hNe3 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfSphere :=
                  stepV3_zext_ne_c3 (c := 3#64) hSk32 (by assumption)
                have hNe4 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ stepV3SurfCone :=
                  stepV3_zext_ne_c3 (c := 4#64) hSk32 (by assumption)
                apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
                apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h8; intro p9 m9 h9
                apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h10; intro p11 m11 h11
                apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
                apply hQ p12 m12; refine stepV3Scene_thaw hmSc ?_
                dsimp only [Arg.val] at h12
                rw [hFb, hFax2, hFsurf, stepV3_bv64_ofNat_toNat hRmaj64,
                  stepV3_bv64_ofNat_toNat hRmin64] at h12
                unfold stepV3FaceSurfBytes; rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi]
                dsimp only
                rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3, ite_eq_right hNe4]
                simpa only [List.append_assoc, stepV3_c_torus, stepV3_c_qc, stepV3_chunk_comma,
                  stepV3_c_end1] using h12

/-! ## 3. Function `30`: `brep_stepv3_emit_face_one_wp` -/

/-- 30. `brep_stepv3_emit_face_one_wp` (Tier 8b: surface + `ADVANCED_FACE`). -/
public theorem brep_stepv3_emit_face_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hBool : Γ.Has "brep_stepv3_put_bool" brepStepV3PutBoolSpec)
    (hSurf : Γ.Has "brep_stepv3_emit_face_surf" brepStepV3EmitFaceSurfSpec) :
    ∀ xs m Q X, brepStepV3EmitFaceOneSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_face_one.body xs m Q X := by
  dsimp [brep_stepv3_emit_face_one]
  rintro ⟨descPtr, fiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hFi, hm, hQ⟩
  have hCnts := hValid.1.1.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNp2Max := hCnts.2.2.2.2.2.1
  have hNpcMax := hCnts.2.2.2.2.2.2.1; have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have hNhMax := hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hNlMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNfMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLRng : (sc.faces[fiBv.toNat]'hFi).loopStart +
      (sc.faces[fiBv.toNat]'hFi).loopCnt ≤ sc.loops.length :=
    (hValid.1.2.1 fiBv.toNat hFi).2.2.2.2.1
  have hfiMax := stepV3_le_max_of_lt hFi hNfMax
  have hFsurf := stepV3_bv64_faceOff (off := (4 : BitVec 64)) (offN := 4)
    hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hfiMax rfl (by decide)
  have hFaf := stepV3_bv64_faceAf hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hfiMax
  dsimp only [Func.wp, brep_stepv3_emit_face_one_body]
  apply stepV3_wp_call_emit_face_surf hSurf hValid hFi hm; intro p0 m0 h0
  obtain ⟨mSc, hmSc, h0F⟩ := stepV3Scene_freeze h0
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, fP, _, _,
    _, lnv, _, lnc, _, _, _, lnp2, _, lnpc, _, lne, _, lnh, _, lnl, lfP, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hFaF, _, _⟩
  rcases hmSc.2 with ⟨_, _, _, _, _, _, _, _, fP', _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lfP', hfNz, _, _, _, _⟩
  have hFP : fP' = fP := Option.some.inj (lfP'.symm.trans lfP); subst fP'
  have hFa := hFaF hfNz
  have hFc := hFa.2 fiBv.toNat hFi; rw [← stepV3_bv64_mul_eq fP fiBv 128] at hFc
  rcases hFc with ⟨_, _, _, hOri32, hLs32, hLc32, _, _, _, _, _, lOri, lLs, lLc, _, _, _⟩
  let fc := sc.faces[fiBv.toNat]'hFi
  clear hCnts hValid hm h0 lfP' hfNz hFaF hFa hfiMax
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lne)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lnh)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lnl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h0F lfP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen h0F lLs)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen h0F lLc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen h0F lOri)
    fsteps_nogrp
    ftactic =>
      clear lnv lnc lnp2 lnpc lne lnh lnl lfP lLs lLc lOri
      apply stepV3_wp_call_put_ref hRef h0F; intro p1 m1 h1
      apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
      apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
      apply stepV3_wp_call_put_u64 hU64 h3; intro p4 m4 h4
      apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
      let em0 := emitted ++ stepV3FaceSurfBytes sc fiBv.toNat ++
        stepV3RefBytes (stepV3FaceBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length + 6 * fiBv.toNat + 5) ++
        stepV3AsciiBytes "=ADVANCED_FACE('af_" ++ stepV3DecNatBytes fiBv.toNat ++
        stepV3AsciiBytes "',("
      have h5' : (StepV3BufState bufPtr capBv.toNat p5 em0 ⋆ (Eq mSc ⋆ R)) m5 := by
        dsimp only [Arg.val] at h5; rw [hFaf] at h5
        simpa only [em0, List.append_assoc, stepV3_c_af, stepV3_c_qcp] using h5
      clear h0F h1 h2 h3 h4 h5 hFaf
      let fLp : Nat → List UInt8 := fun k =>
        (if k = 0 then [] else stepV3AsciiBytes ",") ++
        stepV3RefBytes (stepV3FbId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length fc.loopStart + 2 * k)
      floop_inv
        (inv := fun (posK, k, ()) mK => k.toNat ≤ fc.loopCnt ∧
          (StepV3BufState bufPtr capBv.toNat posK
            (em0 ++ stepV3RangeBytes k.toNat fLp) ⋆ (Eq mSc ⋆ R)) mK)
        (μ := fun (_, k, ()) => fc.loopCnt - k.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        change (StepV3BufState bufPtr capBv.toNat _ (em0 ++ []) ⋆ _) _
        rw [List.append_nil]; exact h5'
      · rename_i mK ihK hkLe hmK
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt := stepV3_bv_lt_zext hLc32 (by assumption)
              apply stepV3_wp_put_opt_comma hChunk hmK; intro posJ mJ hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                  have hId := stepV3_bv64_fb_idseq hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax
                    hLs32 (Nat.lt_of_lt_of_le (stepV3_add_lt_of_le hLRng hkLt)
                      (Nat.le_trans hNlMax (Nat.le_succ _)))
                  have hR' : (StepV3BufState bufPtr capBv.toNat pR
                      (em0 ++ stepV3RangeBytes (k.toNat + 1) fLp) ⋆ (Eq mSc ⋆ R)) mR := by
                    dsimp only [Arg.val] at hR; rw [hId] at hR
                    rw [← stepV3_range_append_step]; dsimp only [fLp]
                    simpa only [List.append_assoc] using hR
                  clear hJ hR hmK
                  have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hLc32) hkLt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change fc.loopCnt - (k + 1).toNat < fc.loopCnt - k.toNat
                        rw [hk1]; exact stepV3_meas_step hkLt
                    · ftactic =>
                        refine ⟨by rw [hk1]; exact hkLt, ?_⟩; rw [hk1]; exact hR'
          · ftactic =>
              have hkEnd := stepV3_bv_eq_zext hLc32 hkLe (by assumption)
              rw [hkEnd] at hmK; clear hkLe hkEnd ihK h5' hLs32 hLc32 hLRng
              apply stepV3_wp_call_put_chunk hChunk hmK; intro p6 m6 h6
              apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
              apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
              apply stepV3_wp_call_put_bool hBool h8; intro p9 m9 h9
              apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
              apply hQ p10 m10; refine stepV3Scene_thaw hmSc ?_
              dsimp only [Arg.val] at h10
              rw [hFsurf, stepV3_bv32_zext64_toNat _ hOri32] at h10
              unfold stepV3FaceOneBytes
              rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi]
              dsimp only [em0, stepV3FaceSurfBytes, stepV3IdSeqBytes, fLp] at h10 ⊢
              rw [stepV3GetD_eq_getElem sc.faces fiBv.toNat hFi] at h10
              simpa only [List.append_assoc, stepV3_c_pc, stepV3_chunk_comma, stepV3_c_end1]
                using h10

/-! ## 4. Function `31`: `brep_stepv3_emit_faces_shells_wp` -/

/-- 31. `brep_stepv3_emit_faces_shells_wp` (Tiers 8..9: faces & shells + AIC 514 `WR5`). -/
public theorem brep_stepv3_emit_faces_shells_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hFaceOne : Γ.Has "brep_stepv3_emit_face_one" brepStepV3EmitFaceOneSpec) :
    ∀ xs m Q X, brepStepV3EmitFacesShellsSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_faces_shells.body xs m Q X := by
  dsimp [brep_stepv3_emit_faces_shells]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  have hCnts := hValid.1.1.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNp2Max := hCnts.2.2.2.2.2.1
  have hNpcMax := hCnts.2.2.2.2.2.2.1; have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have hNhMax := hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hNlMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNfMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNshMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnf64 := stepV3_lt64_of_le_max hNfMax
  have hnsh64 := stepV3_lt64_of_le_max hNshMax
  have hShValid := hValid.1.2.2.1
  let fF : Nat → List UInt8 := fun f => stepV3FaceOneBytes sc f
  let fSh : Nat → List UInt8 := fun sh => stepV3ShellOneBytes sc sh
  obtain ⟨mSc0, hmSc0, hmF0⟩ := stepV3Scene_freeze hm
  have lnf0 : loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) := by
    rcases hmSc0.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lnf, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _⟩
    exact stepV3_load_from_frozen hmF0 lnf
  clear hmSc0 hmF0 hCnts
  dsimp only [Func.wp, brep_stepv3_emit_faces_shells_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnf0
    fsteps_nogrp
    ftactic =>
      clear lnf0
      floop_inv
        (inv := fun (pos, f, ()) ml => f.toNat ≤ sc.faces.length ∧
          (StepV3BufState bufPtr capBv.toNat pos (emitted ++ stepV3RangeBytes f.toNat fF) ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R) ml)
        (μ := fun (_, f, ()) => sc.faces.length - f.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        have h0 : stepV3RangeBytes (0 : BitVec 64).toNat fF = [] := rfl
        rw [h0, List.append_nil]; exact hm
      · rename_i ml ihF hfLe hmF
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hfLt := stepV3_bv_lt_ofNat (by assumption) hnf64
              apply stepV3_wp_call_emit_face_one hFaceOne hValid hfLt hmF; intro p1 m1 h1
              have h1' : (StepV3BufState bufPtr capBv.toNat p1
                  (emitted ++ stepV3RangeBytes (f.toNat + 1) fF) ⋆
                  StepV3SceneLiveAt descPtr sc ⋆ R) m1 := by
                rw [← stepV3_range_append_step]; exact h1
              clear hmF h1
              have hf1 := stepV3_bv64_succ_lt hnf64 hfLt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : p1 = stepV3Ovf := by assumption
                    subst hOvf
                    have hA := stepV3BufState_ovf_range hfLt h1'
                    have hB := stepV3_buf_ovf_append_mid (xs := stepV3RangeBytes sc.shells.length
                      fSh) hA
                    dsimp only [fF, fSh] at hB; unfold stepV3FacesShellsBytes
                    rw [← show stepV3Ovf = (18446744073709551615 : BitVec 64) from rfl]
                    simpa only [List.append_assoc] using hB
                · ftactic =>
                    change sc.faces.length - (f + 1).toNat < sc.faces.length - f.toNat
                    rw [hf1]; exact stepV3_meas_step hfLt
                · ftactic =>
                    refine ⟨by rw [hf1]; exact hfLt, ?_⟩; rw [hf1]; exact h1'
          · ftactic =>
              have hfEnd := stepV3_bv_eq_of_not_lt hfLe (by assumption) hnf64
              rw [hfEnd] at hmF; clear hfLe hfEnd ihF hValid hm
              obtain ⟨mSc, hmSc, hFF⟩ := stepV3Scene_freeze hmF
              rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, shP, _,
                _, lnv, _, lnc, _, _, _, lnp2, _, lnpc, _, lne, _, lnh, _, lnl, _, _, lshP, lnsh,
                _, _, _, _, _, _, _, _, _, _, _, _, hShaF, _⟩
              rcases hmSc.2 with ⟨_, _, _, _, _, _, _, _, _, shP', _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lshP', hshNz, _, _⟩
              have hShP : shP' = shP := Option.some.inj (lshP'.symm.trans lshP); subst shP'
              have hSha := hShaF hshNz
              clear hmF lshP' hshNz hShaF
              let emF := emitted ++ stepV3RangeBytes sc.faces.length fF
              sym =>
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnv)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnc)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnp2)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnpc)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lne)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnh)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnl)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lshP)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hFF lnsh)
                fsteps_nogrp
                ftactic =>
                  clear lnv lnc lnp2 lnpc lne lnh lnl lshP lnsh
                  floop_inv
                    (inv := fun (pos, sh, ()) ml2 => sh.toNat ≤ sc.shells.length ∧
                      (StepV3BufState bufPtr capBv.toNat pos
                        (emF ++ stepV3RangeBytes sh.toNat fSh) ⋆ (Eq mSc ⋆ R)) ml2)
                    (μ := fun (_, sh, ()) => sc.shells.length - sh.toNat)
                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                    change (StepV3BufState bufPtr capBv.toNat _ (emF ++ []) ⋆ _) _
                    rw [List.append_nil]; exact hFF
                  · rename_i ml2 ihSh hshLe hmSh
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hshLt := stepV3_bv_lt_ofNat (by assumption) hnsh64
                          have hS := hSha.2 sh.toNat hshLt
                          rw [← stepV3_bv64_mul_eq shP sh 32] at hS
                          rcases hS with ⟨_, _, hIv32, hFs32, hFc32, _, _, lIv, lFs, lFc⟩
                          have hFRng : (sc.shells[sh.toNat]'hshLt).faceStart +
                              (sc.shells[sh.toNat]'hshLt).faceCnt ≤ sc.faces.length :=
                            (hShValid sh.toNat hshLt).2.2.2.2.2.1
                          let s := sc.shells[sh.toNat]'hshLt
                          have hshMax := stepV3_le_max_of_lt hshLt hNshMax
                          have hCsId := stepV3_bv64_csId hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax
                            hNlMax hNfMax hshMax
                          have hOcsId := stepV3_bv64_ocsId hNvMax hNcMax hNp2Max hNpcMax hNeMax
                            hNhMax hNlMax hNfMax hshMax
                          sym =>
                            ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmSh lFs)
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmSh lFc)
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmSh lIv)
                            fsteps_nogrp
                            ftactic =>
                              clear lFs lFc lIv hshMax
                              apply stepV3_wp_call_put_ref hRef hmSh; intro p1 m1 h1
                              apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                              apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                              apply stepV3_wp_call_put_u64 hU64 h3; intro p4 m4 h4
                              apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
                              let emS0 := emF ++ stepV3RangeBytes sh.toNat fSh ++
                                stepV3RefBytes (stepV3CsId sc.verts.length sc.ctrlPts.length
                                  sc.pcurvePts.length sc.pcurves.length sc.edges.length
                                  sc.hes.length sc.loops.length sc.faces.length sh.toNat) ++
                                stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++
                                stepV3DecNatBytes sh.toNat ++ stepV3AsciiBytes "',("
                              have h5' : (StepV3BufState bufPtr capBv.toNat p5 emS0 ⋆
                                  (Eq mSc ⋆ R)) m5 := by
                                dsimp only [Arg.val] at h5; rw [hCsId] at h5
                                simpa only [emS0, List.append_assoc, stepV3_c_cs, stepV3_c_qcp]
                                  using h5
                              clear hmSh h1 h2 h3 h4 h5
                              let fAf : Nat → List UInt8 := fun k =>
                                (if k = 0 then [] else stepV3AsciiBytes ",") ++
                                stepV3RefBytes (stepV3FaceAfId sc.verts.length sc.ctrlPts.length
                                  sc.pcurvePts.length sc.pcurves.length sc.edges.length
                                  sc.hes.length sc.loops.length s.faceStart + 6 * k)
                              floop_inv
                                (inv := fun (posK, k, ()) mK => k.toNat ≤ s.faceCnt ∧
                                  (StepV3BufState bufPtr capBv.toNat posK
                                    (emS0 ++ stepV3RangeBytes k.toNat fAf) ⋆ (Eq mSc ⋆ R)) mK)
                                (μ := fun (_, k, ()) => s.faceCnt - k.toNat)
                              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                change (StepV3BufState bufPtr capBv.toNat _ (emS0 ++ []) ⋆ _) _
                                rw [List.append_nil]; exact h5'
                              · rename_i mK ihK hkLe hmK
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hkLt := stepV3_bv_lt_zext hFc32 (by assumption)
                                      apply stepV3_wp_put_opt_comma hChunk hmK; intro posJ mJ hJ
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                                          have hId := stepV3_bv64_af_idseq hNvMax hNcMax hNp2Max
                                            hNpcMax hNeMax hNhMax hNlMax hFs32
                                            (Nat.lt_of_lt_of_le (stepV3_add_lt_of_le hFRng hkLt)
                                              (Nat.le_trans hNfMax (Nat.le_succ _)))
                                          have hR' : (StepV3BufState bufPtr capBv.toNat pR
                                              (emS0 ++ stepV3RangeBytes (k.toNat + 1) fAf) ⋆
                                              (Eq mSc ⋆ R)) mR := by
                                            dsimp only [Arg.val] at hR; rw [hId] at hR
                                            rw [← stepV3_range_append_step]; dsimp only [fAf]
                                            simpa only [List.append_assoc] using hR
                                          clear hJ hR hmK
                                          have hk1 := stepV3_bv64_succ_lt
                                            (stepV3_lt64_of_lt32 hFc32) hkLt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                change s.faceCnt - (k + 1).toNat <
                                                  s.faceCnt - k.toNat
                                                rw [hk1]; exact stepV3_meas_step hkLt
                                            · ftactic =>
                                                refine ⟨by rw [hk1]; exact hkLt, ?_⟩
                                                rw [hk1]; exact hR'
                                  · ftactic =>
                                      have hkEnd := stepV3_bv_eq_zext hFc32 hkLe (by assumption)
                                      rw [hkEnd] at hmK
                                      clear hkLe hkEnd ihK h5' hFs32 hFc32 hFRng
                                      apply stepV3_wp_call_put_chunk hChunk hmK; intro p6 m6 h6
                                      let emCs := emS0 ++
                                        stepV3IdSeqBytes (stepV3FaceAfId sc.verts.length
                                          sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
                                          sc.edges.length sc.hes.length sc.loops.length s.faceStart)
                                          6 s.faceCnt ++
                                        stepV3AsciiBytes "));\n"
                                      have h6' : (StepV3BufState bufPtr capBv.toNat p6 emCs ⋆
                                          (Eq mSc ⋆ R)) m6 := by
                                        dsimp only [Arg.val] at h6
                                        dsimp only [emCs, stepV3IdSeqBytes, fAf] at h6 ⊢
                                        simpa only [List.append_assoc, stepV3_c_end2] using h6
                                      clear hmK h6
                                      refine wp_join_state1 (fun x : BitVec 64 => x) (fun p7 m7 =>
                                        (StepV3BufState bufPtr capBv.toNat p7
                                          (emF ++ stepV3RangeBytes (sh.toNat + 1) fSh) ⋆
                                          (Eq mSc ⋆ R)) m7) ?_ ?_
                                      · intro _ p7 m7 h7
                                        clear h6' hIv32 hCsId hOcsId
                                        have hsh1 := stepV3_bv64_succ_lt hnsh64 hshLt
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hOvf : p7 = stepV3Ovf := by assumption
                                              subst hOvf; refine stepV3Scene_thaw hmSc ?_
                                              have hA := stepV3_ovf_range_fr hshLt h7
                                              dsimp only [emF, fF, fSh] at hA
                                              unfold stepV3FacesShellsBytes
                                              rw [← show stepV3Ovf =
                                                (18446744073709551615 : BitVec 64) from rfl]
                                              simpa only [List.append_assoc] using hA
                                          · ftactic =>
                                              change sc.shells.length - (sh + 1).toNat <
                                                sc.shells.length - sh.toNat
                                              rw [hsh1]; exact stepV3_meas_step hshLt
                                          · ftactic =>
                                              refine ⟨by rw [hsh1]; exact hshLt, ?_⟩
                                              rw [hsh1]; exact h7
                                      · intro _ hJiv
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hNe0 : s.isVoid ≠ 0 :=
                                                stepV3_zext_ne_c3 (c := 0#64) hIv32 (by assumption)
                                              apply stepV3_wp_call_put_ref hRef h6'; intro pa ma ha
                                              apply stepV3_wp_call_put_str16 hStr16 ha
                                              intro pb mb hb
                                              apply stepV3_wp_call_put_chunk hChunk hb
                                              intro pc mc hc
                                              apply stepV3_wp_call_put_chunk hChunk hc
                                              intro pd md hd
                                              apply stepV3_wp_call_put_ref hRef hd; intro pe me he
                                              apply stepV3_wp_call_put_chunk hChunk he
                                              intro pf mf hf
                                              apply hJiv pf mf
                                              dsimp only [Arg.val] at hf
                                              rw [hOcsId, hCsId] at hf
                                              rw [← stepV3_range_append_step]
                                              have hOne : fSh sh.toNat =
                                                  stepV3RefBytes (stepV3CsId sc.verts.length
                                                    sc.ctrlPts.length sc.pcurvePts.length
                                                    sc.pcurves.length sc.edges.length sc.hes.length
                                                    sc.loops.length sc.faces.length sh.toNat) ++
                                                  stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++
                                                  stepV3DecNatBytes sh.toNat ++
                                                  stepV3AsciiBytes "',(" ++
                                                  stepV3IdSeqBytes (stepV3FaceAfId sc.verts.length
                                                    sc.ctrlPts.length sc.pcurvePts.length
                                                    sc.pcurves.length sc.edges.length sc.hes.length
                                                    sc.loops.length s.faceStart) 6 s.faceCnt ++
                                                  stepV3AsciiBytes "));\n" ++
                                                  stepV3RefBytes (stepV3OcsId sc.verts.length
                                                    sc.ctrlPts.length sc.pcurvePts.length
                                                    sc.pcurves.length sc.edges.length sc.hes.length
                                                    sc.loops.length sc.faces.length sh.toNat) ++
                                                  stepV3AsciiBytes "=ORIENTED_CLOSED_SHELL('',*," ++
                                                  stepV3RefBytes (stepV3CsId sc.verts.length
                                                    sc.ctrlPts.length sc.pcurvePts.length
                                                    sc.pcurves.length sc.edges.length sc.hes.length
                                                    sc.loops.length sc.faces.length sh.toNat) ++
                                                  stepV3AsciiBytes ",.F.);\n" := by
                                                dsimp only [fSh]; unfold stepV3ShellOneBytes
                                                rw [stepV3GetD_eq_getElem sc.shells sh.toNat hshLt]
                                                dsimp only; rw [ite_eq_left hNe0]
                                              rw [hOne]; dsimp only [emCs, emS0] at hf ⊢
                                              simpa only [List.append_assoc, stepV3_c_ocs,
                                                stepV3_c_f_end] using hf
                                          · ftactic =>
                                              have hEq0 : s.isVoid = 0 :=
                                                (stepV3_zext_eq_iff hIv32 (c := 0#64)).mp
                                                  (by assumption)
                                              rw [← stepV3_range_append_step]
                                              have hOne : fSh sh.toNat =
                                                  stepV3RefBytes (stepV3CsId sc.verts.length
                                                    sc.ctrlPts.length sc.pcurvePts.length
                                                    sc.pcurves.length sc.edges.length sc.hes.length
                                                    sc.loops.length sc.faces.length sh.toNat) ++
                                                  stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++
                                                  stepV3DecNatBytes sh.toNat ++
                                                  stepV3AsciiBytes "',(" ++
                                                  stepV3IdSeqBytes (stepV3FaceAfId sc.verts.length
                                                    sc.ctrlPts.length sc.pcurvePts.length
                                                    sc.pcurves.length sc.edges.length sc.hes.length
                                                    sc.loops.length s.faceStart) 6 s.faceCnt ++
                                                  stepV3AsciiBytes "));\n" := by
                                                dsimp only [fSh]; unfold stepV3ShellOneBytes
                                                rw [stepV3GetD_eq_getElem sc.shells sh.toNat hshLt]
                                                dsimp only; rw [ite_eq_right (fun h => h hEq0)]
                                              rw [hOne]; dsimp only [emCs, emS0] at h6' ⊢
                                              simpa only [List.append_assoc] using h6'
                      · ftactic =>
                          have hshEnd := stepV3_bv_eq_of_not_lt hshLe (by assumption) hnsh64
                          rw [hshEnd] at hmSh; refine stepV3Scene_thaw hmSc ?_
                          dsimp only [emF, fF, fSh] at hmSh; unfold stepV3FacesShellsBytes
                          simpa only [List.append_assoc] using hmSh

/-! ## 5. Function `32`: `brep_stepv3_emit_solids_absr_wp` -/

private theorem stepV3_zext_sub1_toNat {x : Nat} (hx32 : x < 2 ^ 32) (hxGt1 : ¬ x ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 x) - (1 : BitVec 64)).toNat = x - 1 := by
  have hZ := stepV3_bv32_zext64_toNat x hx32
  rw [stepV3_bv64_sub_toNat (by rw [hZ, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
    hZ, show (1 : BitVec 64).toNat = 1 from rfl]

private theorem stepV3_wp_absr_sdr_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {hLt hEq : Ty.bool = i64.mask} {buf cap pos baseSol absrId sdrId : BitVec 64}
    {sc : StepV3SceneModel} {em : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hNsolMax : sc.solids.length ≤ stepV3MaxCount)
    (hBaseSol : baseSol.toNat = stepV3SolidBase sc.verts.length sc.ctrlPts.length
      sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length
      sc.faces.length sc.shells.length)
    (hBaseFit : stepV3SolidBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
      sc.shells.length + sc.solids.length < 2 ^ 64)
    (hAbsrId : absrId.toNat = stepV3AbsrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
      sc.shells.length sc.solids.length)
    (hSdrId : sdrId.toNat = stepV3SdrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
      sc.shells.length sc.solids.length)
    (hm : (StepV3BufState buf cap.toNat pos em ⋆ R) m)
    (hDone : ∀ p' m', (StepV3BufState buf cap.toNat p' (em ++ stepV3AbsrSdrBytes sc) ⋆ R) m' →
      Q (p', ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
         (Arg.var buf, Arg.var cap, Arg.var pos, Arg.var absrId, ()) fun p1 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
         (Arg.var buf, Arg.var cap, Arg.var p1.1, Arg.imm 0x45434E415644413D,
           Arg.imm 0x535F504552425F44, ()) fun p2 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
         (Arg.var buf, Arg.var cap, Arg.var p2.1, Arg.imm 0x5045525F45504148,
           Arg.imm 0x5441544E45534552, ()) fun p3 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
         (Arg.var buf, Arg.var cap, Arg.var p3.1, Arg.imm 0x65726227284E4F49, Arg.imm 8, ())
         fun p4 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
         (Arg.var buf, Arg.var cap, Arg.var p4.1, Arg.imm 0x00373123282C2770, Arg.imm 7, ())
         fun p5 =>
       .group (sig := [[i64, i64]])
         (fun Js => Blocks.cons (fun ps =>
           .let_ (Op.mk (sig := [i64, i64]) (.cmp .ult i64 .bool hLt)
             (Arg.var ps.2.1, Arg.var (BitVec.ofNat 64 sc.solids.length), ())) fun cl =>
           .jnz (Arg.var cl.1)
             (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                (Arg.var buf, Arg.var cap, Arg.var ps.1, Arg.imm 44, Arg.imm 1, ()) fun pa =>
              .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                (Arg.var baseSol, Arg.var ps.2.1, ())) fun sid =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
                (Arg.var buf, Arg.var cap, Arg.var pa.1, Arg.var sid.1, ()) fun pb =>
              .let_ (Op.mk (sig := [i64, i64]) (.cmp .eq i64 .bool hEq)
                (Arg.var pb.1, Arg.imm 18446744073709551615, ())) fun co =>
              .jnz (Arg.var co.1) (.ret (Arg.imm 18446744073709551615, ()))
                (.let_ (Op.mk (sig := [i64, i64]) (.add i64)
                  (Arg.var ps.2.1, Arg.imm 1, ())) fun s1 =>
                  .jump Js.1 (Arg.var pb.1, Arg.var s1.1, ())))
             (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                (Arg.var buf, Arg.var cap, Arg.var ps.1, Arg.imm 0x0A3B293331232C29,
                  Arg.imm 8, ()) fun p6 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
                (Arg.var buf, Arg.var cap, Arg.var p6.1, Arg.var sdrId, ()) fun p7 =>
              .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
                (Arg.var buf, Arg.var cap, Arg.var p7.1, Arg.imm 0x445F45504148533D,
                  Arg.imm 0x4F4954494E494645, ()) fun p8 =>
              .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
                (Arg.var buf, Arg.var cap, Arg.var p8.1, Arg.imm 0x5345525045525F4E,
                  Arg.imm 0x4E4F495441544E45, ()) fun p9 =>
              .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                (Arg.var buf, Arg.var cap, Arg.var p9.1, Arg.imm 0x000000002C382328,
                  Arg.imm 4, ()) fun p10 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
                (Arg.var buf, Arg.var cap, Arg.var p10.1, Arg.var absrId, ()) fun p11 =>
              .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                (Arg.var buf, Arg.var cap, Arg.var p11.1, Arg.imm 0x00000000000A3B29,
                  Arg.imm 3, ()) fun p12 => .ret (Arg.var p12.1, ()))) Blocks.nil)
         fun Js => .jump Js.1 (Arg.var p5.1, Arg.imm 0, ())) m := by
  have hnsol64 := stepV3_lt64_of_le_max hNsolMax
  let fRef : Nat → List UInt8 := fun s =>
    stepV3AsciiBytes "," ++ stepV3RefBytes (stepV3SolidId sc.verts.length sc.ctrlPts.length
      sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length
      sc.faces.length sc.shells.length s)
  apply stepV3_wp_call_put_ref hRef hm; intro p1 m1 h1
  apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
  apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
  let emA0 := em ++
    stepV3RefBytes (stepV3AbsrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
      sc.shells.length sc.solids.length) ++
    stepV3AsciiBytes "=ADVANCED_BREP_SHAPE_REPRESENTATION('brep',(#17"
  have h5' : (StepV3BufState buf cap.toNat p5 emA0 ⋆ R) m5 := by
    dsimp only [Arg.val] at h5; rw [hAbsrId] at h5
    simpa only [emA0, List.append_assoc, stepV3_c_absr_hdr] using h5
  clear hm h1 h2 h3 h4 h5
  floop_inv
    (inv := fun (posS, s, ()) mS => s.toNat ≤ sc.solids.length ∧
      (StepV3BufState buf cap.toNat posS (emA0 ++ stepV3RangeBytes s.toNat fRef) ⋆ R) mS)
    (μ := fun (_, s, ()) => sc.solids.length - s.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    have h0 : stepV3RangeBytes (0 : BitVec 64).toNat fRef = [] := rfl
    rw [h0, List.append_nil]; exact h5'
  · rename_i mS ihS hsLe hmS
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsLt := stepV3_bv_lt_ofNat (by assumption) hnsol64
          apply stepV3_wp_call_put_chunk hChunk hmS; intro pa ma ha
          sym =>
            fsteps_nogrp
            ftactic =>
              apply stepV3_wp_call_put_ref hRef ha; intro pb mb hb
              have hSid : (baseSol + s).toNat = stepV3SolidId sc.verts.length sc.ctrlPts.length
                  sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                  sc.loops.length sc.faces.length sc.shells.length s.toNat := by
                unfold stepV3SolidId
                rw [stepV3_bv64_add_toNat (by rw [hBaseSol]; omega), hBaseSol]
              have hb' : (StepV3BufState buf cap.toNat pb
                  (emA0 ++ stepV3RangeBytes (s.toNat + 1) fRef) ⋆ R) mb := by
                dsimp only [Arg.val] at hb; rw [hSid] at hb
                rw [← stepV3_range_append_step]; dsimp only [fRef] at hb ⊢
                simpa only [List.append_assoc, stepV3_chunk_comma] using hb
              clear hmS ha hb
              have hs1 := stepV3_bv64_succ_lt hnsol64 hsLt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : pb = stepV3Ovf := by assumption
                    subst hOvf
                    have hA := stepV3_ovf_range_fr hsLt hb'
                    have hB := stepV3BufState_ovf_append (xs :=
                      stepV3AsciiBytes "),#13);\n" ++
                      stepV3RefBytes (stepV3SdrId sc.verts.length sc.ctrlPts.length
                        sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                        sc.loops.length sc.faces.length sc.shells.length sc.solids.length) ++
                      stepV3AsciiBytes "=SHAPE_DEFINITION_REPRESENTATION(#8," ++
                      stepV3RefBytes (stepV3AbsrId sc.verts.length sc.ctrlPts.length
                        sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                        sc.loops.length sc.faces.length sc.shells.length sc.solids.length) ++
                      stepV3AsciiBytes ");\n") hA
                    dsimp only [emA0, fRef] at hB; unfold stepV3AbsrSdrBytes; dsimp only
                    rw [← show stepV3Ovf = (18446744073709551615 : BitVec 64) from rfl]
                    simpa only [List.append_assoc] using hB
                · ftactic =>
                    change sc.solids.length - (s + 1).toNat < sc.solids.length - s.toNat
                    rw [hs1]; exact stepV3_meas_step hsLt
                · ftactic => refine ⟨by rw [hs1]; exact hsLt, ?_⟩; rw [hs1]; exact hb'
      · ftactic =>
          have hsEnd := stepV3_bv_eq_of_not_lt hsLe (by assumption) hnsol64
          rw [hsEnd] at hmS; clear hsLe hsEnd ihS h5'
          apply stepV3_wp_call_put_chunk hChunk hmS; intro p6 m6 h6
          apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
          apply stepV3_wp_call_put_str16 hStr16 h7; intro p8 m8 h8
          apply stepV3_wp_call_put_str16 hStr16 h8; intro p9 m9 h9
          apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
          apply stepV3_wp_call_put_ref hRef h10; intro p11 m11 h11
          apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
          apply hDone p12 m12
          dsimp only [Arg.val] at h12; rw [hSdrId, hAbsrId] at h12
          dsimp only [emA0, fRef] at h12; unfold stepV3AbsrSdrBytes; dsimp only
          simpa only [List.append_assoc, stepV3_c_absr_tail, stepV3_c_sdr, stepV3_c_end1]
            using h12

private theorem stepV3_ss_le_max {ss sc nsh : Nat} (hPos : 1 ≤ sc) (hRng : ss + sc ≤ nsh)
    (hMax : nsh ≤ stepV3MaxCount) : ss ≤ stepV3MaxCount :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (stepV3_lt_of_le_pos hPos hRng) hMax)

private theorem stepV3_void_idx_lt {ss sc nsh v : Nat} (hRng : ss + sc ≤ nsh)
    (hMax : nsh ≤ stepV3MaxCount) (hv : v < sc - 1) : ss + 1 + v < stepV3MaxCount + 1 := by
  have : ss + 1 + v < ss + sc := by omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le this hRng) (Nat.le_trans hMax (Nat.le_succ _))

private theorem stepV3_zext_le1_of_le {x : Nat}
    (h : x % 2 ^ 32 % 2 ^ 64 ≤ (1 : BitVec 64).toNat) (hx : x < 2 ^ 32) : x ≤ 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega

private theorem stepV3_zext_gt1_of_not_le {x : Nat}
    (h : ¬ x % 2 ^ 32 % 2 ^ 64 ≤ (1 : BitVec 64).toNat) (hx : x < 2 ^ 32) : ¬ x ≤ 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega

private theorem stepV3_outerCs_toNat {baseSh : BitVec 64} {shBase ss scCnt nsh : Nat}
    (hBaseSh : baseSh.toNat = shBase) (hShFit : shBase + nsh * 2 + 1 < 2 ^ 64)
    (hSs32 : ss < 2 ^ 32) (hScPos : 1 ≤ scCnt) (hSRng : ss + scCnt ≤ nsh) :
    (baseSh + BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) * (2 : BitVec 64)).toNat =
      shBase + 2 * ss := by
  have hSz := stepV3_bv32_zext64_toNat ss hSs32
  have h2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) * (2 : BitVec 64)).toNat = ss * 2 := by
    rw [BitVec.toNat_mul, hSz, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [stepV3_bv64_add_toNat (by rw [hBaseSh, h2]; omega), hBaseSh, h2]; omega

private theorem stepV3_voidOcs_toNat {baseSh v : BitVec 64} {shBase ss scCnt nsh : Nat}
    (hBaseSh : baseSh.toNat = shBase) (hShFit : shBase + nsh * 2 + 1 < 2 ^ 64)
    (hSs32 : ss < 2 ^ 32) (hSRng : ss + scCnt ≤ nsh) (hvLt : v.toNat < scCnt - 1) :
    (baseSh + (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v) *
      (2 : BitVec 64) + (1 : BitVec 64)).toNat = shBase + 2 * (ss + 1) + 1 + 2 * v.toNat := by
  have hSz := stepV3_bv32_zext64_toNat ss hSs32
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64)).toNat = ss + 1 := by
    rw [stepV3_bv64_add_toNat (by rw [hSz, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
      hSz, show (1 : BitVec 64).toNat = 1 from rfl]
  have hAdd : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v).toNat =
      ss + 1 + v.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [h1]; omega), h1]
  have h2 : ((BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v) *
      (2 : BitVec 64)).toNat = (ss + 1 + v.toNat) * 2 := by
    rw [BitVec.toNat_mul, hAdd, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hA : (baseSh + (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) + (1 : BitVec 64) + v) *
      (2 : BitVec 64)).toNat = shBase + (ss + 1 + v.toNat) * 2 := by
    rw [stepV3_bv64_add_toNat (by rw [hBaseSh, h2]; omega), hBaseSh, h2]
  rw [stepV3_bv64_add_toNat (by rw [hA, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
    hA, show (1 : BitVec 64).toNat = 1 from rfl]; omega

/-- 32. `brep_stepv3_emit_solids_absr_wp` (Tier 10: solids + `ABSR` + `SDR`). -/
public theorem brep_stepv3_emit_solids_absr_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec) :
    ∀ xs m Q X, brepStepV3EmitSolidsAbsrSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_solids_absr.body xs m Q X := by
  dsimp [brep_stepv3_emit_solids_absr]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepV3Scene_freeze hm
  have hCnts := hValid.1.1.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNp2Max := hCnts.2.2.2.2.2.1
  have hNpcMax := hCnts.2.2.2.2.2.2.1; have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have hNhMax := hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hNlMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNfMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNshMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNsolMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnsol64 := stepV3_lt64_of_le_max hNsolMax
  have hSolValid := hValid.1.2.2.2.2.1
  have hAbsrId := stepV3_bv64_absrId hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hNfMax
    hNshMax hNsolMax
  have hSdrId := stepV3_bv64_sdrId hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hNfMax
    hNshMax hNsolMax
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, solP,
    _, lnv, _, lnc, _, _, _, lnp2, _, lnpc, _, lne, _, lnh, _, lnl, _, lnf, _, lnsh, lsolP, lnsol,
    _, _, _, _, _, _, _, _, _, _, _, hSolaF⟩
  rcases hmSc.2 with ⟨_, _, _, _, _, _, _, _, _, _, solP',
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lsolP', hsolNz⟩
  have hBaseSh := stepV3_bv64_shellBase hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hNfMax
  have hBaseSol := stepV3_bv64_solidBase hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax hNfMax
    hNshMax
  have hSolFit : stepV3SolidBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
      sc.shells.length + sc.solids.length < 2 ^ 64 := by
    have hM : stepV3MaxCount = 0x03FFFFFF := rfl
    unfold stepV3SolidBase stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase
      stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega
  have hShFit : stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
      sc.shells.length * 2 + 1 < 2 ^ 64 := by
    have hM : stepV3MaxCount = 0x03FFFFFF := rfl
    unfold stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
      stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega
  have hSolP : solP' = solP := Option.some.inj (lsolP'.symm.trans lsolP); subst solP'
  have hSola := hSolaF hsolNz
  clear hCnts hValid hm lsolP' hsolNz hSolaF hNvMax hNcMax hNp2Max hNpcMax hNeMax hNhMax hNlMax
    hNfMax
  let fSol : Nat → List UInt8 := fun s => stepV3SolidOneBytes sc s
  dsimp only [Func.wp, brep_stepv3_emit_solids_absr_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lne)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnh)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnf)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnsh)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lsolP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnsol)
    fsteps_nogrp
    ftactic =>
      clear lnv lnc lnp2 lnpc lne lnh lnl lnf lnsh lsolP lnsol
      generalize hEqSh : (20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * 2 +
        BitVec.ofNat 64 sc.ctrlPts.length + BitVec.ofNat 64 sc.pcurvePts.length +
        BitVec.ofNat 64 sc.pcurves.length * 3 + BitVec.ofNat 64 sc.edges.length * 7 +
        BitVec.ofNat 64 sc.hes.length + BitVec.ofNat 64 sc.loops.length * 2 +
        BitVec.ofNat 64 sc.faces.length * 6 = baseSh at hBaseSh hBaseSol hAbsrId hSdrId ⊢
      generalize hEqSol : baseSh + BitVec.ofNat 64 sc.shells.length * 2 = baseSol
        at hBaseSol hAbsrId hSdrId ⊢
      clear hEqSh hEqSol
      floop_inv
        (inv := fun (pos, sol, ()) ml => sol.toNat ≤ sc.solids.length ∧
          (StepV3BufState bufPtr capBv.toNat pos (emitted ++ stepV3RangeBytes sol.toNat fSol) ⋆
            (Eq mSc ⋆ R)) ml)
        (μ := fun (_, sol, ()) => sc.solids.length - sol.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        have h0 : stepV3RangeBytes (0 : BitVec 64).toNat fSol = [] := rfl
        rw [h0, List.append_nil]; exact hmF
      · rename_i ml ihSol hsolLe hmSol
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsolLt := stepV3_bv_lt_ofNat (by assumption) hnsol64
              have hSo := hSola.2 sol.toNat hsolLt
              rw [← stepV3_bv64_mul_eq solP sol 16] at hSo
              rcases hSo with ⟨_, hSs32, hSc32, _, lSs, lSc⟩
              have hSoV := hSolValid sol.toNat hsolLt
              have hScPos : 1 ≤ (sc.solids[sol.toNat]'hsolLt).shellCnt := hSoV.2.1
              have hSRng : (sc.solids[sol.toNat]'hsolLt).shellStart +
                  (sc.solids[sol.toNat]'hsolLt).shellCnt ≤ sc.shells.length := hSoV.2.2.2.1
              clear hSoV
              let so := sc.solids[sol.toNat]'hsolLt
              have hSid : (baseSol + sol).toNat = stepV3SolidId sc.verts.length sc.ctrlPts.length
                  sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                  sc.loops.length sc.faces.length sc.shells.length sol.toNat := by
                unfold stepV3SolidId
                rw [stepV3_bv64_add_toNat (by rw [hBaseSol]; omega), hBaseSol]
              have hOuterCs : (baseSh +
                  BitVec.zeroExtend 64 (BitVec.ofNat 32 so.shellStart) * 2).toNat =
                  stepV3CsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
                    sc.edges.length sc.hes.length sc.loops.length sc.faces.length so.shellStart :=
                stepV3_outerCs_toNat hBaseSh hShFit hSs32 hScPos hSRng
              sym =>
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmSol lSs)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmSol lSc)
                fsteps_nogrp
                ftactic =>
                  clear lSs lSc
                  apply stepV3_wp_call_put_ref hRef hmSol; intro p1 m1 h1
                  clear hmSol
                  refine wp_join_state1 (fun x : BitVec 64 => x) (fun pJ mJ =>
                    (StepV3BufState bufPtr capBv.toNat pJ
                      (emitted ++ stepV3RangeBytes (sol.toNat + 1) fSol) ⋆ (Eq mSc ⋆ R)) mJ) ?_ ?_
                  · intro _ pJ mJ hJ
                    clear h1 hSs32 hSc32 hScPos hSRng hSid hOuterCs
                    have hsol1 := stepV3_bv64_succ_lt hnsol64 hsolLt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hOvf : pJ = stepV3Ovf := by assumption
                          subst hOvf; refine stepV3Scene_thaw hmSc ?_
                          have hA := stepV3_ovf_range_fr hsolLt hJ
                          have hB := stepV3BufState_ovf_append (xs := stepV3AbsrSdrBytes sc) hA
                          dsimp only [fSol] at hB; unfold stepV3SolidsAbsrBytes
                          rw [← show stepV3Ovf = (18446744073709551615 : BitVec 64) from rfl]
                          simpa only [List.append_assoc] using hB
                      · ftactic =>
                          change sc.solids.length - (sol + 1).toNat < sc.solids.length - sol.toNat
                          rw [hsol1]; exact stepV3_meas_step hsolLt
                      · ftactic =>
                          refine ⟨by rw [hsol1]; exact hsolLt, ?_⟩; rw [hsol1]; exact hJ
                  · intro _ hJso
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hLe1 : so.shellCnt ≤ 1 :=
                            stepV3_zext_le1_of_le (by assumption) hSc32
                          apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                          apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                          apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                          apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                          apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                          apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                          apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                          apply hJso p8 m8
                          dsimp only [Arg.val] at h8; rw [hSid, hOuterCs] at h8
                          rw [← stepV3_range_append_step]
                          have hOne : fSol sol.toNat =
                              stepV3RefBytes (stepV3SolidId sc.verts.length sc.ctrlPts.length
                                sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                                sc.loops.length sc.faces.length sc.shells.length sol.toNat) ++
                              stepV3AsciiBytes "=MANIFOLD_SOLID_BREP('solid_" ++
                              stepV3DecNatBytes sol.toNat ++ stepV3AsciiBytes "'," ++
                              stepV3RefBytes (stepV3CsId sc.verts.length sc.ctrlPts.length
                                sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                                sc.loops.length sc.faces.length so.shellStart) ++
                              stepV3AsciiBytes ");\n" := by
                            dsimp only [fSol]; unfold stepV3SolidOneBytes
                            rw [stepV3GetD_eq_getElem sc.solids sol.toNat hsolLt]
                            dsimp only; rw [ite_eq_left hLe1]
                          rw [hOne]
                          simpa only [List.append_assoc, stepV3_c_msb, stepV3_c_qc, stepV3_c_end1]
                            using h8
                      · ftactic =>
                          have hGt1 : ¬ so.shellCnt ≤ 1 :=
                            stepV3_zext_gt1_of_not_le (by assumption) hSc32
                          apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                          apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                          apply stepV3_wp_call_put_u64 hU64 h3; intro p4 m4 h4
                          apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
                          apply stepV3_wp_call_put_ref hRef h5; intro p6 m6 h6
                          apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
                          let emV0 := emitted ++ stepV3RangeBytes sol.toNat fSol ++
                            stepV3RefBytes (stepV3SolidId sc.verts.length sc.ctrlPts.length
                              sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                              sc.loops.length sc.faces.length sc.shells.length sol.toNat) ++
                            stepV3AsciiBytes "=BREP_WITH_VOIDS('solid_" ++
                            stepV3DecNatBytes sol.toNat ++ stepV3AsciiBytes "'," ++
                            stepV3RefBytes (stepV3CsId sc.verts.length sc.ctrlPts.length
                              sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                              sc.loops.length sc.faces.length so.shellStart) ++
                            stepV3AsciiBytes ",("
                          have h7' : (StepV3BufState bufPtr capBv.toNat p7 emV0 ⋆
                              (Eq mSc ⋆ R)) m7 := by
                            dsimp only [Arg.val] at h7; rw [hSid, hOuterCs] at h7
                            simpa only [emV0, List.append_assoc, stepV3_c_bwv, stepV3_c_qc,
                              stepV3_c_cparen] using h7
                          clear h1 h2 h3 h4 h5 h6 h7
                          have hNvds := stepV3_zext_sub1_toNat hSc32 hGt1
                          let fVd : Nat → List UInt8 := fun v =>
                            (if v = 0 then [] else stepV3AsciiBytes ",") ++
                            stepV3RefBytes (stepV3OcsId sc.verts.length sc.ctrlPts.length
                              sc.pcurvePts.length sc.pcurves.length sc.edges.length sc.hes.length
                              sc.loops.length sc.faces.length (so.shellStart + 1) + 2 * v)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              floop_inv
                                (inv := fun (posV, v, ()) mV => v.toNat ≤ so.shellCnt - 1 ∧
                                  (StepV3BufState bufPtr capBv.toNat posV
                                    (emV0 ++ stepV3RangeBytes v.toNat fVd) ⋆ (Eq mSc ⋆ R)) mV)
                                (μ := fun (_, v, ()) => (so.shellCnt - 1) - v.toNat)
                              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                change (StepV3BufState bufPtr capBv.toNat _ (emV0 ++ []) ⋆ _) _
                                rw [List.append_nil]; exact h7'
                              · rename_i mV ihV hvLe hmV
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hvLt : v.toNat < so.shellCnt - 1 := by
                                        have hc : v.toNat <
                                            (BitVec.zeroExtend 64 (BitVec.ofNat 32 so.shellCnt) -
                                              (1 : BitVec 64)).toNat := by assumption
                                        rwa [hNvds] at hc
                                      apply stepV3_wp_put_opt_comma hChunk hmV; intro posJ mJ hJ
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                                          have hId : (baseSh +
                                              (BitVec.zeroExtend 64 (BitVec.ofNat 32 so.shellStart)
                                                + 1 + v) * 2 + 1).toNat =
                                              stepV3OcsId sc.verts.length sc.ctrlPts.length
                                                sc.pcurvePts.length sc.pcurves.length
                                                sc.edges.length sc.hes.length sc.loops.length
                                                sc.faces.length (so.shellStart + 1) +
                                                2 * v.toNat :=
                                            stepV3_voidOcs_toNat hBaseSh hShFit hSs32 hSRng hvLt
                                          have hR' : (StepV3BufState bufPtr capBv.toNat pR
                                              (emV0 ++ stepV3RangeBytes (v.toNat + 1) fVd) ⋆
                                              (Eq mSc ⋆ R)) mR := by
                                            dsimp only [Arg.val] at hR; rw [hId] at hR
                                            rw [← stepV3_range_append_step]
                                            dsimp only [fVd] at hR ⊢
                                            simpa only [List.append_assoc] using hR
                                          clear hJ hR hmV
                                          have hv1 := stepV3_bv64_succ_lt
                                            (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                                              (stepV3_lt64_of_lt32 hSc32)) hvLt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                change (so.shellCnt - 1) - (v + 1).toNat <
                                                  (so.shellCnt - 1) - v.toNat
                                                rw [hv1]; exact stepV3_meas_step hvLt
                                            · ftactic =>
                                                refine ⟨by rw [hv1]; exact hvLt, ?_⟩
                                                rw [hv1]; exact hR'
                                  · ftactic =>
                                      have hvEnd : v.toNat = so.shellCnt - 1 := by
                                        have hnl : ¬ v.toNat <
                                            (BitVec.zeroExtend 64 (BitVec.ofNat 32 so.shellCnt) -
                                              (1 : BitVec 64)).toNat := by assumption
                                        rw [hNvds] at hnl; exact Nat.le_antisymm hvLe
                                          (Nat.le_of_not_lt hnl)
                                      rw [hvEnd] at hmV; clear hvLe hvEnd ihV h7'
                                      apply stepV3_wp_call_put_chunk hChunk hmV; intro p8 m8 h8
                                      apply hJso p8 m8
                                      dsimp only [Arg.val] at h8
                                      rw [← stepV3_range_append_step]
                                      have hOne : fSol sol.toNat =
                                          stepV3RefBytes (stepV3SolidId sc.verts.length
                                            sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
                                            sc.edges.length sc.hes.length sc.loops.length
                                            sc.faces.length sc.shells.length sol.toNat) ++
                                          stepV3AsciiBytes "=BREP_WITH_VOIDS('solid_" ++
                                          stepV3DecNatBytes sol.toNat ++ stepV3AsciiBytes "'," ++
                                          stepV3RefBytes (stepV3CsId sc.verts.length
                                            sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
                                            sc.edges.length sc.hes.length sc.loops.length
                                            sc.faces.length so.shellStart) ++
                                          stepV3AsciiBytes ",(" ++
                                          stepV3IdSeqBytes (stepV3OcsId sc.verts.length
                                            sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
                                            sc.edges.length sc.hes.length sc.loops.length
                                            sc.faces.length (so.shellStart + 1)) 2
                                            (so.shellCnt - 1) ++
                                          stepV3AsciiBytes "));\n" := by
                                        dsimp only [fSol]; unfold stepV3SolidOneBytes
                                        rw [stepV3GetD_eq_getElem sc.solids sol.toNat hsolLt]
                                        dsimp only; rw [ite_eq_right hGt1]
                                      rw [hOne]
                                      dsimp only [emV0, stepV3IdSeqBytes, fVd] at h8 ⊢
                                      simpa only [List.append_assoc, stepV3_c_end2] using h8
          · ftactic =>
              have hsolEnd := stepV3_bv_eq_of_not_lt hsolLe (by assumption) hnsol64
              rw [hsolEnd] at hmSol; clear hsolLe hsolEnd ihSol hSola hSolValid hmF
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_absr_sdr_tail hChunk hStr16 hRef hNsolMax hBaseSol hSolFit
                    hAbsrId hSdrId hmSol
                  intro pF mF hF
                  apply hQ pF mF; refine stepV3Scene_thaw hmSc ?_
                  dsimp only [fSol] at hF; unfold stepV3SolidsAbsrBytes
                  simpa only [List.append_assoc] using hF

#assert_std3 stepV3_wp_call_emit_face_surf
#assert_std3 stepV3_wp_call_emit_face_one
#assert_std3 stepV3_wp_call_emit_faces_shells
#assert_std3 stepV3_wp_call_emit_solids_absr
#assert_std3 brep_stepv3_emit_face_surf_wp
#assert_std3 brep_stepv3_emit_face_one_wp
#assert_std3 brep_stepv3_emit_faces_shells_wp
#assert_std3 brep_stepv3_emit_solids_absr_wp

end LeanQbe.T.Examples.BRep.Proofs
