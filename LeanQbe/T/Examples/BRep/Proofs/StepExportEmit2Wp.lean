/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExport
public import LeanQbe.T.Examples.BRep.Spec.StepExport
public import LeanQbe.T.Examples.BRep.Proofs.StepExportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepExportCoreWp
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
# FrameCalc V2.8 WP Proofs — Faces & Shells Emitters (`StepExportEmit2Wp.lean`)

Verifies functions `23`–`28` of `BRep/Src/StepExport.lean` (`<= std3`, `0 sorry`, `#assert_std3`,
FrameCalc V2.8 — zero `bv_omega`, zero `sep_ac`):
* `brep_step_emit_face_frame_wp` (`23`)
* `brep_step_emit_face_surf_wp` (`24`)
* `brep_step_emit_face_one_wp` (`25`) & `brep_step_emit_faces_wp` (`26`)
* `brep_step_emit_shell_one_wp` (`27`) & `brep_step_emit_shells_wp` (`28`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExport
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Local Scene-Freeze, Base-ID & Call Combinators -/

private theorem freeze_sc2 {P R : Mem 64 → Prop} {descPtr : BitVec 64}
    {sc : StepSceneModel} {m : Mem 64} (hm : (P ⋆ StepSceneAt descPtr sc ⋆ R) m) :
    ∃ mSc : Mem 64, StepSceneAt descPtr sc mSc ∧ (P ⋆ (Eq mSc ⋆ R)) m := by
  have h1 : (StepSceneAt descPtr sc ⋆ (P ⋆ R)) m := by fperm hm
  obtain ⟨mSc, hmSc, hEq⟩ := sep_extract_eq2 h1
  exact ⟨mSc, hmSc, by fperm hEq⟩

private theorem thaw_sc2 {P R : Mem 64 → Prop} {descPtr : BitVec 64}
    {sc : StepSceneModel} {mSc m : Mem 64} (hmSc : StepSceneAt descPtr sc mSc)
    (hm : (P ⋆ (Eq mSc ⋆ R)) m) : (P ⋆ StepSceneAt descPtr sc ⋆ R) m := by
  have h1 : (Eq mSc ⋆ (P ⋆ R)) m := by fperm hm
  have h2 : (StepSceneAt descPtr sc ⋆ (P ⋆ R)) m := sep_eq_subst hmSc h1
  fperm h2

private theorem load_fr2 {P R : Mem 64 → Prop} {mSc m : Mem 64} {t : Ty}
    {a : BitVec 64} {v : Val t} (hm : (P ⋆ (Eq mSc ⋆ R)) m) (h : loadVal mSc t a = some v) :
    loadVal m t a = some v :=
  loadVal_frame (by fperm hm : (Eq mSc ⋆ (P ⋆ R)) m) h

private theorem range_pref2 {i n : Nat} (hle : i ≤ n) (f : Nat → List UInt8) :
    ∃ rest : List UInt8, stepRangeBytes n f = stepRangeBytes i f ++ rest := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact ⟨[], by simp [stepRangeBytes]⟩
  | succ k ih =>
    by_cases hEq : i = k + 1
    · subst hEq; exact ⟨[], by simp⟩
    · obtain ⟨rest, hR⟩ := ih (by omega)
      rw [stepRangeBytes_succ, hR, List.append_assoc]
      exact ⟨rest ++ f k, rfl⟩

private theorem ovf_range2 {bufPtr : BitVec 64} {cap i n : Nat}
    {emitted : List UInt8} {f : Nat → List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hle : i ≤ n)
    (hm : (StepBufState bufPtr cap stepOvf (emitted ++ stepRangeBytes i f) ⋆ P ⋆ R) m) :
    (StepBufState bufPtr cap stepOvf (emitted ++ stepRangeBytes n f) ⋆ P ⋆ R) m := by
  obtain ⟨rest, hEq⟩ := range_pref2 hle f
  rw [hEq, ← List.append_assoc]
  have h1 : (StepBufState bufPtr cap stepOvf (emitted ++ stepRangeBytes i f) ⋆ (P ⋆ R)) m := by
    fperm hm
  have h2 := stepBufState_ovf_append (xs := rest) h1
  fperm h2

private theorem bv64_loopBase2 {nv ne nh : Nat}
    (hnv : nv ≤ stepMaxCount) (hne : ne ≤ stepMaxCount) (hnh : nh ≤ stepMaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64) + BitVec.ofNat 64 nh).toNat =
      stepLoopBase nv ne nh := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have h2 : (BitVec.ofNat 64 nv * (2 : BitVec 64)).toNat = nv * 2 := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
      show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h4 : (BitVec.ofNat 64 ne * (4 : BitVec 64)).toNat = ne * 4 := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
      show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hA : ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64)).toNat = 20 + 2 * nv := by
    rw [bv64_add_toNat_st (by rw [show (20 : BitVec 64).toNat = 20 from rfl, h2]; omega),
      show (20 : BitVec 64).toNat = 20 from rfl, h2]; omega
  have hB : ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64)).toNat = 20 + 2 * nv + 4 * ne := by
    rw [bv64_add_toNat_st (by rw [hA, h4]; omega), hA, h4]; omega
  have hNh : (BitVec.ofNat 64 nh).toNat = nh := bv64_ofNat_toNat_st (by omega)
  unfold stepLoopBase stepHeBase stepEdgeBase
  rw [bv64_add_toNat_st (by rw [hB, hNh]; omega), hB, hNh]

private theorem bv64_faceBase2 {nv ne nh nl : Nat}
    (hnv : nv ≤ stepMaxCount) (hne : ne ≤ stepMaxCount)
    (hnh : nh ≤ stepMaxCount) (hnl : nl ≤ stepMaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64)).toNat = stepFaceBase nv ne nh nl := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hLB := bv64_loopBase2 hnv hne hnh
  have h2 : (BitVec.ofNat 64 nl * (2 : BitVec 64)).toNat = nl * 2 := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
      show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepFaceBase
  rw [bv64_add_toNat_st (by rw [hLB, h2]; unfold stepLoopBase stepHeBase stepEdgeBase; omega),
    hLB, h2]; omega

private theorem bv64_shellBase2 {nv ne nh nl nf : Nat}
    (hnv : nv ≤ stepMaxCount) (hne : ne ≤ stepMaxCount) (hnh : nh ≤ stepMaxCount)
    (hnl : nl ≤ stepMaxCount) (hnf : nf ≤ stepMaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) +
      BitVec.ofNat 64 nf * (6 : BitVec 64)).toNat = stepShellBase nv ne nh nl nf := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hFB := bv64_faceBase2 hnv hne hnh hnl
  have h6 : (BitVec.ofNat 64 nf * (6 : BitVec 64)).toNat = nf * 6 := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
      show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepShellBase
  rw [bv64_add_toNat_st (by
      rw [hFB, h6]; unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
    hFB, h6]; omega

private theorem wp_call_emit_face_frame {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aFi aBuf aCap aPos : Arg Val i64} {descPtr fiBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_face_frame" brepStepEmitFaceFrameSpec)
    (hValid : StepSceneValid sc) (hFi : fiBv.toNat < sc.faces.length)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hFiEq : aFi.val = fiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepFaceFrameBytes sc.verts.length sc.edges.length sc.hes.length
          sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_face_frame" (aDesc, aFi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepFaceFrameBytes sc.verts.length sc.edges.length sc.hes.length
        sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitFaceFrameSpec, vals]
  rw [hDesc, hFiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hFi, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_face_surf {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aFi aBuf aCap aPos : Arg Val i64} {descPtr fiBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_face_surf" brepStepEmitFaceSurfSpec)
    (hValid : StepSceneValid sc) (hFi : fiBv.toNat < sc.faces.length)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hFiEq : aFi.val = fiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepFaceSurfBytes sc.verts.length sc.edges.length sc.hes.length
          sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_face_surf" (aDesc, aFi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepFaceSurfBytes sc.verts.length sc.edges.length sc.hes.length
        sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitFaceSurfSpec, vals]
  rw [hDesc, hFiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hFi, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_face_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aFi aBuf aCap aPos : Arg Val i64} {descPtr fiBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_face_one" brepStepEmitFaceOneSpec)
    (hValid : StepSceneValid sc) (hFi : fiBv.toNat < sc.faces.length)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hFiEq : aFi.val = fiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
          sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_face_one" (aDesc, aFi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
        sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitFaceOneSpec, vals]
  rw [hDesc, hFiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hFi, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_shell_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aSi aBuf aCap aPos : Arg Val i64} {descPtr siBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_shell_one" brepStepEmitShellOneSpec)
    (hValid : StepSceneValid sc) (hSi : siBv.toNat < sc.nSheets)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hSiEq : aSi.val = siBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepShellOneBytes sc siBv.toNat) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_shell_one" (aDesc, aSi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepShellOneBytes sc siBv.toNat) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitShellOneSpec, vals]
  rw [hDesc, hSiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hSi, hm, fun _ _ h' => h'⟩

/-! ## 2. Faces Emitters (`23`–`26`) -/

/-- 23. `brep_step_emit_face_frame_wp`. -/
public theorem brep_step_emit_face_frame_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hFixSep : Γ.Has "brep_step_put_fixed6_sep" brepStepPutFixed6SepSpec) :
    ∀ xs m Q X, brepStepEmitFaceFrameSpec xs m Q X →
      Func.wp Γ brep_step_emit_face_frame.body xs m Q X := by
  dsimp [brep_step_emit_face_frame]
  rintro ⟨descPtr, fiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hFi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := freeze_sc2 hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, _, _, _, fPtr, _, lNv, _, lNe, _, lNh, _, lNl, lFp, _, _, _,
    _, _, _, _, ⟨_, hFa⟩⟩
  have hF := hFa fiBv.toNat hFi
  rw [← bv64_mul_eq_st fPtr fiBv 128] at hF
  rcases hF with ⟨_, _, _, _, _, _, hOxb, hOyb, hOzb, hAxb, hAyb, hAzb, hRxb, hRyb, hRzb, _, _,
    _, _, _, _, _, _, lOx, lOy, lOz, lAx, lAy, lAz, lRx, lRy, lRz, _, _⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hNlMax : sc.loops.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.1
  have hNfMax : sc.faces.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.2.2.1
  have hFB := bv64_faceBase2 hNvMax hNeMax hNhMax hNlMax
  let baseF : BitVec 64 := (20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
    BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length +
    BitVec.ofNat 64 sc.loops.length * (2 : BitVec 64)
  have hFcp : (baseF + fiBv * (6 : BitVec 64)).toNat =
      stepFaceCpId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    have h6 : (fiBv * (6 : BitVec 64)).toNat = fiBv.toNat * 6 := by
      rw [BitVec.toNat_mul, show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold stepFaceCpId
    rw [bv64_add_toNat_st (by
        rw [hFB, h6]; unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hFB, h6]; omega
  have hFax : (baseF + fiBv * (6 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepFaceAxId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    unfold stepFaceAxId
    rw [bv64_add_toNat_st (by
        rw [hFcp, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepFaceCpId stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hFcp, show (1 : BitVec 64).toNat = 1 from rfl]; rfl
  have hFref : (baseF + fiBv * (6 : BitVec 64) + (2 : BitVec 64)).toNat =
      stepFaceRefId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    unfold stepFaceRefId
    rw [bv64_add_toNat_st (by
        rw [hFcp, show (2 : BitVec 64).toNat = 2 from rfl]
        unfold stepFaceCpId stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hFcp, show (2 : BitVec 64).toNat = 2 from rfl]; rfl
  have hFax2 : (baseF + fiBv * (6 : BitVec 64) + (3 : BitVec 64)).toNat =
      stepFaceAx2Id sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    unfold stepFaceAx2Id
    rw [bv64_add_toNat_st (by
        rw [hFcp, show (3 : BitVec 64).toNat = 3 from rfl]
        unfold stepFaceCpId stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hFcp, show (3 : BitVec 64).toNat = 3 from rfl]; rfl
  unfold Func.wp brep_step_emit_face_frame_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lFp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNe); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNh); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNl); sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef hmF; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h3 lOx)
  apply wp_call_put_fixed6_sep hFixSep h3; intro p4 m4 h4
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h4 lOy)
  apply wp_call_put_fixed6_sep hFixSep h4; intro p5 m5 h5
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h5 lOz)
  apply wp_call_put_fixed6_sep hFixSep h5; intro p6 m6 h6
  apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
  apply wp_call_put_ref hRef h7; intro p8 m8 h8
  apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
  apply wp_call_put_chunk hChunk h9; intro p10 m10 h10
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h10 lAx)
  apply wp_call_put_fixed6_sep hFixSep h10; intro p11 m11 h11
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h11 lAy)
  apply wp_call_put_fixed6_sep hFixSep h11; intro p12 m12 h12
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h12 lAz)
  apply wp_call_put_fixed6_sep hFixSep h12; intro p13 m13 h13
  apply wp_call_put_chunk hChunk h13; intro p14 m14 h14
  apply wp_call_put_ref hRef h14; intro p15 m15 h15
  apply wp_call_put_chunk hChunk h15; intro p16 m16 h16
  apply wp_call_put_chunk hChunk h16; intro p17 m17 h17
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h17 lRx)
  apply wp_call_put_fixed6_sep hFixSep h17; intro p18 m18 h18
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h18 lRy)
  apply wp_call_put_fixed6_sep hFixSep h18; intro p19 m19 h19
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 h19 lRz)
  apply wp_call_put_fixed6_sep hFixSep h19; intro p20 m20 h20
  apply wp_call_put_chunk hChunk h20; intro p21 m21 h21
  apply wp_call_put_ref hRef h21; intro p22 m22 h22
  apply wp_call_put_str16 hStr16 h22; intro p23 m23 h23
  apply wp_call_put_chunk hChunk h23; intro p24 m24 h24
  apply wp_call_put_ref hRef h24; intro p25 m25 h25
  apply wp_call_put_chunk hChunk h25; intro p26 m26 h26
  apply wp_call_put_ref hRef h26; intro p27 m27 h27
  apply wp_call_put_chunk hChunk h27; intro p28 m28 h28
  apply wp_call_put_ref hRef h28; intro p29 m29 h29
  apply wp_call_put_chunk hChunk h29; intro p30 m30 h30
  apply hQ p30 m30
  refine thaw_sc2 hmSc ?_
  dsimp only [Arg.val] at h30
  change (StepBufState bufPtr capBv.toNat p30 _ ⋆ (Eq mSc ⋆ R)) m30 at h30
  rw [show (baseF + fiBv * 6).toNat =
      stepFaceCpId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
      from hFcp,
    show (baseF + fiBv * 6 + 1).toNat =
      stepFaceAxId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
      from hFax,
    show (baseF + fiBv * 6 + 2).toNat =
      stepFaceRefId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
      from hFref,
    show (baseF + fiBv * 6 + 3).toNat =
      stepFaceAx2Id sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
      from hFax2,
    bv64_ofInt_toInt_st hOxb, bv64_ofInt_toInt_st hOyb, bv64_ofInt_toInt_st hOzb,
    bv64_ofInt_toInt_st hAxb, bv64_ofInt_toInt_st hAyb, bv64_ofInt_toInt_st hAzb,
    bv64_ofInt_toInt_st hRxb, bv64_ofInt_toInt_st hRyb, bv64_ofInt_toInt_st hRzb] at h30
  rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
  unfold stepFaceFrameBytes
  dsimp only
  have hParen : asciiBytes ")" ++ asciiBytes ");\n" = asciiBytes "));\n" := by decide
  have hC1 : chunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
      (chunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
      chunkBytesLE (0x000000002C272728 : BitVec 64).toNat (4 : BitVec 64).toNat) =
      asciiBytes "=CARTESIAN_POINT(''," := by decide
  have hC2 : chunkBytesLE (40 : BitVec 64).toNat 1 = asciiBytes "(" := by decide
  have hC3 : chunkBytesLE (44 : BitVec 64).toNat 1 = asciiBytes "," := by decide
  have hC3b : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat = asciiBytes "," := by
    decide
  have hC4 : chunkBytesLE (0x000000000A3B2929 : BitVec 64).toNat (4 : BitVec 64).toNat =
      asciiBytes "));\n" := by decide
  have hC5 : chunkBytesLE (0x495443455249443D : BitVec 64).toNat (8 : BitVec 64).toNat ++
      chunkBytesLE (0x00002C2727284E4F : BitVec 64).toNat (6 : BitVec 64).toNat =
      asciiBytes "=DIRECTION(''," := by decide
  have hC6 : chunkBytesLE (0x505F32534958413D : BitVec 64).toNat 8 ++
      (chunkBytesLE (0x544E454D4543414C : BitVec 64).toNat 8 ++
      chunkBytesLE (0x002C27272844335F : BitVec 64).toNat (7 : BitVec 64).toNat) =
      asciiBytes "=AXIS2_PLACEMENT_3D(''," := by decide
  have hC7 : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
      asciiBytes ");\n" := by decide
  simpa only [stepVec3Bytes, List.append_assoc, hParen, hC1, hC2, hC3, hC3b, hC4, hC5, hC6, hC7]
    using h30

#assert_std3 brep_step_emit_face_frame_wp

/-- 24. `brep_step_emit_face_surf_wp`. -/
public theorem brep_step_emit_face_surf_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hU64Fix : Γ.Has "brep_step_put_u64_fixed6" brepStepPutU64Fixed6Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec) :
    ∀ xs m Q X, brepStepEmitFaceSurfSpec xs m Q X →
      Func.wp Γ brep_step_emit_face_surf.body xs m Q X := by
  dsimp [brep_step_emit_face_surf]
  rintro ⟨descPtr, fiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hFi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := freeze_sc2 hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, _, _, _, fPtr, _, lNv, _, lNe, _, lNh, _, lNl, lFp, _, _, _,
    _, _, _, _, ⟨_, hFa⟩⟩
  have hF := hFa fiBv.toNat hFi
  rw [← bv64_mul_eq_st fPtr fiBv 128] at hF
  rcases hF with ⟨_, _, hSk32, _, _, _, _, _, _, _, _, _, _, _, _, hRmaj64, hRmin64,
    _, _, lSk, _, _, _, _, _, _, _, _, _, _, _, _, lRmaj, lRmin⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hNlMax : sc.loops.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.1
  have hNfMax : sc.faces.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.2.2.1
  have hFB := bv64_faceBase2 hNvMax hNeMax hNhMax hNlMax
  let baseF : BitVec 64 := (20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
    BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length +
    BitVec.ofNat 64 sc.loops.length * (2 : BitVec 64)
  have hFax2 : (baseF + fiBv * (6 : BitVec 64) + (3 : BitVec 64)).toNat =
      stepFaceAx2Id sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    have h6 : (fiBv * (6 : BitVec 64)).toNat = fiBv.toNat * 6 := by
      rw [BitVec.toNat_mul, show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hA : (baseF + fiBv * (6 : BitVec 64)).toNat =
        stepFaceBase sc.verts.length sc.edges.length sc.hes.length sc.loops.length +
          fiBv.toNat * 6 := by
      rw [bv64_add_toNat_st (by
          rw [hFB, h6]; unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega), hFB, h6]
    unfold stepFaceAx2Id
    rw [bv64_add_toNat_st (by
        rw [hA, show (3 : BitVec 64).toNat = 3 from rfl]
        unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hA, show (3 : BitVec 64).toNat = 3 from rfl]; omega
  have hFsurf : (baseF + fiBv * (6 : BitVec 64) + (3 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepFaceSurfId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    unfold stepFaceSurfId
    rw [bv64_add_toNat_st (by
        rw [hFax2, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepFaceAx2Id stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hFax2, show (1 : BitVec 64).toNat = 1 from rfl]
    unfold stepFaceAx2Id; omega
  have hSkNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind)).toNat =
      (sc.faces[fiBv.toNat]'hFi).surfKind := bv32_zext64_toNat_st _ hSk32
  have hQC : chunkBytesLE (0x0000000000002C27 : BitVec 64).toNat (2 : BitVec 64).toNat =
      asciiBytes "'," := by decide
  have hCm : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat = asciiBytes "," := by
    decide
  have hEnd : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
      asciiBytes ");\n" := by decide
  unfold Func.wp brep_step_emit_face_surf_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lFp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNe); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNh); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNl); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_fr2 hmF lSk); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lRmaj); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lRmin); sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef hmF; intro p1 m1 h1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq1 : (sc.faces[fiBv.toNat]'hFi).surfKind = 1 := by
          have hc : BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 1 :=
            by assumption
          have h := congrArg BitVec.toNat hc; rw [hSkNat] at h; simpa using h
        apply wp_call_put_chunk hChunk h1; intro p2 m2 h2
        apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
        apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
        apply wp_call_put_ref hRef h5; intro p6 m6 h6
        apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
        apply hQ p7 m7; refine thaw_sc2 hmSc ?_
        dsimp only [Arg.val] at h7
        rw [show (baseF + fiBv * 6 + 3).toNat = _ from hFax2,
          show (baseF + fiBv * 6 + 3 + 1).toNat = _ from hFsurf] at h7
        rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
        unfold stepFaceSurfBytes; rw [ite_eq_left hEq1]
        have hP : chunkBytesLE (0x2728454E414C503D : BitVec 64).toNat (8 : BitVec 64).toNat ++
            chunkBytesLE (0x0000000000005F66 : BitVec 64).toNat (2 : BitVec 64).toNat =
            asciiBytes "=PLANE('f_" := by decide
        simpa only [List.append_assoc, hP, hQC, hEnd] using h7
    · ftactic =>
        have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 1 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 1 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hEq2 : (sc.faces[fiBv.toNat]'hFi).surfKind = 2 := by
          have hc : BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 2 :=
            by assumption
          have h := congrArg BitVec.toNat hc; rw [hSkNat] at h; simpa using h
        apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
        apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
        apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
        apply wp_call_put_ref hRef h5; intro p6 m6 h6
        apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
        apply wp_call_put_u64_fixed6 hU64Fix h7; intro p8 m8 h8
        apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
        apply hQ p9 m9; refine thaw_sc2 hmSc ?_
        dsimp only [Arg.val] at h9
        rw [show (baseF + fiBv * 6 + 3).toNat = _ from hFax2,
          show (baseF + fiBv * 6 + 3 + 1).toNat = _ from hFsurf,
          bv64_ofNat_toNat_st hRmaj64] at h9
        rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
        unfold stepFaceSurfBytes; rw [ite_eq_right hNe1, ite_eq_left hEq2]
        have hP : chunkBytesLE (0x52444E494C59433D : BitVec 64).toNat 8 ++
            (chunkBytesLE (0x5255535F4C414349 : BitVec 64).toNat 8 ++
            chunkBytesLE (0x5F66272845434146 : BitVec 64).toNat (8 : BitVec 64).toNat) =
            asciiBytes "=CYLINDRICAL_SURFACE('f_" := by decide
        simpa only [List.append_assoc, hP, hQC, hCm, hEnd] using h9
    · ftactic =>
        have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 1 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 1 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 2 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 2 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hEq3 : (sc.faces[fiBv.toNat]'hFi).surfKind = 3 := by
          have hc : BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 3 :=
            by assumption
          have h := congrArg BitVec.toNat hc; rw [hSkNat] at h; simpa using h
        apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
        apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
        apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
        apply wp_call_put_ref hRef h5; intro p6 m6 h6
        apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
        apply wp_call_put_u64_fixed6 hU64Fix h7; intro p8 m8 h8
        apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
        apply hQ p9 m9; refine thaw_sc2 hmSc ?_
        dsimp only [Arg.val] at h9
        rw [show (baseF + fiBv * 6 + 3).toNat = _ from hFax2,
          show (baseF + fiBv * 6 + 3 + 1).toNat = _ from hFsurf,
          bv64_ofNat_toNat_st hRmaj64] at h9
        rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
        unfold stepFaceSurfBytes; rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_left hEq3]
        have hP : chunkBytesLE (0x434952454850533D : BitVec 64).toNat 8 ++
            (chunkBytesLE (0x41465255535F4C41 : BitVec 64).toNat 8 ++
            chunkBytesLE (0x00005F6627284543 : BitVec 64).toNat (6 : BitVec 64).toNat) =
            asciiBytes "=SPHERICAL_SURFACE('f_" := by decide
        simpa only [List.append_assoc, hP, hQC, hCm, hEnd] using h9
    · ftactic =>
        have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 1 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 1 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 2 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 2 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe3 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 3 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 3 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hEq4 : (sc.faces[fiBv.toNat]'hFi).surfKind = 4 := by
          have hc : BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 4 :=
            by assumption
          have h := congrArg BitVec.toNat hc; rw [hSkNat] at h; simpa using h
        apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
        apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
        apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
        apply wp_call_put_ref hRef h5; intro p6 m6 h6
        apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
        apply wp_call_put_u64_fixed6 hU64Fix h7; intro p8 m8 h8
        apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
        apply wp_call_put_u64_fixed6 hU64Fix h9; intro p10 m10 h10
        apply wp_call_put_chunk hChunk h10; intro p11 m11 h11
        apply hQ p11 m11; refine thaw_sc2 hmSc ?_
        dsimp only [Arg.val] at h11
        rw [show (baseF + fiBv * 6 + 3).toNat = _ from hFax2,
          show (baseF + fiBv * 6 + 3 + 1).toNat = _ from hFsurf,
          bv64_ofNat_toNat_st hRmaj64, bv64_ofNat_toNat_st hRmin64] at h11
        rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
        unfold stepFaceSurfBytes
        rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3, ite_eq_left hEq4]
        have hP : chunkBytesLE (0x4C4143494E4F433D : BitVec 64).toNat 8 ++
            (chunkBytesLE (0x454341465255535F : BitVec 64).toNat 8 ++
            chunkBytesLE (0x000000005F662728 : BitVec 64).toNat (4 : BitVec 64).toNat) =
            asciiBytes "=CONICAL_SURFACE('f_" := by decide
        simpa only [List.append_assoc, hP, hQC, hCm, hEnd] using h11
    · ftactic =>
        have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 1 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 1 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 2 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 2 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe3 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 3 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 3 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe4 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 4 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 4 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hEq5 : (sc.faces[fiBv.toNat]'hFi).surfKind = 5 := by
          have hc : BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 5 :=
            by assumption
          have h := congrArg BitVec.toNat hc; rw [hSkNat] at h; simpa using h
        apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
        apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
        apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
        apply wp_call_put_ref hRef h5; intro p6 m6 h6
        apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
        apply wp_call_put_u64_fixed6 hU64Fix h7; intro p8 m8 h8
        apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
        apply wp_call_put_u64_fixed6 hU64Fix h9; intro p10 m10 h10
        apply wp_call_put_chunk hChunk h10; intro p11 m11 h11
        apply hQ p11 m11; refine thaw_sc2 hmSc ?_
        dsimp only [Arg.val] at h11
        rw [show (baseF + fiBv * 6 + 3).toNat = _ from hFax2,
          show (baseF + fiBv * 6 + 3 + 1).toNat = _ from hFsurf,
          bv64_ofNat_toNat_st hRmaj64, bv64_ofNat_toNat_st hRmin64] at h11
        rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
        unfold stepFaceSurfBytes
        rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3, ite_eq_right hNe4,
          ite_eq_left hEq5]
        have hP : chunkBytesLE (0x4144494F524F543D : BitVec 64).toNat 8 ++
            (chunkBytesLE (0x4341465255535F4C : BitVec 64).toNat 8 ++
            chunkBytesLE (0x0000005F66272845 : BitVec 64).toNat (5 : BitVec 64).toNat) =
            asciiBytes "=TOROIDAL_SURFACE('f_" := by decide
        simpa only [List.append_assoc, hP, hQC, hCm, hEnd] using h11
    · ftactic =>
        have hNe1 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 1 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 1 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe2 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 2 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 2 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe3 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 3 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 3 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe4 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 4 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 4 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        have hNe5 : (sc.faces[fiBv.toNat]'hFi).surfKind ≠ 5 := by
          have hc : ¬ BitVec.setWidth 64
              (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).surfKind) = 5 := by assumption
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSkNat, h]; rfl
        apply wp_call_put_chunk hChunk h1; intro p2 m2 h2
        apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
        apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
        apply hQ p5 m5; refine thaw_sc2 hmSc ?_
        dsimp only [Arg.val] at h5
        rw [show (baseF + fiBv * 6 + 3 + 1).toNat = _ from hFsurf] at h5
        rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi]
        unfold stepFaceSurfBytes
        rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3, ite_eq_right hNe4,
          ite_eq_right hNe5]
        have hP : chunkBytesLE (0x454341465255533D : BitVec 64).toNat (8 : BitVec 64).toNat ++
            chunkBytesLE (0x000000005F662728 : BitVec 64).toNat (4 : BitVec 64).toNat =
            asciiBytes "=SURFACE('f_" := by decide
        have hSE : chunkBytesLE (0x000000000A3B2927 : BitVec 64).toNat (4 : BitVec 64).toNat =
            asciiBytes "');\n" := by decide
        simpa only [List.append_assoc, hP, hSE] using h5

#assert_std3 brep_step_emit_face_surf_wp

/-- 25. `brep_step_emit_face_one_wp`. -/
public theorem brep_step_emit_face_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hBool : Γ.Has "brep_step_put_bool" brepStepPutBoolSpec)
    (hFrame : Γ.Has "brep_step_emit_face_frame" brepStepEmitFaceFrameSpec)
    (hSurf : Γ.Has "brep_step_emit_face_surf" brepStepEmitFaceSurfSpec) :
    ∀ xs m Q X, brepStepEmitFaceOneSpec xs m Q X →
      Func.wp Γ brep_step_emit_face_one.body xs m Q X := by
  dsimp [brep_step_emit_face_one]
  rintro ⟨descPtr, fiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hFi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := freeze_sc2 hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, _, _, _, fPtr, _, lNv, _, lNe, _, lNh, _, lNl, lFp, _, _, _,
    _, _, _, _, ⟨_, hFa⟩⟩
  have hF := hFa fiBv.toNat hFi
  rw [← bv64_mul_eq_st fPtr fiBv 128] at hF
  rcases hF with ⟨_, _, _, hOri32, hLs32, hLc32, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, lOri, lLs, lLc, _, _, _, _, _, _, _, _, _, _, _⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hNlMax : sc.loops.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.1
  have hNfMax : sc.faces.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.2.2.1
  have hFcV := hValid.1.2.2.2 fiBv.toNat hFi
  dsimp only at hFcV
  have hLB := bv64_loopBase2 hNvMax hNeMax hNhMax
  have hFB := bv64_faceBase2 hNvMax hNeMax hNhMax hNlMax
  let baseL : BitVec 64 := (20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
    BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length
  let baseF : BitVec 64 := baseL + BitVec.ofNat 64 sc.loops.length * (2 : BitVec 64)
  have hFsurf : (baseF + fiBv * (6 : BitVec 64) + (4 : BitVec 64)).toNat =
      stepFaceSurfId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    have h6 : (fiBv * (6 : BitVec 64)).toNat = fiBv.toNat * 6 := by
      rw [BitVec.toNat_mul, show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hA : (baseF + fiBv * (6 : BitVec 64)).toNat =
        stepFaceBase sc.verts.length sc.edges.length sc.hes.length sc.loops.length +
          fiBv.toNat * 6 := by
      rw [bv64_add_toNat_st (by
          rw [hFB, h6]; unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega), hFB, h6]
    unfold stepFaceSurfId
    rw [bv64_add_toNat_st (by
        rw [hA, show (4 : BitVec 64).toNat = 4 from rfl]
        unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hA, show (4 : BitVec 64).toNat = 4 from rfl]; omega
  have hFaf : (baseF + fiBv * (6 : BitVec 64) + (4 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepFaceAfId sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat := by
    unfold stepFaceAfId
    rw [bv64_add_toNat_st (by
        rw [hFsurf, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepFaceSurfId stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hFsurf, show (1 : BitVec 64).toNat = 1 from rfl]
    unfold stepFaceSurfId; omega
  have hLsNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).loopStart)).toNat =
      (sc.faces[fiBv.toNat]'hFi).loopStart := bv32_zext64_toNat_st _ hLs32
  have hLcNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).loopCnt)).toNat =
      (sc.faces[fiBv.toNat]'hFi).loopCnt := bv32_zext64_toNat_st _ hLc32
  have hOriNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).orient)).toNat =
      (sc.faces[fiBv.toNat]'hFi).orient := bv32_zext64_toNat_st _ hOri32
  have hmRest := thaw_sc2 hmSc hmF
  unfold Func.wp brep_step_emit_face_one_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lFp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNe); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNh); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNl); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_fr2 hmF lLs); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_fr2 hmF lLc); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_fr2 hmF lOri); sym => fsteps_nogrp; ftactic =>
  apply wp_call_emit_face_frame hFrame hValid hFi hmRest; intro p1 m1 h1
  apply wp_call_emit_face_surf hSurf hValid hFi h1; intro p2 m2 h2
  have h2' : (StepBufState bufPtr capBv.toNat p2
      (emitted ++
        stepFaceFrameBytes sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
          (sc.faces.getD fiBv.toNat default) ++
        stepFaceSurfBytes sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
          (sc.faces.getD fiBv.toNat default)) ⋆
      (StepSceneAt descPtr sc ⋆ R)) m2 := by fperm h2
  apply wp_call_put_ref hRef h2'; intro p3 m3 h3
  apply wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
  apply wp_call_put_u64 hU64 h5; intro p6 m6 h6
  apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
  dsimp only [Arg.val] at h7
  rw [show (baseF + fiBv * 6 + 4 + 1).toNat = _ from hFaf] at h7
  have hC1 : chunkBytesLE (0x45434E415644413D : BitVec 64).toNat 8 ++
      (chunkBytesLE (0x2728454341465F44 : BitVec 64).toNat 8 ++
      chunkBytesLE (0x00000000005F6661 : BitVec 64).toNat (3 : BitVec 64).toNat) =
      asciiBytes "=ADVANCED_FACE('af_" := by decide
  have hC2 : chunkBytesLE (0x0000000000282C27 : BitVec 64).toNat (3 : BitVec 64).toNat =
      asciiBytes "',(" := by decide
  let preAf : List UInt8 := emitted ++
    stepFaceFrameBytes sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
      (sc.faces.getD fiBv.toNat default) ++
    stepFaceSurfBytes sc.verts.length sc.edges.length sc.hes.length sc.loops.length fiBv.toNat
      (sc.faces.getD fiBv.toNat default) ++
    stepRefBytes (stepFaceAfId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
      fiBv.toNat) ++
    asciiBytes "=ADVANCED_FACE('af_" ++ decNatBytes fiBv.toNat ++ asciiBytes "',("
  have h7' : (StepBufState bufPtr capBv.toNat p7 preAf ⋆ (StepSceneAt descPtr sc ⋆ R)) m7 := by
    dsimp only [preAf]; simpa only [List.append_assoc, hC1, hC2] using h7
  let fbStart : Nat :=
    stepFbId sc.verts.length sc.edges.length sc.hes.length (sc.faces[fiBv.toNat]'hFi).loopStart
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, k, ()) ml =>
          k.toNat ≤ (sc.faces[fiBv.toNat]'hFi).loopCnt ∧
          (StepBufState bufPtr capBv.toNat pos
            (preAf ++ stepIdSeqBytes fbStart 2 k.toNat) ⋆ (StepSceneAt descPtr sc ⋆ R)) ml)
        (μ := fun (_, k, ()) => (sc.faces[fiBv.toNat]'hFi).loopCnt - k.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepIdSeqBytes, stepRangeBytes] using h7'
      · rename_i ml ih hkLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < (sc.faces[fiBv.toNat]'hFi).loopCnt := by omega
              have hk1 : (k + 1).toNat = k.toNat + 1 :=
                bv64_add_toNat_st (by change k.toNat + 1 < 2 ^ 64; omega)
              apply wp_join_group (ts := [i64])
                (P := fun (posJ, ()) mlJ =>
                  (StepBufState bufPtr capBv.toNat posJ
                    (preAf ++ stepIdSeqBytes fbStart 2 k.toNat ++
                      (if k.toNat = 0 then [] else asciiBytes ",")) ⋆
                    (StepSceneAt descPtr sc ⋆ R)) mlJ)
              · rintro _Jk ⟨posJ, ⟨⟩⟩ mlJ hmJ
                dsimp only [Blocks.get]
                sym => fsteps_nogrp; ftactic =>
                apply wp_call_put_ref hRef hmJ; intro posR mR hmR
                have hIdK : (baseL +
                    (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).loopStart) +
                      k) * (2 : BitVec 64) + (1 : BitVec 64)).toNat = fbStart + 2 * k.toNat := by
                  have hSum : (BitVec.setWidth 64
                      (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).loopStart) + k).toNat =
                      (sc.faces[fiBv.toNat]'hFi).loopStart + k.toNat := by
                    rw [bv64_add_toNat_st (by rw [hLsNat]; omega), hLsNat]
                  have h2 : ((BitVec.setWidth 64
                      (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).loopStart) + k) *
                      (2 : BitVec 64)).toNat =
                      ((sc.faces[fiBv.toNat]'hFi).loopStart + k.toNat) * 2 := by
                    rw [BitVec.toNat_mul, hSum, show (2 : BitVec 64).toNat = 2 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hA : (baseL + (BitVec.setWidth 64
                      (BitVec.ofNat 32 (sc.faces[fiBv.toNat]'hFi).loopStart) + k) *
                      (2 : BitVec 64)).toNat =
                      stepLoopBase sc.verts.length sc.edges.length sc.hes.length +
                        ((sc.faces[fiBv.toNat]'hFi).loopStart + k.toNat) * 2 := by
                    rw [bv64_add_toNat_st (by
                        rw [hLB, h2]; unfold stepLoopBase stepHeBase stepEdgeBase; omega), hLB, h2]
                  dsimp only [fbStart]; unfold stepFbId
                  rw [bv64_add_toNat_st (by
                      rw [hA, show (1 : BitVec 64).toNat = 1 from rfl]
                      unfold stepLoopBase stepHeBase stepEdgeBase; omega),
                    hA, show (1 : BitVec 64).toNat = 1 from rfl]; omega
                dsimp only [Arg.val] at hmR
                rw [show (baseL + (BitVec.setWidth 64 (BitVec.ofNat 32
                    (sc.faces[fiBv.toNat]'hFi).loopStart) + k) * 2 + 1).toNat = _ from hIdK] at hmR
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change (sc.faces[fiBv.toNat]'hFi).loopCnt - (k + 1).toNat <
                        (sc.faces[fiBv.toNat]'hFi).loopCnt - k.toNat; omega
                  · ftactic =>
                      refine ⟨by omega, ?_⟩
                      rw [hk1]
                      unfold stepIdSeqBytes at hmR ⊢
                      rw [stepRangeBytes_succ]
                      simpa only [List.append_assoc] using hmR
              · intro Jk hJk
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkNe0 : k.toNat ≠ 0 := by
                        have hc : k ≠ 0 := by assumption
                        intro h0; exact hc (BitVec.eq_of_toNat_eq (by simpa using h0))
                      apply wp_call_put_chunk hChunk hmL; intro pC mC hC
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          dsimp only [Arg.val] at hC
                          have hCm : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat =
                              asciiBytes "," := by decide
                          rw [ite_eq_right hkNe0, ← hCm]; exact hC
                  · ftactic =>
                      have hkEq0 : k.toNat = 0 := by
                        have hc : k = 0 := by assumption
                        rw [hc]; rfl
                      rw [ite_eq_left hkEq0, List.append_nil]; exact hmL
          · ftactic =>
              have hkEnd : k.toNat = (sc.faces[fiBv.toNat]'hFi).loopCnt := by omega
              rw [hkEnd] at hmL
              apply wp_call_put_chunk hChunk hmL; intro p8 m8 h8
              apply wp_call_put_ref hRef h8; intro p9 m9 h9
              apply wp_call_put_chunk hChunk h9; intro p10 m10 h10
              apply wp_call_put_bool hBool h10; intro p11 m11 h11
              apply wp_call_put_chunk hChunk h11; intro p12 m12 h12
              apply hQ p12 m12
              dsimp only [Arg.val] at h12
              rw [show (baseF + fiBv * 6 + 4).toNat = _ from hFsurf, hOriNat] at h12
              have hRC : chunkBytesLE (0x0000000000002C29 : BitVec 64).toNat
                  (2 : BitVec 64).toNat = asciiBytes ")," := by decide
              have hCm : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat =
                  asciiBytes "," := by decide
              have hEnd : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat
                  (3 : BitVec 64).toNat = asciiBytes ");\n" := by decide
              have h12' : (StepBufState bufPtr capBv.toNat p12
                  (emitted ++ stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
                    sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
                  (StepSceneAt descPtr sc ⋆ R)) m12 := by
                dsimp only [preAf, fbStart] at h12
                rw [getD_eq_getElem_step sc.faces fiBv.toNat hFi] at h12 ⊢
                unfold stepFaceOneBytes
                simpa only [List.append_assoc, hRC, hCm, hEnd] using h12
              fperm h12'

#assert_std3 brep_step_emit_face_one_wp

/-- 26. `brep_step_emit_faces_wp`. -/
public theorem brep_step_emit_faces_wp (Γ : Env)
    (hOne : Γ.Has "brep_step_emit_face_one" brepStepEmitFaceOneSpec) :
    ∀ xs m Q X, brepStepEmitFacesSpec xs m Q X →
      Func.wp Γ brep_step_emit_faces.body xs m Q X := by
  dsimp [brep_step_emit_faces]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := freeze_sc2 hm
  have hmSc' := hmSc; rcases hmSc' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lNf, _, _,
    _, _, _, _, ⟨hFl, _⟩⟩
  have hNfLoad := load_fr2 hmF lNf
  have hmRest := thaw_sc2 hmSc hmF
  unfold Func.wp brep_step_emit_faces_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st hNfLoad
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, i, ()) ml =>
          i.toNat ≤ sc.faces.length ∧
          (StepBufState bufPtr capBv.toNat pos
            (emitted ++ stepRangeBytes i.toNat
              (fun k => stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
                sc.loops.length k (sc.faces.getD k default))) ⋆
            StepSceneAt descPtr sc ⋆ R) ml)
        (μ := fun (_, i, ()) => sc.faces.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepRangeBytes] using hmRest
      · rename_i ml ih hiLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < sc.faces.length := by omega
              apply wp_call_emit_face_one hOne hValid hiLt hmL
              intro pos' m' hm'
              have hStep : emitted ++
                  stepRangeBytes i.toNat
                    (fun k => stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
                      sc.loops.length k (sc.faces.getD k default)) ++
                  stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length sc.loops.length
                    i.toNat (sc.faces.getD i.toNat default) =
                  emitted ++ stepRangeBytes (i.toNat + 1)
                    (fun k => stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
                      sc.loops.length k (sc.faces.getD k default)) := by
                rw [List.append_assoc, ← stepRangeBytes_succ]
              rw [hStep] at hm'
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : pos' = stepOvf := by assumption
                    subst hOvf
                    unfold stepFacesBytes
                    exact ovf_range2 (by omega) hm'
                · ftactic =>
                    change sc.faces.length - (i + 1).toNat < sc.faces.length - i.toNat; omega
                · ftactic =>
                    refine ⟨by omega, ?_⟩
                    rw [hi1]; exact hm'
          · ftactic =>
              have hiEnd : i.toNat = sc.faces.length := by omega
              rw [hiEnd] at hmL
              exact hmL

#assert_std3 brep_step_emit_faces_wp

/-! ## 3. Shells Emitters (`27`–`28`) -/

/-- 27. `brep_step_emit_shell_one_wp`. -/
public theorem brep_step_emit_shell_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec) :
    ∀ xs m Q X, brepStepEmitShellOneSpec xs m Q X →
      Func.wp Γ brep_step_emit_shell_one.body xs m Q X := by
  dsimp [brep_step_emit_shell_one]
  rintro ⟨descPtr, siBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hSi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := freeze_sc2 hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, _, _, _, fPtr, _, lNv, _, lNe, _, lNh, _, lNl, lFp, lNf, _, _,
    _, _, _, _, ⟨hFl, hFa⟩⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hNlMax : sc.loops.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.1
  have hNfMax : sc.faces.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.2.2.1
  have hNsMax : sc.nSheets ≤ stepMaxCount :=
    hValid.1.1.1.2.2.2.2.2.2.2.2.2.2.2
  have hFB := bv64_faceBase2 hNvMax hNeMax hNhMax hNlMax
  have hSB := bv64_shellBase2 hNvMax hNeMax hNhMax hNlMax hNfMax
  let baseF : BitVec 64 := (20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
    BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length +
    BitVec.ofNat 64 sc.loops.length * (2 : BitVec 64)
  let baseS : BitVec 64 := baseF + BitVec.ofNat 64 sc.faces.length * (6 : BitVec 64)
  have hCsId : (baseS + siBv * (2 : BitVec 64)).toNat =
      stepCsId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
        sc.faces.length siBv.toNat := by
    have h2 : (siBv * (2 : BitVec 64)).toNat = siBv.toNat * 2 := by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold stepCsId
    rw [bv64_add_toNat_st (by
        rw [hSB, h2]
        unfold stepShellBase stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hSB, h2]; omega
  have hMsbId : (baseS + siBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepMsbId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
        sc.faces.length siBv.toNat := by
    unfold stepMsbId
    rw [bv64_add_toNat_st (by
        rw [hCsId, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepCsId stepShellBase stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hCsId, show (1 : BitVec 64).toNat = 1 from rfl]; rfl
  unfold Func.wp brep_step_emit_shell_one_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lFp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNe); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNh); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNl); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_fr2 hmF lNf); sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef hmF; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
  apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
  apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
  dsimp only [Arg.val] at h5
  rw [show (baseS + siBv * 2).toNat = _ from hCsId] at h5
  have hC1 : chunkBytesLE (0x5F4445534F4C433D : BitVec 64).toNat 8 ++
      (chunkBytesLE (0x7327284C4C454853 : BitVec 64).toNat 8 ++
      chunkBytesLE (0x0000005F74656568 : BitVec 64).toNat (5 : BitVec 64).toNat) =
      asciiBytes "=CLOSED_SHELL('sheet_" := by decide
  have hC2 : chunkBytesLE (0x0000000000282C27 : BitVec 64).toNat (3 : BitVec 64).toNat =
      asciiBytes "',(" := by decide
  let preCs : List UInt8 := emitted ++
    stepRefBytes (stepCsId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
      sc.faces.length siBv.toNat) ++
    asciiBytes "=CLOSED_SHELL('sheet_" ++ decNatBytes siBv.toNat ++ asciiBytes "',("
  have h5' : (StepBufState bufPtr capBv.toNat p5 preCs ⋆ (Eq mSc ⋆ R)) m5 := by
    dsimp only [preCs]; simpa only [List.append_assoc, hC1, hC2] using h5
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, first, f, ()) ml =>
          f.toNat ≤ sc.faces.length ∧
          first = (if (stepShellFaceRefsAux sc siBv.toNat f.toNat).2 then 1#64 else 0#64) ∧
          (StepBufState bufPtr capBv.toNat pos
            (preCs ++ (stepShellFaceRefsAux sc siBv.toNat f.toNat).1) ⋆ (Eq mSc ⋆ R)) ml)
        (μ := fun (_, _, f, ()) => sc.faces.length - f.toNat)
      · fjump
        refine ⟨Nat.zero_le _, rfl, ?_⟩
        simpa [stepShellFaceRefsAux] using h5'
      · rename_i ml ih hfLe hFirst hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hfLt : f.toNat < sc.faces.length := by omega
              have hF := hFa f.toNat hfLt
              rw [← bv64_mul_eq_st fPtr f 128] at hF
              rcases hF with ⟨_, hSid32, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, lSid, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
              have hSidNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (sc.faces[f.toNat]'hfLt).sheetId)).toNat =
                  (sc.faces[f.toNat]'hfLt).sheetId := bv32_zext64_toNat_st _ hSid32
              have hf1 : (f + 1).toNat = f.toNat + 1 :=
                bv64_add_toNat_st (by change f.toNat + 1 < 2 ^ 64; omega)
              apply wp_join_group (ts := [i64, i64])
                (P := fun (posJ, firstJ, ()) mlJ =>
                  firstJ = (if (stepShellFaceRefsAux sc siBv.toNat (f.toNat + 1)).2
                    then 1#64 else 0#64) ∧
                  (StepBufState bufPtr capBv.toNat posJ
                    (preCs ++ (stepShellFaceRefsAux sc siBv.toNat (f.toNat + 1)).1) ⋆
                    (Eq mSc ⋆ R)) mlJ)
              · rintro _Jf ⟨posJ, firstJ, ⟨⟩⟩ mlJ ⟨hFJ, hmJ⟩
                dsimp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change sc.faces.length - (f + 1).toNat < sc.faces.length - f.toNat; omega
                  · ftactic =>
                      refine ⟨by omega, ?_, ?_⟩
                      · rw [hf1]; exact hFJ
                      · rw [hf1]; exact hmJ
              · intro Jf hJf
                sym => fsteps_nogrp; ftactic =>
                apply wp_load32_st (load_fr2 hmL lSid)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                          have hMatch : (sc.faces[f.toNat]'hfLt).sheetId = siBv.toNat := by
                            have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                (sc.faces[f.toNat]'hfLt).sheetId) = siBv := by assumption
                            have h := congrArg BitVec.toNat hc
                            rwa [hSidNat] at h
                          apply wp_join_group (ts := [i64])
                            (P := fun (posC, ()) mlC =>
                              (StepBufState bufPtr capBv.toNat posC
                                (preCs ++ (stepShellFaceRefsAux sc siBv.toNat f.toNat).1 ++
                                  (if (stepShellFaceRefsAux sc siBv.toNat f.toNat).2 then []
                                   else asciiBytes ",")) ⋆ (Eq mSc ⋆ R)) mlC)
                          · rintro _Jc ⟨posC, ⟨⟩⟩ mlC hmC
                            dsimp only [Blocks.get]
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_call_put_ref hRef hmC; intro posR mR hmR
                            have hAfF : (baseF + f * (6 : BitVec 64) + (5 : BitVec 64)).toNat =
                                stepFaceAfId sc.verts.length sc.edges.length sc.hes.length
                                  sc.loops.length f.toNat := by
                              have h6 : (f * (6 : BitVec 64)).toNat = f.toNat * 6 := by
                                rw [BitVec.toNat_mul, show (6 : BitVec 64).toNat = 6 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              have hA : (baseF + f * (6 : BitVec 64)).toNat =
                                  stepFaceBase sc.verts.length sc.edges.length sc.hes.length
                                    sc.loops.length + f.toNat * 6 := by
                                rw [bv64_add_toNat_st (by
                                    rw [hFB, h6]
                                    unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase
                                    omega),
                                  hFB, h6]
                              unfold stepFaceAfId
                              rw [bv64_add_toNat_st (by
                                  rw [hA, show (5 : BitVec 64).toNat = 5 from rfl]
                                  unfold stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
                                hA, show (5 : BitVec 64).toNat = 5 from rfl]; omega
                            dsimp only [Arg.val] at hmR
                            rw [show (baseF + f * 6 + 5).toNat = _ from hAfF] at hmR
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨?_, ?_⟩
                                · simp only [stepShellFaceRefsAux,
                                    getD_eq_getElem_step sc.faces f.toNat hfLt, hMatch, ↓reduceIte]
                                  rfl
                                · simp only [stepShellFaceRefsAux,
                                    getD_eq_getElem_step sc.faces f.toNat hfLt, hMatch, ↓reduceIte]
                                  simpa only [List.append_assoc] using hmR
                          · intro Jc hJc
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hNotF : (stepShellFaceRefsAux sc siBv.toNat f.toNat).2 =
                                      false := by
                                    have hc : first = 0 := by assumption
                                    rw [hFirst] at hc
                                    cases hb : (stepShellFaceRefsAux sc siBv.toNat f.toNat).2
                                    · rfl
                                    · rw [hb] at hc; exact absurd hc (by decide)
                                  apply wp_call_put_chunk hChunk hmL; intro pC mC hC
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      dsimp only [Arg.val] at hC
                                      have hCm : chunkBytesLE (44 : BitVec 64).toNat
                                          (1 : BitVec 64).toNat = asciiBytes "," := by decide
                                      simpa only [hNotF, Bool.false_eq_true, ↓reduceIte, hCm]
                                        using hC
                              · ftactic =>
                                  have hIsT : (stepShellFaceRefsAux sc siBv.toNat f.toNat).2 =
                                      true := by
                                    have hc : first ≠ 0 := by assumption
                                    rw [hFirst] at hc
                                    cases hb : (stepShellFaceRefsAux sc siBv.toNat f.toNat).2
                                    · rw [hb] at hc; exact absurd rfl hc
                                    · rfl
                                  simpa only [hIsT, ↓reduceIte, List.append_nil] using hmL
                  · ftactic =>
                      have hNoMatch : (sc.faces[f.toNat]'hfLt).sheetId ≠ siBv.toNat := by
                        have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                            (sc.faces[f.toNat]'hfLt).sheetId) = siBv := by assumption
                        intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hSidNat, h]
                      refine ⟨?_, ?_⟩
                      · simp only [stepShellFaceRefsAux,
                          getD_eq_getElem_step sc.faces f.toNat hfLt, hNoMatch, ↓reduceIte]
                        exact hFirst
                      · simp only [stepShellFaceRefsAux,
                          getD_eq_getElem_step sc.faces f.toNat hfLt, hNoMatch, ↓reduceIte]
                        exact hmL
          · ftactic =>
              have hfEnd : f.toNat = sc.faces.length := by omega
              rw [hfEnd] at hmL
              apply wp_call_put_chunk hChunk hmL; intro p6 m6 h6
              apply wp_call_put_ref hRef h6; intro p7 m7 h7
              apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
              apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
              apply wp_call_put_chunk hChunk h9; intro p10 m10 h10
              apply wp_call_put_u64 hU64 h10; intro p11 m11 h11
              apply wp_call_put_chunk hChunk h11; intro p12 m12 h12
              apply wp_call_put_ref hRef h12; intro p13 m13 h13
              apply wp_call_put_chunk hChunk h13; intro p14 m14 h14
              apply hQ p14 m14
              refine thaw_sc2 hmSc ?_
              dsimp only [Arg.val] at h14
              rw [show (baseS + siBv * 2).toNat = _ from hCsId,
                show (baseS + siBv * 2 + 1).toNat = _ from hMsbId] at h14
              have hEnd2 : chunkBytesLE (0x000000000A3B2929 : BitVec 64).toNat
                  (4 : BitVec 64).toNat = asciiBytes "));\n" := by decide
              have hMsb : chunkBytesLE (0x4C4F46494E414D3D : BitVec 64).toNat 8 ++
                  (chunkBytesLE (0x5F44494C4F535F44 : BitVec 64).toNat 8 ++
                  (chunkBytesLE (0x6F73272850455242 : BitVec 64).toNat (8 : BitVec 64).toNat ++
                  chunkBytesLE (0x000000005F64696C : BitVec 64).toNat (4 : BitVec 64).toNat)) =
                  asciiBytes "=MANIFOLD_SOLID_BREP('solid_" := by decide
              have hQC : chunkBytesLE (0x0000000000002C27 : BitVec 64).toNat
                  (2 : BitVec 64).toNat = asciiBytes "'," := by decide
              have hEnd : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat
                  (3 : BitVec 64).toNat = asciiBytes ");\n" := by decide
              dsimp only [preCs] at h14
              unfold stepShellOneBytes
              simpa only [List.append_assoc, hEnd2, hMsb, hQC, hEnd] using h14

#assert_std3 brep_step_emit_shell_one_wp

/-- 28. `brep_step_emit_shells_wp` (all `CLOSED_SHELL` + `MSB` pairs + `ABSR` + `SDR` roots). -/
public theorem brep_step_emit_shells_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hOne : Γ.Has "brep_step_emit_shell_one" brepStepEmitShellOneSpec) :
    ∀ xs m Q X, brepStepEmitShellsSpec xs m Q X →
      Func.wp Γ brep_step_emit_shells.body xs m Q X := by
  dsimp [brep_step_emit_shells]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := freeze_sc2 hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨hNs64, _, _, _, _, _, _, _, lNv, _, lNe, _, lNh, _, lNl, _, lNf, lNs, _,
    _, _, _, _, _⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hNlMax : sc.loops.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.1
  have hNfMax : sc.faces.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.2.2.1
  have hNsMax : sc.nSheets ≤ stepMaxCount :=
    hValid.1.1.1.2.2.2.2.2.2.2.2.2.2.2
  have hSB := bv64_shellBase2 hNvMax hNeMax hNhMax hNlMax hNfMax
  let baseS : BitVec 64 := (20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
    BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length +
    BitVec.ofNat 64 sc.loops.length * (2 : BitVec 64) +
    BitVec.ofNat 64 sc.faces.length * (6 : BitVec 64)
  have hAbsrId : (baseS + BitVec.ofNat 64 sc.nSheets * (2 : BitVec 64)).toNat =
      stepAbsrId sc.verts.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
        sc.nSheets := by
    have h2 : (BitVec.ofNat 64 sc.nSheets * (2 : BitVec 64)).toNat = sc.nSheets * 2 := by
      rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
        show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold stepAbsrId
    rw [bv64_add_toNat_st (by
        rw [hSB, h2]
        unfold stepShellBase stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hSB, h2]; omega
  have hSdrId : (baseS + BitVec.ofNat 64 sc.nSheets * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepSdrId sc.verts.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
        sc.nSheets := by
    unfold stepSdrId
    rw [bv64_add_toNat_st (by
        rw [hAbsrId, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepAbsrId stepShellBase stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega),
      hAbsrId, show (1 : BitVec 64).toNat = 1 from rfl]
  have hNsLoad := load_fr2 hmF lNs
  have hmRest := thaw_sc2 hmSc hmF
  unfold Func.wp brep_step_emit_shells_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st hNsLoad
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, i, ()) ml =>
          i.toNat ≤ sc.nSheets ∧
          (StepBufState bufPtr capBv.toNat pos
            (emitted ++ stepRangeBytes i.toNat (fun k => stepShellOneBytes sc k)) ⋆
            StepSceneAt descPtr sc ⋆ R) ml)
        (μ := fun (_, i, ()) => sc.nSheets - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepRangeBytes] using hmRest
      · rename_i ml ih hiLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < sc.nSheets := by omega
              apply wp_call_emit_shell_one hOne hValid hiLt hmL
              intro pos' m' hm'
              have hStep : emitted ++
                  stepRangeBytes i.toNat (fun k => stepShellOneBytes sc k) ++
                  stepShellOneBytes sc i.toNat =
                  emitted ++ stepRangeBytes (i.toNat + 1) (fun k => stepShellOneBytes sc k) := by
                rw [List.append_assoc, ← stepRangeBytes_succ]
              rw [hStep] at hm'
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : pos' = stepOvf := by assumption
                    subst hOvf
                    have hR1 := ovf_range2 (by omega : i.toNat + 1 ≤ sc.nSheets) hm'
                    have hR2 : (StepBufState bufPtr capBv.toNat stepOvf
                        (emitted ++ stepRangeBytes sc.nSheets (fun k => stepShellOneBytes sc k)) ⋆
                        (StepSceneAt descPtr sc ⋆ R)) m' := by fperm hR1
                    have hR3 := stepBufState_ovf_append (xs := stepAbsrSdrBytes sc) hR2
                    unfold stepShellsBytes
                    rw [List.append_assoc] at hR3
                    fperm hR3
                · ftactic =>
                    change sc.nSheets - (i + 1).toNat < sc.nSheets - i.toNat; omega
                · ftactic =>
                    refine ⟨by omega, ?_⟩
                    rw [hi1]; exact hm'
          · ftactic =>
              have hiEnd : i.toNat = sc.nSheets := by omega
              rw [hiEnd] at hmL
              obtain ⟨mSc2, hmSc2, hmF2⟩ := freeze_sc2 hmL
              have hmSc2' := hmSc2
              rcases hmSc2' with ⟨_, _, _, _, _, _, _, _, lNv2, _, lNe2, _, lNh2, _, lNl2, _,
                lNf2, _, _, _, _, _, _, _⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_load64_st (load_fr2 hmF2 lNv2); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_st (load_fr2 hmF2 lNe2); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_st (load_fr2 hmF2 lNh2); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_st (load_fr2 hmF2 lNl2); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_st (load_fr2 hmF2 lNf2); sym => fsteps_nogrp; ftactic =>
              apply wp_call_put_ref hRef hmF2; intro p1 m1 h1
              apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
              apply wp_call_put_str16 hStr16 h2; intro p3 m3 h3
              apply wp_call_put_chunk hChunk h3; intro p4 m4 h4
              apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
              let preAbsr : List UInt8 :=
                emitted ++ stepRangeBytes sc.nSheets (fun s => stepShellOneBytes sc s) ++
                stepRefBytes (stepAbsrId sc.verts.length sc.edges.length sc.hes.length
                  sc.loops.length sc.faces.length sc.nSheets) ++
                asciiBytes "=ADVANCED_BREP_SHAPE_REPRESENTATION('brep',(#17"
              have h5' : (StepBufState bufPtr capBv.toNat p5 preAbsr ⋆ (Eq mSc2 ⋆ R)) m5 := by
                dsimp only [Arg.val] at h5
                rw [show (baseS + BitVec.ofNat 64 sc.nSheets * 2).toNat = _ from hAbsrId] at h5
                have hAP := chunk_absr_pre_eq
                dsimp only [preAbsr]
                simpa only [List.append_assoc, ← hAP] using h5
              let fMsb : Nat → List UInt8 := fun k =>
                asciiBytes "," ++ stepRefBytes (stepMsbId sc.verts.length sc.edges.length
                  sc.hes.length sc.loops.length sc.faces.length k)
              sym =>
                fsteps_nogrp
                ftactic =>
                  floop_inv
                    (inv := fun (posK, k, ()) mlK =>
                      k.toNat ≤ sc.nSheets ∧
                      (StepBufState bufPtr capBv.toNat posK
                        (preAbsr ++ stepRangeBytes k.toNat fMsb) ⋆ (Eq mSc2 ⋆ R)) mlK)
                    (μ := fun (_, k, ()) => sc.nSheets - k.toNat)
                  · fjump
                    refine ⟨Nat.zero_le _, ?_⟩
                    simpa [stepRangeBytes] using h5'
                  · rename_i mlK ihK hkLe hmLK
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : k.toNat < sc.nSheets := by omega
                          apply wp_call_put_chunk hChunk hmLK; intro pC mC hC
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_put_ref hRef hC; intro pR mR hR
                          have hMsbK : (baseS + k * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
                              stepMsbId sc.verts.length sc.edges.length sc.hes.length
                                sc.loops.length sc.faces.length k.toNat := by
                            have h2k : (k * (2 : BitVec 64)).toNat = k.toNat * 2 := by
                              rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hA : (baseS + k * (2 : BitVec 64)).toNat =
                                stepShellBase sc.verts.length sc.edges.length sc.hes.length
                                  sc.loops.length sc.faces.length + k.toNat * 2 := by
                              rw [bv64_add_toNat_st (by
                                  rw [hSB, h2k]; unfold stepShellBase stepFaceBase stepLoopBase
                                    stepHeBase stepEdgeBase; omega), hSB, h2k]
                            unfold stepMsbId
                            rw [bv64_add_toNat_st (by
                                rw [hA, show (1 : BitVec 64).toNat = 1 from rfl]
                                unfold stepShellBase stepFaceBase stepLoopBase stepHeBase
                                  stepEdgeBase; omega),
                              hA, show (1 : BitVec 64).toNat = 1 from rfl]; omega
                          have hCm : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat =
                              asciiBytes "," := by decide
                          have hR' : (StepBufState bufPtr capBv.toNat pR
                              (preAbsr ++ stepRangeBytes (k.toNat + 1) fMsb) ⋆
                              (Eq mSc2 ⋆ R)) mR := by
                            dsimp only [Arg.val] at hR
                            rw [show (baseS + k * 2 + 1).toNat = _ from hMsbK, hCm] at hR
                            rw [stepRangeBytes_succ]
                            dsimp only [fMsb]
                            simpa only [List.append_assoc] using hR
                          have hk1 : (k + 1).toNat = k.toNat + 1 :=
                            bv64_add_toNat_st (by change k.toNat + 1 < 2 ^ 64; omega)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hOvf : pR = stepOvf := by assumption
                                subst hOvf
                                obtain ⟨rest, hEq⟩ :=
                                  range_pref2 (by omega : k.toNat + 1 ≤ sc.nSheets) fMsb
                                have hS2 : (StepBufState bufPtr capBv.toNat stepOvf
                                    (preAbsr ++ stepRangeBytes sc.nSheets fMsb) ⋆
                                    (Eq mSc2 ⋆ R)) mR := by
                                  rw [hEq, ← List.append_assoc]
                                  exact stepBufState_ovf_append (xs := rest) hR'
                                let tailBytes : List UInt8 :=
                                  asciiBytes "),#13);\n" ++
                                  stepRefBytes (stepSdrId sc.verts.length sc.edges.length
                                    sc.hes.length sc.loops.length sc.faces.length sc.nSheets) ++
                                  asciiBytes "=SHAPE_DEFINITION_REPRESENTATION(#8," ++
                                  stepRefBytes (stepAbsrId sc.verts.length sc.edges.length
                                    sc.hes.length sc.loops.length sc.faces.length sc.nSheets) ++
                                  asciiBytes ");\n"
                                have hS3 := stepBufState_ovf_append (xs := tailBytes) hS2
                                refine thaw_sc2 hmSc2 ?_
                                change (StepBufState bufPtr capBv.toNat stepOvf
                                  (emitted ++ stepShellsBytes sc) ⋆ (Eq mSc2 ⋆ R)) mR
                                unfold stepShellsBytes stepAbsrSdrBytes
                                dsimp only [preAbsr, fMsb, tailBytes] at hS3
                                simpa only [List.append_assoc] using hS3
                            · ftactic =>
                                change sc.nSheets - (k + 1).toNat < sc.nSheets - k.toNat; omega
                            · ftactic =>
                                refine ⟨by omega, ?_⟩
                                rw [hk1]; exact hR'
                      · ftactic =>
                          have hkEnd : k.toNat = sc.nSheets := by omega
                          rw [hkEnd] at hmLK
                          apply wp_call_put_chunk hChunk hmLK; intro p6 m6 h6
                          apply wp_call_put_ref hRef h6; intro p7 m7 h7
                          apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
                          apply wp_call_put_str16 hStr16 h8; intro p9 m9 h9
                          apply wp_call_put_chunk hChunk h9; intro p10 m10 h10
                          apply wp_call_put_ref hRef h10; intro p11 m11 h11
                          apply wp_call_put_chunk hChunk h11; intro p12 m12 h12
                          apply hQ p12 m12
                          refine thaw_sc2 hmSc2 ?_
                          dsimp only [Arg.val] at h12
                          rw [show (baseS + BitVec.ofNat 64 sc.nSheets * 2).toNat = _ from hAbsrId,
                            show (baseS + BitVec.ofNat 64 sc.nSheets * 2 + 1).toNat = _
                              from hSdrId] at h12
                          have hSuf := chunk_absr_suf_eq
                          have hSdr := chunk_sdr_pre_eq
                          have hEnd : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat
                              (3 : BitVec 64).toNat = asciiBytes ");\n" := by decide
                          unfold stepShellsBytes stepAbsrSdrBytes
                          dsimp only [preAbsr, fMsb] at h12
                          simpa only [List.append_assoc, ← hSuf, ← hSdr, ← hEnd] using h12

#assert_std3 brep_step_emit_shells_wp

end LeanQbe.T.Examples.BRep.Proofs
