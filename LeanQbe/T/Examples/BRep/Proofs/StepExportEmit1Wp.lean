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
# FrameCalc V2.8 WP Proofs — Verts, Edges, Half-Edges & Loops Emitters (`StepExportEmit1Wp.lean`)

Verifies functions `16`–`22` of `BRep/Src/StepExport.lean` (`<= std3`, `0 sorry`, `#assert_std3`,
FrameCalc V2.8 — zero `bv_omega`, zero `sep_ac`):
* `brep_step_emit_vert_one_wp` (`16`) & `brep_step_emit_verts_wp` (`17`)
* `brep_step_emit_edge_one_wp` (`18`) & `brep_step_emit_edges_wp` (`19`)
* `brep_step_emit_hes_wp` (`20`)
* `brep_step_emit_loop_one_wp` (`21`) & `brep_step_emit_loops_wp` (`22`)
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

/-! ## 1. Shared Prefix, Scene-Freeze & Call Helpers -/

public theorem stepRangeBytes_prefix_exists {i n : Nat} (hle : i ≤ n) (f : Nat → List UInt8) :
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

public theorem stepBufState_ovf_range {bufPtr : BitVec 64} {cap i n : Nat}
    {emitted : List UInt8} {f : Nat → List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hle : i ≤ n)
    (hm : (StepBufState bufPtr cap stepOvf (emitted ++ stepRangeBytes i f) ⋆ P ⋆ R) m) :
    (StepBufState bufPtr cap stepOvf (emitted ++ stepRangeBytes n f) ⋆ P ⋆ R) m := by
  obtain ⟨rest, hEq⟩ := stepRangeBytes_prefix_exists hle f
  rw [hEq, ← List.append_assoc]
  have h1 : (StepBufState bufPtr cap stepOvf (emitted ++ stepRangeBytes i f) ⋆ (P ⋆ R)) m := by
    fperm hm
  have h2 := stepBufState_ovf_append (xs := rest) h1
  fperm h2

public theorem stepScene_freeze {P R : Mem 64 → Prop} {descPtr : BitVec 64}
    {sc : StepSceneModel} {m : Mem 64} (hm : (P ⋆ StepSceneAt descPtr sc ⋆ R) m) :
    ∃ mSc : Mem 64, StepSceneAt descPtr sc mSc ∧ (P ⋆ (Eq mSc ⋆ R)) m := by
  have h1 : (StepSceneAt descPtr sc ⋆ (P ⋆ R)) m := by fperm hm
  obtain ⟨mSc, hmSc, hEq⟩ := sep_extract_eq2 h1
  exact ⟨mSc, hmSc, by fperm hEq⟩

public theorem stepScene_thaw {P R : Mem 64 → Prop} {descPtr : BitVec 64}
    {sc : StepSceneModel} {mSc m : Mem 64} (hmSc : StepSceneAt descPtr sc mSc)
    (hm : (P ⋆ (Eq mSc ⋆ R)) m) : (P ⋆ StepSceneAt descPtr sc ⋆ R) m := by
  have h1 : (Eq mSc ⋆ (P ⋆ R)) m := by fperm hm
  have h2 : (StepSceneAt descPtr sc ⋆ (P ⋆ R)) m := sep_eq_subst hmSc h1
  fperm h2

public theorem load_from_frozen {P R : Mem 64 → Prop} {mSc m : Mem 64} {t : Ty}
    {a : BitVec 64} {v : Val t} (hm : (P ⋆ (Eq mSc ⋆ R)) m) (h : loadVal mSc t a = some v) :
    loadVal m t a = some v :=
  loadVal_frame (by fperm hm : (Eq mSc ⋆ (P ⋆ R)) m) h

private theorem wp_call_emit_vert_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aVi aBuf aCap aPos : Arg Val i64} {descPtr viBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_vert_one" brepStepEmitVertOneSpec)
    (hValid : StepSceneValid sc) (hVi : viBv.toNat < sc.verts.length)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hViEq : aVi.val = viBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepVertOneBytes viBv.toNat (sc.verts.getD viBv.toNat default)) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_vert_one" (aDesc, aVi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepVertOneBytes viBv.toNat (sc.verts.getD viBv.toNat default)) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitVertOneSpec, vals]
  rw [hDesc, hViEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hVi, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_edge_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aEi aBuf aCap aPos : Arg Val i64} {descPtr eiBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_edge_one" brepStepEmitEdgeOneSpec)
    (hValid : StepSceneValid sc) (hEi : eiBv.toNat < sc.edges.length)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hEiEq : aEi.val = eiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepEdgeOneBytes sc.verts.length eiBv.toNat
          (sc.edges.getD eiBv.toNat default)) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_edge_one" (aDesc, aEi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepEdgeOneBytes sc.verts.length eiBv.toNat
        (sc.edges.getD eiBv.toNat default)) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitEdgeOneSpec, vals]
  rw [hDesc, hEiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hEi, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_loop_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aLi aBuf aCap aPos : Arg Val i64} {descPtr liBv buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_loop_one" brepStepEmitLoopOneSpec)
    (hValid : StepSceneValid sc) (hLi : liBv.toNat < sc.loops.length)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hLiEq : aLi.val = liBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length liBv.toNat
          (sc.loops.getD liBv.toNat default)) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_emit_loop_one" (aDesc, aLi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length liBv.toNat
        (sc.loops.getD liBv.toNat default)) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitLoopOneSpec, vals]
  rw [hDesc, hLiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hLi, hm, fun _ _ h' => h'⟩

/-! ## 2. BitVec Entity-ID Arithmetic Helpers -/

public theorem bv64_cpId_toNat {v : BitVec 64} (hv : v.toNat ≤ stepMaxCount) :
    ((10 : BitVec 64) + v * (2 : BitVec 64)).toNat = stepCpId v.toNat := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have h2 : (v * (2 : BitVec 64)).toNat = v.toNat * 2 := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepCpId
  rw [bv64_add_toNat_st (by rw [show (10 : BitVec 64).toNat = 10 from rfl, h2]; omega),
    show (10 : BitVec 64).toNat = 10 from rfl, h2]; omega

public theorem bv64_vpId_toNat {v : BitVec 64} (hv : v.toNat ≤ stepMaxCount) :
    ((10 : BitVec 64) + v * (2 : BitVec 64) + (1 : BitVec 64)).toNat = stepVpId v.toNat := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hCp := bv64_cpId_toNat hv
  unfold stepVpId
  rw [bv64_add_toNat_st (by
      rw [hCp, show (1 : BitVec 64).toNat = 1 from rfl]; unfold stepCpId; omega),
    hCp, show (1 : BitVec 64).toNat = 1 from rfl]; rfl

public theorem bv64_edgeBase_toNat {nv : Nat} (hnv : nv ≤ stepMaxCount) :
    ((10 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64)).toNat = stepEdgeBase nv := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNv : (BitVec.ofNat 64 nv).toNat = nv := bv64_ofNat_toNat_st (by omega)
  have h := bv64_cpId_toNat (v := BitVec.ofNat 64 nv) (by omega)
  simpa [hNv, stepCpId, stepEdgeBase] using h

public theorem bv64_heBase_toNat {nv ne : Nat}
    (hnv : nv ≤ stepMaxCount) (hne : ne ≤ stepMaxCount) :
    ((10 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64)).toNat = stepHeBase nv ne := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hEB := bv64_edgeBase_toNat hnv
  have h4 : (BitVec.ofNat 64 ne * (4 : BitVec 64)).toNat = ne * 4 := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
      show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepHeBase
  rw [bv64_add_toNat_st (by rw [hEB, h4]; unfold stepEdgeBase; omega), hEB, h4]; omega

public theorem bv64_loopBase_toNat {nv ne nh : Nat}
    (hnv : nv ≤ stepMaxCount) (hne : ne ≤ stepMaxCount) (hnh : nh ≤ stepMaxCount) :
    ((10 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64) + BitVec.ofNat 64 nh).toNat =
      stepLoopBase nv ne nh := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hHB := bv64_heBase_toNat hnv hne
  have hNh : (BitVec.ofNat 64 nh).toNat = nh := bv64_ofNat_toNat_st (by omega)
  unfold stepLoopBase
  rw [bv64_add_toNat_st (by rw [hHB, hNh]; unfold stepHeBase stepEdgeBase; omega), hHB, hNh]

public theorem bv64_faceBase_toNat {nv ne nh nl : Nat}
    (hnv : nv ≤ stepMaxCount) (hne : ne ≤ stepMaxCount)
    (hnh : nh ≤ stepMaxCount) (hnl : nl ≤ stepMaxCount) :
    ((10 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 ne * (4 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64)).toNat = stepFaceBase nv ne nh nl := by
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hLB := bv64_loopBase_toNat hnv hne hnh
  have h2 : (BitVec.ofNat 64 nl * (2 : BitVec 64)).toNat = nl * 2 := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_st (by omega),
      show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepFaceBase
  rw [bv64_add_toNat_st (by rw [hLB, h2]; unfold stepLoopBase stepHeBase stepEdgeBase; omega),
    hLB, h2]; omega

/-! ## 3. Vertices Emitters (`16`–`17`) -/

/-- 16. `brep_step_emit_vert_one_wp`. -/
public theorem brep_step_emit_vert_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hFixSep : Γ.Has "brep_step_put_fixed6_sep" brepStepPutFixed6SepSpec) :
    ∀ xs m Q X, brepStepEmitVertOneSpec xs m Q X →
      Func.wp Γ brep_step_emit_vert_one.body xs m Q X := by
  dsimp [brep_step_emit_vert_one]
  rintro ⟨descPtr, viBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hVi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, vPtr, _, _, _, _, lVp, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, hVa⟩, _, _, _, _⟩
  have hV := hVa viBv.toNat hVi
  rw [← bv64_mul_eq_st vPtr viBv 32] at hV
  rcases hV with ⟨_, hXb, hYb, hZb, _, lX, lY, lZ⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hCp := bv64_cpId_toNat (v := viBv) (by omega)
  have hVp := bv64_vpId_toNat (v := viBv) (by omega)
  unfold Func.wp brep_step_emit_vert_one_body
  apply wp_load64_st (load_from_frozen hmF lVp)
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_put_ref hRef hmF; intro p1 m1 h1
      apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
      apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
      apply wp_call_put_u64 hU64 h3; intro p4 m4 h4
      apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
      sym => fsteps_nogrp; ftactic =>
      apply wp_load64_st (load_from_frozen h5 lX)
      apply wp_call_put_fixed6_sep hFixSep h5; intro p6 m6 h6
      sym => fsteps_nogrp; ftactic =>
      apply wp_load64_st (load_from_frozen h6 lY)
      apply wp_call_put_fixed6_sep hFixSep h6; intro p7 m7 h7
      sym => fsteps_nogrp; ftactic =>
      apply wp_load64_st (load_from_frozen h7 lZ)
      apply wp_call_put_fixed6_sep hFixSep h7; intro p8 m8 h8
      apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
      apply wp_call_put_ref hRef h9; intro p10 m10 h10
      apply wp_call_put_str16 hStr16 h10; intro p11 m11 h11
      apply wp_call_put_chunk hChunk h11; intro p12 m12 h12
      apply wp_call_put_u64 hU64 h12; intro p13 m13 h13
      apply wp_call_put_chunk hChunk h13; intro p14 m14 h14
      apply wp_call_put_ref hRef h14; intro p15 m15 h15
      apply wp_call_put_chunk hChunk h15; intro p16 m16 h16
      apply hQ p16 m16
      refine stepScene_thaw hmSc ?_
      dsimp only [Arg.val] at h16
      rw [hCp, hVp, bv64_ofInt_toInt_st hXb, bv64_ofInt_toInt_st hYb,
        bv64_ofInt_toInt_st hZb] at h16
      rw [getD_eq_getElem_step sc.verts viBv.toNat hVi]
      unfold stepVertOneBytes
      dsimp only
      have hParen : asciiBytes ")" ++ asciiBytes ");\n" = asciiBytes "));\n" := by decide
      have hC1 : chunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
          (chunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
          chunkBytesLE (0x0000005F76672728 : BitVec 64).toNat (5 : BitVec 64).toNat) =
          asciiBytes "=CARTESIAN_POINT('gv_" := by decide
      have hC2 : chunkBytesLE (0x0000000000002C27 : BitVec 64).toNat (2 : BitVec 64).toNat =
          asciiBytes "'," := by decide
      have hC3 : chunkBytesLE (40 : BitVec 64).toNat 1 = asciiBytes "(" := by decide
      have hC4 : chunkBytesLE (44 : BitVec 64).toNat 1 = asciiBytes "," := by decide
      have hC5 : chunkBytesLE (0x000000000A3B2929 : BitVec 64).toNat (4 : BitVec 64).toNat =
          asciiBytes "));\n" := by decide
      have hC6 : chunkBytesLE (0x5F5845545245563D : BitVec 64).toNat 8 ++
          (chunkBytesLE (0x762728544E494F50 : BitVec 64).toNat 8 ++
          chunkBytesLE (0x0000000000005F70 : BitVec 64).toNat (2 : BitVec 64).toNat) =
          asciiBytes "=VERTEX_POINT('vp_" := by decide
      have hC7 : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
          asciiBytes ");\n" := by decide
      simpa only [stepVec3Bytes, List.append_assoc, hParen, hC1, hC2, hC3, hC4, hC5, hC6, hC7]
        using h16

#assert_std3 brep_step_emit_vert_one_wp

/-- 17. `brep_step_emit_verts_wp`. -/
public theorem brep_step_emit_verts_wp (Γ : Env)
    (hOne : Γ.Has "brep_step_emit_vert_one" brepStepEmitVertOneSpec) :
    ∀ xs m Q X, brepStepEmitVertsSpec xs m Q X →
      Func.wp Γ brep_step_emit_verts.body xs m Q X := by
  dsimp [brep_step_emit_verts]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc; rcases hmSc' with ⟨_, _, _, _, _, _, _, _, lNv, _, _, _, _, _, _, _, _, _, _,
    ⟨hVl, _⟩, _, _, _, _⟩
  have hNvLoad := load_from_frozen hmF lNv
  have hmRest := stepScene_thaw hmSc hmF
  unfold Func.wp brep_step_emit_verts_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st hNvLoad
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, i, ()) ml =>
          i.toNat ≤ sc.verts.length ∧
          (StepBufState bufPtr capBv.toNat pos
            (emitted ++ stepRangeBytes i.toNat
              (fun k => stepVertOneBytes k (sc.verts.getD k default))) ⋆
            StepSceneAt descPtr sc ⋆ R) ml)
        (μ := fun (_, i, ()) => sc.verts.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepRangeBytes] using hmRest
      · rename_i ml ih hiLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < sc.verts.length := by omega
              apply wp_call_emit_vert_one hOne hValid hiLt hmL
              intro pos' m' hm'
              have hStep : emitted ++
                  stepRangeBytes i.toNat (fun k => stepVertOneBytes k (sc.verts.getD k default)) ++
                  stepVertOneBytes i.toNat (sc.verts.getD i.toNat default) =
                  emitted ++ stepRangeBytes (i.toNat + 1)
                    (fun k => stepVertOneBytes k (sc.verts.getD k default)) := by
                rw [List.append_assoc, ← stepRangeBytes_succ]
              rw [hStep] at hm'
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : pos' = stepOvf := by assumption
                    subst hOvf
                    unfold stepVertsBytes
                    exact stepBufState_ovf_range (by omega) hm'
                · ftactic =>
                    change sc.verts.length - (i + 1).toNat < sc.verts.length - i.toNat; omega
                · ftactic =>
                    refine ⟨by omega, ?_⟩
                    rw [hi1]; exact hm'
          · ftactic =>
              have hiEnd : i.toNat = sc.verts.length := by omega
              rw [hiEnd] at hmL
              exact hmL

#assert_std3 brep_step_emit_verts_wp

/-! ## 4. Edges Emitters (`18`–`19`) -/

/-- 18. `brep_step_emit_edge_one_wp`. -/
public theorem brep_step_emit_edge_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hU64Fix : Γ.Has "brep_step_put_u64_fixed6" brepStepPutU64Fixed6Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hFixSep : Γ.Has "brep_step_put_fixed6_sep" brepStepPutFixed6SepSpec) :
    ∀ xs m Q X, brepStepEmitEdgeOneSpec xs m Q X →
      Func.wp Γ brep_step_emit_edge_one.body xs m Q X := by
  dsimp [brep_step_emit_edge_one]
  rintro ⟨descPtr, eiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hEi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, ePtr, _, _, _, _, lNv, lEp, _, _, _, _, _, _, _, _, _,
    _, ⟨_, hEa⟩, _, _, _⟩
  have hE := hEa eiBv.toNat hEi
  rw [← bv64_mul_eq_st ePtr eiBv 64] at hE
  rcases hE with ⟨_, hVs32, hVe32, hDxb, hDyb, hDzb, hLen64, _, _,
    _, lVs, lVe, lDx, lDy, lDz, lLen, _, _⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hEdValid := hValid.1.1.2.2 eiBv.toNat hEi
  dsimp only at hEdValid
  have hEB := bv64_edgeBase_toNat hNvMax
  have hDId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
      eiBv * (4 : BitVec 64)).toNat = stepEdgeDirId sc.verts.length eiBv.toNat := by
    have h4 : (eiBv * (4 : BitVec 64)).toNat = eiBv.toNat * 4 := by
      rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold stepEdgeDirId
    rw [bv64_add_toNat_st (by rw [hEB, h4]; unfold stepEdgeBase; omega), hEB, h4]; omega
  have hVId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
      eiBv * (4 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepEdgeVecId sc.verts.length eiBv.toNat := by
    unfold stepEdgeVecId
    rw [bv64_add_toNat_st (by
        rw [hDId, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepEdgeDirId stepEdgeBase; omega),
      hDId, show (1 : BitVec 64).toNat = 1 from rfl]; rfl
  have hCId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
      eiBv * (4 : BitVec 64) + (2 : BitVec 64)).toNat =
      stepEdgeCrvId sc.verts.length eiBv.toNat := by
    unfold stepEdgeCrvId
    rw [bv64_add_toNat_st (by
        rw [hDId, show (2 : BitVec 64).toNat = 2 from rfl]
        unfold stepEdgeDirId stepEdgeBase; omega),
      hDId, show (2 : BitVec 64).toNat = 2 from rfl]; rfl
  have hEcId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
      eiBv * (4 : BitVec 64) + (3 : BitVec 64)).toNat =
      stepEdgeEcId sc.verts.length eiBv.toNat := by
    unfold stepEdgeEcId
    rw [bv64_add_toNat_st (by
        rw [hDId, show (3 : BitVec 64).toNat = 3 from rfl]
        unfold stepEdgeDirId stepEdgeBase; omega),
      hDId, show (3 : BitVec 64).toNat = 3 from rfl]; rfl
  have hVsNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vStart)).toNat =
      (sc.edges[eiBv.toNat]'hEi).vStart := bv32_zext64_toNat_st _ hVs32
  have hVeNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vEnd)).toNat =
      (sc.edges[eiBv.toNat]'hEi).vEnd := bv32_zext64_toNat_st _ hVe32
  have hCpVs : ((10 : BitVec 64) + BitVec.setWidth 64
      (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vStart) * (2 : BitVec 64)).toNat =
      stepCpId (sc.edges[eiBv.toNat]'hEi).vStart := by
    simpa [hVsNat] using bv64_cpId_toNat
      (v := BitVec.setWidth 64 (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vStart)) (by omega)
  have hVpVs : ((10 : BitVec 64) + BitVec.setWidth 64
      (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vStart) * (2 : BitVec 64) +
      (1 : BitVec 64)).toNat = stepVpId (sc.edges[eiBv.toNat]'hEi).vStart := by
    simpa [hVsNat] using bv64_vpId_toNat
      (v := BitVec.setWidth 64 (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vStart)) (by omega)
  have hVpVe : ((10 : BitVec 64) + BitVec.setWidth 64
      (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vEnd) * (2 : BitVec 64) +
      (1 : BitVec 64)).toNat = stepVpId (sc.edges[eiBv.toNat]'hEi).vEnd := by
    simpa [hVeNat] using bv64_vpId_toNat
      (v := BitVec.setWidth 64 (BitVec.ofNat 32 (sc.edges[eiBv.toNat]'hEi).vEnd)) (by omega)
  unfold Func.wp brep_step_emit_edge_one_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lEp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_from_frozen hmF lVs); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_from_frozen hmF lVe); sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef hmF; intro p1 m1 h1
  apply wp_call_put_chunk hChunk h1; intro p2 m2 h2
  apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen h3 lDx)
  apply wp_call_put_fixed6_sep hFixSep h3; intro p4 m4 h4
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen h4 lDy)
  apply wp_call_put_fixed6_sep hFixSep h4; intro p5 m5 h5
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen h5 lDz)
  apply wp_call_put_fixed6_sep hFixSep h5; intro p6 m6 h6
  apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
  apply wp_call_put_ref hRef h7; intro p8 m8 h8
  apply wp_call_put_chunk hChunk h8; intro p9 m9 h9
  apply wp_call_put_chunk hChunk h9; intro p10 m10 h10
  apply wp_call_put_ref hRef h10; intro p11 m11 h11
  apply wp_call_put_chunk hChunk h11; intro p12 m12 h12
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen h12 lLen)
  apply wp_call_put_u64_fixed6 hU64Fix h12; intro p13 m13 h13
  apply wp_call_put_chunk hChunk h13; intro p14 m14 h14
  apply wp_call_put_ref hRef h14; intro p15 m15 h15
  apply wp_call_put_chunk hChunk h15; intro p16 m16 h16
  apply wp_call_put_chunk hChunk h16; intro p17 m17 h17
  apply wp_call_put_u64 hU64 h17; intro p18 m18 h18
  apply wp_call_put_chunk hChunk h18; intro p19 m19 h19
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef h19; intro p20 m20 h20
  apply wp_call_put_chunk hChunk h20; intro p21 m21 h21
  apply wp_call_put_ref hRef h21; intro p22 m22 h22
  apply wp_call_put_chunk hChunk h22; intro p23 m23 h23
  apply wp_call_put_ref hRef h23; intro p24 m24 h24
  apply wp_call_put_str16 hStr16 h24; intro p25 m25 h25
  apply wp_call_put_u64 hU64 h25; intro p26 m26 h26
  apply wp_call_put_chunk hChunk h26; intro p27 m27 h27
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef h27; intro p28 m28 h28
  apply wp_call_put_chunk hChunk h28; intro p29 m29 h29
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef h29; intro p30 m30 h30
  apply wp_call_put_chunk hChunk h30; intro p31 m31 h31
  apply wp_call_put_ref hRef h31; intro p32 m32 h32
  apply wp_call_put_chunk hChunk h32; intro p33 m33 h33
  apply hQ p33 m33
  refine stepScene_thaw hmSc ?_
  dsimp only [Arg.val] at h33
  rw [hDId, hVId, hCId, hEcId, hCpVs, hVpVs, hVpVe,
    bv64_ofInt_toInt_st hDxb, bv64_ofInt_toInt_st hDyb, bv64_ofInt_toInt_st hDzb,
    bv64_ofNat_toNat_st hLen64] at h33
  rw [getD_eq_getElem_step sc.edges eiBv.toNat hEi]
  unfold stepEdgeOneBytes
  dsimp only
  have hParen : asciiBytes ")" ++ asciiBytes ");\n" = asciiBytes "));\n" := by decide
  have hC1 : chunkBytesLE (0x495443455249443D : BitVec 64).toNat (8 : BitVec 64).toNat ++
      chunkBytesLE (0x00002C2727284E4F : BitVec 64).toNat (6 : BitVec 64).toNat =
      asciiBytes "=DIRECTION(''," := by decide
  have hC2 : chunkBytesLE (40 : BitVec 64).toNat 1 = asciiBytes "(" := by decide
  have hC3 : chunkBytesLE (44 : BitVec 64).toNat 1 = asciiBytes "," := by decide
  have hC3b : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat = asciiBytes "," := by
    decide
  have hC4 : chunkBytesLE (0x000000000A3B2929 : BitVec 64).toNat (4 : BitVec 64).toNat =
      asciiBytes "));\n" := by decide
  have hC5 : chunkBytesLE (0x28524F544345563D : BitVec 64).toNat (8 : BitVec 64).toNat ++
      chunkBytesLE (0x00000000002C2727 : BitVec 64).toNat (3 : BitVec 64).toNat =
      asciiBytes "=VECTOR(''," := by decide
  have hC6 : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
      asciiBytes ");\n" := by decide
  have hC7 : chunkBytesLE (0x672728454E494C3D : BitVec 64).toNat (8 : BitVec 64).toNat ++
      chunkBytesLE (0x0000000000005F63 : BitVec 64).toNat (2 : BitVec 64).toNat =
      asciiBytes "=LINE('gc_" := by decide
  have hC8 : chunkBytesLE (0x0000000000002C27 : BitVec 64).toNat (2 : BitVec 64).toNat =
      asciiBytes "'," := by decide
  have hC9 : chunkBytesLE (0x55435F454744453D : BitVec 64).toNat 8 ++
      chunkBytesLE (0x5F63652728455652 : BitVec 64).toNat 8 =
      asciiBytes "=EDGE_CURVE('ec_" := by decide
  have hC10 : chunkBytesLE (0x000A3B292E542E2C : BitVec 64).toNat (7 : BitVec 64).toNat =
      asciiBytes ",.T.);\n" := by decide
  simpa only [stepVec3Bytes, List.append_assoc, hParen, hC1, hC2, hC3, hC3b, hC4, hC5, hC6,
    hC7, hC8, hC9, hC10] using h33

#assert_std3 brep_step_emit_edge_one_wp

/-- 19. `brep_step_emit_edges_wp`. -/
public theorem brep_step_emit_edges_wp (Γ : Env)
    (hOne : Γ.Has "brep_step_emit_edge_one" brepStepEmitEdgeOneSpec) :
    ∀ xs m Q X, brepStepEmitEdgesSpec xs m Q X →
      Func.wp Γ brep_step_emit_edges.body xs m Q X := by
  dsimp [brep_step_emit_edges]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc; rcases hmSc' with ⟨_, _, _, _, _, _, _, _, _, _, lNe, _, _, _, _, _, _, _, _,
    _, ⟨hEl, _⟩, _, _, _⟩
  have hNeLoad := load_from_frozen hmF lNe
  have hmRest := stepScene_thaw hmSc hmF
  unfold Func.wp brep_step_emit_edges_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st hNeLoad
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, i, ()) ml =>
          i.toNat ≤ sc.edges.length ∧
          (StepBufState bufPtr capBv.toNat pos
            (emitted ++ stepRangeBytes i.toNat
              (fun k => stepEdgeOneBytes sc.verts.length k (sc.edges.getD k default))) ⋆
            StepSceneAt descPtr sc ⋆ R) ml)
        (μ := fun (_, i, ()) => sc.edges.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepRangeBytes] using hmRest
      · rename_i ml ih hiLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < sc.edges.length := by omega
              apply wp_call_emit_edge_one hOne hValid hiLt hmL
              intro pos' m' hm'
              have hStep : emitted ++
                  stepRangeBytes i.toNat
                    (fun k => stepEdgeOneBytes sc.verts.length k (sc.edges.getD k default)) ++
                  stepEdgeOneBytes sc.verts.length i.toNat (sc.edges.getD i.toNat default) =
                  emitted ++ stepRangeBytes (i.toNat + 1)
                    (fun k => stepEdgeOneBytes sc.verts.length k (sc.edges.getD k default)) := by
                rw [List.append_assoc, ← stepRangeBytes_succ]
              rw [hStep] at hm'
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : pos' = stepOvf := by assumption
                    subst hOvf
                    unfold stepEdgesBytes
                    exact stepBufState_ovf_range (by omega) hm'
                · ftactic =>
                    change sc.edges.length - (i + 1).toNat < sc.edges.length - i.toNat; omega
                · ftactic =>
                    refine ⟨by omega, ?_⟩
                    rw [hi1]; exact hm'
          · ftactic =>
              have hiEnd : i.toNat = sc.edges.length := by omega
              rw [hiEnd] at hmL
              exact hmL

#assert_std3 brep_step_emit_edges_wp

/-! ## 5. Half-Edges & Loops Emitters (`20`–`22`) -/

/-- 20. `brep_step_emit_hes_wp`. -/
public theorem brep_step_emit_hes_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hBool : Γ.Has "brep_step_put_bool" brepStepPutBoolSpec) :
    ∀ xs m Q X, brepStepEmitHesSpec xs m Q X →
      Func.wp Γ brep_step_emit_hes.body xs m Q X := by
  dsimp [brep_step_emit_hes]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, _, hPtr, _, _, _, lNv, _, lNe, lHp, lNh, _, _, _, _, _, _,
    _, _, ⟨hHl, hHa⟩, _, _⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hEB := bv64_edgeBase_toNat hNvMax
  have hHB := bv64_heBase_toNat hNvMax hNeMax
  unfold Func.wp brep_step_emit_hes_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lHp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNe); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNh)
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, h, ()) ml =>
          h.toNat ≤ sc.hes.length ∧
          (StepBufState bufPtr capBv.toNat pos
            (emitted ++ stepRangeBytes h.toNat
              (fun k => stepHeOneBytes sc.verts.length sc.edges.length k
                (sc.hes.getD k default))) ⋆
            (Eq mSc ⋆ R)) ml)
        (μ := fun (_, h, ()) => sc.hes.length - h.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepRangeBytes] using hmF
      · rename_i ml ih hhLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hhLt : h.toNat < sc.hes.length := by omega
              have hH := hHa h.toNat hhLt
              rw [← bv64_mul_eq_st hPtr h 16] at hH
              rcases hH with ⟨hGe32, hSn32, _, lGe, lSn, _⟩
              have hGeLt : (sc.hes[h.toNat]'hhLt).geomEdgeId < sc.edges.length :=
                (hValid.1.2.1 h.toNat hhLt).1
              have hOeId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
                  BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + h).toNat =
                  stepOeId sc.verts.length sc.edges.length h.toNat := by
                unfold stepOeId
                rw [bv64_add_toNat_st (by rw [hHB]; unfold stepHeBase stepEdgeBase; omega), hHB]
              have hGeNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (sc.hes[h.toNat]'hhLt).geomEdgeId)).toNat =
                  (sc.hes[h.toNat]'hhLt).geomEdgeId := bv32_zext64_toNat_st _ hGe32
              have hEcId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
                  BitVec.setWidth 64 (BitVec.ofNat 32 (sc.hes[h.toNat]'hhLt).geomEdgeId) *
                    (4 : BitVec 64) + (3 : BitVec 64)).toNat =
                  stepEdgeEcId sc.verts.length (sc.hes[h.toNat]'hhLt).geomEdgeId := by
                have h4 : (BitVec.setWidth 64 (BitVec.ofNat 32
                    (sc.hes[h.toNat]'hhLt).geomEdgeId) * (4 : BitVec 64)).toNat =
                    (sc.hes[h.toNat]'hhLt).geomEdgeId * 4 := by
                  rw [BitVec.toNat_mul, hGeNat, show (4 : BitVec 64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hA : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
                    BitVec.setWidth 64 (BitVec.ofNat 32 (sc.hes[h.toNat]'hhLt).geomEdgeId) *
                      (4 : BitVec 64)).toNat =
                    stepEdgeBase sc.verts.length + (sc.hes[h.toNat]'hhLt).geomEdgeId * 4 := by
                  rw [bv64_add_toNat_st (by rw [hEB, h4]; unfold stepEdgeBase; omega), hEB, h4]
                unfold stepEdgeEcId
                rw [bv64_add_toNat_st (by
                    rw [hA, show (3 : BitVec 64).toNat = 3 from rfl]; unfold stepEdgeBase; omega),
                  hA, show (3 : BitVec 64).toNat = 3 from rfl]; omega
              have hSnNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (sc.hes[h.toNat]'hhLt).sense)).toNat =
                  (sc.hes[h.toNat]'hhLt).sense := bv32_zext64_toNat_st _ hSn32
              apply wp_load32_st (load_from_frozen hmL lGe); sym => fsteps_nogrp; ftactic =>
              apply wp_load32_st (load_from_frozen hmL lSn); sym => fsteps_nogrp; ftactic =>
              apply wp_call_put_ref hRef hmL; intro p1 m1 h1
              apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
              apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
              apply wp_call_put_ref hRef h3; intro p4 m4 h4
              apply wp_call_put_chunk hChunk h4; intro p5 m5 h5
              apply wp_call_put_bool hBool h5; intro p6 m6 h6
              apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
              dsimp only [Arg.val] at h7
              rw [hOeId, hEcId, hSnNat] at h7
              have hC1 : chunkBytesLE (0x45544E4549524F3D : BitVec 64).toNat 8 ++
                  (chunkBytesLE (0x2728454744455F44 : BitVec 64).toNat 8 ++
                  chunkBytesLE (0x00002C2A2C2A2C27 : BitVec 64).toNat (6 : BitVec 64).toNat) =
                  asciiBytes "=ORIENTED_EDGE('',*,*," := by decide
              have hC2 : chunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat =
                  asciiBytes "," := by decide
              have hC3 : chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
                  asciiBytes ");\n" := by decide
              have h7' : (StepBufState bufPtr capBv.toNat p7
                  (emitted ++ stepRangeBytes (h.toNat + 1)
                    (fun k => stepHeOneBytes sc.verts.length sc.edges.length k
                      (sc.hes.getD k default))) ⋆
                  (Eq mSc ⋆ R)) m7 := by
                rw [stepRangeBytes_succ, getD_eq_getElem_step sc.hes h.toNat hhLt]
                have hHe1 : stepHeOneBytes sc.verts.length sc.edges.length h.toNat
                    (sc.hes[h.toNat]'hhLt) =
                    stepRefBytes (stepOeId sc.verts.length sc.edges.length h.toNat) ++
                    asciiBytes "=ORIENTED_EDGE('',*,*," ++
                    stepRefBytes (stepEdgeEcId sc.verts.length (sc.hes[h.toNat]'hhLt).geomEdgeId) ++
                    asciiBytes "," ++ stepBoolBytes (sc.hes[h.toNat]'hhLt).sense ++
                    asciiBytes ");\n" := rfl
                rw [hHe1]
                simpa only [List.append_assoc, hC1, hC2, hC3] using h7
              have hh1 : (h + 1).toNat = h.toNat + 1 :=
                bv64_add_toNat_st (by change h.toNat + 1 < 2 ^ 64; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : p7 = stepOvf := by assumption
                    subst hOvf
                    refine stepScene_thaw hmSc ?_
                    unfold stepHesBytes
                    have hOvf' : (StepBufState bufPtr capBv.toNat stepOvf
                        (emitted ++ stepRangeBytes sc.hes.length
                          (fun k => stepHeOneBytes sc.verts.length sc.edges.length k
                            (sc.hes.getD k default))) ⋆
                        Eq mSc ⋆ R) m7 :=
                      stepBufState_ovf_range (i := h.toNat + 1) (by omega) (by fperm h7')
                    fperm hOvf'
                · ftactic =>
                    change sc.hes.length - (h + 1).toNat < sc.hes.length - h.toNat; omega
                · ftactic =>
                    refine ⟨by omega, ?_⟩
                    rw [hh1]; exact h7'
          · ftactic =>
              have hhEnd : h.toNat = sc.hes.length := by omega
              rw [hhEnd] at hmL
              exact stepScene_thaw hmSc hmL

#assert_std3 brep_step_emit_hes_wp

/-- 21. `brep_step_emit_loop_one_wp`. -/
public theorem brep_step_emit_loop_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec) :
    ∀ xs m Q X, brepStepEmitLoopOneSpec xs m Q X →
      Func.wp Γ brep_step_emit_loop_one.body xs m Q X := by
  dsimp [brep_step_emit_loop_one]
  rintro ⟨descPtr, liBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hLi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc
  rcases hmSc' with ⟨_, _, _, _, _, lPtr, _, _, lNv, _, lNe, _, lNh, lLp, _, _, _, _, _,
    _, _, _, ⟨_, hLa⟩, _⟩
  have hL := hLa liBv.toNat hLi
  rw [← bv64_mul_eq_st lPtr liBv 16] at hL
  rcases hL with ⟨hHs32, hHc32, hIo32, _, lHs, lHc, lIo, _⟩
  have hM : stepMaxCount = 0x0FFFFFFF := rfl
  have hNvMax : sc.verts.length ≤ stepMaxCount := hValid.1.1.1.2.1
  have hNeMax : sc.edges.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.1
  have hNhMax : sc.hes.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.1
  have hNlMax : sc.loops.length ≤ stepMaxCount := hValid.1.1.1.2.2.2.2.2.2.2.1
  have hLpV := hValid.1.2.2.1 liBv.toNat hLi
  dsimp only at hLpV
  have hHB := bv64_heBase_toNat hNvMax hNeMax
  have hLB := bv64_loopBase_toNat hNvMax hNeMax hNhMax
  have hElId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
      BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length +
      liBv * (2 : BitVec 64)).toNat =
      stepElId sc.verts.length sc.edges.length sc.hes.length liBv.toNat := by
    have h2 : (liBv * (2 : BitVec 64)).toNat = liBv.toNat * 2 := by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold stepElId
    rw [bv64_add_toNat_st (by rw [hLB, h2]; unfold stepLoopBase stepHeBase stepEdgeBase; omega),
      hLB, h2]; omega
  have hFbId : ((10 : BitVec 64) + BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
      BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) + BitVec.ofNat 64 sc.hes.length +
      liBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepFbId sc.verts.length sc.edges.length sc.hes.length liBv.toNat := by
    unfold stepFbId
    rw [bv64_add_toNat_st (by
        rw [hElId, show (1 : BitVec 64).toNat = 1 from rfl]
        unfold stepElId stepLoopBase stepHeBase stepEdgeBase; omega),
      hElId, show (1 : BitVec 64).toNat = 1 from rfl]; rfl
  have hHsNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.loops[liBv.toNat]'hLi).heStart)).toNat =
      (sc.loops[liBv.toNat]'hLi).heStart := bv32_zext64_toNat_st _ hHs32
  have hHcNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.loops[liBv.toNat]'hLi).heCnt)).toNat =
      (sc.loops[liBv.toNat]'hLi).heCnt := bv32_zext64_toNat_st _ hHc32
  have hIoNat : (BitVec.setWidth 64 (BitVec.ofNat 32 (sc.loops[liBv.toNat]'hLi).isOuter)).toNat =
      (sc.loops[liBv.toNat]'hLi).isOuter := bv32_zext64_toNat_st _ hIo32
  unfold Func.wp brep_step_emit_loop_one_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lLp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNv); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNe); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st (load_from_frozen hmF lNh); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_from_frozen hmF lHs); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_from_frozen hmF lHc); sym => fsteps_nogrp; ftactic =>
  apply wp_load32_st (load_from_frozen hmF lIo); sym => fsteps_nogrp; ftactic =>
  apply wp_call_put_ref hRef hmF; intro p1 m1 h1
  apply wp_call_put_chunk hChunk h1; intro p2 m2 h2
  apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
  dsimp only [Arg.val] at h3
  rw [hElId] at h3
  have hC1 : chunkBytesLE (0x4F4C5F454744453D : BitVec 64).toNat (8 : BitVec 64).toNat ++
      chunkBytesLE (0x00282C272728504F : BitVec 64).toNat (7 : BitVec 64).toNat =
      asciiBytes "=EDGE_LOOP('',(" := by decide
  let preLp : List UInt8 := emitted ++
    stepRefBytes (stepElId sc.verts.length sc.edges.length sc.hes.length liBv.toNat) ++
    asciiBytes "=EDGE_LOOP('',("
  have h3' : (StepBufState bufPtr capBv.toNat p3 preLp ⋆ (Eq mSc ⋆ R)) m3 := by
    dsimp only [preLp]; simpa only [List.append_assoc, hC1] using h3
  let oeStart : Nat := stepOeId sc.verts.length sc.edges.length (sc.loops[liBv.toNat]'hLi).heStart
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, k, ()) ml =>
          k.toNat ≤ (sc.loops[liBv.toNat]'hLi).heCnt ∧
          (StepBufState bufPtr capBv.toNat pos
            (preLp ++ stepIdSeqBytes oeStart 1 k.toNat) ⋆ (Eq mSc ⋆ R)) ml)
        (μ := fun (_, k, ()) => (sc.loops[liBv.toNat]'hLi).heCnt - k.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepIdSeqBytes, stepRangeBytes] using h3'
      · rename_i ml ih hkLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < (sc.loops[liBv.toNat]'hLi).heCnt := by omega
              have hk1 : (k + 1).toNat = k.toNat + 1 :=
                bv64_add_toNat_st (by change k.toNat + 1 < 2 ^ 64; omega)
              apply wp_join_group (ts := [i64])
                (P := fun (posJ, ()) mlJ =>
                  (StepBufState bufPtr capBv.toNat posJ
                    (preLp ++ stepIdSeqBytes oeStart 1 k.toNat ++
                      (if k.toNat = 0 then [] else asciiBytes ",")) ⋆ (Eq mSc ⋆ R)) mlJ)
              · rintro _Jk ⟨posJ, ⟨⟩⟩ mlJ hmJ
                dsimp only [Blocks.get]
                sym => fsteps_nogrp; ftactic =>
                apply wp_call_put_ref hRef hmJ; intro posR mR hmR
                have hIdK : ((10 : BitVec 64) +
                    BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
                    BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) +
                    BitVec.setWidth 64 (BitVec.ofNat 32 (sc.loops[liBv.toNat]'hLi).heStart) +
                    k).toNat = oeStart + 1 * k.toNat := by
                  have hA : ((10 : BitVec 64) +
                      BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
                      BitVec.ofNat 64 sc.edges.length * (4 : BitVec 64) +
                      BitVec.setWidth 64
                        (BitVec.ofNat 32 (sc.loops[liBv.toNat]'hLi).heStart)).toNat = oeStart := by
                    dsimp only [oeStart]; unfold stepOeId
                    rw [bv64_add_toNat_st (by
                        rw [hHB, hHsNat]; unfold stepHeBase stepEdgeBase; omega), hHB, hHsNat]
                  rw [bv64_add_toNat_st (by
                      rw [hA]; dsimp only [oeStart]
                      unfold stepOeId stepHeBase stepEdgeBase; omega),
                    hA]
                  omega
                dsimp only [Arg.val] at hmR
                rw [hIdK] at hmR
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change (sc.loops[liBv.toNat]'hLi).heCnt - (k + 1).toNat <
                        (sc.loops[liBv.toNat]'hLi).heCnt - k.toNat; omega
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
              have hkEnd : k.toNat = (sc.loops[liBv.toNat]'hLi).heCnt := by omega
              rw [hkEnd] at hmL
              apply wp_call_put_chunk hChunk hmL; intro p4 m4 h4
              apply wp_call_put_ref hRef h4; intro p5 m5 h5
              sym =>
                fsteps_nogrp
                ftactic =>
                  let kw : String :=
                    if (sc.loops[liBv.toNat]'hLi).isOuter ≠ 0 then "=FACE_OUTER_BOUND('',"
                    else "=FACE_BOUND('',"
                  apply wp_join_group (ts := [i64])
                    (P := fun (posB, ()) mlB =>
                      (StepBufState bufPtr capBv.toNat posB
                        (preLp ++ stepIdSeqBytes oeStart 1 (sc.loops[liBv.toNat]'hLi).heCnt ++
                          asciiBytes "));\n" ++
                          stepRefBytes (stepFbId sc.verts.length sc.edges.length
                            sc.hes.length liBv.toNat) ++
                          asciiBytes kw) ⋆ (Eq mSc ⋆ R)) mlB)
                  · rintro _Jb ⟨posB, ⟨⟩⟩ mlB hmB
                    dsimp only [Blocks.get]
                    apply wp_call_put_ref hRef hmB; intro p6 m6 h6
                    apply wp_call_put_chunk hChunk h6; intro p7 m7 h7
                    apply hQ p7 m7
                    refine stepScene_thaw hmSc ?_
                    dsimp only [Arg.val] at h7
                    rw [hElId] at h7
                    rw [getD_eq_getElem_step sc.loops liBv.toNat hLi]
                    unfold stepLoopOneBytes
                    have hTail : chunkBytesLE (0x000A3B292E542E2C : BitVec 64).toNat
                        (7 : BitVec 64).toNat = asciiBytes ",.T.);\n" := by decide
                    dsimp only [preLp, oeStart, kw] at h7
                    simpa only [List.append_assoc, hTail] using h7
                  · intro Jb hJb
                    dsimp only [Arg.val] at h5
                    rw [hFbId] at h5
                    have hEnd2 : chunkBytesLE (0x000000000A3B2929 : BitVec 64).toNat
                        (4 : BitVec 64).toNat = asciiBytes "));\n" := by decide
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hIoNe : (sc.loops[liBv.toNat]'hLi).isOuter ≠ 0 := by
                            have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                                (sc.loops[liBv.toNat]'hLi).isOuter) = 0 := by assumption
                            intro h0; apply hc; apply BitVec.eq_of_toNat_eq
                            rw [hIoNat, h0]; rfl
                          apply wp_call_put_str16 hStr16 h5; intro pA mA hA
                          apply wp_call_put_chunk hChunk hA; intro pB mB hB
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              dsimp only [Arg.val] at hB
                              have hFob : chunkBytesLE (0x554F5F454341463D : BitVec 64).toNat 8 ++
                                  (chunkBytesLE (0x4E554F425F524554 : BitVec 64).toNat 8 ++
                                  chunkBytesLE (0x0000002C27272844 : BitVec 64).toNat
                                    (5 : BitVec 64).toNat) =
                                  asciiBytes "=FACE_OUTER_BOUND(''," := by decide
                              dsimp only [kw]; rw [ite_eq_left hIoNe]
                              simpa only [List.append_assoc, hEnd2, hFob] using hB
                      · ftactic =>
                          have hIoEq : (sc.loops[liBv.toNat]'hLi).isOuter = 0 := by
                            have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                (sc.loops[liBv.toNat]'hLi).isOuter) = 0 := by assumption
                            have h1 := congrArg BitVec.toNat hc
                            rw [hIoNat] at h1; simpa using h1
                          apply wp_call_put_chunk hChunk h5; intro pA mA hA
                          apply wp_call_put_chunk hChunk hA; intro pB mB hB
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              dsimp only [Arg.val] at hB
                              have hFb : chunkBytesLE (0x4F425F454341463D : BitVec 64).toNat
                                  (8 : BitVec 64).toNat ++
                                  chunkBytesLE (0x002C272728444E55 : BitVec 64).toNat
                                    (7 : BitVec 64).toNat =
                                  asciiBytes "=FACE_BOUND(''," := by decide
                              dsimp only [kw]; rw [ite_eq_right (by omega)]
                              simpa only [List.append_assoc, hEnd2, hFb] using hB

#assert_std3 brep_step_emit_loop_one_wp

/-- 22. `brep_step_emit_loops_wp`. -/
public theorem brep_step_emit_loops_wp (Γ : Env)
    (hOne : Γ.Has "brep_step_emit_loop_one" brepStepEmitLoopOneSpec) :
    ∀ xs m Q X, brepStepEmitLoopsSpec xs m Q X →
      Func.wp Γ brep_step_emit_loops.body xs m Q X := by
  dsimp [brep_step_emit_loops]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepScene_freeze hm
  have hmSc' := hmSc; rcases hmSc' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lNl, _, _, _, _,
    _, _, _, ⟨hLl, _⟩, _⟩
  have hNlLoad := load_from_frozen hmF lNl
  have hmRest := stepScene_thaw hmSc hmF
  unfold Func.wp brep_step_emit_loops_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st hNlLoad
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (pos, i, ()) ml =>
          i.toNat ≤ sc.loops.length ∧
          (StepBufState bufPtr capBv.toNat pos
            (emitted ++ stepRangeBytes i.toNat
              (fun k => stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length k
                (sc.loops.getD k default))) ⋆
            StepSceneAt descPtr sc ⋆ R) ml)
        (μ := fun (_, i, ()) => sc.loops.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        simpa [stepRangeBytes] using hmRest
      · rename_i ml ih hiLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < sc.loops.length := by omega
              apply wp_call_emit_loop_one hOne hValid hiLt hmL
              intro pos' m' hm'
              have hStep : emitted ++
                  stepRangeBytes i.toNat
                    (fun k => stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length k
                      (sc.loops.getD k default)) ++
                  stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length i.toNat
                    (sc.loops.getD i.toNat default) =
                  emitted ++ stepRangeBytes (i.toNat + 1)
                    (fun k => stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length k
                      (sc.loops.getD k default)) := by
                rw [List.append_assoc, ← stepRangeBytes_succ]
              rw [hStep] at hm'
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : pos' = stepOvf := by assumption
                    subst hOvf
                    unfold stepLoopsBytes
                    exact stepBufState_ovf_range (by omega) hm'
                · ftactic =>
                    change sc.loops.length - (i + 1).toNat < sc.loops.length - i.toNat; omega
                · ftactic =>
                    refine ⟨by omega, ?_⟩
                    rw [hi1]; exact hm'
          · ftactic =>
              have hiEnd : i.toNat = sc.loops.length := by omega
              rw [hiEnd] at hmL
              exact hmL

#assert_std3 brep_step_emit_loops_wp
#assert_std3 stepRangeBytes_prefix_exists
#assert_std3 stepBufState_ovf_range
#assert_std3 stepScene_freeze
#assert_std3 stepScene_thaw
#assert_std3 load_from_frozen
#assert_std3 bv64_cpId_toNat
#assert_std3 bv64_vpId_toNat
#assert_std3 bv64_edgeBase_toNat
#assert_std3 bv64_heBase_toNat
#assert_std3 bv64_loopBase_toNat
#assert_std3 bv64_faceBase_toNat

end LeanQbe.T.Examples.BRep.Proofs
