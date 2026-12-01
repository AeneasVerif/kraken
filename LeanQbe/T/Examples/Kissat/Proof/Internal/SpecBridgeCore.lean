/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SlabChain

/-!
# Refinement Bridge for `Spec.Internal.kissat_init_workspace` (`Proof.Internal.SpecBridgeCore`)

Bridges Kissat's proven `Proof.Internal.Spec.fullM6MemInitExactSpec`
to the clean `FullMem`-free contract `Spec.Internal.kissatInitWorkspaceSpec` (`<= std3`, `0 unsafe`,
zero edits to tracked legacy `Proof/` files).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem fArr8B {a : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    (hn : xs.length = n) (hbd : n ≤ 2 ^ 64) {f : Mem 64} (hf : array (t := i8) a xs f) :
    region a n f := by
  simpa [Ty.bytes, Ty.size, i8, hn] using
    array_to_region (t := i8) (by simp [Ty.bytes, Ty.size, i8, hn, hbd]) hf

private theorem fArr32B {a : BitVec 64} {xs : List (BitVec 32)} {n m : Nat}
    (hn : xs.length = n) (hm : 4 * n = m) (hbd : m ≤ 2 ^ 64) {f : Mem 64}
    (hf : array (t := i32) a xs f) : region a m f := by
  simpa [Ty.bytes, Ty.size, i32, hn, hm] using
    array_to_region (t := i32) (by simp [Ty.bytes, Ty.size, i32, hn]; omega) hf

private theorem fArr64B {a : BitVec 64} {xs : List (BitVec 64)} {n m : Nat}
    (hn : xs.length = n) (hm : 8 * n = m) (hbd : m ≤ 2 ^ 64) {f : Mem 64}
    (hf : array64 a xs f) : region a m f := by
  simpa [Ty.bytes, Ty.size, i64, hn, hm] using
    array_to_region (t := i64) (xs := xs) (by simp [Ty.bytes, Ty.size, i64, hn]; omega)
      ((array64_eq_array a xs) ▸ hf)

private def padRegSegB (active stride : Nat) (hle : active ≤ stride) : SlabSeg where
  stride := stride
  pred a := region a active ⋆ region (a + BitVec.ofNat 64 active) (stride - active)
  toReg a m hfit h := (congrFun (region_merge_eq (by omega) hfit) m).mp h

private def segsArrVals (c : FullCfg) : List SlabSeg :=
  let v := padRegSegB (2 * c.max_vars) (valsBytes c.max_vars) (valsBytes_ge c.max_vars)
  [v, v, v]

private def segsArrMarksA (c : FullCfg) : List SlabSeg :=
  let mk := padRegSegB c.max_vars (markBytes c.max_vars) (markBytes_ge c.max_vars)
  [mk, mk]

private def segsArrMarksB (c : FullCfg) : List SlabSeg :=
  let mk := padRegSegB c.max_vars (markBytes c.max_vars) (markBytes_ge c.max_vars)
  [mk, mk, mk]

private def segsArrU32_5 (c : FullCfg) : List SlabSeg :=
  let u := padRegSegB (4 * c.max_vars) (u32FullBytes c.max_vars) (u32FullBytes_ge4 c.max_vars)
  [u, u, u, u, u]

private def segsArrU32C (c : FullCfg) : List SlabSeg :=
  let u := padRegSegB (4 * c.max_vars) (u32FullBytes c.max_vars) (u32FullBytes_ge4 c.max_vars)
  let uf := padRegSegB (4 * (c.max_vars + 1)) (u32FullBytes c.max_vars)
    (u32FullBytes_ge c.max_vars)
  [u, u, u, uf, uf]

private def segsArrPreGlue (c : FullCfg) : List SlabSeg :=
  let r8 := SlabSeg.ofRegion (8 * c.max_vars)
  [SlabSeg.ofRegion (16 * c.max_vars), r8, r8, r8, r8, r8, r8, r8, r8,
   SlabSeg.ofRegion (8 * c.minDepth)]

private def segsArrMidScr (c : FullCfg) : List SlabSeg :=
  [SlabSeg.ofRegion 64, SlabSeg.ofRegion (4 * c.arena_cap),
   SlabSeg.ofRegion (4 * c.wcap), SlabSeg.ofRegion (12 * c.delayed_cap),
   SlabSeg.ofRegion (4 * c.red_cap), SlabSeg.ofRegion (4 * c.extend_cap)]

private theorem cfg_glue_scratch_ptrs (c : FullCfg) :
    c.pVals.toNat = c.hdr.toNat + 1152 ∧
    c.pGlueUsed = c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars - 320) ∧
    c.pLastLearned = c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars - 64) ∧
    c.pScratchBuf = c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars +
      4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) := by
  have hmx := c.hmaxv; have hmd := fullMinDepthOf_le c.max_vars
  have hfx := fullFixedBytes_lt c.hmaxv
  unfold dimacsBound at *
  have hfb : fullFixedBytes c.max_vars = 1472 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars + 80 * c.max_vars +
      8 * fullMinDepthOf c.max_vars := rfl
  have hpv : c.pVals = c.hdr + BitVec.ofNat 64 1152 := rfl
  have h1 : c.pMark = c.hdr + BitVec.ofNat 64 (1152 + 3 * valsBytes c.max_vars) := by
    unfold FullCfg.pMark FullCfg.pLitMark FullCfg.pWalkVals FullCfg.pVals
    repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have h2 : c.pFlags = c.hdr + BitVec.ofNat 64
      (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars) := by
    unfold FullCfg.pFlags FullCfg.pWalkBest FullCfg.pPhasesBest FullCfg.pPhasesTarget
      FullCfg.pPhases
    rw [h1]; repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have h3 : c.pTmp = c.hdr + BitVec.ofNat 64
      (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars +
        5 * u32FullBytes c.max_vars) := by
    unfold FullCfg.pTmp FullCfg.pTrailPos FullCfg.pTrail FullCfg.pReason FullCfg.pLevel
    rw [h2]; repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have h4 : c.pQPrev = c.hdr + BitVec.ofNat 64
      (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars +
        10 * u32FullBytes c.max_vars) := by
    unfold FullCfg.pQPrev FullCfg.pShrinkStk FullCfg.pMinClr FullCfg.pPos FullCfg.pHeap
    rw [h3]; repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have h5 : c.pWvec = c.hdr + BitVec.ofNat 64
      (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars +
        15 * u32FullBytes c.max_vars) := by
    unfold FullCfg.pWvec FullCfg.pFrameDec FullCfg.pFrameTrail FullCfg.pQStamp FullCfg.pQNext
    rw [h4]; repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have hgu : c.pGlueUsed = c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars - 320) := by
    unfold FullCfg.pGlueUsed FullCfg.pMinStk FullCfg.pSimSig FullCfg.pScore FullCfg.pTarjanReach
      FullCfg.pTarjanMark FullCfg.pWorkStk2 FullCfg.pWorkStk1 FullCfg.pWsort FullCfg.pRepr
      FullCfg.minDepth
    rw [h5]; repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); rw [hfb]; omega
  have hll : c.pLastLearned = c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars - 64) := by
    unfold FullCfg.pLastLearned; rw [hgu, ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have hsb : c.pScratchBuf = c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars +
      4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) := by
    unfold FullCfg.pScratchBuf FullCfg.pExtendStk FullCfg.pRedRefs FullCfg.pDelayed
      FullCfg.pWstk FullCfg.pArena
    rw [show c.pLastLearned + BitVec.ofNat 64 64 =
      c.hdr + BitVec.ofNat 64 (fullFixedBytes c.max_vars) from by
        rw [hll, ptr_add_ofNat]; apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega]
    repeat rw [ptr_add_ofNat]
    apply congrArg (c.hdr + BitVec.ofNat 64 ·); omega
  have hfit := c.havail_fit; have hsz := c.hsize
  have hpv_to : c.pVals.toNat = c.hdr.toNat + 1152 := by
    rw [hpv]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 1152 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hpv_to, hgu, hll, hsb⟩

private theorem sep_7_to_5_2 {A1 A2 A3 A4 A5 A6 A7 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) m) :
    ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ (A6 ⋆ A7)) m := sep_cast h (by ac_rfl)

private theorem sep_5_to_2_3 {A1 A2 A3 A4 A5 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) m) :
    ((A1 ⋆ A2) ⋆ (A3 ⋆ A4 ⋆ A5)) m := sep_cast h (by ac_rfl)

private theorem sep_6_to_3_3 {A1 A2 A3 A4 A5 A6 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) m) :
    ((A1 ⋆ A2 ⋆ A3) ⋆ (A4 ⋆ A5 ⋆ A6)) m := sep_cast h (by ac_rfl)

private theorem sep_4_to_2_1_1 {A1 A2 A3 A4 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4) m) :
    ((A1 ⋆ A2) ⋆ A3 ⋆ A4) m := sep_cast h (by ac_rfl)

private theorem sep_4_to_3_1 {A1 A2 A3 A4 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4) m) :
    ((A1 ⋆ A2 ⋆ A3) ⋆ A4) m := sep_cast h (by ac_rfl)

private theorem sep_core_regrp {B U1 U2 C1 P1 M : Mem 64 → Prop} {m : Mem 64}
    (h : (((B ⋆ (U1 ⋆ U2)) ⋆ (C1 ⋆ P1)) ⋆ M) m) :
    (B ⋆ U1 ⋆ (U2 ⋆ C1) ⋆ P1 ⋆ M) m := sep_cast h (by ac_rfl)

private theorem sep_scr_regrp {B U2 U3 W1 P2 G L D S : Mem 64 → Prop} {m : Mem 64}
    (h : ((((B ⋆ (U2 ⋆ U3)) ⋆ W1) ⋆ ((P2 ⋆ G) ⋆ L)) ⋆ (D ⋆ S)) m) :
    (B ⋆ (U2 ⋆ U3) ⋆ (W1 ⋆ P2) ⋆ (G ⋆ (L ⋆ D) ⋆ S)) m := sep_cast h (by ac_rfl)

private theorem sep_bytes_3_5 {V1 V2 MV V3 M1 M2 M3 M4 : Mem 64 → Prop} {m : Mem 64}
    (h : ((V1 ⋆ V2 ⋆ MV) ⋆ (V3 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4)) m) :
    ((V1 ⋆ V3 ⋆ V2) ⋆ (MV ⋆ M1) ⋆ (M2 ⋆ M3 ⋆ M4)) m := sep_cast h (by ac_rfl)

private theorem sep_pad8_split {P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    ((P1 ⋆ P2 ⋆ P3) ⋆ (P4 ⋆ P5) ⋆ (P6 ⋆ P7 ⋆ P8)) m := sep_cast h (by ac_rfl)

private theorem sep_3grp_inter {A B C P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B ⋆ C) ⋆ (P ⋆ Q ⋆ R)) m) :
    ((A ⋆ P) ⋆ (B ⋆ Q) ⋆ (C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep_bytes_full
    {V1 V2 MV V3 M1 M2 M3 M4 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (h : (((V1 ⋆ V2 ⋆ MV) ⋆ (V3 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4)) ⋆
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m) :
    (((V1 ⋆ V3 ⋆ V2) ⋆ (P1 ⋆ P2 ⋆ P3)) ⋆
      ((MV ⋆ M1) ⋆ (P4 ⋆ P5)) ⋆
      ((M2 ⋆ M3 ⋆ M4) ⋆ (P6 ⋆ P7 ⋆ P8))) m := by
  have h1 : (((V1 ⋆ V3 ⋆ V2) ⋆ (MV ⋆ M1) ⋆ (M2 ⋆ M3 ⋆ M4)) ⋆
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m :=
    sep_mono (fun _ h0 => sep_bytes_3_5 h0) h
  have h2 : (((V1 ⋆ V3 ⋆ V2) ⋆ (MV ⋆ M1) ⋆ (M2 ⋆ M3 ⋆ M4)) ⋆
      ((P1 ⋆ P2 ⋆ P3) ⋆ (P4 ⋆ P5) ⋆ (P6 ⋆ P7 ⋆ P8))) m :=
    sep_mono_r (fun _ h0 => sep_pad8_split h0) h1
  exact sep_3grp_inter h2

private theorem sep_u32bc_outer {A1 A2 B1 B2 P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (((A1 ⋆ A2) ⋆ (B1 ⋆ B2)) ⋆ P1 ⋆ P2) m) :
    (((A1 ⋆ B1) ⋆ P1) ⋆ ((A2 ⋆ B2) ⋆ P2)) m := sep_cast h (by ac_rfl)

private theorem sep_u32b_5 {T M H P S : Mem 64 → Prop} {m : Mem 64}
    (h : ((T ⋆ M) ⋆ (H ⋆ P ⋆ S)) m) : (T ⋆ H ⋆ P ⋆ M ⋆ S) m := sep_cast h (by ac_rfl)

private theorem sep_u32c_5 {FT FD QP QN QS : Mem 64 → Prop} {m : Mem 64}
    (h : ((FT ⋆ FD) ⋆ (QP ⋆ QN ⋆ QS)) m) : (QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD) m := sep_cast h (by ac_rfl)

private theorem sep_preglue_10 {W R M A1 A2 A3 A4 A5 S1 S2 : Mem 64 → Prop} {m : Mem 64}
    (h : ((W ⋆ R ⋆ M) ⋆ ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ (S1 ⋆ S2))) m) :
    (W ⋆ R ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ S1 ⋆ S2 ⋆ M) m := sep_cast h (by ac_rfl)

private theorem sep_post_outer {M G L D S SL : Mem 64 → Prop} {m : Mem 64}
    (h : ((M ⋆ (G ⋆ (L ⋆ D) ⋆ S)) ⋆ SL) m) :
    (((G ⋆ (L ⋆ M ⋆ D)) ⋆ S) ⋆ SL) m := sep_cast h (by ac_rfl)

private theorem sep_mid6 {L A W D R E : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (A ⋆ W) ⋆ (D ⋆ R ⋆ E)) m) :
    (L ⋆ A ⋆ W ⋆ D ⋆ R ⋆ E) m := sep_cast h (by ac_rfl)

private theorem sep_flat_assoc {G123 G4 G5 G6 G7 G8 : Mem 64 → Prop} {m : Mem 64}
    (h : ((((G123 ⋆ G4) ⋆ (G5 ⋆ G6)) ⋆ G7) ⋆ G8) m) :
    (((((G123 ⋆ G4) ⋆ G5) ⋆ G6) ⋆ G7) ⋆ G8) m := sep_cast h (by ac_rfl)

private theorem sep_3_3_inter {A1 A2 A3 B1 B2 B3 : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2 ⋆ A3) ⋆ (B1 ⋆ B2 ⋆ B3)) m) :
    ((A1 ⋆ B1) ⋆ ((A2 ⋆ B2) ⋆ (A3 ⋆ B3))) m := sep_cast h (by ac_rfl)

private theorem sep_2_2_inter {A1 A2 B1 B2 : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2)) m) :
    ((A1 ⋆ B1) ⋆ (A2 ⋆ B2)) m := sep_cast h (by ac_rfl)

private theorem sep_5_5_inter {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5)) m) :
    ((A1 ⋆ B1) ⋆ ((A2 ⋆ B2) ⋆ ((A3 ⋆ B3) ⋆ ((A4 ⋆ B4) ⋆ (A5 ⋆ B5))))) m :=
  sep_cast h (by ac_rfl)

private theorem sep_10_rassoc {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10) m) :
    (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ A10))))))))) m :=
  sep_cast h (by ac_rfl)

private theorem sep_6_rassoc {A1 A2 A3 A4 A5 A6 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) m) :
    (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ A6))))) m :=
  sep_cast h (by ac_rfl)

private theorem regroup_9_bundles {A1 A2 A3 A4 A5 B1 B2 B3 B4 : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4)) m) :
    ((A1 ⋆ B1) ⋆ A2 ⋆ (A3 ⋆ B2) ⋆ (A4 ⋆ B3) ⋆ (A5 ⋆ B4)) m :=
  sep_cast h (by ac_rfl)

private theorem regroup_10_pads {G1 G2 G3 G4 G5 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64}
    (h : ((G1 ⋆ G2 ⋆ G3 ⋆ G4 ⋆ G5) ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5)) m) :
    ((((G1 ⋆ P1) ⋆ (G2 ⋆ P2) ⋆ (G3 ⋆ P3 ⋆ P4)) ⋆ G4) ⋆ (G5 ⋆ P5)) m :=
  sep_cast h (by ac_rfl)

private theorem core_to_bundles {c : FullCfg} {sc : FullCoreState}
    (hk : sc.LengthsOk c) {m : Mem 64} (hm : FullCoreArrays c sc m) :
    ((region c.pVals (2 * c.max_vars) ⋆ region c.pLitMark (2 * c.max_vars) ⋆
        region c.pMark c.max_vars) ⋆
      (region c.pFlags (4 * c.max_vars) ⋆ region c.pLevel (4 * c.max_vars) ⋆
        region c.pReason (4 * c.max_vars) ⋆ region c.pTrail (4 * c.max_vars) ⋆
        region c.pTrailPos (4 * c.max_vars)) ⋆
      ((region c.pTmp (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars)) ⋆
        (region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
          region c.pFrameDec (4 * (c.max_vars + 1)))) ⋆
      (region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
        region c.pMinStk (8 * c.minDepth)) ⋆
      (region c.pArena (4 * c.arena_cap) ⋆ region c.pWstk (4 * c.wcap))) m := by
  have hmx := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hmd := fullMinDepthOf_le c.max_vars
  unfold dimacsBound at *
  unfold FullCoreArrays FullCoreByteArrs FullCoreU32A FullCoreU32B FullCoreDynArrs at hm
  have hm1 : ((region c.pVals (2 * c.max_vars) ⋆ region c.pLitMark (2 * c.max_vars) ⋆
        region c.pMark c.max_vars) ⋆
      (region c.pFlags (4 * c.max_vars) ⋆ region c.pLevel (4 * c.max_vars) ⋆
        region c.pReason (4 * c.max_vars) ⋆ region c.pTrail (4 * c.max_vars) ⋆
        region c.pTrailPos (4 * c.max_vars) ⋆ region c.pTmp (4 * c.max_vars) ⋆
        region c.pMinClr (4 * c.max_vars)) ⋆
      (region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆ region c.pFrameDec (4 * (c.max_vars + 1)) ⋆
        region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
        region c.pMinStk (8 * c.minDepth)) ⋆
      (region c.pArena (4 * c.arena_cap) ⋆ region c.pWstk (4 * c.wcap))) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2 (sep_mono2 (fun _ hf => fArr8B hk.vals_len (by omega) hf)
            (fun _ hf => fArr8B hk.lit_mark_len (by omega) hf))
            (fun _ hf => fArr8B hk.mrk_len (by omega) hf))
          (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
            (fun _ hf => fArr32B hk.flags_len rfl (by omega) hf)
            (fun _ hf => fArr32B hk.lvl_len rfl (by omega) hf))
            (fun _ hf => fArr32B hk.rsns_len rfl (by omega) hf))
            (fun _ hf => fArr32B hk.trl_len rfl (by omega) hf))
            (fun _ hf => fArr32B hk.trail_pos_len rfl (by omega) hf))
            (fun _ hf => fArr32B hk.tmp_len_arr rfl (by omega) hf))
            (fun _ hf => fArr32B hk.min_clr_len_arr rfl (by omega) hf)))
        (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
          (fun _ hf => fArr32B hk.frame_trail_len rfl (by omega) hf)
          (fun _ hf => fArr32B hk.frame_dec_len rfl (by omega) hf))
          (fun _ hf => fArr32B (m := 16 * c.max_vars) hk.wvec_len (by omega) (by omega) hf))
          (fun _ hf => fArr32B (m := 8 * c.max_vars) hk.repr_len (by omega) (by omega) hf))
          (fun _ hf => fArr32B (m := 8 * c.minDepth) hk.min_stk_len
            (by unfold FullCfg.minDepth; omega) (by unfold FullCfg.minDepth; omega) hf)))
      (sep_mono2 (fun _ hf => fArr32B hk.arena_len_arr rfl (by omega) hf)
        (fun _ hf => fArr32B hk.wstk_len_arr rfl (by omega) hf)) m hm
  have hm2 := sep_mono2 (sep_mono2 (sep_mono2 (fun _ h => h)
    (fun _ h => sep_7_to_5_2 h))
    (fun _ h => sep_5_to_2_3 h))
    (fun _ h => h) m hm1
  exact sep_core_regrp hm2

private theorem scratch_to_bundles {c : FullCfg} {ss : FullScratch}
    (hs : ss.LengthsOk c) {m : Mem 64} (hm : FullScratchArrays c ss m) :
    ((region c.pWalkVals (2 * c.max_vars) ⋆ region c.pPhases c.max_vars ⋆
        region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
        region c.pWalkBest c.max_vars) ⋆
      ((region c.pHeap (4 * c.max_vars) ⋆ region c.pPos (4 * c.max_vars) ⋆
          region c.pShrinkStk (4 * c.max_vars)) ⋆
        (region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
          region c.pQStamp (4 * c.max_vars))) ⋆
      ((region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
          region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
          region c.pTarjanReach (8 * c.max_vars)) ⋆
        (region c.pScore (8 * c.max_vars) ⋆ region c.pSimSig (8 * c.max_vars))) ⋆
      (array (t := i32) c.pGlueUsed ss.glue_used ⋆
        (region c.pLastLearned 64 ⋆
          (region c.pDelayed (12 * c.delayed_cap) ⋆ region c.pRedRefs (4 * c.red_cap) ⋆
            region c.pExtendStk (4 * c.extend_cap))) ⋆
        array (t := i32) c.pScratchBuf ss.scratch_buf)) m := by
  have hmx := c.hmaxv; have hd := c.hdel; have hr := c.hred; have he := c.hext
  unfold dimacsBound at *
  unfold FullScratchArrays FullScrByteArrs FullScrU32A FullScrWksArrs FullScrMetaArrs
    FullScrDynArrs at hm
  have hm1 : ((region c.pWalkVals (2 * c.max_vars) ⋆ region c.pPhases c.max_vars ⋆
        region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
        region c.pWalkBest c.max_vars) ⋆
      (region c.pHeap (4 * c.max_vars) ⋆ region c.pPos (4 * c.max_vars) ⋆
        region c.pShrinkStk (4 * c.max_vars) ⋆ region c.pQPrev (4 * c.max_vars) ⋆
        region c.pQNext (4 * c.max_vars) ⋆ region c.pQStamp (4 * c.max_vars)) ⋆
      (region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
        region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
        region c.pTarjanReach (8 * c.max_vars)) ⋆
      (region c.pScore (8 * c.max_vars) ⋆ region c.pSimSig (8 * c.max_vars) ⋆
        array (t := i32) c.pGlueUsed ss.glue_used ⋆ region c.pLastLearned 64) ⋆
      (region c.pDelayed (12 * c.delayed_cap) ⋆ region c.pRedRefs (4 * c.red_cap) ⋆
        region c.pExtendStk (4 * c.extend_cap) ⋆
        array (t := i32) c.pScratchBuf ss.scratch_buf)) m :=
    sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
      (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
        (fun _ hf => fArr8B hs.walk_vals_len (by omega) hf)
        (fun _ hf => fArr8B hs.phases_len (by omega) hf))
        (fun _ hf => fArr8B hs.phases_target_len (by omega) hf))
        (fun _ hf => fArr8B hs.phases_best_len (by omega) hf))
        (fun _ hf => fArr8B hs.walk_best_len (by omega) hf))
      (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
        (fun _ hf => fArr32B hs.heap_len_arr rfl (by omega) hf)
        (fun _ hf => fArr32B hs.pos_len rfl (by omega) hf))
        (fun _ hf => fArr32B hs.shrink_stk_len rfl (by omega) hf))
        (fun _ hf => fArr32B hs.q_prev_len rfl (by omega) hf))
        (fun _ hf => fArr32B hs.q_next_len rfl (by omega) hf))
        (fun _ hf => fArr32B hs.q_stamp_len rfl (by omega) hf)))
      (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
        (fun _ hf => fArr32B (m := 8 * c.max_vars) hs.wsort_len (by omega) (by omega) hf)
        (fun _ hf => fArr32B (m := 8 * c.max_vars) hs.work_stk1_len (by omega) (by omega) hf))
        (fun _ hf => fArr32B (m := 8 * c.max_vars) hs.work_stk2_len (by omega) (by omega) hf))
        (fun _ hf => fArr32B (m := 8 * c.max_vars) hs.tarjan_mark_len (by omega) (by omega) hf))
        (fun _ hf => fArr32B (m := 8 * c.max_vars) hs.tarjan_reach_len (by omega) (by omega) hf)))
      (sep_mono2 (sep_mono2 (sep_mono2
        (fun _ hf => fArr64B hs.score_len rfl (by omega) hf)
        (fun _ hf => fArr64B hs.sim_sig_len rfl (by omega) hf))
        (fun _ h => h))
        (fun _ hf => fArr32B (m := 64) hs.last_learned_len (by decide) (by decide) hf)))
      (sep_mono2 (sep_mono2 (sep_mono2
        (fun _ hf => fArr32B (m := 12 * c.delayed_cap) hs.delayed_len_arr
          (by omega) (by omega) hf)
        (fun _ hf => fArr32B hs.red_refs_len rfl (by omega) hf))
        (fun _ hf => fArr32B hs.extend_stk_len rfl (by omega) hf))
        (fun _ h => h)) m hm
  have hm2 := sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
    (fun _ h => h) (fun _ h => sep_6_to_3_3 h))
    (fun _ h => h)) (fun _ h => sep_4_to_2_1_1 h))
    (fun _ h => sep_4_to_3_1 h) m hm1
  exact sep_scr_regrp hm2

private theorem step_bytes (c : FullCfg) {m : Mem 64}
    (h : (((region c.pVals (2 * c.max_vars) ⋆ region c.pLitMark (2 * c.max_vars) ⋆
        region c.pMark c.max_vars) ⋆
      (region c.pWalkVals (2 * c.max_vars) ⋆ region c.pPhases c.max_vars ⋆
        region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
        region c.pWalkBest c.max_vars)) ⋆
      (region (c.pVals + BitVec.ofNat 64 (2 * c.max_vars)) (valsBytes c.max_vars - 2 * c.max_vars) ⋆
       region (c.pWalkVals + BitVec.ofNat 64 (2 * c.max_vars))
         (valsBytes c.max_vars - 2 * c.max_vars) ⋆
       region (c.pLitMark + BitVec.ofNat 64 (2 * c.max_vars))
         (valsBytes c.max_vars - 2 * c.max_vars) ⋆
       region (c.pMark + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
       region (c.pPhases + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
       region (c.pPhasesTarget + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
       region (c.pPhasesBest + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
       region (c.pWalkBest + BitVec.ofNat 64 c.max_vars)
         (markBytes c.max_vars - c.max_vars))) m) :
    (((region c.pVals (2 * c.max_vars) ⋆ region c.pWalkVals (2 * c.max_vars) ⋆
        region c.pLitMark (2 * c.max_vars)) ⋆
       (region (c.pVals + BitVec.ofNat 64 (2 * c.max_vars))
          (valsBytes c.max_vars - 2 * c.max_vars) ⋆
        region (c.pWalkVals + BitVec.ofNat 64 (2 * c.max_vars))
          (valsBytes c.max_vars - 2 * c.max_vars) ⋆
        region (c.pLitMark + BitVec.ofNat 64 (2 * c.max_vars))
          (valsBytes c.max_vars - 2 * c.max_vars))) ⋆
      ((region c.pMark c.max_vars ⋆ region c.pPhases c.max_vars) ⋆
       (region (c.pMark + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
        region (c.pPhases + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars))) ⋆
      ((region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
          region c.pWalkBest c.max_vars) ⋆
       (region (c.pPhasesTarget + BitVec.ofNat 64 c.max_vars)
          (markBytes c.max_vars - c.max_vars) ⋆
        region (c.pPhasesBest + BitVec.ofNat 64 c.max_vars)
          (markBytes c.max_vars - c.max_vars) ⋆
        region (c.pWalkBest + BitVec.ofNat 64 c.max_vars)
          (markBytes c.max_vars - c.max_vars)))) m :=
  sep_bytes_full h

private theorem step_u32bc (c : FullCfg) {m : Mem 64}
    (h : ((((region c.pTmp (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars)) ⋆
          (region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
            region c.pFrameDec (4 * (c.max_vars + 1)))) ⋆
        ((region c.pHeap (4 * c.max_vars) ⋆ region c.pPos (4 * c.max_vars) ⋆
            region c.pShrinkStk (4 * c.max_vars)) ⋆
          (region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
            region c.pQStamp (4 * c.max_vars)))) ⋆
        c.padU32B ⋆ c.padU32C) m) :
    (((region c.pTmp (4 * c.max_vars) ⋆ region c.pHeap (4 * c.max_vars) ⋆
        region c.pPos (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars) ⋆
        region c.pShrinkStk (4 * c.max_vars)) ⋆ c.padU32B) ⋆
      ((region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
          region c.pQStamp (4 * c.max_vars) ⋆ region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
          region c.pFrameDec (4 * (c.max_vars + 1))) ⋆ c.padU32C)) m :=
  sep_mono2 (sep_mono2 (fun _ x => sep_u32b_5 x) (fun _ x => x))
    (sep_mono2 (fun _ x => sep_u32c_5 x) (fun _ x => x)) m (sep_u32bc_outer h)

private theorem step_preglue (c : FullCfg) {m : Mem 64}
    (h : ((region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
        region c.pMinStk (8 * c.minDepth)) ⋆
      ((region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
          region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
          region c.pTarjanReach (8 * c.max_vars)) ⋆
        (region c.pScore (8 * c.max_vars) ⋆ region c.pSimSig (8 * c.max_vars)))) m) :
    (region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
      region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
      region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
      region c.pTarjanReach (8 * c.max_vars) ⋆ region c.pScore (8 * c.max_vars) ⋆
      region c.pSimSig (8 * c.max_vars) ⋆ region c.pMinStk (8 * c.minDepth)) m :=
  sep_preglue_10 h

private theorem step_post (c : FullCfg) (s : FullState) {m : Mem 64}
    (h : (((region c.pArena (4 * c.arena_cap) ⋆ region c.pWstk (4 * c.wcap)) ⋆
        (array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
          (region c.pLastLearned 64 ⋆
            (region c.pDelayed (12 * c.delayed_cap) ⋆ region c.pRedRefs (4 * c.red_cap) ⋆
              region c.pExtendStk (4 * c.extend_cap))) ⋆
          array (t := i32) c.pScratchBuf s.scratch.scratch_buf)) ⋆
      region c.pSlack c.slack) m) :
    (((array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
        (region c.pLastLearned 64 ⋆ region c.pArena (4 * c.arena_cap) ⋆
          region c.pWstk (4 * c.wcap) ⋆ region c.pDelayed (12 * c.delayed_cap) ⋆
          region c.pRedRefs (4 * c.red_cap) ⋆ region c.pExtendStk (4 * c.extend_cap))) ⋆
        array (t := i32) c.pScratchBuf s.scratch.scratch_buf) ⋆
      region c.pSlack c.slack) m :=
  sep_mono2 (sep_mono2 (sep_mono2 (fun _ x => x) (fun _ x => sep_mid6 x))
    (fun _ x => x)) (fun _ x => x) m (sep_post_outer h)

private theorem fullArrs_to_flatRegs {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) {m : Mem 64}
    (hm : (FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad) m) :
    (((((((region c.pVals (2 * c.max_vars) ⋆ region c.pWalkVals (2 * c.max_vars) ⋆
            region c.pLitMark (2 * c.max_vars)) ⋆
           (region (c.pVals + BitVec.ofNat 64 (2 * c.max_vars))
              (valsBytes c.max_vars - 2 * c.max_vars) ⋆
            region (c.pWalkVals + BitVec.ofNat 64 (2 * c.max_vars))
              (valsBytes c.max_vars - 2 * c.max_vars) ⋆
            region (c.pLitMark + BitVec.ofNat 64 (2 * c.max_vars))
              (valsBytes c.max_vars - 2 * c.max_vars))) ⋆
          ((region c.pMark c.max_vars ⋆ region c.pPhases c.max_vars) ⋆
           (region (c.pMark + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
            region (c.pPhases + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars))) ⋆
          ((region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
              region c.pWalkBest c.max_vars) ⋆
           (region (c.pPhasesTarget + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars) ⋆
            region (c.pPhasesBest + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars) ⋆
            region (c.pWalkBest + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars)))) ⋆
         ((region c.pFlags (4 * c.max_vars) ⋆ region c.pLevel (4 * c.max_vars) ⋆
             region c.pReason (4 * c.max_vars) ⋆ region c.pTrail (4 * c.max_vars) ⋆
             region c.pTrailPos (4 * c.max_vars)) ⋆ c.padU32A)) ⋆
        ((region c.pTmp (4 * c.max_vars) ⋆ region c.pHeap (4 * c.max_vars) ⋆
            region c.pPos (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars) ⋆
            region c.pShrinkStk (4 * c.max_vars)) ⋆ c.padU32B)) ⋆
       ((region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
           region c.pQStamp (4 * c.max_vars) ⋆ region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
           region c.pFrameDec (4 * (c.max_vars + 1))) ⋆ c.padU32C) ⋆
       (region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
         region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
         region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
         region c.pTarjanReach (8 * c.max_vars) ⋆ region c.pScore (8 * c.max_vars) ⋆
         region c.pSimSig (8 * c.max_vars) ⋆ region c.pMinStk (8 * c.minDepth))) ⋆
      (((array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
          (region c.pLastLearned 64 ⋆ region c.pArena (4 * c.arena_cap) ⋆
           region c.pWstk (4 * c.wcap) ⋆ region c.pDelayed (12 * c.delayed_cap) ⋆
           region c.pRedRefs (4 * c.red_cap) ⋆ region c.pExtendStk (4 * c.extend_cap))) ⋆
          array (t := i32) c.pScratchBuf s.scratch.scratch_buf) ⋆
        region c.pSlack c.slack)) m := by
  have hm_b := sep_mono2 (sep_mono2 (fun _ h => core_to_bundles hlen.core_ok h)
    (fun _ h => scratch_to_bundles hlen.scratch_ok h)) (fun _ h => h) m hm
  have hm_9 := sep_mono2 (fun _ h => regroup_9_bundles h) (fun _ h => h) m hm_b
  unfold FullCfg.pad at hm_9
  unfold FullCfg.padBytes at hm_9
  have hm_10 := regroup_10_pads hm_9
  have hm_sub := sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
    (fun _ h => step_bytes c h) (fun _ h => h))
    (fun _ h => step_u32bc c h)) (fun _ h => step_preglue c h))
    (fun _ h => step_post c s h) m hm_10
  exact sep_flat_assoc hm_sub

/-- Collapse all arrays and padding of `FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆
c.pad` except `glue_used` (`u32[64]`), `scratch_buf` (`u32[c.scratch_cap]`), and
`region c.pSlack`. -/
public theorem fullArrs_to_preGlue_midScr {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) {m : Mem 64}
    (hm : (FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad) m) :
    (region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) ⋆
      array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
      region c.pLastLearned (c.pScratchBuf.toNat - c.pLastLearned.toNat) ⋆
      array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆
      region c.pSlack c.slack) m := by
  have hmx := c.hmaxv; have ha := c.harena; have hw := c.hwcap; have hd := c.hdel
  have hr := c.hred; have he := c.hext; have hsc := c.hscr
  have hmd := fullMinDepthOf_le c.max_vars
  have hfx := fullFixedBytes_lt c.hmaxv
  have hsz := c.hsize; have hfit := c.havail_fit
  unfold dimacsBound at *
  obtain ⟨hpv_to, hgu, hll, hsb⟩ := cfg_glue_scratch_ptrs c
  have hfb : fullFixedBytes c.max_vars = 1472 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars + 80 * c.max_vars +
      8 * fullMinDepthOf c.max_vars := rfl
  have hgu_to : c.pGlueUsed.toNat = c.hdr.toNat + (fullFixedBytes c.max_vars - 320) := by
    rw [hgu]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hll_to : c.pLastLearned.toNat = c.hdr.toNat + (fullFixedBytes c.max_vars - 64) := by
    rw [hll]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hsb_to : c.pScratchBuf.toNat = c.hdr.toNat + (fullFixedBytes c.max_vars +
      4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) := by
    rw [hsb]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hpre_eq : c.pGlueUsed.toNat - c.pVals.toNat =
      3 * valsBytes c.max_vars + 5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars +
      80 * c.max_vars + 8 * fullMinDepthOf c.max_vars := by omega
  have hmid_eq : c.pScratchBuf.toNat - c.pLastLearned.toNat =
      64 + 4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap +
      4 * c.extend_cap := by omega
  have hm_pre := fullArrs_to_flatRegs hlen hm
  have hpre_chain : ∀ k,
      ((((((region c.pVals (2 * c.max_vars) ⋆ region c.pWalkVals (2 * c.max_vars) ⋆
            region c.pLitMark (2 * c.max_vars)) ⋆
           (region (c.pVals + BitVec.ofNat 64 (2 * c.max_vars))
              (valsBytes c.max_vars - 2 * c.max_vars) ⋆
            region (c.pWalkVals + BitVec.ofNat 64 (2 * c.max_vars))
              (valsBytes c.max_vars - 2 * c.max_vars) ⋆
            region (c.pLitMark + BitVec.ofNat 64 (2 * c.max_vars))
              (valsBytes c.max_vars - 2 * c.max_vars))) ⋆
          ((region c.pMark c.max_vars ⋆ region c.pPhases c.max_vars) ⋆
           (region (c.pMark + BitVec.ofNat 64 c.max_vars) (markBytes c.max_vars - c.max_vars) ⋆
            region (c.pPhases + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars))) ⋆
          ((region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
              region c.pWalkBest c.max_vars) ⋆
           (region (c.pPhasesTarget + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars) ⋆
            region (c.pPhasesBest + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars) ⋆
            region (c.pWalkBest + BitVec.ofNat 64 c.max_vars)
              (markBytes c.max_vars - c.max_vars)))) ⋆
         ((region c.pFlags (4 * c.max_vars) ⋆ region c.pLevel (4 * c.max_vars) ⋆
             region c.pReason (4 * c.max_vars) ⋆ region c.pTrail (4 * c.max_vars) ⋆
             region c.pTrailPos (4 * c.max_vars)) ⋆ c.padU32A)) ⋆
        ((region c.pTmp (4 * c.max_vars) ⋆ region c.pHeap (4 * c.max_vars) ⋆
            region c.pPos (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars) ⋆
            region c.pShrinkStk (4 * c.max_vars)) ⋆ c.padU32B)) ⋆
       ((region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
           region c.pQStamp (4 * c.max_vars) ⋆ region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
           region c.pFrameDec (4 * (c.max_vars + 1))) ⋆ c.padU32C) ⋆
      (region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
        region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
        region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
        region c.pTarjanReach (8 * c.max_vars) ⋆ region c.pScore (8 * c.max_vars) ⋆
        region c.pSimSig (8 * c.max_vars) ⋆ region c.pMinStk (8 * c.minDepth))) k →
      region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) k := fun k hk0 => by
    have htot1 : SlabChain.totalBytes
        (segsArrVals c ++ segsArrMarksA c ++ segsArrMarksB c ++
          segsArrU32_5 c ++ segsArrU32_5 c ++ segsArrU32C c ++
          segsArrPreGlue c) = c.pGlueUsed.toNat - c.pVals.toNat := by
      simp only [SlabChain.totalBytes_append, segsArrVals, segsArrMarksA, segsArrMarksB,
        segsArrU32_5, segsArrU32C, segsArrPreGlue, SlabChain.totalBytes, padRegSegB,
        SlabSeg.ofRegion, FullCfg.minDepth]
      omega
    refine SlabChain.to_region_eq htot1 (by omega) ?_
    simp only [SlabChain.eval_append]
    refine sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
      (sep_mono2
        (fun _ h => by
          simp only [segsArrVals, SlabChain.eval, padRegSegB, sep_emp]
          unfold FullCfg.pLitMark FullCfg.pWalkVals at h
          exact sep_3_3_inter h)
        (fun _ h => by
          change SlabChain.eval c.pMark (segsArrMarksA c) _
          simp only [segsArrMarksA, SlabChain.eval, padRegSegB, sep_emp]
          unfold FullCfg.pPhases at h
          exact sep_2_2_inter h))
        (fun _ h => by
          change SlabChain.eval c.pPhasesTarget (segsArrMarksB c) _
          simp only [segsArrMarksB, SlabChain.eval, padRegSegB, sep_emp]
          unfold FullCfg.pWalkBest FullCfg.pPhasesBest at h
          exact sep_3_3_inter h))
      (fun _ h => by
        change SlabChain.eval c.pFlags (segsArrU32_5 c) _
        simp only [segsArrU32_5, SlabChain.eval, padRegSegB, sep_emp]
        unfold FullCfg.padU32A FullCfg.pTrailPos FullCfg.pTrail FullCfg.pReason FullCfg.pLevel at h
        exact sep_5_5_inter h))
      (fun _ h => by
        change SlabChain.eval c.pTmp (segsArrU32_5 c) _
        simp only [segsArrU32_5, SlabChain.eval, padRegSegB, sep_emp]
        unfold FullCfg.padU32B FullCfg.pShrinkStk FullCfg.pMinClr FullCfg.pPos FullCfg.pHeap at h
        exact sep_5_5_inter h))
      (fun _ h => by
        change SlabChain.eval c.pQPrev (segsArrU32C c) _
        simp only [segsArrU32C, SlabChain.eval, padRegSegB, sep_emp]
        unfold FullCfg.padU32C FullCfg.pFrameDec FullCfg.pFrameTrail FullCfg.pQStamp
          FullCfg.pQNext at h
        exact sep_5_5_inter h))
      (fun _ h => by
        change SlabChain.eval c.pWvec (segsArrPreGlue c) _
        simp only [segsArrPreGlue, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
        unfold FullCfg.pMinStk FullCfg.pSimSig FullCfg.pScore FullCfg.pTarjanReach
          FullCfg.pTarjanMark FullCfg.pWorkStk2 FullCfg.pWorkStk1 FullCfg.pWsort FullCfg.pRepr
          at h
        exact sep_10_rassoc h) k hk0
  have hmid_chain : ∀ k,
      (region c.pLastLearned 64 ⋆ region c.pArena (4 * c.arena_cap) ⋆
        region c.pWstk (4 * c.wcap) ⋆ region c.pDelayed (12 * c.delayed_cap) ⋆
        region c.pRedRefs (4 * c.red_cap) ⋆ region c.pExtendStk (4 * c.extend_cap)) k →
      region c.pLastLearned (c.pScratchBuf.toNat - c.pLastLearned.toNat) k := fun k hk0 => by
    have htot2 : SlabChain.totalBytes (segsArrMidScr c) =
        c.pScratchBuf.toNat - c.pLastLearned.toNat := by
      simp only [segsArrMidScr, SlabChain.totalBytes, SlabSeg.ofRegion]; omega
    refine SlabChain.to_region_eq htot2 (by omega) ?_
    simp only [segsArrMidScr, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
    unfold FullCfg.pExtendStk FullCfg.pRedRefs FullCfg.pDelayed FullCfg.pWstk FullCfg.pArena
      at hk0
    exact sep_cast hk0 (by ac_rfl)
  have hm_pre_r : (region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) ⋆
      (((array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
         region c.pLastLearned (c.pScratchBuf.toNat - c.pLastLearned.toNat)) ⋆
        array (t := i32) c.pScratchBuf s.scratch.scratch_buf) ⋆
       region c.pSlack c.slack)) m :=
    sep_mono2 hpre_chain
      (sep_mono2 (sep_mono2 (fun _ h => h) hmid_chain) (fun _ h => h) |>
        fun f => sep_mono2 f (fun _ h => h)) m hm_pre
  exact sep_cast hm_pre_r (by ac_rfl)

/-- Collapse `FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad` cleanly into
`region (c.hdr + 1152#64) (c.avail - 1152)`. -/
public theorem fullArrs_to_region {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {m : Mem 64} (hm : (FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad) m) :
    region (c.hdr + 1152#64) (c.avail - 1152) m := by
  have hm0 := fullArrs_to_preGlue_midScr hlen hm
  have hgu_r : ∀ k, array (t := i32) c.pGlueUsed s.scratch.glue_used k →
      region c.pGlueUsed 256 k :=
    fun _ => fArr32B hlen.scratch_ok.glue_used_len (by decide) (by decide)
  have hsc_r : ∀ k, array (t := i32) c.pScratchBuf s.scratch.scratch_buf k →
      region c.pScratchBuf (4 * c.scratch_cap) k := fun _ =>
    fArr32B hlen.scratch_ok.scratch_buf_len rfl
      (by have := c.hscr; unfold dimacsBound at *; omega)
  have hm1 := sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (fun _ h => h) hgu_r)
    (fun _ h => h)) hsc_r) (fun _ h => h) m hm0
  have hmx := c.hmaxv; have ha := c.harena; have hw := c.hwcap; have hd := c.hdel
  have hr := c.hred; have he := c.hext; have hsc := c.hscr
  have hmd := fullMinDepthOf_le c.max_vars
  have hfx := fullFixedBytes_lt c.hmaxv
  have hsz := c.hsize; have hfit := c.havail_fit
  unfold dimacsBound at *
  obtain ⟨hpv_to, hgu, hll, hsb⟩ := cfg_glue_scratch_ptrs c
  have hfb : fullFixedBytes c.max_vars = 1472 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars + 80 * c.max_vars +
      8 * fullMinDepthOf c.max_vars := rfl
  have hgu_to : c.pGlueUsed.toNat = c.hdr.toNat + (fullFixedBytes c.max_vars - 320) := by
    rw [hgu]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hll_to : c.pLastLearned.toNat = c.hdr.toNat + (fullFixedBytes c.max_vars - 64) := by
    rw [hll]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hsb_to : c.pScratchBuf.toNat = c.hdr.toNat + (fullFixedBytes c.max_vars +
      4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) := by
    rw [hsb]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hchain : SlabChain.totalBytes
      [SlabSeg.ofRegion (c.pGlueUsed.toNat - c.pVals.toNat), SlabSeg.ofRegion 256,
       SlabSeg.ofRegion (c.pScratchBuf.toNat - c.pLastLearned.toNat),
       SlabSeg.ofRegion (4 * c.scratch_cap), SlabSeg.ofRegion c.slack] = c.avail - 1152 := by
    simp only [SlabChain.totalBytes, SlabSeg.ofRegion, FullCfg.slack]; omega
  change region c.pVals (c.avail - 1152) m
  refine SlabChain.to_region_eq hchain (by omega) ?_
  simp only [SlabChain.eval, SlabSeg.ofRegion, sep_emp]
  have hp1 : c.pVals + BitVec.ofNat 64 (c.pGlueUsed.toNat - c.pVals.toNat) = c.pGlueUsed := by
    apply BitVec.eq_of_toNat_eq
    have := c.pGlueUsed.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp2 : c.pGlueUsed + BitVec.ofNat 64 256 = c.pLastLearned := rfl
  have hp3 : c.pLastLearned + BitVec.ofNat 64 (c.pScratchBuf.toNat - c.pLastLearned.toNat) =
      c.pScratchBuf := by
    apply BitVec.eq_of_toNat_eq
    have := c.pScratchBuf.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp4 : c.pScratchBuf + BitVec.ofNat 64 (4 * c.scratch_cap) = c.pSlack := rfl
  rw [hp1, hp2, hp3, hp4]
  exact sep_cast hm1 (by ac_rfl)

/-- `Spec.Internal.kissatInitWorkspaceSpec` is exit-free. -/
public theorem kissatInitWorkspaceSpec_xfree :
    Spec.XFree Spec.Internal.kissatInitWorkspaceSpec := by xfree

private theorem toFullHdr_initPtrsUpd (c : FullCfg) (s : FullState) :
    Spec.Internal.initPtrsUpd (toFullHdr c s) c.hdr c.max_vars = toFullHdr c s := by
  dsimp only [Spec.Internal.initPtrsUpd, toFullHdr]
  congr 1

/-- Bridge from `Spec.Internal.kissatInitWorkspaceSpec` to
`Proof.Internal.Spec.fullM6MemInitExactSpec`. -/
public theorem kissatInitWorkspaceSpec_le_fullExact :
    Spec.Le Spec.Internal.kissatInitWorkspaceSpec Spec.fullM6MemInitExactSpec := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcf, hwaf, hm, hQ0, hQok⟩
  refine ⟨cnfBytes, R, hcend, hcf, hwaf, hm, fun m' hm' hfail => hQ0 m' hm' hfail, ?_⟩
  intro c ext s j rest m' hhdr hav _hcfg hext hparse hj hdrop hinv hcv hdcur hal hwl hte hpr hcl
    hfu hoom hinc hprb _hvals _hwvec hm'
  have hlen : s.LengthsOk c := hinv.sparse.1.1
  have hhk := hlen.core_ok
  have hmv_bd := c.hmv; have hmx_bd := c.hmaxv; have hnc_bd := c.hnc
  have ha_bd := c.harena; have hw_bd := c.hwcap; have hd_bd := c.hdel
  have hr_bd := c.hred; have he_bd := c.hext; have hs_bd := c.hscr
  unfold dimacsBound at hmv_bd hmx_bd hnc_bd ha_bd hw_bd hd_bd hr_bd he_bd hs_bd
  have hfb_ge : 1472 ≤ fullFixedBytes c.max_vars := by unfold fullFixedBytes; omega
  have hsz := c.hsize
  have hcav_ge : 1472 ≤ c.avail := by omega
  have hcav_eq : c.avail = avail.toNat - Src.fullM6ExtBytes := hav
  have h3456 : 3456 ≤ avail.toNat := by
    have : avail.toNat < 2 ^ 64 := avail.isLt
    unfold Src.fullM6ExtBytes at hcav_eq; omega
  have hext288 : ext.length = 288 := hext.1
  have hhp_eq : c.hdr = work_base + 2304#64 := hhdr
  let hd := toFullHdr c s
  have hmv_to : hd.d.mv.toNat = c.mv := by
    dsimp only [hd, toFullHdr, toKissatDimacs]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnc_to : hd.d.nc.toNat = c.nc := by
    dsimp only [hd, toFullHdr, toKissatDimacs]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmax_to : hd.max_vars.toNat = c.max_vars := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbva_to : hd.bva_cap.toNat = c.bva_cap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := c.hbva; omega)
  have hac_to : hd.arena_cap.toNat = c.arena_cap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hwc_to : hd.wcap.toNat = c.wcap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdc_to : hd.delayed_cap.toNat = c.delayed_cap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrc_to : hd.red_cap.toNat = c.red_cap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hec_to : hd.extend_cap.toNat = c.extend_cap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsc_to : hd.scratch_cap.toNat = c.scratch_cap := by
    dsimp only [hd, toFullHdr]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcv_to : hd.cur_vars.toNat = s.core.cur_vars := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hhk.cur_vars_le; omega)
  have hal_to : hd.arena_len.toNat = s.core.arena_len := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hhk.arena_len_le; omega)
  have hwl_to : hd.wlen.toNat = s.core.wlen := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hhk.wlen_le; omega)
  have hte_to : hd.trail_end.toNat = s.core.trail_end := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hhk.trail_end_le; have := hhk.cur_vars_le; omega)
  have hpr_to : hd.propagated.toNat = s.core.propagated := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by
      have := hhk.propagated_le; have := hhk.trail_end_le; have := hhk.cur_vars_le; omega)
  have htl_to : hd.tmp_len.toNat = s.core.tmp_len := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hhk.tmp_len_le; omega)
  have hmc_to : hd.min_clr_len.toNat = s.core.min_clr_len := by
    dsimp only [hd, toFullHdr]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hhk.min_clr_len_le; omega)
  have hok : Spec.Internal.InitWorkspaceHdrOk hd (work_base + 2304#64) (avail.toNat - 2304)
      cnf_ptr cnfBytes j rest fuel :=
    { mv_lt := by rw [hmv_to]; exact c.hmv
      max_vars_eq := by rw [hmax_to, hmv_to, hbva_to]; exact c.hbva
      max_vars_lt := by rw [hmax_to]; exact c.hmaxv
      nc_lt := by rw [hnc_to]; exact c.hnc
      arena_cap_lt := by rw [hac_to]; exact c.harena
      wcap_lt := by rw [hwc_to]; exact c.hwcap
      delayed_cap_lt := by rw [hdc_to]; unfold dimacsBound at *; omega
      red_cap_lt := by rw [hrc_to]; exact c.hred
      extend_cap_lt := by rw [hec_to]; exact c.hext
      scratch_cap_lt := by rw [hsc_to]; exact c.hscr
      avail_ge := by omega
      hp_fit := by
        change c.avail = avail.toNat - 2304 at hcav_eq
        rw [← hhp_eq, ← hcav_eq]; exact c.havail_fit
      hsize := by
        rw [hmax_to, hac_to, hwc_to, hdc_to, hrc_to, hec_to, hsc_to]
        change c.avail = avail.toNat - 2304 at hcav_eq; rw [← hcav_eq]; exact c.hsize
      ptrs_eq := by rw [hmax_to, ← hhp_eq]; exact toFullHdr_initPtrsUpd c s
      watch_stk_eq := by rw [hac_to]; dsimp only [hd, toFullHdr]; rfl
      delayed_eq := by rw [hwc_to]; dsimp only [hd, toFullHdr]; rfl
      red_refs_eq := by rw [hdc_to]; dsimp only [hd, toFullHdr]; rfl
      extend_stk_eq := by rw [hrc_to]; dsimp only [hd, toFullHdr]; rfl
      scratch_buf_eq := by rw [hec_to]; dsimp only [hd, toFullHdr]; rfl
      cur_vars_le := by rw [hcv_to, hmax_to]; exact hhk.cur_vars_le
      arena_len_le := by rw [hal_to, hac_to]; exact hhk.arena_len_le
      wlen_le := by rw [hwl_to, hwc_to]; exact hhk.wlen_le
      trail_end_le := by rw [hte_to, hcv_to]; exact hhk.trail_end_le
      propagated_le := by rw [hpr_to, hte_to]; exact hhk.propagated_le
      tmp_len_le := by rw [htl_to, hmax_to]; exact hhk.tmp_len_le
      min_clr_len_le := by rw [hmc_to, hmax_to]; exact hhk.min_clr_len_le
      parse_ok := by rw [hmv_to, hnc_to]; exact hparse
      j_le := hj
      drop_eq := hdrop
      d_cur_eq := hdcur
      cur_vars_eq := by dsimp only [hd, toFullHdr, toKissatDimacs]; rw [hcv]
      arena_len_eq := by dsimp only [hd, toFullHdr]; rw [hal]
      wlen_eq := by dsimp only [hd, toFullHdr]; rw [hwl]
      trail_end_eq := by dsimp only [hd, toFullHdr]; rw [hte]
      propagated_eq := by dsimp only [hd, toFullHdr]; rw [hpr]
      cur_level_eq := by dsimp only [hd, toFullHdr]; rw [hcl]
      fuel_eq := by dsimp only [hd, toFullHdr]; exact hfu
      oom_eq := by dsimp only [hd, toFullHdr]; exact hoom
      incons_eq := by dsimp only [hd, toFullHdr]; exact hinc
      probing_eq := by dsimp only [hd, toFullHdr]; exact hprb }
  have hm_m6 : (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (hd.At (work_base + 2304#64)) ⋆
      region ((work_base + 2304#64) + 1152#64) (avail.toNat - 3456) ⋆ R) m' := by
    have hsub : m6ExtAddr c.hdr = work_base := by
      unfold m6ExtAddr; rw [hhp_eq]
      change work_base + 2304#64 - 2304#64 = work_base
      exact BitVec.add_sub_cancel work_base 2304#64
    have hm1 : ((bytes cnf_ptr cnfBytes ⋆ R) ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆
        (Eq (hd.At c.hdr) ⋆ (FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad))))
        m' := by
      have hm0 : (bytes cnf_ptr cnfBytes ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆
          (Eq (hd.At c.hdr) ⋆ FullArrs c s)) ⋆ R) m' := by
        rwa [FullM6HdrMem, fullMem_eq_hdr] at hm'
      unfold FullArrs at hm0
      exact sep_cast hm0 (by ac_rfl)
    have hm2 := sep_mono2 (fun _ h => h)
      (sep_mono2 (fun _ h => h)
        (sep_mono2 (fun _ h => h) (fun _ h => fullArrs_to_region hlen h))) m' hm1
    have hcav : c.avail - 1152 = avail.toNat - 3456 := by
      unfold Src.fullM6ExtBytes at hcav_eq; omega
    unfold m6ExtMem at hm2
    rw [hsub, hhp_eq, hcav] at hm2
    exact sep_cast hm2 (by ac_rfl)
  simpa only [← hhp_eq] using hQok hd ext j rest m' h3456 hext288 hok hm_m6

/-- Project `Γ.Has "kissat_init_workspace" Spec.Internal.kissatInitWorkspaceSpec`
from `Γ.Sat Proof.Internal.Spec.specs`. -/
public theorem has_kissat_init_workspace {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kissat_init_workspace" Spec.Internal.kissatInitWorkspaceSpec :=
  (Spec.has_kissat_init_workspace_exact h).of_le kissatInitWorkspaceSpec_le_fullExact

private theorem reg_peel {a b : BitVec 64} {n1 n2 n : Nat} {m : Mem 64} (hm : region a n m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hle : n1 + n2 ≤ 2 ^ 64 := by omega) : (region a n1 ⋆ region b n2) m := by
  subst hb hn
  rwa [← region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n1 + n2) rfl hle] at hm

private theorem reg_pad_i8 {a : BitVec 64} (k : Nat) {n : Nat} {m : Mem 64} (hm : region a n m)
    (hk : k ≤ n := by omega) (hle : n ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      (array (t := i8) a xs ⋆ region (a + BitVec.ofNat 64 k) (n - k)) m := by
  have h1 := sep_mono (fun _ hr => region_to_array_i8 k (by omega) hr)
    (reg_peel (n1 := k) (n2 := n - k) hm)
  simp only [sep_ex_l, sep_pure_l] at h1
  exact h1

private theorem reg_pad_i32 {a : BitVec 64} (k : Nat) {n : Nat} {m : Mem 64} (hm : region a n m)
    (hk : 4 * k ≤ n := by omega) (hle : n ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      (array (t := i32) a xs ⋆ region (a + BitVec.ofNat 64 (4 * k)) (n - 4 * k)) m := by
  have h1 := sep_mono (fun _ hr => region_to_array_i32 k (by omega) hr)
    (reg_peel (n1 := 4 * k) (n2 := n - 4 * k) hm)
  simp only [sep_ex_l, sep_pure_l] at h1
  exact h1

/-- Peel an `i8` array of length `k` from the prefix `n1` of `region a n`. -/
public theorem peel_step_i8 {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : ((A ⋆ Q) ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hk : k ≤ n1 := by omega) (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      (((A ⋆ array (t := i8) a xs) ⋆ (Q ⋆ region (a + BitVec.ofNat 64 k) (n1 - k))) ⋆
        region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => reg_pad_i8 k h1 hk (by omega)) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_cast hm2 (by ac_rfl)⟩

/-- Peel an `i32` array of length `k` from the prefix `n1` of `region a n`. -/
public theorem peel_step_i32 {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : ((A ⋆ Q) ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hk : 4 * k ≤ n1 := by omega) (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      (((A ⋆ array (t := i32) a xs) ⋆ (Q ⋆ region (a + BitVec.ofNat 64 (4 * k)) (n1 - 4 * k))) ⋆
        region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => reg_pad_i32 k h1 hk (by omega)) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_cast hm2 (by ac_rfl)⟩

/-- Peel an exact `i32` array of length `k` from `region a n`. -/
public theorem peel_step_exact_i32 {A : Mem 64 → Prop} {a b : BitVec 64} (k n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 (4 * k) = b := by rfl) (hn : n = 4 * k + n2 := by omega)
    (hle : 4 * k + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ ((A ⋆ array (t := i32) a xs) ⋆ region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => region_to_array_i32 k (by omega) h1) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_cast hm2 (by ac_rfl)⟩

/-- Peel an exact `i64` array of length `k` from `region a n`. -/
public theorem peel_step_exact_i64 {A : Mem 64 → Prop} {a b : BitVec 64} (k n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 (8 * k) = b := by rfl) (hn : n = 8 * k + n2 := by omega)
    (hle : 8 * k + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ ((A ⋆ array64 a xs) ⋆ region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => region_to_array64 k (by omega) h1) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_cast hm2 (by ac_rfl)⟩

end LeanQbe.T.Examples.Kissat.Proof.Internal
