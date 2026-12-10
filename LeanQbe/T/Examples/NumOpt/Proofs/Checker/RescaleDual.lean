/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `NumOpt.Proofs.Checker.RescaleDual`: WP Proofs for `bwen_rescale_dual{_for_beta}` (`<= std3`)

Verifies memory safety and termination of `bwen_rescale_dual_for_beta` (all 17 loops, max depth 4)
and `bwen_rescale_dual` against `bwenRescaleDualForBetaSpec` and `bwenRescaleDualSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Group-Index & Struct-Framing Helpers -/

private theorem gPtr_le_of_le (P : UnifiedProb)
    (a b : Fin ((if P.ng == 0 then 1 else P.ng) + 1)) (hab : a.val ≤ b.val) :
    P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i : Nat, (hi : i + d < (if P.ng == 0 then 1 else P.ng) + 1) →
      P.gPtr ⟨i, by omega⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      exact Nat.le_trans (ih i (by omega))
        (Nat.le_of_lt (P.hgPtrMono ⟨i + d, by omega⟩))
  have hb := b.isLt
  have h := aux (b.val - a.val) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ :
      Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = b :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at h

private theorem gPtr_bounds (P : UnifiedProb) (g : Nat) (hg : g < P.effNg) :
    P.g0 ⟨g, hg⟩ < P.g1 ⟨g, hg⟩ ∧ P.g1 ⟨g, hg⟩ ≤ P.p := by
  unfold UnifiedProb.g0 UnifiedProb.g1
  refine ⟨P.hgPtrMono ⟨g, hg⟩, ?_⟩
  have hle := gPtr_le_of_le P (⟨g, hg⟩ : Fin P.effNg).succ
    ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ (by
      unfold UnifiedProb.effNg at hg; dsimp only [Fin.succ]; omega)
  rwa [P.hgPtrLast] at hle

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

private theorem valid_effNg {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) :
    (ps.nGroups = 0#64 → (1#64 : BitVec 64).toNat = P.effNg) ∧
    (ps.nGroups ≠ 0#64 → ps.nGroups.toNat = P.effNg) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    unfold UnifiedProb.effNg; simp [hP0]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    unfold UnifiedProb.effNg; simp [hneB, hPng]

private theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → (0#64 : BitVec 64).toNat = P.g0 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin, P.hgPtr0]; rfl
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

private theorem valid_grp_g1 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → ps.p.toNat = P.g1 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

private theorem valid_grp_lens {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hne : ps.nGroups ≠ 0#64) :
    g.toNat < P.ng ∧ g.toNat < pb.gPtrWs.length ∧ g.toNat + 1 < pb.gPtrWs.length ∧
    g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
    (g + 1#64).toNat = g.toNat + 1 ∧
    (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩ ∧
    (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩ := by
  have hPpos := valid_ng_pos hVal hne
  have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
  have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
  have hglt : g.toNat < P.ng := by
    unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
  have hpM := P.hp.2; have hngP := P.hng
  have hadd : (g + 1#64).toNat = g.toNat + 1 :=
    bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
  exact ⟨hglt, by omega, by omega, by omega, by omega, hadd,
    ((valid_grp_g0 hVal hg).2 hne).2, ((valid_grp_g1 hVal hg).2 hne).2⟩

private def BwenCertOutRest (outPtr : BitVec 64) (s : BwenCertOutStruct) : Mem 64 → Prop :=
  array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
  array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode]

private theorem bwenCertOutMem_split_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        BwenCertOutRest outPtr s) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords BwenCertOutRest
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair]; ac_rfl

private theorem bwenCertOutMem_join_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      BwenCertOutRest outPtr s) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

private theorem col_addr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjnLt : j.toNat * P.n < 2 ^ 41 := by
    have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]

private theorem col_fit {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq hVal hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

/-! ## 2. Canonical Heap Invariant, Opaque Views & Call Framing Wrappers -/

/-- Shared heap invariant across all 17 loops of `bwen_rescale_dual_for_beta`. -/
private def RescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def RescaleInv (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
    (betaWs rWs : List (BitVec 64)) (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (thetaWsL : List (BitVec 64)) (outL : BwenCertOutStruct),
    thetaWsL.length = P.n ∧
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWsL outL R ml

/-- Opaque untouched-heap wrapper so `framecalc` sees only the active atoms of each phase. -/
private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

private theorem rescale_view_hdr {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      OpaqueFrame (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem at hm; unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem rescale_of_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆
      OpaqueFrame (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold OpaqueFrame at hm; unfold RescaleMem; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 thetaOutPtr thetaWs ⋆
      OpaqueFrame (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem at hm; unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem rescale_of_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 thetaOutPtr thetaWs' ⋆
      OpaqueFrame (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold OpaqueFrame at hm; unfold RescaleMem; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_out {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (cell64 (outPtr + 64#64) outL.errCode ⋆
      OpaqueFrame (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
          outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount] ⋆
        ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ R)) m := by
  unfold RescaleMem BwenCertOutMem BwenCertOutStruct.toWords at hm
  have hsp := array64_split_at outPtr
    [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
     outL.certified, outL.screenedCount, outL.errCode] 8 (by simp)
  rw [hsp] at hm
  change (((ProbMem probPtr ps pb ⋆
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs)) ⋆
    array64 rPtr rWs) ⋆ array64 thetaOutPtr thetaWs ⋆
    (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount] ⋆
      (cell64 (outPtr + 64#64) outL.errCode ⋆ emp)) ⋆ R) m at hm
  simp only [sep_emp] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_grp_pos {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_coord {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ R)) m := by
  unfold RescaleMem ProbMem BwenProbMem BwenProbStruct.toWords
    BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_y_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pY pb.yWs ⋆ array64 thetaOutPtr thetaWs ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private def ColRest (probPtr betaPtr rPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (j : BitVec 64)
    (betaWs rWs : List (BitVec 64)) (outL : BwenCertOutStruct) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  BwenProbMem probPtr ps ⋆
  array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
  array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
    (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private theorem rescale_view_col_theta {probPtr betaPtr rPtr thetaOutPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      array64 thetaOutPtr thetaWs ⋆
      ColRest probPtr betaPtr rPtr outPtr ps pb P j betaWs rWs outL R) m := by
  rw [col_addr_eq hVal hj]
  unfold RescaleMem ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  unfold ColRest; exact sep_cast hm (by ac_rfl)

private theorem rescale_of_col_theta {probPtr betaPtr rPtr thetaOutPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      array64 thetaOutPtr thetaWs' ⋆
      ColRest probPtr betaPtr rPtr outPtr ps pb P j betaWs rWs outL R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  rw [col_addr_eq hVal hj] at hm
  unfold ColRest at hm
  unfold RescaleMem ProbMem
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)]
  exact sep_cast hm (by ac_rfl)

private theorem iv_dot_rescale_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    {probPtr betaPtr rPtr thetaOutPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaOutPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out' R m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  let Rext : Mem 64 → Prop :=
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 rPtr rWs ⋆ R
  have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆
        BwenCertOutRest outPtr out0 ⋆ Rext)) m := by
    unfold RescaleMem at hm; rw [bwenCertOutMem_split_tmp] at hm
    dsimp only [Rext]; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    out0.tmp_lo, out0.tmp_hi,
    ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutRest outPtr out0 ⋆ Rext,
    hmDot, ?_, ?_, ?_, ?_, ?_⟩
  · intro mR hmR
    exact ⟨probMem_col_slice (R := array64 thetaOutPtr thetaWs ⋆ BwenCertOutRest outPtr out0 ⋆ Rext)
        (sep_cast hmR (by ac_rfl)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ BwenCertOutRest outPtr out0 ⋆ Rext, sep_cast hmR (by ac_rfl)⟩⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega
  · intro ok lo' hi' m' hm' _
    have hmRe : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs
        { out0 with tmp_lo := lo', tmp_hi := hi' } R m' := by
      unfold RescaleMem; rw [← bwenCertOutMem_join_tmp outPtr out0 lo' hi']
      dsimp only [Rext] at hm'; exact sep_cast hm' (by ac_rfl)
    exact hk ok { out0 with tmp_lo := lo', tmp_hi := hi' } m' hmRe

private theorem group_is_pure_rescale_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr betaPtr rPtr thetaOutPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g0, g1, ()))
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hk : ∀ ok : Bool, wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args k) m := by
  refine head_wp_call hargs ?_
  refine hPure _ m _ X ⟨ps, pb, P,
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R,
    by unfold RescaleMem at hm; exact sep_cast hm (by ac_rfl),
    hVal, hg01, hg1p, fun ok _ => hk ok⟩

private theorem sgl_bisect_rescale_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBisect : Γ.Has "bwen_sgl_bisect_alpha" bwenSglBisectAlphaSpec)
    {probPtr betaPtr rPtr thetaOutPtr outPtr g curAlpha : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, i64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g, thetaOutPtr, curAlpha, outPtr, ()))
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (aOut : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
      RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out' R m' →
      wp Γ Q X (k (aOut, ())) m') :
    wp Γ Q X (Expr.call "bwen_sgl_bisect_alpha" args k) m := by
  refine head_wp_call hargs ?_
  refine hBisect _ m _ X ⟨ps, pb, P, thetaWs, out0,
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 rPtr rWs ⋆ R,
    by unfold RescaleMem at hm; exact sep_cast hm (by ac_rfl),
    hVal, hg, hthetaL, fun aOut out' m' hm' =>
      hk aOut out' m' (by unfold RescaleMem; exact sep_cast hm' (by ac_rfl))⟩

private theorem dual_lower_rescale_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerSpec)
    {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, betaPtr, thetaOutPtr, outPtr, ()))
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P)
    (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out' R m' →
      (ok = true →
        f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        ∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "bwen_dual_lower" args k) m := by
  refine head_wp_call hargs ?_
  refine hDual _ m _ X ⟨ps, pb, P, betaWs, thetaWs, out0, array64 rPtr rWs ⋆ R,
    by unfold RescaleMem at hm; exact sep_cast hm (by ac_rfl),
    hVal, hbetaL, hthetaL, fun ok out' m' hpost hok =>
      hk ok out' m' (by unfold RescaleMem; exact sep_cast hpost.2.2.2.2.2 (by ac_rfl)) hok⟩

/-! ## 2b. Zero-Duplication Inline Group-Accessor Lemmas (`g0`, `g1`, `kd`, `gw`) -/

private theorem wp_bwen_grp_start {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g0 : BitVec 64), g0.toNat = P.g0 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g0, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g0, ()) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    (fun J (g0, ()) h => hk J g0 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := rescale_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g0 hVal hg).1 hng0
  · obtain ⟨_, h1, _, _, _, _, hEq, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := rescale_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

private theorem wp_bwen_grp_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g1 : BitVec 64), g1.toNat = P.g1 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g1, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g1, ()) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (fun J (g1, ()) h => hk J g1 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := rescale_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g1 hVal hg).1 hng0
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq⟩ := valid_grp_lens hVal hg hng0
    have hmP := rescale_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

private theorem wp_bwen_grp_kind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i32]) (kd : BitVec 32), wp Γ Q X (k (J, ()) (kd, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (kd, ()) => hk J kd) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := rescale_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, h3, _, _, _, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := rescale_view_grp_pos hm hng0; sym => fsteps

private theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [f64]) (gw : BitVec 64), wp Γ Q X (k (J, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[f64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load f64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (gw, ()) => hk J gw) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := rescale_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, _, h4, _, _, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := rescale_view_grp_pos hm hng0; sym => fsteps

private theorem wp_bwen_grp_all {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Tup Cont [[i64]] → Tup Val [i64] →
      Tup Cont [[i32]] → Tup Val [i32] → Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J0 : Cont [i64]) (g0 : BitVec 64) (J1 : Cont [i64]) (g1 : BitVec 64)
      (Jk : Cont [i32]) (kd : BitVec 32) (Jw : Cont [f64]) (gw : BitVec 64),
      g0.toNat ≤ g1.toNat → g1.toNat ≤ P.p →
      wp Γ Q X (k (J0, ()) (g0, ()) (J1, ()) (g1, ()) (Jk, ()) (kd, ()) (Jw, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js0 => Blocks.cons (fun p0 =>
        Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p1 =>
          Expr.group (sig := [[i32]]) (fun Jsk => Blocks.cons (fun pk =>
            Expr.group (sig := [[f64]])
              (fun Jsw => Blocks.cons (fun pw => k Js0 p0 Js1 p1 Jsk pk Jsw pw) Blocks.nil)
              (fun Js =>
                .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
                .jnz (Arg.var p.fst)
                  (.jump Js.fst (Arg.imm 0, ()))
                  (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
                   .load i64 (Arg.var p.fst) fun ld =>
                   .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
                   .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                   .load f64 (Arg.var p.fst) fun ld =>
                   .jump Js.fst (Arg.var ld, ())))) Blocks.nil)
            (fun Js =>
              .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
              .load i64 (Arg.var p.fst) fun ld =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
              .jnz (Arg.var p.fst)
                (.jump Js.fst (Arg.imm 0, ()))
                (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
                 .load i64 (Arg.var p.fst) fun ld =>
                 .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
                 .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                 .load i32 (Arg.var p.fst) fun ld =>
                 .jump Js.fst (Arg.var ld, ())))) Blocks.nil)
          (fun Js =>
            .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
            .load i64 (Arg.var p.fst) fun ld =>
            .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
            .jnz (Arg.var p.fst)
              (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
               .load i64 (Arg.var p.fst) fun ld =>
               .jump Js.fst (Arg.var ld, ()))
              (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
               .load i64 (Arg.var p.fst) fun ld =>
               .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
               .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
               .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
               .load i32 (Arg.var p.fst) fun ld =>
               .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
               .jump Js.fst (Arg.var p.fst, ())))) Blocks.nil)
        (fun Js =>
          .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
          .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
          .jnz (Arg.var p.fst)
            (.jump Js.fst (Arg.imm 0, ()))
            (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
             .load i64 (Arg.var p.fst) fun ld =>
             .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
             .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
             .load i32 (Arg.var p.fst) fun ld =>
             .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
             .jump Js.fst (Arg.var p.fst, ())))) m := by
  have hgBd := gPtr_bounds P g.toNat hg
  refine wp_bwen_grp_start hm hVal hg fun J0 g0 hg0 => ?_
  refine wp_bwen_grp_end hm hVal hg fun J1 g1 hg1 => ?_
  refine wp_bwen_grp_kind hm hVal hg fun Jk kd => ?_
  refine wp_bwen_grp_weight hm hVal hg fun Jw gw => ?_
  exact hk J0 g0 J1 g1 Jk kd Jw gw (by omega) (by omega)

/-! ## 3. FrameCalc WP Proofs for `bwen_rescale_dual_for_beta` & `bwen_rescale_dual` -/

set_option maxHeartbeats 1600000 in
/-- `bwen_rescale_dual_for_beta` satisfies `bwenRescaleDualForBetaSpec`. -/
public theorem bwen_rescale_dual_for_beta_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerSpec)
    (hBisect : Γ.Has "bwen_sgl_bisect_alpha" bwenSglBisectAlphaSpec) :
    ∀ xs m Q X, bwenRescaleDualForBetaSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_for_beta_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, thetaWs, out0, R, hm, hVal, hbetaL, hrL, hthetaL, hQ⟩
  unfold Func.wp bwen_rescale_dual_for_beta_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngP : P.ng ≤ P.p := P.hng
  have hyL : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heffE := valid_effNg hVal
  have hm0 : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R
      mem := hm
  have hHdr0 := rescale_view_hdr hm0
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Phase 1: Loop 1 `while (i < n)` copy `r` -> `theta_out`
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ P.n ∧
          RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (i, ()) ml hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, thetaWs, out0, hthetaL, hm0⟩
      · rcases hinv1 with ⟨hiLe, thL, outL, hthL, hmL⟩
        have hRT := rescale_view_r_theta hmL
        clear hm0 hHdr0
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have h1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
              rw [h1]; omega
          · tactic =>
              rename_i pk _ hpk hm'
              have hiLt : i.toNat < P.n := by omega
              have h1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
              refine ⟨by rw [h1]; omega, pk, outL, by omega,
                rescale_of_r_theta (sep_cast hm' (by ac_rfl))⟩
          · tactic => exact hQ false thL outL ml hthL hmL (fun h => nomatch h)
          · -- Exit Loop 1: `ng = bwen_eff_n_groups(prob)`
            ftactic =>
              have hHdr := rescale_view_hdr hmL
              clear hRT J1 ih1 hiLe
              sym =>
                fsteps_nogrp
                fjoin_same (fun (ng : BitVec 64) => ng.toNat = P.effNg)
                · -- Phase 2: Loop 2 `while (g < ng)` (read-only!)
                  fsteps_nogrp
                  ftactic =>
                    have hngEq : ng.toNat = P.effNg := by assumption
                    have hngLeM : ng.toNat ≤ bwenMaxDim := by
                      have hne : P.effNg ≤ P.p := by
                        unfold UnifiedProb.effNg; split
                        · exact P.hp.1
                        · exact P.hng
                      omega
                    refine wp_loop_inv_same (ts := [.bool, i64])
                      (fun (_, g, ()) => g.toNat ≤ ng.toNat)
                      (fun (_, g, ()) => ng.toNat - g.toNat)
                      (fun J2 hJ2 => ?_) (fun J2 (hasZero, g, ()) hinv2 ih2 => ?_)
                    · sym => fsteps; tactic => exact Nat.zero_le _
                    · sym =>
                        fsteps_nogrp
                        · -- Loop 2 body (`g < ng`)
                          ftactic =>
                            have hgLt : g.toNat < P.effNg := by unfold UnifiedProb.effNg; omega
                            refine wp_bwen_grp_all hmL hVal hgLt
                              fun _ g0 _ g1 _ kd _ gw hg01 hg1p => ?_
                            have hC := rescale_view_coord hmL
                            clear hHdr
                            sym =>
                              fjoin_same
                              · fsteps
                                · tactic =>
                                    have hg1 := bv64_add1_toNat g
                                      (by unfold bwenMaxDim at hngLeM; omega)
                                    rw [hg1]; omega
                                · tactic =>
                                    have hg1 := bv64_add1_toNat g
                                      (by unfold bwenMaxDim at hngLeM; omega)
                                    rw [hg1]; omega
                              · fjoin0_same
                                · -- Loop 3: `while (j < g1)` (read-only!)
                                  ftactic =>
                                    refine wp_loop_inv_same (ts := [.bool, i64])
                                      (fun (_, j, ()) => j.toNat ≤ g1.toNat)
                                      (fun (_, j, ()) => g1.toNat - j.toNat)
                                      (fun J3 hJ3 => ?_)
                                      (fun J3 (hz3, j, ()) hinv3 ih3 => ?_)
                                    · sym => fsteps; tactic => exact hg01
                                    · sym =>
                                        fsteps_nogrp
                                        · fjoin_same
                                          · fsteps
                                            · tactic =>
                                                have hj1 := bv64_add1_toNat j
                                                  (by unfold bwenMaxDim at hpM; omega)
                                                rw [hj1]; omega
                                            · tactic =>
                                                have hj1 := bv64_add1_toNat j
                                                  (by unfold bwenMaxDim at hpM; omega)
                                                rw [hj1]; omega
                                          · fsteps_nogrp
                                            fjoin_same
                                            fjoin0_same
                                            · fsteps
                                            · fsteps
                                · fsteps
                        · -- Exit Loop 2: Phase 3 `if (has_zero_lam_unb)` join
                          fjoin! (fun (_ : Tup Val [i64]) ml3 =>
                            RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P
                              betaWs rWs R ml3)
                          · -- Phase 4–8 (Loops 9–17)!
                            ftactic =>
                              rename_i gP3 ml3 hInvP3
                              rcases hInvP3 with ⟨thP3, outP3, hthP3, hmP3⟩
                              clear J2 ih2 hinv2 hHdr thL outL hthL hmL
                              have hCP3 := rescale_view_coord hmP3
                              -- Phase 4: Loop 9 + break `while (j < p)` (read-only!)
                              refine wp_while_break_state
                                (brkTs := [.bool, i64]) (lpTs := [i64])
                                (fun x => x) (fun _ mlB9 => mlB9 = ml3)
                                (fun x => x) (fun (j9, ()) => P.p - j9.toNat)
                                (fun (j9, ()) ml9 => ml9 = ml3 ∧ j9.toNat ≤ P.p)
                                (fun B9 (pureZ, j9, ()) mlB9 hB9 => ?_)
                                (fun B9 L9 (j9, ()) ml9 hB9 ih9 ⟨hml9, hj9Le⟩ => ?_)
                                (fun B9 L9 hB9 hL9 => ?_)
                              · -- After Loop 9 (`pure_zero_conj`): Loop 10 `while (g < ng && pure)`
                                subst hB9
                                clear hCP3
                                refine wp_loop_inv_same (ts := [i64, .bool])
                                  (fun (g10, _, ()) => g10.toNat ≤ ng.toNat)
                                  (fun (g10, _, ()) => ng.toNat - g10.toNat)
                                  (fun J10 hJ10 => ?_)
                                  (fun J10 (g10, pz10, ()) hinv10 ih10 => ?_)
                                · sym => fsteps; tactic => exact Nat.zero_le _
                                · sym =>
                                    fjoin0_same
                                    · -- Loop 10 exit -> Phase 5 (Loop 11 `while (g < ng)`)
                                      ftactic =>
                                        clear J10 ih10 hinv10 B9
                                        refine wp_loop_inv (ts := [i64, i64, f64])
                                          (fun (g11, _, _, ()) ml11 => g11.toNat ≤ ng.toNat ∧
                                            RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                                              ps pb P betaWs rWs R ml11)
                                          (fun (g11, _, _, ()) _ => ng.toNat - g11.toNat)
                                          (fun J11 hJ11 => ?_)
                                          (fun J11 (g11, j11, alpha, ()) ml11 hinv11 ih11 => ?_)
                                        · sym =>
                                            fsteps
                                            tactic =>
                                              exact ⟨Nat.zero_le _, thP3, outP3, hthP3, hmP3⟩
                                        · rcases hinv11 with ⟨hg11Le, th11, out11, hth11, hm11⟩
                                          sym =>
                                            fsteps_nogrp
                                            · -- Loop 11 body (`g11 < ng`)
                                              ftactic =>
                                                have hg11Lt : g11.toNat < P.effNg := by
                                                  unfold UnifiedProb.effNg; omega
                                                refine wp_bwen_grp_all hm11 hVal hg11Lt
                                                  fun _ g0 _ g1 _ kd _ gw hg01 hg1p => ?_
                                                sym =>
                                                  fjoin! (fun (_ : Tup Val [i64, f64]) ml11' =>
                                                    RescaleInv probPtr betaPtr rPtr thetaOutPtr
                                                      outPtr ps pb P betaWs rWs R ml11')
                                                  · -- After `if/else if`: `g11 = g11 + 1`
                                                    fsteps
                                                    · tactic =>
                                                        have h1 := bv64_add1_toNat g11
                                                          (by unfold bwenMaxDim at hngLeM; omega)
                                                        rw [h1]; omega
                                                    · tactic =>
                                                        have h1 := bv64_add1_toNat g11
                                                          (by unfold bwenMaxDim at hngLeM; omega)
                                                        exact ⟨by rw [h1]; omega, by assumption⟩
                                                  · -- Entry of `if (kd == 0 || gw == 0.0)`
                                                    fjoin0_same
                                                    · -- Loop 12 + break `while (j < g1)`
                                                      ftactic =>
                                                        refine wp_while_break_state
                                                          (brkTs := [i64, f64]) (lpTs := [i64, f64])
                                                          (fun x => x) (fun _ mlB12 =>
                                                            RescaleInv probPtr betaPtr rPtr
                                                              thetaOutPtr outPtr ps pb P
                                                              betaWs rWs R mlB12)
                                                          (fun x => x)
                                                          (fun (j12, _, ()) => g1.toNat - j12.toNat)
                                                          (fun (j12, _, ()) ml12 =>
                                                            j12.toNat ≤ g1.toNat ∧
                                                            RescaleInv probPtr betaPtr rPtr
                                                              thetaOutPtr outPtr ps pb P
                                                              betaWs rWs R ml12)
                                                          (fun B12 bst12 mlB12 hB12 => ?_)
                                                          (fun B12 L12 (j12, a12, ()) ml12 hB12 ih12
                                                            hinv12 => ?_)
                                                          (fun B12 L12 hB12 hL12 => ?_)
                                                        · sym => fsteps; tactic => exact hB12
                                                        · rcases hinv12 with
                                                            ⟨hj12Le, th12, out12, hth12, hm12⟩
                                                          have hC12 := rescale_view_coord hm12
                                                          sym =>
                                                            fsteps_nogrp
                                                            · -- Loop 12 body (`j12 < g1`)
                                                              fjoin! (fun (_ : Tup Val [f64])
                                                                  ml12' =>
                                                                RescaleInv probPtr betaPtr rPtr
                                                                  thetaOutPtr outPtr ps pb P
                                                                  betaWs rWs R ml12')
                                                              · fsteps
                                                                · tactic =>
                                                                    have h1 := bv64_add1_toNat j12
                                                                      (by unfold bwenMaxDim at hpM
                                                                          omega)
                                                                    rw [h1]; omega
                                                                · tactic =>
                                                                    have h1 := bv64_add1_toNat j12
                                                                      (by unfold bwenMaxDim at hpM
                                                                          omega)
                                                                    exact ⟨by rw [h1]; omega,
                                                                      by assumption⟩
                                                              · -- `if (rho == 0 && !fin)`
                                                                fsteps_nogrp
                                                                · fjoin0_same
                                                                  · -- `then` body: `iv_dot_f64`
                                                                    fsteps_nogrp
                                                                    ftactic =>
                                                                      have hj12Lt :
                                                                          j12.toNat < g1.toNat := by
                                                                        assumption
                                                                      have hj12p :
                                                                          j12.toNat < P.p := by
                                                                        omega
                                                                      refine iv_dot_rescale_wp hDot
                                                                        rfl hm12 hVal hj12p hth12
                                                                        fun ok12 out13 m13 hm13 =>
                                                                          ?_
                                                                      have hC13 :=
                                                                        rescale_view_coord hm13
                                                                      clear hC12
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · -- `ok12 = true`
                                                                          fjoin_same
                                                                          · -- 2nd `if` (`lo[j]`)
                                                                            fjoin_same
                                                                            · fsteps
                                                                              tactic =>
                                                                                exact ⟨th12, out13,
                                                                                  hth12, hm13⟩
                                                                            · fsteps_nogrp
                                                                              fjoin_same
                                                                              fsteps_nogrp
                                                                              fcall hDivLo
                                                                              fsteps_nogrp
                                                                              fcall hDn
                                                                              fsteps_nogrp
                                                                              fcall hDn
                                                                              fjoin_same
                                                                              fsteps
                                                                          · fsteps_nogrp
                                                                            fjoin_same
                                                                            fsteps_nogrp
                                                                            fcall hDivLo
                                                                            fsteps_nogrp
                                                                            fcall hDn
                                                                            fsteps_nogrp
                                                                            fcall hDn
                                                                            fjoin_same
                                                                            fsteps
                                                                        · -- `ok12 = false`: `break`
                                                                          tactic =>
                                                                            exact ⟨th12, out13,
                                                                              hth12, hm13⟩
                                                                  · fsteps
                                                                    tactic =>
                                                                      exact ⟨th12, out12, hth12,
                                                                        hm12⟩
                                                                · tactic =>
                                                                    exact ⟨th12, out12, hth12, hm12⟩
                                                            · tactic =>
                                                                exact ⟨th12, out12, hth12, hm12⟩
                                                        · sym =>
                                                            fsteps
                                                            tactic =>
                                                              exact ⟨hg01, th11, out11, hth11, hm11⟩
                                                    · -- `if (kd == 0 || gw == 0.0)` entry
                                                      fsteps_nogrp
                                                      fjoin! (fun (_ : Tup Val [f64]) ml11' =>
                                                        RescaleInv probPtr betaPtr rPtr thetaOutPtr
                                                          outPtr ps pb P betaWs rWs R ml11')
                                                      · fsteps; tactic => exact by assumption
                                                      · fsteps_nogrp
                                                        · -- `kd == 2`: `bwen_group_is_pure`
                                                          ftactic =>
                                                            refine group_is_pure_rescale_wp hPure
                                                              rfl hm11 hVal hg01 hg1p fun okP => ?_
                                                            sym =>
                                                              fsteps_nogrp
                                                              · -- `okP = true`: `bwen_sgl_bisect`
                                                                ftactic =>
                                                                  refine sgl_bisect_rescale_wp
                                                                    hBisect rfl hm11 hVal hg11Lt
                                                                    hth11
                                                                    fun ag out11' m11' hm11' => ?_
                                                                  sym =>
                                                                    fjoin_same
                                                                    · fsteps
                                                                      tactic =>
                                                                        exact ⟨th11, out11', hth11,
                                                                          hm11'⟩
                                                                    · fsteps
                                                              · tactic =>
                                                                  exact ⟨th11, out11, hth11, hm11⟩
                                                        · tactic =>
                                                            exact ⟨th11, out11, hth11, hm11⟩
                                            · -- Exit Loop 11: Phases 6, 7, 8 (Loops 13–17)
                                              fjoin_same
                                              · -- Phase 7: Loop 14 `theta_out[i] = alpha*theta[i]`
                                                ftactic =>
                                                  refine wp_loop_inv (ts := [i64])
                                                    (fun (i14, ()) ml14 => i14.toNat ≤ P.n ∧
                                                      RescaleInv probPtr betaPtr rPtr thetaOutPtr
                                                        outPtr ps pb P betaWs rWs R ml14)
                                                    (fun (i14, ()) _ => P.n - i14.toNat)
                                                    (fun J14 hJ14 => ?_)
                                                    (fun J14 (i14, ()) ml14 hinv14 ih14 => ?_)
                                                  · sym =>
                                                      fsteps
                                                      tactic =>
                                                        exact ⟨Nat.zero_le _, th11, out11,
                                                          hth11, hm11⟩
                                                  · rcases hinv14 with
                                                      ⟨hi14Le, th14, out14, hth14, hm14⟩
                                                    have hTh14 := rescale_view_theta hm14
                                                    sym =>
                                                      fsteps_nogrp
                                                      · tactic =>
                                                          have h1 := bv64_add1_toNat i14
                                                            (by unfold bwenMaxDim at hnM; omega)
                                                          rw [h1]; omega
                                                      · tactic =>
                                                          rename_i pk14 _ hpk14 hm14'
                                                          have h1 := bv64_add1_toNat i14
                                                            (by unfold bwenMaxDim at hnM; omega)
                                                          exact ⟨by rw [h1]; omega, pk14, out14,
                                                            by omega, rescale_of_theta
                                                              (sep_cast hm14' (by ac_rfl))⟩
                                                      · -- Exit Loop 14: Phase 8 Loop 15 + break
                                                        ftactic =>
                                                          clear hTh14 J14 ih14 hi14Le
                                                          refine wp_while_break_state
                                                            (brkTs := [i64, i32])
                                                            (lpTs := [i64, i32])
                                                            (fun x => x) (fun _ mlB15 =>
                                                              RescaleInv probPtr betaPtr rPtr
                                                                thetaOutPtr outPtr ps pb P
                                                                betaWs rWs R mlB15)
                                                            (fun x => x)
                                                            (fun (_, r15, ()) => 6 - r15.toNat)
                                                            (fun (_, r15, ()) ml15 =>
                                                              r15.toNat ≤ 6 ∧
                                                              RescaleInv probPtr betaPtr rPtr
                                                                thetaOutPtr outPtr ps pb P
                                                                betaWs rWs R ml15)
                                                            (fun B15 bst15 mlB15 hB15 => ?_)
                                                            (fun B15 L15 (i15, r15, ()) ml15 hB15
                                                              ih15 hinv15 => ?_)
                                                            (fun B15 L15 hB15 hL15 => ?_)
                                                          · -- Break block: Loop 17 (`theta_out=0`)
                                                            rcases hB15 with
                                                              ⟨th170, out170, hth170, hm170⟩
                                                            refine wp_loop_inv (ts := [i64])
                                                              (fun (i17, ()) ml17 =>
                                                                i17.toNat ≤ P.n ∧
                                                                RescaleInv probPtr betaPtr rPtr
                                                                  thetaOutPtr outPtr ps pb P
                                                                  betaWs rWs R ml17)
                                                              (fun (i17, ()) _ => P.n - i17.toNat)
                                                              (fun J17 hJ17 => ?_)
                                                              (fun J17 (i17, ()) ml17 hinv17
                                                                ih17 => ?_)
                                                            · sym =>
                                                                fsteps
                                                                tactic =>
                                                                  exact ⟨Nat.zero_le _, th170,
                                                                    out170, hth170, hm170⟩
                                                            · rcases hinv17 with
                                                                ⟨hi17Le, th17, out17, hth17, hm17⟩
                                                              have hTh17 := rescale_view_theta hm17
                                                              sym =>
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    have h1 := bv64_add1_toNat i17
                                                                      (by unfold bwenMaxDim at hnM
                                                                          omega)
                                                                    rw [h1]; omega
                                                                · tactic =>
                                                                    rename_i pk17 _ hpk17 hm17'
                                                                    have h1 := bv64_add1_toNat i17
                                                                      (by unfold bwenMaxDim at hnM
                                                                          omega)
                                                                    exact ⟨by rw [h1]; omega, pk17,
                                                                      out17, by omega,
                                                                      rescale_of_theta
                                                                        (sep_cast hm17'
                                                                          (by ac_rfl))⟩
                                                                · -- Exit Loop 17: `bwen_dual_lower`
                                                                  ftactic =>
                                                                    refine dual_lower_rescale_wp
                                                                      hDual rfl hm17 hVal hbetaL
                                                                      hth17
                                                                      fun okF outF mF hmF hokF => ?_
                                                                    sym =>
                                                                      fsteps
                                                                      tactic =>
                                                                        exact hQ okF th17 outF mF
                                                                          hth17 hmF hokF
                                                          · -- Loop 15 body (`retry < 6u`)
                                                            rcases hinv15 with
                                                              ⟨hr15Le, th15, out15, hth15, hm15⟩
                                                            sym =>
                                                              fsteps_nogrp
                                                              · -- `retry < 6u`
                                                                ftactic =>
                                                                  have hr15Lt : r15.toNat < 6 := by
                                                                    assumption
                                                                  refine dual_lower_rescale_wp hDual
                                                                    rfl hm15 hVal hbetaL hth15
                                                                    fun ok15 out15' m15' hm15'
                                                                      hok15 => ?_
                                                                  dsimp only [Arg.val] at hm15'
                                                                  have hOut15 :=
                                                                    rescale_view_out hm15'
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · tactic =>
                                                                        exact hQ true th15 out15'
                                                                          m15' hth15 hm15'
                                                                          (fun _ =>
                                                                            hok15 (by assumption))
                                                                    · tactic =>
                                                                        exact ⟨th15, out15', hth15,
                                                                          hm15'⟩
                                                                    · -- `err_code == DUAL_INFEAS`
                                                                      fcall hMulHi
                                                                      fsteps_nogrp
                                                                      fcall hSubLo
                                                                      fsteps_nogrp
                                                                      -- Loop 16: scale `theta_out`
                                                                      ftactic =>
                                                                        clear hOut15
                                                                        refine wp_loop_inv
                                                                          (ts := [i64])
                                                                          (fun (i16, ()) ml16 =>
                                                                            i16.toNat ≤ P.n ∧
                                                                            RescaleInv probPtr
                                                                              betaPtr rPtr
                                                                              thetaOutPtr outPtr
                                                                              ps pb P betaWs rWs
                                                                              R ml16)
                                                                          (fun (i16, ()) _ =>
                                                                            P.n - i16.toNat)
                                                                          (fun J16 hJ16 => ?_)
                                                                          (fun J16 (i16, ()) ml16
                                                                            hinv16 ih16 => ?_)
                                                                        · sym =>
                                                                            fsteps
                                                                            tactic =>
                                                                              exact ⟨Nat.zero_le _,
                                                                                th15, out15',
                                                                                hth15, hm15'⟩
                                                                        · rcases hinv16 with
                                                                            ⟨hi16Le, th16, out16,
                                                                              hth16, hm16⟩
                                                                          have hTh16 :=
                                                                            rescale_view_theta hm16
                                                                          sym =>
                                                                            fsteps
                                                                            · tactic =>
                                                                                have h1 :=
                                                                                  bv64_add1_toNat
                                                                                    i16
                                                                                    (by
                                                                                      unfold
                                                                                        bwenMaxDim
                                                                                        at hnM
                                                                                      omega)
                                                                                rw [h1]; omega
                                                                            · tactic =>
                                                                                rename_i pk16 _
                                                                                  hpk16 hm16'
                                                                                have h1 :=
                                                                                  bv64_add1_toNat
                                                                                    i16
                                                                                    (by
                                                                                      unfold
                                                                                        bwenMaxDim
                                                                                        at hnM
                                                                                      omega)
                                                                                exact ⟨by
                                                                                    rw [h1]; omega,
                                                                                  pk16, out16,
                                                                                  by omega,
                                                                                  rescale_of_theta
                                                                                    (sep_cast hm16'
                                                                                      (by ac_rfl))⟩
                                                                            · tactic => bv_omega
                                                                            · tactic =>
                                                                                exact ⟨by bv_omega,
                                                                                  th16, out16,
                                                                                  hth16, hm16⟩
                                                              · tactic =>
                                                                  exact ⟨th15, out15, hth15, hm15⟩
                                                          · sym =>
                                                              fsteps
                                                              tactic =>
                                                                exact ⟨th14, out14, hth14, hm14⟩
                                              · -- Entry of `if (!(alpha > 0)) ... else if (pure)`
                                                fsteps_nogrp
                                                fjoin_same
                                                fsteps_nogrp
                                                -- Loop 13: `while (i < n)` compute `yt, tt`
                                                ftactic =>
                                                  have hYT13 := rescale_view_y_theta hm11
                                                  refine wp_loop_inv_same (ts := [i64, f64, f64])
                                                    (fun (i13, _, _, ()) => i13.toNat ≤ P.n)
                                                    (fun (i13, _, _, ()) => P.n - i13.toNat)
                                                    (fun J13 hJ13 => ?_)
                                                    (fun J13 (i13, yt, tt, ()) hinv13 ih13 => ?_)
                                                  · sym => fsteps; tactic => exact Nat.zero_le _
                                                  · sym =>
                                                      fsteps_nogrp
                                                      · tactic =>
                                                          have h1 := bv64_add1_toNat i13
                                                            (by unfold bwenMaxDim at hnM; omega)
                                                          rw [h1]; omega
                                                      · tactic =>
                                                          have h1 := bv64_add1_toNat i13
                                                            (by unfold bwenMaxDim at hnM; omega)
                                                          rw [h1]; omega
                                                      · fjoin_same
                                                        fsteps_nogrp
                                                        fjoin_same
                                                        fsteps_nogrp
                                                        fjoin_same
                                                        fsteps
                                    · -- Loop 10 body (`g10 < ng && pz10`): `bwen_grp_kind` & `w`
                                      fsteps_nogrp
                                      fjoin_same
                                      · fsteps
                                        · tactic =>
                                            have h1 := bv64_add1_toNat g10
                                              (by unfold bwenMaxDim at hngLeM; omega)
                                            rw [h1]; omega
                                        · tactic =>
                                            have h1 := bv64_add1_toNat g10
                                              (by unfold bwenMaxDim at hngLeM; omega)
                                            rw [h1]; omega
                                      · ftactic =>
                                          have hg10Lt : g10.toNat < P.effNg := by
                                            unfold UnifiedProb.effNg; omega
                                          refine wp_bwen_grp_kind hmP3 hVal hg10Lt fun _ kd10 => ?_
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_bwen_grp_weight hmP3 hVal hg10Lt
                                                fun _ gw10 => ?_
                                              sym => fsteps
                              · -- Loop 9 body (`j9 < p`, read-only!)
                                subst hml9
                                sym =>
                                  fsteps_nogrp
                                  · tactic => rfl
                                  · tactic => rfl
                                  · tactic => rfl
                                  · fjoin0_same
                                    · fjoin0_same
                                      · fsteps
                                        · tactic =>
                                            have h1 := bv64_add1_toNat j9
                                              (by unfold bwenMaxDim at hpM; omega)
                                            rw [h1]; omega
                                        · tactic =>
                                            have h1 := bv64_add1_toNat j9
                                              (by unfold bwenMaxDim at hpM; omega)
                                            exact ⟨rfl, by rw [h1]; omega⟩
                                      · fsteps; tactic => rfl
                                    · fsteps; tactic => rfl
                                  · tactic => rfl
                              · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩
                          · -- Phase 3 entry (`if (has_zero_lam_unb)`)
                            fsteps_nogrp
                            · -- `has_zero_lam_unb = true`: Loop 4 + break `while (sw < 24u)`
                              ftactic =>
                                clear J2 ih2 hinv2 hHdr
                                refine wp_while_break_state
                                  (brkTs := [i64, i32]) (lpTs := [i64, i32])
                                  (fun x => x) (fun _ mlB =>
                                    RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P
                                      betaWs rWs R mlB)
                                  (fun x => x) (fun (_, sw, ()) => 24 - sw.toNat)
                                  (fun (_, sw, ()) ml4 => sw.toNat ≤ 24 ∧
                                    RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P
                                      betaWs rWs R ml4)
                                  (fun B bst mlB hB => ?_)
                                  (fun B L (g4, sw, ()) ml4 hB ih4 hinv4 => ?_)
                                  (fun B L hB hL => ?_)
                                · sym => fsteps; tactic => exact hB
                                · rcases hinv4 with ⟨hswLe, hInv4⟩
                                  sym =>
                                    fsteps_nogrp
                                    · -- Loop 4 body (`sw < 24u`): Loop 5 `while (g < ng)`
                                      ftactic =>
                                        have hswLt : sw.toNat < 24 := by assumption
                                        refine wp_loop_inv (ts := [i64, .bool])
                                          (fun (g5, _, ()) ml5 => g5.toNat ≤ ng.toNat ∧
                                            RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                                              ps pb P betaWs rWs R ml5)
                                          (fun (g5, _, ()) _ => ng.toNat - g5.toNat)
                                          (fun J5 hJ5 => ?_)
                                          (fun J5 (g5, anyViol, ()) ml5 hinv5 ih5 => ?_)
                                        · sym => fsteps; tactic => exact ⟨Nat.zero_le _, hInv4⟩
                                        · rcases hinv5 with ⟨hg5Le, th5, out5, hth5, hm5⟩
                                          sym =>
                                            fsteps_nogrp
                                            · -- Loop 5 body (`g5 < ng`)
                                              ftactic =>
                                                have hg5Lt : g5.toNat < P.effNg := by
                                                  unfold UnifiedProb.effNg; omega
                                                refine wp_bwen_grp_all hm5 hVal hg5Lt
                                                  fun _ g0 _ g1 _ kd _ gw hg01 hg1p => ?_
                                                sym =>
                                                  fjoin! (fun (_ : Tup Val [.bool]) ml6 =>
                                                    RescaleInv probPtr betaPtr rPtr thetaOutPtr
                                                      outPtr ps pb P betaWs rWs R ml6)
                                                  · -- After `if (kd == 0 || gw == 0.0)`: `g5 + 1`
                                                    fsteps
                                                    · tactic =>
                                                        have h1 := bv64_add1_toNat g5
                                                          (by unfold bwenMaxDim at hngLeM; omega)
                                                        rw [h1]; omega
                                                    · tactic =>
                                                        have h1 := bv64_add1_toNat g5
                                                          (by unfold bwenMaxDim at hngLeM; omega)
                                                        exact ⟨by rw [h1]; omega, by assumption⟩
                                                  · -- Entry of `if (kd == 0 || gw == 0.0)`
                                                    fjoin0_same
                                                    · -- Loop 6 + break `while (j < g1)`
                                                      ftactic => exact (by
  refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [.bool, i64])
    (fun x => x) (fun _ mlB6 =>
      RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R mlB6)
    (fun x => x) (fun (_, j6, ()) => g1.toNat - j6.toNat)
    (fun (_, j6, ()) ml6 => j6.toNat ≤ g1.toNat ∧
      RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml6)
    (fun B6 bst6 mlB6 hB6 => ?_)
    (fun B6 L6 (av6, j6, ()) ml6 hB6 ih6 hinv6 => ?_)
    (fun B6 L6 hB6 hL6 => ?_)
  · sym => fsteps; tactic => exact hB6
  · rcases hinv6 with ⟨hj6Le, th6, out6, hth6, hm6⟩
    have hC6 := rescale_view_coord hm6
    sym =>
      fsteps_nogrp
      · -- Loop 6 body (`j6 < g1`)
        fjoin! (fun (_ : Tup Val [.bool]) ml6' =>
          RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml6')
        · fsteps
          · tactic =>
              have h1 := bv64_add1_toNat j6 (by unfold bwenMaxDim at hpM; omega)
              rw [h1]; omega
          · tactic =>
              have h1 := bv64_add1_toNat j6 (by unfold bwenMaxDim at hpM; omega)
              exact ⟨by rw [h1]; omega, by assumption⟩
        · -- `if (prob->rho[j] == 0.0)`
          fsteps_nogrp
          · fjoin_same
            · fsteps_nogrp
              fjoin_same
              · fsteps_nogrp
                fjoin! (fun (_ : Tup Val [.bool]) ml6u =>
                  RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml6u)
                · fsteps
                  tactic => exact by assumption
                · fjoin0_same
                  · -- `unb_pos || unb_neg`
                    fsteps_nogrp
                    ftactic =>
                      have hj6Lt : j6.toNat < g1.toNat := by assumption
                      have hj6p : j6.toNat < P.p := by omega
                      refine iv_dot_rescale_wp hDot rfl hm6 hVal hj6p hth6
                        fun ok6 out7 m7 hm7 => ?_
                      have hC7 := rescale_view_coord hm7
                      clear hC6
                      sym =>
                        fsteps_nogrp
                        · -- `ok6 = true`
                          fjoin_same
                          · fsteps_nogrp
                            fjoin_same
                            · -- `shift != 0`
                              fjoin! (fun (_ : Tup Val [.bool]) mlS =>
                                RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                                  ps pb P betaWs rWs R mlS)
                              · fsteps
                                tactic => exact by assumption
                              · fsteps_nogrp
                                · -- Loop 7 (`x2`) + Loop 8 (`theta_out -= step * xj`)
                                  ftactic =>
                                    have hCT7 := rescale_view_col_theta hm7 hVal hj6p
                                    have hColL :
                                        ((pb.xWs.drop (j6.toNat * P.n)).take P.n).length = P.n := by
                                      have := col_fit hVal hj6p; simp; omega
                                    clear hC7
                                    refine wp_loop_inv_same (ts := [f64, i64])
                                      (fun (_, k7, ()) => k7.toNat ≤ P.n)
                                      (fun (_, k7, ()) => P.n - k7.toNat)
                                      (fun J7 hJ7 => ?_)
                                      (fun J7 (x2, k7, ()) hinv7 ih7 => ?_)
                                    · sym => fsteps; tactic => exact Nat.zero_le _
                                    · sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hk1 := bv64_add1_toNat k7
                                              (by unfold bwenMaxDim at hnM; omega)
                                            rw [hk1]; omega
                                        · tactic =>
                                            have hk1 := bv64_add1_toNat k7
                                              (by unfold bwenMaxDim at hnM; omega)
                                            rw [hk1]; omega
                                        · -- Exit Loop 7: `if (x2 > 0.0)`
                                          fjoin! (fun (_ : Tup Val [i64]) mlX =>
                                            RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                                              ps pb P betaWs rWs R mlX)
                                          · fsteps
                                            tactic => exact by assumption
                                          · fsteps_nogrp
                                            · -- Loop 8 `while (k < n)`
                                              ftactic =>
                                                refine wp_loop_inv (ts := [i64])
                                                  (fun (k8, ()) ml8 => k8.toNat ≤ P.n ∧
                                                    ∃ th8, th8.length = P.n ∧
                                                    (array64 (ps.pX + j6 * ps.n * 8#64)
                                                      ((pb.xWs.drop (j6.toNat * P.n)).take P.n) ⋆
                                                     array64 thetaOutPtr th8 ⋆
                                                     ColRest probPtr betaPtr rPtr outPtr
                                                       ps pb P j6 betaWs rWs out7 R) ml8)
                                                  (fun (k8, ()) _ => P.n - k8.toNat)
                                                  (fun J8 hJ8 => ?_)
                                                  (fun J8 (k8, ()) ml8 hinv8 ih8 => ?_)
                                                · sym =>
                                                    fsteps
                                                    tactic => exact ⟨Nat.zero_le _, th6, hth6, hCT7⟩
                                                · rcases hinv8 with ⟨hk8Le, th8, hth8, hCT8⟩
                                                  clear hCT7
                                                  sym =>
                                                    fsteps
                                                    · tactic =>
                                                        have hk1 := bv64_add1_toNat k8
                                                          (by unfold bwenMaxDim at hnM; omega)
                                                        rw [hk1]; omega
                                                    · tactic =>
                                                        rename_i pk8 _ hpk8 hm8'
                                                        have hk1 := bv64_add1_toNat k8
                                                          (by unfold bwenMaxDim at hnM; omega)
                                                        exact ⟨by rw [hk1]; omega, pk8, by omega,
                                                          sep_cast hm8' (by ac_rfl)⟩
                                                    · tactic =>
                                                        exact ⟨th8, out7, hth8,
                                                          rescale_of_col_theta hCT8 hVal hj6p⟩
                                            · tactic => exact ⟨th6, out7, hth6, hm7⟩
                                · tactic => exact ⟨th6, out7, hth6, hm7⟩
                            · fsteps
                          · fsteps
                        · -- `ok6 = false`: `break`!
                          tactic => exact ⟨th6, out7, hth6, hm7⟩
                  · fsteps
                    tactic => exact ⟨th6, out6, hth6, hm6⟩
              · fsteps
            · fsteps
          · tactic => exact ⟨th6, out6, hth6, hm6⟩
      · tactic => exact ⟨th6, out6, hth6, hm6⟩
  · sym => fsteps; tactic => exact ⟨hg01, th5, out5, hth5, hm5⟩)
                                                    · fsteps
                                                      tactic => exact ⟨th5, out5, hth5, hm5⟩
                                            · -- Loop 5 exit (`!(g5 < ng)`, `anyViol = true`)
                                              tactic => bv_omega
                                            · tactic =>
                                                exact ⟨by bv_omega, th5, out5, hth5, hm5⟩
                                            · tactic => exact ⟨th5, out5, hth5, hm5⟩
                                    · tactic => exact hInv4
                                · sym => fsteps; tactic => exact ⟨thL, outL, hthL, hmL⟩
                            · tactic => exact ⟨thL, outL, hthL, hmL⟩
                · ftactic =>
                    by_cases hng0 : ps.nGroups = 0#64
                    · sym => fsteps; tactic => exact heffE.1 hng0
                    · sym => fsteps; tactic => exact heffE.2 hng0

/-- `bwen_rescale_dual` delegates directly to `bwen_rescale_dual_for_beta` with `beta = NULL`. -/
public theorem bwen_rescale_dual_wp (Γ : Env)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec) :
    ∀ xs m Q X, bwenRescaleDualSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_body xs m Q X := by
  rintro ⟨probPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, rWs, thetaWs, out0, R, hm, hVal, hrL, hthetaL, hQ⟩
  unfold Func.wp bwen_rescale_dual_body
  have hm' : (ProbMem probPtr ps pb ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp else array64 0#64 []) ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem := by
    simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, 0#64, rPtr, thetaOutPtr, outPtr, ())) rfl
        (hRescale _ mem _ X ⟨ps, pb, P, [], rWs, thetaWs, out0, R, hm', hVal,
          fun h => absurd rfl h, hrL, hthetaL, fun ok thetaWs' out' m' htl' hm'' _ => ?_⟩)
      sym =>
        fsteps
        tactic =>
          simp only [↓reduceIte] at hm''
          exact hQ ok thetaWs' out' m' htl' (sep_cast hm'' (by ac_rfl))

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
