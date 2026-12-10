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
# `NumOpt.Proofs.Checker.SglBisectAlpha`: WP Proof for `bwen_sgl_bisect_alpha` (`<= std3`)

Verifies memory safety and termination of `bwen_sgl_bisect_alpha` against `bwenSglBisectAlphaSpec`
with explicit loop invariants and measures for all 4 loops (max nesting depth 2).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure & Spatial Framing Helpers -/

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

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have haddr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hjnLt : j.toNat * P.n < 2 ^ 41 := by
      have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]
  rw [haddr]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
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

/-- Opaque untouched-heap tail for `bwen_sgl_bisect_alpha` loops (5 atoms in `framecalc`). -/
private def SglRest (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 thetaPtr thetaWs ⋆ R

private def SglFlat (probPtr thetaPtr outPtr : BitVec 64) (ps : BwenProbStruct)
    (pb : ProbBufs) (thetaWs : List (BitVec 64)) (outL : BwenCertOutStruct)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
    outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
  SglRest ps pb thetaPtr thetaWs R

private theorem sglFlat_of_mem {probPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m) :
    SglFlat probPtr thetaPtr outPtr ps pb thetaWs outL R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold SglFlat SglRest
  exact sep_cast hm (by ac_rfl)

private theorem mem_of_sglFlat {probPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SglFlat probPtr thetaPtr outPtr ps pb thetaWs outL R m) :
    (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m := by
  unfold SglFlat SglRest at hm
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  exact sep_cast hm (by ac_rfl)

private def GrpPosRest (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R

private theorem sglFlat_split_grp_pos {probPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hf : SglFlat probPtr thetaPtr outPtr ps pb thetaWs outL R m) (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      GrpPosRest ps pb (array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  have hm := mem_of_sglFlat hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold GrpPosRest
  simp only [hne, ↓reduceIte] at hm
  exact sep_cast hm (by ac_rfl)

private theorem iv_dot_sgl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    {probPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hf : SglFlat probPtr thetaPtr outPtr ps pb thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      SglFlat probPtr thetaPtr outPtr ps pb thetaWs out' R m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args k) m := by
  have hm := mem_of_sglFlat hf
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr out0 ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp] at hm
    exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    out0.tmp_lo, out0.tmp_hi,
    ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr out0 ⋆ R,
    hmDot, ?_, ?_, ?_, ?_, ?_⟩
  · intro mR hmR
    exact ⟨probMem_col_slice (R := array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr out0 ⋆ R)
        (sep_cast hmR (by ac_rfl)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ BwenCertOutRest outPtr out0 ⋆ R, sep_cast hmR (by ac_rfl)⟩⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega
  · intro ok lo' hi' m' hm' _
    have hmRe : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m' := by
      rw [← bwenCertOutMem_join_tmp outPtr out0 lo' hi']
      exact sep_cast hm' (by ac_rfl)
    exact hk ok { out0 with tmp_lo := lo', tmp_hi := hi' } m' (sglFlat_of_mem hmRe)

/-! ## 2. FrameCalc WP Proofs for `bwen_sgl_term_sq` & `bwen_sgl_bisect_alpha` -/

/-- `bwen_sgl_term_sq` satisfies `bwenSglTermSqSpec` (pure, total, terminating). -/
public theorem bwen_sgl_term_sq_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenSglTermSqSpec xs m Q X → Func.wp Γ bwen_sgl_term_sq_body xs m Q X := by
  rintro ⟨a, vlo, vhi, lp, ln, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_sgl_term_sq_body
  sym =>
    fsteps_nogrp
    fcall hMulHi
    fsteps_nogrp
    fcall hMulLo
    fsteps_nogrp
    fcall hSubHi
    fsteps_nogrp
    fcall hSubHi
    fsteps_nogrp
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · fsteps_nogrp
        fcall hMulHi
        fsteps
      · fsteps
    · fsteps

set_option maxHeartbeats 1200000 in
/-- `bwen_sgl_bisect_alpha` satisfies `bwenSglBisectAlphaSpec` (memory-safe & terminating). -/
public theorem bwen_sgl_bisect_alpha_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hSglTerm : Γ.Has "bwen_sgl_term_sq" bwenSglTermSqSpec) :
    ∀ xs m Q X, bwenSglBisectAlphaSpec xs m Q X →
      Func.wp Γ bwen_sgl_bisect_alpha_body xs m Q X := by
  rintro ⟨probPtr, g, thetaPtr, curAlpha, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, R, hm, hVal, hg, hthetaL, hQ⟩
  unfold Func.wp bwen_sgl_bisect_alpha_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngP : P.ng ≤ P.p := P.hng
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgBd := gPtr_bounds P g.toNat hg
  have hg0E := valid_grp_g0 hVal hg
  have hg1E := valid_grp_g1 hVal hg
  have hQflat : ∀ (aOut : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      SglFlat probPtr thetaPtr outPtr ps pb thetaWs outL R ml → Q (aOut, ()) ml :=
    fun aOut outL ml hf => hQ aOut outL ml (mem_of_sglFlat hf)
  have hf0 : SglFlat probPtr thetaPtr outPtr ps pb thetaWs out0 R mem := sglFlat_of_mem hm
  have hFlatUnf0 := hf0; unfold SglFlat at hFlatUnf0
  clear hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    · fsteps_nogrp
      fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
      · fsteps_nogrp
        fjoin_same
        · -- After `g0, g1, gw`: Loop 1 `while (j < g1)`
          fsteps_nogrp
          ftactic =>
            have hg0 : g0.toNat = P.g0 ⟨g.toNat, hg⟩ := by assumption
            have hg1 : g1.toNat = P.g1 ⟨g.toNat, hg⟩ := by assumption
            have hg01 : g0.toNat ≤ g1.toNat := by omega
            have hg1p : g1.toNat ≤ P.p := by omega
            refine wp_loop_inv (ts := List.replicate 32 f64 ++ [f64, .bool, i64])
              (fun xs ml =>
                let j := xs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                j.toNat ≤ g1.toNat ∧
                ∃ outL, SglFlat probPtr thetaPtr outPtr ps pb thetaWs outL R ml)
              (fun xs _ =>
                let j := xs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                g1.toNat - j.toNat)
              (fun J1 hJ1 => ?_) (fun J1 xs1 ml hinv1 ih1 => ?_)
            · sym => fsteps; tactic => exact ⟨hg01, out0, hf0⟩
            · rcases xs1 with ⟨vlo0, vhi0, lp0, ln0, vlo1, vhi1, lp1, ln1,
                vlo2, vhi2, lp2, ln2, vlo3, vhi3, lp3, ln3,
                vlo4, vhi4, lp4, ln4, vlo5, vhi5, lp5, ln5,
                vlo6, vhi6, lp6, ln6, vlo7, vhi7, lp7, ln7, sqHi, anyLam, j, ⟨⟩⟩
              rcases hinv1 with ⟨hjLe, outL, hfL⟩
              have hU := hfL; unfold SglFlat at hU
              clear hf0 hFlatUnf0
              sym =>
                fsteps_nogrp
                · -- Loop 1 body (`j < g1`)
                  ftactic =>
                    have hjLt : j.toNat < g1.toNat := by assumption
                    have hjp : j.toNat < P.p := by omega
                    refine iv_dot_sgl_wp hDot rfl hfL hVal hjp hthetaL fun ok out1 m1 hf1 => ?_
                    have hU1 := hf1; unfold SglFlat at hU1
                    clear hfL hU
                    sym =>
                      fsteps_nogrp
                      · -- `ok = true`
                        fjoin_same
                        · fsteps_nogrp
                          fjoin_same
                          · fsteps_nogrp
                            fcall hSubHi
                            fsteps_nogrp
                            fcall hSubHi
                            fsteps_nogrp
                            fjoin_same
                            · fsteps_nogrp
                              fjoin_same
                              · fsteps_nogrp
                                fcall hMulHi
                                fsteps_nogrp
                                fcall hAddHi
                                fsteps
                                · tactic =>
                                    have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                    rw [hj1]; omega
                                · tactic =>
                                    have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                    exact ⟨by rw [hj1]; omega, out1, hf1⟩
                              · fsteps
                            · fsteps
                          · fsteps
                        · fsteps
                      · -- `ok = false`: `return 0.0`
                        tactic => exact hQflat _ out1 m1 hf1
                · -- Loop 1 exit (`!(j < g1)`)
                  fsteps_nogrp
                  fcall hSqrtHi
                  fsteps_nogrp
                  · tactic => exact hQflat _ outL ml hfL
                  · tactic => exact hQflat _ outL ml hfL
                  · fcall hDivLo
                    fsteps_nogrp
                    fcall hDn
                    fsteps_nogrp
                    fjoin_same
                    · fsteps_nogrp
                      · -- `any_lam = true`, `a_lo >= cur_alpha`
                        tactic => exact hQflat _ outL ml hfL
                      · -- Fast path (`dg <= 8ULL`)
                        fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                        fcall hAddHi; fsteps_nogrp
                        fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                        fcall hAddHi; fsteps_nogrp; fcall hAddHi; fsteps_nogrp
                        fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                        fcall hAddHi; fsteps_nogrp
                        fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                        fcall hAddHi; fsteps_nogrp; fcall hAddHi; fsteps_nogrp
                        fcall hAddHi; fsteps_nogrp
                        fcall hSqrtHi
                        fsteps_nogrp
                        · tactic => exact hQflat _ outL ml hfL
                        · ftactic =>
                            refine wp_while_break_state
                              (brkTs := [f64, f64, i32]) (lpTs := [f64, f64, i32])
                              (fun x => x) (fun _ mlB => mlB = ml)
                              (fun x => x) (fun (_, _, it, ()) => 52 - it.toNat)
                              (fun (_, _, it, ()) ml3 => it.toNat ≤ 52 ∧ ml3 = ml)
                              (fun B bst mlB hB => ?_)
                              (fun B L (aLo3, aHi3, it, ()) ml3 hB ih3 hinv3 => ?_)
                              (fun B L hB hL => ?_)
                            · sym =>
                                fsteps_nogrp
                                fcall hDn
                                fsteps
                                tactic => exact hQflat _ outL mlB (hB ▸ hfL)
                            · rcases hinv3 with ⟨hitLe, rfl⟩
                              sym =>
                                fsteps_nogrp
                                · tactic => rfl
                                · tactic => rfl
                                · fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                                  fcall hAddHi; fsteps_nogrp
                                  fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                                  fcall hAddHi; fsteps_nogrp; fcall hAddHi; fsteps_nogrp
                                  fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                                  fcall hAddHi; fsteps_nogrp
                                  fcall hSglTerm; fsteps_nogrp; fcall hSglTerm; fsteps_nogrp
                                  fcall hAddHi; fsteps_nogrp; fcall hAddHi; fsteps_nogrp
                                  fcall hAddHi; fsteps_nogrp
                                  fjoin_same
                                  · fsteps
                                    · tactic => bv_omega
                                    · tactic => exact ⟨by bv_omega, rfl⟩
                                  · fcall hSqrtHi
                                    fsteps
                                · tactic => rfl
                            · sym => fsteps; tactic => rfl
                      · -- Fallback (`dg > 8ULL`): Loop 2 `while (j < g1)`
                        ftactic =>
                          refine wp_loop_inv (ts := [i64, f64])
                            (fun (j2, _, ()) ml2 => j2.toNat ≤ g1.toNat ∧
                              ∃ out2, SglFlat probPtr thetaPtr outPtr ps pb thetaWs out2 R ml2)
                            (fun (j2, _, ()) _ => g1.toNat - j2.toNat)
                            (fun J2 hJ2 => ?_) (fun J2 (j2, cSqHi, ()) ml2 hinv2 ih2 => ?_)
                          · sym => fsteps; tactic => exact ⟨hg01, outL, hfL⟩
                          · rcases hinv2 with ⟨hj2Le, out2, hf2⟩
                            have hU2 := hf2; unfold SglFlat at hU2
                            clear hfL hU
                            sym =>
                              fsteps_nogrp
                              · -- Loop 2 body (`j2 < g1`)
                                ftactic =>
                                  have hj2Lt : j2.toNat < g1.toNat := by assumption
                                  have hj2p : j2.toNat < P.p := by omega
                                  refine iv_dot_sgl_wp hDot rfl hf2 hVal hj2p hthetaL
                                    fun ok2 out3 m3 hf3 => ?_
                                  have hU3 := hf3; unfold SglFlat at hU3
                                  clear hf2 hU2
                                  sym =>
                                    fsteps_nogrp
                                    · fcall hSglTerm
                                      fsteps_nogrp
                                      fcall hAddHi
                                      fsteps
                                      · tactic =>
                                          have h1 := bv64_add1_toNat j2
                                            (by unfold bwenMaxDim at hpM; omega)
                                          rw [h1]; omega
                                      · tactic =>
                                          have h1 := bv64_add1_toNat j2
                                            (by unfold bwenMaxDim at hpM; omega)
                                          exact ⟨by rw [h1]; omega, out3, hf3⟩
                                    · tactic => exact hQflat _ out3 m3 hf3
                              · -- Loop 2 exit (`!(j2 < g1)`)
                                fcall hSqrtHi
                                fsteps_nogrp
                                · tactic => exact hQflat _ out2 ml2 hf2
                                · ftactic =>
                                    refine wp_while_break_state
                                      (brkTs := [i64, f64, f64, i32])
                                      (lpTs := [i64, f64, f64, i32])
                                      (fun x => x) (fun _ mlB => ∃ outB,
                                        SglFlat probPtr thetaPtr outPtr ps pb thetaWs outB R mlB)
                                      (fun x => x) (fun (_, _, _, it, ()) => 52 - it.toNat)
                                      (fun (_, _, _, it, ()) ml3 => it.toNat ≤ 52 ∧ ∃ out3,
                                        SglFlat probPtr thetaPtr outPtr ps pb thetaWs out3 R ml3)
                                      (fun B bst mlB hB => ?_)
                                      (fun B L (j3, aLo3, aHi3, it, ()) ml3 hB ih3 hinv3 => ?_)
                                      (fun B L hB hL => ?_)
                                    · -- Break block: `return f64_next_dn(a_lo)`
                                      rcases hB with ⟨outB, hfB⟩
                                      clear hf2 hU2
                                      sym =>
                                        fsteps_nogrp
                                        fcall hDn
                                        fsteps
                                        tactic => exact hQflat _ outB mlB hfB
                                    · -- Loop 3 body: `while (it < 52u)`
                                      rcases hinv3 with ⟨hitLe, out3, hf3⟩
                                      have hU3 := hf3; unfold SglFlat at hU3
                                      clear hf2 hU2
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact ⟨out3, hf3⟩
                                        · tactic => exact ⟨out3, hf3⟩
                                        · -- Loop 4: `while (j4 < g1)`
                                          ftactic =>
                                            have hitLt : it.toNat < 52 := by assumption
                                            refine wp_loop_inv (ts := [i64, f64])
                                              (fun (j4, _, ()) ml4 => j4.toNat ≤ g1.toNat ∧
                                                ∃ out4, SglFlat probPtr thetaPtr outPtr ps pb
                                                  thetaWs out4 R ml4)
                                              (fun (j4, _, ()) _ => g1.toNat - j4.toNat)
                                              (fun J4 hJ4 => ?_)
                                              (fun J4 (j4, mSqHi, ()) ml4 hinv4 ih4 => ?_)
                                            · sym => fsteps; tactic => exact ⟨hg01, out3, hf3⟩
                                            · rcases hinv4 with ⟨hj4Le, out4, hf4⟩
                                              have hU4 := hf4; unfold SglFlat at hU4
                                              clear hf3 hU3
                                              sym =>
                                                fsteps_nogrp
                                                · -- Loop 4 body (`j4 < g1`)
                                                  ftactic =>
                                                    have hj4Lt : j4.toNat < g1.toNat := by
                                                      assumption
                                                    have hj4p : j4.toNat < P.p := by omega
                                                    refine iv_dot_sgl_wp hDot rfl hf4 hVal hj4p
                                                      hthetaL fun ok4 out5 m5 hf5 => ?_
                                                    have hU5 := hf5; unfold SglFlat at hU5
                                                    clear hf4 hU4
                                                    sym =>
                                                      fsteps_nogrp
                                                      · fcall hSglTerm
                                                        fsteps_nogrp
                                                        fcall hAddHi
                                                        fsteps
                                                        · tactic =>
                                                            have h1 := bv64_add1_toNat j4
                                                              (by unfold bwenMaxDim at hpM; omega)
                                                            rw [h1]; omega
                                                        · tactic =>
                                                            have h1 := bv64_add1_toNat j4
                                                              (by unfold bwenMaxDim at hpM; omega)
                                                            exact ⟨by rw [h1]; omega, out5, hf5⟩
                                                      · tactic => exact hQflat _ out5 m5 hf5
                                                · -- Loop 4 exit (`!(j4 < g1)`)
                                                  fjoin_same
                                                  · fsteps
                                                    · tactic => bv_omega
                                                    · tactic => exact ⟨by bv_omega, out4, hf4⟩
                                                  · fcall hSqrtHi
                                                    fsteps
                                        · tactic => exact ⟨out3, hf3⟩
                                    · -- Loop 3 entry
                                      sym => fsteps; tactic => exact ⟨out2, hf2⟩
                      · -- `any_lam = false`: `return f64_next_dn(a_lo)`
                        fcall hDn
                        fsteps
                        tactic => exact hQflat _ outL ml hfL
                    · fsteps
                  · tactic => exact hQflat _ outL ml hfL
        · -- `bwen_grp_weight` entry
          ftactic =>
            by_cases hng0 : ps.nGroups = 0#64
            · sym => fsteps
            · have hPpos := valid_ng_pos hVal hng0
              have hgwL := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2.2
              have hglt : g.toNat < P.ng := by
                have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
                have hg' := hg; unfold UnifiedProb.effNg at hg'
                simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg'; omega
              have hmPos := sglFlat_split_grp_pos hf0 hng0
              clear hf0 hFlatUnf0
              sym => fsteps
      · -- `bwen_grp_end` entry
        ftactic =>
          by_cases hng0 : ps.nGroups = 0#64
          · sym => fsteps; tactic => exact hg1E.1 hng0
          · have hPpos := valid_ng_pos hVal hng0
            have hgpLen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
            have h := hg1E.2 hng0
            have hgpL := h.1
            have hadd : (g + 1#64).toNat = g.toNat + 1 :=
              bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
            have hmPos := sglFlat_split_grp_pos hf0 hng0
            clear hf0 hFlatUnf0
            sym =>
              fsteps
              tactic =>
                rw [setWidth64_toNat_32]
                rw [getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
                exact h.2
    · -- `bwen_grp_start` entry
      ftactic =>
        by_cases hng0 : ps.nGroups = 0#64
        · sym => fsteps; tactic => exact hg0E.1 hng0
        · have h := hg0E.2 hng0
          have hgpL := h.1
          have hmPos := sglFlat_split_grp_pos hf0 hng0
          clear hf0 hFlatUnf0
          sym =>
            fsteps
            tactic =>
              rw [setWidth64_toNat_32]
              rw [getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
              exact h.2

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha
