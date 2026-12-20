/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.PrimalUpper`: Verified WP Proof for `bwen_csc_primal_upper` (`<= std3`)

Verifies `bwen_csc_primal_upper` (`bwen_csc_checker.h:376-546`) with zero `sorry`:
1. Sparse CSC scatter loop invariant (`CscScatterRowInv`) using `CscMatValid.rowStrict`,
   `cscEntry_eq_val`, `cscEntry_eq_zero`, and `primalResRowState_mono`, arriving at
   `PrimalResOuterInv P β P.p nnz rWs aWs`.
2. Vectorized `iv_dot_and_norm_f64` residual-norm upper bound (`csc_pu_fit_wp`) reusing
   `PrimalResMath` (`pu_normSq_le`, `primalResRowState_rump_vec_err`, `primalFit_vec_bound`,
   `primalFit_exactZero_bound`).
3. Block-regularizer upper bound (`csc_pu_reg_wp`, `csc_pu_grp_inner_wp`) and top-level
   `bwen_csc_primal_upper_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.PrimalUpper

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

/-! ## 1. Pure Arithmetic, Separation-Logic & Memory Combinators -/

private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_ar h1) (r_al h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at h
private theorem r_sub_sub (a b c : Rat) : a - (b + c) = a - b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_half_mul_eq (a : Rat) : (1 / 2) * a = a / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def 1 b, Rat.one_mul, Rat.div_def a b]
private theorem r_le_of_not_lt {a b : Rat} (h : ¬b < a) : a ≤ b := Rat.not_lt.mp h

private theorem nat_maxDim_lt64 {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem nat_mul_maxDim_lt64 {m n : Nat} (hm : m ≤ bwenMaxDim) (hn : n ≤ bwenMaxDim) :
    m * n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hm hn) (by decide)

private theorem bv64_addr_idx8 (a j : BitVec 64) :
    a + j * 8#64 = a + BitVec.ofNat 64 (8 * j.toNat) := by
  have h : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
  rw [h]

private theorem bv64_addr_idx4 (a j : BitVec 64) :
    a + j * 4#64 = a + BitVec.ofNat 64 (4 * j.toNat) := by
  have h : j * 4#64 = BitVec.ofNat 64 (4 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
  rw [h]

private theorem list_lt {α : Type} {xs : List α} {i : Nat} (n : Nat) (h : xs.length = n)
    (hi : i < n) : i < xs.length := h.symm ▸ hi

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wp_jnz_ult {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (he : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a.ult b)) t e) m :=
  ⟨fun h => ht (by rw [BitVec.ult_eq_decide] at h; exact of_decide_eq_true h),
   fun h => he (by rw [BitVec.ult_eq_decide] at h; exact Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem bv64_add1_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx hn)

private theorem bv64_add1_le {x : BitVec 64} {n : Nat} (hx : x.toNat ≤ n) (hn : n + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.add_le_add_right hx 1) hn)

private theorem wp_jnz_beq {n : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec n} {t e : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X t m) (he : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a == b)) t e) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => he fun heq => by
    dsimp only [Arg.val] at h; rw [heq, beq_self_eq_true] at h; cases h⟩

private theorem wp_jnz_bne {n : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec n} {t e : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X t m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a != b)) t e) m :=
  ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (by
    dsimp only [Arg.val] at h; rw [bne_eq_false_iff_eq] at h; exact h)⟩

/-! ## 2. Pure Sparse Scatter & Regularizer Helpers -/

private def CscScatterRowInv (M : CscMat) (P : UnifiedProb) (β : RVec P.p)
    (j nnz c0 k : Nat) (rW aW : List (BitVec 64)) : Prop :=
  rW.length = P.n ∧ aW.length = P.n ∧
  ∀ i : Fin P.n,
    if ∃ t : Fin M.nnz, c0 ≤ t.val ∧ t.val < k ∧ M.rowIdx t = i.val then
      PrimalResRowState (rW.getD i.val 0#64) (aW.getD i.val 0#64) (nnz + 1)
        (P.y i - rangeSum 0 (j + 1) (fun c => P.X i c * β c))
    else
      PrimalResRowState (rW.getD i.val 0#64) (aW.getD i.val 0#64) nnz
        (P.y i - rangeSum 0 j (fun c => P.X i c * β c))

private theorem cscScatterRowInv_init {M : CscMat} {P : UnifiedProb} {β : RVec P.p}
    {j nnz c0 : Nat} {rW aW : List (BitVec 64)}
    (hOut : PrimalResOuterInv P β j nnz rW aW) :
    CscScatterRowInv M P β j nnz c0 c0 rW aW := by
  refine ⟨hOut.2.2.1, hOut.2.2.2.1, fun i => ?_⟩
  have hno : ¬∃ t : Fin M.nnz, c0 ≤ t.val ∧ t.val < c0 ∧ M.rowIdx t = i.val := by
    rintro ⟨_, h1, h2, _⟩; exact Nat.not_lt_of_ge h1 h2
  simp only [hno, ↓reduceIte]
  exact hOut.2.2.2.2 i

private theorem cscScatterRowInv_step {M : CscMat} {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rW aW : List (BitVec 64)}
    {bBit pk rNew aNew : BitVec 64}
    (hMn : M.n = P.n) (hMp : M.p = P.p) (hMv : CscMatValid M)
    (hX : ∀ (i : Fin P.n) (c : Fin P.p) (hi : i.val < M.n) (hc : c.val < M.p),
      P.X i c = cscEntry M ⟨i.val, hi⟩ ⟨c.val, hc⟩)
    (hj : j < P.p) (hkGe : M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ k)
    (hkLt : k < M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).succ)
    (hInv : CscScatterRowInv M P β j nnz (M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc) k rW aW)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hkNNZ : k < M.nnz)
    (hpk : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (M.valsBits ⟨k, hkNNZ⟩)) (unpackFloat .d bBit)) pk)
    (hrNew : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rW.getD (M.rowIdx ⟨k, hkNNZ⟩) 0#64)) (unpackFloat .d pk)) rNew)
    (haNew : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aW.getD (M.rowIdx ⟨k, hkNNZ⟩) 0#64))
      (unpackFloat .d (pk &&& ivAbsMask))) aNew) :
    let row := M.rowIdx ⟨k, hkNNZ⟩
    CscScatterRowInv M P β j nnz (M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc) (k + 1)
      (rW.set row rNew) (aW.set row aNew) := by
  rcases hInv with ⟨hrL, haL, hrows⟩
  let jM : Fin M.p := ⟨j, hMp ▸ hj⟩
  let kf : Fin M.nnz := ⟨k, hkNNZ⟩
  let row := M.rowIdx kf
  have hrowLt : row < P.n := hMn ▸ hMv.rowLt kf
  refine ⟨by rw [List.length_set, hrL], by rw [List.length_set, haL], fun i => ?_⟩
  by_cases hiRow : i.val = row
  · have hex : ∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
        t.val < k + 1 ∧ M.rowIdx t = i.val :=
      ⟨kf, hkGe, Nat.lt_succ_self _, hiRow.symm⟩
    simp only [hex, ↓reduceIte]
    rw [hiRow, getD_set_self rW row rNew 0#64 (hrL.symm ▸ hrowLt),
      getD_set_self aW row aNew 0#64 (haL.symm ▸ hrowLt)]
    have hnotPrev : ¬∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
        t.val < k ∧ M.rowIdx t = i.val := by
      rintro ⟨t, ht1, ht2, htr⟩
      have hlt := hMv.rowStrict jM t kf ht1 ht2 hkLt
      exact Nat.ne_of_lt hlt (htr.trans hiRow)
    have hprev := hrows i
    simp only [hnotPrev, ↓reduceIte] at hprev
    rw [hiRow] at hprev
    have hstep := primalResRowState_step hprev hpk hrNew haNew
    have hxEq : P.X i ⟨j, hj⟩ = f64ValRat (M.valsBits kf) := by
      rw [hX i ⟨j, hj⟩ (hMn.symm ▸ i.isLt) (hMp.symm ▸ hj)]
      have hiM : (⟨i.val, hMn.symm ▸ i.isLt⟩ : Fin M.n) = ⟨M.rowIdx kf, hMv.rowLt kf⟩ :=
        Fin.ext hiRow
      rw [hiM]
      exact cscEntry_eq_val hMv ⟨M.rowIdx kf, hMv.rowLt kf⟩ jM kf ⟨hkGe, hkLt⟩ rfl
    rw [← hxEq, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj, r_sub_sub]
    exact hstep
  · rw [getD_set_ne rW row i.val rNew 0#64 hiRow, getD_set_ne aW row i.val aNew 0#64 hiRow]
    have hiff : (∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
        t.val < k + 1 ∧ M.rowIdx t = i.val) ↔
        (∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
          t.val < k ∧ M.rowIdx t = i.val) := by
      constructor
      · rintro ⟨t, ht1, ht2, htr⟩
        by_cases htk : t.val = k
        · have : t = kf := Fin.ext htk; subst this; exact absurd htr.symm hiRow
        · exact ⟨t, ht1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht2) htk, htr⟩
      · rintro ⟨t, ht1, ht2, htr⟩; exact ⟨t, ht1, Nat.lt_succ_of_lt ht2, htr⟩
    have hprev := hrows i
    by_cases hex : ∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
        t.val < k ∧ M.rowIdx t = i.val
    · have hex' := hiff.mpr hex
      simp only [hex, ↓reduceIte] at hprev
      simp only [hex', ↓reduceIte]; exact hprev
    · have hex' : ¬∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
          t.val < k + 1 ∧ M.rowIdx t = i.val := fun h => hex (hiff.mp h)
      simp only [hex, ↓reduceIte] at hprev
      simp only [hex', ↓reduceIte]; exact hprev

private theorem cscScatterRowInv_finish {M : CscMat} {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rW aW : List (BitVec 64)}
    (hMn : M.n = P.n) (hMp : M.p = P.p) (_hMv : CscMatValid M)
    (hX : ∀ (i : Fin P.n) (c : Fin P.p) (hi : i.val < M.n) (hc : c.val < M.p),
      P.X i c = cscEntry M ⟨i.val, hi⟩ ⟨c.val, hc⟩)
    (hj : j < P.p) (hnnzLe : nnz ≤ j)
    (hDone : CscScatterRowInv M P β j nnz (M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc)
      (M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).succ) rW aW) :
    PrimalResOuterInv P β (j + 1) (nnz + 1) rW aW := by
  rcases hDone with ⟨hrL, haL, hrows⟩
  let jM : Fin M.p := ⟨j, hMp ▸ hj⟩
  refine ⟨hj, Nat.add_le_add_right hnnzLe 1, hrL, haL, fun i => ?_⟩
  have hprev := hrows i
  by_cases hex : ∃ t : Fin M.nnz, M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).castSucc ≤ t.val ∧
      t.val < M.colPtr (⟨j, hMp ▸ hj⟩ : Fin M.p).succ ∧ M.rowIdx t = i.val
  · simp only [hex, ↓reduceIte] at hprev; exact hprev
  · simp only [hex, ↓reduceIte] at hprev
    have hx0 : P.X i ⟨j, hj⟩ = 0 := by
      rw [hX i ⟨j, hj⟩ (hMn.symm ▸ i.isLt) (hMp.symm ▸ hj)]
      exact cscEntry_eq_zero ⟨i.val, hMn.symm ▸ i.isLt⟩ jM fun t ht1 ht2 htr =>
        hex ⟨t, ht1, ht2, htr⟩
    rw [rangeSum_step (Nat.zero_le j) hj, hx0, Rat.zero_mul, Rat.add_zero]
    exact primalResRowState_mono (Nat.le_succ nnz) hprev

private theorem normBound_default (P : UnifiedProb) (β : RVec P.p) (g : Fin P.effNg) :
    let s := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
    0 ≤ s ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq s := by
  dsimp only
  have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
    (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
  have hs0 : 0 ≤ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1 :=
    Rat.add_nonneg hnn (by decide)
  refine ⟨hs0, ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
  change a ≤ ratSq (a + 1); unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.one_mul, Rat.mul_one, Rat.add_assoc]
  exact Rat.le_trans (r_le_add_r hs0) (r_le_add_l ha2)

private theorem primalCoordL1_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lpBit bjBit prod reg0 reg1 : BitVec 64}
    (hbPos : 0 < f64ValRat bjBit) (hbEq : f64ValRat bjBit = β c)
    (hlpEq : f64ValRat lpBit = P.lamPos c)
    (hprod : f64IsFinite prod = true → f64IsFinite lpBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat lpBit * f64ValRat bjBit ≤ f64ValRat prod)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg0 + f64ValRat prod ≤ f64ValRat reg1)
    (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg0 = true ∧
    f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) ≤
      f64ValRat reg1 := by
  obtain ⟨h0F, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [hlpEq, hbEq] at hpLe; rw [hbEq] at hbPos
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  have h1 : 0 ≤ β c := Rat.le_of_lt hbPos
  have h2 : ¬(β c ≤ 0) := Rat.not_le.mpr hbPos
  simp only [h1, h2, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
  exact Rat.le_trans (r_al hpLe) haddLe

private theorem primalCoordL1_neg {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lnBit bjBit prod reg0 reg1 : BitVec 64}
    (hbNeg : f64ValRat bjBit < 0) (hbEq : f64ValRat bjBit = β c)
    (hlnEq : f64ValRat lnBit = P.lamNeg c)
    (hprod : f64IsFinite prod = true →
      f64IsFinite lnBit = true ∧ f64IsFinite (bjBit ^^^ 0x8000000000000000#64) = true ∧
      f64ValRat lnBit * f64ValRat (bjBit ^^^ 0x8000000000000000#64) ≤ f64ValRat prod)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg0 + f64ValRat prod ≤ f64ValRat reg1)
    (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg0 = true ∧
    f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) ≤
      f64ValRat reg1 := by
  obtain ⟨h0F, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [f64ValRat_neg, hlnEq, hbEq] at hpLe; rw [hbEq] at hbNeg
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  have h1 : ¬(0 ≤ β c) := Rat.not_le.mpr hbNeg
  have h2 : β c ≤ 0 := Rat.le_of_lt hbNeg
  simp only [h1, h2, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
  exact Rat.le_trans (r_al hpLe) haddLe

private theorem primalCoordL1_zero {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    (hp0 : 0 < β c → P.lamPos c = 0) (hn0 : β c < 0 → P.lamNeg c = 0) :
    P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) = 0 := by
  unfold ratPosPart ratNegPart
  by_cases hgt : 0 < β c
  · have h1 : 0 ≤ β c := Rat.le_of_lt hgt
    have h2 : ¬(β c ≤ 0) := Rat.not_le.mpr hgt
    simp only [h1, h2, ↓reduceIte, hp0 hgt, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  · by_cases hlt : β c < 0
    · have h1 : ¬(0 ≤ β c) := Rat.not_le.mpr hlt
      have h2 : β c ≤ 0 := Rat.le_of_lt hlt
      simp only [h1, h2, ↓reduceIte, hn0 hlt, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    · have h0 : β c = 0 := Rat.le_antisymm (r_le_of_not_lt hgt) (r_le_of_not_lt hlt)
      simp only [h0, Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]

private theorem primalCoordRho_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {rhoBit bjBit b2 rb2 halfRb2 reg1 reg2 : BitVec 64}
    (hbEq : f64ValRat bjBit = β c) (hrhoEq : f64ValRat rhoBit = P.rho c)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat bjBit * f64ValRat bjBit ≤ f64ValRat b2)
    (hrb2 : f64IsFinite rb2 = true → f64IsFinite rhoBit = true ∧ f64IsFinite b2 = true ∧
      f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2)
    (hhalf : f64IsFinite halfRb2 = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite rb2 = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat rb2 ≤ f64ValRat halfRb2)
    (hadd : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧ f64IsFinite halfRb2 = true ∧
      f64ValRat reg1 + f64ValRat halfRb2 ≤ f64ValRat reg2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite reg1 = true ∧
    f64ValRat reg1 + (P.rho c / 2) * ratSq (β c) ≤ f64ValRat reg2 := by
  obtain ⟨h1F, hhrF, haddLe⟩ := hadd h2F
  obtain ⟨_, hrbF, hhalfLe⟩ := hhalf hhrF
  obtain ⟨_, hb2F, hrbLe⟩ := hrb2 hrbF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  rw [f64ValRat_half] at hhalfLe; rw [hrhoEq] at hrbLe; rw [hbEq] at hb2Le
  have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (P.hrho c)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 hrbLe) hhalfNN
  refine ⟨h1F, ?_⟩
  have hterm : (P.rho c / 2) * ratSq (β c) = (1 / 2) * (P.rho c * (β c * β c)) := by
    unfold ratSq; rw [← r_half_mul_eq]; ac_rfl
  rw [hterm]
  exact Rat.le_trans (r_al (Rat.le_trans h2 hhalfLe)) haddLe

private theorem primalGroupBlock_elitist {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l1Hi l1Sq gwL1Sq halfGw regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .elitist) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64IsFinite regMid = true → f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hl1 : f64IsFinite l1Hi = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Sq : f64IsFinite l1Sq = true → f64IsFinite l1Hi = true ∧ f64IsFinite l1Hi = true ∧
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq)
    (hgwSq : f64IsFinite gwL1Sq = true → f64IsFinite gwBit = true ∧ f64IsFinite l1Sq = true ∧
      f64ValRat gwBit * f64ValRat l1Sq ≤ f64ValRat gwL1Sq)
    (hhalf : f64IsFinite halfGw = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite gwL1Sq = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat gwL1Sq ≤ f64ValRat halfGw)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite halfGw = true ∧
      f64ValRat regMid + f64ValRat halfGw ≤ f64ValRat regAfter)
    (hAfterF : f64IsFinite regAfter = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regAfter := by
  obtain ⟨hMidF, hHalfF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hGwSqF, hhalfLe⟩ := hhalf hHalfF
  obtain ⟨_, hL1SqF, hgwLe⟩ := hgwSq hGwSqF
  obtain ⟨hL1F, _, hl1SqLe⟩ := hl1Sq hL1SqF
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  have hl1Le := hl1 hL1F
  have hl1NN : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg (β c)
  have hl1HiNN : 0 ≤ f64ValRat l1Hi := Rat.le_trans hl1NN hl1Le
  have hSqLe : ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) ≤ f64ValRat l1Sq := by
    have h1 := rat_sq_le_sq_of_abs_le (a := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
      (b := f64ValRat l1Hi)
      (by rw [rat_abs_eq, rat_abs_eq]; simp only [hl1NN, hl1HiNN, ↓reduceIte]; exact hl1Le)
    exact Rat.le_trans h1 hl1SqLe
  rw [hgwEq] at hgwLe; rw [f64ValRat_half] at hhalfLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight gF)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 hgwLe) hhalfNN
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind]
  have hterm : (P.gWeight gF / 2) * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) =
      (1 / 2) * (P.gWeight gF * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))) := by
    rw [← r_half_mul_eq]; ac_rfl
  rw [← Rat.add_assoc, hterm]
  exact Rat.le_trans (r_add_le hBaseLe (Rat.le_trans h2 hhalfLe)) haddLe

private theorem primalGroupBlock_sgl {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l2sqHi sqBit gwSq regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .groupSgl) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64IsFinite regMid = true → f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hl2 : f64IsFinite l2sqHi = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi)
    (hsq : f64IsFinite sqBit = true → f64IsFinite l2sqHi = true ∧ 0 ≤ f64ValRat l2sqHi ∧
      0 ≤ f64ValRat sqBit ∧ f64ValRat l2sqHi ≤ ratSq (f64ValRat sqBit))
    (hgw : f64IsFinite gwSq = true → f64IsFinite gwBit = true ∧ f64IsFinite sqBit = true ∧
      f64ValRat gwBit * f64ValRat sqBit ≤ f64ValRat gwSq)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite gwSq = true ∧
      f64ValRat regMid + f64ValRat gwSq ≤ f64ValRat regAfter)
    (hAfterF : f64IsFinite regAfter = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regAfter := by
  obtain ⟨hMidF, hGwF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hSqF, hgwLe⟩ := hgw hGwF
  obtain ⟨hL2F, _, hSqNN, hL2Sq⟩ := hsq hSqF
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  have hl2Le := hl2 hL2F
  rw [hgwEq] at hgwLe
  refine ⟨hStartF, f64ValRat sqBit, hSqNN, Rat.le_trans hl2Le hL2Sq, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind, ← Rat.add_assoc]
  exact Rat.le_trans (r_add_le hBaseLe hgwLe) haddLe

private theorem primalGroupBlock_none {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {regStart regMid : BitVec 64}
    (hNone : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (hBase : f64IsFinite regMid = true → f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hMidF : f64IsFinite regMid = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regMid := by
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen
  rcases hNone with hk | hw
  · rw [hk]; exact hBaseLe
  · cases P.gKind gF
    · exact hBaseLe
    · dsimp only; rw [hw, Rat.div_def 0 2, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]; exact hBaseLe
    · dsimp only; rw [hw, Rat.zero_mul, Rat.add_zero]; exact hBaseLe

private theorem fcmp_gt_zero_false_of_nonneg {w : BitVec 64} {v : Rat}
    (hF : f64IsFinite w = true) (hV : f64ValRat w = v) (hNN : 0 ≤ v)
    (hcf : fcmpLeaf .gt .d w 0#64 = false) : v = 0 := by
  by_cases h0 : v = 0
  · exact h0
  · exfalso
    have hpos : 0 < f64ValRat w := by
      rw [hV]; exact Rat.lt_iff_le_and_ne.mpr ⟨hNN, fun h => h0 h.symm⟩
    exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_gt_zero_iff hF).mpr hpos))

private theorem primalFit_finish {P : UnifiedProb} {β : RVec P.p} {r2_hi fit_hi : BitVec 64}
    (hr2Inv : f64IsFinite r2_hi = true →
      rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi)
    (hfitHi : f64IsFinite fit_hi = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite r2_hi = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat r2_hi ≤ f64ValRat fit_hi)
    (hfitF : f64IsFinite fit_hi = true) :
    (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi := by
  obtain ⟨_, hr2F, hmulLe⟩ := hfitHi hfitF
  have hr2Bd := hr2Inv hr2F
  rw [rangeSum_full] at hr2Bd; rw [f64ValRat_half] at hmulLe; unfold normSq
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hr2Bd
    (rat_div_nonneg (by decide) (by decide))) hmulLe

private theorem primalL1_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l1Old l1New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64IsFinite l1Old = true → rangeSum g0 j (fun c => (β c).abs) ≤ f64ValRat l1Old)
    (hadd : f64IsFinite l1New = true →
      f64IsFinite l1Old = true ∧ f64IsFinite (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
      f64ValRat l1Old + f64ValRat (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat l1New)
    (hNewF : f64IsFinite l1New = true) :
    rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ f64ValRat l1New := by
  obtain ⟨hOldF, _, haddLe⟩ := hadd hNewF
  have hp := hPrev hOldF
  rw [f64ValRat_fabs, hbjV] at haddLe; rw [rangeSum_step hg0 hj]
  exact Rat.le_trans (r_ar hp) haddLe

private theorem primalL2_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l2Old b2 l2New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64IsFinite l2Old = true → rangeSum g0 j (fun c => ratSq (β c)) ≤ f64ValRat l2Old)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat bjBit * f64ValRat bjBit ≤ f64ValRat b2)
    (hadd : f64IsFinite l2New = true → f64IsFinite l2Old = true ∧ f64IsFinite b2 = true ∧
      f64ValRat l2Old + f64ValRat b2 ≤ f64ValRat l2New)
    (hNewF : f64IsFinite l2New = true) :
    rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2New := by
  obtain ⟨hOldF, hb2F, haddLe⟩ := hadd hNewF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  have hp := hPrev hOldF; rw [hbjV] at hb2Le
  have hb2Le' : ratSq (β ⟨j, hj⟩) ≤ f64ValRat b2 := hb2Le
  rw [rangeSum_step hg0 hj]
  exact Rat.le_trans (r_add_le hp hb2Le') haddLe

private theorem primalLoop5a_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {regStart regC reg1 reg2 : BitVec 64}
    (hregC : f64IsFinite regC = true → f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum g0 j (fun c => P.penCoord c (β c)) ≤ f64ValRat regC)
    (hreg1 : f64IsFinite reg1 = true → f64IsFinite regC = true ∧
      f64ValRat regC + (P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) +
        P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩)) ≤ f64ValRat reg1)
    (hreg2 : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧
      f64ValRat reg1 + (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) ≤ f64ValRat reg2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite regStart = true ∧
    f64ValRat regStart + rangeSum g0 (j + 1) (fun c => P.penCoord c (β c)) ≤ f64ValRat reg2 := by
  obtain ⟨h1F, hle2⟩ := hreg2 h2F
  obtain ⟨hCF, hle1⟩ := hreg1 h1F
  obtain ⟨hSF, hle0⟩ := hregC hCF
  rw [rangeSum_step hg0 hj]
  have hpen : P.penCoord ⟨j, hj⟩ (β ⟨j, hj⟩) =
      P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) + P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩) +
      (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) := rfl
  rw [hpen, ← Rat.add_assoc, ← Rat.add_assoc]
  exact ⟨hSF, Rat.le_trans (r_ar (Rat.le_trans (r_ar hle0) hle1)) hle2⟩

private theorem primalLoop5_step {P : UnifiedProb} {β : RVec P.p} {g : Nat} (hg : g < P.effNg)
    {reg_hi regAfter : BitVec 64}
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi)
    (hBlk : f64IsFinite regAfter = true →
      f64IsFinite reg_hi = true ∧
      ∃ s_g : Rat, 0 ≤ s_g ∧
        rangeSum (P.g0 ⟨g, hg⟩) (P.g1 ⟨g, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
        f64ValRat reg_hi + P.blockPen ⟨g, hg⟩ β s_g ≤ f64ValRat regAfter)
    (hAF : f64IsFinite regAfter = true) :
    ∃ sβ' : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g + 1 →
        0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ' k)) ∧
      finSum (fun k : Fin P.effNg => if k.val < g + 1 then P.blockPen k β (sβ' k) else 0) ≤
        f64ValRat regAfter := by
  obtain ⟨hRegF, s_g, hs0, hsSq, hBlkLe⟩ := hBlk hAF
  obtain ⟨sβ, hsPrev, hSumPrev⟩ := hregInv hRegF
  let sβ' : Fin P.effNg → Rat := fun k => if k.val = g then s_g else sβ k
  refine ⟨sβ', fun k hk => ?_, ?_⟩
  · dsimp only [sβ']
    by_cases hkg : k.val = g
    · have hkEq : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkEq
      simp only [↓reduceIte]; exact ⟨hs0, hsSq⟩
    · simp only [hkg, ↓reduceIte]
      exact hsPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkg)
  · rw [finSum_prefix_step_congr g hg (fun k => P.blockPen k β (sβ k))
      (fun k => P.blockPen k β (sβ' k))
      (fun k hk => by
        dsimp only [sβ']
        have hne : k.val ≠ g := Nat.ne_of_lt hk
        simp only [hne, ↓reduceIte])]
    have hSelf : sβ' ⟨g, hg⟩ = s_g := by dsimp only [sβ']; simp only [↓reduceIte]
    rw [hSelf]
    exact Rat.le_trans (r_ar hSumPrev) hBlkLe

private theorem primalFinal_obj {P : UnifiedProb} {β : RVec P.p} {fit_hi reg_hi pHi : BitVec 64}
    (hFitBd : f64IsFinite fit_hi = true → (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi)
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < P.effNg →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < P.effNg then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi)
    (hpHi : f64IsFinite pHi = true → f64IsFinite fit_hi = true ∧ f64IsFinite reg_hi = true ∧
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi)
    (hpHiF : f64IsFinite pHi = true) :
    ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi := by
  obtain ⟨hfitF, hregF, haddLe⟩ := hpHi hpHiF
  have hFitLe := hFitBd hfitF
  obtain ⟨sβ, hsAll, hRegLe⟩ := hregInv hregF
  have hFull : finSum (fun k : Fin P.effNg =>
      if k.val < P.effNg then P.blockPen k β (sβ k) else 0) =
      finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
    finSum_congr fun k => by simp only [k.isLt, ↓reduceIte]
  rw [hFull] at hRegLe
  exact ⟨sβ, fun k => hsAll k k.isLt,
    by unfold UnifiedProb.unifiedObj; exact Rat.le_trans (r_add_le hFitLe hRegLe) haddLe⟩

private theorem primalCoordRho_zero_of_ne {bjBit : BitVec 64} {v rho : Rat}
    (hbF : f64IsFinite bjBit = true) (hbV : f64ValRat bjBit = v)
    (hcf : fcmpLeaf .ne .d bjBit 0#64 = false) : (rho / 2) * ratSq v = 0 := by
  have hv0 : v = 0 := by
    by_cases h0 : v = 0
    · exact h0
    · exfalso; exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_ne_zero_iff hbF).mpr (hbV ▸ h0)))
  rw [hv0]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]

private theorem primalCoordRho_zero_of_rho0 {v rho : Rat} (h : rho = 0) :
    (rho / 2) * ratSq v = 0 := by
  rw [h, Rat.div_def 0 2, Rat.zero_mul, Rat.zero_mul]

private theorem primalGroupBlock_none_of_not_el {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hgwV : f64ValRat gw = P.gWeight gF)
    (hBwOf : kd ≠ 1#32 → kd ≠ 2#32 → P.gKind gF = .bwen)
    (hNotEl : ¬(kd = 1#32 ∧ 0 < f64ValRat gw)) (hNot2 : kd ≠ 2#32) :
    P.gKind gF = .bwen ∨ P.gWeight gF = 0 := by
  by_cases h1 : kd = 1#32
  · right
    have hle : f64ValRat gw ≤ 0 := r_le_of_not_lt fun hp => hNotEl ⟨h1, hp⟩
    exact Rat.le_antisymm (hgwV ▸ hle) (P.hgWeight gF)
  · left; exact hBwOf h1 hNot2

/-! ## 3. Sliced Sub-ASTs (`c0_subexpr_slice!`) & O(1) `CscPuMem` Combinators -/

private c0_subexpr_slice! cscPuBoxInitSlice from bwen_csc_primal_upper_body at []
  cut [kRes at [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! cscPuResSub from bwen_csc_primal_upper_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private c0_subexpr_slice! cscPuResSlice from cscPuResSub at []
  cut [kFit at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! cscPuFitSub from cscPuResSub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr_slice! cscPuFitSlice from cscPuFitSub at []
  cut [kReg at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
                to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
                to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
                to_jnz, jnzT, to_group, body 0]]

private c0_subexpr! cscPuRegSub from cscPuFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, body 0]

private c0_subexpr_slice! cscPuRegSlice from cscPuRegSub at []
  cut [kInner at [to_group, body 0, to_group, body 0, to_jnz, jnzT,
                  to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr! cscPuGrpInnerSub from cscPuRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private def CscPuMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (CscProbMem probPtr ps pb ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
    BwenCertOutMem outPtr out0 ⋆ R) m

private theorem cscPuMem_prob {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 probPtr ps.toWords ⋆ R') m := by
  unfold CscPuMem CscProbMem BwenCscProbMem at hm; simp only [sep_assoc] at hm; exact ⟨_, hm⟩

private theorem cscPuMem_colPtr {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pColPtr pb.colPtrWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (BwenCscProbMem _ _)] at hm; exact ⟨_, hm⟩

private theorem cscPuMem_rowIdx {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm; exact ⟨_, hm⟩

private theorem cscPuMem_vals {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pVals pb.valsWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array (t := i32) ps.pRowIdx _), sep_lc (array64 ps.pColPtr _),
    sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_y {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pY pb.yWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
    sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_lp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pLamPos pb.lpWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
    sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_ln {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pLamNeg pb.lnWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _),
    sep_lc (array (t := i32) ps.pRowIdx _), sep_lc (array64 ps.pColPtr _),
    sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_rho {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pRho pb.rhoWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _),
    sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
    sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_lo {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pLo pb.loWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _),
    sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
    sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_hi {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 ps.pHi pb.hiWs ⋆ R') m := by
  unfold CscPuMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _),
    sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _),
    sep_lc (array (t := i32) ps.pRowIdx _), sep_lc (array64 ps.pColPtr _),
    sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscPuMem_grp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : ps.nGroups ≠ 0#64)
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    (∃ R1, (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ R1) m) ∧
    (∃ R2, (array (t := i32) ps.pGroupKind pb.gKindWs ⋆ R2) m) ∧
    (∃ R3, (array64 ps.pGroupW pb.gWws ⋆ R3) m) := by
  unfold CscPuMem CscProbMem at hm; simp only [hne, ↓reduceIte, sep_assoc] at hm
  have h1 : ∃ R1, (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ R1) m := by
    rw [sep_lc (array64 ps.pHi _), sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _),
      sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _),
      sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
      sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
    exact ⟨_, hm⟩
  have h2 : ∃ R2, (array (t := i32) ps.pGroupKind pb.gKindWs ⋆ R2) m := by
    rw [sep_lc (array (t := i32) ps.pGroupPtr _), sep_lc (array64 ps.pHi _),
      sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _),
      sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _),
      sep_lc (array (t := i32) ps.pRowIdx _), sep_lc (array64 ps.pColPtr _),
      sep_lc (BwenCscProbMem _ _)] at hm
    exact ⟨_, hm⟩
  have h3 : ∃ R3, (array64 ps.pGroupW pb.gWws ⋆ R3) m := by
    rw [sep_lc (array (t := i32) ps.pGroupKind _), sep_lc (array (t := i32) ps.pGroupPtr _),
      sep_lc (array64 ps.pHi _), sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _),
      sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _),
      sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
      sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
    exact ⟨_, hm⟩
  exact ⟨h1, h2, h3⟩

private theorem cscPuMem_beta {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 betaPtr betaWs ⋆ R') m := by
  unfold CscPuMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (CscProbMem probPtr ps pb)] at hm; exact ⟨_, hm⟩

private theorem cscPuMem_r_eq (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) :
    CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R =
    (array64 work2nPtr rWs ⋆
      (CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 aPtr aWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R)) := by
  funext m; unfold CscPuMem; simp only [sep_assoc]
  rw [sep_lc (array64 betaPtr betaWs), sep_lc (CscProbMem probPtr ps pb)]

private theorem cscPuMem_a_eq (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) :
    CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R =
    (array64 aPtr aWs ⋆
      (CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R)) := by
  funext m; unfold CscPuMem; simp only [sep_assoc]
  rw [sep_lc (array64 work2nPtr rWs), sep_lc (array64 betaPtr betaWs),
    sep_lc (CscProbMem probPtr ps pb)]

private theorem cscPuMem_out_eq (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) :
    CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R =
    (array64 outPtr out0.toWords ⋆
      (CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆
        array64 aPtr aWs ⋆ R)) := by
  funext m; unfold CscPuMem BwenCertOutMem; simp only [sep_assoc]
  rw [sep_lc (array64 aPtr aWs), sep_lc (array64 work2nPtr rWs),
    sep_lc (array64 betaPtr betaWs), sep_lc (CscProbMem probPtr ps pb)]

private theorem cscPuMem_r {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 work2nPtr rWs ⋆ R') m := by
  rw [cscPuMem_r_eq] at hm; exact ⟨_, hm⟩

private theorem cscPuMem_a {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    ∃ R', (array64 aPtr aWs ⋆ R') m := by
  rw [cscPuMem_a_eq] at hm; exact ⟨_, hm⟩

private theorem cscPuMem_split_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (cell64 (outPtr + 32#64) outS.tmp_lo ⋆ cell64 (outPtr + 40#64) outS.tmp_hi ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
                array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
         CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ R))) m := by
  unfold CscPuMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 aPtr aWs), sep_lc (array64 work2nPtr rWs),
    sep_lc (array64 betaPtr betaWs), sep_lc (CscProbMem probPtr ps pb),
    bwenCertOutMem_split_tmp] at hm
  simp only [sep_assoc] at hm ⊢
  rw [sep_lc (array64 betaPtr betaWs) (array64 work2nPtr rWs),
    sep_lc (CscProbMem probPtr ps pb) (array64 work2nPtr rWs),
    sep_lc (Shield _) (array64 work2nPtr rWs),
    sep_lc (array64 betaPtr betaWs) (array64 aPtr aWs),
    sep_lc (CscProbMem probPtr ps pb) (array64 aPtr aWs),
    sep_lc (Shield _) (array64 aPtr aWs)] at hm
  exact hm

private theorem cscPuMem_join_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
                array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
         CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ R))) m) :
    CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with tmp_lo := lo', tmp_hi := hi' } R m := by
  simp only [sep_assoc] at hm
  rw [sep_lc (array64 aPtr aWs) (Shield _),
    sep_lc (array64 work2nPtr rWs) (Shield _)] at hm
  have hm1 : (BwenCertOutMem outPtr { outS with tmp_lo := lo', tmp_hi := hi' } ⋆
      (array64 work2nPtr rWs ⋆ (array64 aPtr aWs ⋆
        (CscProbMem probPtr ps pb ⋆ (array64 betaPtr betaWs ⋆ R))))) m := by
    rw [← bwenCertOutMem_join_tmp outPtr outS lo' hi']
    simpa only [sep_assoc] using hm
  unfold CscPuMem; simp only [sep_assoc] at hm1 ⊢
  rw [sep_lc (array64 aPtr aWs) (CscProbMem probPtr ps pb),
    sep_lc (array64 work2nPtr rWs) (CscProbMem probPtr ps pb),
    sep_lc (BwenCertOutMem outPtr _) (CscProbMem probPtr ps pb),
    sep_lc (array64 aPtr aWs) (array64 betaPtr betaWs),
    sep_lc (array64 work2nPtr rWs) (array64 betaPtr betaWs),
    sep_lc (BwenCertOutMem outPtr _) (array64 betaPtr betaWs),
    sep_lc (BwenCertOutMem outPtr _) (array64 work2nPtr rWs),
    sep_lc (BwenCertOutMem outPtr _) (array64 aPtr aWs)] at hm1
  exact hm1

private theorem cscPuMem_view_r_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) := by
  rw [sep_assoc] at hm
  exact ⟨⟨_, hm⟩, ⟨_, by rw [sep_lc (array64 work2nPtr rWs)] at hm; exact hm⟩⟩

private theorem cscPuMem_view_a_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) := by
  rw [sep_assoc, sep_lc (array64 work2nPtr rWs)] at hm; exact ⟨⟨_, hm⟩, ⟨_, hm⟩⟩

private theorem wp_pu_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 16)
    (hv : ps.toWords[i]'(list_lt 16 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  let ⟨_, hP⟩ := cscPuMem_prob hm
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 16 rfl hi) hP, hk⟩

private theorem wp_pu_ld_f64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 64)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hArr : ∃ R', (array64 ptr xs ⋆ R') m)
    (ha : a.val = ptr + j * 8#64) (hj : j.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ptr j)) ▸ loadVal_array64 hj hA, hk⟩

private theorem wp_pu_ld_i64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 64)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hArr : ∃ R', (array64 ptr xs ⋆ R') m)
    (ha : a.val = ptr + j * 8#64) (hj : j.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) : wp Γ Q X (.load i64 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ptr j)) ▸ loadVal_array64 hj hA, hk⟩

private theorem wp_pu_ld64_nat {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 64)} (idx : Nat) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hArr : ∃ R', (array64 ptr xs ⋆ R') m)
    (ha : a.val = ptr + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[idx]'hi, ha ▸ loadVal_array64 hi hA, hk⟩

private theorem wp_pu_ld32_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 32)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs}
    (hArr : ∃ R', (array (t := i32) ptr xs ⋆ R') m)
    (ha : a.val = ptr + j * 4#64) (hj : j.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) : wp Γ Q X (.load i32 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx4 ptr j)) ▸ loadVal_array (by decide) hj hA, hk⟩

private theorem wp_pu_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : outS.toWords[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m := by
  rw [cscPuMem_out_eq] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) hm, hk⟩

private theorem wp_pu_st_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} (idx : Nat) (v : BitVec 64) {av : Arg Val f64} {aa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m)
    (hav : av.val = v) (haa : aa.val = work2nPtr + BitVec.ofNat 64 (8 * idx))
    (hi : idx < rWs.length)
    (hk : ∀ m', CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs (rWs.set idx v) aWs
      outS R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) av aa cont) m := by
  rw [cscPuMem_r_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 v hi hm
  refine ⟨haa ▸ h1, hk _ ?_⟩
  rw [cscPuMem_r_eq, haa, hav]; exact h2

private theorem wp_pu_st_a {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} (idx : Nat) (v : BitVec 64) {av : Arg Val f64} {aa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m)
    (hav : av.val = v) (haa : aa.val = aPtr + BitVec.ofNat 64 (8 * idx))
    (hi : idx < aWs.length)
    (hk : ∀ m', CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs (aWs.set idx v)
      outS R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) av aa cont) m := by
  rw [cscPuMem_a_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 v hi hm
  refine ⟨haa ▸ h1, hk _ ?_⟩
  rw [cscPuMem_a_eq, haa, hav]; exact h2

private theorem wp_pu_st_out_phi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} (v : BitVec 64) {av : Arg Val f64} {aa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m)
    (hav : av.val = v) (haa : aa.val = outPtr + 8#64)
    (hk : ∀ m', CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with P_hi := v } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) av aa cont) m := by
  rw [cscPuMem_out_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 (i := 1) v (list_lt 9 rfl (by decide : 1 < 9)) hm
  refine ⟨haa ▸ h1, hk _ ?_⟩
  rw [cscPuMem_out_eq, haa, hav]; exact h2

private theorem wp_pu_st_out_err {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} (v : BitVec 64) {av : Arg Val i64} {aa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m)
    (hav : av.val = v) (haa : aa.val = outPtr + 64#64)
    (hk : ∀ m', CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with errCode := v } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) av aa cont) m := by
  rw [cscPuMem_out_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 (i := 8) v (list_lt 9 rfl (by decide : 8 < 9)) hm
  refine ⟨haa ▸ h1, hk _ ?_⟩
  rw [cscPuMem_out_eq, haa, hav]; exact h2

private theorem pu_normSq_dim {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

/-! ## 4. Sliced WP Proofs: Regularizer Inner, Regularizer Outer, Fit Term, Scatter, Entry -/

private theorem csc_pu_grp_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hm4 : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hgLt : g.toNat < P.effNg)
    (hg0Eq : g0.toNat = P.g0 ⟨g.toNat, hgLt⟩)
    (hg1Eq : g1.toNat = P.g1 ⟨g.toNat, hgLt⟩)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat →
          0 ≤ sβ k ∧
          rangeSum (P.g0 k) (P.g1 k)
            (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg =>
          if k.val < g.toNat then
            P.blockPen k (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
          else 0) ≤ f64ValRat reg_hi)
    (ih5 : ∀ (xs : Tup Val [i64, f64, i64]),
      P.effNg - xs.2.2.1.toNat < P.effNg - g.toNat →
      (xs.2.2.1.toNat ≤ P.effNg ∧
        (f64IsFinite xs.2.1 = true →
          ∃ sβ : Fin P.effNg → Rat,
            (∀ k : Fin P.effNg, k.val < xs.2.2.1.toNat →
              0 ≤ sβ k ∧
              rangeSum (P.g0 k) (P.g1 k)
                (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ ratSq (sβ k)) ∧
            finSum (fun k : Fin P.effNg =>
              if k.val < xs.2.2.1.toNat then
                P.blockPen k (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
              else 0) ≤ f64ValRat xs.2.1)) →
      J5 xs m3) :
    wp Γ Q X (cscPuGrpInnerSub probPtr betaPtr (J5, ()) reg_hi g g0 g1 kd gw) m3 := by
  unfold cscPuGrpInnerSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hrhoL := hVal.hrhoL; have hC := hVal.hC
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, l1Hi, l2sqHi, ()) =>
      P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
      (f64IsFinite regC = true → f64IsFinite reg_hi = true ∧
        f64ValRat reg_hi + rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) ≤
          f64ValRat regC) ∧
      (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1Hi = true →
        rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤ f64ValRat l1Hi) ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sqHi = true →
        rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi))
    (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
    (fun J5a hJ5a => by
      fsteps_straight
      refine hJ5a (g0, reg_hi, 0#64, 0#64, ()) ⟨hg0Eq ▸ Nat.le_refl _,
        hg0Eq ▸ Nat.le_of_lt hg01,
        fun hF => by rw [hg0Eq, rangeSum_empty, Rat.add_zero]; exact ⟨hF, Rat.le_refl⟩,
        fun _ _ => by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        fun _ _ => by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩)
    (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) ⟨hj5aGe, hj5aLe, hregC, hl1C, hl2C⟩ ih5a => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hj5aLt : j5a.toNat < P.g1 gF := hg1Eq ▸ hjLt
    have hj5aP : j5a.toNat < P.p := Nat.lt_of_lt_of_le hj5aLt hg1p
    let cF : Fin P.p := ⟨j5a.toNat, hj5aP⟩
    have hgb : betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP) = betaWs.getD j5a.toNat 0#64 :=
      getElem_eq_getD betaWs 0#64 (hbetaL.symm ▸ hj5aP) rfl
    have hbjF : f64IsFinite (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = true := by
      rw [hgb]; exact hBetaFin cF
    have hbjV : f64ValRat (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = β cF := by rw [hgb]
    have hC_j := hC cF
    fsteps_straight
    refine wp_pu_ld_f64_idx j5a (cscPuMem_beta hm4) rfl (hbetaL.symm ▸ hj5aP) ?_
    let P_reg1 (reg1 : BitVec 64) : Prop :=
      f64IsFinite reg1 = true → f64IsFinite regC = true ∧
        f64ValRat regC + (P.lamPos cF * ratPosPart (β cF) +
          P.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
      (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
    · refine wp_join0_same_eb (0 < β cF → P.lamPos cF = 0)
        (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hbGt => ?_) (fun hbNotGt => ?_)
        · fsteps_straight
          refine wp_pu_ld_prob 8 ps.pLamPos hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pu_ld_f64_idx j5a (cscPuMem_lp hm4) rfl (hlpL.symm ▸ hj5aP) ?_
          fsteps_straight
          refine wp_jnz_split (fun hlpGt => ?_) (fun hlpNotGt => ?_)
          · fsteps_straight
            refine wp_pu_ld_prob 8 ps.pLamPos hm4 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_pu_ld_f64_idx j5a (cscPuMem_lp hm4) rfl (hlpL.symm ▸ hj5aP) ?_
            fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ _ fun prod hprod => ?_)
            fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ _ fun reg1 hadd1 => ?_)
            fsteps_straight
            refine hJr1 (reg1, ()) ?_
            have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'(hlpL.symm ▸ hj5aP)) = P.lamPos cF := by
              rw [getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hj5aP) rfl]; exact hC_j.2.1
            exact primalCoordL1_pos cF ((fcmpLeaf_gt_zero_iff hbjF).mp hbGt) hbjV hlpV hprod hadd1
          · fsteps_straight
            refine hJe1 fun _ => ?_
            have hglp := getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hj5aP) rfl
            exact fcmp_gt_zero_false_of_nonneg (hglp.symm ▸ hC_j.1) (hglp.symm ▸ hC_j.2.1)
              (P.hlamPos cF) hlpNotGt
        · fsteps_straight
          refine hJe1 fun hgt => False.elim <| Bool.false_ne_true <|
            hbNotGt.symm.trans ((fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt))
      dsimp only [Blocks.get]; fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
        (fun Jr1' hJr1' => ?_)
        (fun _ (reg1, ()) hreg1' => by fsteps_straight; exact hJr1 _ hreg1')
      fsteps_straight
      refine wp_jnz_split (fun hbLt => ?_) (fun hbNotLt => ?_)
      · fsteps_straight
        refine wp_pu_ld_prob 9 ps.pLamNeg hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld_f64_idx j5a (cscPuMem_ln hm4) rfl (hlnL.symm ▸ hj5aP) ?_
        fsteps_straight
        refine wp_jnz_split (fun hlnGt => ?_) (fun hlnNotGt => ?_)
        · fsteps_straight
          refine wp_pu_ld_prob 9 ps.pLamNeg hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pu_ld_f64_idx j5a (cscPuMem_ln hm4) rfl (hlnL.symm ▸ hj5aP) ?_
          fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ _ fun prod hprod => ?_)
          fsteps_straight
          refine head_wp_call rfl (hAddHi _ _ _ _ fun reg1 hadd1 => ?_)
          fsteps_straight
          refine hJr1' (reg1, ()) ?_
          have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'(hlnL.symm ▸ hj5aP)) = P.lamNeg cF := by
            rw [getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hj5aP) rfl]; exact hC_j.2.2.2.1
          exact primalCoordL1_neg cF ((fcmpLeaf_lt_zero_iff hbjF).mp hbLt) hbjV hlnV hprod hadd1
        · fsteps_straight
          refine hJr1' (regC, ()) fun hCF => ?_
          have hgln := getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hj5aP) rfl
          have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun _ =>
            fcmp_gt_zero_false_of_nonneg (hgln.symm ▸ hC_j.2.2.1)
              (hgln.symm ▸ hC_j.2.2.2.1) (P.hlamNeg cF) hlnNotGt
          rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]; exact ⟨hCF, Rat.le_refl⟩
      · fsteps_straight
        refine hJr1' (regC, ()) fun hCF => ?_
        have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun hlt => False.elim <| Bool.false_ne_true <|
          hbNotLt.symm.trans ((fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt))
        rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]; exact ⟨hCF, Rat.le_refl⟩
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true → f64IsFinite reg1 = true ∧
        f64ValRat reg1 + (P.rho cF / 2) * ratSq (β cF) ≤ f64ValRat xs.1)
      (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
    · fsteps_straight
      refine wp_pu_ld_prob 10 ps.pRho hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pu_ld_f64_idx j5a (cscPuMem_rho hm4) rfl (hrhoL.symm ▸ hj5aP) ?_
      fsteps_straight
      refine wp_jnz_split (fun hrhoGt => ?_) (fun hrhoNotGt => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hbNe => ?_) (fun hbEq0 => ?_)
        · fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ _ fun b2 hb2 => ?_)
          fsteps_straight
          refine wp_pu_ld_prob 10 ps.pRho hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pu_ld_f64_idx j5a (cscPuMem_rho hm4) rfl (hrhoL.symm ▸ hj5aP) ?_
          fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ _ fun rb2 hrb2 => ?_)
          fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ _ fun halfRb2 hhalfRb2 => ?_)
          fsteps_straight
          refine head_wp_call rfl (hAddHi _ _ _ _ fun reg2 hadd2 => ?_)
          fsteps_straight
          refine hJr2 (reg2, ()) ?_
          have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'(hrhoL.symm ▸ hj5aP)) = P.rho cF := by
            rw [getElem_eq_getD pb.rhoWs 0#64 (hrhoL.symm ▸ hj5aP) rfl]; exact hC_j.2.2.2.2.2.1
          exact primalCoordRho_pos cF hbjV hrhoV hb2 hrb2 hhalfRb2 hadd2
        · fsteps_straight
          refine hJr2 (reg1, ()) fun h1F => ?_
          rw [primalCoordRho_zero_of_ne (rho := P.rho cF) hbjF hbjV hbEq0, Rat.add_zero]
          exact ⟨h1F, Rat.le_refl⟩
      · fsteps_straight
        refine hJr2 (reg1, ()) fun h1F => ?_
        have hgrh := getElem_eq_getD pb.rhoWs 0#64 (hrhoL.symm ▸ hj5aP) rfl
        have hrho0 := fcmp_gt_zero_false_of_nonneg (hgrh.symm ▸ hC_j.2.2.2.2.1)
          (hgrh.symm ▸ hC_j.2.2.2.2.2.1) (P.hrho cF) hrhoNotGt
        rw [primalCoordRho_zero_of_rho0 (v := β cF) hrho0, Rat.add_zero]
        exact ⟨h1F, Rat.le_refl⟩
    dsimp only [Blocks.get] at *; fsteps_straight
    let P_grp (l1' l2sq' : BitVec 64) : Prop :=
      (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1' = true →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1') ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sq' = true →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq')
    refine wp_join_same_eb (ts := [f64, f64]) (fun xs => P_grp xs.1 xs.2.1)
      (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1', hl2'⟩ => ?_)
    · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
        (fun Je2 hJe2 => ?_) (fun _ hNotEl => ?_)
      · fsteps_straight
        refine wp_jnz_beq (fun hkd1 => ?_) (fun hkdNe1 => ?_)
        · fsteps_straight
          refine wp_jnz_split (fun hgwGt => ?_) (fun hgwNotGt => ?_)
          · fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ _ fun l1New hl1New => ?_)
            fsteps_straight
            refine hJc (l1New, l2sqHi, ()) ⟨fun h1 hNewF =>
              primalL1_acc_step hj5aGe hj5aP hbjV (hl1C h1) hl1New hNewF,
              fun ⟨hkd2, _⟩ => by rw [hkd1] at hkd2; cases hkd2⟩
          · fsteps_straight
            refine hJe2 fun ⟨_, hgwPos⟩ => Bool.false_ne_true <|
              hgwNotGt.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos)
        · fsteps_straight; exact hJe2 fun ⟨hkd1, _⟩ => hkdNe1 hkd1
      dsimp only [Blocks.get]; fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_grp l1Hi xs.1)
        (fun Jc' hJc' => ?_)
        (fun _ (l2sq', ()) hP => by fsteps_straight; exact hJc _ hP)
      fsteps_straight
      refine wp_jnz_beq (fun hkd2 => ?_) (fun hkdNe2 => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hgwGt => ?_) (fun hgwNotGt => ?_)
        · fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ _ fun b2 hb2 => ?_)
          fsteps_straight
          refine head_wp_call rfl (hAddHi _ _ _ _ fun l2New hl2New => ?_)
          fsteps_straight
          exact hJc' (l2New, ()) ⟨fun h => absurd h hNotEl, fun h2 hNewF =>
            primalL2_acc_step hj5aGe hj5aP hbjV (hl2C h2) hb2 hl2New hNewF⟩
        · fsteps_straight
          refine hJc' (l2sqHi, ()) ⟨fun h => absurd h hNotEl, fun ⟨_, hgwPos⟩ =>
            False.elim <| Bool.false_ne_true <|
              hgwNotGt.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos)⟩
      · fsteps_straight
        exact hJc' (l2sqHi, ()) ⟨fun h => absurd h hNotEl, fun ⟨hkd2, _⟩ => absurd hkd2 hkdNe2⟩
    dsimp only [Blocks.get]; fsteps_straight
    obtain ⟨h1, h1Le, h1Dec⟩ := bv64_measure_sub1 hj5aLt (Nat.lt_of_le_of_lt hg1p hPpLt64)
    exact ih5a (j5a + 1#64, reg2, l1', l2sq', ()) h1Dec
      ⟨h1.symm ▸ Nat.le_succ_of_le hj5aGe, h1Le,
        fun h2F => h1.symm ▸ primalLoop5a_step hj5aGe hj5aP hregC hreg1 hreg2 h2F,
        h1.symm ▸ hl1', h1.symm ▸ hl2'⟩
  · have hj5aEq : j5a.toNat = P.g1 gF := Nat.le_antisymm hj5aLe (hg1Eq ▸ hjGe1)
    rw [hj5aEq] at hregC hl1C hl2C
    have ⟨hElIff, hSglIff, hBwOf⟩ := bwen_gkind_decode_cases hkdDec
    let P_blk (regAfter : BitVec 64) : Prop :=
      f64IsFinite regAfter = true → f64IsFinite reg_hi = true ∧
        ∃ s_g : Rat, 0 ≤ s_g ∧
          rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
          f64ValRat reg_hi + P.blockPen gF β s_g ≤ f64ValRat regAfter
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
      (fun Jb hJb => ?_) (fun _ (regAfter, ()) hBlk => ?_)
    · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
        (fun Je hJe => ?_) (fun _ hNotEl => ?_)
      · fsteps_straight
        refine wp_jnz_beq (fun hkd1 => ?_) (fun hkdNe1 => ?_)
        · fsteps_straight
          refine wp_jnz_split (fun hgwGt => ?_) (fun hgwNotGt => ?_)
          · fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ _ fun l1Sq hl1Sq => ?_)
            fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ _ fun gwL1Sq hgwL1Sq => ?_)
            fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ _ fun halfGw hhalfGw => ?_)
            fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ _ fun regAfter haddA => ?_)
            fsteps_straight
            have hgwPos : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwGt
            exact hJb (regAfter, ()) (primalGroupBlock_elitist gF (hElIff.mp hkd1) hgwV
              hregC (hl1C ⟨hkd1, hgwPos⟩) hl1Sq hgwL1Sq hhalfGw haddA)
          · fsteps_straight
            refine hJe fun ⟨_, hgwPos⟩ => Bool.false_ne_true <|
              hgwNotGt.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos)
        · fsteps_straight; exact hJe fun ⟨hkd1, _⟩ => hkdNe1 hkd1
      dsimp only [Blocks.get]; fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
        (fun Jb' hJb' => ?_)
        (fun _ (regAfter, ()) hBlk' => by fsteps_straight; exact hJb _ hBlk')
      fsteps_straight
      refine wp_jnz_beq (fun hkd2 => ?_) (fun hkdNe2 => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hgwGt => ?_) (fun hgwNotGt => ?_)
        · fsteps_straight
          refine head_wp_call rfl (hSqrtHi _ _ _ _ fun sqBit hsqBit => ?_)
          fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ _ fun gwSq hgwSq => ?_)
          fsteps_straight
          refine head_wp_call rfl (hAddHi _ _ _ _ fun regAfter haddA => ?_)
          fsteps_straight
          have hgwPos : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwGt
          exact hJb' (regAfter, ()) (primalGroupBlock_sgl gF (hSglIff.mp hkd2) hgwV
            hregC (hl2C ⟨hkd2, hgwPos⟩) hsqBit hgwSq haddA)
        · fsteps_straight
          have hgw0 : P.gWeight gF = 0 :=
            fcmp_gt_zero_false_of_nonneg hgwF hgwV (P.hgWeight gF) hgwNotGt
          exact hJb' (regC, ()) (primalGroupBlock_none gF (Or.inr hgw0) hregC)
      · fsteps_straight
        exact hJb' (regC, ()) (primalGroupBlock_none gF
          (primalGroupBlock_none_of_not_el gF hgwV hBwOf hNotEl hkdNe2) hregC)
    dsimp only [Blocks.get]; fsteps_straight
    obtain ⟨hg1, hg1Le, hg1Dec⟩ := bv64_measure_sub1 hgLt hEffLt64
    exact ih5 (j5a, regAfter, g + 1#64, ()) hg1Dec
      ⟨hg1Le, fun hAF => hg1.symm ▸ primalLoop5_step hgLt hregInv hBlk hAF⟩

private theorem csc_pu_reg_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hr2Inv : f64IsFinite r2_hi = true →
      rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)) ≤
        f64ValRat r2_hi)
    (hm4 : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (cscPuRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  change wp Γ Q X (cscPuRegSlice probPtr outPtr j3 r2_hi
    (fun J5 reg_hi g g0 g1 kd gw =>
      cscPuGrpInnerSub probPtr betaPtr J5 reg_hi g g0 g1 kd gw)) m3
  unfold cscPuRegSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPp := hVal.hp; have hPng := hVal.hng; have hgL := hVal.hgL
  have hGpos := hVal.hGpos; have hGzero := hVal.hGzero
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ _ fun fit_hi hfitHi => ?_)
  have hFitBd : f64IsFinite fit_hi = true → (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi :=
    primalFit_finish hr2Inv hfitHi
  fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
  · fsteps_straight
    refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_beq (fun h0 => ?_) (fun hne => ?_)
    · fsteps_straight
      refine hJng (1#64, ()) ?_
      have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
      unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]; rfl
    · fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine hJng (ps.nGroups, ()) ?_
      have hPne : (P.ng == 0) = false :=
        beq_false_of_ne fun h => hne (BitVec.eq_of_toNat_eq (hPng.trans h))
      unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hPng
  dsimp only [Blocks.get] at *; fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, i64])
    (fun (_, reg_hi, g, ()) => g.toNat ≤ P.effNg ∧
      (f64IsFinite reg_hi = true →
        ∃ sβ : Fin P.effNg → Rat,
          (∀ k : Fin P.effNg, k.val < g.toNat →
            0 ≤ sβ k ∧
            rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
          finSum (fun k : Fin P.effNg =>
            if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤ f64ValRat reg_hi))
    (fun (_, _, g, ()) => P.effNg - g.toNat)
    (fun J5 hJ5 => by
      fsteps_straight
      refine hJ5 (j3, 0#64, 0#64, ()) ⟨Nat.zero_le _, fun _ =>
        ⟨fun _ => 0, fun _ h => False.elim (Nat.not_lt_zero _ h), ?_⟩⟩
      change finSum (fun k : Fin P.effNg =>
        if k.val < 0 then P.blockPen k β 0 else 0) ≤ f64ValRat 0#64
      rw [f64ValRat_zero, finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by
        simp only [Nat.not_lt_zero, ↓reduceIte]), finSum_zero]
      exact Rat.le_refl)
    (fun J5 (j5, reg_hi, g, ()) ⟨hgLe, hregInv⟩ ih5 => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hgLtRaw => ?_) (fun hgGeRaw => ?_)
  · have hgLt : g.toNat < P.effNg := hngEq ▸ hgLtRaw
    let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
    have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne =>
      Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (hPng.trans h))
    have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by rw [← hPng, h0]; rfl
    have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
      have hPngPos := hngPosIff hne
      have h := hgLt; unfold UnifiedProb.effNg at h
      have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPngPos)
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h; exact h
    fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
      (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0Eq => ?_)
    · fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq (fun hng0 => ?_) (fun hngNe => ?_)
      · fsteps_straight
        refine hJg0 (0#64, ()) ?_
        have hP0 := hng0Iff hng0
        have hg0Val : gF.val = 0 := by
          have h := gF.isLt; unfold UnifiedProb.effNg at h
          simp only [hP0, beq_self_eq_true, ↓reduceIte] at h
          exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
        have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hg0Val
        unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
      · have hPngPos := hngPosIff hngNe
        have ⟨hgpL, _, _⟩ := hgL hPngPos; have hgLtNg := hEffLt hngNe
        have hgIdx : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtNg
        fsteps_straight
        refine wp_pu_ld_prob 13 ps.pGroupPtr hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld32_idx g (cscPuMem_grp hngNe hm4).1 rfl hgIdx ?_
        fsteps_straight
        refine hJg0 (_, ()) ?_
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgIdx rfl]
        exact (hGpos hPngPos).1 gF.castSucc
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
      (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1Eq => ?_)
    · fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq (fun hng0 => ?_) (fun hngNe => ?_)
      · fsteps_straight
        refine wp_pu_ld_prob 1 ps.p hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine hJg1 (ps.p, ()) ?_
        have hP0 := hng0Iff hng0
        have hg0Val : gF.val = 0 := by
          have h := gF.isLt; unfold UnifiedProb.effNg at h
          simp only [hP0, beq_self_eq_true, ↓reduceIte] at h
          exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
        have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; unfold UnifiedProb.effNg
          simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true, ↓reduceIte]
        unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
      · have hPngPos := hngPosIff hngNe
        have ⟨hgpL, _, _⟩ := hgL hPngPos; have hgLtNg := hEffLt hngNe
        have hg1ToNat : (g + 1#64).toNat = g.toNat + 1 :=
          bv64_add1_lt hgLt (primal_effNg_lt64 P)
        have hg1Idx : (g + 1#64).toNat < pb.gPtrWs.length := by
          rw [hg1ToNat, hgpL]; exact Nat.add_lt_add_right hgLtNg 1
        fsteps_straight
        refine wp_pu_ld_prob 13 ps.pGroupPtr hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld32_idx (g + 1#64) (cscPuMem_grp hngNe hm4).1 rfl hg1Idx ?_
        fsteps_straight
        refine hJg1 (_, ()) ?_
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hg1Idx hg1ToNat]
        exact (hGpos hPngPos).1 gF.succ
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [i32])
      (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
      (fun Jkd hJkd => ?_) (fun _ (kd, ()) hkdDec => ?_)
    · fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq (fun hng0 => ?_) (fun hngNe => ?_)
      · fsteps_straight
        refine hJkd (0#32, ()) ?_; rw [((hGzero (hng0Iff hng0)).2.2 gF).1]; rfl
      · have hPngPos := hngPosIff hngNe
        have ⟨_, hgkL, _⟩ := hgL hPngPos; have hgLtNg := hEffLt hngNe
        have hgIdx : g.toNat < pb.gKindWs.length := hgkL.symm ▸ hgLtNg
        fsteps_straight
        refine wp_pu_ld_prob 14 ps.pGroupKind hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld32_idx g (cscPuMem_grp hngNe hm4).2.1 rfl hgIdx ?_
        fsteps_straight
        refine hJkd (_, ()) ?_
        rw [getElem_eq_getD pb.gKindWs 0#32 hgIdx rfl]
        exact ((hGpos hPngPos).2 gF).1
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
      (fun Jgw hJgw => ?_) (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
    · fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq (fun hng0 => ?_) (fun hngNe => ?_)
      · fsteps_straight
        refine hJgw (0#64, ()) ⟨f64IsFinite_zero, ?_⟩
        rw [f64ValRat_zero, ((hGzero (hng0Iff hng0)).2.2 gF).2]
      · have hPngPos := hngPosIff hngNe
        have ⟨_, _, hgwL⟩ := hgL hPngPos; have hgLtNg := hEffLt hngNe
        have hgIdx : g.toNat < pb.gWws.length := hgwL.symm ▸ hgLtNg
        fsteps_straight
        refine wp_pu_ld_prob 15 ps.pGroupW hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld_f64_idx g (cscPuMem_grp hngNe hm4).2.2 rfl hgIdx ?_
        fsteps_straight
        refine hJgw (_, ()) ?_
        rw [getElem_eq_getD pb.gWws 0#64 hgIdx rfl]
        exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩
    dsimp only [Blocks.get] at *; fsteps_straight
    exact csc_pu_grp_inner_wp hAddHi hMulHi hSqrtHi hVal hbetaL hBetaFin hm4
      hgLt hg0Eq hg1Eq hkdDec hgwF hgwV hregInv ih5
  · fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun pHi hpHi => ?_)
    fsteps_straight
    refine wp_jnz_bne (fun hExpNe => ?_) (fun _ => ?_)
    · fsteps_straight
      refine wp_pu_st_out_phi pHi hm4 rfl rfl fun m' hm' => ?_
      fsteps_straight
      have hpHiF : f64IsFinite pHi = true := (f64IsFinite_iff_expMask pHi).mpr hExpNe
      have hgEq : g.toNat = P.effNg := Nat.le_antisymm hgLe (hngEq ▸ hgGeRaw)
      rw [hgEq] at hregInv
      exact hRetTrue rWs3 aWs3 pHi m' hrL3 haL3 hm'
        ⟨hpHiF, hBetaFin, hBoxFeas, primalFinal_obj hFitBd hregInv hpHi hpHiF⟩
    · fsteps_straight
      refine wp_pu_st_out_err 3#64 hm4 rfl rfl fun m1 hm1 => ?_
      fsteps_straight
      refine wp_pu_st_out_phi ivPInfBits hm1 rfl rfl fun m2 hm2 => ?_
      fsteps_straight
      exact hRetFalse rWs3 aWs3 3#64 m2 hrL3 haL3 hm2

private theorem csc_pu_fit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 nnz : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hOutFull : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
      P.p nnz.toNat rWs3 aWs3)
    (hm4 : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (cscPuFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz) m3 := by
  change wp Γ Q X (cscPuFitSlice work2nPtr outPtr ps.n aPtr nnz
    (fun r2_hi => cscPuRegSub probPtr betaPtr outPtr j3 r2_hi)) m3
  unfold cscPuFitSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn := hVal.hn
  have hPnLt64 : P.n < 2 ^ 64 := nat_maxDim_lt64 P.hn.2
  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLeP P.hp.2) 1) (by decide)
  have hnfExact := uitofp64_exact_lt_2_53 P.n (Nat.lt_of_le_of_lt P.hn.2 (by decide))
  have hRetNonfin : ∀ (outS : BwenCertOutStruct) (mS : Mem 64),
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outS R mS →
      wp Γ Q X (.store (t := i64) (Arg.imm 3#64) (Arg.var (outPtr + 64#64))
        (.store (t := f64) (Arg.imm ivPInfBits) (Arg.var (outPtr + 8#64))
          (.ret (Arg.imm false, ())))) mS := fun outS mS hmS => by
    refine wp_pu_st_out_err 3#64 hmS rfl rfl fun m1 hm1 => ?_
    refine wp_pu_st_out_phi ivPInfBits hm1 rfl rfl fun m2 hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 outS 3#64 m2 hrL3 haL3 hm2
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ _ fun nuHi hnuHi => ?_)
  fsteps_straight
  refine head_wp_call rfl (hSubLo _ _ _ _ fun nDenLo hnDenLo => ?_)
  fsteps_straight
  refine wp_join0_same_eb True (fun J1 hJ1 => ?_) (fun _ _ => by
    fsteps_straight; exact hRetNonfin out0 m3 hm4)
  fsteps_straight
  refine wp_jnz_bne (fun hdenExp => ?_) (fun _ => by fsteps_straight; exact hJ1 trivial)
  fsteps_straight
  refine wp_jnz_split (fun hdenGt => ?_) (fun _ => by fsteps_straight; exact hJ1 trivial)
  fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ _ fun nCoeffHi hnCoeffHi => ?_)
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ _ fun nEtaNum hnEtaNum => ?_)
  fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ _ fun etaN hetaN => ?_)
  fsteps_straight
  refine head_wp_call rfl (hSubLo _ _ _ _ fun oneMcLo honeMcLo => ?_)
  fsteps_straight
  refine wp_join0_same_eb True (fun J2 hJ2 => ?_) (fun _ _ => by
    fsteps_straight; exact hRetNonfin out0 m3 hm4)
  fsteps_straight
  refine wp_jnz_bne (fun homcExp => ?_) (fun _ => by fsteps_straight; exact hJ2 trivial)
  fsteps_straight
  refine wp_jnz_split (fun homcGt => ?_) (fun _ => by fsteps_straight; exact hJ2 trivial)
  fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ _ fun inv1mcHi hinv1mcHi => ?_)
  fsteps_straight
  refine wp_join0_same_eb True (fun J3 hJ3 => ?_) (fun _ _ => by
    fsteps_straight; exact hRetNonfin out0 m3 hm4)
  fsteps_straight
  refine wp_jnz_bne (fun hinvExp => ?_) (fun _ => by fsteps_straight; exact hJ3 trivial)
  fsteps_straight
  refine wp_jnz_bne (fun hetaExp => ?_) (fun _ => by fsteps_straight; exact hJ3 trivial)
  fsteps_straight
  have hnDenF : f64IsFinite nDenLo = true := (f64IsFinite_iff_expMask nDenLo).mpr hdenExp
  have hnDenPos : 0 < f64ValRat nDenLo := (fcmpLeaf_gt_zero_iff hnDenF).mp hdenGt
  have honeMcF : f64IsFinite oneMcLo = true := (f64IsFinite_iff_expMask oneMcLo).mpr homcExp
  have honeMcPos : 0 < f64ValRat oneMcLo := (fcmpLeaf_gt_zero_iff honeMcF).mp homcGt
  have hinvF : f64IsFinite inv1mcHi = true := (f64IsFinite_iff_expMask inv1mcHi).mpr hinvExp
  have hetaNF : f64IsFinite etaN = true := (f64IsFinite_iff_expMask etaN).mpr hetaExp
  have hNormCtx : PuNormCtx P.n etaN inv1mcHi := by
    obtain ⟨_, hnuF, hnDenLe⟩ := hnDenLo hnDenF
    obtain ⟨_, _, hnuLe⟩ := hnuHi hnuF
    obtain ⟨_, _, honeMcLe⟩ := honeMcLo honeMcF
    obtain ⟨_, _, _, hinvLe⟩ := hinv1mcHi hinvF
    obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hetaN hetaNF
    obtain ⟨_, _, hnEtaLe⟩ := hnEtaNum hnEtaF
    obtain ⟨_, _, _, hnCoeffLe⟩ := hnCoeffHi (honeMcLo honeMcF).2.1
    change f64ValRat (f64OfInt (ps.n.toNat : Int)) *
      f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat nuHi at hnuLe
    rw [hPn, hnfExact.2, f64ValRat_u64] at hnuLe
    change f64ValRat nDenLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nuHi at hnDenLe
    rw [f64ValRat_one] at hnDenLe
    change f64ValRat oneMcLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nCoeffHi at honeMcLe
    rw [f64ValRat_one] at honeMcLe
    change f64ValRat 0x3FF0000000000000#64 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi at hinvLe
    rw [f64ValRat_one] at hinvLe
    change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat nEtaNum at hnEtaLe
    rw [hPn, hnfExact.2, f64ValRat_ivEta] at hnEtaLe
    have h2 : (2 : Rat) = 1 + 1 := by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
      rw [← Rat.natCast_add]
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
        (by have h := r_le_add_r (a := eta64) (Rat.le_of_lt eta64_pos)
            rwa [show eta64 + eta64 = 2 * eta64 by rw [h2, Rat.add_mul, Rat.one_mul]] at h)
        Rat.natCast_nonneg) hnEtaLe)
      (rat_div_nonneg (a := (1 : Rat)) (by decide) hnDenPos)
    rw [r_mul_one_div, r_mul_one_div] at hmul
    have hetaN' : ((P.n : Rat) * eta64) / f64ValRat nDenLo ≤ f64ValRat etaN :=
      Rat.le_trans hmul hetaNLe
    have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
      Rat.le_trans (rat_div_nonneg (by decide) honeMcPos) hinvLe
    exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuLe, hnDenLe, hnDenPos,
      hnCoeffLe, hetaN', honeMcLe, honeMcPos, hinvLe, hinvNN⟩
  refine head_wp_call
    (vs := (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
    (hDotNorm (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m3 _ X
      ⟨rWs3, aWs3, out0.tmp_lo, out0.tmp_hi, _,
      cscPuMem_split_tmp hm4, fun _ hmR => cscPuMem_view_r_a hmR,
      hrL3.trans hPn.symm, haL3.trans hPn.symm,
      Nat.lt_of_le_of_lt (hPn ▸ P.hn.2) (by decide),
      fun ok1 s1 r2Raw m4 hmDot1 hok1 => ?_⟩)
  let out1 : BwenCertOutStruct := { out0 with tmp_lo := s1, tmp_hi := r2Raw }
  have hm41 : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3
      aWs3 out1 R m4 := cscPuMem_join_tmp hmDot1
  clear hmDot1 hm4
  fsteps_straight
  cases ok1
  · refine wp_jnz_split (fun h => nomatch h) (fun _ => ?_)
    fsteps_straight; exact hRetNonfin out1 m4 hm41
  obtain ⟨_, hr2RawF, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  have hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq rVec).abs ≤
        (ratPow (1 + u64) d - 1) * normSq rVec + c_eta * eta64 := by
    obtain ⟨d, c, hd, hc, hbd⟩ := hR2Bd
    refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
    rwa [pu_normSq_dim hPn rWs3] at hbd
  have hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧
      f64IsFinite (aWs3.getD i.val 0#64) = true :=
    fun i => hBothFin ⟨i.val, hPn.symm ▸ i.isLt⟩
  refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
  fsteps_straight
  refine wp_pu_ld_out_f64 5 r2Raw hm41 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_join_group (ts := [f64])
    (fun (r2_hi, ()) mJoin =>
      (f64IsFinite r2_hi = true →
        rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi) ∧
      ∃ outJ : BwenCertOutStruct,
        CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3
          outJ R mJoin)
    (fun _ (r2_hi, ()) mJoin ⟨hr2Inv, outJ, hmJ⟩ => by
      dsimp only [Blocks.get]
      exact csc_pu_reg_wp hAddHi hMulHi hSqrtHi hVal hbetaL hrL3 haL3
        hBetaFin hBoxFeas hr2Inv hmJ
        (fun rWs aWs errC m' hr ha hm => hRetFalse rWs aWs outJ errC m' hr ha hm)
        (fun rWs aWs pHi m' hr ha hm hres => hRetTrue rWs aWs outJ pHi m' hr ha hm hres))
    (fun Jr2 hJr2 => ?_)
  fsteps_straight
  refine wp_jnz_beq (fun hnnz0Bit => ?_) (fun hnnzNe0 => ?_)
  · have hnnz0 : nnz.toNat = 0 := by rw [hnnz0Bit]; rfl
    have hResEqR : ∀ i : Fin P.n, P.res β i = rVec i := fun i =>
      (primalResRowState_zero_eq
        (by have h := primalResRowState_at_full hOutFull i; rwa [hnnz0] at h)
        (hBothFin' i).1 (hBothFin' i).2).1.symm
    fsteps_straight
    refine wp_join_same_eb (ts := [.bool])
      (fun xs => xs.1 = true → ∀ i : Fin P.n, rVec i = 0)
      (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
    · fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by
        fsteps_straight; exact hJez (false, ()) (fun h => nomatch h))
      fsteps_straight
      refine wp_while_break_state (brkTs := [.bool, i64])
        (lpTs := [i64]) (fun x => x)
        (fun (ez, _, ()) mB => mB = m4 ∧ (ez = true → ∀ i : Fin P.n, rVec i = 0))
        (fun x => x) (fun (zi, ()) => P.n - zi.toNat)
        (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ P.n ∧
          ∀ i : Fin P.n, i.val < zi.toNat → rVec i = 0)
        (fun _ _ _ ⟨hmB, hB⟩ => by
          subst hmB; dsimp only [Blocks.get]; fsteps_straight; exact hJez _ hB)
        (fun _ _ (zi, ()) mL hBrk ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
        (fun _ _ _ hLp => by
          fsteps_straight
          exact hLp (0#64, ()) m4 ⟨rfl, Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
      rcases hmL with rfl; dsimp only [Blocks.get]; fsteps_straight
      refine wp_jnz_ult (fun hziLtRaw => ?_) (fun hziGeRaw => ?_)
      · have hziLt : zi.toNat < P.n := hPn ▸ hziLtRaw
        have hziR : zi.toNat < rWs3.length := hrL3.symm ▸ hziLt
        fsteps_straight
        refine wp_pu_ld_f64_idx zi (cscPuMem_r hm41) rfl hziR ?_
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun hcf => ?_)
        · fsteps_straight; exact hBrk (false, zi, ()) mL ⟨rfl, fun h => nomatch h⟩
        · fsteps_straight
          obtain ⟨hzi1, hzi1Le, hziDec⟩ := bv64_measure_sub1 hziLt hPnLt64
          refine ihz (zi + 1#64, ()) mL hziDec ⟨rfl, hzi1Le, fun i hi => ?_⟩
          change (zi + 1#64).toNat = zi.toNat + 1 at hzi1
          rw [hzi1] at hi
          by_cases hik : i.val = zi.toNat
          · have hgr : rWs3[zi.toNat]'hziR = rWs3.getD i.val 0#64 :=
              getElem_eq_getD rWs3 0#64 hziR hik.symm
            by_cases hv0 : rVec i = 0
            · exact hv0
            · exfalso
              have h1 := (fcmpLeaf_ne_zero_iff (hBothFin' i).1).mpr hv0
              rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
          · exact hziInv i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik)
      · fsteps_straight
        have hziEq : zi.toNat = P.n := Nat.le_antisymm hziLe (hPn ▸ hziGeRaw)
        exact hBrk (true, zi, ()) mL ⟨rfl, fun _ i => hziInv i (hziEq.symm ▸ i.isLt)⟩
    dsimp only [Blocks.get]; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true →
        rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat xs.1)
      (fun Jr2z hJr2z => ?_)
      (fun _ (r2Out, ()) hr2z => by
        fsteps_straight; exact hJr2 _ m4 ⟨hr2z, out1, hm41⟩)
    fsteps_straight
    refine wp_jnz_split (fun hezT => ?_) (fun _ => ?_)
    · fsteps_straight
      exact hJr2z (0#64, ()) fun _ => primalFit_exactZero_bound (fun i => by
        rw [hResEqR i]; exact hEz hezT i)
    · fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ _ fun sumR hsumR => ?_)
      fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ _ fun r2Out hr2Out => ?_)
      fsteps_straight
      refine hJr2z (r2Out, ()) fun hr2F => ?_
      obtain ⟨_, hsumF, hmulLe⟩ := hr2Out hr2F
      obtain ⟨_, _, hsumLe⟩ := hsumR hsumF
      have hbd := pu_normSq_le hNormCtx hR2Bd' hsumLe hmulLe
      rw [rangeSum_full]
      have hEq : finSum (fun k : Fin P.n => ratSq (P.res β k)) = normSq rVec :=
        finSum_congr fun k => by rw [hResEqR k]
      rw [hEq]; exact hbd
  · fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun sumR hsumR => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun r2Base hr2Base => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun kuHi hkuHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun twoKuHi h2kuHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ _ fun denomLo hdenLo => ?_)
    fsteps_straight
    refine wp_join0_same_eb True (fun J4 hJ4 => ?_) (fun _ _ => by
      fsteps_straight; exact hRetNonfin out1 m4 hm41)
    fsteps_straight
    refine wp_jnz_bne (fun hdenExp => ?_) (fun _ => by fsteps_straight; exact hJ4 trivial)
    fsteps_straight
    refine wp_jnz_split (fun hdenGt => ?_) (fun _ => by fsteps_straight; exact hJ4 trivial)
    fsteps_straight
    refine head_wp_call rfl (hDivHi _ _ _ _ fun coeffHi hcoeffHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun etaTermHi hetaTermHi => ?_)
    fsteps_straight
    have hdenF : f64IsFinite denomLo = true := (f64IsFinite_iff_expMask denomLo).mpr hdenExp
    have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenGt
    have hnnz1ToNat : (nnz + 1#64).toNat = nnz.toNat + 1 :=
      bv64_add1_le (Nat.le_trans hnnzLeP P.hp.2) (by decide)
    have hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi := by
      obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
      obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
      obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
      have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1)
        (Nat.lt_trans hnnzMax (by decide))
      have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat
        (Nat.lt_trans (Nat.lt_of_succ_lt hnnzMax) (by decide))
      change f64ValRat denomLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat twoKuHi at hdenLe
      change f64ValRat 0x4000000000000000#64 * f64ValRat kuHi ≤ f64ValRat twoKuHi at h2kuLe
      rw [f64ValRat_one] at hdenLe; rw [f64ValRat_two] at h2kuLe
      change f64ValRat (f64OfInt ((nnz + 1#64).toNat : Int)) *
        f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat kuHi at hkuLe
      rw [hnnz1ToNat, hkfExact.2, f64ValRat_u64] at hkuLe
      intro _
      refine ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe,
        fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
      have heLe := (hetaTermHi heF).2.2
      change f64ValRat (f64OfInt (nnz.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat etaTermHi at heLe
      rw [hnnzExact.2, f64ValRat_ivEta] at heLe; exact heLe
    refine head_wp_call
      (vs := (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hDotNorm (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())
        m4 _ X ⟨aWs3, aWs3, out1.tmp_lo, out1.tmp_hi, _,
        cscPuMem_split_tmp hm41, fun _ hmR => cscPuMem_view_a_a hmR,
        haL3.trans hPn.symm, haL3.trans hPn.symm,
        Nat.lt_of_le_of_lt (hPn ▸ P.hn.2) (by decide),
        fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
    let out2 : BwenCertOutStruct := { out1 with tmp_lo := s2, tmp_hi := a2Raw }
    have hm5 : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb
        betaWs rWs3 aWs3 out2 R m5 := cscPuMem_join_tmp hmDot2
    clear hmDot2 hm41
    fsteps_straight
    cases ok2
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => ?_)
      fsteps_straight; exact hRetNonfin out2 m5 hm5
    obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
    have hA2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat a2Raw - normSq aVec).abs ≤
          (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64 := by
      obtain ⟨d, c, hd, hc, hbd⟩ := hA2Bd
      refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
      rwa [pu_normSq_dim hPn aWs3] at hbd
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_pu_ld_out_f64 5 a2Raw hm5 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun sumA hsumA => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun a2Hi ha2Hi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun rNormHi hrNormHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun aNormHi haNormHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun sqrtNHi hsqrtNHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun caNorm hcaNorm => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun snEta hsnEta => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun errNormHi herrNormHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun rErr hrErr => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun crossHi hcrossHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun err2Hi herr2Hi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun ceSum hceSum => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun r2Fin hr2Fin => ?_)
    fsteps_straight
    refine hJr2 (r2Fin, ()) m5 ⟨fun hr2FinF => ?_, out2, hm5⟩
    obtain ⟨hr2BaseF, hceF, hTotLe⟩ := hr2Fin hr2FinF
    obtain ⟨hcrossF, herr2F, hceLe⟩ := hceSum hceF
    obtain ⟨herrNormF, _, herr2Le⟩ := herr2Hi herr2F
    obtain ⟨_, hrErrF, hcrossLe⟩ := hcrossHi hcrossF
    obtain ⟨hrNormF, _, hrErrLe⟩ := hrErr hrErrF
    obtain ⟨hcaF, hsnF, herrNormLe⟩ := herrNormHi herrNormF
    obtain ⟨hcoeffF, haNormF, hcaLe⟩ := hcaNorm hcaF
    obtain ⟨hsqrtNF, hetaTermF, hsnLe⟩ := hsnEta hsnF
    obtain ⟨_, _, hrNorm0, hrNormSq⟩ := hrNormHi hrNormF
    obtain ⟨ha2HiF, _, haNorm0, haNormSq⟩ := haNormHi haNormF
    obtain ⟨_, _, hsqrtN0, hsqrtNSq⟩ := hsqrtNHi hsqrtNF
    obtain ⟨_, hsumRF, hr2BaseMul⟩ := hr2Base hr2BaseF
    obtain ⟨_, _, hsumRLe⟩ := hsumR hsumRF
    obtain ⟨_, hsumAF, ha2HiMul⟩ := ha2Hi ha2HiF
    obtain ⟨_, _, hsumALe⟩ := hsumA hsumAF
    have hr2BaseBd := pu_normSq_le hNormCtx hR2Bd' hsumRLe hr2BaseMul
    have ha2HiBd := pu_normSq_le hNormCtx hA2Bd' hsumALe ha2HiMul
    have hnnzPos : 1 ≤ nnz.toNat :=
      Nat.pos_of_ne_zero fun h => hnnzNe0 (BitVec.eq_of_toNat_eq h)
    have hRowAll : ∀ i : Fin P.n,
        0 ≤ aVec i ∧ 0 ≤ f64ValRat coeffHi ∧ 0 ≤ f64ValRat etaTermHi ∧
        (P.res β i).abs ≤ (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) :=
      fun i => primalResRowState_rump_vec_err hnnzPos hnnzMax
        (primalResRowState_at_full hOutFull i) hCoeffs
        (hBothFin' i).1 (hBothFin' i).2 hcoeffF hetaTermF
    have h0i : Fin P.n := ⟨0, P.hn.1⟩
    have hc0 := (hRowAll h0i).2.1
    have ht0 := (hRowAll h0i).2.2.1
    have hsqrtNSq' : (P.n : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
      change f64ValRat (f64OfInt (ps.n.toNat : Int)) ≤ _ at hsqrtNSq
      rwa [hPn, hnfExact.2] at hsqrtNSq
    have hcross2 : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ f64ValRat crossHi := by
      change f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤ f64ValRat crossHi at hcrossLe
      rw [f64ValRat_two] at hcrossLe
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrErrLe (by decide)) hcrossLe
    exact primalFit_vec_bound hr2BaseBd ha2HiBd hc0 ht0
      (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
      hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq'
      (Rat.le_trans (r_add_le hcaLe hsnLe) herrNormLe)
      hcross2 herr2Le (Rat.le_trans (r_al hceLe) hTotLe)

private theorem csc_pu_res_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs0 aWs0 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hInitAll : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) 0 0 rWs0 aWs0)
    (hm0 : CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs0 aWs0 out0 R m0)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (cscPuResSub probPtr betaPtr work2nPtr outPtr ps.n ps.p aPtr) m0 := by
  change wp Γ Q X (cscPuResSlice probPtr betaPtr work2nPtr ps.p aPtr
    (fun j3 nnz => cscPuFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz)) m0
  unfold cscPuResSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPp := hVal.hp; have hMn := hVal.hMn; have hMp := hVal.hMp
  have hMv := hVal.hMval; have hcolL := hVal.hcolL; have hrowL := hVal.hrowL
  have hvalL := hVal.hvalL; have hColEq := hVal.hColEq; have hRowValEq := hVal.hRowValEq
  have hX := hVal.hX; have hnnzLe := hVal.hnnzLe
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hNnzLt64 : M.nnz < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hnnzLe (nat_mul_maxDim_lt64 P.hn.2 P.hp.2)
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j, nnz, ()) ml =>
      j.toNat ≤ P.p ∧ nnz.toNat ≤ j.toNat ∧
      ∃ rW aW : List (BitVec 64),
        PrimalResOuterInv P β j.toNat nnz.toNat rW aW ∧
        CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rW aW out0 R ml)
    (fun (j, _, ()) => P.p - j.toNat)
    (fun J3 hJ3 => by
      fsteps_straight
      exact hJ3 (0#64, 0#64, ()) m0 ⟨Nat.zero_le _, Nat.le_refl _, rWs0, aWs0, hInitAll, hm0⟩)
    (fun J3 (j, nnz, ()) ml ⟨hjLe, hnnzLeJ, rW, aW, hOut, hml⟩ ih3 => ?_)
  clear hm0
  fsteps_straight
  refine wp_jnz_ult (fun hjLtRaw => ?_) (fun hjGeRaw => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ hjLtRaw
    have hj1 := bv64_add1_lt hjLt hPpLt64
    have hnnz1 := bv64_add1_lt (Nat.lt_of_le_of_lt hnnzLeJ hjLt) hPpLt64
    let jM : Fin M.p := ⟨j.toNat, hMp.symm ▸ hjLt⟩
    have hjBeta : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
    have hgb : betaWs[j.toNat]'hjBeta = betaWs.getD j.toNat 0#64 :=
      getElem_eq_getD betaWs 0#64 hjBeta rfl
    have hbjF : f64IsFinite (betaWs[j.toNat]'hjBeta) = true := by
      rw [hgb]; exact hBetaFin ⟨j.toNat, hjLt⟩
    have hbjV : f64ValRat (betaWs[j.toNat]'hjBeta) = β ⟨j.toNat, hjLt⟩ := by rw [hgb]
    fsteps_straight
    refine wp_pu_ld_f64_idx j (cscPuMem_beta hml) rfl hjBeta ?_
    fsteps_straight
    refine wp_join_group (ts := [i64])
      (fun (nnz', ()) mAfter =>
        nnz'.toNat ≤ j.toNat + 1 ∧
        ∃ rW' aW' : List (BitVec 64),
          PrimalResOuterInv P β (j.toNat + 1) nnz'.toNat rW' aW' ∧
          CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rW' aW' out0 R mAfter)
      (fun _ (nnz', ()) mAfter ⟨hnnz', rW', aW', hOut', hmAfter⟩ => by
        dsimp only [Blocks.get]; fsteps_straight
        have hdec : P.p - (j + 1#64).toNat < P.p - j.toNat := by
          rw [hj1]; exact Nat.sub_succ_lt_self P.p j.toNat hjLt
        exact ih3 (j + 1#64, nnz', ()) mAfter hdec
          ⟨hj1.symm ▸ hjLt, hj1.symm ▸ hnnz', rW', aW', hj1.symm ▸ hOut', hmAfter⟩)
      (fun Jif hJif => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hcf => ?_)
    · -- `bj != 0.0`: sparse scatter over `k ∈ [c0, c1)`
      have hjCol0 : j.toNat < pb.colPtrWs.length := hcolL.symm ▸ Nat.lt_succ_of_lt hjLt
      have hjCol1 : (j + 1#64).toNat < pb.colPtrWs.length := by
        rw [hj1, hcolL]; exact Nat.add_lt_add_right hjLt 1
      have hc0Eq : (pb.colPtrWs[j.toNat]'hjCol0).toNat = M.colPtr jM.castSucc := by
        rw [getElem_eq_getD pb.colPtrWs 0#64 hjCol0 rfl]; exact hColEq jM.castSucc
      have hc1Eq : (pb.colPtrWs[(j + 1#64).toNat]'hjCol1).toNat = M.colPtr jM.succ := by
        rw [getElem_eq_getD pb.colPtrWs 0#64 hjCol1 hj1]; exact hColEq jM.succ
      have hc0Le1 : M.colPtr jM.castSucc ≤ M.colPtr jM.succ := hMv.ptrMono jM
      have hc1LeN : M.colPtr jM.succ ≤ M.nnz := csc_colPtr_le_nnz hMv jM.succ
      fsteps_straight
      refine wp_pu_ld_prob 4 ps.pColPtr hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pu_ld_i64_idx j (cscPuMem_colPtr hml) rfl hjCol0 ?_
      fsteps_straight
      refine wp_pu_ld_prob 4 ps.pColPtr hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pu_ld_i64_idx (j + 1#64) (cscPuMem_colPtr hml) rfl hjCol1 ?_
      fsteps_straight
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) mk =>
          M.colPtr jM.castSucc ≤ k.toNat ∧ k.toNat ≤ M.colPtr jM.succ ∧
          ∃ rWk aWk : List (BitVec 64),
            CscScatterRowInv M P β j.toNat nnz.toNat (M.colPtr jM.castSucc) k.toNat rWk aWk ∧
            CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWk aWk out0 R mk)
        (fun (k, ()) => M.colPtr jM.succ - k.toNat)
        (fun Jk hJk => by
          fsteps_straight
          exact hJk (_, ()) ml ⟨hc0Eq ▸ Nat.le_refl _, hc0Eq ▸ hc0Le1,
            rW, aW, hc0Eq ▸ cscScatterRowInv_init hOut, hml⟩)
        (fun Jk (k, ()) mk ⟨hkGe, hkLe, rWk, aWk, hSc, hmk⟩ ihk => ?_)
      have hrWkL : rWk.length = P.n := hSc.1
      have haWkL : aWk.length = P.n := hSc.2.1
      fsteps_straight
      refine wp_jnz_ult (fun hkLtRaw => ?_) (fun hkGeRaw => ?_)
      · have hkLt : k.toNat < M.colPtr jM.succ := hc1Eq ▸ hkLtRaw
        have hkNNZ : k.toNat < M.nnz := Nat.lt_of_lt_of_le hkLt hc1LeN
        let kf : Fin M.nnz := ⟨k.toNat, hkNNZ⟩
        have hkRow : k.toNat < pb.rowIdxWs.length := hrowL.symm ▸ hkNNZ
        have hkVal : k.toNat < pb.valsWs.length := hvalL.symm ▸ hkNNZ
        have hrkEq : (pb.rowIdxWs[k.toNat]'hkRow).toNat = M.rowIdx kf := by
          rw [getElem_eq_getD pb.rowIdxWs 0#32 hkRow rfl]; exact (hRowValEq kf).1
        have hrkN : (pb.rowIdxWs[k.toNat]'hkRow).toNat < P.n := hrkEq.symm ▸ hMn ▸ hMv.rowLt kf
        have hrkR : (pb.rowIdxWs[k.toNat]'hkRow).toNat < rWk.length := hrWkL.symm ▸ hrkN
        have hrkA : (pb.rowIdxWs[k.toNat]'hkRow).toNat < aWk.length := haWkL.symm ▸ hrkN
        have hvkEq : pb.valsWs[k.toNat]'hkVal = M.valsBits kf := by
          rw [getElem_eq_getD pb.valsWs 0#64 hkVal rfl]; exact (hRowValEq kf).2
        have hk1 := bv64_add1_lt hkNNZ hNnzLt64
        have hrowExt : (BitVec.setWidth 64 (pb.rowIdxWs[k.toNat]'hkRow)).toNat =
            (pb.rowIdxWs[k.toNat]'hkRow).toNat := setWidth64_toNat_32 _
        fsteps_straight
        refine wp_pu_ld_prob 5 ps.pRowIdx hmk rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld32_idx k (cscPuMem_rowIdx hmk) rfl hkRow ?_
        fsteps_straight
        refine wp_pu_ld_prob 6 ps.pVals hmk rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pu_ld_f64_idx k (cscPuMem_vals hmk) rfl hkVal ?_
        fsteps_straight
        rename_i hpk; revert r hpk; intro pk hpk
        refine wp_pu_ld64_nat (pb.rowIdxWs[k.toNat]'hkRow).toNat
          (cscPuMem_r hmk) (addr_mul8 work2nPtr _ _ hrowExt) hrkR ?_
        fsteps_straight
        rename_i hrNew; revert r hrNew; intro rNew hrNew
        refine wp_pu_st_r (pb.rowIdxWs[k.toNat]'hkRow).toNat rNew hmk rfl
          (addr_mul8 work2nPtr _ _ hrowExt) hrkR fun m1 hm1 => ?_
        fsteps_straight
        refine wp_pu_ld64_nat (pb.rowIdxWs[k.toNat]'hkRow).toNat
          (cscPuMem_a hm1) (addr_mul8 aPtr _ _ hrowExt) hrkA ?_
        fsteps_straight
        rename_i haNew; revert r haNew; intro aNew haNew
        refine wp_pu_st_a (pb.rowIdxWs[k.toNat]'hkRow).toNat aNew hm1 rfl
          (addr_mul8 aPtr _ _ hrowExt) hrkA fun m2 hm2 => ?_
        fsteps_straight
        rw [hvkEq] at hpk
        rw [getElem_eq_getD rWk 0#64 hrkR hrkEq] at hrNew
        rw [getElem_eq_getD aWk 0#64 hrkA hrkEq] at haNew
        have hnext := cscScatterRowInv_step hMn hMp hMv hX hjLt hkGe hkLt hSc
          hbjV hkNNZ hpk hrNew haNew
        have hdec : M.colPtr jM.succ - (k + 1#64).toNat < M.colPtr jM.succ - k.toNat := by
          rw [hk1]; exact Nat.sub_succ_lt_self _ _ hkLt
        refine ihk (k + 1#64, ()) m2 hdec
          ⟨hk1.symm ▸ Nat.le_succ_of_le hkGe, hk1.symm ▸ hkLt,
            rWk.set (pb.rowIdxWs[k.toNat]'hkRow).toNat rNew,
            aWk.set (pb.rowIdxWs[k.toNat]'hkRow).toNat aNew, ?_, hm2⟩
        rw [hrkEq, hk1]; exact hnext
      · fsteps_straight
        have hkEq : k.toNat = M.colPtr jM.succ := Nat.le_antisymm hkLe (hc1Eq ▸ hkGeRaw)
        rw [hkEq] at hSc
        exact hJif (nnz + 1#64, ()) mk
          ⟨hnnz1.symm ▸ Nat.add_le_add_right hnnzLeJ 1, rWk, aWk,
            hnnz1.symm ▸ cscScatterRowInv_finish hMn hMp hMv hX hjLt hnnzLeJ hSc, hmk⟩
    · -- `bj == 0.0`
      fsteps_straight
      have hbj0 : β ⟨j.toNat, hjLt⟩ = 0 := by
        by_cases h0 : β ⟨j.toNat, hjLt⟩ = 0
        · exact h0
        · exfalso
          have hne := (fcmpLeaf_ne_zero_iff hbjF).mpr (hbjV.symm ▸ h0)
          exact Bool.false_ne_true (hcf.symm.trans hne)
      exact hJif (nnz, ()) ml
        ⟨Nat.le_succ_of_le hnnzLeJ, rW, aW, primalResOuterInv_step_zero hjLt hOut hbj0, hml⟩
  · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeRaw)
    rw [hjEq] at hOut
    exact csc_pu_fit_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal hbetaL
      hBetaFin hBoxFeas hOut hml hRetFalse hRetTrue

public theorem bwen_csc_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec) :
    ∀ xs m Q X, bwenCscPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_csc_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, betaWs, w2nWs, out0, R, hm, hVal, hbetaL, hw2nL, hQ⟩
  change wp Γ Q X (cscPuBoxInitSlice probPtr betaPtr work2nPtr outPtr
    (fun n p aPtr => cscPuResSub probPtr betaPtr work2nPtr outPtr n p aPtr)) mem
  unfold cscPuBoxInitSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn := hVal.hn; have hPp := hVal.hp; have hyL := hVal.hyL
  have hloL := hVal.hloL; have hhiL := hVal.hhiL; have hY := hVal.hY; have hC := hVal.hC
  have hPnLt64 : P.n < 2 ^ 64 := nat_maxDim_lt64 P.hn.2
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hnLe2n : P.n ≤ w2nWs.length := hw2nL.symm ▸ Nat.le_mul_of_pos_left P.n (by decide)
  let rWs0 := w2nWs.take P.n
  let aWs0 := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le hnLe2n
  have haWs0L : aWs0.length = P.n := by
    rw [List.length_drop, hw2nL, Nat.two_mul, Nat.add_sub_cancel]
  have hmSplit0 : CscPuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    unfold CscPuMem
    have hsp := array64_split_at work2nPtr w2nWs P.n hnLe2n
    rw [(addr_mul8 work2nPtr ps.n P.n hPn).symm, show (8 : BitVec 64) = 8#64 from rfl] at hsp
    rw [hsp] at hm
    simpa only [sep_assoc] using hm
  clear hm
  fsteps_straight
  refine wp_pu_ld_prob 0 ps.n hmSplit0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_pu_ld_prob 1 ps.p hmSplit0 rfl (by decide) rfl ?_
  fsteps_straight
  generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmSplit0 ⊢
  have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
    (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
  have hmSplit := hmSplit0; clear hmSplit0
  have hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m' := by
    intro rWs aWs outS errC m' hrL haL hm'
    refine hQ false (rWs ++ aWs) { outS with P_hi := ivPInfBits, errCode := errC } m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_ (fun h => nomatch h)
    unfold CscPuMem at hm'
    rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
    simpa only [sep_assoc] using hm'
  have hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧ (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas β ∧ ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
          P.unifiedObj β sβ ≤ f64ValRat pHi) →
      Q (true, ()) m' := by
    intro rWs aWs outS pHi m' hrL haL hm' hres
    refine hQ true (rWs ++ aWs) { outS with P_hi := pHi } m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_ (fun _ => hres)
    unfold CscPuMem at hm'
    rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
    simpa only [sep_assoc] using hm'
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ P.p ∧
      ∀ c : Fin P.p, c.val < j.toNat →
        f64IsFinite (betaWs.getD c.val 0#64) = true ∧
        loSat (P.lo c) (β c) ∧ hiSat (P.hi c) (β c))
    (fun (j, ()) => P.p - j.toNat)
    (fun Jb hJb => by
      fsteps_straight
      exact hJb (0#64, ()) ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
    (fun Jb (j, ()) ⟨hjLe, hfeas⟩ ihB => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hjLtRaw => ?_) (fun hjGeRaw => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ hjLtRaw
    have hjBeta : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
    have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
    have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
    fsteps_straight
    refine wp_pu_ld_f64_idx j (cscPuMem_beta hmSplit) rfl hjBeta ?_
    fsteps_straight
    refine wp_join0_same_eb True (fun Je hJe => ?_) (fun _ _ => by
      fsteps_straight
      refine wp_pu_st_out_err 2#64 hmSplit rfl rfl fun m1 hm1 => ?_
      fsteps_straight
      refine wp_pu_st_out_phi ivPInfBits hm1 rfl rfl fun m2 hm2 => ?_
      fsteps_straight; exact hRetFalse rWs0 aWs0 out0 2#64 m2 hrWs0L haWs0L hm2)
    fsteps_straight
    refine wp_jnz_bne (fun hExpNe => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine wp_pu_ld_prob 11 ps.pLo hmSplit rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pu_ld_f64_idx j (cscPuMem_lo hmSplit) rfl hjLo ?_
    fsteps_straight
    refine wp_jnz_split (fun hLoLe => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine wp_pu_ld_prob 12 ps.pHi hmSplit rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pu_ld_f64_idx j (cscPuMem_hi hmSplit) rfl hjHi ?_
    fsteps_straight
    refine wp_jnz_split (fun hHiLe => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    obtain ⟨hj1, hj1Le, hjDec⟩ := bv64_measure_sub1 hjLt hPpLt64
    refine ihB (j + 1#64, ()) hjDec ⟨hj1Le, fun c hc => ?_⟩
    change (j + 1#64).toNat = j.toNat + 1 at hj1; rw [hj1] at hc
    by_cases hcj : c.val = j.toNat
    · have hcEq : c = ⟨j.toNat, hjLt⟩ := Fin.ext hcj; subst hcEq
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hglo := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hghi := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      have hbf : f64IsFinite (betaWs.getD j.toNat 0#64) = true := by
        rw [← hgb]; exact (f64IsFinite_iff_expMask _).mpr hExpNe
      have hlo : loSat (P.lo ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
        loSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1 hbf (by rw [← hglo, ← hgb]; exact hLoLe)
      have hhi : hiSat (P.hi ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
        hiSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2 hbf (by rw [← hghi, ← hgb]; exact hHiLe)
      exact ⟨hbf, hlo, hhi⟩
    · exact hfeas c (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) hcj)
  · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeRaw)
    have hBoxFeas : P.BoxFeas β := fun c => (hfeas c (hjEq.symm ▸ c.isLt)).2
    have hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true :=
      fun c => (hfeas c (hjEq.symm ▸ c.isLt)).1
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) ml => i.toNat ≤ P.n ∧
        ∃ rWs aWs : List (BitVec 64),
          rWs.length = P.n ∧ aWs.length = P.n ∧
          CscPuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml ∧
          ∀ k : Fin P.n, k.val < i.toNat →
            rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
            aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
      (fun (i, ()) => P.n - i.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 (0#64, ()) mem ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmSplit,
          fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
      (fun J2 (i, ()) ml ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩ ih2 => ?_)
    clear hmSplit
    fsteps_straight
    refine wp_jnz_ult (fun hiLtRaw => ?_) (fun hiGeRaw => ?_)
    · have hiLt : i.toNat < P.n := hPn ▸ hiLtRaw
      have hiY : i.toNat < pb.yWs.length := hyL.symm ▸ hiLt
      have hiR : i.toNat < rWs.length := hrL.symm ▸ hiLt
      have hiA : i.toNat < aWs.length := haL.symm ▸ hiLt
      fsteps_straight
      refine wp_pu_ld_prob 7 ps.pY hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pu_ld_f64_idx i (cscPuMem_y hml) rfl hiY ?_
      fsteps_straight
      refine wp_pu_st_r i.toNat (pb.yWs[i.toNat]'hiY) hml rfl (bv64_addr_idx8 work2nPtr i) hiR
        fun m1 hm1 => ?_
      fsteps_straight
      refine wp_pu_st_a i.toNat ((pb.yWs[i.toNat]'hiY) &&& ivAbsMask) hm1 rfl
        (bv64_addr_idx8 aPtr i) hiA fun m2 hm2 => ?_
      fsteps_straight
      obtain ⟨hi1, hi1Le, hiDec⟩ := bv64_measure_sub1 hiLt hPnLt64
      refine ih2 (i + 1#64, ()) m2 hiDec ⟨hi1Le,
        rWs.set i.toNat (pb.yWs[i.toNat]'hiY),
        aWs.set i.toNat ((pb.yWs[i.toNat]'hiY) &&& ivAbsMask),
        by rw [List.length_set, hrL], by rw [List.length_set, haL], hm2, fun k hk => ?_⟩
      change (i + 1#64).toNat = i.toNat + 1 at hi1; rw [hi1] at hk
      by_cases hki : k.val = i.toNat
      · rw [hki, getD_set_self rWs i.toNat _ 0#64 hiR,
          getD_set_self aWs i.toNat _ 0#64 hiA, getElem_eq_getD pb.yWs 0#64 hiY rfl]
        exact ⟨rfl, rfl⟩
      · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki, getD_set_ne aWs i.toNat k.val _ 0#64 hki]
        exact hinit k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
    · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeRaw)
      have hInitAll : PrimalResOuterInv P β 0 0 rWs aWs :=
        primalResOuterInv_of_init hrL haL (fun k => (hY k).2)
          (fun k => hinit k (hiEq.symm ▸ k.isLt))
      exact csc_pu_res_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal
        hbetaL hBetaFin hBoxFeas hInitAll hml hRetFalse hRetTrue

#assert_std3 bwen_csc_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.PrimalUpper
