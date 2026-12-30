/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PoolHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.PrimalPoolHelpers`: Pool Insert WP & Sparse Primal Framing/Math

Provides:
1. Compact separation-logic splits of `BwenPwqStateMem` (`pwqStMem_split_pool`,
   `pwqStMem_split_spu`), column slicing (`pwq_array64_col_split`), and `PwqCertRo` lifting.
2. Pure `PwqSpuInv` invariant and algebraic step lemmas for `pwq1_sparse_primal_upper`.
3. Complete FrameCalc V2 WP proof `pwq1_pool_insert_wp` (`<= std3`, zero `grind`/`omega`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPoolHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bool_eq_of_bv32_toNat_eq
  bv_sub1_toNat fcmpLeaf_eq_zero_iff list_set_getD_eq row_take_getD row_take_len)
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers (array64_adj_rows_split_eq
  array64_row_rejoin array64_row_split_eq pool_shift_step_post pool_write_post_decode)

/-! ## 1. Shared Pure Helpers & `BwenPwqStateMem` Framing Splits -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

public section

theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
theorem bv_inc (x : BitVec 64) {b B : Nat} (hlt : x.toNat < b) (hb : b ≤ B)
    (hB : decide (B < 2 ^ 64) = true) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt (Nat.lt_of_le_of_lt hb (of_decide_eq_true hB)))
theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1)
theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr (Rat.neg_le_neg h2))
theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem pwq_array64_cons_off (p a b : BitVec 64) (x : BitVec 64) (xs : List (BitVec 64))
    (hab : a + 8#64 = b) :
    array64 (p + a) (x :: xs) = (cell64 (p + a) x ⋆ array64 (p + b) xs) := by
  change (cell64 (p + a) x ⋆ array64 (p + a + 8#64) xs) = _
  rw [BitVec.add_assoc, hab]

theorem pwq_array64_chunk_off (p a b : BitVec 64) (xs ys : List (BitVec 64))
    (hab : a + BitVec.ofNat 64 (8 * xs.length) = b) :
    array64 (p + a) (xs ++ ys) = (array64 (p + a) xs ⋆ array64 (p + b) ys) := by
  rw [array64_append, BitVec.add_assoc, hab]

theorem pwq_certRo_lift {P : Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hro : PwqCertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) ∧
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) := by
  rw [sep_iff] at hm; rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨⟨Rl, hRl⟩, hC, ⟨Rw, hRw⟩⟩ := hro m2 h2
  refine ⟨⟨P ⋆ Rl, by have hm' := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRl⟩; fperm hm'⟩,
    fun hcd => ?_,
    ⟨P ⋆ Rw, by have hm' := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRw⟩; fperm hm'⟩⟩
  obtain ⟨Rc, hRc⟩ := hC hcd
  exact ⟨P ⋆ Rc, by have hm' := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRc⟩; fperm hm'⟩

theorem pwq_array64_col_split {base : BitVec 64} {xs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hnM : n ≤ pwq1MaxDim) (hpM : p ≤ pwq1MaxP) :
    array64 base xs =
      (array64 (base + jBV * nBV * 8#64) ((xs.drop (jBV.toNat * n)).take n) ⋆
        (array64 base (xs.take (jBV.toNat * n)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)))
           (xs.drop (jBV.toNat * n + n)))) := by
  have h1 : jBV.toNat * n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hj)
  have h2 : jBV.toNat * n + n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p,
      show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right n hj
  have hprod : jBV.toNat * n < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_lt_of_le hj hpM)) hnM) (by decide)
  have hlt1 : 8 * (jBV.toNat * n) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hprod (by decide)) (by decide)
  have hlt2 : 8 * n < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnM) (by decide)
  have hlt3 : 8 * (jBV.toNat * n + n) < 2 ^ 64 := by
    rw [Nat.mul_add]; exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hprod (by decide)) hlt2) (by decide)
  have haddr : base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = base + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (Nat.lt_trans hprod (by decide)),
      show 8 % 2 ^ 64 = 8 from rfl, Nat.mul_comm (jBV.toNat * n) 8, Nat.mod_eq_of_lt hlt1]
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) + BitVec.ofNat 64 (8 * n) =
        base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (Nat.lt_trans hlt2 (by decide)), ← Nat.mul_add,
      Nat.mod_eq_of_lt hlt3]
  rw [array64_split_at base xs (jBV.toNat * n) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xs.drop (jBV.toNat * n)) n (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, haddr2, haddr]
  ac_rfl

theorem pwq_col_take_len {xs : List (BitVec 64)} {n p j : Nat}
    (hlen : xs.length = n * p) (hj : j < p) : ((xs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h2 : j * n + n ≤ p * n :=
    (Nat.succ_mul j n).symm ▸ Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' h2)

theorem pwq_col_take_getD {xs : List (BitVec 64)} {j n i : Nat} (hi : i < n) :
    ((xs.drop (j * n)).take n).getD i 0#64 = xs.getD (j * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

/-- Compact 3-cell split of `BwenPwqStateMem` for `pwq1_pool_insert`. -/
@[expose] def pwqStPoolShield (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi,
      st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi] ⋆
    array64 (stPtr + 72#64) [st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pClG, st.pMpMax, st.pMpCnt,
      st.pCjBuf, st.pDhpBuf, st.pTmpBeta, st.pEffHi,
      st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
    array64 (stPtr + 232#64) [st.sp, st.curPos, st.leavesChecked,
      st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo, st.curDualFit, st.curCtHi])

theorem pwqStMem_split_pool (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    BwenPwqStateMem stPtr st =
      (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
        cell64 (stPtr + 224#64) st.poolLen ⋆ pwqStPoolShield stPtr st) := by
  unfold BwenPwqStateMem BwenPwqStateStruct.toWords BwenPwqOutStruct.toWords pwqStPoolShield Shield
  simp only [List.cons_append, List.nil_append]
  let w0 : List (BitVec 64) := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi,
      st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let w2 : List (BitVec 64) := [st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pClG, st.pMpMax, st.pMpCnt,
      st.pCjBuf, st.pDhpBuf, st.pTmpBeta, st.pEffHi,
      st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride]
  let w4 : List (BitVec 64) := [st.sp, st.curPos, st.leavesChecked,
      st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo, st.curDualFit, st.curCtHi]
  change array64 stPtr (w0 ++ (st.pPoolPHi :: st.pPoolBeta :: (w2 ++ (st.poolLen :: w4)))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * w0.length) = 56#64 from rfl,
    pwq_array64_cons_off stPtr 56#64 64#64 _ _ rfl,
    pwq_array64_cons_off stPtr 64#64 72#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 72#64 224#64 w2 _ rfl,
    pwq_array64_cons_off stPtr 224#64 232#64 _ _ rfl]
  sep_perm!

theorem pwqStMem_join_pool (stPtr : BitVec 64) (st : BwenPwqStateStruct) (newLen : BitVec 64) :
    (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
      cell64 (stPtr + 224#64) newLen ⋆ pwqStPoolShield stPtr st) =
    BwenPwqStateMem stPtr { st with poolLen := newLen } :=
  (pwqStMem_split_pool stPtr { st with poolLen := newLen }).symm

/-- Compact 8-cell split of `BwenPwqStateMem` for `pwq1_sparse_primal_upper`. -/
@[expose] def pwqSpuStShield (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo] ⋆
    cell64 (stPtr + 24#64) st.cert.gap_hi ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta] ⋆
    array64 (stPtr + 80#64) [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
      st.pClG, st.pMpMax, st.pMpCnt, st.pCjBuf, st.pDhpBuf] ⋆
    cell64 (stPtr + 160#64) st.pEffHi ⋆
    array64 (stPtr + 184#64) [st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride,
      st.poolLen, st.sp] ⋆
    cell64 (stPtr + 248#64) st.leavesChecked ⋆
    array64 (stPtr + 264#64) [st.nCoeffHi, st.etaN, st.minDLo, st.curDualFit, st.curCtHi])

theorem pwqStMem_split_spu (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    BwenPwqStateMem stPtr st =
      (cell64 (stPtr + 16#64) st.cert.P_hi ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
        cell64 (stPtr + 72#64) st.pWork2n ⋆ cell64 (stPtr + 152#64) st.pTmpBeta ⋆
        cell64 (stPtr + 168#64) st.flags ⋆ cell64 (stPtr + 176#64) st.cardK ⋆
        cell64 (stPtr + 240#64) st.curPos ⋆ cell64 (stPtr + 256#64) st.deltaMin ⋆
        pwqSpuStShield stPtr st) := by
  unfold BwenPwqStateMem BwenPwqStateStruct.toWords BwenPwqOutStruct.toWords pwqSpuStShield Shield
  simp only [List.cons_append, List.nil_append]
  let a0 := [st.cert.certified, st.cert.D_lo]
  let a1 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta]
  let a2 := [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
    st.pClG, st.pMpMax, st.pMpCnt, st.pCjBuf, st.pDhpBuf]
  let a3 := [st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride, st.poolLen, st.sp]
  let a4 := [st.nCoeffHi, st.etaN, st.minDLo, st.curDualFit, st.curCtHi]
  change array64 stPtr (a0 ++ st.cert.P_hi :: st.cert.gap_hi :: st.cert.err_code ::
    (a1 ++ st.pWork2n :: (a2 ++ st.pTmpBeta :: st.pEffHi :: st.flags :: st.cardK ::
    (a3 ++ st.curPos :: st.leavesChecked :: st.deltaMin :: a4)))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 16#64 from rfl,
    pwq_array64_cons_off stPtr 16#64 24#64 _ _ rfl,
    pwq_array64_cons_off stPtr 24#64 32#64 _ _ rfl,
    pwq_array64_cons_off stPtr 32#64 40#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 40#64 72#64 a1 _ rfl,
    pwq_array64_cons_off stPtr 72#64 80#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 80#64 152#64 a2 _ rfl,
    pwq_array64_cons_off stPtr 152#64 160#64 _ _ rfl,
    pwq_array64_cons_off stPtr 160#64 168#64 _ _ rfl,
    pwq_array64_cons_off stPtr 168#64 176#64 _ _ rfl,
    pwq_array64_cons_off stPtr 176#64 184#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 184#64 240#64 a3 _ rfl,
    pwq_array64_cons_off stPtr 240#64 248#64 _ _ rfl,
    pwq_array64_cons_off stPtr 248#64 256#64 _ _ rfl,
    pwq_array64_cons_off stPtr 256#64 264#64 _ _ rfl]
  sep_perm!

theorem pwqStMem_join_spu (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (pHi errC curP : BitVec 64) :
    (cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
      cell64 (stPtr + 72#64) st.pWork2n ⋆ cell64 (stPtr + 152#64) st.pTmpBeta ⋆
      cell64 (stPtr + 168#64) st.flags ⋆ cell64 (stPtr + 176#64) st.cardK ⋆
      cell64 (stPtr + 240#64) curP ⋆ cell64 (stPtr + 256#64) st.deltaMin ⋆
      pwqSpuStShield stPtr st) =
    BwenPwqStateMem stPtr
      { st with cert := { st.cert with P_hi := pHi, err_code := errC }, curPos := curP } :=
  (pwqStMem_split_spu stPtr
    { st with cert := { st.cert with P_hi := pHi, err_code := errC }, curPos := curP }).symm

/-! ## 2. Pure `PwqSpuInv` Invariant & Algebraic Step Lemmas for `pwq1_sparse_primal_upper` -/

/-- Main outer-loop (`r = 0..k`) invariant for `pwq1_sparse_primal_upper`. -/
@[expose] def PwqSpuInv (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (flags : BitVec 64) (dmin : Rat) (certWs : List (BitVec 64))
    (pos0 r : Nat) (rLoWs rHiWs tmpB : List (BitVec 64)) (penHi : BitVec 64) : Prop :=
  rLoWs.length = P.n ∧ rHiWs.length = P.n ∧ tmpB.length = P.p ∧
  f64IsFinite penHi = true ∧
  (∀ j : Fin P.p, f64IsFinite (tmpB.getD j.val 0#64) = true) ∧
  (∀ t : Nat, t < r → (certWs.getD (pos0 + 2 * t) 0#64).toNat < P.p) ∧
  (∀ t₁ t₂ : Nat, t₁ < t₂ → t₂ < r →
    (certWs.getD (pos0 + 2 * t₁) 0#64).toNat < (certWs.getD (pos0 + 2 * t₂) 0#64).toNat) ∧
  (∀ j : Fin P.p, f64ValRat (tmpB.getD j.val 0#64) ≠ 0 →
    ∃ t : Nat, t < r ∧ (certWs.getD (pos0 + 2 * t) 0#64).toNat = j.val) ∧
  (∀ t : Nat, t < r →
    f64ValRat (tmpB.getD (certWs.getD (pos0 + 2 * t) 0#64).toNat 0#64) ≠ 0) ∧
  let β : RVec P.p := fun j => f64ValRat (tmpB.getD j.val 0#64)
  supportCount β = r ∧ P.BoxFeas β ∧
  (pwq1HasMinEff flags = true → MinEffectFeas dmin β) ∧
  (pwq1HasCompDist flags = true → PwqCompDisjointFeasNat compId β) ∧
  (∀ i : Fin P.n,
    f64IsFinite (rLoWs.getD i.val 0#64) = true ∧ f64IsFinite (rHiWs.getD i.val 0#64) = true ∧
    f64ValRat (rLoWs.getD i.val 0#64) ≤ P.res β i ∧ P.res β i ≤ f64ValRat (rHiWs.getD i.val 0#64)) ∧
  finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) ≤ f64ValRat penHi

theorem pwqSpuInv_init {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb}
    {ch : PwqChannels P.n} {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {flags : BitVec 64} {dmin : Rat} {certWs rLoWs rHiWs tmpB : List (BitVec 64)} {pos0 : Nat}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hrlL : rLoWs.length = P.n) (hrhL : rHiWs.length = P.n) (htbL : tmpB.length = P.p)
    (hRow : ∀ i : Fin P.n,
      rLoWs.getD i.val 0#64 = pb.yWs.getD i.val 0#64 ∧
      rHiWs.getD i.val 0#64 = pb.yWs.getD i.val 0#64)
    (hZero : ∀ j : Fin P.p, tmpB.getD j.val 0#64 = 0#64) :
    PwqSpuInv P lam0 compId flags dmin certWs pos0 0 rLoWs rHiWs tmpB 0#64 := by
  have hβ0 : ∀ j : Fin P.p, f64ValRat (tmpB.getD j.val 0#64) = 0 := fun j => by
    rw [hZero j, f64ValRat_zero]
  refine ⟨hrlL, hrhL, htbL, f64IsFinite_zero, fun j => by rw [hZero j]; exact f64IsFinite_zero,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun j h => absurd (hβ0 j) h, fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold supportCount
    rw [finCount_congr (g := fun _ => false) (fun j => by simp only [hβ0 j, ↓reduceIte])]
    exact finCount_false
  · intro j; dsimp only; rw [hβ0 j]; exact hVal.hzero j
  · intro _ j; exact Or.inl (hβ0 j)
  · intro _ j₁ _ _ _; dsimp only; exact Or.inl (hβ0 j₁)
  · intro i
    have hres0 : P.res (fun j => f64ValRat (tmpB.getD j.val 0#64)) i = P.y i := by
      unfold UnifiedProb.res vecSub UnifiedProb.matVec
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by dsimp only; rw [hβ0 j, Rat.mul_zero]),
        finSum_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    rw [(hRow i).1, (hRow i).2, hres0]
    exact ⟨(hVal.hyFin i).1, (hVal.hyFin i).1,
      by rw [(hVal.hyFin i).2]; exact Rat.le_refl, by rw [(hVal.hyFin i).2]; exact Rat.le_refl⟩
  · rw [f64ValRat_zero, finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
      simp only [hβ0 j, unifiedL0_penCoord_zero P j, ↓reduceIte, Rat.add_zero]), finSum_zero]
    exact Rat.le_refl

theorem pwq_res_update_single (P : UnifiedProb) (β : RVec P.p) (idx : Fin P.p) (v : Rat)
    (hz : β idx = 0) (i : Fin P.n) :
    P.res (fun j => if j = idx then v else β j) i = P.res β i - P.X i idx * v := by
  unfold UnifiedProb.res vecSub UnifiedProb.matVec
  have hmv : finSum (fun j : Fin P.p => P.X i j * (if j = idx then v else β j)) =
      finSum (fun j : Fin P.p => P.X i j * β j) + P.X i idx * v := by
    rw [← finSum_ite_eq idx (P.X i idx * v), ← finSum_add]
    refine finSum_congr fun j => ?_
    by_cases h : j = idx
    · subst h; simp [hz, Rat.mul_zero, Rat.zero_add]
    · simp [h, Rat.add_zero]
  rw [hmv, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]

theorem pwq_pen_update_single (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p)
    (idx : Fin P.p) (v : Rat) (hz : β idx = 0) (hnz : v ≠ 0) :
    finSum (fun j : Fin P.p =>
      let b := if j = idx then v else β j
      P.penCoord j b + if b = 0 then 0 else lam0 j) =
    finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) +
      (lam0 idx + P.penCoord idx v) := by
  rw [← finSum_ite_eq idx (lam0 idx + P.penCoord idx v), ← finSum_add]
  refine finSum_congr fun j => ?_
  by_cases h : j = idx
  · subst h; simp [hz, hnz, unifiedL0_penCoord_zero P j, Rat.zero_add, Rat.add_comm]
  · simp [h, Rat.add_zero]

theorem pwq_supportCount_set_nz {p : Nat} (β : RVec p) (idx : Fin p) (v : Rat)
    (hz : β idx = 0) (hnz : v ≠ 0) :
    supportCount (fun j => if j = idx then v else β j) = supportCount β + 1 := by
  unfold supportCount
  rw [finCount_congr (g := fun j => if j = idx then true else if β j = 0 then false else true)
    (fun j => by by_cases h : j = idx <;> simp [h, hnz])]
  have hu := finCount_update (fun j => if β j = 0 then false else true) idx true
  have hf : (if β idx = 0 then false else true) = false := by simp [hz]
  simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu
  exact hu

theorem pwq_penCoord_hi_of_ops {P : UnifiedProb} {idx : Fin P.p}
    {valBV linBV quadBV lqBV l0BV addBV penOld penNew : BitVec 64}
    {lam0Val : Rat}
    (hValF : f64IsFinite valBV = true) (hPenNewF : f64IsFinite penNew = true)
    (hLin : f64IsFinite linBV = true →
      P.lamPos idx * ratPosPart (f64ValRat valBV) +
      P.lamNeg idx * ratNegPart (f64ValRat valBV) ≤ f64ValRat linBV)
    (hQuad : f64IsFinite quadBV = true →
      (P.rho idx / 2) * ratSq (f64ValRat valBV) ≤ f64ValRat quadBV)
    (hlq : f64IsFinite lqBV = true →
      f64IsFinite linBV = true ∧ f64IsFinite quadBV = true ∧
      f64ValRat linBV + f64ValRat quadBV ≤ f64ValRat lqBV)
    (hadd : f64IsFinite addBV = true →
      f64IsFinite l0BV = true ∧ f64IsFinite lqBV = true ∧
      lam0Val + f64ValRat lqBV ≤ f64ValRat addBV)
    (hpen : f64IsFinite penNew = true →
      f64IsFinite penOld = true ∧ f64IsFinite addBV = true ∧
      f64ValRat penOld + f64ValRat addBV ≤ f64ValRat penNew) :
    f64ValRat penOld + (lam0Val + P.penCoord idx (f64ValRat valBV)) ≤ f64ValRat penNew := by
  have _ := hValF
  obtain ⟨_, haddF, hpenLe⟩ := hpen hPenNewF
  obtain ⟨_, hlqF, haddLe⟩ := hadd haddF
  obtain ⟨hlinF, hquadF, hlqLe⟩ := hlq hlqF
  have h1 := r_add_le (hLin hlinF) (hQuad hquadF)
  have h2 : lam0Val + P.penCoord idx (f64ValRat valBV) ≤ f64ValRat addBV :=
    Rat.le_trans (Rat.add_le_add_left.mpr (Rat.le_trans h1 hlqLe)) haddLe
  exact Rat.le_trans (Rat.add_le_add_left.mpr h2) hpenLe

theorem pwq_iv_max_finite_both {fl fh m : BitVec 64}
    (hflNe : fl ≠ ivNInfBits) (hfhNe : fh ≠ ivNInfBits)
    (hmF : f64IsFinite m = true)
    (hcases : (m = fl ∧ fcmpLeaf .gt .d fl fh = true) ∨ (m = fh ∧ fcmpLeaf .gt .d fl fh = false))
    (hflNotNan : isFloatNaN .d fl = false) (hfhNotNan : isFloatNaN .d fh = false) :
    f64IsFinite fl = true ∧ f64IsFinite fh = true ∧
    max (f64ValRat fl) (f64ValRat fh) ≤ f64ValRat m := by
  have hFinOfNotInf : ∀ x : BitVec 64, isFloatNaN .d x = false → x ≠ ivNInfBits →
      x ≠ ivPInfBits → f64IsFinite x = true := fun x hnn hni hpi => by
    rw [f64IsFinite_iff_isFinite]
    cases hu : unpackFloat .d x with
    | notANumber => unfold isFloatNaN at hnn; rw [hu] at hnn; cases hnn
    | zero _ | finite _ _ _ _ => rfl
    | infinity s =>
      cases s with
      | positive =>
        have h := (fcmpLeaf_eq_pinf_iff x).mp (by unfold fcmpLeaf; rw [hu]; decide)
        exact absurd h hpi
      | negative =>
        have h := (fcmpLeaf_eq_ninf_iff x).mp (by unfold fcmpLeaf; rw [hu]; decide)
        exact absurd h hni
  rcases hcases with ⟨hmEq, hgt⟩ | ⟨hmEq, hngt⟩
  · subst hmEq
    have hfhNeP : fh ≠ ivPInfBits := by
      intro hpi; rw [hpi] at hgt
      have hff := (f64IsFinite_iff_isFinite m).symm.trans hmF
      unfold fcmpLeaf at hgt
      cases hu : unpackFloat .d m <;> rw [hu] at hff hgt <;> cases hff <;> cases hgt
    have hfhF := hFinOfNotInf fh hfhNotNan hfhNe hfhNeP
    have hlt := (fcmpLeaf_eq_rat_gt hmF hfhF).mp hgt
    refine ⟨hmF, hfhF, ?_⟩
    change (if f64ValRat m ≤ f64ValRat fh then f64ValRat fh else f64ValRat m) ≤ f64ValRat m
    rw [ite_eq_right (Rat.not_le.mpr hlt)]; exact Rat.le_refl
  · subst hmEq
    have hflNeP : fl ≠ ivPInfBits := by
      intro hpi; rw [hpi] at hngt
      have hff := (f64IsFinite_iff_isFinite m).symm.trans hmF
      unfold fcmpLeaf at hngt
      cases hu : unpackFloat .d m <;> rw [hu] at hff hngt <;> cases hff <;> cases hngt
    have hflF := hFinOfNotInf fl hflNotNan hflNe hflNeP
    have hle : f64ValRat fl ≤ f64ValRat m := Rat.not_lt.mp fun hgt => by
      rw [(fcmpLeaf_eq_rat_gt hflF hmF).mpr hgt] at hngt; cases hngt
    refine ⟨hflF, hmF, ?_⟩
    change (if f64ValRat fl ≤ f64ValRat m then f64ValRat m else f64ValRat fl) ≤ f64ValRat m
    rw [ite_eq_left hle]; exact Rat.le_refl

theorem pwq_loSat_of_fcmp_le {loB valB : BitVec 64} {loO : Option Rat}
    (hdec : decodeLoBound loB = some loO) (hvf : f64IsFinite valB = true)
    (hle : fcmpLeaf .le .d loB valB = true) : loSat loO (f64ValRat valB) := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite loB = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hf hvf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; rw [← hdec]; trivial
    · cases hdec

theorem pwq_hiSat_of_fcmp_le {hiB valB : BitVec 64} {hiO : Option Rat}
    (hdec : decodeHiBound hiB = some hiO) (hvf : f64IsFinite valB = true)
    (hle : fcmpLeaf .le .d valB hiB = true) : hiSat hiO (f64ValRat valB) := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiB = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hvf hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; rw [← hdec]; trivial
    · cases hdec

end

/-! ## 3. `pwq1_pool_insert_wp` -/

private theorem pool_adj_rearr {A B C1 C2 C3 C4 Cfull D E : Mem 64 → Prop}
    (h : Cfull = (C1 ⋆ C2 ⋆ (C3 ⋆ C4))) :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ (C3 ⋆ C4 ⋆ D ⋆ E)) = (A ⋆ B ⋆ Cfull ⋆ D ⋆ E) := by
  rw [h]; ac_rfl

private c0_subexpr! pwqPoolShiftSub from pwq1_pool_insert_body at
  [to_jnz 2, jnzF, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

private c0_subexpr! pwqPoolWriteSub from pwqPoolShiftSub at
  [to_group 1, body 0, to_group 1, body 0]

private abbrev pwqPoolStCells (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
    cell64 (stPtr + 224#64) st.poolLen ⋆ pwqStPoolShield stPtr st

private theorem pwq_pool_write_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV posBV : BitVec 64}
    {st0 : BwenPwqStateStruct} {pHiWs pBetaWs pHiCur pBetaCur candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mCur : Mem 64}
    (_hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ pwq1MaxP)
    (_hM1 : 1 ≤ mBV.toNat) (hMM : mBV.toNat ≤ pwq1MaxM)
    (_hlenLeM : st0.poolLen.toNat ≤ mBV.toNat)
    (hHiL : pHiCur.length = mBV.toNat) (hBetaL : pBetaCur.length = mBV.toNat * pBV.toNat)
    (hcandLen : candWs.length = pBV.toNat)
    (hPoolFin : PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs)
    (hpHiFin : f64IsFinite pHiBit = true)
    (hcandFin : ∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true)
    (hnlLe : newLenBV.toNat ≤ mBV.toNat)
    (hpiLt : posInitBV.toNat < newLenBV.toNat)
    (hpiLeOld : posInitBV.toNat ≤ st0.poolLen.toNat)
    (hTailOld : ∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < st0.poolLen.toNat)
    (hposLe : posBV.toNat ≤ posInitBV.toNat)
    (hLeft : ∀ k : Nat, k < posBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin pBV.toNat, pBetaCur.getD (k * pBV.toNat + j.val) 0#64 =
        pBetaWs.getD (k * pBV.toNat + j.val) 0#64)
    (hMid : ∀ k : Nat, posBV.toNat < k → k ≤ posInitBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
      ∀ j : Fin pBV.toNat, pBetaCur.getD (k * pBV.toNat + j.val) 0#64 =
        pBetaWs.getD ((k - 1) * pBV.toNat + j.val) 0#64)
    (hRight : ∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin pBV.toNat, pBetaCur.getD (k * pBV.toNat + j.val) 0#64 =
        pBetaWs.getD (k * pBV.toNat + j.val) 0#64)
    (hPrevLt : posBV.toNat > 0 → f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) < f64ValRat pHiBit)
    (hmCur :
      (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiCur ⋆
        array64 st0.pPoolBeta pBetaCur ⋆ array64 betaPtr candWs ⋆ R) mCur)
    (hCont : ∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat; let M := mBV.toNat; let len0 := st0.poolLen.toNat
      let pool0 := decodePool p pHiWs pBetaWs len0
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      let st' : BwenPwqStateStruct := { st0 with poolLen := newLenBV }
      let pool' := decodePool p pHiWs' pBetaWs' newLenBV.toNat
      pHiWs'.length = M → pBetaWs'.length = M * p → pos ≤ posInitBV.toNat →
      PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
      (pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
      (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
        f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
      (∀ i : Nat, i < newLenBV.toNat →
        pool'.entries.getD i (defaultTopMEntry p) =
          if i < pos then pool0.entries.getD i (defaultTopMEntry p)
          else if i = pos then cand
          else if i ≤ posInitBV.toNat then pool0.entries.getD (i - 1) (defaultTopMEntry p)
          else pool0.entries.getD i (defaultTopMEntry p)) →
      (BwenPwqStateMem stPtr st' ⋆ array64 st0.pPoolPHi pHiWs' ⋆
        array64 st0.pPoolBeta pBetaWs' ⋆ array64 betaPtr candWs ⋆ R) m' →
      Q (newLenBV, ()) m') :
    wp Γ Q X (pwqPoolWriteSub stPtr betaPtr pHiBit pBV newLenBV posBV) mCur := by
  let p := pBV.toNat; let M := mBV.toNat
  have hposM : posBV.toNat < M := Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
  let rowDst := (pBetaCur.drop (posBV.toNat * p)).take p
  have hRowLen : rowDst.length = p := row_take_len hBetaL hposM
  have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta) hBetaL hposM rfl hMM hpM
  have hmRow :
      (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiCur ⋆
        array64 (st0.pPoolBeta + posBV * pBV * 8#64) rowDst ⋆ array64 betaPtr candWs ⋆
        (array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) ⋆
         array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (pBetaCur.drop (posBV.toNat * p + p)) ⋆ R)) mCur := by
    dsimp only [rowDst]; rw [hRowSplit] at hmCur; fperm hmCur
  clear hmCur; unfold pwqPoolWriteSub
  sym =>
    fsteps_nogrp
    ftactic =>
      let pHiFinList := pHiCur.set posBV.toNat pHiBit
      have hHiFinLen : pHiFinList.length = M := by
        simp only [pHiFinList, List.length_set]; exact hHiL
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) mJ =>
          ∃ rowCur : List (BitVec 64),
            (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiFinList ⋆
              array64 (st0.pPoolBeta + posBV * pBV * 8#64) rowCur ⋆ array64 betaPtr candWs ⋆
              (array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) ⋆
               array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
                 (pBetaCur.drop (posBV.toNat * p + p)) ⋆ R)) mJ ∧
            rowCur.length = p ∧ jBV.toNat ≤ p ∧
            ∀ k : Nat, k < jBV.toNat → rowCur.getD k 0#64 = candWs.getD k 0#64)
        (fun (jBV, ()) _ => p - jBV.toNat)
        (fun _ _ => by sym => fsteps; tactic =>
          exact ⟨rowDst, by dsimp only [pHiFinList]; framecalc, hRowLen, Nat.zero_le _,
            fun _ h => by simp at h⟩)
        (fun _ (jBV, ()) mJ ⟨rowCur, hmJ, hrcL, hjLe, hrcEq⟩ _ => ?_)
      sym =>
        fsteps_nogrp
        · tactic =>
            have hjLt : jBV.toNat < p := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            rw [bv_inc jBV hjLt hpM rfl]; exact n_sub_lt hjLt
        · tactic =>
            have hjLt : jBV.toNat < p := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            have hj1 := bv_inc jBV hjLt hpM rfl
            have hjCand : jBV.toNat < candWs.length := hcandLen ▸ hjLt
            have hjRc : jBV.toNat < rowCur.length := hrcL ▸ hjLt
            refine ⟨rowCur.set jBV.toNat (candWs[jBV.toNat]'hjCand),
              by framecalc, by simp [hrcL], hj1.symm ▸ hjLt, fun k hk => ?_⟩
            rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ hjRc]
            by_cases hkj : k = jBV.toNat
            · subst hkj; simp only [↓reduceIte]; exact getElem_eq_getD candWs 0#64 hjCand rfl
            · simp only [hkj, ↓reduceIte]; exact hrcEq k (n_lt_succ_ne hk hkj)
        · tactic =>
            have hjEq : jBV.toNat = p := Nat.le_antisymm hjLe
              (by first | assumption | exact Nat.le_of_not_lt (by assumption))
            obtain ⟨hFinalBLen, hFinalBGet, hRejoin⟩ :=
              array64_row_rejoin (base := st0.pPoolBeta) hBetaL hrcL hposM rfl hMM hpM
            let pBetaFinal := pBetaCur.take (posBV.toNat * p) ++
              rowCur ++ pBetaCur.drop (posBV.toNat * p + p)
            obtain ⟨hFinNew, hEntries⟩ := pool_write_post_decode hHiL hPoolFin hpHiFin
              hcandFin hnlLe hpiLt hpiLeOld hposLe hTailOld hLeft hMid hRight
              (fun k hk => hrcEq k (hjEq.symm ▸ hk)) hFinalBGet
            refine hCont posBV.toNat pHiFinList pBetaFinal _
              hHiFinLen hFinalBLen hposLe hFinNew hPrevLt
              (fun k hk1 hk2 => (hMid (k + 1) (Nat.lt_succ_of_le hk1) hk2).2.1) hEntries ?_
            dsimp only [pBetaFinal]
            rw [← pwqStMem_join_pool stPtr st0 newLenBV, ← hRejoin]; framecalc

private theorem pwq_pool_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV : BitVec 64}
    {st0 : BwenPwqStateStruct} {pHiWs pBetaWs candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ pwq1MaxP)
    (hM1 : 1 ≤ mBV.toNat) (hMM : mBV.toNat ≤ pwq1MaxM)
    (hlenLeM : st0.poolLen.toNat ≤ mBV.toNat)
    (hpHiLen : pHiWs.length = mBV.toNat) (hpBetaLen : pBetaWs.length = mBV.toNat * pBV.toNat)
    (hcandLen : candWs.length = pBV.toNat)
    (hPoolFin : PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs)
    (hpHiFin : f64IsFinite pHiBit = true)
    (hcandFin : ∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true)
    (hnlLe : newLenBV.toNat ≤ mBV.toNat)
    (hpiLt : posInitBV.toNat < newLenBV.toNat)
    (hpiLeOld : posInitBV.toNat ≤ st0.poolLen.toNat)
    (hTailOld : ∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < st0.poolLen.toNat)
    (hmExp :
      (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiWs ⋆
        array64 st0.pPoolBeta pBetaWs ⋆ array64 betaPtr candWs ⋆ R) mem)
    (hCont : ∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat; let M := mBV.toNat; let len0 := st0.poolLen.toNat
      let pool0 := decodePool p pHiWs pBetaWs len0
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      let st' : BwenPwqStateStruct := { st0 with poolLen := newLenBV }
      let pool' := decodePool p pHiWs' pBetaWs' newLenBV.toNat
      pHiWs'.length = M → pBetaWs'.length = M * p → pos ≤ posInitBV.toNat →
      PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
      (pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
      (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
        f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
      (∀ i : Nat, i < newLenBV.toNat →
        pool'.entries.getD i (defaultTopMEntry p) =
          if i < pos then pool0.entries.getD i (defaultTopMEntry p)
          else if i = pos then cand
          else if i ≤ posInitBV.toNat then pool0.entries.getD (i - 1) (defaultTopMEntry p)
          else pool0.entries.getD i (defaultTopMEntry p)) →
      (BwenPwqStateMem stPtr st' ⋆ array64 st0.pPoolPHi pHiWs' ⋆
        array64 st0.pPoolBeta pBetaWs' ⋆ array64 betaPtr candWs ⋆ R) m' →
      Q (newLenBV, ()) m') :
    wp Γ Q X (pwqPoolShiftSub stPtr betaPtr pHiBit pBV newLenBV posInitBV) mem := by
  let p := pBV.toNat; let M := mBV.toNat
  unfold pwqPoolShiftSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (posBV, ()) mCur =>
          ∃ (pHiCur pBetaCur : List (BitVec 64)),
            (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiCur ⋆
              array64 st0.pPoolBeta pBetaCur ⋆ array64 betaPtr candWs ⋆ R) mCur ∧
            pHiCur.length = M ∧ pBetaCur.length = M * p ∧ posBV.toNat ≤ posInitBV.toNat ∧
            (∀ k : Nat, k < posBV.toNat →
              pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
              ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 =
                pBetaWs.getD (k * p + j.val) 0#64) ∧
            (∀ k : Nat, posBV.toNat < k → k ≤ posInitBV.toNat →
              pHiCur.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
              f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
              ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 =
                pBetaWs.getD ((k - 1) * p + j.val) 0#64) ∧
            (∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat →
              pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
              ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 =
                pBetaWs.getD (k * p + j.val) 0#64))
        (fun (posBV, ()) _ => posBV.toNat)
        (fun _ _ => by sym => fsteps; tactic =>
          exact ⟨pHiWs, pBetaWs, hmExp, hpHiLen, hpBetaLen, Nat.le_refl _,
            fun _ _ => ⟨rfl, fun _ => rfl⟩,
            fun _ h1 h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _),
            fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩)
        (fun _ (posBV, ()) mCur ⟨pHiCur, pBetaCur, hmCur, hHiL, hBetaL, hposLe,
          hLeft, hMid, hRight⟩ _ => ?_)
      sym =>
        fstep
        ftactic =>
          have hExitShift :
              (posBV.toNat > 0 →
                f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) < f64ValRat pHiBit) →
              J () mCur := fun hPrevLt =>
            hJ () mCur (pwq_pool_write_wp hp1 hpM hM1 hMM hlenLeM hHiL hBetaL hcandLen hPoolFin
              hpHiFin hcandFin hnlLe hpiLt hpiLeOld hTailOld hposLe hLeft hMid hRight
              hPrevLt hmCur hCont)
          clear hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpos0 : 0 < posBV.toNat := by
                  first | assumption | exact bv_pos_of_ne0 (by assumption)
                have hposM : posBV.toNat < M :=
                  Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
                have hpm1 : (posBV - 1).toNat = posBV.toNat - 1 := bv_sub1_toNat hpos0
                have hpm1Pos : posBV.toNat - 1 < posBV.toNat := n_sub1_lt hpos0
                have hpm1M : posBV.toNat - 1 < M := Nat.lt_trans hpm1Pos hposM
                have hpm1Hi : posBV.toNat - 1 < pHiCur.length := hHiL ▸ hpm1M
                have hpm1Old : posBV.toNat - 1 < st0.poolLen.toNat :=
                  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpm1Pos hposLe) hpiLeOld
                have hPrevEq : pHiCur[posBV.toNat - 1]'hpm1Hi =
                    pHiWs.getD (posBV.toNat - 1) 0#64 := by
                  rw [getElem_eq_getD pHiCur 0#64 hpm1Hi rfl]
                  exact (hLeft (posBV.toNat - 1) hpm1Pos).1
                have hPrevFin : f64IsFinite (pHiCur[posBV.toNat - 1]'hpm1Hi) = true := by
                  rw [hPrevEq]; exact (hPoolFin (posBV.toNat - 1) hpm1Old).1
                have hLeRat : f64ValRat pHiBit ≤
                    f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) := by
                  rw [← hPrevEq]; exact (fcmpLeaf_eq_rat_le hpHiFin hPrevFin).mp (by assumption)
                let pHiNext := pHiCur.set posBV.toNat (pHiCur[posBV.toNat - 1]'hpm1Hi)
                have hHiNextL : pHiNext.length = M := by
                  simp only [pHiNext, List.length_set]; exact hHiL
                have hAdj := array64_adj_rows_split_eq (base := st0.pPoolBeta)
                  hBetaL hpos0 hposM rfl hMM hpM
                let srcRow := (pBetaCur.drop ((posBV.toNat - 1) * p)).take p
                let dstRow := (pBetaCur.drop (posBV.toNat * p)).take p
                have hSrcLen : srcRow.length = p := row_take_len hBetaL hpm1M
                have hDstLen : dstRow.length = p := row_take_len hBetaL hposM
                clear hmCur
                refine wp_loop_inv (ts := [i64])
                  (fun (jBV, ()) mS =>
                    ∃ dstCur : List (BitVec 64),
                      (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiNext ⋆
                        array64 (st0.pPoolBeta + (posBV - 1#64) * pBV * 8#64) srcRow ⋆
                        array64 (st0.pPoolBeta + posBV * pBV * 8#64) dstCur ⋆
                        (array64 st0.pPoolBeta (pBetaCur.take ((posBV.toNat - 1) * p)) ⋆
                         array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
                           (pBetaCur.drop (posBV.toNat * p + p)) ⋆
                         array64 betaPtr candWs ⋆ R)) mS ∧
                      dstCur.length = p ∧ jBV.toNat ≤ p ∧
                      ∀ k : Nat, k < jBV.toNat → dstCur.getD k 0#64 = srcRow.getD k 0#64)
                  (fun (jBV, ()) _ => p - jBV.toNat)
                  (fun _ _ => by
                    sym => fsteps; tactic =>
                      refine ⟨dstRow, ?_, hDstLen, Nat.zero_le _, fun _ h => by simp at h⟩
                      dsimp only [pHiNext, srcRow, dstRow]
                      rw [pool_adj_rearr hAdj]; framecalc)
                  (fun _ (jBV, ()) mS ⟨dstCur, hmS, hdcL, hjLe, hdcEq⟩ _ => ?_)
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hjLt : jBV.toNat < p := by
                        first | assumption | exact Nat.lt_of_not_ge (by assumption)
                      rw [bv_inc jBV hjLt hpM rfl]; exact n_sub_lt hjLt
                  · tactic =>
                      have hjLt : jBV.toNat < p := by
                        first | assumption | exact Nat.lt_of_not_ge (by assumption)
                      have hj1 := bv_inc jBV hjLt hpM rfl
                      have hjSrc : jBV.toNat < srcRow.length := hSrcLen ▸ hjLt
                      have hjDc : jBV.toNat < dstCur.length := hdcL ▸ hjLt
                      refine ⟨dstCur.set jBV.toNat (srcRow[jBV.toNat]'hjSrc),
                        by framecalc, by simp [hdcL], hj1.symm ▸ hjLt, fun k hk => ?_⟩
                      rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ hjDc]
                      by_cases hkj : k = jBV.toNat
                      · subst hkj; simp only [↓reduceIte]
                        exact getElem_eq_getD srcRow 0#64 hjSrc rfl
                      · simp only [hkj, ↓reduceIte]; exact hdcEq k (n_lt_succ_ne hk hkj)
                  · tactic => rw [hpm1]; exact n_sub1_lt hpos0
                  · tactic =>
                      have hjEq : jBV.toNat = p := Nat.le_antisymm hjLe
                        (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                      obtain ⟨hNextBLen, hArrEq, hLeft', hMid', hRight'⟩ :=
                        pool_shift_step_post (base := st0.pPoolBeta) (pBV := pBV)
                          rfl hMM hpM hHiL hBetaL hdcL hnlLe hpiLt hpos0 hposM hposLe hpm1
                          hPrevEq hLeRat hLeft hMid hRight (fun k hk => hdcEq k (hjEq.symm ▸ hk))
                      refine ⟨pHiNext, pBetaCur.take (posBV.toNat * p) ++ dstCur ++
                        pBetaCur.drop (posBV.toNat * p + p), ?_, hHiNextL, hNextBLen,
                        by rw [hpm1]; exact Nat.le_trans (Nat.sub_le _ 1) hposLe,
                        hLeft', hMid', hRight'⟩
                      dsimp only [p, srcRow] at hmS ⊢; rw [← hArrEq]; fperm hmS
            · tactic =>
                intro hpos0
                have hposM : posBV.toNat < M :=
                  Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
                have hpm1Pos : posBV.toNat - 1 < posBV.toNat := n_sub1_lt hpos0
                have hpm1Hi : posBV.toNat - 1 < pHiCur.length :=
                  hHiL ▸ Nat.lt_trans hpm1Pos hposM
                have hpm1Old : posBV.toNat - 1 < st0.poolLen.toNat :=
                  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpm1Pos hposLe) hpiLeOld
                have hPrevEq : pHiCur[posBV.toNat - 1]'hpm1Hi =
                    pHiWs.getD (posBV.toNat - 1) 0#64 := by
                  rw [getElem_eq_getD pHiCur 0#64 hpm1Hi rfl]
                  exact (hLeft (posBV.toNat - 1) hpm1Pos).1
                have hPrevFin : f64IsFinite (pHiCur[posBV.toNat - 1]'hpm1Hi) = true := by
                  rw [hPrevEq]; exact (hPoolFin (posBV.toNat - 1) hpm1Old).1
                have hNotLe : fcmpLeaf .le .d pHiBit
                    (pHiCur[posBV.toNat - 1]'hpm1Hi) = false := by assumption
                rw [← hPrevEq]
                exact Rat.not_le.mp fun hle => by
                  rw [(fcmpLeaf_eq_rat_le hpHiFin hPrevFin).mpr hle] at hNotLe; cases hNotLe
            · tactic =>
                intro hpos0
                exact absurd hpos0 (by assumption : ¬((0 : BitVec 64).toNat < posBV.toNat))

private theorem poolInsertDistinct_of_shift_post
    {p M len0 newLen pos posInit : Nat} {pHiWs pHi' pBetaWs pBeta' : List (BitVec 64)}
    {pHiBit : BitVec 64} {cand : TopMEntry p}
    (hM1 : 1 ≤ M) (hlenLeM : len0 ≤ M)
    (hsort : ∀ a b : Nat, a ≤ b → b < len0 →
      (decodePool p pHiWs pBetaWs len0).pHi a ≤ (decodePool p pHiWs pBetaWs len0).pHi b)
    (hIns : len0 < M ∨ (len0 = M ∧ cand.pHi ≤ (decodePool p pHiWs pBetaWs len0).pHi (M - 1)))
    (hNewLen : newLen = if len0 < M then len0 + 1 else M)
    (hPosInit : posInit = newLen - 1) (hposLe : pos ≤ posInit)
    (hPrevLt : pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit)
    (hRightLe : ∀ k : Nat, pos ≤ k → k < posInit →
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64))
    (hCandP : cand.pHi = f64ValRat pHiBit)
    (hEntries : ∀ i : Nat, i < newLen →
      (decodePool p pHi' pBeta' newLen).entries.getD i (defaultTopMEntry p) =
        if i < pos then (decodePool p pHiWs pBetaWs len0).entries.getD i (defaultTopMEntry p)
        else if i = pos then cand
        else if i ≤ posInit then
          (decodePool p pHiWs pBetaWs len0).entries.getD (i - 1) (defaultTopMEntry p)
        else (decodePool p pHiWs pBetaWs len0).entries.getD i (defaultTopMEntry p)) :
    decodePool p pHi' pBeta' newLen =
      poolInsertDistinct M (decodePool p pHiWs pBetaWs len0) cand := by
  let pool0 := decodePool p pHiWs pBetaWs len0
  have hNewPos : 1 ≤ newLen := by rw [hNewLen]; split; exact Nat.le_add_left 1 len0; exact hM1
  have hPiLeOld : posInit ≤ len0 := by
    rw [hPosInit, hNewLen]; by_cases hlt : len0 < M
    · simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]; exact Nat.le_refl _
    · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.sub_le M 1) (Nat.le_of_not_lt hlt)
  apply poolInsertDistinct_eq_of_shift pool0 cand
    (decodePool p pHi' pBeta' newLen) pos hM1
    (by rw [decodePool_len]; exact hlenLeM) (by rw [decodePool_len]; exact hsort)
    (by dsimp only [pool0]; rw [decodePool_len]; exact hIns)
    (by dsimp only [pool0]; rw [decodePool_len, decodePool_len]; exact hNewLen)
    (by rw [decodePool_len]; exact Nat.lt_of_le_of_lt hposLe (hPosInit ▸ n_sub1_lt hNewPos))
    (fun k hk => by
      have hp0 : 0 < pos := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
      have hpm1Lt : pos - 1 < len0 :=
        Nat.lt_of_lt_of_le (n_sub1_lt hp0) (Nat.le_trans hposLe hPiLeOld)
      have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
        dsimp only [pool0]; rw [decodePool_pHi hpm1Lt, hCandP]; exact hPrevLt hp0
      exact rat_lt_of_le_of_lt (hsort k (pos - 1) (Nat.le_sub_one_of_lt hk) hpm1Lt) hlt1)
    (fun k hk1 hk2 => by
      rw [decodePool_len] at hk2; have hkPi : k < posInit := hPosInit ▸ hk2
      dsimp only [pool0]; rw [decodePool_pHi (Nat.lt_of_lt_of_le hkPi hPiLeOld), hCandP]
      exact hRightLe k hk1 hkPi)
    (fun i hi => by
      rw [decodePool_len] at hi; dsimp only [pool0]; rw [hEntries i hi]
      by_cases h1 : i < pos
      · simp [h1]
      · by_cases h2 : i = pos
        · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
        · have h3 : i ≤ posInit := hPosInit ▸ Nat.le_sub_one_of_lt hi
          simp only [h1, h2, h3, ↓reduceIte])

public theorem pwq1_pool_insert_wp (Γ : Env) :
    ∀ xs m Q X, pwq1PoolInsertSpec xs m Q X →
      Func.wp Γ pwq1_pool_insert_body xs m Q X := by
  rintro ⟨stPtr, betaPtr, pHiBit, pBV, mBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, candWs, R, hm, hp1, hpM, hM1, hMM, hstM, hlenLeM,
      hpHiLen, hpBetaLen, hcandLen, hpHiFin, hcandFin, hPoolFin, hDist0, hSort0, hQ⟩
  let p := pBV.toNat; let M := mBV.toNat; let len0 := st0.poolLen.toNat
  let pool0 := decodePool p pHiWs pBetaWs len0
  let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
  have hsort : ∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b := by
    intro a b hab hb; dsimp only [pool0]
    rw [decodePool_pHi (Nat.lt_of_le_of_lt hab hb), decodePool_pHi hb]; exact hSort0 a b hab hb
  have hRetSame :
      ((∃ idx < len0, suppEq cand.beta (pool0.beta idx) ∧ pool0.pHi idx ≤ cand.pHi) ∨
       ((∀ idx < len0, ¬ suppEq cand.beta (pool0.beta idx)) ∧
         len0 = M ∧ pool0.pHi (M - 1) ≤ cand.pHi)) →
      Q (st0.poolLen, ()) mem := fun hwhy =>
    hQ st0.poolLen pHiWs pBetaWs mem hpHiLen hpBetaLen hm hlenLeM hPoolFin
      (Or.inl ⟨rfl, by simpa only [pool0, cand, p, M, len0, decodePool_len] using hwhy⟩)
  have hmExp :
      (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiWs ⋆
        array64 st0.pPoolBeta pBetaWs ⋆ array64 betaPtr candWs ⋆ R) mem := by
    dsimp only [pwqPoolStCells]; rw [pwqStMem_split_pool stPtr st0] at hm; exact hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv_same (ts := [i64, i64])
          (fun (matchIdx, a, ()) => a.toNat ≤ len0 ∧ matchIdx.toNat ≤ len0 ∧
            (matchIdx.toNat < len0 →
              matchIdx.toNat < a.toNat ∧ suppEq cand.beta (pool0.beta matchIdx.toNat)) ∧
            (matchIdx.toNat = len0 →
              ∀ k : Nat, k < a.toNat → ¬ suppEq cand.beta (pool0.beta k)))
          (fun (_, a, ()) => len0 - a.toNat)
          (fun _ _ => by sym => fsteps; tactic =>
            exact ⟨Nat.zero_le _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _),
              fun _ _ h => by simp at h⟩)
          (fun _ (matchIdx, a, ()) ⟨haLe, hmLe, hmHit, hmMiss⟩ _ => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have haLt : a.toNat < len0 := by
                first | assumption | exact Nat.lt_of_not_ge (by assumption)
              have haM : a.toNat < M := Nat.lt_of_lt_of_le haLt hlenLeM
              have ha1 := bv_inc a haM hMM rfl
              let row := (pBetaWs.drop (a.toNat * p)).take p
              have hRowLen : row.length = p := row_take_len hpBetaLen haM
              have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta)
                hpBetaLen haM rfl hMM hpM
              have hmRow :
                  (pwqPoolStCells stPtr st0 ⋆ array64 st0.pPoolPHi pHiWs ⋆
                    array64 (st0.pPoolBeta + a * pBV * 8#64) row ⋆ array64 betaPtr candWs ⋆
                    (array64 st0.pPoolBeta (pBetaWs.take (a.toNat * p)) ⋆
                     array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (a.toNat * p + p)))
                       (pBetaWs.drop (a.toNat * p + p)) ⋆ R)) mem := by
                dsimp only [row, pwqPoolStCells]; rw [hRowSplit] at hmExp; fperm hmExp
              clear hmExp; have haFin := hPoolFin a.toNat haLt
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv_same (ts := [.bool, i64])
                    (fun (same, j, ()) => j.toNat ≤ p ∧
                      (same = true ↔ ∀ k : Fin p, k.val < j.toNat →
                        (cand.beta k = 0 ↔ pool0.beta a.toNat k = 0)))
                    (fun (_, j, ()) => p - j.toNat)
                    (fun _ _ => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, by simp⟩)
                    (fun _ (same, j, ()) ⟨hjLe, hsame⟩ _ => ?_)
                  sym =>
                    fsteps_nogrp
                    · fstep
                      ftactic =>
                        have hjLt : j.toNat < p := by
                          first | assumption | exact Nat.lt_of_not_ge (by assumption)
                        have hj1 := bv_inc j hjLt hpM rfl
                        have hjRow : j.toNat < row.length := hRowLen ▸ hjLt
                        have hjCand : j.toNat < candWs.length := hcandLen ▸ hjLt
                        have hRowJ : row[j.toNat]'hjRow =
                            pBetaWs.getD (a.toNat * p + j.toNat) 0#64 := by
                          rw [getElem_eq_getD row 0#64 hjRow rfl]; exact row_take_getD hjLt
                        have hCandJ : candWs[j.toNat]'hjCand = candWs.getD j.toNat 0#64 :=
                          getElem_eq_getD candWs 0#64 hjCand rfl
                        have hZ1 : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 = true ↔
                            cand.beta ⟨j.toNat, hjLt⟩ = 0 := by
                          dsimp only [cand]; rw [← hCandJ]
                          exact fcmpLeaf_eq_zero_iff (hCandJ ▸ hcandFin ⟨j.toNat, hjLt⟩)
                        have hZ2 : fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 = true ↔
                            pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := by
                          dsimp only [pool0]; rw [decodePool_beta haLt]; dsimp only
                          rw [← hRowJ]; exact fcmpLeaf_eq_zero_iff (hRowJ ▸ haFin.2 ⟨j.toNat, hjLt⟩)
                        have hStepSame : ∀ same' : Bool,
                            (same' = true ↔
                              same = true ∧ (cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0)) →
                            J (same', ()) mem := by
                          intro same' hS'; apply hJ (same', ()) mem
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [hj1]; exact n_sub_lt hjLt
                            · tactic =>
                                refine ⟨hj1.symm ▸ hjLt, ?_⟩
                                rw [hj1, hS', hsame]; constructor
                                · intro ⟨hPrev, hCur⟩ k hk
                                  by_cases hkj : k.val = j.toNat
                                  · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                    subst hkf; exact hCur
                                  · exact hPrev k (n_lt_succ_ne hk hkj)
                                · intro hAll
                                  exact ⟨fun k hk => hAll k (Nat.lt_succ_of_lt hk),
                                    hAll ⟨j.toNat, hjLt⟩ (Nat.lt_succ_self j.toNat)⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hNe : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 ≠
                                  fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 := fun h =>
                                (by assumption :
                                  BitVec.ofNat 32
                                    (fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64).toNat ≠
                                  BitVec.ofNat 32
                                    (fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64).toNat)
                                ((bool_eq_of_bv32_toNat_eq _ _).mpr h)
                              constructor
                              · intro h; cases h
                              · intro ⟨_, hIff⟩; exfalso; apply hNe
                                have hIff' : cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                    pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := hIff
                                cases h1 : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 <;>
                                cases h2 : fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 <;> simp_all
                          · tactic =>
                              have hEq : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 =
                                  fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 :=
                                (bool_eq_of_bv32_toNat_eq _ _).mp (by assumption)
                              have hIff : cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                  pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := by
                                rw [← hZ1, ← hZ2, hEq]
                              change same = true ↔
                                same = true ∧ (cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                  pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0)
                              simp [hIff]
                    · fstep
                      ftactic =>
                        have hjEq : j.toNat = p := Nat.le_antisymm hjLe
                          (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                        have hSuppIff : same = true ↔ suppEq cand.beta (pool0.beta a.toNat) := by
                          rw [hsame]; constructor
                          · intro h k; exact h k (hjEq.symm ▸ k.isLt)
                          · intro h k _; exact h k
                        have hStepOuter : ∀ mNext : BitVec 64,
                            (mNext.toNat ≤ len0 ∧
                             (mNext.toNat < len0 →
                               mNext.toNat < a.toNat + 1 ∧
                                 suppEq cand.beta (pool0.beta mNext.toNat)) ∧
                             (mNext.toNat = len0 →
                               ∀ k : Nat, k < a.toNat + 1 →
                                 ¬ suppEq cand.beta (pool0.beta k))) →
                            J (mNext, ()) mem := by
                          intro mNext ⟨hmL, hmH, hmM⟩; apply hJ (mNext, ()) mem
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [ha1]; exact n_sub_lt haLt
                            · tactic => rw [ha1]; exact ⟨haLt, hmL, hmH, hmM⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              exact ⟨Nat.le_of_lt haLt,
                                fun _ => ⟨Nat.lt_succ_self _, hSuppIff.mp (by assumption)⟩,
                                fun h => absurd (h ▸ haLt) (Nat.lt_irrefl _)⟩
                          · tactic =>
                              exact ⟨hmLe,
                                fun hlt => ⟨Nat.lt_succ_of_lt (hmHit hlt).1, (hmHit hlt).2⟩,
                                fun heq => absurd (BitVec.eq_of_toNat_eq heq) (by assumption)⟩
                          · tactic =>
                              refine ⟨hmLe,
                                fun hlt => ⟨Nat.lt_succ_of_lt (hmHit hlt).1, (hmHit hlt).2⟩,
                                fun heq k hk => ?_⟩
                              by_cases hka : k = a.toNat
                              · subst hka; intro hs
                                have hT := hSuppIff.mpr hs
                                rw [(by assumption : same = false)] at hT; cases hT
                              · exact hmMiss heq k (n_lt_succ_ne hk hka)
          · ftactic =>
              have haEq : a.toNat = len0 := Nat.le_antisymm haLe
                (by first | assumption | exact Nat.le_of_not_lt (by assumption))
              sym =>
                fstep
                ftactic =>
                  let shiftGoal : BitVec 64 → BitVec 64 → Prop := fun newLenBV posInitBV =>
                    newLenBV.toNat ≤ M ∧ posInitBV.toNat < newLenBV.toNat ∧
                    posInitBV.toNat ≤ len0 ∧
                    (∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < len0) ∧
                    (∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
                      pHiWs'.length = M → pBetaWs'.length = M * p → pos ≤ posInitBV.toNat →
                      PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
                      (pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
                      (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
                        f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
                      (∀ i : Nat, i < newLenBV.toNat →
                        (decodePool p pHiWs' pBetaWs' newLenBV.toNat).entries.getD i
                          (defaultTopMEntry p) =
                          if i < pos then pool0.entries.getD i (defaultTopMEntry p)
                          else if i = pos then cand
                          else if i ≤ posInitBV.toNat then
                            pool0.entries.getD (i - 1) (defaultTopMEntry p)
                          else pool0.entries.getD i (defaultTopMEntry p)) →
                      (BwenPwqStateMem stPtr { st0 with poolLen := newLenBV } ⋆
                        array64 st0.pPoolPHi pHiWs' ⋆
                        array64 st0.pPoolBeta pBetaWs' ⋆ array64 betaPtr candWs ⋆ R) m' →
                      Q (newLenBV, ()) m')
                  have hShift : ∀ (newLenBV posInitBV : BitVec 64),
                      shiftGoal newLenBV posInitBV → J (newLenBV, posInitBV, ()) mem :=
                    fun newLenBV posInitBV ⟨hnlLe, hpiLt, hpiLeOld, hTailOld, hCont⟩ =>
                      hJ (newLenBV, posInitBV, ()) mem
                        (pwq_pool_shift_wp hp1 hpM hM1 hMM hlenLeM hpHiLen hpBetaLen hcandLen
                          hPoolFin hpHiFin hcandFin hnlLe hpiLt hpiLeOld hTailOld hmExp hCont)
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hmLt : matchIdx.toNat < len0 := by
                          first | assumption | exact Nat.lt_of_not_ge (by assumption)
                        have hmHi : matchIdx.toNat < pHiWs.length :=
                          hpHiLen ▸ Nat.lt_of_lt_of_le hmLt hlenLeM
                        have hSame := (hmHit hmLt).2
                        have hmFin := (hPoolFin matchIdx.toNat hmLt).1
                        have hmElem : pHiWs[matchIdx.toNat]'hmHi =
                            pHiWs.getD matchIdx.toNat 0#64 :=
                          getElem_eq_getD pHiWs 0#64 hmHi rfl
                        have hltRat : cand.pHi < pool0.pHi matchIdx.toNat := by
                          dsimp only [cand, pool0]; rw [decodePool_pHi hmLt, ← hmElem]
                          exact (fcmpLeaf_eq_rat_lt hpHiFin (hmElem ▸ hmFin)).mp (by assumption)
                        refine ⟨hlenLeM, hmLt, Nat.le_of_lt hmLt, fun _ _ h => h, ?_⟩
                        intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt hRightLe
                          hEntries hm'
                        refine hQ st0.poolLen pHi' pBeta' m' hHiL' hBetaL' hm' hlenLeM hFin'
                          (Or.inr (Or.inl ⟨matchIdx.toNat, by rw [decodePool_len]; exact hmLt,
                            hSame, hltRat, ?_⟩))
                        apply poolUpdateSameSupp_eq_of_shift pool0 matchIdx.toNat pos cand
                          (decodePool p pHi' pBeta' len0)
                          (by rw [decodePool_len]; exact hmLt) (by rw [decodePool_len]; exact hsort)
                          (Rat.le_of_lt hltRat) (by rw [decodePool_len, decodePool_len]) hposLe
                          (fun k hk => by
                            have hp0 : 0 < pos := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
                            have hpm1Lt : pos - 1 < len0 :=
                              Nat.lt_trans (Nat.lt_of_lt_of_le (n_sub1_lt hp0) hposLe) hmLt
                            have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
                              dsimp only [pool0, cand]; rw [decodePool_pHi hpm1Lt]
                              exact hPrevLt hp0
                            exact rat_lt_of_le_of_lt
                              (hsort k (pos - 1) (Nat.le_sub_one_of_lt hk) hpm1Lt) hlt1)
                          (fun k hk1 hk2 => by
                            dsimp only [pool0, cand]; rw [decodePool_pHi (Nat.lt_trans hk2 hmLt)]
                            exact hRightLe k hk1 hk2)
                          (fun i hi => by rw [decodePool_len] at hi; exact hEntries i hi)
                    · tactic =>
                        have hmLt : matchIdx.toNat < len0 := by
                          first | assumption | exact Nat.lt_of_not_ge (by assumption)
                        have hmHi : matchIdx.toNat < pHiWs.length :=
                          hpHiLen ▸ Nat.lt_of_lt_of_le hmLt hlenLeM
                        have hSame := (hmHit hmLt).2
                        have hmFin := (hPoolFin matchIdx.toNat hmLt).1
                        have hmElem := getElem_eq_getD pHiWs 0#64 hmHi rfl
                        have hnotLt : fcmpLeaf .lt .d pHiBit
                            (pHiWs[matchIdx.toNat]'hmHi) = false := by assumption
                        have hgeRat : pool0.pHi matchIdx.toNat ≤ cand.pHi :=
                          Rat.not_lt.mp fun hgt => by
                            have hlt' : f64ValRat pHiBit <
                                f64ValRat (pHiWs[matchIdx.toNat]'hmHi) := by
                              dsimp only [cand, pool0] at hgt
                              rwa [decodePool_pHi hmLt, ← hmElem] at hgt
                            rw [(fcmpLeaf_eq_rat_lt hpHiFin (hmElem ▸ hmFin)).mpr hlt'] at hnotLt
                            cases hnotLt
                        exact hRetSame (Or.inl ⟨matchIdx.toNat, hmLt, hSame, hgeRat⟩)
                    · ftactic =>
                        have hmEq : matchIdx.toNat = len0 := Nat.le_antisymm hmLe
                          (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                        have hDist : ∀ k : Nat, k < len0 → ¬ suppEq cand.beta (pool0.beta k) :=
                          fun k hk => hmMiss hmEq k (haEq.symm ▸ hk)
                        sym =>
                          fstep
                          ftactic =>
                            have hShiftB : ∀ (newLenBV posInitBV : BitVec 64),
                                shiftGoal newLenBV posInitBV → J (newLenBV, posInitBV, ()) mem :=
                              fun newLenBV posInitBV _ =>
                                hJ (newLenBV, posInitBV, ()) mem (by sym => fsteps_nogrp)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hFull : len0 = M := by
                                    dsimp only [len0, M]; rw [(by assumption : st0.poolLen = mBV)]
                                  have hMm1 : (mBV - 1).toNat = M - 1 := bv_sub1_toNat hM1
                                  have hMm1Lt : M - 1 < M := n_sub1_lt hM1
                                  have hLastHi : M - 1 < pHiWs.length := hpHiLen ▸ hMm1Lt
                                  have hLastOld : M - 1 < len0 := hFull.symm ▸ hMm1Lt
                                  have hLastElem := getElem_eq_getD pHiWs 0#64 hLastHi rfl
                                  have hLastFin := (hPoolFin (M - 1) hLastOld).1
                                  have hltRat : cand.pHi < pool0.pHi (M - 1) := by
                                    dsimp only [cand, pool0]
                                    rw [decodePool_pHi hLastOld, ← hLastElem]
                                    exact (fcmpLeaf_eq_rat_lt hpHiFin
                                      (hLastElem ▸ hLastFin)).mp (by assumption)
                                  refine ⟨Nat.le_refl _, hMm1.symm ▸ hMm1Lt,
                                    hMm1.symm ▸ Nat.le_of_lt hLastOld,
                                    fun k h1 h2 => absurd h2 (Nat.not_lt_of_ge (Nat.le_trans
                                      (Nat.le_of_eq
                                        (show M = M - 1 + 1 from (Nat.sub_add_cancel hM1).symm))
                                      (Nat.succ_le_of_lt (hMm1 ▸ h1)))), ?_⟩
                                  intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt
                                    hRightLe hEntries hm'
                                  refine hQ mBV pHi' pBeta' m' hHiL' hBetaL' hm' (Nat.le_refl _)
                                    hFin' (Or.inr (Or.inr ⟨fun k hk =>
                                      hDist k (by rw [decodePool_len] at hk; exact hk),
                                      Or.inr ⟨by rw [decodePool_len]; exact hFull, hltRat⟩, ?_⟩))
                                  exact poolInsertDistinct_of_shift_post hM1 hlenLeM hsort
                                    (Or.inr ⟨hFull, Rat.le_of_lt hltRat⟩)
                                    (by dsimp only [len0, M] at hFull ⊢
                                        rw [hFull, ite_eq_right (Nat.lt_irrefl _)])
                                    hMm1 hposLe hPrevLt hRightLe rfl hEntries
                              · tactic =>
                                  have hFull : len0 = M := by
                                    dsimp only [len0, M]; rw [(by assumption : st0.poolLen = mBV)]
                                  have hMm1Lt : M - 1 < M := n_sub1_lt hM1
                                  have hLastHi : M - 1 < pHiWs.length := hpHiLen ▸ hMm1Lt
                                  have hLastOld : M - 1 < len0 := hFull.symm ▸ hMm1Lt
                                  have hLastElem := getElem_eq_getD pHiWs 0#64 hLastHi rfl
                                  have hLastFin := (hPoolFin (M - 1) hLastOld).1
                                  have hnotLt : fcmpLeaf .lt .d pHiBit
                                      (pHiWs[M - 1]'hLastHi) = false := by assumption
                                  have hgeRat : pool0.pHi (M - 1) ≤ cand.pHi :=
                                    Rat.not_lt.mp fun hgt => by
                                      have hlt' : f64ValRat pHiBit <
                                          f64ValRat (pHiWs[M - 1]'hLastHi) := by
                                        dsimp only [cand, pool0] at hgt
                                        rwa [decodePool_pHi hLastOld, ← hLastElem] at hgt
                                      rw [(fcmpLeaf_eq_rat_lt hpHiFin
                                        (hLastElem ▸ hLastFin)).mpr hlt'] at hnotLt
                                      cases hnotLt
                                  exact hRetSame (Or.inr ⟨hDist, hFull, hgeRat⟩)
                              · tactic =>
                                  have hLtM : len0 < M := Nat.lt_of_le_of_ne hlenLeM fun h =>
                                    (by assumption : st0.poolLen ≠ mBV) (BitVec.eq_of_toNat_eq h)
                                  have hl1 := bv_inc st0.poolLen hLtM hMM rfl
                                  refine ⟨hl1.symm ▸ hLtM, hl1.symm ▸ Nat.lt_succ_self len0,
                                    Nat.le_refl _,
                                    fun k h1 h2 => absurd (Nat.le_of_lt_succ (by rwa [hl1] at h2))
                                      (Nat.not_le_of_gt h1), ?_⟩
                                  intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt
                                    hRightLe hEntries hm'
                                  refine hQ (st0.poolLen + 1) pHi' pBeta' m' hHiL' hBetaL' hm'
                                    (hl1.symm ▸ hLtM) hFin' (Or.inr (Or.inr ⟨fun k hk =>
                                      hDist k (by rw [decodePool_len] at hk; exact hk),
                                      Or.inl (by rw [decodePool_len]; exact hLtM), ?_⟩))
                                  exact poolInsertDistinct_of_shift_post hM1 hlenLeM hsort
                                    (Or.inl hLtM)
                                    (by dsimp only [len0, M] at hLtM ⊢; rw [hl1, ite_eq_left hLtM])
                                    (by rw [hl1, Nat.add_sub_cancel])
                                    hposLe hPrevLt hRightLe rfl hEntries
    · tactic =>
        exfalso; have hfinMask := (f64IsFinite_iff_expMask pHiBit).mp hpHiFin
        first
        | exact hfinMask (by assumption)
        | (have hm0 : mBV = 0 := by assumption
           exact absurd (show 1 ≤ (0 : BitVec 64).toNat from hm0 ▸ hM1) (by decide))

#assert_std3 pwq1_pool_insert_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPoolHelpers
