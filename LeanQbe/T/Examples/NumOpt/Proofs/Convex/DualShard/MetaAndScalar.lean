/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.MetaAndScalar`: WP Proofs for Metadata,
  Parsing & Scalar Leaves (`<= std3`)

Verifies the `10` metadata, wire-parsing, context-setup, and outward-rounded scalar leaves of
`bwen_dual_shard.h` within the default heartbeat budget (completely axiom-free):
1. `bwen_ds_prob_bytes_size_wp`
2. `bwen_ds_parse_prob_bytes_wp`
3. `bwen_ds_validate_meta_wp`
4. `bwen_ds_validate_col_meta_wp`
5. `bwen_ds_coord_reg_hi_wp`
6. `bwen_ds_setup_dual_ctx_wp`
7. `bwen_ds_dual_fit_lo_wp`
8. `bwen_ds_enclose_col_wp`
9. `bwen_ds_enclose_cache_wp`
10. `bwen_ds_finalize_gap_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.MetaAndScalar

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure Arithmetic, `Rat`, & Cell-Focus Helpers -/

private theorem eq_of_lt_succ_not_lt {u i : Nat} (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.le_of_lt_succ hu) (Nat.not_lt.mp hn)
private theorem toNat_mod8_of_and7 (x : BitVec 64) (h : x &&& 7#64 = 0#64) : x.toNat % 8 = 0 := by
  have h1 : (x &&& 7#64).toNat = 0 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
private theorem wp_loop_inv_same {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bs : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {e : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Prop) (μ : Tup Val ts → Nat)
    (he : ∀ J : Cont ts, (∀ xs, Inv xs → J xs m) → wp Γ Q X (e (J, ())) m)
    (hb : ∀ (J : Cont ts) xs, Inv xs → (∀ ys, μ ys < μ xs → Inv ys → J ys m) →
      wp Γ Q X ((bs (J, ())).get Member.here xs) m) : wp Γ Q X (Expr.group bs e) m :=
  wp_loop_inv (fun xs ml => ml = m ∧ Inv xs) (fun xs _ => μ xs)
    (fun J hJ => he J fun xs hi => hJ xs m ⟨rfl, hi⟩)
    (fun J xs _ ⟨hm, hi⟩ ih => hm ▸ hb J xs hi fun ys hlt hi' => ih ys m hlt ⟨rfl, hi'⟩)
private theorem bv64_toNat_infMask :
    ((9218868437227405312 : BitVec 64)).toNat = 9218868437227405312 := rfl
private theorem pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem bv64_add1_eq {i : BitVec 64} (h : i.toNat ≤ 2 ^ 62) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right h 1) (by decide))]

private theorem step64_nat {i : BitVec 64} {n m : Nat} (hlt : i.toNat < n) (hnm : n ≤ m)
    (hm : m ≤ bwenMaxDim) :
    (i + 1).toNat = i.toNat + 1 ∧ n - (i + 1).toNat < n - i.toNat ∧ (i + 1).toNat ≤ n := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_eq (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans hnm (Nat.le_trans hm (by decide))))
  exact ⟨hi1, hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hi1 ▸ hlt⟩

private theorem fin_loop_step {ws : List (BitVec 64)} {n : Nat} {i : BitVec 64}
    (hnM : n ≤ bwenMaxDim) (hL : ws.length = n) (hiLt : i.toNat < n)
    (hPrev : ∀ k, k < i.toNat → f64IsFinite (ws.getD k 0#64) = true)
    (hMask : (ws[i.toNat]'(hL ▸ hiLt) &&& 9218868437227405312#64) ≠ 9218868437227405312#64) :
    (i + 1).toNat ≤ n ∧ ∀ k, k < (i + 1).toNat → f64IsFinite (ws.getD k 0#64) = true := by
  obtain ⟨hi1, _, hi1Le⟩ := step64_nat hiLt (Nat.le_refl _) hnM
  refine ⟨hi1Le, fun k hk => ?_⟩
  rw [hi1] at hk
  by_cases hki : k < i.toNat
  · exact hPrev k hki
  · obtain rfl : k = i.toNat := eq_of_lt_succ_not_lt hk hki
    rw [← getElem_eq_getD ws 0#64 (hL ▸ hiLt) rfl]
    exact (f64IsFinite_iff_expMask _).mpr hMask

private theorem bv64_align8_mul4 {x : BitVec 64} (hx : x.toNat ≤ bwenMaxDim + 1) :
    ((x * 4 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 (x.toNat * 4)) := by
  have hx4 : (x * 4).toNat = x.toNat * 4 := by
    rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hx) (by decide))]
  have hlt7 : (x * 4).toNat + 7 < 2 ^ 64 := by
    rw [hx4]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hx) 7) (by decide)
  have hltA : bwenAlign8 (x.toNat * 4) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8) (hx4 ▸ hlt7)
  apply BitVec.eq_of_toNat_eq
  change ((x * 4 + 7#64) &&& ~~~7#64).toNat = _
  rw [bwenAlign8_bv_eq (x * 4) hlt7, hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA]

private theorem mul_udiv_eq_of_valid {n p : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim) (hpM : p.toNat ≤ bwenMaxDim) :
    n * p / n = p := by
  apply BitVec.eq_of_toNat_eq
  have hlt : n.toNat * p.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hnM hpM) (by decide)
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
  exact Nat.mul_div_cancel_left p.toNat hn1

private theorem finSum_congr_dim {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 → Rat)
    (f2 : Fin m2 → Rat) (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact rat_add_le_add h1 (Rat.neg_le_neg h2)

private theorem rat_eq_zero_of_nonneg_not_pos {x : Rat} (h0 : 0 ≤ x) (hn : ¬(0 < x)) : x = 0 :=
  Rat.le_antisymm (Rat.not_lt.mp hn) h0

private theorem rat_eq_zero_of_not_pos_not_neg {x : Rat} (hp : ¬(0 < x)) (hn : ¬(x < 0)) : x = 0 :=
  Rat.le_antisymm (Rat.not_lt.mp hp) (Rat.not_lt.mp hn)

private theorem rat_eq_zero_of_fcmp_gt_false {w : BitVec 64} {r : Rat}
    (hwF : f64IsFinite w = true) (hwr : f64ValRat w = r) (hrNN : 0 ≤ r)
    (hgtF : fcmpLeaf .gt .d w 0#64 = false) : r = 0 :=
  rat_eq_zero_of_nonneg_not_pos hrNN fun hpos =>
    Bool.false_ne_true (hgtF.symm.trans ((fcmpLeaf_gt_zero_iff hwF).mpr (hwr.symm ▸ hpos)))

private theorem ratPosPart_of_pos {x : Rat} (h : 0 < x) : ratPosPart x = x := by
  unfold ratPosPart; simp only [Rat.le_of_lt h, ↓reduceIte]
private theorem ratNegPart_of_pos {x : Rat} (h : 0 < x) : ratNegPart x = 0 := by
  unfold ratNegPart; simp only [Rat.not_le.mpr h, ↓reduceIte]
private theorem ratPosPart_of_neg {x : Rat} (h : x < 0) : ratPosPart x = 0 := by
  unfold ratPosPart; simp only [Rat.not_le.mpr h, ↓reduceIte]
private theorem ratNegPart_of_neg {x : Rat} (h : x < 0) : ratNegPart x = -x := by
  unfold ratNegPart; simp only [Rat.le_of_lt h, ↓reduceIte]
private theorem ratPosPart_zero : ratPosPart 0 = 0 := by decide
private theorem ratNegPart_zero : ratNegPart 0 = 0 := by decide

private theorem rat_div2_mul_eq (a b : Rat) : (a / 2) * b = (1 / 2) * (a * b) := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm a, Rat.mul_assoc]

private theorem bv64_and_absMask_toNat (b : BitVec 64) :
    (b &&& (9223372036854775807 : BitVec 64)).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show ((9223372036854775807 : BitVec 64)).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat)) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 := eq_of_lt_succ_not_lt hexpLt hfin
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hnn
    rw [f64AbsBits_eq_exp_mant, he2047] at hnotLt
    have hm0 : f64Mant b = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hnotLt (Nat.lt_add_of_pos_right hp)
    have hdec := f64_toNat_decomp b
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

private theorem lo_hi_decoded_of_checks {lj hj : BitVec 64}
    (hnl : ¬((9218868437227405312 : BitVec 64).toNat < (lj &&& 9223372036854775807).toNat))
    (hnh : ¬((9218868437227405312 : BitVec 64).toNat < (hj &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d lj hj = true)
    (hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false)
    (hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      optBoundLe loO hiO = true := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso
      have h1 := (fcmpLeaf_eq_pinf_iff ivPInfBits).mpr rfl
      exact Bool.false_ne_true (hlne.symm.trans h1)
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso
      have h1 := (fcmpLeaf_eq_ninf_iff ivNInfBits).mpr rfl
      exact Bool.false_ne_true (hhne.symm.trans h1)
  have hiff := (f64_le_of_lo_hi_bounds hlCases hhCases).mp hle
  cases hdl : decodeLoBound lj with
  | none => rw [hdl] at hiff; cases hiff
  | some loO =>
    cases hdh : decodeHiBound hj with
    | none => rw [hdl, hdh] at hiff; cases hiff
    | some hiO =>
      rw [hdl, hdh] at hiff
      exact ⟨loO, hiO, rfl, rfl, hiff⟩

private theorem loSat_hiSat_of_fcmp {lj hj bj : BitVec 64} {loO hiO : Option Rat}
    (hbF : f64IsFinite bj = true)
    (hdl : decodeLoBound lj = some loO) (hdh : decodeHiBound hj = some hiO)
    (hlo : fcmpLeaf .le .d lj bj = true) (hhi : fcmpLeaf .le .d bj hj = true) :
    loSat loO (f64ValRat bj) ∧ hiSat hiO (f64ValRat bj) := by
  constructor
  · unfold decodeLoBound at hdl
    by_cases hf : f64IsFinite lj = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hdl
      rw [← hdl]; exact (fcmpLeaf_eq_rat_le hf hbF).mp hlo
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdl
      by_cases hni : (lj == 0xFFF0000000000000#64) = true
      · simp only [hni, ↓reduceIte, Option.some.injEq] at hdl; rw [← hdl]; trivial
      · simp only [hni, Bool.false_eq_true, ↓reduceIte] at hdl; cases hdl
  · unfold decodeHiBound at hdh
    by_cases hf : f64IsFinite hj = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hdh
      rw [← hdh]; exact (fcmpLeaf_eq_rat_le hbF hf).mp hhi
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdh
      by_cases hpi : (hj == 0x7FF0000000000000#64) = true
      · simp only [hpi, ↓reduceIte, Option.some.injEq] at hdh; rw [← hdh]; trivial
      · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hdh; cases hdh

private theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | n + 3 =>
    exact absurd hk (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))

private theorem bwenProbBytesSize_eq_zero_of_bad {n p ng : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > bwenMaxDim ∨ ng > p) :
    bwenProbBytesSize n p ng = 0 := by
  unfold bwenProbBytesSize
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h <;> simp only [h, true_or, or_true]
  simp only [hcond, ↓reduceIte]

private theorem valid_dims_of_bwenProbBytesSize_ne_zero {n p ng : Nat}
    (h : bwenProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    exact ⟨Nat.pos_of_ne_zero hnot.1.1.1.1, Nat.not_lt.mp hnot.1.1.2,
      Nat.pos_of_ne_zero hnot.1.1.1.2, Nat.not_lt.mp hnot.1.2, Nat.not_lt.mp hnot.2⟩

private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i]
  · exact Bool.false_and _
  · rw [hb, Bool.or_true, Bool.true_and] at hi'
    rw [hi', Bool.and_false]

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

private theorem oGp_eq (nW pW : BitVec 64) :
    (64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64) =
    BitVec.ofNat 64 (8 * (8 + nW.toNat * pW.toNat + nW.toNat +
      pW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat)) := by
  simp only [Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, show (8#64 : BitVec 64) * 8#64 = 64#64 from rfl]
  ac_rfl

private theorem bwenProb_ptrs_core (bufPtr nW pW : BitVec 64) :
    let n := nW.toNat; let p := pW.toNat
    let oY := 64#64 + nW * pW * 8#64; let oLp := oY + nW * 8#64; let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64; let oLo := oRho + pW * 8#64; let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    let offY := 8 + n * p; let offLp := offY + n; let offLn := offLp + p; let offRho := offLn + p
    let offLo := offRho + p; let offHi := offLo + p; let offGp := offHi + p
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * offY) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * offLp) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * offLn) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * offRho) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * offLo) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * offHi) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * offGp) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; simp only [Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, show (8#64 : BitVec 64) * 8#64 = 64#64 from rfl]
    ac_rfl)

private theorem bwenProb_ptrs_grp (bufPtr nW pW ngW : BitVec 64) (hngM : ngW.toNat ≤ bwenMaxDim) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
    let oGp := 64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + n * p + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  have h1 : (ngW + 1).toNat = ngW.toNat + 1 :=
    bv64_add1_eq (Nat.le_trans hngM (by decide))
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 ((ngW.toNat + 1) * 4)) := by
    have h := bv64_align8_mul4 (x := ngW + 1) (h1 ▸ Nat.add_le_add_right hngM 1)
    rwa [h1] at h
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (ngW.toNat * 4)) :=
    bv64_align8_mul4 (Nat.le_trans hngM (Nat.le_succ _))
  have hD1 := bwenAlign8_div8_mul8 ((ngW.toNat + 1) * 4)
  have hD2 := bwenAlign8_div8_mul8 (ngW.toNat * 4)
  dsimp only; rw [ha1, ha2, oGp_eq nW pW]
  constructor
  · congr 1; rw [← BitVec.ofNat_add]; congr 1
    conv => rhs; rw [Nat.mul_add, Nat.mul_comm 8 (_ / 8), hD1]
  · congr 1; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1
    conv => rhs; rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 (_ / 8), hD1,
      Nat.mul_comm 8 (_ / 8), hD2]

private theorem decodeProbWords_some_hdr {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧
    pws.getD 0 0#64 = bwenWireMagic ∧
    pws.getD 1 0#64 = bwenWireVersion ∧
    pws.getD 5 0#64 = 0#64 ∧
    1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
    1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
    (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
    bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 4 0#64).toNat ≠ 0 ∧
    (pws.getD 7 0#64).toNat =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ∧
    pws.length * 8 =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat := by
  unfold decodeProbWords at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hge hhdr
      exact ⟨Nat.not_lt.mp hge, hhdr⟩
    · cases h

private theorem bytes64_inj'' {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem parse_prob_dims {nW pW ngW blen totW : BitVec 64} {pws : List (BitVec 64)}
    {pBs : List UInt8}
    (hblen : blen.toNat = pBs.length) (hbl8 : pBs.length = 8 * pws.length)
    (hexpToNat : (BitVec.ofNat 64 (bwenProbBytesSize nW.toNat pW.toNat ngW.toNat)).toNat =
      bwenProbBytesSize nW.toNat pW.toNat ngW.toNat)
    (hexpNe : BitVec.ofNat 64 (bwenProbBytesSize nW.toNat pW.toNat ngW.toNat) ≠ 0#64)
    (hblEq : blen = BitVec.ofNat 64 (bwenProbBytesSize nW.toNat pW.toNat ngW.toNat))
    (htotEq : totW = BitVec.ofNat 64 (bwenProbBytesSize nW.toNat pW.toNat ngW.toNat)) :
    1 ≤ nW.toNat ∧ nW.toNat ≤ bwenMaxDim ∧ 1 ≤ pW.toNat ∧ pW.toNat ≤ bwenMaxDim ∧
    ngW.toNat ≤ pW.toNat ∧
    bwenProbBytesSize nW.toNat pW.toNat ngW.toNat = pws.length * 8 ∧
    totW.toNat = pws.length * 8 := by
  have hexpNatNe : bwenProbBytesSize nW.toNat pW.toNat ngW.toNat ≠ 0 :=
    fun h0 => hexpNe (BitVec.eq_of_toNat_eq (by rw [hexpToNat]; exact h0))
  obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ := valid_dims_of_bwenProbBytesSize_ne_zero hexpNatNe
  have hszEq : bwenProbBytesSize nW.toNat pW.toNat ngW.toNat = pws.length * 8 := by
    have h1 := congrArg BitVec.toNat hblEq
    rw [hexpToNat, hblen, hbl8, Nat.mul_comm] at h1; exact h1.symm
  exact ⟨hn1, hnM, hp1, hpM, hngP, hszEq, by rw [htotEq, hexpToNat, hszEq]⟩

/-! ### O(1) Memory, `ProbMem`, & `BwenDsOutMem` Helpers -/

private theorem and_drop4 {A B C D E : Prop} (h : A ∧ B ∧ C ∧ D ∧ E) : E := h.2.2.2.2
private theorem and_drop6 {A B C D E F G : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G) : G :=
  h.2.2.2.2.2.2

private theorem bv64_mul8_ofNat (i : BitVec 64) :
    BitVec.ofNat 64 (8 * i.toNat) = i * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem bv64_mul4_ofNat (i : BitVec 64) :
    BitVec.ofNat 64 (4 * i.toNat) = i * 4#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_f64_cell64 h

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem loadVal_f64_array64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [← bv64_mul8_ofNat i]; exact loadVal_f64_array64 hi h

private theorem store_f64_array64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + i * 8#64) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m f64 (a + i * 8#64) v) := by
  rw [← bv64_mul8_ofNat i]; exact store_f64_array64 v hi h

private theorem loadVal_i32_array_bv {a : BitVec 64} {xs : List (BitVec 32)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (h : (array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 (a + i * 4#64) = some xs[i.toNat] := by
  rw [← bv64_mul4_ofNat i]
  exact loadVal_array (t := i32) (by decide) hi h

private theorem loadVal_array64_0 {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h0 : 0 < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m i64 a = some xs[0] := by
  simpa using loadVal_array64 (i := 0) h0 h

private theorem store_array64_0 {a : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h0 : 0 < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m i64 a ∧ (array64 a (xs.set 0 v) ⋆ R) (storeMem m i64 a v) := by
  simpa using store_array64 (i := 0) v h0 h

private theorem store_f64_array64_0 {a : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h0 : 0 < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 a ∧ (array64 a (xs.set 0 v) ⋆ R) (storeMem m f64 a v) := by
  simpa using store_f64_array64 (i := 0) v h0 h

private theorem wp_join_same {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : Tup Cont [ts] → Blocks Val Cont rs [ts]} {e : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hb : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bs (J, ())).get Member.here xs) m)
    (he : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (e (J, ())) m) :
    wp Γ Q X (Expr.group bs e) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs)
    (fun J xs _ ⟨hm, hp⟩ => hm ▸ hb J xs hp)
    (fun J hJ => he J fun xs hp => hJ xs m ⟨rfl, hp⟩)

private theorem probMem_ld_hdr {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 13)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m i64 (probPtr + BitVec.ofNat 64 (8 * k)) =
      some (ps.toWords[k]'(show k < ps.toWords.length from hk)) := by
  unfold ProbMem BwenProbMem at hm
  exact loadVal_array64 (i := k) (show k < ps.toWords.length from hk) (sep_cast hm (by fperm))

private theorem probMem_ld_hdr0 {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m i64 probPtr = some ps.n := by
  have h := probMem_ld_hdr 0 (by decide) hm
  simpa [BwenProbStruct.toWords] using h

private theorem probMem_ld_y {probPtr i : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < pb.yWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pY + i * 8#64) = some pb.yWs[i.toNat] := by
  unfold ProbMem at hm
  exact loadVal_f64_array64_bv hi (sep_cast hm (by fperm))

private theorem probMem_ld_lp {probPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.lpWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pLamPos + j * 8#64) = some pb.lpWs[j.toNat] := by
  unfold ProbMem at hm; exact loadVal_f64_array64_bv hj (sep_cast hm (by fperm))

private theorem probMem_ld_ln {probPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.lnWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pLamNeg + j * 8#64) = some pb.lnWs[j.toNat] := by
  unfold ProbMem at hm; exact loadVal_f64_array64_bv hj (sep_cast hm (by fperm))

private theorem probMem_ld_rho {probPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.rhoWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pRho + j * 8#64) = some pb.rhoWs[j.toNat] := by
  unfold ProbMem at hm; exact loadVal_f64_array64_bv hj (sep_cast hm (by fperm))

private theorem probMem_ld_lo {probPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.loWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pLo + j * 8#64) = some pb.loWs[j.toNat] := by
  unfold ProbMem at hm; exact loadVal_f64_array64_bv hj (sep_cast hm (by fperm))

private theorem probMem_ld_hi {probPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.hiWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pHi + j * 8#64) = some pb.hiWs[j.toNat] := by
  unfold ProbMem at hm; exact loadVal_f64_array64_bv hj (sep_cast hm (by fperm))

private theorem probMem_ld_gPtr {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : ps.nGroups ≠ 0#64) (hg : g.toNat < pb.gPtrWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m i32 (ps.pGroupPtr + g * 4#64) = some pb.gPtrWs[g.toNat] := by
  unfold ProbMem at hm; simp only [hne, ↓reduceIte] at hm
  exact loadVal_i32_array_bv hg (sep_cast hm (by fperm))

private theorem probMem_ld_gKind {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : ps.nGroups ≠ 0#64) (hg : g.toNat < pb.gKindWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m i32 (ps.pGroupKind + g * 4#64) = some pb.gKindWs[g.toNat] := by
  unfold ProbMem at hm; simp only [hne, ↓reduceIte] at hm
  exact loadVal_i32_array_bv hg (sep_cast hm (by fperm))

private theorem probMem_ld_gW {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : ps.nGroups ≠ 0#64) (hg : g.toNat < pb.gWws.length)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    loadVal m f64 (ps.pGroupW + g * 8#64) = some pb.gWws[g.toNat] := by
  unfold ProbMem at hm; simp only [hne, ↓reduceIte] at hm
  exact loadVal_f64_array64_bv hg (sep_cast hm (by fperm))

private theorem probMem_view_yArr {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Ry : Mem 64 → Prop, (array64 ps.pY pb.yWs ⋆ Ry) m := by
  unfold ProbMem at hm; exact ⟨_, sep_cast hm (by fperm)⟩

private theorem dsOut_ld_u64 {outPtr : BitVec 64} {s : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 21)
    (hm : (BwenDsOutMem outPtr s ⋆ R) m) :
    loadVal m i64 (outPtr + BitVec.ofNat 64 (8 * k)) =
      some (s.toWords[k]'(bwenDsOutStruct_toWords_length s ▸ hk)) :=
  loadVal_array64 (i := k) (bwenDsOutStruct_toWords_length s ▸ hk) hm

private theorem dsOut_ld_f64 {outPtr : BitVec 64} {s : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 21)
    (hm : (BwenDsOutMem outPtr s ⋆ R) m) :
    loadVal m f64 (outPtr + BitVec.ofNat 64 (8 * k)) =
      some (s.toWords[k]'(bwenDsOutStruct_toWords_length s ▸ hk)) :=
  loadVal_f64_array64 (i := k) (bwenDsOutStruct_toWords_length s ▸ hk) hm

private theorem val_meta_lens {ps : BwenProbStruct} {pb : ProbBufs} (hM : ValidatedMeta ps pb) :
    1 ≤ ps.n.toNat ∧ ps.n.toNat ≤ bwenMaxDim ∧
    pb.yWs.length = ps.n.toNat ∧ pb.lpWs.length = ps.p.toNat ∧
    pb.lnWs.length = ps.p.toNat ∧ pb.rhoWs.length = ps.p.toNat ∧
    pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat := by
  have t1 := and_drop6 hM
  have t2 := and_drop6 t1
  exact ⟨hM.1, hM.2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2.1, t2.2.2.2.2.2.1,
    t2.2.2.2.2.2.2.1⟩

private theorem val_prob_col {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (j : Fin P.p) :
    f64IsFinite (pb.lpWs.getD j.val 0#64) = true ∧
    f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j ∧
    f64IsFinite (pb.lnWs.getD j.val 0#64) = true ∧
    f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j ∧
    f64IsFinite (pb.rhoWs.getD j.val 0#64) = true ∧
    f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j ∧
    decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j) ∧
    decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j) :=
  (and_drop6 (and_drop6 (and_drop6 hVal))).2.2.2.1 j

private theorem val_prob_y {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (i : Fin P.n) :
    f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧
    f64ValRat (pb.yWs.getD i.val 0#64) = P.y i :=
  (and_drop6 (and_drop6 (and_drop6 hVal))).2.2.1 i

private def DsOutNonTmp (outPtr : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
  array64 (outPtr + 48#64)
    [s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi,
     s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
     s.pScreenOut, s.screenBase, s.certified, s.screenedCount, s.errCode]

private theorem dsOut_split_tmp {outPtr : BitVec 64} {s : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BwenDsOutMem outPtr s ⋆ R) m) :
    (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
      (DsOutNonTmp outPtr s ⋆ R)) m := by
  rw [bwenDsOutMem_split_tmp] at hm; unfold DsOutNonTmp; exact sep_cast hm (by fperm)

private theorem dsOut_join_tmp {outPtr lo hi : BitVec 64} {s : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo ⋆ cell64 (outPtr + 40#64) hi ⋆
      (DsOutNonTmp outPtr s ⋆ R)) m) :
    (BwenDsOutMem outPtr { s with tmp_lo := lo, tmp_hi := hi } ⋆ R) m := by
  rw [bwenDsOutMem_split_tmp]; unfold DsOutNonTmp at hm; exact sep_cast hm (by fperm)

private theorem sep4_to2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m := sep_cast h (by fperm)

private theorem sep4_to3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_cast h (by fperm)

private theorem sep4_from3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_cast h (by fperm)

private theorem sep4_to1 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ (B ⋆ C ⋆ D)) m := sep_cast h (by fperm)

private theorem sep3_to_norm {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ (D ⋆ E ⋆ F))) m) : (A ⋆ B ⋆ E ⋆ (C ⋆ D ⋆ F)) m :=
  sep_cast h (by fperm)

private theorem sep3_from_norm {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ E ⋆ (C ⋆ D ⋆ F)) m) : (A ⋆ B ⋆ (C ⋆ (D ⋆ E ⋆ F))) m :=
  sep_cast h (by fperm)

/-! ## 2. `bwen_ds_prob_bytes_size_wp` & `bwen_ds_parse_prob_bytes_wp` -/

private theorem prob_bytes_size_valid_bv {n p ng : BitVec 64}
    (hn0 : n ≠ 0#64) (hp0 : p ≠ 0#64)
    (hnM : ¬((1048576 : BitVec 64).toNat < n.toNat))
    (hpM : ¬((1048576 : BitVec 64).toNat < p.toNat))
    (hngP : ¬(p.toNat < ng.toNat)) :
    (ng.toNat > 0 →
      ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40 +
        (((ng + 1) * 4 + 7) &&& ~~~7) + ((ng * 4 + 7) &&& ~~~7) + ng * 8) =
      BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat)) ∧
    (¬(ng.toNat > 0) →
      ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40) =
      BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat)) := by
  have hsz := bwenProbBytesSize_eq_of_valid (pos_of_ne0 hn0) (Nat.not_lt.mp hnM)
    (pos_of_ne0 hp0) (Nat.not_lt.mp hpM) (Nat.not_lt.mp hngP)
  have hngM : ng.toNat ≤ bwenMaxDim := Nat.le_trans (Nat.not_lt.mp hngP) (Nat.not_lt.mp hpM)
  constructor
  · intro hpos; simp only [hpos, ↓reduceIte] at hsz
    have h1 : (ng + 1).toNat = ng.toNat + 1 := bv64_add1_eq (Nat.le_trans hngM (by decide))
    have ha1 : (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) =
        BitVec.ofNat 64 (bwenAlign8 ((ng.toNat + 1) * 4)) := by
      have h := bv64_align8_mul4 (x := ng + 1) (h1 ▸ Nat.add_le_add_right hngM 1); rwa [h1] at h
    have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)) =
        BitVec.ofNat 64 (bwenAlign8 (ng.toNat * 4)) :=
      bv64_align8_mul4 (Nat.le_trans hngM (Nat.le_succ _))
    rw [ha1, ha2, hsz]; unfold bwenWireHdrBytes
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]; rfl
  · intro h0; simp only [h0, ↓reduceIte] at hsz
    rw [hsz]; unfold bwenWireHdrBytes
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]; rfl

public theorem bwen_ds_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenProbBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_ds_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bwen_ds_prob_bytes_size_body, bwenProbBytesSizeSpec] at hQ ⊢
  c0_hfast_nobound
  · rwa [bwenProbBytesSize_eq_zero_of_bad (Or.inl (congrArg BitVec.toNat (by assumption)))] at hQ
  · rwa [bwenProbBytesSize_eq_zero_of_bad
      (Or.inr (Or.inl (congrArg BitVec.toNat (by assumption))))] at hQ
  · rwa [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl (by assumption))))] at hQ
  · rwa [bwenProbBytesSize_eq_zero_of_bad
      (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))] at hQ
  · rwa [bwenProbBytesSize_eq_zero_of_bad
      (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))] at hQ
  · exact absurd (mul_udiv_eq_of_valid (pos_of_ne0 (by assumption))
      (Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < n.toNat) from by assumption))
      (Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < p.toNat) from by assumption)))
      (by assumption)
  · have hpos : ng.toNat > 0 := (show (0 : BitVec 64).toNat < ng.toNat from by assumption)
    rw [(prob_bytes_size_valid_bv (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)).1 hpos]
    exact hQ
  · have h0 : ¬(ng.toNat > 0) := (show ¬((0 : BitVec 64).toNat < ng.toNat) from by assumption)
    rw [(prob_bytes_size_valid_bv (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)).2 h0]
    exact hQ

private theorem dsOut_st_u64 {outPtr v : BitVec 64} {s : BwenDsOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (k : Nat) (hk : k < 21) (hm : (BwenDsOutMem outPtr s ⋆ R) m) :
    storeOk m i64 (outPtr + BitVec.ofNat 64 (8 * k)) ∧
      (array64 outPtr (s.toWords.set k v) ⋆ R)
        (storeMem m i64 (outPtr + BitVec.ofNat 64 (8 * k)) v) :=
  store_array64 v (bwenDsOutStruct_toWords_length s ▸ hk) hm

private theorem dsOut_st_f64 {outPtr v : BitVec 64} {s : BwenDsOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (k : Nat) (hk : k < 21) (hm : (BwenDsOutMem outPtr s ⋆ R) m) :
    storeOk m f64 (outPtr + BitVec.ofNat 64 (8 * k)) ∧
      (array64 outPtr (s.toWords.set k v) ⋆ R)
        (storeMem m f64 (outPtr + BitVec.ofNat 64 (8 * k)) v) :=
  store_f64_array64 v (bwenDsOutStruct_toWords_length s ▸ hk) hm

private theorem dsOut_st_f64_0 {outPtr v : BitVec 64} {s : BwenDsOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BwenDsOutMem outPtr s ⋆ R) m) :
    storeOk m f64 outPtr ∧
      (BwenDsOutMem outPtr { s with D_lo := v } ⋆ R) (storeMem m f64 outPtr v) :=
  store_f64_array64_0 v (bwenDsOutStruct_toWords_length s ▸ by decide) hm

private theorem prob_st_u64 {probPtr v : BitVec 64} {s : BwenProbStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (k : Nat) (hk : k < 13) (hm : (BwenProbMem probPtr s ⋆ R) m) :
    storeOk m i64 (probPtr + BitVec.ofNat 64 (8 * k)) ∧
      (array64 probPtr (s.toWords.set k v) ⋆ R)
        (storeMem m i64 (probPtr + BitVec.ofNat 64 (8 * k)) v) :=
  store_array64 v (show k < s.toWords.length from hk) hm

private theorem prob_st_u64_0 {probPtr v : BitVec 64} {s : BwenProbStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BwenProbMem probPtr s ⋆ R) m) :
    storeOk m i64 probPtr ∧
      (BwenProbMem probPtr { s with n := v } ⋆ R) (storeMem m i64 probPtr v) :=
  store_array64_0 v (show 0 < s.toWords.length from (show 0 < 13 from by decide)) hm

private theorem loadVal_ds_rd {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64) = some xs[i] := by
  simpa using loadVal_array64 hi h

public theorem bwen_ds_parse_prob_bytes_wp (Γ : Env)
    (hSz : Γ.Has "bwen_ds_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenParseProbBytesSpec xs m Q X →
      Func.wp Γ bwen_ds_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hblen, hlen60, hQ⟩
  dsimp only [Func.wp, bwen_ds_parse_prob_bytes_body]
  have hRetFalse :
      (bufPtr ≠ 0#64 → probOutPtr ≠ 0#64 → ((bufPtr ||| blen) &&& 7#64) = 0#64 →
        ¬∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) →
      Q (false, ()) mem := fun hno =>
    hQ false ps0 mem hm (fun h1 h2 h3 hex => absurd hex (hno h1 h2 h3)) (fun hc => nomatch hc)
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun h => absurd hc h)
  have hbuf0 : bufPtr ≠ 0#64 := hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun _ h => absurd hc h)
  have hpo0 : probOutPtr ≠ 0#64 := hc
  c0_hsplit_nobound
  · refine head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws, P, hb, hdec⟩ => ?_)
    have hhdr := decodeProbWords_some_hdr hdec
    have hl : pBs.length = 8 * pws.length := by rw [← hb, bytes64_length]
    exact Nat.not_le_of_gt hc (hblen.symm ▸ hl.symm ▸ Nat.mul_le_mul_left 8 hhdr.1)
  have hge64 : 64 ≤ blen.toNat := Nat.not_lt.mp hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun _ _ h _ => hc h)
  have hal : ((bufPtr ||| blen) &&& 7#64) = 0#64 := hc
  have hmod8 : pBs.length % 8 = 0 := by rw [← hblen]; exact mod8_of_or_and7 bufPtr blen hal
  have h8div : pBs.length = 8 * (pBs.length / 8) := by
    have h := Nat.div_add_mod pBs.length 8; rw [hmod8, Nat.add_zero] at h; exact h.symm
  obtain ⟨pws, hpwsL, hpwsB⟩ :=
    GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs h8div
  have hbl8 : pBs.length = 8 * pws.length := hpwsL ▸ h8div
  have h8pws : 8 * pws.length ≤ 2 ^ 64 :=
    hbl8 ▸ Nat.le_of_lt (Nat.lt_trans hlen60 (by decide))
  have hpwsGe8 : 8 ≤ pws.length := hpwsL ▸ Nat.div_le_div_right (c := 8) (hblen ▸ hge64)
  have hDecSame : ∀ (pws' : List (BitVec 64)) (P : UnifiedProb),
      bytes64 pws' = pBs → decodeProbWords pws' = some P → decodeProbWords pws = some P := by
    intro pws' P hb hdec; have heq := bytes64_inj'' (hb.trans hpwsB.symm); rwa [← heq]
  have hmArr : (array64 bufPtr pws ⋆ (BwenProbMem probOutPtr ps0 ⋆ R)) mem := by
    rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws] at hm
    exact sep_cast hm (by fperm)
  have hBack : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
      (BwenProbMem probOutPtr ps' ⋆ (array64 bufPtr pws ⋆ R)) m' →
      (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' := by
    intro ps' m' hm'
    rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws]
    exact sep_cast hm' (by fperm)
  have hl0 : 0 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have hl1 : 1 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have hl2 : 2 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have hl3 : 3 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have hl4 : 4 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have hl5 : 5 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have hl7 : 7 < pws.length := Nat.lt_of_lt_of_le (by decide) hpwsGe8
  have g0 := getElem_eq_getD pws 0#64 hl0 rfl
  have g1 := getElem_eq_getD pws 0#64 hl1 rfl
  have g2 := getElem_eq_getD pws 0#64 hl2 rfl
  have g3 := getElem_eq_getD pws 0#64 hl3 rfl
  have g4 := getElem_eq_getD pws 0#64 hl4 rfl
  have g5 := getElem_eq_getD pws 0#64 hl5 rfl
  have g7 := getElem_eq_getD pws 0#64 hl7 rfl
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl0 hmArr) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl1 hmArr) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl2 hmArr) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl3 hmArr) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl4 hmArr) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl5 hmArr) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_ds_rd hl7 hmArr) ?_
  rw [g0, g1, g2, g3, g4, g5, g7]
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
      hc (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.1)
  have hMag : pws.getD 0 0#64 = bwenWireMagic := hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
      hc (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.1)
  have hVer : pws.getD 1 0#64 = bwenWireVersion := hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
      hc (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.1)
  have hFlg : pws.getD 5 0#64 = 0#64 := hc
  let nW := pws.getD 2 0#64; let pW := pws.getD 3 0#64
  let ngW := pws.getD 4 0#64; let totW := pws.getD 7 0#64
  refine head_wp_call (vs := (nW, pW, ngW, ())) rfl (hSz (nW, pW, ngW, ()) mem _ X ?_)
  dsimp only [bwenProbBytesSizeSpec]
  let expNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
  let expBv := BitVec.ofNat 64 expNat
  have hexpToNat : expBv.toNat = expNat :=
    toNat_ofNat_lt64 (Nat.lt_trans (bwenProbBytesSize_lt_2_60 _ _ _) (by decide))
  c0_hsplit_nobound
  · refine head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_)
    have h0 : expBv = 0#64 := hc
    exact (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.2.2.2.2.2.2.1
      (by change expNat = 0; rw [← hexpToNat, h0]; rfl)
  have hexpNe : expBv ≠ 0#64 := hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
      hc (BitVec.eq_of_toNat_eq
        ((decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.2.2.2.2.2.2.2.1.trans
          hexpToNat.symm)))
  have htotEq : totW = expBv := hc
  c0_hsplit_nobound
  · refine head_wp_ret rfl (hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_)
    have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
    exact hc (BitVec.eq_of_toNat_eq (by
      rw [hexpToNat]; dsimp only [expNat, nW, pW, ngW]
      rw [hblen, hbl8, Nat.mul_comm, hhdr.2.2.2.2.2.2.2.2.2.2.2]))
  have hblEq : blen = expBv := hc
  have hmOut : (BwenProbMem probOutPtr ps0 ⋆ (array64 bufPtr pws ⋆ R)) mem :=
    sep_cast hmArr (by fperm)
  have hFinish : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
      ParsedProbLayout bufPtr pws ps' (dsProbBufsOfWords pws nW.toNat pW.toNat ngW.toNat) →
      (BwenProbMem probOutPtr ps' ⋆ (array64 bufPtr pws ⋆ R)) m' → Q (true, ()) m' := by
    intro ps' m' hLay hm'
    obtain ⟨Rtail, hToProb, hFromProb⟩ :=
      bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
    refine hQ true ps' m' (hBack ps' m' hm') (fun _ _ _ _ => rfl) fun _ =>
      ⟨hbuf0, hpo0, pws, dsProbBufsOfWords pws nW.toNat pW.toNat ngW.toNat, Rtail, hpwsB,
        hLay, fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0), fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
  obtain ⟨hn1, hnM, hp1, hpM, hngP, hszEq, htotNat⟩ :=
    parse_prob_dims (totW := totW) hblen hbl8 hexpToNat hexpNe hblEq htotEq
  have hCore := bwenProb_ptrs_core bufPtr nW pW
  let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
  let offX := 8; let offY := offX + n * p; let offLp := offY + n
  let offLn := offLp + p; let offRho := offLn + p; let offLo := offRho + p
  let offHi := offLo + p; let offGp := offHi + p
  let pX := bufPtr + BitVec.ofNat 64 (8 * offX); let pY := bufPtr + BitVec.ofNat 64 (8 * offY)
  let pLp := bufPtr + BitVec.ofNat 64 (8 * offLp); let pLn := bufPtr + BitVec.ofNat 64 (8 * offLn)
  let pRho := bufPtr + BitVec.ofNat 64 (8 * offRho); let pLo := bufPtr + BitVec.ofNat 64 (8 * offLo)
  let pHi := bufPtr + BitVec.ofNat 64 (8 * offHi)
  fsteps_straight
  refine head_wp_store (val := nW) rfl rfl (prob_st_u64_0 hmOut) fun m1 hm1 => ?_
  fsteps_straight
  refine head_wp_store (val := pW) rfl rfl (prob_st_u64 1 (by decide) hm1) fun m2 hm2 => ?_
  have hm2' : (BwenProbMem probOutPtr { ps0 with n := nW, p := pW } ⋆
      (array64 bufPtr pws ⋆ R)) m2 := hm2
  fsteps_straight
  refine head_wp_store (val := ngW) rfl rfl (prob_st_u64 2 (by decide) hm2') fun m3 hm3 => ?_
  have hm3' : (BwenProbMem probOutPtr { ps0 with n := nW, p := pW, nGroups := ngW } ⋆
      (array64 bufPtr pws ⋆ R)) m3 := hm3
  fsteps_straight
  refine head_wp_store (val := pX) (by exact hCore.1) rfl (prob_st_u64 3 (by decide) hm3')
    fun m4 hm4 => ?_
  have hm4' : (BwenProbMem probOutPtr { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX } ⋆
      (array64 bufPtr pws ⋆ R)) m4 := hm4
  fsteps_straight
  refine head_wp_store (val := pY) (by exact hCore.2.1) rfl (prob_st_u64 4 (by decide) hm4')
    fun m5 hm5 => ?_
  have hm5' : (BwenProbMem probOutPtr
      { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX, pY := pY } ⋆
      (array64 bufPtr pws ⋆ R)) m5 := hm5
  fsteps_straight
  refine head_wp_store (val := pLp) (by exact hCore.2.2.1) rfl (prob_st_u64 5 (by decide) hm5')
    fun m6 hm6 => ?_
  have hm6' : (BwenProbMem probOutPtr
      { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX, pY := pY, pLamPos := pLp } ⋆
      (array64 bufPtr pws ⋆ R)) m6 := hm6
  fsteps_straight
  refine head_wp_store (val := pLn) (by exact hCore.2.2.2.1) rfl (prob_st_u64 6 (by decide) hm6')
    fun m7 hm7 => ?_
  have hm7' : (BwenProbMem probOutPtr
      { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX, pY := pY, pLamPos := pLp,
                 pLamNeg := pLn } ⋆ (array64 bufPtr pws ⋆ R)) m7 := hm7
  fsteps_straight
  refine head_wp_store (val := pRho) (by exact hCore.2.2.2.2.1) rfl (prob_st_u64 7 (by decide) hm7')
    fun m8 hm8 => ?_
  have hm8' : (BwenProbMem probOutPtr
      { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX, pY := pY, pLamPos := pLp,
                 pLamNeg := pLn, pRho := pRho } ⋆ (array64 bufPtr pws ⋆ R)) m8 := hm8
  fsteps_straight
  refine head_wp_store (val := pLo) (by exact hCore.2.2.2.2.2.1) rfl
    (prob_st_u64 8 (by decide) hm8') fun m9 hm9 => ?_
  have hm9' : (BwenProbMem probOutPtr
      { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX, pY := pY, pLamPos := pLp,
                 pLamNeg := pLn, pRho := pRho, pLo := pLo } ⋆ (array64 bufPtr pws ⋆ R)) m9 := hm9
  fsteps_straight
  refine head_wp_store (val := pHi) (by exact hCore.2.2.2.2.2.2.1) rfl
    (prob_st_u64 9 (by decide) hm9') fun m10 hm10 => ?_
  let ps10 : BwenProbStruct :=
    { ps0 with n := nW, p := pW, nGroups := ngW, pX := pX, pY := pY, pLamPos := pLp,
               pLamNeg := pLn, pRho := pRho, pLo := pLo, pHi := pHi }
  have hm10' : (BwenProbMem probOutPtr ps10 ⋆ (array64 bufPtr pws ⋆ R)) m10 := hm10
  fsteps_straight
  refine wp_join_group (ts := [i64]) (fun _ m' => ∃ ps',
      ParsedProbLayout bufPtr pws ps' (dsProbBufsOfWords pws n p ng) ∧
      (BwenProbMem probOutPtr ps' ⋆ (array64 bufPtr pws ⋆ R)) m')
    (fun _ _ m' ⟨ps', hLay, hm'⟩ => head_wp_ret rfl (hFinish ps' m' hLay hm'))
    (fun _ hJ => ?_)
  c0_hsplit_nobound
  · have hngPos : ng > 0 := hc
    have hGrp := bwenProb_ptrs_grp bufPtr nW pW ngW (Nat.le_trans hngP hpM)
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    let pGp := bufPtr + BitVec.ofNat 64 (8 * offGp)
    let pGk := bufPtr + BitVec.ofNat 64 (8 * offGk)
    let pGw := bufPtr + BitVec.ofNat 64 (8 * offGw)
    fsteps_straight
    refine head_wp_store (val := pGp) (by exact hCore.2.2.2.2.2.2.2) rfl
      (prob_st_u64 10 (by decide) hm10') fun m11 hm11 => ?_
    have hm11' : (BwenProbMem probOutPtr { ps10 with pGroupPtr := pGp } ⋆
        (array64 bufPtr pws ⋆ R)) m11 := hm11
    c0_hfast_nobound
    refine head_wp_store (val := pGk) (by exact hGrp.1) rfl
      (prob_st_u64 11 (by decide) hm11') fun m12 hm12 => ?_
    have hm12' : (BwenProbMem probOutPtr { ps10 with pGroupPtr := pGp, pGroupKind := pGk } ⋆
        (array64 bufPtr pws ⋆ R)) m12 := hm12
    c0_hfast_nobound
    refine head_wp_store (val := pGw) (by exact hGrp.2) rfl
      (prob_st_u64 12 (by decide) hm12') fun m13 hm13 => ?_
    let ps' : BwenProbStruct :=
      ⟨nW, pW, ngW, pX, pY, pLp, pLn, pRho, pLo, pHi, pGp, pGk, pGw⟩
    exact head_wp_jump rfl rfl (hJ (_, ()) m13 ⟨ps', ⟨hpwsGe8, hMag, hVer, hFlg, rfl, rfl, rfl,
      hn1, hnM, hp1, hpM, hngP, hszEq, htotNat,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl,
        (by simp only [dsProbBufsOfWords, hngPos, ↓reduceIte]; rfl),
        (by simp only [dsProbBufsOfWords, hngPos, ↓reduceIte]; rfl),
        (by simp only [dsProbBufsOfWords, hngPos, ↓reduceIte]; rfl)⟩,
      fun h0 => absurd h0 (Nat.ne_of_gt hngPos)⟩, hm13⟩)
  · have hng0 : ng = 0 := Nat.eq_zero_of_not_pos hc
    fsteps_straight
    refine head_wp_store (val := 0#64) rfl rfl (prob_st_u64 10 (by decide) hm10')
      fun m11 hm11 => ?_
    have hm11' : (BwenProbMem probOutPtr { ps10 with pGroupPtr := 0#64 } ⋆
        (array64 bufPtr pws ⋆ R)) m11 := hm11
    fsteps_straight
    refine head_wp_store (val := 0#64) rfl rfl (prob_st_u64 11 (by decide) hm11')
      fun m12 hm12 => ?_
    have hm12' : (BwenProbMem probOutPtr { ps10 with pGroupPtr := 0#64, pGroupKind := 0#64 } ⋆
        (array64 bufPtr pws ⋆ R)) m12 := hm12
    fsteps_straight
    refine head_wp_store (val := 0#64) rfl rfl (prob_st_u64 12 (by decide) hm12')
      fun m13 hm13 => ?_
    let ps' : BwenProbStruct :=
      ⟨nW, pW, ngW, pX, pY, pLp, pLn, pRho, pLo, pHi, 0#64, 0#64, 0#64⟩
    exact head_wp_jump rfl rfl (hJ (_, ()) m13 ⟨ps', ⟨hpwsGe8, hMag, hVer, hFlg, rfl, rfl, rfl,
      hn1, hnM, hp1, hpM, hngP, hszEq, htotNat,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun hpos => absurd (hng0 ▸ (show ng > 0 from hpos)) (Nat.not_lt_zero _),
      fun _ => ⟨rfl, rfl, rfl⟩⟩, hm13⟩)

/-! ## 3. `bwen_ds_validate_meta_wp`, `bwen_ds_validate_col_meta_wp`, `bwen_ds_coord_reg_hi_wp` -/

private def DsValMetaGrpInv (pb : ProbBufs) (pN ngN : Nat) : BitVec 64 × PUnit → Prop :=
  fun (g, ()) =>
    g.toNat ≤ ngN ∧
    ∀ k : Fin ngN, k.val < g.toNat →
      (pb.gPtrWs.getD k.val 0#32).toNat < (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ∧
      (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ≤ pN ∧
      (decodeBlockKind (pb.gKindWs.getD k.val 0#32).toNat).isSome = true ∧
      f64IsFinite (pb.gWws.getD k.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.gWws.getD k.val 0#64)

private theorem dsValMetaGrpInv_step {pb : ProbBufs} {pN ngN : Nat} {g : BitVec 64}
    (hpM : pN ≤ bwenMaxDim) (hngLe : ngN ≤ pN)
    (hgpL : pb.gPtrWs.length = ngN + 1) (hgkL : pb.gKindWs.length = ngN)
    (hgwL : pb.gWws.length = ngN)
    (hgLt : g.toNat < ngN)
    (hPrev : DsValMetaGrpInv pb pN ngN (g, ()))
    (hlt : (pb.gPtrWs[g.toNat]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hgLt) hgpL.symm)).toNat <
      (pb.gPtrWs[g.toNat + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hgLt) hgpL.symm)).toNat)
    (hleP : (pb.gPtrWs[g.toNat + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hgLt) hgpL.symm)).toNat ≤
      pN)
    (hkd : (pb.gKindWs[g.toNat]'(hgkL ▸ hgLt)).toNat ≤ 2)
    (hgwFin : (pb.gWws[g.toNat]'(hgwL ▸ hgLt) &&& 9218868437227405312#64) ≠
      9218868437227405312#64)
    (hgwGe : fcmpLeaf .ge .d (pb.gWws[g.toNat]'(hgwL ▸ hgLt)) 0#64 = true) :
    DsValMetaGrpInv pb pN ngN (g + 1, ()) := by
  obtain ⟨hg1, _, hg1Le⟩ := step64_nat hgLt hngLe hpM
  refine ⟨hg1Le, fun k hk => ?_⟩
  rw [hg1] at hk
  by_cases hkg : k.val < g.toNat
  · exact hPrev.2 k hkg
  · have hkeq : k.val = g.toNat := eq_of_lt_succ_not_lt hk hkg
    rw [hkeq]
    have hgpA := getElem_eq_getD pb.gPtrWs 0#32
      (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hgLt) hgpL.symm) rfl
    have hgpB := getElem_eq_getD pb.gPtrWs 0#32
      (Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hgLt) hgpL.symm) rfl
    have hgkA := getElem_eq_getD pb.gKindWs 0#32 (hgkL ▸ hgLt) rfl
    have hgwA := getElem_eq_getD pb.gWws 0#64 (hgwL ▸ hgLt) rfl
    rw [hgpA, hgpB] at hlt; rw [hgpB] at hleP; rw [hgkA] at hkd
    have hgwF := hgwA ▸ (f64IsFinite_iff_expMask (pb.gWws[g.toNat]'(hgwL ▸ hgLt))).mpr hgwFin
    exact ⟨hlt, hleP, decodeBlockKind_isSome_of_le_two hkd, hgwF,
      (fcmpLeaf_ge_zero_iff hgwF).mp (hgwA ▸ hgwGe)⟩

private c0_subexpr! dsValMetaGrpSub from bwen_ds_validate_meta_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, entry]

private def DsValMetaGrpOk (ps : BwenProbStruct) (pb : ProbBufs) : Prop :=
  ps.nGroups.toNat ≤ ps.p.toNat ∧
  (ps.nGroups.toNat > 0 →
    ps.pGroupPtr ≠ 0#64 ∧ ps.pGroupKind ≠ 0#64 ∧ ps.pGroupW ≠ 0#64 ∧
    pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
    pb.gKindWs.length = ps.nGroups.toNat ∧
    pb.gWws.length = ps.nGroups.toNat ∧
    (pb.gPtrWs.getD 0 0#32).toNat = 0 ∧
    (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat ∧
    ∀ g : Fin ps.nGroups.toNat,
      (pb.gPtrWs.getD g.val 0#32).toNat < (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ∧
      (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ≤ ps.p.toNat ∧
      (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).isSome = true ∧
      f64IsFinite (pb.gWws.getD g.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.gWws.getD g.val 0#64))

private theorem ds_val_meta_grp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {J : Cont []}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hpM : ps.p.toNat ≤ bwenMaxDim)
    (hgL : ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat)
    (hm : (ProbMem probPtr ps pb ⋆ R) mem)
    (hRetF : Q (false, ()) mem)
    (hRetOk : DsValMetaGrpOk ps pb → J () mem) :
    wp Γ Q X (dsValMetaGrpSub probPtr ps.p (J, ())) mem := by
  dsimp only [dsValMetaGrpSub]
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 2 (by decide) hm) ?_
  c0_hsplit_nobound
  · have hngPos : ps.nGroups.toNat > 0 := hc
    have hngNe : ps.nGroups ≠ 0#64 := fun h => by rw [h] at hngPos; cases hngPos
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 2 (by decide) hm) ?_
    c0_hsplit_nobound
    · exact head_wp_ret rfl hRetF
    have hngLe : ps.nGroups.toNat ≤ ps.p.toNat := Nat.not_lt.mp hc
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 10 (by decide) hm) ?_
    c0_hsplit_nobound
    · exact head_wp_ret rfl hRetF
    have hpp0 : ps.pGroupPtr ≠ 0#64 := hc
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 11 (by decide) hm) ?_
    c0_hsplit_nobound
    · exact head_wp_ret rfl hRetF
    have hpk0 : ps.pGroupKind ≠ 0#64 := hc
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 12 (by decide) hm) ?_
    c0_hsplit_nobound
    · exact head_wp_ret rfl hRetF
    have hpw0 : ps.pGroupW ≠ 0#64 := hc
    obtain ⟨hgpL, hgkL, hgwL⟩ := hgL hngPos hngLe
    have h0Gp : 0 < pb.gPtrWs.length := hgpL ▸ Nat.succ_pos _
    have hLastGp : ps.nGroups.toNat < pb.gPtrWs.length := hgpL ▸ Nat.lt_succ_self _
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 10 (by decide) hm) ?_
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_gPtr (g := 0#64) hngNe h0Gp hm) ?_
    c0_hsplit_nobound
    · exact head_wp_ret rfl hRetF
    have hgp0 : (pb.gPtrWs.getD 0 0#32).toNat = 0 := by
      rw [← getElem_eq_getD pb.gPtrWs 0#32 h0Gp rfl]
      have h1 := congrArg BitVec.toNat hc; rwa [setWidth64_toNat_32] at h1
    refine wp_loop_inv_same (ts := [i64])
      (DsValMetaGrpInv pb ps.p.toNat ps.nGroups.toNat)
      (fun (g, ()) => ps.nGroups.toNat - g.toNat)
      (fun Jg hJg => head_wp_jump rfl rfl (hJg (0#64, ())
        ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩))
      (fun Jg (g, ()) hinvG ihG => ?_)
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 2 (by decide) hm) ?_
    c0_hsplit_nobound
    · have hgLt : g.toNat < ps.nGroups.toNat := hc
      have hgP0 : g.toNat < pb.gPtrWs.length :=
        Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hgLt) hgpL.symm
      have hg1Eq : (g + 1#64).toNat = g.toNat + 1 := (step64_nat hgLt hngLe hpM).1
      have hgP1 : (g + 1#64).toNat < pb.gPtrWs.length :=
        hg1Eq ▸ Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hgLt) hgpL.symm
      have hgK : g.toNat < pb.gKindWs.length := hgkL ▸ hgLt
      have hgW : g.toNat < pb.gWws.length := hgwL ▸ hgLt
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_hdr 10 (by decide) hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_gPtr hngNe hgP0 hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_hdr 10 (by decide) hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_gPtr hngNe hgP1 hm) ?_
      c0_hsplit_nobound
      rotate_left
      · exact head_wp_ret rfl hRetF
      have hMod32 : ∀ x : BitVec 32, x.toNat % 18446744073709551616 = x.toNat := fun x =>
        Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
      have hG1Mod : (g.toNat + 1) % 18446744073709551616 = g.toNat + 1 := by
        rw [← hg1Eq]; exact Nat.mod_eq_of_lt (g + 1#64).isLt
      have hlt : (pb.gPtrWs[g.toNat]'hgP0).toNat <
          (pb.gPtrWs[g.toNat + 1]'(hg1Eq ▸ hgP1)).toNat := by
        simp only [hMod32, hG1Mod] at hc; exact hc
      c0_hsplit_nobound
      · exact head_wp_ret rfl hRetF
      have hleP : (pb.gPtrWs[g.toNat + 1]'(hg1Eq ▸ hgP1)).toNat ≤ ps.p.toNat := by
        have h := Nat.not_lt.mp hc
        simp only [hMod32, hG1Mod] at h; exact h
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_hdr 11 (by decide) hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_gKind hngNe hgK hm) ?_
      c0_hsplit_nobound
      · exact head_wp_ret rfl hRetF
      have hkd : (pb.gKindWs[g.toNat]'hgK).toNat ≤ 2 := Nat.not_lt.mp hc
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_hdr 12 (by decide) hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_gW hngNe hgW hm) ?_
      c0_hsplit_nobound
      rotate_left
      · exact head_wp_ret rfl hRetF
      have hgwFin := hc
      c0_hsplit_nobound
      rotate_left
      · exact head_wp_ret rfl hRetF
      have hgwGe := hc
      fsteps_straight
      exact ihG (g + 1#64, ()) (step64_nat hgLt hngLe hpM).2.1
        (dsValMetaGrpInv_step hpM hngLe hgpL hgkL hgwL hgLt hinvG hlt hleP hkd hgwFin hgwGe)
    · have hgEq : g.toNat = ps.nGroups.toNat := Nat.le_antisymm hinvG.1 (Nat.not_lt.mp hc)
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_hdr 10 (by decide) hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_hdr 2 (by decide) hm) ?_
      fsteps_straight
      refine head_wp_load rfl (probMem_ld_gPtr hngNe hLastGp hm) ?_
      c0_hsplit_nobound
      · exact head_wp_ret rfl hRetF
      have hgpLast : (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat := by
        rw [← getElem_eq_getD pb.gPtrWs 0#32 hLastGp rfl]
        have h1 := congrArg BitVec.toNat hc; rwa [setWidth64_toNat_32] at h1
      exact head_wp_jump rfl rfl (hRetOk ⟨hngLe, fun _ =>
        ⟨hpp0, hpk0, hpw0, hgpL, hgkL, hgwL, hgp0, hgpLast,
         fun k => hinvG.2 k (hgEq.symm ▸ k.isLt)⟩⟩)
  · have hng0 : ps.nGroups.toNat = 0 := Nat.eq_zero_of_not_pos hc
    exact head_wp_jump rfl rfl (hRetOk ⟨hng0.symm ▸ Nat.zero_le _,
      fun hpos => absurd (hng0 ▸ hpos) (Nat.not_lt_zero _)⟩)

public theorem bwen_ds_validate_meta_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsValidateMetaSpec xs m Q X →
      Func.wp Γ bwen_ds_validate_meta_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  dsimp only [Func.wp, bwen_ds_validate_meta_body]
  c0_hsplit_nobound
  · subst hc; exact head_wp_ret rfl (hNull rfl)
  obtain ⟨ps, pb, R, hm, hLens, hQ⟩ := hNonNull hc
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr0 hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 1 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hn1 : 1 ≤ ps.n.toNat := pos_of_ne0 hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hp1 : 1 ≤ ps.p.toNat := pos_of_ne0 hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hnM : ps.n.toNat ≤ bwenMaxDim := Nat.not_lt.mp hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hpM : ps.p.toNat ≤ bwenMaxDim := Nat.not_lt.mp hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 3 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hpx : ps.pX ≠ 0#64 := hc
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 4 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hpy : ps.pY ≠ 0#64 := hc
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 5 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hplp : ps.pLamPos ≠ 0#64 := hc
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 6 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hpln : ps.pLamNeg ≠ 0#64 := hc
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 7 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hprho : ps.pRho ≠ 0#64 := hc
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 8 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hplo : ps.pLo ≠ 0#64 := hc
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 9 (by decide) hm) ?_
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRetF
  have hphi : ps.pHi ≠ 0#64 := hc
  obtain ⟨hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL⟩ := hLens hnM hpM
  refine wp_loop_inv_same (ts := [i64])
    (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
      ∀ k, k < i.toNat → f64IsFinite (pb.yWs.getD k 0#64) = true)
    (fun (i, ()) => ps.n.toNat - i.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl (hJ1 (0#64, ())
      ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩))
    (fun J1 (i, ()) ⟨hiLe, hyFin⟩ ih1 => ?_)
  c0_hsplit_nobound
  · have hiLt : i.toNat < ps.n.toNat := hc
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 4 (by decide) hm) ?_
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_y (hyL ▸ hiLt) hm) ?_
    c0_hsplit_nobound
    · fsteps_straight
      exact ih1 (i + 1#64, ()) (step64_nat hiLt (Nat.le_refl _) hnM).2.1
        (fin_loop_step hnM hyL hiLt hyFin hc)
    · exact head_wp_ret rfl hRetF
  · have hiEq : i.toNat = ps.n.toNat := Nat.le_antisymm hiLe (Nat.not_lt.mp hc)
    refine wp_join_same (ts := []) (fun _ => DsValMetaGrpOk ps pb)
      (fun _ _ ⟨hngLe, hGrps⟩ => head_wp_ret rfl (hQ true fun _ =>
        ⟨hn1, hnM, hp1, hpM, hngLe, hpx, hpy, hplp, hpln, hprho, hplo, hphi,
         hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
         fun k => hyFin k.val (hiEq.symm ▸ k.isLt), hGrps⟩))
      (fun J hJ => ds_val_meta_grp_wp hpM hgL hm hRetF (fun hok => hJ () hok))

public theorem bwen_ds_validate_col_meta_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsValidateColMetaSpec xs m Q X →
      Func.wp Γ bwen_ds_validate_col_meta_body xs m Q X := by
  rintro ⟨probPtr, j, bj, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hQ⟩
  dsimp only [Func.wp, bwen_ds_validate_col_meta_body]
  obtain ⟨_, _, _, hlpL, hlnL, hrhoL, hloL, hhiL⟩ := val_meta_lens hMeta
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hjLp : j.toNat < pb.lpWs.length := hlpL ▸ hjLt
  have hjLn : j.toNat < pb.lnWs.length := hlnL ▸ hjLt
  have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLt
  have hjLo : j.toNat < pb.loWs.length := hloL ▸ hjLt
  have hjHi : j.toNat < pb.hiWs.length := hhiL ▸ hjLt
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 5 (by decide) hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_lp hjLp hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 6 (by decide) hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_ln hjLn hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 7 (by decide) hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_rho hjRh hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 8 (by decide) hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_lo hjLo hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr 9 (by decide) hm) ?_
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hi hjHi hm) ?_
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hlpM := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hlpGe := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hlnM := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hlnGe := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hrhM := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hrhGe := hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRetF
  have hloNn := hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRetF
  have hhiNn := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hlhLe := hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRetF
  have hlNeP := hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRetF
  have hhNeN := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hbjM := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hlbLe := hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_ret rfl hRetF
  have hbhLe := hc
  refine head_wp_ret rfl ?_
  have glp := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
  have gln := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
  have grh := getElem_eq_getD pb.rhoWs 0#64 hjRh rfl
  have glo := getElem_eq_getD pb.loWs 0#64 hjLo rfl
  have ghi := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
  have hlpF := glp ▸ (f64IsFinite_iff_expMask (pb.lpWs[j.toNat]'hjLp)).mpr hlpM
  have hlnF := gln ▸ (f64IsFinite_iff_expMask (pb.lnWs[j.toNat]'hjLn)).mpr hlnM
  have hrhF := grh ▸ (f64IsFinite_iff_expMask (pb.rhoWs[j.toNat]'hjRh)).mpr hrhM
  have hbjF := (f64IsFinite_iff_expMask bj).mpr hbjM
  have hlpNN := (fcmpLeaf_ge_zero_iff hlpF).mp (glp ▸ hlpGe)
  have hlnNN := (fcmpLeaf_ge_zero_iff hlnF).mp (gln ▸ hlnGe)
  have hrhNN := (fcmpLeaf_ge_zero_iff hrhF).mp (grh ▸ hrhGe)
  obtain ⟨loO, hiO, hdl, hdh, hob⟩ := lo_hi_decoded_of_checks
    (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
    (glo ▸ hloNn) (ghi ▸ hhiNn)
    (glo ▸ ghi ▸ hlhLe) (glo ▸ hlNeP) (ghi ▸ hhNeN)
  obtain ⟨hloS, hhiS⟩ := loSat_hiSat_of_fcmp hbjF hdl hdh (glo ▸ hlbLe) (ghi ▸ hbhLe)
  exact hQ true fun _ =>
    ⟨⟨hlpF, hlpNN, hlnF, hlnNN, hrhF, hrhNN, loO, hiO, hdl, hdh, hob⟩,
     ⟨hbjF, loO, hiO, hdl, hdh, hloS, hhiS⟩⟩

public theorem bwen_ds_coord_reg_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenDsCoordRegHiSpec xs m Q X →
      Func.wp Γ bwen_ds_coord_reg_hi_body xs m Q X := by
  rintro ⟨probPtr, j, bj, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, _hCol, hbjF, hQ⟩
  dsimp only [Func.wp, bwen_ds_coord_reg_hi_body]
  obtain ⟨_, _, _, hlpL, hlnL, hrhoL, _, _⟩ := val_meta_lens hMeta
  have hjLp : j.toNat < pb.lpWs.length := hlpL ▸ hjLt
  have hjLn : j.toNat < pb.lnWs.length := hlnL ▸ hjLt
  have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLt
  have glp := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
  have gln := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
  have grh := getElem_eq_getD pb.rhoWs 0#64 hjRh rfl
  have hz0 : f64ValRat 0#64 = 0 := f64ValRat_zero
  refine wp_join_same (ts := [f64])
    (fun (r1, ()) => f64IsFinite r1 = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
        P.lamPos ⟨j.toNat, hj⟩ * ratPosPart (f64ValRat bj) +
          P.lamNeg ⟨j.toNat, hj⟩ * ratNegPart (f64ValRat bj) ≤ f64ValRat r1)
    (fun _ (r1, ()) hr1 => ?_)
    (fun J hJ => ?_)
  · refine wp_join_same (ts := [f64])
      (fun (rFin, ()) => f64IsFinite rFin = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
          P.penCoord ⟨j.toNat, hj⟩ (f64ValRat bj) ≤ f64ValRat rFin)
      (fun _ (rFin, ()) hrFin => head_wp_ret rfl (hQ rFin hrFin))
      (fun J2 hJ2 => ?_)
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 7 (by decide) hm) ?_
    fsteps_straight
    refine head_wp_load rfl (probMem_ld_rho hjRh hm) ?_
    c0_hsplit_nobound
    · c0_hsplit_nobound
      · refine head_wp_call (vs := (bj, bj, ())) rfl (hMulHi _ mem _ X fun b2 hb2 => ?_)
        fsteps_straight
        refine head_wp_load rfl (probMem_ld_hdr 7 (by decide) hm) ?_
        fsteps_straight
        refine head_wp_load rfl (probMem_ld_rho hjRh hm) ?_
        refine head_wp_call (vs := (pb.rhoWs[j.toNat]'hjRh, b2, ())) rfl
          (hMulHi _ mem _ X fun rb2 hrb2 => ?_)
        refine head_wp_call (vs := (4602678819172646912#64, rb2, ())) rfl
          (hMulHi _ mem _ X fun hrb hhrb => ?_)
        refine head_wp_call (vs := (r1, hrb, ())) rfl
          (hAddHi _ mem _ X fun rTot hrTot =>
            head_wp_jump rfl rfl (hJ2 (rTot, ()) fun hF P hVal hj => ?_))
        obtain ⟨hr1F, hhrbF, hadd⟩ := hrTot hF
        obtain ⟨_, hrb2F, h1⟩ := hhrb hhrbF
        obtain ⟨_, hb2F, h2⟩ := hrb2 hrb2F
        obtain ⟨_, _, h3⟩ := hb2 hb2F
        have hCj := val_prob_col hVal ⟨j.toNat, hj⟩
        have hrhoEq : f64ValRat (pb.rhoWs[j.toNat]'hjRh) = P.rho ⟨j.toNat, hj⟩ := by
          rw [grh]; exact hCj.2.2.2.2.2.1
        rw [f64ValRat_half] at h1; rw [hrhoEq] at h2
        have hm1 := Rat.mul_le_mul_of_nonneg_left h3 (P.hrho ⟨j.toNat, hj⟩)
        have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm1 h2)
          (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
        have hQ2 : (P.rho ⟨j.toNat, hj⟩ / 2) * ratSq (f64ValRat bj) ≤ f64ValRat hrb := by
          unfold ratSq; rw [rat_div2_mul_eq]; exact Rat.le_trans hm2 h1
        unfold UnifiedProb.penCoord
        exact Rat.le_trans (rat_add_le_add (hr1 hr1F P hVal hj) hQ2) hadd
      · refine head_wp_jump rfl rfl (hJ2 (r1, ()) fun hF P hVal hj => ?_)
        have hb0 : f64ValRat bj = 0 := by
          by_cases h0 : f64ValRat bj = 0
          · exact h0
          · exact absurd (hc.symm.trans ((fcmpLeaf_ne_zero_iff hbjF).mpr h0)) Bool.false_ne_true
        have hL1 := hr1 hF P hVal hj
        unfold UnifiedProb.penCoord ratSq
        rw [hb0, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]; rwa [hb0] at hL1
    · refine head_wp_jump rfl rfl (hJ2 (r1, ()) fun hF P hVal hj => ?_)
      have hCj := val_prob_col hVal ⟨j.toNat, hj⟩
      have hr0 : P.rho ⟨j.toNat, hj⟩ = 0 :=
        rat_eq_zero_of_fcmp_gt_false (grh ▸ hCj.2.2.2.2.1) (grh ▸ hCj.2.2.2.2.2.1)
          (P.hrho ⟨j.toNat, hj⟩) hc
      have hL1 := hr1 hF P hVal hj
      unfold UnifiedProb.penCoord
      rw [hr0, Rat.div_def, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]; exact hL1
  · refine wp_join_same (ts := []) (fun _ => fcmpLeaf .gt .d bj 0#64 = true →
      fcmpLeaf .gt .d (pb.lpWs[j.toNat]'hjLp) 0#64 = false)
      (fun _ _ hElse => ?_) (fun Jelse hJelse => ?_)
    · refine wp_join_same (ts := [f64])
        (fun (r1, ()) => f64IsFinite r1 = true →
          ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
            P.lamPos ⟨j.toNat, hj⟩ * ratPosPart (f64ValRat bj) +
              P.lamNeg ⟨j.toNat, hj⟩ * ratNegPart (f64ValRat bj) ≤ f64ValRat r1)
        (fun _ (r1, ()) hr1 => head_wp_jump rfl rfl (hJ (r1, ()) hr1))
        (fun J2 hJ2 => ?_)
      c0_hsplit_nobound
      · have hneg : f64ValRat bj < 0 := (fcmpLeaf_lt_zero_iff hbjF).mp hc
        fsteps_straight
        refine head_wp_load rfl (probMem_ld_hdr 6 (by decide) hm) ?_
        fsteps_straight
        refine head_wp_load rfl (probMem_ld_ln hjLn hm) ?_
        c0_hsplit_nobound
        · fsteps_straight
          refine head_wp_load rfl (probMem_ld_hdr 6 (by decide) hm) ?_
          fsteps_straight
          refine head_wp_load rfl (probMem_ld_ln hjLn hm) ?_
          fsteps_straight
          refine head_wp_call (vs := (pb.lnWs[j.toNat]'hjLn, bj ^^^ 9223372036854775808#64, ())) rfl
            (hMulHi _ mem _ X fun m1 hm1 => ?_)
          refine head_wp_call (vs := (0#64, m1, ())) rfl
            (hAddHi _ mem _ X fun r1 hr1 =>
              head_wp_jump rfl rfl (hJ2 (r1, ()) fun hr1F P hVal hj => ?_))
          have hCj := val_prob_col hVal ⟨j.toNat, hj⟩
          obtain ⟨_, hm1F, hadd⟩ := hr1 hr1F
          obtain ⟨_, _, hmul⟩ := hm1 hm1F
          rw [show f64ValRat (pb.lnWs[j.toNat]'hjLn) = P.lamNeg ⟨j.toNat, hj⟩ from
            gln ▸ hCj.2.2.2.1, f64ValRat_neg] at hmul
          dsimp only at hadd; rw [hz0, Rat.zero_add] at hadd
          rw [ratPosPart_of_neg hneg, ratNegPart_of_neg hneg, Rat.mul_zero, Rat.zero_add]
          exact Rat.le_trans hmul hadd
        · refine head_wp_jump rfl rfl (hJ2 (0#64, ()) fun _ P hVal hj => ?_)
          have hCj := val_prob_col hVal ⟨j.toNat, hj⟩
          have hln0 : P.lamNeg ⟨j.toNat, hj⟩ = 0 :=
            rat_eq_zero_of_fcmp_gt_false (gln ▸ hCj.2.2.1) (gln ▸ hCj.2.2.2.1)
              (P.hlamNeg ⟨j.toNat, hj⟩) hc
          rw [hz0, hln0, ratPosPart_of_neg hneg, ratNegPart_of_neg hneg,
            Rat.mul_zero, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
      · refine head_wp_jump rfl rfl (hJ2 (0#64, ()) fun _ P hVal hj => ?_)
        by_cases hgt : fcmpLeaf .gt .d bj 0#64 = true
        · have hpos : 0 < f64ValRat bj := (fcmpLeaf_gt_zero_iff hbjF).mp hgt
          have hCj := val_prob_col hVal ⟨j.toNat, hj⟩
          have hlp0 : P.lamPos ⟨j.toNat, hj⟩ = 0 :=
            rat_eq_zero_of_fcmp_gt_false (glp ▸ hCj.1) (glp ▸ hCj.2.1)
              (P.hlamPos ⟨j.toNat, hj⟩) (hElse hgt)
          rw [hz0, hlp0, ratPosPart_of_pos hpos, ratNegPart_of_pos hpos,
            Rat.zero_mul, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
        · have hb0 : f64ValRat bj = 0 := rat_eq_zero_of_not_pos_not_neg
            (fun hp => hgt ((fcmpLeaf_gt_zero_iff hbjF).mpr hp))
            (fun hn => Bool.false_ne_true (hc.symm.trans ((fcmpLeaf_lt_zero_iff hbjF).mpr hn)))
          rw [hz0, hb0, ratPosPart_zero, ratNegPart_zero,
            Rat.mul_zero, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
    · c0_hsplit_nobound
      · have hpos : 0 < f64ValRat bj := (fcmpLeaf_gt_zero_iff hbjF).mp hc
        fsteps_straight
        refine head_wp_load rfl (probMem_ld_hdr 5 (by decide) hm) ?_
        fsteps_straight
        refine head_wp_load rfl (probMem_ld_lp hjLp hm) ?_
        c0_hsplit_nobound
        · fsteps_straight
          refine head_wp_load rfl (probMem_ld_hdr 5 (by decide) hm) ?_
          fsteps_straight
          refine head_wp_load rfl (probMem_ld_lp hjLp hm) ?_
          refine head_wp_call (vs := (pb.lpWs[j.toNat]'hjLp, bj, ())) rfl
            (hMulHi _ mem _ X fun m1 hm1 => ?_)
          refine head_wp_call (vs := (0#64, m1, ())) rfl
            (hAddHi _ mem _ X fun r1 hr1 =>
              head_wp_jump rfl rfl (hJ (r1, ()) fun hr1F P hVal hj => ?_))
          have hCj := val_prob_col hVal ⟨j.toNat, hj⟩
          obtain ⟨_, hm1F, hadd⟩ := hr1 hr1F
          obtain ⟨_, _, hmul⟩ := hm1 hm1F
          rw [show f64ValRat (pb.lpWs[j.toNat]'hjLp) = P.lamPos ⟨j.toNat, hj⟩ from glp ▸ hCj.2.1]
            at hmul
          dsimp only at hadd; rw [hz0, Rat.zero_add] at hadd
          rw [ratPosPart_of_pos hpos, ratNegPart_of_pos hpos, Rat.mul_zero, Rat.add_zero]
          exact Rat.le_trans hmul hadd
        · exact head_wp_jump rfl rfl (hJelse () fun _ => hc)
      · exact head_wp_jump rfl rfl (hJelse () fun h =>
          absurd (h.symm.trans hc) Bool.false_ne_true.symm)

/-! ## 4. `bwen_ds_setup_dual_ctx_wp`, `bwen_ds_dual_fit_lo_wp`, `bwen_ds_enclose_{col,cache}_wp`,
`bwen_ds_finalize_gap_wp` -/

private theorem dualCtxSound_of_bounds {n : Nat} {thetaWs : List (BitVec 64)}
    {out1 : BwenDsOutStruct}
    {hi' tauHi nuHi denomLo coeffHi nEta etaN oneMcLo inv1mcHi ctHi : BitVec 64}
    (hnM : n ≤ bwenMaxDim) (hthL : thetaWs.length = n)
    (hthAll : ∀ i : Fin n, f64IsFinite (thetaWs.getD i.val 0#64) = true)
    (hnormLe : normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) ≤ f64ValRat hi')
    (htauF : f64IsFinite tauHi = true) (hinvF : f64IsFinite inv1mcHi = true)
    (hetaNF : f64IsFinite etaN = true) (hctF : f64IsFinite ctHi = true)
    (hdenPos : 0 < f64ValRat denomLo) (h1mcPos : 0 < f64ValRat oneMcLo)
    (htauNN : 0 ≤ f64ValRat tauHi) (htauSq : f64ValRat hi' ≤ ratSq (f64ValRat tauHi))
    (hinvLe : f64ValRat (4607182418800017408 : BitVec 64) / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi)
    (hctLe : f64ValRat coeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hcoeffLe : f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi)
    (hetaNLe : f64ValRat nEta / f64ValRat denomLo ≤ f64ValRat etaN)
    (hnuLe : f64ValRat (f64OfInt (n : Int)) * f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat nuHi)
    (hdenLe : f64ValRat denomLo ≤ f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi)
    (hnEtaLe : f64ValRat (f64OfInt (n : Int)) * f64ValRat 1#64 ≤ f64ValRat nEta)
    (h1mcLe : f64ValRat oneMcLo ≤ f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi) :
    DualCtxSound n thetaWs { out1 with inv_1mc_hi := inv1mcHi, ct_hi := ctHi, eta_n := etaN } := by
  have hnfExact := uitofp64_exact_lt_2_53 n (Nat.lt_of_le_of_lt hnM (by decide))
  rw [hnfExact.2, f64ValRat_u64] at hnuLe
  rw [hnfExact.2, f64ValRat_ivEta] at hnEtaLe
  have h1Eq : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  rw [h1Eq] at hdenLe h1mcLe hinvLe
  have hle2 : eta64 ≤ 2 * eta64 := by
    have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos)
    rwa [Rat.one_mul] at h
  have hnEta1 : (n : Rat) * eta64 ≤ f64ValRat nEta :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle2 Rat.natCast_nonneg) hnEtaLe
  have hetaNLe' : ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN :=
    Rat.le_trans (rat_div_le_div_of_nonneg_right hnEta1 hdenPos) hetaNLe
  have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
    Rat.le_trans (rat_div_nonneg (a := (1 : Rat)) (by decide) h1mcPos) hinvLe
  have hnuNN : 0 ≤ f64ValRat nuHi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuLe
  have hcoeffNN : 0 ≤ f64ValRat coeffHi :=
    Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeffLe
  have hctNN : 0 ≤ f64ValRat ctHi :=
    Rat.le_trans (Rat.mul_nonneg hcoeffNN htauNN) hctLe
  have hetaNN : 0 ≤ f64ValRat etaN :=
    Rat.le_trans (rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos))
      hdenPos) hetaNLe'
  exact ⟨hthL, hthAll, hinvF, hinvNN, hctF, hctNN, hetaNF, hetaNN,
    tauHi, nuHi, denomLo, coeffHi, oneMcLo, htauF, htauNN,
    Rat.le_trans hnormLe htauSq, hnuLe, hdenLe, hdenPos, hcoeffLe, hetaNLe',
    h1mcLe, h1mcPos, hinvLe, hctLe⟩

private theorem ds_out_err_false {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {out : BwenDsOutStruct} {R : Mem 64 → Prop}
    (hm : (BwenDsOutMem outPtr out ⋆ R) m)
    (hQ : ∀ m', (BwenDsOutMem outPtr { out with errCode := bwenErrDualNonfin } ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var outPtr, .imm 160, ())⟩ fun a =>
      .store (t := i64) (.imm 5) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  exact head_wp_store (val := bwenErrDualNonfin) (addr := outPtr + BitVec.ofNat 64 (8 * 20))
    rfl rfl (dsOut_st_u64 (v := bwenErrDualNonfin) 20 (by decide) hm)
    fun m' hm' => head_wp_ret rfl (hQ m' hm')

private theorem ds_out_err_ninf {Γ : Env} {Q : Post [f64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {out : BwenDsOutStruct} {R : Mem 64 → Prop}
    (hm : (BwenDsOutMem outPtr out ⋆ R) m)
    (hQ : ∀ m', (BwenDsOutMem outPtr { out with errCode := bwenErrDualNonfin } ⋆ R) m' →
      Q (ivNInfBits, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var outPtr, .imm 160, ())⟩ fun a =>
      .store (t := i64) (.imm 5) (.var a.1)
      (.let_ ⟨.bitcast i64 f64 (by decide), (.imm 18442240474082181120, ())⟩ fun p =>
        .ret (.var p.1, ()))) m := by
  fsteps_straight
  exact head_wp_store (val := bwenErrDualNonfin) (addr := outPtr + BitVec.ofNat 64 (8 * 20))
    rfl rfl (dsOut_st_u64 (v := bwenErrDualNonfin) 20 (by decide) hm)
    fun m' hm' => by fsteps_straight; exact hQ m' hm'

public theorem bwen_ds_setup_dual_ctx_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, bwenDsSetupDualCtxSpec xs m Q X →
      Func.wp Γ bwen_ds_setup_dual_ctx_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, thetaWs, out0, R, hm, hMeta, hthL, hQ⟩
  dsimp only [Func.wp, bwen_ds_setup_dual_ctx_body]
  obtain ⟨_, hnM, _, _, _, _, _, _⟩ := val_meta_lens hMeta
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  have hmP : (ProbMem probPtr ps pb ⋆
      (array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆ R)) mem := sep4_to1 hm
  have hmTh : (array64 thetaPtr thetaWs ⋆ (ProbMem probPtr ps pb ⋆
      BwenDsOutMem outPtr out0 ⋆ R)) mem := sep4_to2 hm
  have hmOut0 : (BwenDsOutMem outPtr out0 ⋆ (ProbMem probPtr ps pb ⋆
      array64 thetaPtr thetaWs ⋆ R)) mem := sep4_to3 hm
  have hRetOut : ∀ (ok : Bool) (out' : BwenDsOutStruct) (m' : Mem 64),
      out'.pS4 = out0.pS4 → out'.pA2_4 = out0.pA2_4 → out'.pCacheVlo = out0.pCacheVlo →
      out'.pCacheVhi = out0.pCacheVhi → out'.pCacheCn = out0.pCacheCn →
      out'.pScreenOut = out0.pScreenOut → out'.screenBase = out0.screenBase →
      (BwenDsOutMem outPtr out' ⋆ (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ R)) m' →
      (ok = true → DualCtxSound ps.n.toNat thetaWs out') →
      Q (ok, ()) m' := fun ok out' m' h1 h2 h3 h4 h5 h6 h7 hm' hs =>
    hQ ok out' m' h1 h2 h3 h4 h5 h6 h7 (sep4_from3 hm') hs
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr0 hmP) ?_
  refine wp_loop_inv_same (ts := [i64])
    (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
      ∀ k, k < i.toNat → f64IsFinite (thetaWs.getD k 0#64) = true)
    (fun (i, ()) => ps.n.toNat - i.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl (hJ1 (0#64, ()) ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩))
    (fun J1 (i, ()) ⟨hiLe, hthFin⟩ ih1 => ?_)
  c0_hsplit_nobound
  · have hiLt : i.toNat < ps.n.toNat := hc
    fsteps_straight
    refine head_wp_load rfl (loadVal_f64_array64_bv (hthL ▸ hiLt) hmTh) ?_
    c0_hsplit_nobound
    · fsteps_straight
      exact ih1 (i + 1#64, ()) (step64_nat hiLt (Nat.le_refl _) hnM).2.1
        (fin_loop_step hnM hthL hiLt hthFin hc)
    · exact ds_out_err_false hmOut0 fun m' hm' =>
        hRetOut false { out0 with errCode := bwenErrDualNonfin } m'
          rfl rfl rfl rfl rfl rfl rfl hm' (fun h => nomatch h)
  · let Rnorm : Mem 64 → Prop := DsOutNonTmp outPtr out0 ⋆ ProbMem probPtr ps pb ⋆ R
    have hmN : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
        array64 thetaPtr thetaWs ⋆ Rnorm) mem := sep3_to_norm (dsOut_split_tmp hmOut0)
    fsteps_straight
    refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
        ⟨thetaWs, out0.tmp_lo, out0.tmp_hi, Rnorm, hmN, hthL, hn58,
          fun ok lo' hi' m' hm' hok => ?_⟩)
    let out1 : BwenDsOutStruct := { out0 with tmp_lo := lo', tmp_hi := hi' }
    have hm1 : (BwenDsOutMem outPtr out1 ⋆ (ProbMem probPtr ps pb ⋆
        array64 thetaPtr thetaWs ⋆ R)) m' := dsOut_join_tmp (sep3_from_norm hm')
    have hErr1 : ∀ m2, (BwenDsOutMem outPtr { out1 with errCode := bwenErrDualNonfin } ⋆
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ R)) m2 → Q (false, ()) m2 :=
      fun m2 hm2 => hRetOut false { out1 with errCode := bwenErrDualNonfin } m2
        rfl rfl rfl rfl rfl rfl rfl hm2 (fun h => nomatch h)
    c0_hsplit_nobound
    rotate_left
    · exact ds_out_err_false hm1 hErr1
    have hokT : ok = true := hc
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_f64 5 (by decide) hm1) ?_
    refine head_wp_call (vs := (hi', ())) rfl (hSqrtHi _ m' _ X fun tauHi hTau => ?_)
    c0_hfast_nobound
    refine head_wp_call (vs := (f64OfInt (ps.n.toNat : Int), 0x3CA0000000000000#64, ())) rfl
      (hMulHi _ m' _ X fun nuHi hNu => ?_)
    refine head_wp_call (vs := (4607182418800017408#64, nuHi, ())) rfl
      (hSubLo _ m' _ X fun denomLo hDen => ?_)
    refine wp_join_group (fun _ m2 => m2 = m')
      (fun _ _ _ hEq => hEq ▸ ds_out_err_false hm1 hErr1)
      (fun _ hJ1 => ?_)
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ1 () m' rfl)
    have hdenF := (f64IsFinite_iff_expMask denomLo).mpr hc
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ1 () m' rfl)
    have hdenPos := (fcmpLeaf_gt_zero_iff hdenF).mp hc
    refine head_wp_call (vs := (nuHi, denomLo, ())) rfl (hDivHi _ m' _ X fun coeffHi hCoeff => ?_)
    c0_hfast_nobound
    refine head_wp_call (vs := (f64OfInt (ps.n.toNat : Int), 1#64, ())) rfl
      (hMulHi _ m' _ X fun nEta hNEta => ?_)
    refine head_wp_call (vs := (nEta, denomLo, ())) rfl (hDivHi _ m' _ X fun etaN hEtaN => ?_)
    refine head_wp_call (vs := (4607182418800017408#64, coeffHi, ())) rfl
      (hSubLo _ m' _ X fun oneMcLo h1mc => ?_)
    refine wp_join_group (fun _ m2 => m2 = m')
      (fun _ _ _ hEq => hEq ▸ ds_out_err_false hm1 hErr1)
      (fun _ hJ2 => ?_)
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ2 () m' rfl)
    have h1mcF := (f64IsFinite_iff_expMask oneMcLo).mpr hc
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ2 () m' rfl)
    have h1mcPos := (fcmpLeaf_gt_zero_iff h1mcF).mp hc
    refine head_wp_call (vs := (4607182418800017408#64, oneMcLo, ())) rfl
      (hDivHi _ m' _ X fun inv1mcHi hInv1mc => ?_)
    refine head_wp_call (vs := (coeffHi, tauHi, ())) rfl (hMulHi _ m' _ X fun ctHi hCt => ?_)
    refine wp_join_group (fun _ m2 => m2 = m')
      (fun _ _ _ hEq => hEq ▸ ds_out_err_false hm1 hErr1)
      (fun _ hJ3 => ?_)
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ3 () m' rfl)
    have htauF := (f64IsFinite_iff_expMask tauHi).mpr hc
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ3 () m' rfl)
    have hinvF := (f64IsFinite_iff_expMask inv1mcHi).mpr hc
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ3 () m' rfl)
    have hetaNF := (f64IsFinite_iff_expMask etaN).mpr hc
    c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ3 () m' rfl)
    have hctF := (f64IsFinite_iff_expMask ctHi).mpr hc
    fsteps_straight
    refine head_wp_store rfl rfl (dsOut_st_f64 6 (by decide) hm1) fun m2 hm2 => ?_
    have hm2' : (BwenDsOutMem outPtr { out1 with inv_1mc_hi := inv1mcHi } ⋆ (ProbMem probPtr ps pb ⋆
        array64 thetaPtr thetaWs ⋆ R)) m2 := hm2
    fsteps_straight
    refine head_wp_store rfl rfl (dsOut_st_f64 7 (by decide) hm2') fun m3 hm3 => ?_
    have hm3' : (BwenDsOutMem outPtr { out1 with inv_1mc_hi := inv1mcHi, ct_hi := ctHi } ⋆
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ R)) m3 := hm3
    fsteps_straight
    refine head_wp_store rfl rfl (dsOut_st_f64 8 (by decide) hm3') fun m4 hm4 => ?_
    refine head_wp_ret rfl (hRetOut true
      { out1 with inv_1mc_hi := inv1mcHi, ct_hi := ctHi, eta_n := etaN } m4
      rfl rfl rfl rfl rfl rfl rfl hm4 fun _ => ?_)
    obtain ⟨_, _, _, hthAll, _, hnormLe⟩ := hok hokT
    obtain ⟨_, _, htauNN, htauSq⟩ := hTau htauF
    obtain ⟨_, _, _, hinvLe⟩ := hInv1mc hinvF
    obtain ⟨hcoeffF, _, hctLe⟩ := hCt hctF
    obtain ⟨hnuF, _, _, hcoeffLe⟩ := hCoeff hcoeffF
    obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF
    obtain ⟨_, _, hnuLe⟩ := hNu hnuF
    obtain ⟨_, _, hdenLe⟩ := hDen hdenF
    obtain ⟨_, _, hnEtaLe⟩ := hNEta hnEtaF
    obtain ⟨_, _, h1mcLe⟩ := h1mc h1mcF
    exact dualCtxSound_of_bounds (out1 := out1) hnM hthL hthAll hnormLe htauF hinvF hetaNF hctF
      hdenPos h1mcPos htauNN htauSq hinvLe hctLe hcoeffLe hetaNLe hnuLe hdenLe hnEtaLe h1mcLe

private theorem dualFitLo_sound {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {ytLo ttHi halfTt fitLo : BitVec 64}
    (hytLe : f64ValRat ytLo ≤
      dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)))
    (httGe : normSq (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      f64ValRat ttHi)
    (hsub : f64ValRat fitLo ≤ f64ValRat ytLo - f64ValRat halfTt)
    (hmul : f64ValRat (4602678819172646912 : BitVec 64) * f64ValRat ttHi ≤ f64ValRat halfTt)
    {P : UnifiedProb} (hVal : ValidatedProb ps pb P) :
    let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    f64ValRat fitLo ≤ dot P.y θ - (1 / 2) * normSq θ := by
  have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
  rw [hhalf] at hmul
  have hPn : ps.n.toNat = P.n := hVal.1
  have hdotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) := by
    unfold dot
    exact finSum_congr_dim hPn _ _ fun k _ hk2 => by dsimp only; rw [(val_prob_y hVal ⟨k, hk2⟩).2]
  have hnsEq : normSq (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) := by
    unfold normSq; exact finSum_congr_dim hPn _ _ fun _ _ _ => rfl
  rw [hdotEq] at hytLe; rw [hnsEq] at httGe
  have h1 : (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      f64ValRat halfTt :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left httGe
      (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))) hmul
  exact Rat.le_trans hsub (rat_sub_le_sub hytLe h1)

public theorem bwen_ds_dual_fit_lo_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, bwenDsDualFitLoSpec xs m Q X →
      Func.wp Γ bwen_ds_dual_fit_lo_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, thetaWs, out0, R, hm, hMeta, hthL, hQ⟩
  dsimp only [Func.wp, bwen_ds_dual_fit_lo_body]
  obtain ⟨_, hnM, hyL, _, _, _, _, _⟩ := val_meta_lens hMeta
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  have hmP : (ProbMem probPtr ps pb ⋆
      (array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆ R)) mem := sep4_to1 hm
  have hmTh : (array64 thetaPtr thetaWs ⋆ (ProbMem probPtr ps pb ⋆
      BwenDsOutMem outPtr out0 ⋆ R)) mem := sep4_to2 hm
  have hmOut0 : (BwenDsOutMem outPtr out0 ⋆ (ProbMem probPtr ps pb ⋆
      array64 thetaPtr thetaWs ⋆ R)) mem := sep4_to3 hm
  have hRetFit : ∀ (fitLo lo hi err : BitVec 64) (m' : Mem 64),
      (BwenDsOutMem outPtr { out0 with tmp_lo := lo, tmp_hi := hi, errCode := err } ⋆
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ R)) m' →
      (f64IsFinite fitLo = true →
        (∀ i : Fin ps.n.toNat, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          f64ValRat fitLo ≤ dot P.y θ - (1 / 2) * normSq θ) →
      Q (fitLo, ()) m' := fun fitLo lo hi err m' hm' hpost =>
    hQ fitLo { out0 with tmp_lo := lo, tmp_hi := hi, errCode := err } m'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (sep4_from3 hm') hpost
  have hFailFit : ∀ (lo hi : BitVec 64) (m' : Mem 64),
      (BwenDsOutMem outPtr { out0 with tmp_lo := lo, tmp_hi := hi, errCode := bwenErrDualNonfin } ⋆
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ R)) m' →
      Q (ivNInfBits, ()) m' := fun lo hi m' hm' =>
    hRetFit ivNInfBits lo hi bwenErrDualNonfin m' hm'
      (fun h => by rw [f64IsFinite_ninf] at h; cases h)
  fsteps_straight
  refine head_wp_load rfl (probMem_ld_hdr0 hmP) ?_
  refine wp_loop_inv_same (ts := [i64])
    (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
      ∀ k, k < i.toNat → f64IsFinite (thetaWs.getD k 0#64) = true)
    (fun (i, ()) => ps.n.toNat - i.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl (hJ1 (0#64, ()) ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩))
    (fun J1 (i, ()) ⟨hiLe, hthFin⟩ ih1 => ?_)
  c0_hsplit_nobound
  · have hiLt : i.toNat < ps.n.toNat := hc
    fsteps_straight
    refine head_wp_load rfl (loadVal_f64_array64_bv (hthL ▸ hiLt) hmTh) ?_
    c0_hsplit_nobound
    · fsteps_straight
      exact ih1 (i + 1#64, ()) (step64_nat hiLt (Nat.le_refl _) hnM).2.1
        (fin_loop_step hnM hthL hiLt hthFin hc)
    · exact ds_out_err_ninf hmOut0 fun m' hm' => hFailFit out0.tmp_lo out0.tmp_hi m' hm'
  · fsteps_straight
    refine head_wp_load rfl (probMem_ld_hdr 4 (by decide) hmP) ?_
    fsteps_straight
    let Rdot : Mem 64 → Prop :=
      DsOutNonTmp outPtr out0 ⋆ (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ R)
    have hmD : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
        Rdot) mem := dsOut_split_tmp hmOut0
    refine head_wp_call (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
        ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, Rdot, hmD,
          fun mR hmR =>
            ⟨probMem_view_yArr (R := DsOutNonTmp outPtr out0 ⋆ array64 thetaPtr thetaWs ⋆ R)
                (sep_cast hmR (by dsimp only [Rdot]; fperm)),
             ⟨DsOutNonTmp outPtr out0 ⋆ ProbMem probPtr ps pb ⋆ R,
              sep_cast hmR (by dsimp only [Rdot]; fperm)⟩⟩,
          hyL, hthL, hn58, fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
    let out1 : BwenDsOutStruct := { out0 with tmp_lo := ytLo, tmp_hi := ytHi }
    have hm1Out : (BwenDsOutMem outPtr out1 ⋆ (ProbMem probPtr ps pb ⋆
        array64 thetaPtr thetaWs ⋆ R)) m1 := dsOut_join_tmp hm1
    c0_hsplit_nobound
    rotate_left
    · exact ds_out_err_ninf hm1Out fun m' hm' => hFailFit ytLo ytHi m' hm'
    have hok1T : ok1 = true := hc
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_f64 4 (by decide) hm1Out) ?_
    fsteps_straight
    let Rnorm : Mem 64 → Prop := DsOutNonTmp outPtr out0 ⋆ ProbMem probPtr ps pb ⋆ R
    have hmN : (cell64 (outPtr + 32#64) ytLo ⋆ cell64 (outPtr + 40#64) ytHi ⋆
        array64 thetaPtr thetaWs ⋆ Rnorm) m1 := sep3_to_norm hm1
    refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
        ⟨thetaWs, ytLo, ytHi, Rnorm, hmN, hthL, hn58, fun ok2 ttLo ttHi m2 hm2 hok2 => ?_⟩)
    let out2 : BwenDsOutStruct := { out0 with tmp_lo := ttLo, tmp_hi := ttHi }
    have hm2Out : (BwenDsOutMem outPtr out2 ⋆ (ProbMem probPtr ps pb ⋆
        array64 thetaPtr thetaWs ⋆ R)) m2 := dsOut_join_tmp (sep3_from_norm hm2)
    c0_hsplit_nobound
    rotate_left
    · exact ds_out_err_ninf hm2Out fun m' hm' => hFailFit ttLo ttHi m' hm'
    have hok2T : ok2 = true := hc
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_f64 5 (by decide) hm2Out) ?_
    refine head_wp_call (vs := (4602678819172646912#64, ttHi, ())) rfl
      (hMulHi _ m2 _ X fun halfTt hHalfTt => ?_)
    refine head_wp_call (vs := (ytLo, halfTt, ())) rfl
      (hSubLo _ m2 _ X fun fitLo hFitLo => ?_)
    c0_hsplit_nobound
    rotate_left
    · exact ds_out_err_ninf hm2Out fun m' hm' => hFailFit ttLo ttHi m' hm'
    refine head_wp_ret rfl (hRetFit fitLo ttLo ttHi out0.errCode m2 hm2Out fun hfitF => ?_)
    obtain ⟨_, _, _, hytLe, _⟩ := hok1 hok1T
    obtain ⟨_, _, _, hthAll, _, httGe⟩ := hok2 hok2T
    obtain ⟨_, hhtF, hsub⟩ := hFitLo hfitF
    obtain ⟨_, _, hmul⟩ := hHalfTt hhtF
    exact ⟨hthAll, fun P hVal => dualFitLo_sound hytLe httGe hsub hmul hVal⟩

public theorem bwen_ds_enclose_col_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenDsEncloseColSpec xs m Q X →
      Func.wp Γ bwen_ds_enclose_col_body xs m Q X := by
  rintro ⟨s, a2, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  dsimp only [Func.wp, bwen_ds_enclose_col_body]
  fsteps_straight
  refine head_wp_load rfl (dsOut_ld_f64 6 (by decide) hm) ?_
  fsteps_straight
  refine head_wp_load rfl (dsOut_ld_f64 8 (by decide) hm) ?_
  refine head_wp_call (vs := (a2, out0.eta_n, ())) rfl (hAddHi _ mem _ X fun sum1 hSum1 => ?_)
  refine head_wp_call (vs := (out0.inv_1mc_hi, sum1, ())) rfl
    (hMulHi _ mem _ X fun a2Hi hA2Hi => ?_)
  refine head_wp_call (vs := (a2Hi, ())) rfl (hSqrtHi _ mem _ X fun cnHi hCnHi => ?_)
  fsteps_straight
  refine head_wp_load rfl (dsOut_ld_f64 7 (by decide) hm) ?_
  refine head_wp_call (vs := (out0.ct_hi, cnHi, ())) rfl (hMulHi _ mem _ X fun ctCn hCtCn => ?_)
  fsteps_straight
  refine head_wp_load rfl (dsOut_ld_f64 8 (by decide) hm) ?_
  refine head_wp_call (vs := (ctCn, out0.eta_n, ())) rfl (hAddHi _ mem _ X fun errHi hErrHi => ?_)
  refine head_wp_call (vs := (s, errHi, ())) rfl (hSubLo _ mem _ X fun vLo hVLo => ?_)
  refine head_wp_call (vs := (s, errHi, ())) rfl (hAddHi _ mem _ X fun vHi hVHi => ?_)
  refine wp_join_group (fun _ m' => m' = mem)
    (fun _ _ _ hEq => by
      subst hEq; fsteps_straight
      refine head_wp_store (val := ivNInfBits) rfl rfl (dsOut_st_f64 4 (by decide) hm)
        fun m1 hm1 => ?_
      have hm1' : (BwenDsOutMem outPtr { out0 with tmp_lo := ivNInfBits } ⋆ R) m1 := hm1
      fsteps_straight
      refine head_wp_store (val := ivPInfBits) rfl rfl (dsOut_st_f64 5 (by decide) hm1')
        fun m2 hm2 => ?_
      fsteps_straight
      exact hQ ivPInfBits { out0 with tmp_lo := ivNInfBits, tmp_hi := ivPInfBits }
        m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hm2
        (fun h => by rw [f64IsFinite_pinf] at h; cases h))
    (fun _ hJ => ?_)
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ () mem rfl)
  have hcnF := (f64IsFinite_iff_expMask cnHi).mpr hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ () mem rfl)
  have hvLoF := (f64IsFinite_iff_expMask vLo).mpr hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ () mem rfl)
  have hvHiF := (f64IsFinite_iff_expMask vHi).mpr hc
  fsteps_straight
  refine head_wp_store rfl rfl (dsOut_st_f64 4 (by decide) hm) fun m1 hm1 => ?_
  have hm1' : (BwenDsOutMem outPtr { out0 with tmp_lo := vLo } ⋆ R) m1 := hm1
  fsteps_straight
  refine head_wp_store rfl rfl (dsOut_st_f64 5 (by decide) hm1') fun m2 hm2 => ?_
  refine head_wp_ret rfl (hQ cnHi { out0 with tmp_lo := vLo, tmp_hi := vHi } m2
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hm2 fun _ => ?_)
  obtain ⟨_, herrF, hloLe⟩ := hVLo hvLoF
  obtain ⟨_, _, hhiGe⟩ := hVHi hvHiF
  obtain ⟨hctCnF, _, herrLe⟩ := hErrHi herrF
  obtain ⟨_, _, hctCnLe⟩ := hCtCn hctCnF
  obtain ⟨ha2HiF, _, hcnNN, hcnSq⟩ := hCnHi hcnF
  obtain ⟨_, hsum1F, ha2HiLe⟩ := hA2Hi ha2HiF
  obtain ⟨_, _, hsum1Le⟩ := hSum1 hsum1F
  exact ⟨hvLoF, hvHiF, hcnNN, fun hInvNN _ =>
    ⟨errHi, herrF,
     Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsum1Le hInvNN) ha2HiLe) hcnSq,
     Rat.le_trans (Rat.add_le_add_right.mpr hctCnLe) herrLe, hloLe, hhiGe⟩⟩

public theorem bwen_ds_enclose_cache_wp (Γ : Env)
    (hEnc : Γ.Has "bwen_ds_enclose_col" bwenDsEncloseColSpec) :
    ∀ xs m Q X, bwenDsEncloseCacheSpec xs m Q X →
      Func.wp Γ bwen_ds_enclose_cache_body xs m Q X := by
  rintro ⟨s, a2, j, outPtr, ⟨⟩⟩ mem Q X ⟨out0, vloWs, vhiWs, cnWs, R, hm, hLen, hQ⟩
  dsimp only [Func.wp, bwen_ds_enclose_cache_body]
  let Rcache : Mem 64 → Prop :=
    if out0.pCacheVlo = 0#64 then emp
    else array64 out0.pCacheVlo vloWs ⋆ array64 out0.pCacheVhi vhiWs ⋆ array64 out0.pCacheCn cnWs
  refine head_wp_call (vs := (s, a2, outPtr, ())) rfl
    (hEnc (s, a2, outPtr, ()) mem _ X ⟨out0, Rcache ⋆ R, sep_cast hm (by fperm),
      fun cn out1 m1 hme _ _ hreg1 hm1 hcn => ?_⟩)
  c0_hsplit_nobound
  rotate_left
  · exact ds_out_err_false hm1 fun m2 hm2 =>
      hQ false { out1 with errCode := bwenErrDualNonfin } vloWs vhiWs cnWs m2
        ⟨hme.1, hme.2.1, hme.2.2.1, hme.2.2.2.1, hme.2.2.2.2.1, hme.2.2.2.2.2.1,
         hme.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.2⟩
        hreg1 rfl rfl rfl (sep_cast hm2 (by fperm)) (fun h => nomatch h)
  have hcnF : f64IsFinite cn = true := (f64IsFinite_iff_expMask cn).mpr hc
  obtain ⟨hvLoF, hvHiF, hcnNN, hBd⟩ := hcn hcnF
  have hPost : ∀ vlo' vhi' cn' m',
      vlo'.length = vloWs.length → vhi'.length = vhiWs.length → cn'.length = cnWs.length →
      (BwenDsOutMem outPtr out1 ⋆
        (if out0.pCacheVlo = 0#64 then emp
         else array64 out0.pCacheVlo vlo' ⋆ array64 out0.pCacheVhi vhi' ⋆
              array64 out0.pCacheCn cn') ⋆ R) m' →
      Q (true, ()) m' := fun vlo' vhi' cn' m' hl1 hl2 hl3 hm' =>
    hQ true out1 vlo' vhi' cn' m' hme hreg1 hl1 hl2 hl3 hm' fun _ =>
      ⟨hvLoF, hvHiF, fun h1 h2 =>
        let ⟨errHi, herrF, hcaSq, herrLe, hloLe, hhiGe⟩ := hBd h1 h2
        ⟨errHi, cn, herrF, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩⟩
  refine wp_join_group (fun _ m' => ∃ vlo' vhi' cn',
      vlo'.length = vloWs.length ∧ vhi'.length = vhiWs.length ∧ cn'.length = cnWs.length ∧
      (BwenDsOutMem outPtr out1 ⋆
        (if out0.pCacheVlo = 0#64 then emp
         else array64 out0.pCacheVlo vlo' ⋆ array64 out0.pCacheVhi vhi' ⋆
              array64 out0.pCacheCn cn') ⋆ R) m')
    (fun _ _ m' ⟨vlo', vhi', cn', hl1, hl2, hl3, hm'⟩ =>
      head_wp_ret rfl (hPost vlo' vhi' cn' m' hl1 hl2 hl3 hm'))
    (fun _ hJ => ?_)
  fsteps_straight
  refine head_wp_load rfl (dsOut_ld_u64 13 (by decide) hm1) ?_
  c0_hsplit_nobound
  · have hc0 : out0.pCacheVlo ≠ 0#64 := fun he => hc (hme.2.2.2.2.2.1.trans he)
    obtain ⟨hjL, hvhiL, hcnL⟩ := hLen hc0
    have hVloPtr := hme.2.2.2.2.2.1
    have hVhiPtr := hme.2.2.2.2.2.2.1
    have hCnPtr := hme.2.2.2.2.2.2.2.1
    dsimp only [Rcache] at hm1; simp only [hc0, ↓reduceIte] at hm1
    have hmVlo : (array64 out1.pCacheVlo vloWs ⋆ (BwenDsOutMem outPtr out1 ⋆
        array64 out1.pCacheVhi vhiWs ⋆ array64 out1.pCacheCn cnWs ⋆ R)) m1 := by
      rw [hVloPtr, hVhiPtr, hCnPtr]; exact sep_cast hm1 (by fperm)
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_u64 13 (by decide) hm1) ?_
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_f64 4 (by decide) hm1) ?_
    fsteps_straight
    refine head_wp_store rfl rfl (store_f64_array64_bv out1.tmp_lo hjL hmVlo) fun m2 hm2 => ?_
    have hm2Out : (BwenDsOutMem outPtr out1 ⋆
        (array64 out1.pCacheVlo (vloWs.set j.toNat out1.tmp_lo) ⋆
         array64 out1.pCacheVhi vhiWs ⋆ array64 out1.pCacheCn cnWs ⋆ R)) m2 :=
      sep_cast hm2 (by fperm)
    have hm2Vhi : (array64 out1.pCacheVhi vhiWs ⋆ (BwenDsOutMem outPtr out1 ⋆
        array64 out1.pCacheVlo (vloWs.set j.toNat out1.tmp_lo) ⋆
        array64 out1.pCacheCn cnWs ⋆ R)) m2 :=
      sep_cast hm2 (by fperm)
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_u64 14 (by decide) hm2Out) ?_
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_f64 5 (by decide) hm2Out) ?_
    fsteps_straight
    refine head_wp_store rfl rfl (store_f64_array64_bv out1.tmp_hi (hvhiL ▸ hjL) hm2Vhi)
      fun m3 hm3 => ?_
    have hm3Out : (BwenDsOutMem outPtr out1 ⋆
        (array64 out1.pCacheVlo (vloWs.set j.toNat out1.tmp_lo) ⋆
         array64 out1.pCacheVhi (vhiWs.set j.toNat out1.tmp_hi) ⋆
         array64 out1.pCacheCn cnWs ⋆ R)) m3 :=
      sep_cast hm3 (by fperm)
    have hm3Cn : (array64 out1.pCacheCn cnWs ⋆ (BwenDsOutMem outPtr out1 ⋆
        array64 out1.pCacheVlo (vloWs.set j.toNat out1.tmp_lo) ⋆
        array64 out1.pCacheVhi (vhiWs.set j.toNat out1.tmp_hi) ⋆ R)) m3 :=
      sep_cast hm3 (by fperm)
    fsteps_straight
    refine head_wp_load rfl (dsOut_ld_u64 15 (by decide) hm3Out) ?_
    fsteps_straight
    refine head_wp_store rfl rfl (store_f64_array64_bv cn (hcnL ▸ hjL) hm3Cn) fun m4 hm4 => ?_
    refine head_wp_jump rfl rfl (hJ () m4 ⟨vloWs.set j.toNat out1.tmp_lo,
      vhiWs.set j.toNat out1.tmp_hi, cnWs.set j.toNat cn, List.length_set, List.length_set,
      List.length_set, ?_⟩)
    simp only [hc0, ↓reduceIte]
    rw [← hVloPtr, ← hVhiPtr, ← hCnPtr]
    exact sep_cast hm4 (by fperm)
  · exact head_wp_jump rfl rfl (hJ () m1 ⟨vloWs, vhiWs, cnWs, rfl, rfl, rfl,
      sep_cast hm1 (by fperm)⟩)

public theorem bwen_ds_finalize_gap_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenDsFinalizeGapSpec xs m Q X →
      Func.wp Γ bwen_ds_finalize_gap_body xs m Q X := by
  rintro ⟨pHi, dLo, tol, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  dsimp only [Func.wp, bwen_ds_finalize_gap_body]
  have hRetFin : ∀ (ok : Bool) (g r c e : BitVec 64) (m' : Mem 64),
      (BwenDsOutMem outPtr { out0 with
        P_hi := pHi, D_lo := dLo, gap_hi := g, rad_hi := r, certified := c, errCode := e } ⋆ R) m' →
      (ok = true →
        pHi = pHi ∧ dLo = dLo ∧ c = 1#64 ∧ e = bwenErrOk ∧
        f64IsFinite g = true ∧ 0 ≤ f64ValRat g ∧ f64IsFinite pHi = true ∧
        f64IsFinite dLo = true ∧ f64ValRat pHi - f64ValRat dLo ≤ f64ValRat g ∧
        (f64IsFinite tol = true → f64ValRat g ≤ f64ValRat tol)) →
      Q (ok, ()) m' := fun ok g r c e m' hm' hpost =>
    hQ ok { out0 with
      P_hi := pHi, D_lo := dLo, gap_hi := g, rad_hi := r, certified := c, errCode := e } m'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm' hpost
  fsteps_straight
  refine head_wp_store rfl rfl (dsOut_st_f64 1 (by decide) hm) fun m1 hm1 => ?_
  have hm1' : (BwenDsOutMem outPtr { out0 with P_hi := pHi } ⋆ R) m1 := hm1
  fsteps_straight
  refine head_wp_store rfl rfl (dsOut_st_f64_0 hm1') fun m2 hm2 => ?_
  let out1 : BwenDsOutStruct := { out0 with P_hi := pHi, D_lo := dLo }
  have hm2' : (BwenDsOutMem outPtr out1 ⋆ R) m2 := hm2
  refine head_wp_call (vs := (pHi, dLo, ())) rfl (hSubHi _ m2 _ X fun gapHi hGap => ?_)
  refine wp_join_group (fun _ m' => m' = m2)
    (fun _ _ _ hEq => by
      subst hEq; fsteps_straight
      refine head_wp_store (val := bwenErrDualNonfin) rfl rfl (dsOut_st_u64 20 (by decide) hm2')
        fun m3 hm3 => ?_
      have hm3' : (BwenDsOutMem outPtr { out1 with errCode := bwenErrDualNonfin } ⋆ R) m3 := hm3
      fsteps_straight
      refine head_wp_store (val := ivPInfBits) rfl rfl (dsOut_st_f64 2 (by decide) hm3')
        fun m4 hm4 => ?_
      have hm4' : (BwenDsOutMem outPtr
          { out1 with errCode := bwenErrDualNonfin, gap_hi := ivPInfBits } ⋆ R) m4 := hm4
      fsteps_straight
      refine head_wp_store (val := ivPInfBits) rfl rfl (dsOut_st_f64 3 (by decide) hm4')
        fun m5 hm5 => ?_
      have hm5' : (BwenDsOutMem outPtr
          { out1 with errCode := bwenErrDualNonfin, gap_hi := ivPInfBits, rad_hi := ivPInfBits } ⋆
          R) m5 := hm5
      fsteps_straight
      refine head_wp_store (val := 0#64) rfl rfl (dsOut_st_u64 18 (by decide) hm5') fun m6 hm6 => ?_
      exact head_wp_ret rfl (hRetFin false ivPInfBits ivPInfBits 0#64 bwenErrDualNonfin m6 hm6
        (fun h => nomatch h)))
    (fun _ hJ => ?_)
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ () m2 rfl)
  have hgapF := (f64IsFinite_iff_expMask gapHi).mpr hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJ () m2 rfl)
  have hgapNN := (fcmpLeaf_ge_zero_iff hgapF).mp hc
  fsteps_straight
  refine head_wp_store rfl rfl (dsOut_st_f64 2 (by decide) hm2') fun m3 hm3 => ?_
  have hm3' : (BwenDsOutMem outPtr { out1 with gap_hi := gapHi } ⋆ R) m3 := hm3
  refine head_wp_call (vs := (4611686018427387904#64, gapHi, ())) rfl
    (hMulHi _ m3 _ X fun twoG _ => ?_)
  refine head_wp_call (vs := (twoG, ())) rfl (hSqrtHi _ m3 _ X fun radHi _ => ?_)
  fsteps_straight
  refine head_wp_store rfl rfl (dsOut_st_f64 3 (by decide) hm3') fun m4 hm4 => ?_
  have hm4' : (BwenDsOutMem outPtr { out1 with gap_hi := gapHi, rad_hi := radHi } ⋆ R) m4 := hm4
  c0_hsplit_nobound
  · fsteps_straight
    refine head_wp_store (val := 1#64) rfl rfl (dsOut_st_u64 18 (by decide) hm4') fun m5 hm5 => ?_
    have hm5' : (BwenDsOutMem outPtr
        { out1 with gap_hi := gapHi, rad_hi := radHi, certified := 1#64 } ⋆ R) m5 := hm5
    fsteps_straight
    refine head_wp_store (val := bwenErrOk) rfl rfl (dsOut_st_u64 20 (by decide) hm5')
      fun m6 hm6 => ?_
    obtain ⟨hpF, hdF, hsub⟩ := hGap hgapF
    exact head_wp_ret rfl (hRetFin true gapHi radHi 1#64 bwenErrOk m6 hm6 fun _ =>
      ⟨rfl, rfl, rfl, rfl, hgapF, hgapNN, hpF, hdF, hsub, fun htolF =>
        (fcmpLeaf_eq_rat_le hgapF htolF).mp hc⟩)
  · fsteps_straight
    refine head_wp_store (val := 0#64) rfl rfl (dsOut_st_u64 18 (by decide) hm4') fun m5 hm5 => ?_
    have hm5' : (BwenDsOutMem outPtr
        { out1 with gap_hi := gapHi, rad_hi := radHi, certified := 0#64 } ⋆ R) m5 := hm5
    fsteps_straight
    refine head_wp_store (val := bwenErrGapAboveTol) rfl rfl (dsOut_st_u64 20 (by decide) hm5')
      fun m6 hm6 => ?_
    exact head_wp_ret rfl (hRetFin false gapHi radHi 0#64 bwenErrGapAboveTol m6 hm6
      (fun h => nomatch h))

#assert_std3 bwen_ds_prob_bytes_size_wp
#assert_std3 bwen_ds_parse_prob_bytes_wp
#assert_std3 bwen_ds_validate_meta_wp
#assert_std3 bwen_ds_validate_col_meta_wp
#assert_std3 bwen_ds_coord_reg_hi_wp
#assert_std3 bwen_ds_setup_dual_ctx_wp
#assert_std3 bwen_ds_dual_fit_lo_wp
#assert_std3 bwen_ds_enclose_col_wp
#assert_std3 bwen_ds_enclose_cache_wp
#assert_std3 bwen_ds_finalize_gap_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.MetaAndScalar
