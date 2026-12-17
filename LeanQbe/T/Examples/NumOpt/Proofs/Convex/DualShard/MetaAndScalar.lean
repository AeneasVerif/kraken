/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import Init.Data.Rat.Lemmas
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

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | rfl
    | (simp only [List.length_cons, List.length_nil] at h; exact absurd h (by decide))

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

/-! ### Cell-Level Focus Lemmas for `BwenProbMem`, `ProbMem`, & `BwenDsOutMem` -/

private theorem a64c {p k k' v : BitVec 64} {vs : List (BitVec 64)} (h : k + 8 = k') :
    array64 (p + k) (v :: vs) = (cell64 (p + k) v ⋆ array64 (p + k') vs) := by
  rw [array64_cons, BitVec.add_assoc, h]

private theorem array64_hdr8_cells (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7) := by
  rw [array64_cons, a64c (k' := 16#64) rfl, a64c (k' := 24#64) rfl, a64c (k' := 32#64) rfl,
    a64c (k' := 40#64) rfl, a64c (k' := 48#64) rfl, a64c (k' := 56#64) rfl,
    array64_cons, array64_nil, sep_emp]
  simp only [← sep_assoc]; rfl

private theorem bwenProbMem_eq_cells (p : BitVec 64) (s : BwenProbStruct) :
    BwenProbMem p s =
      (cell64 p s.n ⋆ cell64 (p + 8#64) s.p ⋆ cell64 (p + 16#64) s.nGroups ⋆
       cell64 (p + 24#64) s.pX ⋆ cell64 (p + 32#64) s.pY ⋆
       cell64 (p + 40#64) s.pLamPos ⋆ cell64 (p + 48#64) s.pLamNeg ⋆
       cell64 (p + 56#64) s.pRho ⋆ cell64 (p + 64#64) s.pLo ⋆
       cell64 (p + 72#64) s.pHi ⋆ cell64 (p + 80#64) s.pGroupPtr ⋆
       cell64 (p + 88#64) s.pGroupKind ⋆ cell64 (p + 96#64) s.pGroupW) := by
  unfold BwenProbMem BwenProbStruct.toWords
  rw [array64_cons, a64c (k' := 16#64) rfl, a64c (k' := 24#64) rfl, a64c (k' := 32#64) rfl,
    a64c (k' := 40#64) rfl, a64c (k' := 48#64) rfl, a64c (k' := 56#64) rfl,
    a64c (k' := 64#64) rfl, a64c (k' := 72#64) rfl, a64c (k' := 80#64) rfl,
    a64c (k' := 88#64) rfl, a64c (k' := 96#64) rfl, array64_cons, array64_nil, sep_emp]
  simp only [← sep_assoc]; rfl

private theorem probMem_view_y {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Ry : Mem 64 → Prop,
      (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
       cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 32#64) ps.pY ⋆
       cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
       cell64 (probPtr + 56#64) ps.pRho ⋆ cell64 (probPtr + 64#64) ps.pLo ⋆
       cell64 (probPtr + 72#64) ps.pHi ⋆ array64 ps.pY pb.yWs ⋆ Ry) m := by
  unfold ProbMem at hm; rw [bwenProbMem_eq_cells] at hm; exact ⟨_, fperm% hm⟩

private theorem probMem_view_grp {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Rg : Mem 64 → Prop,
      (cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
       cell64 (probPtr + 88#64) ps.pGroupKind ⋆ cell64 (probPtr + 96#64) ps.pGroupW ⋆
       (if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
             array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆ Rg) m := by
  unfold ProbMem at hm; rw [bwenProbMem_eq_cells] at hm; exact ⟨_, fperm% hm⟩

private theorem probMem_view_colMeta {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Rc : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
       cell64 (probPtr + 56#64) ps.pRho ⋆ cell64 (probPtr + 64#64) ps.pLo ⋆
       cell64 (probPtr + 72#64) ps.pHi ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rc) m := by
  unfold ProbMem at hm; rw [bwenProbMem_eq_cells] at hm; exact ⟨_, fperm% hm⟩

private theorem probMem_view_reg {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Rr : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
       cell64 (probPtr + 56#64) ps.pRho ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
       Rr) m := by
  unfold ProbMem at hm; rw [bwenProbMem_eq_cells] at hm; exact ⟨_, fperm% hm⟩

private theorem probMem_view_ny {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Rny : Mem 64 → Prop,
      (cell64 probPtr ps.n ⋆ cell64 (probPtr + 32#64) ps.pY ⋆ Rny) m := by
  unfold ProbMem at hm; rw [bwenProbMem_eq_cells] at hm; exact ⟨_, fperm% hm⟩

private theorem probMem_view_yArr {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Ry : Mem 64 → Prop, (array64 ps.pY pb.yWs ⋆ Ry) m := by
  unfold ProbMem at hm; exact ⟨_, fperm% hm⟩

private def DsOutRestCtx (p : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
  array64 (p + 72#64)
    [s.partial_conj_hi, s.partial_reg_hi, s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi,
     s.pCacheCn, s.pScreenOut, s.screenBase, s.certified, s.screenedCount]

private theorem array64_singleton (p v : BitVec 64) : array64 p [v] = cell64 p v := by
  rw [array64_cons, array64_nil, sep_emp]

private theorem bwenDsOutMem_eq_ctx (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
       cell64 (p + 48#64) s.inv_1mc_hi ⋆ cell64 (p + 56#64) s.ct_hi ⋆
       cell64 (p + 64#64) s.eta_n ⋆ cell64 (p + 160#64) s.errCode ⋆ DsOutRestCtx p s) := by
  unfold BwenDsOutMem BwenDsOutStruct.toWords DsOutRestCtx
  rw [array64_split_at p _ 4 (by simp only [List.length_cons, List.length_nil]; decide)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (_ ⋆ array64 (p + 32#64) _) = _
  rw [a64c (k := 32#64) (k' := 40#64) rfl, a64c (k := 40#64) (k' := 48#64) rfl,
    a64c (k := 48#64) (k' := 56#64) rfl, a64c (k := 56#64) (k' := 64#64) rfl,
    a64c (k := 64#64) (k' := 72#64) rfl,
    array64_split_at (p + 72#64) _ 11 (by simp only [List.length_cons, List.length_nil]; decide),
    BitVec.add_assoc]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ array64 (p + 160#64) _))))))) = _
  rw [array64_singleton]; funext m; exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private def DsOutRestFin (p : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 (p + 32#64)
    [s.tmp_lo, s.tmp_hi, s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi,
     s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn, s.pScreenOut, s.screenBase] ⋆
  cell64 (p + 152#64) s.screenedCount

private theorem bwenDsOutMem_eq_fin (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 p s.D_lo ⋆ cell64 (p + 8#64) s.P_hi ⋆ cell64 (p + 16#64) s.gap_hi ⋆
       cell64 (p + 24#64) s.rad_hi ⋆ cell64 (p + 144#64) s.certified ⋆
       cell64 (p + 160#64) s.errCode ⋆ DsOutRestFin p s) := by
  unfold BwenDsOutMem BwenDsOutStruct.toWords DsOutRestFin
  rw [array64_cons, a64c (k := 8) (k' := 16#64) rfl, a64c (k := 16#64) (k' := 24#64) rfl,
    a64c (k := 24#64) (k' := 32#64) rfl,
    array64_split_at (p + 32#64) _ 14 (by simp only [List.length_cons, List.length_nil]; decide),
    BitVec.add_assoc]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (cell64 p _ ⋆ (cell64 (p + 8#64) _ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ array64 (p + 144#64) _))))) = _
  rw [a64c (k := 144#64) (k' := 152#64) rfl, a64c (k := 152#64) (k' := 160#64) rfl,
    array64_singleton]
  funext m; exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private def DsOutRestCache (p : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
  array64 (p + 48#64)
    [s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi, s.pS4, s.pA2_4] ⋆
  array64 (p + 128#64) [s.pScreenOut, s.screenBase, s.certified, s.screenedCount]

private theorem bwenDsOutMem_eq_cache (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
       cell64 (p + 104#64) s.pCacheVlo ⋆ cell64 (p + 112#64) s.pCacheVhi ⋆
       cell64 (p + 120#64) s.pCacheCn ⋆ cell64 (p + 160#64) s.errCode ⋆
       DsOutRestCache p s) := by
  unfold BwenDsOutMem BwenDsOutStruct.toWords DsOutRestCache
  rw [array64_split_at p _ 4 (by simp only [List.length_cons, List.length_nil]; decide)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (_ ⋆ array64 (p + 32#64) _) = _
  rw [a64c (k := 32#64) (k' := 40#64) rfl, a64c (k := 40#64) (k' := 48#64) rfl,
    array64_split_at (p + 48#64) _ 7 (by simp only [List.length_cons, List.length_nil]; decide),
    BitVec.add_assoc]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ array64 (p + 104#64) _)))) = _
  rw [a64c (k := 104#64) (k' := 112#64) rfl, a64c (k := 112#64) (k' := 120#64) rfl,
    a64c (k := 120#64) (k' := 128#64) rfl,
    array64_split_at (p + 128#64) _ 4 (by simp only [List.length_cons, List.length_nil]; decide),
    BitVec.add_assoc]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ array64 (p + 160#64) _)))))))) = _
  rw [array64_singleton]; funext m; exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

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
  sym =>
    fsteps
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad
          (Or.inl (congrArg BitVec.toNat (show n = 0#64 from by assumption)))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inl (congrArg BitVec.toNat (show p = 0#64 from by assumption))))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl (by assumption))))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))] at hQ
    · tactic =>
        exact absurd (mul_udiv_eq_of_valid (pos_of_ne0 (by assumption))
          (Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < n.toNat) from by assumption))
          (Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < p.toNat) from by assumption)))
          (by assumption)
    · tactic =>
        have hpos : ng.toNat > 0 := (show (0 : BitVec 64).toNat < ng.toNat from by assumption)
        rw [(prob_bytes_size_valid_bv (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption)).1 hpos]
        exact hQ
    · tactic =>
        have h0 : ¬(ng.toNat > 0) := (show ¬((0 : BitVec 64).toNat < ng.toNat) from by assumption)
        rw [(prob_bytes_size_valid_bv (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption)).2 h0]
        exact hQ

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
  by_cases hbuf0 : bufPtr = 0#64
  · subst hbuf0; sym => fsteps; tactic => exact hRetFalse fun h => absurd rfl h
  by_cases hpo0 : probOutPtr = 0#64
  · subst hpo0; sym => fsteps; tactic => exact hRetFalse fun _ h => absurd rfl h
  by_cases hlt64 : blen.toNat < 64
  · sym => fsteps; tactic =>
      refine hRetFalse fun _ _ _ ⟨pws, P, hb, hdec⟩ => ?_
      have hhdr := decodeProbWords_some_hdr hdec
      have hl : pBs.length = 8 * pws.length := by rw [← hb, bytes64_length]
      exact Nat.not_le_of_gt hlt64 (hblen.symm ▸ hl.symm ▸ Nat.mul_le_mul_left 8 hhdr.1)
  by_cases hal : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · have hmod8 : pBs.length % 8 = 0 := by rw [← hblen]; exact mod8_of_or_and7 bufPtr blen hal
    have h8div : pBs.length = 8 * (pBs.length / 8) := by
      have h := Nat.div_add_mod pBs.length 8; rw [hmod8, Nat.add_zero] at h; exact h.symm
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs h8div
    have hbl8 : pBs.length = 8 * pws.length := hpwsL ▸ h8div
    have h8pws : 8 * pws.length ≤ 2 ^ 64 :=
      hbl8 ▸ Nat.le_of_lt (Nat.lt_trans hlen60 (by decide))
    have hpwsGe8 : 8 ≤ pws.length :=
      hpwsL ▸ Nat.div_le_div_right (c := 8) (hblen ▸ Nat.not_lt.mp hlt64)
    have hSplit8 := array64_split_at bufPtr pws 8 hpwsGe8
    rw [list_take8_eq pws hpwsGe8, array64_hdr8_cells] at hSplit8
    let Rbuf : Mem 64 → Prop := array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆ R
    let Hdr8 : Mem 64 → Prop :=
      cell64 bufPtr (pws.getD 0 0#64) ⋆ cell64 (bufPtr + 8#64) (pws.getD 1 0#64) ⋆
      cell64 (bufPtr + 16#64) (pws.getD 2 0#64) ⋆ cell64 (bufPtr + 24#64) (pws.getD 3 0#64) ⋆
      cell64 (bufPtr + 32#64) (pws.getD 4 0#64) ⋆ cell64 (bufPtr + 40#64) (pws.getD 5 0#64) ⋆
      cell64 (bufPtr + 48#64) (pws.getD 6 0#64) ⋆ cell64 (bufPtr + 56#64) (pws.getD 7 0#64)
    have hm1 : (cell64 bufPtr (pws.getD 0 0#64) ⋆ cell64 (bufPtr + 8#64) (pws.getD 1 0#64) ⋆
        cell64 (bufPtr + 16#64) (pws.getD 2 0#64) ⋆ cell64 (bufPtr + 24#64) (pws.getD 3 0#64) ⋆
        cell64 (bufPtr + 32#64) (pws.getD 4 0#64) ⋆ cell64 (bufPtr + 40#64) (pws.getD 5 0#64) ⋆
        cell64 (bufPtr + 48#64) (pws.getD 6 0#64) ⋆ cell64 (bufPtr + 56#64) (pws.getD 7 0#64) ⋆
        BwenProbMem probOutPtr ps0 ⋆ Rbuf) mem := by
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8] at hm
      dsimp only [Rbuf]; exact fperm% hm
    have hBack : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
        (BwenProbMem probOutPtr ps' ⋆ Hdr8 ⋆ Rbuf) m' →
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      dsimp only [Hdr8, Rbuf] at hm'; exact fperm% hm'
    have hDecSame : ∀ (pws' : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws' = pBs → decodeProbWords pws' = some P → decodeProbWords pws = some P := by
      intro pws' P hb hdec; have heq := bytes64_inj'' (hb.trans hpwsB.symm); rwa [← heq]
    clear hm
    sym =>
      fsteps
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          exact (show pws.getD 0 0#64 ≠ bwenWireMagic from by assumption)
            (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.1
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          exact (show pws.getD 1 0#64 ≠ bwenWireVersion from by assumption)
            (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.1
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          exact (show pws.getD 5 0#64 ≠ 0#64 from by assumption)
            (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.1
      · ftactic =>
          let nW := pws.getD 2 0#64; let pW := pws.getD 3 0#64
          let ngW := pws.getD 4 0#64; let totW := pws.getD 7 0#64
          refine head_wp_call (vs := (nW, pW, ngW, ())) rfl (hSz (nW, pW, ngW, ()) mem _ X ?_)
          dsimp only [bwenProbBytesSizeSpec]
          let expNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
          let expBv := BitVec.ofNat 64 expNat
          have hexpToNat : expBv.toNat = expNat :=
            toNat_ofNat_lt64 (Nat.lt_trans (bwenProbBytesSize_lt_2_60 _ _ _) (by decide))
          let Rhdr : Mem 64 → Prop := Hdr8 ⋆ Rbuf
          have hFinish : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
              ParsedProbLayout bufPtr pws ps' (dsProbBufsOfWords pws nW.toNat pW.toNat ngW.toNat) →
              (BwenProbMem probOutPtr ps' ⋆ Rhdr) m' → Q (true, ()) m' := by
            intro ps' m' hLay hm'
            obtain ⟨Rtail, hToProb, hFromProb⟩ :=
              bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
            refine hQ true ps' m' (hBack ps' m' (fperm% hm')) (fun _ _ _ _ => rfl) fun _ =>
              ⟨hbuf0, hpo0, pws, dsProbBufsOfWords pws nW.toNat pW.toNat ngW.toNat, Rtail, hpwsB,
                hLay, fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
          have hmOut : (cell64 probOutPtr ps0.n ⋆ cell64 (probOutPtr + 8#64) ps0.p ⋆
              cell64 (probOutPtr + 16#64) ps0.nGroups ⋆ cell64 (probOutPtr + 24#64) ps0.pX ⋆
              cell64 (probOutPtr + 32#64) ps0.pY ⋆ cell64 (probOutPtr + 40#64) ps0.pLamPos ⋆
              cell64 (probOutPtr + 48#64) ps0.pLamNeg ⋆ cell64 (probOutPtr + 56#64) ps0.pRho ⋆
              cell64 (probOutPtr + 64#64) ps0.pLo ⋆ cell64 (probOutPtr + 72#64) ps0.pHi ⋆
              cell64 (probOutPtr + 80#64) ps0.pGroupPtr ⋆
              cell64 (probOutPtr + 88#64) ps0.pGroupKind ⋆
              cell64 (probOutPtr + 96#64) ps0.pGroupW ⋆ Rhdr) mem := by
            rw [bwenProbMem_eq_cells] at hm1; dsimp only [Rhdr, Hdr8]; exact fperm% hm1
          clear hm1
          sym =>
            fsteps
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have h0 : expBv = 0#64 := by assumption
                exact (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.2.2.2.2.2.2.1
                  (by change expNat = 0; rw [← hexpToNat, h0]; rfl)
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                exact (show totW ≠ expBv from by assumption) (BitVec.eq_of_toNat_eq
                  ((decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.2.2.2.2.2.2.2.1.trans
                    hexpToNat.symm))
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                exact (show blen ≠ expBv from by assumption) (BitVec.eq_of_toNat_eq (by
                  rw [hexpToNat]; dsimp only [expNat, nW, pW, ngW]
                  rw [hblen, hbl8, Nat.mul_comm, hhdr.2.2.2.2.2.2.2.2.2.2.2]))
            · tactic =>
                obtain ⟨hn1, hnM, hp1, hpM, hngP, hszEq, htotNat⟩ :=
                  parse_prob_dims (totW := totW) hblen hbl8 hexpToNat (by assumption)
                    (by assumption) (by assumption)
                have hngPos : ngW.toNat > 0 :=
                  (show (0 : BitVec 64).toNat < ngW.toNat from by assumption)
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p; let offLo := offRho + p
                let offHi := offLo + p; let offGPtr := offHi + p
                let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
                let offGW := offGKind + bwenAlign8 (ng * 4) / 8
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX), bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp), bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho), bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi), bufPtr + BitVec.ofNat 64 (8 * offGPtr),
                   bufPtr + BitVec.ofNat 64 (8 * offGKind), bufPtr + BitVec.ofNat 64 (8 * offGW)⟩
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                have hGrp := bwenProb_ptrs_grp bufPtr nW pW ngW (Nat.le_trans hngP hpM)
                refine hFinish ps' _ ⟨hpwsGe8, by assumption, by assumption, by assumption,
                  rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hszEq, htotNat,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  fun _ => ⟨rfl, rfl, rfl,
                    (by simp only [dsProbBufsOfWords, hngPos, ↓reduceIte]; rfl),
                    (by simp only [dsProbBufsOfWords, hngPos, ↓reduceIte]; rfl),
                    (by simp only [dsProbBufsOfWords, hngPos, ↓reduceIte]; rfl)⟩,
                  fun h0 => absurd h0 (Nat.ne_of_gt hngPos)⟩ ?_
                rw [bwenProbMem_eq_cells]
                dsimp only [ps', offX, offY, offLp, offLn, offRho, offLo, offHi, offGPtr,
                  offGKind, offGW, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.2,
                  ← hGrp.1, ← hGrp.2]
                fperm
            · tactic =>
                obtain ⟨hn1, hnM, hp1, hpM, hngP, hszEq, htotNat⟩ :=
                  parse_prob_dims (totW := totW) hblen hbl8 hexpToNat (by assumption)
                    (by assumption) (by assumption)
                have hng0 : ngW.toNat = 0 :=
                  Nat.eq_zero_of_not_pos
                    (show ¬((0 : BitVec 64).toNat < ngW.toNat) from by assumption)
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p; let offLo := offRho + p
                let offHi := offLo + p
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX), bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp), bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho), bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi), 0#64, 0#64, 0#64⟩
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                refine hFinish ps' _ ⟨hpwsGe8, by assumption, by assumption, by assumption,
                  rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hszEq, htotNat,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  fun hpos => absurd (hng0 ▸ hpos) (Nat.not_lt_zero _),
                  fun _ => ⟨rfl, rfl, rfl⟩⟩ ?_
                rw [bwenProbMem_eq_cells]
                dsimp only [ps', offX, offY, offLp, offLn, offRho, offLo, offHi, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1]
                fperm
  · sym => fsteps; tactic => exact hRetFalse fun _ _ h _ => hal h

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

set_option framecalc.normIdx true in
set_option framecalc.foldPk true in
private theorem ds_val_meta_grp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {J : Cont []}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {Rgrp : Mem 64 → Prop}
    {mem : Mem 64}
    (hpM : ps.p.toNat ≤ bwenMaxDim)
    (hgL : ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat)
    (hmU : (cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
      cell64 (probPtr + 88#64) ps.pGroupKind ⋆ cell64 (probPtr + 96#64) ps.pGroupW ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ Rgrp) mem)
    (hRetF : Q (false, ()) mem)
    (hRetOk : DsValMetaGrpOk ps pb → J () mem) :
    wp Γ Q X (dsValMetaGrpSub probPtr ps.p (J, ())) mem := by
  dsimp only [dsValMetaGrpSub]
  sym =>
    fsteps_nogrp
    all_goals ftactic => try (guard_target = Q (false, ()) mem; exact hRetF)
    · -- `n_groups > 0`: group validation loop
      ftactic =>
        have hngPos : ps.nGroups.toNat > 0 :=
          (show (0 : BitVec 64).toNat < ps.nGroups.toNat from by assumption)
        have hngLe : ps.nGroups.toNat ≤ ps.p.toNat := Nat.not_lt.mp (by assumption)
        have hngNe : ps.nGroups ≠ 0#64 := fun h => by rw [h] at hngPos; cases hngPos
        obtain ⟨hgpL, hgkL, hgwL⟩ := hgL hngPos hngLe
        have h0Gp : 0 < pb.gPtrWs.length := hgpL ▸ Nat.succ_pos _
        have hLastGp : ps.nGroups.toNat < pb.gPtrWs.length := hgpL ▸ Nat.lt_succ_self _
        simp only [hngNe, ↓reduceIte] at hmU
        have hmGrp : (cell64 (probPtr + 16#64) ps.nGroups ⋆
            cell64 (probPtr + 80#64) ps.pGroupPtr ⋆ cell64 (probPtr + 88#64) ps.pGroupKind ⋆
            cell64 (probPtr + 96#64) ps.pGroupW ⋆
            array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws ⋆ Rgrp) mem := fperm% hmU
        clear hmU
        sym =>
          fsteps_nogrp
          all_goals ftactic => try (guard_target = Q (false, ()) mem; exact hRetF)
          ftactic =>
            have hgp0 : (pb.gPtrWs.getD 0 0#32).toNat = 0 := by
              rw [← getElem_eq_getD pb.gPtrWs 0#32 h0Gp rfl]
              have h0 : BitVec.zeroExtend 64 (pb.gPtrWs[0]'h0Gp) = 0#64 := by assumption
              have h1 := congrArg BitVec.toNat h0
              rwa [setWidth64_toNat_32] at h1
            have hpp0 : ps.pGroupPtr ≠ 0#64 := by assumption
            have hpk0 : ps.pGroupKind ≠ 0#64 := by assumption
            have hpw0 : ps.pGroupW ≠ 0#64 := by assumption
            refine wp_loop_inv_same (ts := [i64])
              (DsValMetaGrpInv pb ps.p.toNat ps.nGroups.toNat)
              (fun (g, ()) => ps.nGroups.toNat - g.toNat)
              (fun Jg hJg => by
                sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
              (fun Jg (g, ()) hinvG ihG => ?_)
            sym =>
              fsteps
              · tactic => exact (step64_nat (by assumption) hngLe hpM).2.1
              · tactic =>
                  exact dsValMetaGrpInv_step hpM hngLe hgpL hgkL hgwL (by assumption)
                    hinvG (by assumption) (by assumption) (by assumption)
                    (by assumption) (by assumption)
              · tactic =>
                  have hgpLast : (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat := by
                    rw [← getElem_eq_getD pb.gPtrWs 0#32 hLastGp rfl]
                    have h : BitVec.zeroExtend 64 (pb.gPtrWs[ps.nGroups.toNat]'hLastGp) =
                      ps.p := by assumption
                    have h1 := congrArg BitVec.toNat h
                    rwa [setWidth64_toNat_32] at h1
                  have hgEq : g.toNat = ps.nGroups.toNat :=
                    Nat.le_antisymm hinvG.1 (by
                      first | assumption | exact Nat.not_lt.mp (by assumption))
                  exact ⟨hngLe, fun _ =>
                    ⟨hpp0, hpk0, hpw0, hgpL, hgkL, hgwL, hgp0, hgpLast,
                     fun k => hinvG.2 k (hgEq.symm ▸ k.isLt)⟩⟩
    · -- `n_groups == 0`
      tactic =>
        have hng0 : ps.nGroups.toNat = 0 :=
          Nat.eq_zero_of_not_pos
            (show ¬((0 : BitVec 64).toNat < ps.nGroups.toNat) from by assumption)
        exact ⟨hng0.symm ▸ Nat.zero_le _, fun hpos => absurd (hng0 ▸ hpos) (Nat.not_lt_zero _)⟩

public theorem bwen_ds_validate_meta_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsValidateMetaSpec xs m Q X →
      Func.wp Γ bwen_ds_validate_meta_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  dsimp only [Func.wp, bwen_ds_validate_meta_body]
  by_cases hp0 : probPtr = 0#64
  · subst hp0; sym => fsteps; tactic => rfl
  obtain ⟨ps, pb, R, hm, hLens, hQ⟩ := hNonNull hp0
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  obtain ⟨Ry, hmY⟩ := probMem_view_y hm
  obtain ⟨Rg, hmG⟩ := probMem_view_grp hm
  clear hm
  sym =>
    fsteps
    all_goals ftactic => try exact hRetF
    · -- `y[0..n)` finiteness loop
      ftactic =>
        have hn1 : 1 ≤ ps.n.toNat := pos_of_ne0 (by assumption)
        have hp1 : 1 ≤ ps.p.toNat := pos_of_ne0 (by assumption)
        have hnM : ps.n.toNat ≤ bwenMaxDim :=
          Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < ps.n.toNat) from by assumption)
        have hpM : ps.p.toNat ≤ bwenMaxDim :=
          Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < ps.p.toNat) from by assumption)
        obtain ⟨hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL⟩ := hLens hnM hpM
        refine wp_loop_inv_same (ts := [i64])
          (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
            ∀ k, k < i.toNat → f64IsFinite (pb.yWs.getD k 0#64) = true)
          (fun (i, ()) => ps.n.toNat - i.toNat)
          (fun J1 hJ1 => by
            sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
          (fun J1 (i, ()) hinv1 ih1 => ?_)
        rcases hinv1 with ⟨hiLe, hyFin⟩
        sym =>
          fsteps_nogrp
          · tactic => exact (step64_nat (by assumption) (Nat.le_refl _) hnM).2.1
          · tactic => exact fin_loop_step hnM hyL (by assumption) hyFin (by assumption)
          · tactic => exact hRetF
          · -- After `y` loop: `if (n_groups > 0)` via `ds_val_meta_grp_wp`
            fsteps_nogrp
            fstep
            ftactic =>
              have hpx : ps.pX ≠ 0#64 := by assumption
              have hpy : ps.pY ≠ 0#64 := by assumption
              have hplp : ps.pLamPos ≠ 0#64 := by assumption
              have hpln : ps.pLamNeg ≠ 0#64 := by assumption
              have hprho : ps.pRho ≠ 0#64 := by assumption
              have hplo : ps.pLo ≠ 0#64 := by assumption
              have hphi : ps.pHi ≠ 0#64 := by assumption
              have hiEq : i.toNat = ps.n.toNat :=
                Nat.le_antisymm hiLe (by first | assumption | exact Nat.not_lt.mp (by assumption))
              have hRetOk : DsValMetaGrpOk ps pb → J () mem := fun ⟨hngLe, hGrps⟩ => by
                apply hJ () mem; sym => fsteps; tactic =>
                  exact hQ true fun _ =>
                    ⟨hn1, hnM, hp1, hpM, hngLe, hpx, hpy, hplp, hpln, hprho, hplo, hphi,
                     hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
                     fun k => hyFin k.val (hiEq.symm ▸ k.isLt), hGrps⟩
              clear hJ ih1 hmY
              fsplit_wp (ds_val_meta_grp_wp hpM hgL hmG hRetF hRetOk)

public theorem bwen_ds_validate_col_meta_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsValidateColMetaSpec xs m Q X →
      Func.wp Γ bwen_ds_validate_col_meta_body xs m Q X := by
  rintro ⟨probPtr, j, bj, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hQ⟩
  dsimp only [Func.wp, bwen_ds_validate_col_meta_body]
  rcases hMeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, hloL, hhiL, _, _⟩
  obtain ⟨Rc, hmU⟩ := probMem_view_colMeta hm
  clear hm
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  sym =>
    fsteps
    all_goals ftactic => try exact hRetF
    tactic =>
      have glp := getElem_eq_getD pb.lpWs 0#64 (hlpL ▸ hjLt) rfl
      have gln := getElem_eq_getD pb.lnWs 0#64 (hlnL ▸ hjLt) rfl
      have grh := getElem_eq_getD pb.rhoWs 0#64 (hrhoL ▸ hjLt) rfl
      have glo := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
      have ghi := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
      have hlpF := glp ▸ (f64IsFinite_iff_expMask
        (pb.lpWs[j.toNat]'(hlpL ▸ hjLt))).mpr (by assumption)
      have hlnF := gln ▸ (f64IsFinite_iff_expMask
        (pb.lnWs[j.toNat]'(hlnL ▸ hjLt))).mpr (by assumption)
      have hrhF := grh ▸ (f64IsFinite_iff_expMask
        (pb.rhoWs[j.toNat]'(hrhoL ▸ hjLt))).mpr (by assumption)
      have hbjF := (f64IsFinite_iff_expMask bj).mpr (by assumption)
      have hlpNN := (fcmpLeaf_ge_zero_iff hlpF).mp (glp ▸ by assumption)
      have hlnNN := (fcmpLeaf_ge_zero_iff hlnF).mp (gln ▸ by assumption)
      have hrhNN := (fcmpLeaf_ge_zero_iff hrhF).mp (grh ▸ by assumption)
      obtain ⟨loO, hiO, hdl, hdh, hob⟩ := lo_hi_decoded_of_checks
        (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
        (by rw [← glo, bv64_and_absMask_toNat, bv64_toNat_infMask]
            first | assumption | exact Nat.not_lt.mpr (by assumption))
        (by rw [← ghi, bv64_and_absMask_toNat, bv64_toNat_infMask]
            first | assumption | exact Nat.not_lt.mpr (by assumption))
        (glo ▸ ghi ▸ by assumption) (glo ▸ by assumption) (ghi ▸ by assumption)
      obtain ⟨hloS, hhiS⟩ := loSat_hiSat_of_fcmp hbjF hdl hdh
        (glo ▸ by assumption) (ghi ▸ by assumption)
      exact hQ true fun _ =>
        ⟨⟨hlpF, hlpNN, hlnF, hlnNN, hrhF, hrhNN, loO, hiO, hdl, hdh, hob⟩,
         ⟨hbjF, loO, hiO, hdl, hdh, hloS, hhiS⟩⟩

public theorem bwen_ds_coord_reg_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenDsCoordRegHiSpec xs m Q X →
      Func.wp Γ bwen_ds_coord_reg_hi_body xs m Q X := by
  rintro ⟨probPtr, j, bj, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hCol, hbjF, hQ⟩
  dsimp only [Func.wp, bwen_ds_coord_reg_hi_body]
  rcases hMeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, _, _, _, _⟩
  obtain ⟨Rr, hmU⟩ := probMem_view_reg hm
  clear hm
  have hjLp : j.toNat < pb.lpWs.length := hlpL ▸ hjLt
  have hjLn : j.toNat < pb.lnWs.length := hlnL ▸ hjLt
  have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLt
  have glp := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
  have gln := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
  have grh := getElem_eq_getD pb.rhoWs 0#64 hjRh rfl
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJrho : ∀ r1 : BitVec 64,
          (f64IsFinite r1 = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
              P.lamPos ⟨j.toNat, hj⟩ * ratPosPart (f64ValRat bj) +
                P.lamNeg ⟨j.toNat, hj⟩ * ratNegPart (f64ValRat bj) ≤ f64ValRat r1) →
          J (r1, ()) mem := by
        intro r1 hr1
        apply hJ (r1, ()) mem
        sym =>
          fsteps
          · fcall hMulHi; rename_i b2 hb2
            fsteps
            fcall hMulHi; rename_i rb2 hrb2
            fsteps
            fcall hMulHi; rename_i hrb hhrb
            fsteps
            fcall hAddHi; rename_i rTot hrTot
            fsteps
            tactic =>
              intro hF P hVal hj
              obtain ⟨hr1F, hhrbF, hadd⟩ := hrTot hF
              obtain ⟨_, hrb2F, h1⟩ := hhrb hhrbF
              obtain ⟨_, hb2F, h2⟩ := hrb2 hrb2F
              obtain ⟨_, _, h3⟩ := hb2 hb2F
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
              have hrhoEq : f64ValRat (pb.rhoWs[j.toNat]'hjRh) = P.rho ⟨j.toNat, hj⟩ := by
                rw [grh]; exact hCj.2.2.2.2.2.1
              rw [hhalf] at h1; rw [hrhoEq] at h2
              have hm1 := Rat.mul_le_mul_of_nonneg_left h3 (P.hrho ⟨j.toNat, hj⟩)
              have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm1 h2)
                (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
              have hQ2 : (P.rho ⟨j.toNat, hj⟩ / 2) * ratSq (f64ValRat bj) ≤ f64ValRat hrb := by
                unfold ratSq; rw [rat_div2_mul_eq]; exact Rat.le_trans hm2 h1
              unfold UnifiedProb.penCoord
              exact Rat.le_trans (rat_add_le_add (hr1 hr1F P hVal hj) hQ2) hadd
          · tactic =>
              intro hF P hVal hj
              have hb0 : f64ValRat bj = 0 := by
                by_cases h0 : f64ValRat bj = 0
                · exact h0
                · exact absurd ((show fcmpLeaf .ne .d bj 0#64 = false from by assumption).symm.trans
                    ((fcmpLeaf_ne_zero_iff hbjF).mpr h0)) Bool.false_ne_true
              have hL1 := hr1 hF P hVal hj
              unfold UnifiedProb.penCoord ratSq
              rw [hb0, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]; rwa [hb0] at hL1
          · tactic =>
              intro hF P hVal hj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              have hr0 : P.rho ⟨j.toNat, hj⟩ = 0 :=
                rat_eq_zero_of_fcmp_gt_false (grh ▸ hCj.2.2.2.2.1) (grh ▸ hCj.2.2.2.2.2.1)
                  (P.hrho ⟨j.toNat, hj⟩) (by assumption)
              have hL1 := hr1 hF P hVal hj
              unfold UnifiedProb.penCoord
              rw [hr0, Rat.div_def, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]; exact hL1
      clear hJ
      have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
      by_cases hgt : fcmpLeaf .gt .d bj 0#64 = true
      · have hpos : 0 < f64ValRat bj := (fcmpLeaf_gt_zero_iff hbjF).mp hgt
        have hltF : fcmpLeaf .lt .d bj 0#64 = false :=
          Bool.eq_false_iff.mpr fun hlt =>
            Rat.not_lt.mpr (Rat.le_of_lt hpos) ((fcmpLeaf_lt_zero_iff hbjF).mp hlt)
        sym =>
          fsteps
          · fcall hMulHi; rename_i m1 hm1
            fsteps
            fcall hAddHi; rename_i r1 hr1
            fsteps
            tactic =>
              intro hr1F P hVal hj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              obtain ⟨_, hm1F, hadd⟩ := hr1 hr1F
              obtain ⟨_, _, hmul⟩ := hm1 hm1F
              rw [show f64ValRat (pb.lpWs[j.toNat]'hjLp) = P.lamPos ⟨j.toNat, hj⟩ from
                glp ▸ hCj.2.1] at hmul
              rw [hz0, Rat.zero_add] at hadd
              rw [ratPosPart_of_pos hpos, ratNegPart_of_pos hpos, Rat.mul_zero, Rat.add_zero]
              exact Rat.le_trans hmul hadd
          · tactic =>
              intro _ P hVal hj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              have hlp0 : P.lamPos ⟨j.toNat, hj⟩ = 0 :=
                rat_eq_zero_of_fcmp_gt_false (glp ▸ hCj.1) (glp ▸ hCj.2.1)
                  (P.hlamPos ⟨j.toNat, hj⟩) (by assumption)
              rw [hz0, hlp0, ratPosPart_of_pos hpos, ratNegPart_of_pos hpos,
                Rat.zero_mul, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
      · have hgtF : fcmpLeaf .gt .d bj 0#64 = false := Bool.eq_false_iff.mpr hgt
        by_cases hlt : fcmpLeaf .lt .d bj 0#64 = true
        · have hneg : f64ValRat bj < 0 := (fcmpLeaf_lt_zero_iff hbjF).mp hlt
          sym =>
            fsteps
            · fcall hMulHi; rename_i m1 hm1
              fsteps
              fcall hAddHi; rename_i r1 hr1
              fsteps
              tactic =>
                intro hr1F P hVal hj
                have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
                obtain ⟨_, hm1F, hadd⟩ := hr1 hr1F
                obtain ⟨_, _, hmul⟩ := hm1 hm1F
                rw [show f64ValRat (pb.lnWs[j.toNat]'hjLn) = P.lamNeg ⟨j.toNat, hj⟩ from
                  gln ▸ hCj.2.2.2.1, f64ValRat_neg] at hmul
                rw [hz0, Rat.zero_add] at hadd
                rw [ratPosPart_of_neg hneg, ratNegPart_of_neg hneg, Rat.mul_zero, Rat.zero_add]
                exact Rat.le_trans hmul hadd
            · tactic =>
                intro _ P hVal hj
                have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
                have hln0 : P.lamNeg ⟨j.toNat, hj⟩ = 0 :=
                  rat_eq_zero_of_fcmp_gt_false (gln ▸ hCj.2.2.1) (gln ▸ hCj.2.2.2.1)
                    (P.hlamNeg ⟨j.toNat, hj⟩) (by assumption)
                rw [hz0, hln0, ratPosPart_of_neg hneg, ratNegPart_of_neg hneg,
                  Rat.mul_zero, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
        · have hltF : fcmpLeaf .lt .d bj 0#64 = false := Bool.eq_false_iff.mpr hlt
          sym =>
            fsteps
            tactic =>
              intro _ P hVal hj
              have hb0 : f64ValRat bj = 0 := rat_eq_zero_of_not_pos_not_neg
                (fun hp => hgt ((fcmpLeaf_gt_zero_iff hbjF).mpr hp))
                (fun hn => hlt ((fcmpLeaf_lt_zero_iff hbjF).mpr hn))
              rw [hz0, hb0, ratPosPart_zero, ratNegPart_zero,
                Rat.mul_zero, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl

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
  rcases hMeta with ⟨hn1, hnM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  obtain ⟨Rny, hmNY⟩ := probMem_view_ny (fperm% hm)
  let Rbase : Mem 64 → Prop := ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
    DsOutRestCtx outPtr out0 ⋆ R
  have hRetCtx : ∀ (ok : Bool) (lo hi inv ct en err : BitVec 64) (m' : Mem 64),
      (cell64 (outPtr + 32#64) lo ⋆ cell64 (outPtr + 40#64) hi ⋆
       cell64 (outPtr + 48#64) inv ⋆ cell64 (outPtr + 56#64) ct ⋆
       cell64 (outPtr + 64#64) en ⋆ cell64 (outPtr + 160#64) err ⋆ Rbase) m' →
      (ok = true → DualCtxSound ps.n.toNat thetaWs { out0 with
        tmp_lo := lo, tmp_hi := hi, inv_1mc_hi := inv, ct_hi := ct, eta_n := en, errCode := err }) →
      Q (ok, ()) m' := by
    intro ok lo hi inv ct en err m' hm' hs
    let out' : BwenDsOutStruct := { out0 with
      tmp_lo := lo, tmp_hi := hi, inv_1mc_hi := inv, ct_hi := ct, eta_n := en, errCode := err }
    refine hQ ok out' m' rfl rfl rfl rfl rfl rfl rfl ?_ hs
    rw [bwenDsOutMem_eq_ctx, show DsOutRestCtx outPtr out' = DsOutRestCtx outPtr out0 from rfl]
    dsimp only [out', Rbase] at hm' ⊢; exact fperm% hm'
  have hmLoop : (array64 thetaPtr thetaWs ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆
      (ProbMem probPtr ps pb ⋆ cell64 (outPtr + 32#64) out0.tmp_lo ⋆
       cell64 (outPtr + 40#64) out0.tmp_hi ⋆ cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆
       cell64 (outPtr + 56#64) out0.ct_hi ⋆ cell64 (outPtr + 64#64) out0.eta_n ⋆
       DsOutRestCtx outPtr out0 ⋆ R)) mem := by
    rw [bwenDsOutMem_eq_ctx] at hm; exact fperm% hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmNY
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
          ∀ k, k < i.toNat → f64IsFinite (thetaWs.getD k 0#64) = true)
        (fun (i, ()) => ps.n.toNat - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
        (fun J1 (i, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hiLe, hthFin⟩
      sym =>
        fsteps_nogrp
        · tactic => exact (step64_nat (by assumption) (Nat.le_refl _) hnM).2.1
        · tactic => exact fin_loop_step hnM hthL (by assumption) hthFin (by assumption)
        · tactic =>
            refine hRetCtx false out0.tmp_lo out0.tmp_hi out0.inv_1mc_hi out0.ct_hi out0.eta_n
              bwenErrDualNonfin _ ?_ (fun h => nomatch h)
            dsimp only [Rbase, bwenErrDualNonfin]; fperm
        · -- Call `iv_norm2_sq_f64`
          ftactic =>
            let Rnorm : Mem 64 → Prop :=
              ProbMem probPtr ps pb ⋆ cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆
              cell64 (outPtr + 56#64) out0.ct_hi ⋆ cell64 (outPtr + 64#64) out0.eta_n ⋆
              cell64 (outPtr + 160#64) out0.errCode ⋆ DsOutRestCtx outPtr out0 ⋆ R
            have hmN : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                array64 thetaPtr thetaWs ⋆ Rnorm) mem := by
              dsimp only [Rnorm]; exact fperm% hmLoop
            clear hmLoop
            refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
              (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                ⟨thetaWs, out0.tmp_lo, out0.tmp_hi, Rnorm,
                hmN, hthL, hn58, fun ok lo' hi' m' hm' hok => ?_⟩)
            have hm1 : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
                cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆ cell64 (outPtr + 56#64) out0.ct_hi ⋆
                cell64 (outPtr + 64#64) out0.eta_n ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆
                Rbase) m' := by
              dsimp only [Rnorm] at hm'; dsimp only [Rbase]; exact fperm% hm'
            clear hm' hmN
            have hErr1 : ∀ m2,
                (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
                 cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆ cell64 (outPtr + 56#64) out0.ct_hi ⋆
                 cell64 (outPtr + 64#64) out0.eta_n ⋆
                 cell64 (outPtr + 160#64) bwenErrDualNonfin ⋆ Rbase) m2 →
                Q (false, ()) m2 := fun m2 hm2 =>
              hRetCtx false lo' hi' out0.inv_1mc_hi out0.ct_hi out0.eta_n bwenErrDualNonfin m2 hm2
                (fun h => nomatch h)
            cases ok
            · sym => fsteps; tactic => refine hErr1 _ ?_; dsimp only [bwenErrDualNonfin]; fperm
            sym =>
              fsteps_nogrp
              fcall hSqrtHi; rename_i tauHi hTau
              fsteps_nogrp
              fcall hMulHi; rename_i nuHi hNu
              fsteps_nogrp
              fcall hSubLo; rename_i denomLo hDen
              fsteps_nogrp
              fstep
              ftactic =>
                have hFail1 : J () m' := hJ () m' (by
                  sym => fsteps; tactic => refine hErr1 _ ?_; dsimp only [bwenErrDualNonfin]; fperm)
                clear hJ
                sym =>
                  fsteps_nogrp
                  fcall hDivHi; rename_i coeffHi hCoeff
                  fsteps_nogrp
                  fcall hMulHi; rename_i nEta hNEta
                  fsteps_nogrp
                  fcall hDivHi; rename_i etaN hEtaN
                  fsteps_nogrp
                  fcall hSubLo; rename_i oneMcLo h1mc
                  fsteps_nogrp
                  fstep
                  ftactic =>
                    have hFail2 : J () m' := hJ () m' (by
                      sym => fsteps; tactic =>
                        refine hErr1 _ ?_; dsimp only [bwenErrDualNonfin]; fperm)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      fcall hDivHi; rename_i inv1mcHi hInv1mc
                      fsteps_nogrp
                      fcall hMulHi; rename_i ctHi hCt
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hFail3 : J () m' := hJ () m' (by
                          sym => fsteps; tactic =>
                            refine hErr1 _ ?_; dsimp only [bwenErrDualNonfin]; fperm)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine hRetCtx true lo' hi' inv1mcHi ctHi etaN out0.errCode _
                              (by fperm) fun _ => ?_
                            have htauF := (f64IsFinite_iff_expMask tauHi).mpr (by assumption)
                            have hinvF := (f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption)
                            have hetaNF := (f64IsFinite_iff_expMask etaN).mpr (by assumption)
                            have hctF := (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
                            have hdenF := (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
                            have h1mcF := (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
                            have hdenPos := (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                            have h1mcPos := (fcmpLeaf_gt_zero_iff h1mcF).mp (by assumption)
                            obtain ⟨_, _, _, hthAll, _, hnormLe⟩ := hok rfl
                            obtain ⟨_, _, htauNN, htauSq⟩ := hTau htauF
                            obtain ⟨_, _, _, hinvLe⟩ := hInv1mc hinvF
                            obtain ⟨hcoeffF, _, hctLe⟩ := hCt hctF
                            obtain ⟨hnuF, _, _, hcoeffLe⟩ := hCoeff hcoeffF
                            obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF
                            obtain ⟨_, _, hnuLe⟩ := hNu hnuF
                            obtain ⟨_, _, hdenLe⟩ := hDen hdenF
                            obtain ⟨_, _, hnEtaLe⟩ := hNEta hnEtaF
                            obtain ⟨_, _, h1mcLe⟩ := h1mc h1mcF
                            exact dualCtxSound_of_bounds
                              (out1 := { out0 with tmp_lo := lo', tmp_hi := hi' })
                              hnM hthL hthAll hnormLe htauF hinvF hetaNF hctF hdenPos h1mcPos
                              htauNN htauSq hinvLe hctLe hcoeffLe hetaNLe
                              hnuLe hdenLe hnEtaLe h1mcLe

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
  have hY := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) := by
    unfold dot
    exact finSum_congr_dim hPn _ _ fun k _ hk2 => by dsimp only; rw [(hY ⟨k, hk2⟩).2]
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
  rcases hMeta with ⟨hn1, hnM, _, _, _, _, _, _, _, _, _, _, _, hyL, _, _, _, _, _, _, _⟩
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  obtain ⟨Rny, hmNY⟩ := probMem_view_ny (fperm% hm)
  let Rctx : Mem 64 → Prop :=
    cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆ cell64 (outPtr + 56#64) out0.ct_hi ⋆
    cell64 (outPtr + 64#64) out0.eta_n ⋆ DsOutRestCtx outPtr out0
  have hRetFit : ∀ (fitLo lo hi err : BitVec 64) (m' : Mem 64),
      (cell64 (outPtr + 32#64) lo ⋆ cell64 (outPtr + 40#64) hi ⋆
       cell64 (outPtr + 160#64) err ⋆ ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
       Rctx ⋆ R) m' →
      (f64IsFinite fitLo = true →
        (∀ i : Fin ps.n.toNat, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          f64ValRat fitLo ≤ dot P.y θ - (1 / 2) * normSq θ) →
      Q (fitLo, ()) m' := by
    intro fitLo lo hi err m' hm' hpost
    let out' : BwenDsOutStruct := { out0 with tmp_lo := lo, tmp_hi := hi, errCode := err }
    refine hQ fitLo out' m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ hpost
    rw [bwenDsOutMem_eq_ctx, show DsOutRestCtx outPtr out' = DsOutRestCtx outPtr out0 from rfl]
    dsimp only [out', Rctx] at hm' ⊢; exact fperm% hm'
  have hFailFit : ∀ (lo hi : BitVec 64) (m' : Mem 64),
      (cell64 (outPtr + 32#64) lo ⋆ cell64 (outPtr + 40#64) hi ⋆
       cell64 (outPtr + 160#64) bwenErrDualNonfin ⋆ ProbMem probPtr ps pb ⋆
       array64 thetaPtr thetaWs ⋆ Rctx ⋆ R) m' →
      Q (ivNInfBits, ()) m' := fun lo hi m' hm' =>
    hRetFit ivNInfBits lo hi bwenErrDualNonfin m' hm'
      (fun h => by rw [f64IsFinite_ninf] at h; cases h)
  have hmU : (array64 thetaPtr thetaWs ⋆ cell64 (outPtr + 32#64) out0.tmp_lo ⋆
      cell64 (outPtr + 40#64) out0.tmp_hi ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆
      (ProbMem probPtr ps pb ⋆ Rctx ⋆ R)) mem := by
    rw [bwenDsOutMem_eq_ctx] at hm; dsimp only [Rctx]; exact fperm% hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
          ∀ k, k < i.toNat → f64IsFinite (thetaWs.getD k 0#64) = true)
        (fun (i, ()) => ps.n.toNat - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
        (fun J1 (i, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hiLe, hthFin⟩
      sym =>
        fsteps_nogrp
        · tactic => exact (step64_nat (by assumption) (Nat.le_refl _) hnM).2.1
        · tactic => exact fin_loop_step hnM hthL (by assumption) hthFin (by assumption)
        · tactic =>
            refine hFailFit out0.tmp_lo out0.tmp_hi _ ?_
            dsimp only [bwenErrDualNonfin]; fperm
        · -- Call `iv_dot_f64(y, theta, n, &out->tmp_lo, &out->tmp_hi)`
          ftactic =>
            clear hmNY
            let Rdot : Mem 64 → Prop :=
              ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
              cell64 (outPtr + 160#64) out0.errCode ⋆ Rctx ⋆ R
            have hmD : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                Rdot) mem := by dsimp only [Rdot]; exact fperm% hmU
            clear hmU
            refine head_wp_call (vs :=
              (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
              (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, Rdot, hmD,
                fun mR hmR =>
                  ⟨probMem_view_yArr (fperm% hmR),
                   ⟨ProbMem probPtr ps pb ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆ Rctx ⋆ R,
                    fperm% hmR⟩⟩,
                hyL, hthL, hn58, fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
            clear hmD
            cases ok1
            · have hm1E : (cell64 (outPtr + 160#64) out0.errCode ⋆
                  (cell64 (outPtr + 32#64) ytLo ⋆ cell64 (outPtr + 40#64) ytHi ⋆
                   ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ Rctx ⋆ R)) m1 := by
                dsimp only [Rdot] at hm1; exact fperm% hm1
              clear hm1
              sym => fsteps; tactic =>
                refine hFailFit ytLo ytHi _ ?_; dsimp only [bwenErrDualNonfin]; fperm
            have hmN : (cell64 (outPtr + 32#64) ytLo ⋆ cell64 (outPtr + 40#64) ytHi ⋆
                array64 thetaPtr thetaWs ⋆
                (ProbMem probPtr ps pb ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆ Rctx ⋆ R)) m1 := by
              dsimp only [Rdot] at hm1; exact fperm% hm1
            clear hm1
            sym =>
              fsteps
              ftactic =>
                refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                    ⟨thetaWs, ytLo, ytHi,
                     ProbMem probPtr ps pb ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆ Rctx ⋆ R,
                    hmN, hthL, hn58, fun ok2 ttLo ttHi m2 hm2 hok2 => ?_⟩)
                have hm2U : (cell64 (outPtr + 32#64) ttLo ⋆ cell64 (outPtr + 40#64) ttHi ⋆
                    cell64 (outPtr + 160#64) out0.errCode ⋆
                    (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ Rctx ⋆ R)) m2 :=
                  fperm% hm2
                clear hmN hm2
                cases ok2
                · sym => fsteps; tactic =>
                    refine hFailFit ttLo ttHi _ ?_; dsimp only [bwenErrDualNonfin]; fperm
                sym =>
                  fsteps_nogrp
                  fcall hMulHi; rename_i halfTt hHalfTt
                  fsteps_nogrp
                  fcall hSubLo; rename_i fitLo hFitLo
                  fsteps_nogrp
                  · tactic =>
                      refine hRetFit fitLo ttLo ttHi out0.errCode m2 (fperm% hm2U) fun hfitF => ?_
                      obtain ⟨_, _, _, hytLe, _⟩ := hok1 rfl
                      obtain ⟨_, _, _, hthAll, _, httGe⟩ := hok2 rfl
                      obtain ⟨_, hhtF, hsub⟩ := hFitLo hfitF
                      obtain ⟨_, _, hmul⟩ := hHalfTt hhtF
                      exact ⟨hthAll, fun P hVal => dualFitLo_sound hytLe httGe hsub hmul hVal⟩
                  · tactic =>
                      refine hFailFit ttLo ttHi _ ?_; dsimp only [bwenErrDualNonfin]; fperm

public theorem bwen_ds_enclose_col_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenDsEncloseColSpec xs m Q X →
      Func.wp Γ bwen_ds_enclose_col_body xs m Q X := by
  rintro ⟨s, a2, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  dsimp only [Func.wp, bwen_ds_enclose_col_body]
  let Rrest : Mem 64 → Prop := cell64 (outPtr + 160#64) out0.errCode ⋆ DsOutRestCtx outPtr out0 ⋆ R
  have hmU : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
      cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆ cell64 (outPtr + 56#64) out0.ct_hi ⋆
      cell64 (outPtr + 64#64) out0.eta_n ⋆ Rrest) mem := by
    rw [bwenDsOutMem_eq_ctx] at hm; dsimp only [Rrest]; exact fperm% hm
  clear hm
  have hPack : ∀ (lo hi : BitVec 64) (m' : Mem 64),
      (cell64 (outPtr + 32#64) lo ⋆ cell64 (outPtr + 40#64) hi ⋆
       cell64 (outPtr + 48#64) out0.inv_1mc_hi ⋆ cell64 (outPtr + 56#64) out0.ct_hi ⋆
       cell64 (outPtr + 64#64) out0.eta_n ⋆ Rrest) m' →
      (BwenDsOutMem outPtr { out0 with tmp_lo := lo, tmp_hi := hi } ⋆ R) m' := by
    intro lo hi m' hm'
    rw [bwenDsOutMem_eq_ctx,
      show DsOutRestCtx outPtr { out0 with tmp_lo := lo, tmp_hi := hi } =
        DsOutRestCtx outPtr out0 from rfl]
    dsimp only [Rrest] at hm'; exact fperm% hm'
  sym =>
    fsteps_nogrp
    fcall hAddHi; rename_i sum1 hSum1
    fsteps_nogrp
    fcall hMulHi; rename_i a2Hi hA2Hi
    fsteps_nogrp
    fcall hSqrtHi; rename_i cnHi hCnHi
    fsteps_nogrp
    fcall hMulHi; rename_i ctCn hCtCn
    fsteps_nogrp
    fcall hAddHi; rename_i errHi hErrHi
    fsteps_nogrp
    fcall hSubLo; rename_i vLo hVLo
    fsteps_nogrp
    fcall hAddHi; rename_i vHi hVHi
    fsteps_nogrp
    fstep
    ftactic =>
      have hJfail : J () mem := hJ () mem (by
        sym => fsteps; tactic =>
          refine hQ ivPInfBits { out0 with tmp_lo := ivNInfBits, tmp_hi := ivPInfBits } _
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
            (hPack ivNInfBits ivPInfBits _ (by dsimp only [ivNInfBits, ivPInfBits]; fperm))
            (fun h => by rw [f64IsFinite_pinf] at h; cases h))
      clear hJ
      sym =>
        fsteps_nogrp
        tactic =>
          have hcnF := (f64IsFinite_iff_expMask cnHi).mpr (by assumption)
          have hvLoF := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvHiF := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          obtain ⟨_, herrF, hloLe⟩ := hVLo hvLoF
          obtain ⟨_, _, hhiGe⟩ := hVHi hvHiF
          obtain ⟨hctCnF, _, herrLe⟩ := hErrHi herrF
          obtain ⟨_, _, hctCnLe⟩ := hCtCn hctCnF
          obtain ⟨ha2HiF, _, hcnNN, hcnSq⟩ := hCnHi hcnF
          obtain ⟨_, hsum1F, ha2HiLe⟩ := hA2Hi ha2HiF
          obtain ⟨_, _, hsum1Le⟩ := hSum1 hsum1F
          refine hQ cnHi { out0 with tmp_lo := vLo, tmp_hi := vHi } _
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
            (hPack vLo vHi _ (by fperm)) fun _ =>
            ⟨hvLoF, hvHiF, hcnNN, fun hInvNN _ =>
              ⟨errHi, herrF,
               Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsum1Le hInvNN) ha2HiLe)
                 hcnSq,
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
  sym =>
    fsteps
    ftactic =>
      refine head_wp_call (vs := (s, a2, outPtr, ())) rfl
        (hEnc (s, a2, outPtr, ()) mem _ X ⟨out0, Rcache ⋆ R, fperm% hm,
          fun cn out1 m1 hme hrad hscr hreg1 hm1 hcn => ?_⟩)
      have hm1U : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆ cell64 (outPtr + 40#64) out1.tmp_hi ⋆
          cell64 (outPtr + 104#64) out1.pCacheVlo ⋆ cell64 (outPtr + 112#64) out1.pCacheVhi ⋆
          cell64 (outPtr + 120#64) out1.pCacheCn ⋆ cell64 (outPtr + 160#64) out1.errCode ⋆
          DsOutRestCache outPtr out1 ⋆ Rcache ⋆ R) m1 := by
        rw [bwenDsOutMem_eq_cache] at hm1; exact fperm% hm1
      clear hm hm1
      sym =>
        fsteps_nogrp
        · -- `iv_is_finite(cn)`: check `out->cache_vlo != NULL`
          ftactic =>
            have hcnF : f64IsFinite cn = true := (f64IsFinite_iff_expMask cn).mpr (by assumption)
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
            by_cases hc0 : out0.pCacheVlo = 0#64
            · have h1 : out1.pCacheVlo = 0#64 := hme.2.2.2.2.2.1.trans hc0
              sym =>
                fsteps
                tactic =>
                  refine hPost vloWs vhiWs cnWs m1 rfl rfl rfl ?_
                  rw [bwenDsOutMem_eq_cache]; dsimp only [Rcache] at hm1U; exact fperm% hm1U
            · have h1 : out1.pCacheVlo ≠ 0#64 := fun he => hc0 (hme.2.2.2.2.2.1.symm.trans he)
              obtain ⟨hjL, hvhiL, hcnL⟩ := hLen hc0
              dsimp only [Rcache] at hm1U
              simp only [hc0, ↓reduceIte] at hm1U
              rw [← hme.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.2.1] at hm1U
              sym =>
                fsteps
                tactic =>
                  refine hPost (vloWs.set j.toNat out1.tmp_lo) (vhiWs.set j.toNat out1.tmp_hi)
                    (cnWs.set j.toNat cn) _ List.length_set List.length_set List.length_set ?_
                  simp only [hc0, ↓reduceIte]
                  rw [← hme.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.2.1,
                    bwenDsOutMem_eq_cache]
                  fperm!
        · -- `!iv_is_finite(cn)` -> return false
          tactic =>
            let outE : BwenDsOutStruct := { out1 with errCode := bwenErrDualNonfin }
            refine hQ false outE vloWs vhiWs cnWs _
              ⟨hme.1, hme.2.1, hme.2.2.1, hme.2.2.2.1, hme.2.2.2.2.1, hme.2.2.2.2.2.1,
               hme.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.2⟩
              hreg1 rfl rfl rfl ?_ (fun h => nomatch h)
            rw [bwenDsOutMem_eq_cache,
              show DsOutRestCache outPtr outE = DsOutRestCache outPtr out1 from rfl]
            dsimp only [outE, bwenErrDualNonfin]; fperm

public theorem bwen_ds_finalize_gap_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenDsFinalizeGapSpec xs m Q X →
      Func.wp Γ bwen_ds_finalize_gap_body xs m Q X := by
  rintro ⟨pHi, dLo, tol, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  dsimp only [Func.wp, bwen_ds_finalize_gap_body]
  let Rrest : Mem 64 → Prop := DsOutRestFin outPtr out0 ⋆ R
  have hmU : (cell64 outPtr out0.D_lo ⋆ cell64 (outPtr + 8#64) out0.P_hi ⋆
      cell64 (outPtr + 16#64) out0.gap_hi ⋆ cell64 (outPtr + 24#64) out0.rad_hi ⋆
      cell64 (outPtr + 144#64) out0.certified ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆
      Rrest) mem := by
    rw [bwenDsOutMem_eq_fin] at hm; dsimp only [Rrest]; exact fperm% hm
  clear hm
  have hRetFin : ∀ (ok : Bool) (g r c e : BitVec 64) (m' : Mem 64),
      (cell64 outPtr dLo ⋆ cell64 (outPtr + 8#64) pHi ⋆
       cell64 (outPtr + 16#64) g ⋆ cell64 (outPtr + 24#64) r ⋆
       cell64 (outPtr + 144#64) c ⋆ cell64 (outPtr + 160#64) e ⋆ Rrest) m' →
      (ok = true →
        pHi = pHi ∧ dLo = dLo ∧ c = 1#64 ∧ e = bwenErrOk ∧
        f64IsFinite g = true ∧ 0 ≤ f64ValRat g ∧ f64IsFinite pHi = true ∧
        f64IsFinite dLo = true ∧ f64ValRat pHi - f64ValRat dLo ≤ f64ValRat g ∧
        (f64IsFinite tol = true → f64ValRat g ≤ f64ValRat tol)) →
      Q (ok, ()) m' := by
    intro ok g r c e m' hm' hpost
    let out' : BwenDsOutStruct := { out0 with
      P_hi := pHi, D_lo := dLo, gap_hi := g, rad_hi := r, certified := c, errCode := e }
    refine hQ ok out' m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ hpost
    rw [bwenDsOutMem_eq_fin, show DsOutRestFin outPtr out' = DsOutRestFin outPtr out0 from rfl]
    dsimp only [out', Rrest] at hm' ⊢; exact fperm% hm'
  sym =>
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGap
    fsteps_nogrp
    fstep
    ftactic =>
      have hJfail : ∀ m1,
          (cell64 outPtr dLo ⋆ cell64 (outPtr + 8#64) pHi ⋆
           cell64 (outPtr + 16#64) out0.gap_hi ⋆ cell64 (outPtr + 24#64) out0.rad_hi ⋆
           cell64 (outPtr + 144#64) out0.certified ⋆ cell64 (outPtr + 160#64) out0.errCode ⋆
           Rrest) m1 → J () m1 := fun m1 hm1 => hJ () m1 (by
        sym => fsteps; tactic =>
          exact hRetFin false ivPInfBits ivPInfBits 0#64 bwenErrDualNonfin _
            (by dsimp only [ivPInfBits, bwenErrDualNonfin]; fperm) (fun h => nomatch h))
      clear hJ
      sym =>
        fsteps_nogrp
        · fcall hMulHi; rename_i twoG hTwoG
          fsteps_nogrp
          fcall hSqrtHi; rename_i radHi hRad
          fsteps_nogrp
          · tactic =>
              have hgapF := (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
              have hgapNN := (fcmpLeaf_ge_zero_iff hgapF).mp (by assumption)
              obtain ⟨hpF, hdF, hsub⟩ := hGap hgapF
              exact hRetFin true gapHi radHi 1#64 bwenErrOk _ (by dsimp only [bwenErrOk]; fperm)
                fun _ => ⟨rfl, rfl, rfl, rfl, hgapF, hgapNN, hpF, hdF, hsub, fun htolF =>
                  (fcmpLeaf_eq_rat_le hgapF htolF).mp (by assumption)⟩
          · tactic =>
              exact hRetFin false gapHi radHi 0#64 bwenErrGapAboveTol _
                (by dsimp only [bwenErrGapAboveTol]; fperm) (fun h => nomatch h)
        · tactic => fperm
        · tactic => fperm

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
