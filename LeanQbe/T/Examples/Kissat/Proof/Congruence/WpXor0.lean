/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.ControlComb

/-!
# Canonical WP Proofs for Congruence XOR Helpers (`#6–#8`)

Proves `Func.wp` against flat `CanonicalEnv` for:
- `6. kissat_congruence_emit_xor` (`Spec.fullCongEmitXorSpec`)
- `7. kissat_congruence_has_clause_k` (`Spec.fullCongHasClauseKSpec`)
- `8. kissat_congruence_emit_xor4` (`Spec.fullCongEmitXor4Spec`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test

open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

local macro "cong_split" : tactic =>
  `(tactic| (
    c0_hsteps_nogrp
    repeat (
      refine LeanQbe.T.wp_unroll_group fun _ _ => ?_
      c0_hsteps_nogrp)
    c0_hsplit))

public section

/-! ## Shared XOR Semantic Helpers -/

private theorem nat_xor1_cases (l : Nat) :
    (l ^^^ 1) / 2 = l / 2 ∧ (l ^^^ 1) % 2 = 1 - l % 2 := by
  have h1 : ∀ k, (1 : Nat).testBit (k + 1) = false := fun k => by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hp : 2 ≤ 2 ^ (k + 1) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hd : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hd]
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor, h1, Bool.xor_false]
  have hmod : (l ^^^ 1) % 2 = 1 - l % 2 := by
    have h0 : (l ^^^ 1).testBit 0 = !l.testBit 0 := by
      rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl, Bool.xor_true]
    simp only [Nat.testBit_zero] at h0
    rcases Nat.mod_two_eq_zero_or_one l with hm | hm <;>
      rcases Nat.mod_two_eq_zero_or_one (l ^^^ 1) with hn | hn <;> simp_all
  exact ⟨hdiv, hmod⟩

private theorem evalLitVal_litNeg (α : Nat → Bool) (l : Nat) :
    evalLitVal α (litNeg l) = !evalLitVal α l := by
  unfold evalLitVal litNeg litVar litSign
  obtain ⟨hdiv, hmod⟩ := nat_xor1_cases l
  rw [hdiv, hmod]
  cases α (l / 2) <;> rcases Nat.mod_two_eq_zero_or_one l with hm | hm <;> simp [hm]

private theorem xorGateDef_eval {f : CNF Nat} {g a b : Nat}
    (hxor : XorGateDef f g a b) {α : Nat → Bool} (hα : f.Sat α) :
    evalLitVal α g = (evalLitVal α a != evalLitVal α b) := by
  rcases hxor with ⟨h1, h2, h3, h4⟩
  have c1 : (evalLitVal α g || evalLitVal α (litNeg a) || evalLitVal α b) = true := by
    have := (CNF.entails_clause_def.mp h1) α hα
    rw [← clauseEvalVal_iff] at this; simpa [clauseEvalVal, Bool.or_assoc] using this
  have c2 : (evalLitVal α g || evalLitVal α a || evalLitVal α (litNeg b)) = true := by
    have := (CNF.entails_clause_def.mp h2) α hα
    rw [← clauseEvalVal_iff] at this; simpa [clauseEvalVal, Bool.or_assoc] using this
  have c3 : (evalLitVal α (litNeg g) || evalLitVal α a || evalLitVal α b) = true := by
    have := (CNF.entails_clause_def.mp h3) α hα
    rw [← clauseEvalVal_iff] at this; simpa [clauseEvalVal, Bool.or_assoc] using this
  have c4 : (evalLitVal α (litNeg g) || evalLitVal α (litNeg a) ||
      evalLitVal α (litNeg b)) = true := by
    have := (CNF.entails_clause_def.mp h4) α hα
    rw [← clauseEvalVal_iff] at this; simpa [clauseEvalVal, Bool.or_assoc] using this
  rw [evalLitVal_litNeg] at c1 c2 c3 c4
  cases hg : evalLitVal α g <;> cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;>
    simp_all

private theorem xorEvalList_cons_pair (α : Nat → Bool) (a b : Nat) :
    xorEvalList α [a, b] = (evalLitVal α a != evalLitVal α b) := by
  unfold xorEvalList
  simp only [List.foldr_cons, List.foldr_nil]
  cases evalLitVal α a <;> cases evalLitVal α b <;> rfl

private theorem bv32_bit0_eval (α : Nat → Bool) (x : BitVec 32) :
    evalLitVal α x.toNat =
      (evalLitVal α (x &&& ~~~1#32).toNat != decide ((x &&& 1#32) ≠ 0#32)) := by
  have hev := m6_bv32_and_not1_toNat x
  rw [hev]
  unfold evalLitVal litVar litSign
  have hdiv : (2 * (x.toNat / 2)) / 2 = x.toNat / 2 := by omega
  have hmod0 : (2 * (x.toNat / 2)) % 2 = 0 := by omega
  have hb0 : decide ((x &&& 1#32) ≠ 0#32) = decide (x.toNat % 2 = 1) := by
    have h1 : (x &&& 1#32).toNat = x.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    by_cases hm : x.toNat % 2 = 0
    · have hz : (x &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, hm]; rfl)
      simp [hz, hm]
    · have ho : x.toNat % 2 = 1 := by omega
      have hnz : (x &&& 1#32) ≠ 0#32 := fun hz => by
        have := congrArg BitVec.toNat hz; rw [h1, ho] at this; cases this
      simp [hnz, ho]
  rw [hdiv, hmod0, hb0]
  cases α (x.toNat / 2) <;> rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm <;> simp [hm]

private theorem bv32_getLsb0_eq_and1 (y : BitVec 32) :
    decide ((y &&& 1#32) ≠ 0#32) = y.getLsbD 0 := by
  have h0 : (y &&& 1#32).toNat = if y.getLsbD 0 then 1 else 0 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.getLsbD, Nat.testBit_zero]
    cases hm : y.toNat % 2 == 1 <;> simp_all <;> omega
  cases hg : y.getLsbD 0
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h0
    have hz : (y &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq h0
    simp [hz]
  · simp only [hg, ↓reduceIte] at h0
    have hnz : (y &&& 1#32) ≠ 0#32 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [h0] at this; cases this
    simp [hnz]

private theorem bool_xor3_norm :
    ∀ a0 a1 a2 b0 b1 b2 : Bool,
      ((a0 != b0) = ((a1 != b1) != (a2 != b2))) →
      (a0 != ((b0 != b1) != b2)) = (a1 != a2) := by
  decide

private theorem emit_xor_sem {F_cur : List (List Nat)} {x0 x1 x2 : BitVec 32}
    (hxor : XorGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) x1.toNat x2.toNat) :
    let nx0 := x0 ^^^ 1#32
    let lhs := (nx0 &&& ~~~1#32) ||| ((nx0 ^^^ x1 ^^^ x2) &&& 1#32)
    let r0 := x1 &&& ~~~1#32
    let r1 := x2 &&& ~~~1#32
    XorListGateDef (cnfOfClauses F_cur) lhs.toNat [r0.toNat, r1.toNat] := by
  intro nx0 lhs r0 r1 α hα
  have hx := xorGateDef_eval hxor hα
  rw [← bv32_xor1_eq_litNeg x0] at hx
  rw [bv32_bit0_eval α nx0, bv32_bit0_eval α x1, bv32_bit0_eval α x2] at hx
  rw [xorEvalList_cons_pair]
  have hev_lhs :
      evalLitVal α lhs.toNat =
        (evalLitVal α (nx0 &&& ~~~1#32).toNat != decide ((lhs &&& 1#32) ≠ 0#32)) := by
    rw [bv32_bit0_eval α lhs]
    have hln : (lhs &&& ~~~1#32).toNat = (nx0 &&& ~~~1#32).toNat := by
      dsimp only [lhs]; rw [m6_bv32_and_not1_toNat, m6_bv32_and_not1_toNat]
      have hl : lhs.toNat / 2 = nx0.toNat / 2 := by
        dsimp only [lhs]; rw [bv32_even_or_bit_toNat]; omega
      rw [hl]
    rw [hln]
  rw [hev_lhs]
  simp only [bv32_getLsb0_eq_and1] at hx ⊢
  have hbit_lhs : lhs.getLsbD 0 = ((nx0.getLsbD 0 != x1.getLsbD 0) != x2.getLsbD 0) := by
    dsimp only [lhs]; simp
  rw [hbit_lhs]; exact bool_xor3_norm _ _ _ _ _ _ hx

private theorem bool_xor4_norm :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      ((!(a0 != b0)) = ((a1 != b1) != ((a2 != b2) != (a3 != b3)))) →
      (a0 != ((((true != b0) != b1) != b2) != b3)) = (a1 != (a2 != a3)) := by
  decide

private theorem fid_emit_xor4_sem {F_cur : List (List Nat)} {x0 x1 x2 x3 : BitVec 32}
    (hxor : XorListGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) [x1.toNat, x2.toNat, x3.toNat]) :
    let lhs := (x0 &&& ~~~1#32) ||| ((1#32 ^^^ x0 ^^^ x1 ^^^ x2 ^^^ x3) &&& 1#32)
    let r0 := x1 &&& ~~~1#32; let r1 := x2 &&& ~~~1#32; let r2 := x3 &&& ~~~1#32
    XorListGateDef (cnfOfClauses F_cur) lhs.toNat [r0.toNat, r1.toNat, r2.toNat] := by
  intro lhs r0 r1 r2 α hα
  have hx := hxor α hα
  rw [evalLitVal_litNeg, xorEvalList_triple] at hx
  rw [xorEvalList_triple]
  have hev_lhs :
      evalLitVal α lhs.toNat =
        (evalLitVal α (x0 &&& ~~~1#32).toNat != decide ((lhs &&& 1#32) ≠ 0#32)) := by
    rw [bv32_bit0_eval α lhs]
    have hln : (lhs &&& ~~~1#32).toNat = (x0 &&& ~~~1#32).toNat := by
      rw [m6_bv32_and_not1_toNat, m6_bv32_and_not1_toNat]
      have hl : lhs.toNat / 2 = x0.toNat / 2 := by
        dsimp only [lhs]; rw [bv32_even_or_bit_toNat]; omega
      rw [hl]
    rw [hln]
  rw [bv32_bit0_eval α x0, bv32_bit0_eval α x1, bv32_bit0_eval α x2, bv32_bit0_eval α x3] at hx
  rw [hev_lhs]
  simp only [bv32_getLsb0_eq_and1] at hx ⊢
  have hbit_lhs :
      lhs.getLsbD 0 =
        ((((true != x0.getLsbD 0) != x1.getLsbD 0) != x2.getLsbD 0) != x3.getLsbD 0) := by
    dsimp only [lhs]; simp
  rw [hbit_lhs]; exact bool_xor4_norm _ _ _ _ _ _ _ _ hx

private theorem sort3_perm (r0 r1 r2 : BitVec 32) :
    let p1 := if r1 < r0 then (r1, r0) else (r0, r1)
    let p2 := if r2 < p1.2 then (r2, p1.2) else (p1.2, r2)
    let p3 := if p2.1 < p1.1 then (p2.1, p1.1) else (p1.1, p2.1)
    List.Perm [p3.1, p3.2, p2.2] [r0, r1, r2] := by
  have h2 : ∀ x y : BitVec 32,
      List.Perm [(if y < x then (y, x) else (x, y)).1, (if y < x then (y, x) else (x, y)).2]
        [x, y] := fun x y => by
    split
    · exact .swap _ _ _
    · exact .refl _
  dsimp only
  exact (List.Perm.append_right [_] (h2 _ _)).trans
    ((List.Perm.cons _ (h2 _ _)).trans (List.Perm.append_right [_] (h2 _ _)))

/-! ## 6. `kissat_congruence_emit_xor_wp` (`Spec.fullCongEmitXorSpec`) -/

private theorem emit_xor_post {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {scr : List (BitVec 32)} {g_len : BitVec 64} {x0 x1 x2 s0 s1 : BitVec 32}
    (hmax2 : 2 ≤ maxA) (hcv2 : 2 ≤ cur_vars)
    (hglen : g_len.toNat + 4 ≤ scr.length) (_hscr : scr.length < 2 ^ 32)
    (hx0 : x0.toNat < 2 * cur_vars) (hx1 : x1.toNat < 2 * cur_vars) (hx2 : x2.toNat < 2 * cur_vars)
    (hxor : XorGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) x1.toNat x2.toNat)
    (hseq0 : CongGateSeqOk maxA F_cur cur_vars scr g_len.toNat 0)
    (hs_perm : List.Perm [s0, s1] [x1 &&& ~~~1#32, x2 &&& ~~~1#32]) :
    let nx0 := x0 ^^^ 1#32
    let lhs := (nx0 &&& ~~~1#32) ||| ((nx0 ^^^ x1 ^^^ x2) &&& 1#32)
    let mword := (1#32 <<< 28) ||| 2#32
    let scr' := (((scr.set g_len.toNat lhs).set (g_len.toNat + 1) mword).set
      (g_len.toNat + 2) s0).set (g_len.toNat + 3) s1
    scr'.length = scr.length ∧
    (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) ∧
    (∀ idx, g_len.toNat + 4 ≤ idx → scr'[idx]? = scr[idx]?) ∧
    CongGateSeqOk maxA F_cur cur_vars scr' (g_len.toNat + 4) 0 := by
  intro nx0 lhs mword scr'
  have hlen' : scr'.length = scr.length := by simp [scr']
  have hpres : ∀ idx < g_len.toNat, scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hpres_hi : ∀ idx, g_len.toNat + 4 ≤ idx → scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h1 : scr'[g_len.toNat + 1]? = some mword := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp; omega)]
  have har : congGateArity mword = 2 := by decide
  have hg_at : CongGateAt maxA F_cur cur_vars scr' (g_len.toNat + 4) g_len.toNat := by
    have h0 : scr'[g_len.toNat]? = some lhs := by
      dsimp only [scr']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    have h2 : scr'[g_len.toNat + 2]? = some s0 := by
      dsimp only [scr']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
    have h3 : scr'[g_len.toNat + 3]? = some s1 := by
      dsimp only [scr']; exact List.getElem?_set_self (by simp; omega)
    have htag : (mword >>> 28).toNat = 1 := by decide
    have hlhs_lt : lhs.toNat < 2 * cur_vars := by
      dsimp only [lhs]; rw [bv32_even_or_bit_toNat]
      have hnx0 : nx0.toNat < 2 * cur_vars := by
        dsimp only [nx0]; rw [bv32_xor1_eq_litNeg]; exact litNeg_lt_two_mul hx0
      omega
    have hr_lt : ∀ b ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32], b.toNat < 2 * cur_vars := fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rw [m6_bv32_and_not1_toNat] <;> omega
    have hs0_lt : s0.toNat < 2 * cur_vars := hr_lt s0 (hs_perm.mem_iff.mp (by simp))
    have hs1_lt : s1.toNat < 2 * cur_vars := hr_lt s1 (hs_perm.mem_iff.mp (by simp))
    have hs0_eq : scr'[g_len.toNat + 2]'(by omega) = s0 := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]; exact h2
    have hs1_eq : scr'[g_len.toNat + 3]'(by omega) = s1 := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]; exact h3
    have hmin : min 2 (scr'.length - (g_len.toNat + 2)) = 2 := by rw [hlen']; omega
    have hdrop :
        ((scr'.drop (g_len.toNat + 2)).take 2).map BitVec.toNat = [s0.toNat, s1.toNat] := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, hmin]
      · intro k hk _
        simp only [List.length_map, List.length_take, List.length_drop, hmin] at hk
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp [hs0_eq]
        · simpa [Nat.add_assoc] using congrArg BitVec.toNat hs1_eq
    have hsem := emit_xor_sem hxor
    have hperm_xor :
        XorListGateDef (cnfOfClauses F_cur) lhs.toNat [s0.toNat, s1.toNat] := by
      intro α hα; rw [hsem α hα]
      exact xorEvalList_perm α (hs_perm.map BitVec.toNat).symm
    refine ⟨lhs, mword, h0, h1, hlhs_lt, ?_, ?_, ?_, ?_,
      fun h => absurd (by dsimp only [mword]; decide : (mword &&& 0x08000000#32) = 0#32) h, ?_,
      Or.inr (Or.inl ⟨htag, ?_, ?_, ?_⟩)⟩
    · have : congGateStride mword = 2 := by dsimp only [mword]; decide
      rw [this]; omega
    · have : congGateStride mword = 2 := by dsimp only [mword]; decide
      rw [this, har]; omega
    · rw [har]; exact hcv2
    · rw [har]; exact hmax2
    · rw [har]; intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨s0, h2, hs0_lt⟩
      · exact ⟨s1, h3, hs1_lt⟩
    · rw [har]; decide
    · rw [har]; decide
    · rw [har, hdrop]; exact hperm_xor
  exact ⟨hlen', hpres, hpres_hi, congGateSeqOk_append_gate hpres hseq0
    (.step hg_at (by
      have hst : congGateStride mword = 2 := by dsimp only [mword]; decide
      rw [h1, Option.getD_some, hst]; exact .done))
    (by omega)⟩

/-- Canonical `Func.wp` proof for `kissat_congruence_emit_xor`. -/
theorem kissat_congruence_emit_xor_wp (Γ : Env) :
    ∀ args m Q X, Spec.fullCongEmitXorSpec args m Q X →
      Func.wp Γ kissat_congruence_emit_xor_body args m Q X := by
  rintro ⟨scr_ptr, g_len, x0, x1, x2, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, cur_vars, scr, R, hmax2, hmax64, hx0, hx1, hx2, hcv2,
      hglen, hscr_len, hxor, hseq0, hm0, hQ⟩
  unfold Func.wp kissat_congruence_emit_xor_body
  have hg0 : g_len.toNat < scr.length := by omega
  have hg1 : (g_len + 1#64).toNat < scr.length := by bv_omega
  have hg2 : (g_len + 2#64).toNat < scr.length := by bv_omega
  have hg3 : (g_len + 3#64).toNat < scr.length := by bv_omega
  have ha1 : (g_len + (1 : BitVec 64)).toNat = g_len.toNat + 1 := by bv_omega
  have ha2 : (g_len + (2 : BitVec 64)).toNat = g_len.toNat + 2 := by bv_omega
  have ha3 : (g_len + (3 : BitVec 64)).toNat = g_len.toNat + 3 := by bv_omega
  cong_split
  · have hr_lt : (x1 &&& ~~~1#32) < (x2 &&& ~~~1#32) := hc
    c0_hsteps!
    obtain ⟨hlen', hpres, hpres_hi, hseq'⟩ := emit_xor_post hmax2 hcv2 hglen hscr_len hx0 hx1 hx2
      hxor hseq0 (.refl _)
    refine hQ _ m hlen' hpres hpres_hi hseq' ?_
    rw [ha1, ha2, ha3] at hm; exact hm
  · have hr_ge : ¬((x1 &&& ~~~1#32) < (x2 &&& ~~~1#32)) := hc
    clear hc; cong_split
    c0_hsteps!
    obtain ⟨hlen', hpres, hpres_hi, hseq'⟩ := emit_xor_post hmax2 hcv2 hglen hscr_len hx0 hx1 hx2
      hxor hseq0 (.swap _ _ _)
    refine hQ _ m hlen' hpres hpres_hi hseq' ?_
    rw [ha1, ha2, ha3] at hm; exact hm

/-! ## 8. `kissat_congruence_emit_xor4_wp` (`Spec.fullCongEmitXor4Spec`) -/

private theorem emit_xor4_post {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {scr : List (BitVec 32)} {g_len : BitVec 64} {x0 x1 x2 x3 s0 s1 s2 : BitVec 32}
    (hmax3 : 3 ≤ maxA) (hcv3 : 3 ≤ cur_vars)
    (hglen : g_len.toNat + 5 ≤ scr.length) (_hscr : scr.length < 2 ^ 32)
    (hx0 : x0.toNat < 2 * cur_vars) (hx1 : x1.toNat < 2 * cur_vars)
    (hx2 : x2.toNat < 2 * cur_vars) (hx3 : x3.toNat < 2 * cur_vars)
    (hxor : XorListGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) [x1.toNat, x2.toNat, x3.toNat])
    (hseq0 : CongGateSeqOk maxA F_cur cur_vars scr g_len.toNat 0)
    (hs_perm : List.Perm [s0, s1, s2] [x1 &&& ~~~1#32, x2 &&& ~~~1#32, x3 &&& ~~~1#32]) :
    let lhs := (x0 &&& ~~~1#32) ||| ((1#32 ^^^ x0 ^^^ x1 ^^^ x2 ^^^ x3) &&& 1#32)
    let mword := (1#32 <<< 28) ||| 3#32
    let scr' := ((((scr.set g_len.toNat lhs).set (g_len.toNat + 1) mword).set
      (g_len.toNat + 2) s0).set (g_len.toNat + 3) s1).set (g_len.toNat + 4) s2
    scr'.length = scr.length ∧
    (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) ∧
    (∀ idx, g_len.toNat + 5 ≤ idx → scr'[idx]? = scr[idx]?) ∧
    CongGateSeqOk maxA F_cur cur_vars scr' (g_len.toNat + 5) 0 := by
  intro lhs mword scr'
  have hlen' : scr'.length = scr.length := by simp [scr']
  have hpres : ∀ idx < g_len.toNat, scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hpres_hi : ∀ idx, g_len.toNat + 5 ≤ idx → scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have h1 : scr'[g_len.toNat + 1]? = some mword := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have har : congGateArity mword = 3 := by decide
  have hg_at : CongGateAt maxA F_cur cur_vars scr' (g_len.toNat + 5) g_len.toNat := by
    have h0 : scr'[g_len.toNat]? = some lhs := by
      dsimp only [scr']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega)]
    have h2 : scr'[g_len.toNat + 2]? = some s0 := by
      dsimp only [scr']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp; omega)]
    have h3 : scr'[g_len.toNat + 3]? = some s1 := by
      dsimp only [scr']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
    have h4 : scr'[g_len.toNat + 4]? = some s2 := by
      dsimp only [scr']; exact List.getElem?_set_self (by simp; omega)
    have htag : (mword >>> 28).toNat = 1 := by decide
    have hlhs_lt : lhs.toNat < 2 * cur_vars := by
      dsimp only [lhs]; rw [bv32_even_or_bit_toNat]; omega
    have hr_lt : ∀ b ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32, x3 &&& ~~~1#32],
        b.toNat < 2 * cur_vars := fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> rw [m6_bv32_and_not1_toNat] <;> omega
    have hs0_lt : s0.toNat < 2 * cur_vars := hr_lt s0 (hs_perm.mem_iff.mp (by simp))
    have hs1_lt : s1.toNat < 2 * cur_vars := hr_lt s1 (hs_perm.mem_iff.mp (by simp))
    have hs2_lt : s2.toNat < 2 * cur_vars := hr_lt s2 (hs_perm.mem_iff.mp (by simp))
    have hs0_eq : scr'[g_len.toNat + 2]'(by omega) = s0 := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]; exact h2
    have hs1_eq : scr'[g_len.toNat + 3]'(by omega) = s1 := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]; exact h3
    have hs2_eq : scr'[g_len.toNat + 4]'(by omega) = s2 := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]; exact h4
    have hmin : min 3 (scr'.length - (g_len.toNat + 2)) = 3 := by rw [hlen']; omega
    have hdrop :
        ((scr'.drop (g_len.toNat + 2)).take 3).map BitVec.toNat =
          [s0.toNat, s1.toNat, s2.toNat] := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, hmin]
      · intro k hk _
        simp only [List.length_map, List.length_take, List.length_drop, hmin] at hk
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · simp [hs0_eq]
        · simpa [Nat.add_assoc] using congrArg BitVec.toNat hs1_eq
        · simpa [Nat.add_assoc] using congrArg BitVec.toNat hs2_eq
    have hsem := fid_emit_xor4_sem hxor
    have hperm_xor :
        XorListGateDef (cnfOfClauses F_cur) lhs.toNat [s0.toNat, s1.toNat, s2.toNat] := by
      intro α hα; rw [hsem α hα]
      exact xorEvalList_perm α (hs_perm.map BitVec.toNat).symm
    refine ⟨lhs, mword, h0, h1, hlhs_lt, ?_, ?_, ?_, ?_,
      fun h => absurd (by dsimp only [mword]; decide : (mword &&& 0x08000000#32) = 0#32) h, ?_,
      Or.inr (Or.inl ⟨htag, ?_, ?_, ?_⟩)⟩
    · have : congGateStride mword = 3 := by dsimp only [mword]; decide
      rw [this]; omega
    · have : congGateStride mword = 3 := by dsimp only [mword]; decide
      rw [this, har]; omega
    · rw [har]; exact hcv3
    · rw [har]; exact hmax3
    · rw [har]; intro k hk; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨s0, h2, hs0_lt⟩
      · exact ⟨s1, h3, hs1_lt⟩
      · exact ⟨s2, h4, hs2_lt⟩
    · rw [har]; decide
    · rw [har]; decide
    · rw [har, hdrop]; exact hperm_xor
  exact ⟨hlen', hpres, hpres_hi, congGateSeqOk_append_gate hpres hseq0
    (.step hg_at (by
      have hst : congGateStride mword = 3 := by dsimp only [mword]; decide
      rw [h1, Option.getD_some, hst]; exact .done))
    (by omega)⟩

/-- Canonical `Func.wp` proof for `kissat_congruence_emit_xor4`. -/
theorem kissat_congruence_emit_xor4_wp (Γ : Env) :
    ∀ args m Q X, Spec.fullCongEmitXor4Spec args m Q X →
      Func.wp Γ kissat_congruence_emit_xor4_body args m Q X := by
  rintro ⟨scr_ptr, g_len, x0, x1, x2, x3, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, cur_vars, scr, R, hmax3, hmax64, hx0, hx1, hx2, hx3, hcv3,
      hglen, hscr_len, hxor, hseq0, hm0, hQ⟩
  unfold Func.wp kissat_congruence_emit_xor4_body
  have hg0 : g_len.toNat < scr.length := by omega
  have hg1 : (g_len + 1#64).toNat < scr.length := by bv_omega
  have hg2 : (g_len + 2#64).toNat < scr.length := by bv_omega
  have hg3 : (g_len + 3#64).toNat < scr.length := by bv_omega
  have hg4 : (g_len + 4#64).toNat < scr.length := by bv_omega
  have ha1 : (g_len + (1 : BitVec 64)).toNat = g_len.toNat + 1 := by bv_omega
  have ha2 : (g_len + (2 : BitVec 64)).toNat = g_len.toNat + 2 := by bv_omega
  have ha3 : (g_len + (3 : BitVec 64)).toNat = g_len.toNat + 3 := by bv_omega
  have ha4 : (g_len + (4 : BitVec 64)).toNat = g_len.toNat + 4 := by bv_omega
  let r0 := x1 &&& ~~~1#32; let r1 := x2 &&& ~~~1#32; let r2 := x3 &&& ~~~1#32
  c0_hsteps_nogrp
  refine LeanQbe.T.wp_join_group (ts := [i32, i32])
    (fun (a0, a1, ()) m1 => m0 = m1 ∧ (a0, a1) = if r1 < r0 then (r1, r0) else (r0, r1)) ?_ ?_
  · rintro _ ⟨a0, a1, ⟨⟩⟩ m1 ⟨rfl, hp1⟩
    c0_hsteps_nogrp
    refine LeanQbe.T.wp_join_group (ts := [i32, i32])
      (fun (b1, b2, ()) m2 => m0 = m2 ∧
        (b1, b2) = if r2 < a1 then (r2, a1) else (a1, r2)) ?_ ?_
    · rintro _ ⟨b1, b2, ⟨⟩⟩ m2 ⟨hm2, hp2⟩
      subst m2
      c0_hsteps_nogrp
      refine LeanQbe.T.wp_join_group (ts := [i32, i32])
        (fun (c0, c1, ()) m3 => m0 = m3 ∧
          (c0, c1) = if b1 < a0 then (b1, a0) else (a0, b1)) ?_ ?_
      · rintro _ ⟨c0, c1, ⟨⟩⟩ m3 ⟨hm3, hp3⟩
        subst m3
        c0_hsteps!
        have hp_all := sort3_perm r0 r1 r2
        have hperm : List.Perm [c0, c1, b2] [r0, r1, r2] := by
          have h1 : c0 = (if b1 < a0 then (b1, a0) else (a0, b1)).1 :=
            congrArg Prod.fst hp3
          have h2 : c1 = (if b1 < a0 then (b1, a0) else (a0, b1)).2 :=
            congrArg Prod.snd hp3
          have h3 : b1 = (if r2 < a1 then (r2, a1) else (a1, r2)).1 :=
            congrArg Prod.fst hp2
          have h4 : b2 = (if r2 < a1 then (r2, a1) else (a1, r2)).2 :=
            congrArg Prod.snd hp2
          have h5 : a0 = (if r1 < r0 then (r1, r0) else (r0, r1)).1 :=
            congrArg Prod.fst hp1
          have h6 : a1 = (if r1 < r0 then (r1, r0) else (r0, r1)).2 :=
            congrArg Prod.snd hp1
          rw [h1, h2, h3, h4, h5, h6]; exact hp_all
        obtain ⟨hlen', hpres, hpres_hi, hseq'⟩ := emit_xor4_post hmax3 hcv3 hglen hscr_len
          hx0 hx1 hx2 hx3 hxor hseq0 hperm
        refine hQ _ m hlen' hpres hpres_hi hseq' ?_
        rw [ha1, ha2, ha3, ha4] at hm; exact hm
      · intro J3 hJ3; cong_split
        · have hlt : b1 < a0 := BitVec.lt_def.mpr hc
          c0_hsteps_nogrp; exact hJ3 (b1, a0, ()) m0 ⟨rfl, by simp [hlt]⟩
        · have hnlt : ¬b1 < a0 := fun h => hc (BitVec.lt_def.mp h)
          c0_hsteps_nogrp; exact hJ3 (a0, b1, ()) m0 ⟨rfl, by simp [hnlt]⟩
    · intro J2 hJ2; cong_split
      · have hlt : r2 < a1 := BitVec.lt_def.mpr hc
        c0_hsteps_nogrp; exact hJ2 (r2, a1, ()) m0 ⟨rfl, by simp [hlt]⟩
      · have hnlt : ¬r2 < a1 := fun h => hc (BitVec.lt_def.mp h)
        c0_hsteps_nogrp; exact hJ2 (a1, r2, ()) m0 ⟨rfl, by simp [hnlt]⟩
  · intro J1 hJ1; cong_split
    · have hlt : r1 < r0 := BitVec.lt_def.mpr hc
      c0_hsteps!; exact hJ1 (r1, r0, ()) m0 ⟨rfl, by simp [hlt]⟩
    · have hnlt : ¬r1 < r0 := fun h => hc (BitVec.lt_def.mp h)
      c0_hsteps!; exact hJ1 (r0, r1, ()) m0 ⟨rfl, by simp [hnlt]⟩

/-! ## 7. `kissat_congruence_has_clause_k_wp` (`Spec.fullCongHasClauseKSpec`) -/

private def hckUnass (tmp : List (BitVec 32)) (k : Nat) : List Nat :=
  (List.range k).map fun j => (tmp[j]?.getD 0#32).toNat

private theorem hck_bv32_shl1_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x.setWidth 64 <<< (1 : BitVec 64)).toNat = 2 * x.toNat ∧
    (x.setWidth 64 <<< (1 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * x.toNat + 1 := by
  have hof : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [bv_zext32_toNat, bv64_ofNat_toNat_lt (by omega)]
  have h1 : (x.setWidth 64 <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
    rw [hof]
    change (BitVec.ofNat 64 x.toNat <<< (1 : Nat)).toNat = 2 * x.toNat
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mul_comm]
    simp [Nat.mod_eq_of_lt (by omega : 2 * x.toNat < 2 ^ 64)]
  have h2 : (x.setWidth 64 <<< (1 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * x.toNat + 1 := by
    rw [BitVec.toNat_add, h1, show ((1 : BitVec 64)).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨h1, h2⟩

private theorem hck_nat_shl1_lt {x : Nat} (hx : x < 2 ^ 63) :
    (BitVec.ofNat 64 x <<< (1 : BitVec 64)).toNat = 2 * x := by
  change (BitVec.ofNat 64 x <<< (1 : Nat)).toNat = 2 * x
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mul_comm]
  simp [Nat.mod_eq_of_lt (by omega : 2 * x < 2 ^ 64)]

private theorem hck_lm_mark_agree_step {tmp : List (BitVec 32)} {lm s_lm : List (BitVec 8)}
    {i : Nat} {val : BitVec 8}
    (hagree : ∀ q, (∀ j < i, q ≠ (tmp[j]?.getD 0#32).toNat) → lm[q]? = s_lm[q]?)
    {li : BitVec 32} (hli_eq : li = tmp[i]?.getD 0#32) :
    ∀ q, (∀ j < i + 1, q ≠ (tmp[j]?.getD 0#32).toNat) →
      (lm.set li.toNat val)[q]? = s_lm[q]? := by
  intro q hq
  have hq_i : q ≠ li.toNat := by rw [hli_eq]; exact hq i (by omega)
  rw [List.getElem?_set_ne (Ne.symm hq_i)]
  exact hagree q (fun j hj => hq j (by omega))

private theorem hck_lm_clear_agree_step {max_vars : Nat} {tmp : List (BitVec 32)}
    {lm s_lm : List (BitVec 8)} {j k : Nat}
    (hlen : lm.length = 2 * max_vars) (hslen : s_lm.length = 2 * max_vars)
    (hs_clr : ∀ l < 2 * max_vars, s_lm[l]?.getD 0#8 = 0#8)
    (hagree : ∀ q, (∀ r, j ≤ r → r < k → q ≠ (tmp[r]?.getD 0#32).toNat) → lm[q]? = s_lm[q]?)
    {lj : BitVec 32} (hlj_eq : lj = tmp[j]?.getD 0#32) (hlj_bd : lj.toNat < 2 * max_vars) :
    ∀ q, (∀ r, j + 1 ≤ r → r < k → q ≠ (tmp[r]?.getD 0#32).toNat) →
      (lm.set lj.toNat 0#8)[q]? = s_lm[q]? := by
  intro q hq
  by_cases hqj : q = lj.toNat
  · subst hqj
    rw [List.getElem?_set_self (by omega)]
    exact (getElem?_eq_some_of_getD (by omega) (hs_clr lj.toNat hlj_bd)).symm
  · rw [List.getElem?_set_ne (Ne.symm hqj)]
    refine hagree q fun r hr1 hr2 => ?_
    by_cases hrj : r = j
    · subst hrj; rw [← hlj_eq]; exact hqj
    · exact hq r (by omega) hr2

private theorem hck_unass_mem_of_litMark_ne0 {max_vars cur_vars : Nat}
    {tmp : List (BitVec 32)} {lm s_lm : List (BitVec 8)} {k : Nat}
    (hcv : cur_vars ≤ max_vars)
    (hs_clr : ∀ l < 2 * max_vars, s_lm[l]?.getD 0#8 = 0#8)
    (hagree : ∀ q, q ∉ hckUnass tmp k → lm[q]? = s_lm[q]?)
    {cl : Nat} (hcl_lt : cl < 2 * cur_vars) (hne0 : lm[cl]?.getD 0#8 ≠ 0#8) :
    cl ∈ hckUnass tmp k := by
  by_cases hmem : cl ∈ hckUnass tmp k
  · exact hmem
  · exfalso; rw [hagree cl hmem] at hne0
    exact hne0 (hs_clr cl (by omega))

private theorem hck_garb_false_of_and {hdr : BitVec 32}
    (h : (hdr &&& (524288 ||| 4194304 : BitVec 32)) = 0#32) :
    ((hdr &&& 0x00080000#32) != 0#32) = false := by
  have hm : (524288 ||| 4194304 : BitVec 32) = 0x00480000#32 := by decide
  rw [hm] at h; exact garb_false_of_and_480000 h

private theorem hck_bv8_eqff_of_sext_slt0 {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (h : (BitVec.signExtend 32 v).slt 0#32 = true) : v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · cases h
  · cases h
  · rfl

private theorem hck_bv8_ne0_not_sext_sgt0_eqff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hnsgt : ¬ (0#32 : BitVec 32).slt (BitVec.signExtend 32 v) = true)
    (hneq0 : ¬ BitVec.signExtend 32 v = 0#32) : v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd (by decide) hneq0
  · exact absurd (by decide) hnsgt
  · rfl

private theorem hck_arena_entails_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hw : FullWitnessInv c F0 F_cur s.core)
    (hcl0 : s.core.cur_level = 0) {cr sz : BitVec 32}
    (hcr : cr.toNat ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cr.toNat = false)
    (hsz_nat : sz.toNat = fullArenaClauseSize s cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ s.core.arena.length)
    {unass : List Nat}
    (hcov : ∀ q < sz.toNat,
      let cl := (s.core.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
      s.core.vals[cl]?.getD 0#8 = 0xFF#8 ∨ cl ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine unassigned_clause_entails hw hcl0 hcr hng fun l hl => ?_
  unfold fullArenaClauseLits fullArenaClauseLitsCore at hl
  rw [show fullArenaClauseSizeCore s.core cr.toNat = sz.toNat from hsz_nat.symm] at hl
  rw [List.mem_map] at hl
  obtain ⟨bv, hbv_mem, rfl⟩ := hl
  have htake_len : ((s.core.arena.drop (cr.toNat + 3)).take sz.toNat).length = sz.toNat := by
    simp [List.length_take, List.length_drop]; omega
  obtain ⟨q, hq, hbq⟩ := List.getElem_of_mem hbv_mem
  rw [htake_len] at hq
  rw [List.getElem_take, List.getElem_drop] at hbq
  have hcl_eq : s.core.arena[cr.toNat + 3 + q]?.getD 0#32 = bv := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hbq]
  simpa [hcl_eq] using hcov q hq

private theorem hck_cl_elem_bounds {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hw : FullWitnessInv c F0 F_cur s.core) (hlen : FullState.LengthsOk c s)
    {cr sz wv j : BitVec 32} (hcr : cr.toNat ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cr.toNat = false)
    (hsz : sz.toNat = fullArenaClauseSize s cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ s.core.arena.length)
    (hj : j.toNat < sz.toNat) (hwv : wv = cr) :
    (BitVec.setWidth 64 wv + (3 : BitVec 64) + BitVec.setWidth 64 j).toNat =
      cr.toNat + 3 + j.toNat ∧
    (BitVec.setWidth 64 wv + (3 : BitVec 64) + BitVec.setWidth 64 j).toNat <
      s.core.arena.length ∧
    ((s.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).setWidth 64).toNat =
      (s.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat ∧
    (s.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * s.core.cur_vars ∧
    (s.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < s.core.vals.length ∧
    (s.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * c.max_vars := by
  subst hwv
  have hcr3j : (BitVec.setWidth 64 wv + (3 : BitVec 64) + BitVec.setWidth 64 j).toNat =
      wv.toNat + 3 + j.toNat := by bv_omega
  have hlt_a : wv.toNat + 3 + j.toNat < s.core.arena.length := by omega
  let cl := s.core.arena[wv.toNat + 3 + j.toNat]?.getD 0#32
  have hcl_mem : cl.toNat ∈ fullArenaClauseLits s wv.toNat := by
    unfold fullArenaClauseLits fullArenaClauseLitsCore
    have hszc : sz.toNat = fullArenaClauseSizeCore s.core wv.toNat := hsz
    rw [← hszc, List.mem_map]
    refine ⟨cl, ?_, rfl⟩
    have htake : ((s.core.arena.drop (wv.toNat + 3)).take sz.toNat)[j.toNat]'(by
        simp [List.length_take, List.length_drop]; omega) = cl := by
      simp only [List.getElem_take, List.getElem_drop, cl]
      rw [List.getElem?_eq_getElem hlt_a, Option.getD_some]
    rw [← htake]; exact List.getElem_mem _
  have hcl_lt : cl.toNat < 2 * s.core.cur_vars :=
    hw.arena.lits_lt wv.toNat hcr hng cl.toNat hcl_mem
  have hcv := hlen.core_ok.cur_vars_le
  have hvl := hlen.core_ok.vals_len
  refine ⟨hcr3j, by rw [hcr3j]; exact hlt_a, bv_zext32_toNat cl, hcl_lt,
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hcl_lt (Nat.mul_le_mul_left 2 hcv))
      (Nat.le_of_eq hvl.symm),
    Nat.lt_of_lt_of_le hcl_lt (Nat.mul_le_mul_left 2 hcv)⟩

private def hckCas2 (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  if b < a then (b, a) else (a, b)

private theorem hck_cas2_mem {a b : BitVec 32} (z : BitVec 32) :
    (z = (hckCas2 a b).1 ∨ z = (hckCas2 a b).2) ↔ (z = a ∨ z = b) := by
  unfold hckCas2; split
  · exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  · exact Iff.rfl

private theorem hck_cas2_perm (a b : BitVec 32) :
    [(hckCas2 a b).1, (hckCas2 a b).2].Perm [a, b] := by
  unfold hckCas2; split
  · exact List.Perm.swap a b []
  · exact List.Perm.refl _

private theorem hck_cas2_max_right {a b : BitVec 32} (hb : b = 0xFFFFFFFF#32) :
    (hckCas2 a b).2 = 0xFFFFFFFF#32 := by
  subst hb; unfold hckCas2
  have hnl : ¬ (0xFFFFFFFF#32 : BitVec 32) < a := by bv_omega
  simp [hnl]

private theorem hck_cas2_max_both {a b : BitVec 32} (ha : a = 0xFFFFFFFF#32)
    (hb : b = 0xFFFFFFFF#32) :
    hckCas2 a b = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := by
  subst ha; subst hb; decide

private abbrev hckCas9 (x0 x1 x2 x3 x4 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (a0, a1) := hckCas2 x0 x1
  let (b3, b4) := hckCas2 x3 x4
  let (c2, c4) := hckCas2 x2 b4
  let (d2, d3) := hckCas2 c2 b3
  let (e1, e4) := hckCas2 a1 c4
  let (f0, f3) := hckCas2 a0 d3
  let (g0, g2) := hckCas2 f0 d2
  let (h1, h3) := hckCas2 e1 f3
  let (i1, i2) := hckCas2 h1 g2
  (g0, i1, i2, h3, e4)

private theorem hck_cas9_mem (x0 x1 x2 x3 x4 : BitVec 32) :
    let (a0, a1) := hckCas2 x0 x1
    let (b3, b4) := hckCas2 x3 x4
    let (c2, c4) := hckCas2 x2 b4
    let (d2, d3) := hckCas2 c2 b3
    let (e1, e4) := hckCas2 a1 c4
    let (f0, f3) := hckCas2 a0 d3
    let (g0, g2) := hckCas2 f0 d2
    let (h1, h3) := hckCas2 e1 f3
    let (i1, i2) := hckCas2 h1 g2
    (∀ z, (z = g0 ∨ z = i1 ∨ z = i2 ∨ z = h3 ∨ z = e4) ↔
      (z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4)) ∧
    (x3 = 0xFFFFFFFF#32 → x4 = 0xFFFFFFFF#32 → h3 = 0xFFFFFFFF#32 ∧ e4 = 0xFFFFFFFF#32) ∧
    (x4 = 0xFFFFFFFF#32 → e4 = 0xFFFFFFFF#32) := by
  dsimp only
  let a := hckCas2 x0 x1; let b := hckCas2 x3 x4
  let c := hckCas2 x2 b.2; let d := hckCas2 c.1 b.1
  let e := hckCas2 a.2 c.2; let f := hckCas2 a.1 d.2
  let g := hckCas2 f.1 d.1; let h := hckCas2 e.1 f.2
  let i := hckCas2 h.1 g.2
  have ha := hck_cas2_perm x0 x1; have hb := hck_cas2_perm x3 x4
  have hc := hck_cas2_perm x2 b.2; have hd := hck_cas2_perm c.1 b.1
  have he := hck_cas2_perm a.2 c.2; have hf := hck_cas2_perm a.1 d.2
  have hg := hck_cas2_perm f.1 d.1; have hh := hck_cas2_perm e.1 f.2
  have hi := hck_cas2_perm h.1 g.2
  have hperm : [g.1, i.1, i.2, h.2, e.2].Perm [x0, x1, x2, x3, x4] := by
    have p0 := (hi.append (List.Perm.refl [h.2, e.2])).cons g.1
    have p1 := ((List.Perm.swap h.2 g.2 [e.2]).cons h.1).cons g.1
    have p2 := (hh.append (List.Perm.refl [g.2, e.2])).cons g.1
    have p3 := ((List.Perm.swap g.2 f.2 [e.2]).cons e.1).cons g.1
    have p4 := (List.Perm.swap g.2 e.1 [f.2, e.2]).cons g.1
    have p5 := hg.append (List.Perm.refl [e.1, f.2, e.2])
    have p6 := ((List.Perm.swap f.2 e.1 [e.2]).cons d.1).cons f.1
    have p7 := (List.Perm.swap f.2 d.1 [e.1, e.2]).cons f.1
    have p8 := hf.append (List.Perm.refl [d.1, e.1, e.2])
    have p9 := (List.Perm.refl [a.1, d.2, d.1]).append he
    have p10 := (List.Perm.swap d.1 d.2 [a.2, c.2]).cons a.1
    have p11 := ((List.Perm.swap a.2 d.2 [c.2]).cons d.1).cons a.1
    have p12 := (List.Perm.swap a.2 d.1 [d.2, c.2]).cons a.1
    have p13 := ha.append (List.Perm.refl [d.1, d.2, c.2])
    have p14 := (List.Perm.refl [x0, x1]).append (hd.append (List.Perm.refl [c.2]))
    have p15 := (((List.Perm.swap c.2 b.1 []).cons c.1).cons x1).cons x0
    have p16 := (List.Perm.refl [x0, x1]).append (hc.append (List.Perm.refl [b.1]))
    have p17 := (List.Perm.refl [x0, x1, x2]).append ((List.Perm.swap b.1 b.2 []).trans hb)
    exact p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans
      (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans
        (p16.trans p17))))))))))))))))
  have hm : ∀ z, (z = g.1 ∨ z = i.1 ∨ z = i.2 ∨ z = h.2 ∨ z = e.2) ↔
      (z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4) := fun z => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hperm.mem_iff (a := z)
  refine ⟨hm, fun hx3 hx4 => ?_, fun hx4 => ?_⟩
  · have hb : hckCas2 x3 x4 = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := hck_cas2_max_both hx3 hx4
    have hc4 := hck_cas2_max_right (a := x2) (congrArg Prod.snd hb)
    have hd3 := hck_cas2_max_right (a := (hckCas2 x2 (hckCas2 x3 x4).2).1) (congrArg Prod.fst hb)
    have he4 := hck_cas2_max_right (a := (hckCas2 x0 x1).2) hc4
    have hf3 := hck_cas2_max_right (a := (hckCas2 x0 x1).1) hd3
    have hh3 := hck_cas2_max_right
      (a := (hckCas2 (hckCas2 x0 x1).2 (hckCas2 x2 (hckCas2 x3 x4).2).2).1) hf3
    exact ⟨hh3, he4⟩
  · have hb4 := hck_cas2_max_right (a := x3) hx4
    have hc4 := hck_cas2_max_right (a := x2) hb4
    exact hck_cas2_max_right (a := (hckCas2 x0 x1).2) hc4

private theorem hck_cas9_rel {x0 x1 x2 x3 x4 a0 a1 b3 b4 c2 c4 d2 d3 e1 e4 f0 f3 g0 g2 h1 h3 i1
    i2 : BitVec 32} (ha0 : a0 = (hckCas2 x0 x1).1) (ha1 : a1 = (hckCas2 x0 x1).2)
    (hb3 : b3 = (hckCas2 x3 x4).1) (hb4 : b4 = (hckCas2 x3 x4).2)
    (hc2 : c2 = (hckCas2 x2 b4).1) (hc4 : c4 = (hckCas2 x2 b4).2)
    (hd2 : d2 = (hckCas2 c2 b3).1) (hd3 : d3 = (hckCas2 c2 b3).2)
    (he1 : e1 = (hckCas2 a1 c4).1) (he4 : e4 = (hckCas2 a1 c4).2)
    (hf0 : f0 = (hckCas2 a0 d3).1) (hf3 : f3 = (hckCas2 a0 d3).2)
    (hg0 : g0 = (hckCas2 f0 d2).1) (_hg2 : g2 = (hckCas2 f0 d2).2)
    (hh1 : h1 = (hckCas2 e1 f3).1) (hh3 : h3 = (hckCas2 e1 f3).2)
    (hi1 : i1 = (hckCas2 h1 g2).1) (hi2 : i2 = (hckCas2 h1 g2).2) :
    ∀ z, (z = g0 ∨ z = i1 ∨ z = i2 ∨ z = h3 ∨ z = e4) →
      z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 := by
  subst ha0; subst ha1; subst hb3; subst hb4; subst hc2; subst hc4; subst hd2; subst hd3
  subst he1; subst he4; subst hf0; subst hf3; subst hg0; subst _hg2; subst hh1; subst hh3
  subst hi1; subst hi2
  intro z hz; exact (hck_cas9_mem x0 x1 x2 x3 x4).1 z |>.mp hz

private theorem hck_match_arena_entails {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hw : FullWitnessInv c F0 F_cur s.core)
    (hcl0 : s.core.cur_level = 0) {k : BitVec 32} (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (_htmp_lt : ∀ i < k.toNat, (s.core.tmp[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    {s0 s1 s2 s3 s4 : BitVec 32}
    (hs_mem : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ∨ z = s4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass s.core.tmp k.toNat)
    {cr csz c0 c1 c2 c3 c4 : BitVec 32}
    (hcr : cr.toNat ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cr.toNat = false)
    (hsz_nat : csz.toNat = fullArenaClauseSize s cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ s.core.arena.length)
    (hcov : ∀ q < csz.toNat,
      let cl := (s.core.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
      s.core.vals[cl]?.getD 0#8 = 0xFF#8 ∨
        (∃ r < k.toNat, cl = ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat))
    (hc_bd : ∀ r < k.toNat,
      ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * s.core.cur_vars)
    {c0' c1' c2' c3' c4' : BitVec 32}
    (hc_perm : ∀ z, (z = c0' ∨ z = c1' ∨ z = c2' ∨ z = c3' ∨ z = c4') ↔
      (z = c0 ∨ z = c1 ∨ z = c2 ∨ z = c3 ∨ z = c4))
    (hc3_max : k.toNat = 3 → c3' = 0xFFFFFFFF#32 ∧ c4' = 0xFFFFFFFF#32)
    (hc4_max : k.toNat = 4 → c4' = 0xFFFFFFFF#32)
    (heq0 : c0' = s0) (heq1 : c1' = s1) (heq2 : c2' = s2)
    (heq3 : 4 ≤ k.toNat → c3' = s3) (heq4 : 5 ≤ k.toNat → c4' = s4)
    (hmaxv : c.max_vars < 2 * dimacsBound) (hcv_le : s.core.cur_vars ≤ c.max_vars) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat)) := by
  refine hck_arena_entails_step hw hcl0 hcr hng hsz_nat hbd fun q hq => ?_
  rcases hcov q hq with hff | ⟨r, hr, hcl⟩
  · exact Or.inl hff
  · right
    let cr_bv := [c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32
    have hcr_lt : cr_bv.toNat < 2 * s.core.cur_vars := hc_bd r hr
    have hcr_ne : cr_bv ≠ 0xFFFFFFFF#32 := by
      intro h; rw [h] at hcr_lt; unfold dimacsBound at hmaxv
      have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
    have hmem_pre : cr_bv = c0 ∨ cr_bv = c1 ∨ cr_bv = c2 ∨ cr_bv = c3 ∨ cr_bv = c4 := by
      dsimp only [cr_bv]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp
    have hmem_post := (hc_perm cr_bv).mpr hmem_pre
    have hs_or : cr_bv = s0 ∨ cr_bv = s1 ∨ cr_bv = s2 ∨ cr_bv = s3 ∨ cr_bv = s4 := by
      rcases hmem_post with h | h | h | h | h
      · exact Or.inl (h.trans heq0)
      · exact Or.inr (Or.inl (h.trans heq1))
      · exact Or.inr (Or.inr (Or.inl (h.trans heq2)))
      · by_cases hk4 : 4 ≤ k.toNat
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (heq3 hk4)))))
        · exfalso; have hk3' : k.toNat = 3 := by omega
          exact hcr_ne (h.trans (hc3_max hk3').1)
      · by_cases hk5' : 5 ≤ k.toNat
        · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (heq4 hk5')))))
        · rcases (by omega : k.toNat = 3 ∨ k.toNat = 4) with hk3' | hk4'
          · exact absurd (h.trans (hc3_max hk3').2) hcr_ne
          · exact absurd (h.trans (hc4_max hk4')) hcr_ne
    rcases hs_mem cr_bv hs_or with hbad | hin
    · exact absurd hbad hcr_ne
    · rwa [hcl]

private theorem hck_slot_step_lt {ht_sz slot : BitVec 64} {e : Nat}
    (hpow : ∃ p, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p) (hht_lt : ht_sz.toNat < 2 ^ 30)
    (he : e < ht_sz.toNat) (hslot : slot.toNat < ht_sz.toNat) (hne : slot.toNat ≠ e) :
    let slot' := (slot + 1#64) &&& (ht_sz - 1#64)
    slot'.toNat < ht_sz.toNat ∧
    (e + ht_sz.toNat - slot'.toNat) % ht_sz.toNat <
      (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat := by
  intro slot'
  obtain ⟨p, _, hp⟩ := hpow
  have hmask : (ht_sz - 1#64).toNat = 2 ^ p - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hp]; exact Nat.two_pow_pos p))]
    change (ht_sz.toNat - 1) = _; omega
  have hs1 : (slot + 1#64).toNat = slot.toNat + 1 := by bv_omega
  have hmod : slot'.toNat = (slot.toNat + 1) % ht_sz.toNat := by
    dsimp only [slot']
    rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hs1, hp]
  have hlt' : slot'.toNat < ht_sz.toNat := by
    rw [hmod]; exact Nat.mod_lt _ (by omega)
  refine ⟨hlt', ?_⟩
  rw [hmod]
  by_cases hwrap : slot.toNat + 1 = ht_sz.toNat
  · have hmod0 : (slot.toNat + 1) % ht_sz.toNat = 0 := by rw [hwrap, Nat.mod_self]
    rw [hmod0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt he]
    have : e + ht_sz.toNat - slot.toNat = e + 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt1 : slot.toNat + 1 < ht_sz.toNat := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    by_cases hlt_e : slot.toNat < e
    · have ha : (e + ht_sz.toNat - (slot.toNat + 1)) % ht_sz.toNat = e - (slot.toNat + 1) := by
        rw [show e + ht_sz.toNat - (slot.toNat + 1) = (e - (slot.toNat + 1)) + ht_sz.toNat by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb : (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat = e - slot.toNat := by
        rw [show e + ht_sz.toNat - slot.toNat = (e - slot.toNat) + ht_sz.toNat by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha, hb]; omega
    · have hgt_e : e < slot.toNat := by omega
      have ha : (e + ht_sz.toNat - (slot.toNat + 1)) % ht_sz.toNat =
          e + ht_sz.toNat - (slot.toNat + 1) := Nat.mod_eq_of_lt (by omega)
      have hb : (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat = e + ht_sz.toNat - slot.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [ha, hb]; omega

private abbrev hckL1 {V : Ty → Type} {L : List Ty → Type} {t1 t2 : Ty}
    (op : OpCode [t1] [t2]) (x : Arg V t1) (k : V t2 → Expr V L [.bool]) :
    Expr V L [.bool] :=
  .let_ ⟨op, (x, ())⟩ fun (z, ()) => k z

private abbrev hckL2 {V : Ty → Type} {L : List Ty → Type} {t1 t2 t3 : Ty}
    (op : OpCode [t1, t2] [t3]) (x : Arg V t1) (y : Arg V t2)
    (k : V t3 → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨op, (x, (y, ()))⟩ fun (z, ()) => k z

private abbrev hckCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

private abbrev hckCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

private abbrev hckLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  hckL2 (.add i64) (.var arr) (.var b) fun c => .load i32 (.var c) k

private abbrev hckLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a => hckLd32Idx arr a k

private abbrev hckLd32Off {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (off : BitVec 64)
    (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a =>
  hckL2 (.add i64) (.var a) (.imm off) fun b => hckLd32Idx arr b k

private abbrev hckLdWvec {V : Ty → Type} {L : List Ty → Type}
    (wvec : V i64) (sl : V i32) (isLen : Bool)
    (k : V i64 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var sl) fun a =>
  hckL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
  hckL2 (.shl i64) (.var a) (.var b) fun c =>
  let go := fun d => hckLd32Idx wvec d fun ld => hckL1 (.zext 32 64) (.var ld) k
  if isLen then hckL2 (.add i64) (.var c) (.imm (1 : BitVec 64)) go else go c

private abbrev hckLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a =>
  hckL2 (.add i64) (.var arr) (.var a) fun b => .load i8 (.var b) k

private abbrev hckSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  hckL1 (.sext 8 32) (.var x) fun b =>
  hckL1 (.sext 8 32) (.var a) fun c =>
  hckCmp32 op (.var b) (.var c) k

private abbrev hckLmNe0 {V : Ty → Type} {L : List Ty → Type}
    (lm : V i64) (idx : V i32) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  hckLd8 lm idx fun x =>
  hckL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  hckL1 (.zext 8 32) (.var x) fun b =>
  hckL1 (.zext 8 32) (.var a) fun c => hckCmp32 .ne (.var b) (.var c) k

private abbrev hckCasHead {V : Ty → Type} {L : List Ty → Type}
    (sw x y : V i32) (k : V i32 → V i32 → V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J, ()) =>
    .cons (fun (sw', (x', (y', ()))) => k sw' x' y') .nil) fun (J, ()) =>
  hckCmp32 .ugt (.var x) (.var y) fun c => .jnz (.var c)
    (.jump J (.var x, (.var y, (.var x, ())))) (.jump J (.var sw, (.var x, (.var y, ()))))

private abbrev hckCasSortHead {V : Ty → Type} {L : List Ty → Type}
    (sw0 x0 x1 x2 x3 x4 : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L [.bool]) :
    Expr V L [.bool] :=
  hckCasHead sw0 x0 x1 fun sw1 a0 a1 =>
  hckCasHead sw1 x3 x4 fun sw2 b3 b4 =>
  hckCasHead sw2 x2 b4 fun sw3 c2 c4 =>
  hckCasHead sw3 c2 b3 fun sw4 d2 d3 =>
  hckCasHead sw4 a1 c4 fun sw5 e1 e4 =>
  hckCasHead sw5 a0 d3 fun sw6 f0 f3 =>
  hckCasHead sw6 f0 d2 fun sw7 g0 g2 =>
  hckCasHead sw7 e1 f3 fun sw8 h1 h3 =>
  hckCasHead sw8 h1 g2 fun sw9 i1 i2 => k sw9 g0 i1 i2 h3 e4

private abbrev hckHtPushLit {V : Ty → Type} {L : List Ty → Type}
    (c0 c1 c2 c3 c4 cn : V i32) (cl : V i32)
    (J : L [i32, i32, i32, i32, i32, i32, .bool]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32, i32, i32]]) (fun (_Jp5, ()) =>
    .cons (fun (a, (b, (c, (d, (e, ()))))) =>
      hckL2 (.add i32) (.var cn) (.imm (1 : BitVec 32)) fun cn1 =>
      .jump J (.var a, (.var b, (.var c, (.var d, (.var e,
        (.var cn1, (.imm (true : Bool), ()))))))))
    .nil) fun (Jp5, ()) =>
  hckCmp32 .eq (.var cn) (.imm (0 : BitVec 32)) fun c_0 => .jnz (.var c_0)
    (.jump Jp5 (.var cl, (.var c1, (.var c2, (.var c3, (.var c4, ())))))) (
  .group (sig := [[i32, i32, i32, i32]]) (fun (_Jp4, ()) =>
    .cons (fun (b, (c, (d, (e, ())))) =>
      .jump Jp5 (.var c0, (.var b, (.var c, (.var d, (.var e, ()))))))
    .nil) fun (Jp4, ()) =>
  hckCmp32 .eq (.var cn) (.imm (1 : BitVec 32)) fun c_1 => .jnz (.var c_1)
    (.jump Jp4 (.var cl, (.var c2, (.var c3, (.var c4, ()))))) (
  .group (sig := [[i32, i32, i32]]) (fun (_Jp3, ()) =>
    .cons (fun (c, (d, (e, ()))) =>
      .jump Jp4 (.var c1, (.var c, (.var d, (.var e, ())))))
    .nil) fun (Jp3, ()) =>
  hckCmp32 .eq (.var cn) (.imm (2 : BitVec 32)) fun c_2 => .jnz (.var c_2)
    (.jump Jp3 (.var cl, (.var c3, (.var c4, ())))) (
  .group (sig := [[i32, i32]]) (fun (_Jp2, ()) =>
    .cons (fun (d, (e, ())) =>
      .jump Jp3 (.var c2, (.var d, (.var e, ()))))
    .nil) fun (Jp2, ()) =>
  hckCmp32 .eq (.var cn) (.imm (3 : BitVec 32)) fun c_3 => .jnz (.var c_3)
    (.jump Jp2 (.var cl, (.var c4, ())))
    (.jump Jp2 (.var c3, (.var cl, ()))))))

private def hck_htProbeLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (ht_off ht_sz : V i64) (k s4 s0 s3 s1 s2 sw0 : V i32) (slot0 ar vals scr : V i64) :
    Expr V L [.bool] :=
  .group (sig := [[i32, i64]]) (fun (_J17, ()) =>
    .cons (fun (_, (_, ())) => .ret (.imm (false : Bool), ())) .nil) fun (J17, ()) =>
  .group (sig := [[i32, i64]]) (fun (J18, ()) =>
    .cons (fun (sw_a, (slot, ())) => .jnz (.imm (true : Bool)) (
      hckL2 (.add i64) (.var ht_off) (.var slot) fun v109 =>
      hckLd32Idx scr v109 fun cr =>
      hckCmp32 .eq (.var cr) (.imm (4294967295 : BitVec 32)) fun v113 =>
      .jnz (.var v113) (.jump J17 (.var sw_a, (.var slot, ()))) (
        hckLd32 ar cr fun hdr =>
        .group (sig := [[i32]]) (fun (_J19, ()) =>
          .cons (fun (a118, ()) =>
            hckL2 (.add i64) (.var slot) (.imm (1 : BitVec 64)) fun v119 =>
            hckL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun v120 =>
            hckL2 (.and i64) (.var v119) (.var v120) fun v121 =>
            .jump J18 (.var a118, (.var v121, ()))) .nil) fun (J19, ()) =>
        hckL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun v118 =>
        hckL2 (.and i32) (.var hdr) (.var v118) fun v119 =>
        hckCmp32 .eq (.var v119) (.imm (0 : BitVec 32)) fun v120 => .jnz (.var v120) (
          hckLd32Off ar cr (2 : BitVec 64) fun csz =>
          .group (sig := [[i32, i32, i32, i32, i32, i32, .bool, i32]]) (fun (_J20, ()) =>
            .cons (fun (c0, (c1, (c2, (c3, (c4, (cn, (ok, (_j, ())))))))) =>
              .group (sig := [[i32, i32, i32, i32, i32, i32]]) (fun (_J21, ()) =>
                .cons (fun (sw', (_, (_, (_, (_, (_, ())))))) =>
                  .jump J19 (.var sw', ())) .nil) fun (J21, ()) =>
              .jnz (.var ok) (
                hckCmp32 .eq (.var cn) (.var k) fun v134 => .jnz (.var v134) (
                  hckCasSortHead sw_a c0 c1 c2 c3 c4 fun sw9 g0 i1 i2 h3 e4 =>
                  let failJ := .jump J21 (.var sw9, (.var g0, (.var i1, (.var i2,
                    (.var h3, (.var e4, ()))))))
                  hckCmp32 .eq (.var g0) (.var s0) fun e_0 => .jnz (.var e_0) (
                  hckCmp32 .eq (.var i1) (.var s1) fun e_1 => .jnz (.var e_1) (
                  hckCmp32 .eq (.var i2) (.var s2) fun e_2 => .jnz (.var e_2) (
                    .group (sig := [[]]) (fun (_J31, ()) => .cons (fun () =>
                      hckCmp32 .ult (.var k) (.imm (5 : BitVec 32)) fun k5 => .jnz (.var k5)
                        (.ret (.imm (true : Bool), ())) (
                      hckCmp32 .eq (.var e4) (.var s4) fun e_4 => .jnz (.var e_4)
                        (.ret (.imm (true : Bool), ())) failJ))
                      .nil) fun (J31, ()) =>
                    hckCmp32 .ult (.var k) (.imm (4 : BitVec 32)) fun k4 => .jnz (.var k4)
                      (.jump J31 ()) (
                    hckCmp32 .eq (.var h3) (.var s3) fun e_3 => .jnz (.var e_3)
                      (.jump J31 ()) failJ))
                  failJ) failJ) failJ
                ) (.jump J21 (.var sw_a, (.var c0, (.var c1, (.var c2, (.var c3, (.var c4, ())))))))
              ) (.jump J21 (.var sw_a, (.var c0, (.var c1, (.var c2, (.var c3, (.var c4, ())))))))
            ) .nil) fun (J20, ()) =>
          .group (sig := [[i32, i32, i32, i32, i32, i32, i32]]) (fun (J21, ()) =>
            .cons (fun (c0, (c1, (c2, (c3, (c4, (cn, (j, ()))))))) =>
              hckCmp32 .ult (.var j) (.var csz) fun hj => .jnz (.var hj) (
                hckL1 (.zext 32 64) (.var cr) fun cr64 =>
                hckL2 (.add i64) (.var cr64) (.imm (3 : BitVec 64)) fun c3' =>
                hckL1 (.zext 32 64) (.var j) fun j64 =>
                hckL2 (.add i64) (.var c3') (.var j64) fun off =>
                hckLd32Idx ar off fun cl => hckLd8 vals cl fun lv =>
                hckSgn0 .sgt lv fun hp => .jnz (.var hp) (
                  .jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
                    (.var cn, (.imm (false : Bool), (.var j, ()))))))))) (
                .group (sig := [[i32, i32, i32, i32, i32, i32, .bool]]) (fun (_J22, ()) =>
                  .cons (fun (c0', (c1', (c2', (c3', (c4', (cn', (_ok', ()))))))) =>
                    hckL2 (.add i32) (.var j) (.imm (1 : BitVec 32)) fun j1 =>
                    .jump J21 (.var c0', (.var c1', (.var c2', (.var c3', (.var c4',
                      (.var cn', (.var j1, ())))))))) .nil) fun (J22, ()) =>
                hckSgn0 .eq lv fun hz => .jnz (.var hz) (
                  hckCmp32 .eq (.var cn) (.var k) fun hck => .jnz (.var hck) (
                    .jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
                      (.var cn, (.imm (false : Bool), (.var j, ()))))))))) (
                    hckHtPushLit c0 c1 c2 c3 c4 cn cl J22)
                ) (.jump J22 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
                    (.var cn, (.imm (true : Bool), ()))))))))
              )) (.jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
                    (.var cn, (.imm (true : Bool), (.var j, ()))))))))))
            .nil) fun (J21, ()) =>
          .jump J21 (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
            (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
            (.imm (4294967295 : BitVec 32), (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))))))
        ) (.jump J19 (.var sw_a, ())))
    ) (.jump J17 (.var sw_a, (.var slot, ())))) .nil) fun (J18, ()) =>
  .jump J18 (.var sw0, (.var slot0, ()))

private def hck_watchScanExpr {V : Ty → Type} {L : List Ty → Type}
    (i : V i32) (res : V .bool) (nlits tmp lm wvec wstk vals : V i64)
    (J3 : L [.bool]) : Expr V L [.bool] :=
  hckLd32 tmp i fun sl =>
  hckLdWvec wvec sl false fun off =>
  hckLdWvec wvec sl true fun len =>
  hckL2 (.add i64) (.var off) (.var len) fun wend =>
  .group (sig := [[.bool, i64]]) (fun (_J4, ()) =>
    .cons (fun (res', (_p, ())) => .jump J3 (.var res', ())) .nil) fun (J4, ()) =>
  .group (sig := [[i64]]) (fun (J5, ()) =>
    .cons (fun (p, ()) =>
      hckCmp64 .ult (.var p) (.var wend) fun hp => .jnz (.var hp) (
        hckLd32Idx wstk p fun w0 =>
        hckL2 (.add i64) (.var p) (.imm (1 : BitVec 64)) fun p1 =>
        .group (sig := [[.bool, i64]]) (fun (_J6, ()) =>
          .cons (fun (_res', (p', ())) => .jump J5 (.var p', ())) .nil) fun (J6, ()) =>
        hckL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        hckCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb => .jnz (.var hb) (
          hckL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[.bool]]) (fun (_J7, ()) =>
            .cons (fun (r', ()) => .jump J6 (.var r', (.var p1, ()))) .nil) fun (J7, ()) =>
          hckL1 (.zext 32 64) (.var ot) fun ot64 =>
          hckCmp64 .ult (.var ot64) (.var nlits) fun hol => .jnz (.var hol) (
            hckLd8 vals ot fun ov =>
            hckSgn0 .slt ov fun hn =>
              .jnz (.var hn) (.jump J4 (.imm (true : Bool), (.var p1, ()))) (
            hckSgn0 .eq ov fun hz => .jnz (.var hz) (
              hckLmNe0 lm ot fun hm => .jnz (.var hm) (.jump J4 (.imm (true : Bool), (.var p1, ())))
                (.jump J7 (.var res, ()))) (.jump J7 (.var res, ())))
          ) (.jump J7 (.var res, ()))
        ) (hckCmp64 .uge (.var p1) (.var wend) fun hpe => .jnz (.var hpe)
          (.jump J4 (.var res, (.var p1, ())))
          (hckL2 (.add i64) (.var p1) (.imm (1 : BitVec 64)) fun p2 =>
            .jump J6 (.var res, (.var p2, ()))))
      ) (.jump J4 (.var res, (.var p, ())))) .nil) fun (J5, ()) =>
  .jump J5 (.var off, ())

local macro "hck_cas_join_head" sw:ident x:ident y:ident x':ident y':ident
    hx:ident hy:ident mj:ident k:tactic : tactic =>
  `(tactic| (
    c0_hsteps_nogrp
    refine LeanQbe.T.wp_join_group (ts := [i32, i32, i32])
      (fun ($sw, $x', $y', ()) mp =>
        mp = $mj ∧ $x' = (hckCas2 $x $y).1 ∧ $y' = (hckCas2 $x $y).2)
      (by rintro _ ⟨$sw, $x', $y', ⟨⟩⟩ mp ⟨hmp, $hx, $hy⟩; subst mp; $k)
      (fun Jc hJc => by
        c0_hsteps_nogrp; c0_hsplit
        · have hlt : $y < $x := BitVec.lt_def.mpr (by assumption)
          c0_hsteps_nogrp
          exact hJc ($x, $y, $x, ()) $mj ⟨rfl, by simp [hckCas2, hlt], by simp [hckCas2, hlt]⟩
        · have hnlt : ¬ $y < $x := fun h => absurd (BitVec.lt_def.mp h) (by assumption)
          c0_hsteps_nogrp
          exact hJc (_, $x, $y, ()) $mj ⟨rfl, by simp [hckCas2, hnlt], by simp [hckCas2, hnlt]⟩)))

local macro "hck_cas_join_tail" sw:ident x:ident y:ident x':ident y':ident
    hx:ident hy:ident mj:ident k:tactic : tactic =>
  `(tactic| (
    c0_hsteps_nogrp
    refine LeanQbe.T.wp_join_group (ts := [i32, i32, i32])
      (fun ($x', $y', $sw, ()) mp =>
        mp = $mj ∧ $x' = (hckCas2 $x $y).1 ∧ $y' = (hckCas2 $x $y).2)
      (by rintro _ ⟨$x', $y', $sw, ⟨⟩⟩ mp ⟨hmp, $hx, $hy⟩; subst mp; $k)
      (fun Jc hJc => by
        c0_hsteps_nogrp; c0_hsplit
        · have hlt : $y < $x := BitVec.lt_def.mpr (by assumption)
          c0_hsteps_nogrp
          exact hJc ($y, $x, $x, ()) $mj ⟨rfl, by simp [hckCas2, hlt], by simp [hckCas2, hlt]⟩
        · have hnlt : ¬ $y < $x := fun h => absurd (BitVec.lt_def.mp h) (by assumption)
          c0_hsteps_nogrp
          exact hJc ($x, $y, _, ()) $mj ⟨rfl, by simp [hckCas2, hnlt], by simp [hckCas2, hnlt]⟩)))

local macro "hck_cas9_head" _s0:ident x0:ident x1:ident x2:ident x3:ident x4:ident
    g0:ident i1:ident i2:ident h3:ident e4:ident mj:ident k:tactic : tactic =>
  `(tactic| (
    hck_cas_join_head s1 $x0 $x1 a0 a1 ha0 ha1 $mj
    hck_cas_join_head s2 $x3 $x4 b3 b4 hb3 hb4 $mj
    hck_cas_join_head s3 $x2 b4 c2 c4 hc2 hc4 $mj
    hck_cas_join_head s4 c2 b3 d2 d3 hd2 hd3 $mj
    hck_cas_join_head s5 a1 c4 e1 $e4 he1 he4 $mj
    hck_cas_join_head s6 a0 d3 f0 f3 hf0 hf3 $mj
    hck_cas_join_head s7 f0 d2 $g0 g2 hg0 hg2 $mj
    hck_cas_join_head s8 e1 f3 h1 $h3 hh1 hh3 $mj
    hck_cas_join_head _s9 h1 g2 $i1 $i2 hi1 hi2 $mj
    (subst ha0; subst ha1; subst hb3; subst hb4; subst hc2; subst hc4; subst hd2; subst hd3;
     subst he1; subst he4; subst hf0; subst hf3; subst hg0; subst hg2; subst hh1; subst hh3;
     subst hi1; subst hi2; $k)))

local macro "hck_cas9_tail_keep" s9:ident x0:ident x1:ident x2:ident x3:ident x4:ident
    g0:ident i1:ident i2:ident h3:ident e4:ident hmem:ident mj:ident k:tactic : tactic =>
  `(tactic| (
    hck_cas_join_tail s1 $x0 $x1 a0 a1 ha0 ha1 $mj
    hck_cas_join_tail s2 $x3 $x4 b3 b4 hb3 hb4 $mj
    hck_cas_join_tail s3 $x2 b4 c2 c4 hc2 hc4 $mj
    hck_cas_join_tail s4 c2 b3 d2 d3 hd2 hd3 $mj
    hck_cas_join_tail s5 a1 c4 e1 $e4 he1 he4 $mj
    hck_cas_join_tail s6 a0 d3 f0 f3 hf0 hf3 $mj
    hck_cas_join_tail s7 f0 d2 $g0 g2 hg0 hg2 $mj
    hck_cas_join_tail s8 e1 f3 h1 $h3 hh1 hh3 $mj
    hck_cas_join_tail $s9 h1 g2 $i1 $i2 hi1 hi2 $mj
    (have $hmem := hck_cas9_rel ha0 ha1 hb3 hb4 hc2 hc4 hd2 hd3 he1 he4 hf0 hf3 hg0 hg2 hh1 hh3
       hi1 hi2; $k)))

private theorem hck_tuple5_set_step_val {cv : Nat}
    {c0 c1 c2 c3 c4 c0' c1' c2' c3' c4' cl : BitVec 32} {cn : Nat}
    (htup : (c0', c1', c2', c3', c4') = match cn with
      | 0 => (cl, c1, c2, c3, c4) | 1 => (c0, cl, c2, c3, c4)
      | 2 => (c0, c1, cl, c3, c4) | 3 => (c0, c1, c2, cl, c4)
      | _ => (c0, c1, c2, c3, cl))
    (hcn : cn < 5)
    (hc_bd : ∀ r < cn, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv)
    (hcl_bd : cl.toNat < 2 * cv) :
    (∀ r < cn + 1, ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv) ∧
    (∀ r < cn, ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32) =
      ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32)) ∧
    ([c0', c1', c2', c3', c4'][cn]?.getD 0xFFFFFFFF#32) = cl ∧
    (cn ≤ 2 → c3' = c3 ∧ c4' = c4) ∧ (cn ≤ 3 → c4' = c4) := by
  rcases (by omega : cn = 0 ∨ cn = 1 ∨ cn = 2 ∨ cn = 3 ∨ cn = 4) with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    cases htup
    refine ⟨fun r hr => ?_, fun r hr => ?_, by simp, fun h => ?_, fun h => ?_⟩
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | omega | exact hcl_bd | exact hc_bd 0 (by omega) | exact hc_bd 1 (by omega)
        | exact hc_bd 2 (by omega) | exact hc_bd 3 (by omega)
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | rfl
    · first | exact ⟨rfl, rfl⟩ | omega
    · first | rfl | omega

private theorem hck_ht_probe_loop_wp {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)}
    {s : FullState} {R : Mem 64 → Prop} {k g0 i1 i2 h3 e4 sw0 : BitVec 32}
    {ht_off ht_sz slot0 : BitVec 64} {mj : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    (hlen : FullState.LengthsOk c s) (hw : FullWitnessInv c F0 F_cur s.core)
    (_hmk : FullLitMarksClear c s)
    (hcl0 : s.core.cur_level = 0) (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (hht_lt : ht_sz.toNat < 2 ^ 30) (hht_bd : ht_off.toNat + ht_sz.toNat ≤ c.scratch_cap)
    (hpow : ∃ p, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p)
    (he : ∃ e < ht_sz.toNat, s.scratch.scratch_buf[ht_off.toNat + e]? = some 0xFFFFFFFF#32)
    (hht_refs : ∀ j < ht_sz.toNat,
      let cr := s.scratch.scratch_buf[ht_off.toNat + j]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s)
    (htmp_lt : ∀ i < k.toNat, (s.core.tmp[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hs_mem : ∀ z, (z = g0 ∨ z = i1 ∨ z = i2 ∨ z = h3 ∨ z = e4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass s.core.tmp k.toNat)
    (hslot0 : slot0.toNat < ht_sz.toNat) (hmj : (FullMem c s ⋆ R) mj)
    (hQ : ∀ res m,
      (res = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat))) →
      (FullMem c s ⋆ R) m → Q (res, ()) m) :
    wp Γ Q X (hck_htProbeLoopExpr (V := Val) (L := Cont) ht_off ht_sz
      k e4 g0 h3 i1 i2 sw0 slot0 c.pArena c.pVals c.pScratchBuf) mj := by
  have hmx := c.hmaxv; have hsc := c.hscr; unfold dimacsBound at hmx hsc
  have hcv_le := hlen.core_ok.cur_vars_le; have hvalsl := hlen.core_ok.vals_len
  have har_le := hlen.core_ok.arena_len_le
  have harl := hlen.core_ok.arena_len_arr; have hscrl := hlen.scratch_ok.scratch_buf_len
  obtain ⟨e, he_lt, he_empty⟩ := he
  unfold hck_htProbeLoopExpr
  dsimp only [hckL1, hckL2, hckCmp32, hckCmp64, hckLd32Idx, hckLd32, hckLd32Off, hckLd8, hckSgn0,
    hckCasSortHead, hckCasHead, hckHtPushLit]
  refine LeanQbe.T.wp_loop_break_group (brkTs := [i32, i64]) (lpTs := [i32, i64])
    (fun (_, _, ()) mb => mb = mj)
    (fun rem (sw_a, slot, ()) ms => ms = mj ∧
      rem = (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat ∧ slot.toNat < ht_sz.toNat) ?_ ?_ ?_
  · rintro _ ⟨_, _, ⟨⟩⟩ mb hmb; subst hmb; c0_hsteps!
    exact hQ false _ (fun hf => by cases hf) hmj
  · rintro Bs Ls rem ⟨sw_a, slot, ⟨⟩⟩ ms hBs hLs ⟨hms, rfl, hslot_lt⟩
    subst ms
    have hidx_eq : (ht_off + slot).toNat = ht_off.toNat + slot.toNat := by bv_omega
    have hidx_arr : (ht_off + slot).toNat < s.scratch.scratch_buf.length := by omega
    dsimp only [Blocks.get, Member.here]; c0_hsteps_nogrp; c0_hsplit
    · c0_hsteps!; exact hBs (sw_a, slot, ()) _ rfl
    · let cr := s.scratch.scratch_buf[(ht_off + slot).toNat]'hidx_arr
      have hcr_ne : cr ≠ 0xFFFFFFFF#32 := hc
      have hslot_ne : slot.toNat ≠ e := fun hse => by
        apply hcr_ne
        have h1 : s.scratch.scratch_buf[ht_off.toNat + slot.toNat]? = some cr :=
          hidx_eq ▸ List.getElem?_eq_getElem hidx_arr
        rw [hse, he_empty] at h1; exact (Option.some.inj h1).symm
      have hcr_ref : cr.toNat ∈ fullArenaClauseRefs s := by
        have h1 := hht_refs slot.toNat hslot_lt; dsimp only at h1
        rw [← hidx_eq, List.getElem?_eq_getElem hidx_arr, Option.getD_some] at h1
        exact h1.resolve_left hcr_ne
      have hwf := hw.arena.refs_wf cr.toNat hcr_ref
      have hcr_arr : (cr.setWidth 64).toNat < s.core.arena.length := by rw [bv_zext32_toNat]; omega
      have ⟨hstep_lt, hstep_dec⟩ := hck_slot_step_lt hpow hht_lt he_lt hslot_lt hslot_ne
      clear hc; c0_hsteps_nogrp
      refine LeanQbe.T.wp_join_group (ts := [i32]) (fun (sw_n, ()) mn => mn = mj)
        (fun _ ⟨sw_n, ⟨⟩⟩ mn hm_eq => by
          rw [hm_eq]; c0_hsteps!
          exact hLs _ (sw_n, (slot + 1#64) &&& (ht_sz - 1#64), ()) mj hstep_dec
            ⟨rfl, rfl, hstep_lt⟩) ?_
      rotate_left
      intro Jn hJn; c0_hsplit
      · have hcr2_arr : (cr.setWidth 64 + 2#64).toNat < s.core.arena.length := by bv_omega
        have hng_raw : s.core.arena[cr.toNat]'(by omega) &&& (524288#32 ||| 4194304#32) =
            0#32 := by
          rw [← list_getElem_congr (bv_zext32_toNat cr) (by omega) hcr_arr]; exact hc
        have hng : fullArenaClauseGarb s cr.toNat = false := by
          unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hck_garb_false_of_and hng_raw
        let csz := s.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_arr
        have hcsz_nat : csz.toNat = fullArenaClauseSize s cr.toNat := by
          dsimp only [csz]; unfold fullArenaClauseSize fullArenaClauseSizeCore
          have h2 : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by bv_omega
          rw [list_getElem_congr h2 hcr2_arr (by omega),
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hbd_c : cr.toNat + 3 + csz.toNat ≤ s.core.arena.length := by
          rw [hcsz_nat]; exact Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 (by omega))
        clear hc; c0_hsteps_nogrp
        refine LeanQbe.T.wp_loop_break_group
          (brkTs := [i32, i32, i32, i32, i32, i32, .bool, i32])
          (lpTs := [i32, i32, i32, i32, i32, i32, i32])
          (fun (c0, c1, c2, c3, c4, cn, ok, _, ()) mb => mb = mj ∧
            (ok = true → cn = k →
              (∀ q < csz.toNat,
                let cl := (s.core.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
                s.core.vals[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < k.toNat, cl =
                  ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
              (∀ r < k.toNat, ([c0, c1, c2, c3, c4][r]?.getD
                0xFFFFFFFF#32).toNat < 2 * s.core.cur_vars) ∧
              (k.toNat = 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
              (k.toNat = 4 → c4 = 0xFFFFFFFF#32)))
          (fun rem (c0, c1, c2, c3, c4, cn, j, ()) ml => ml = mj ∧
            rem = csz.toNat - j.toNat ∧ j.toNat ≤ csz.toNat ∧ cn.toNat ≤ k.toNat ∧
            (∀ q < j.toNat,
              let cl := (s.core.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
              s.core.vals[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < cn.toNat, cl =
                ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
            (∀ r < cn.toNat, ([c0, c1, c2, c3, c4][r]?.getD
              0xFFFFFFFF#32).toNat < 2 * s.core.cur_vars) ∧
            (cn.toNat ≤ 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
            (cn.toNat ≤ 4 → c4 = 0xFFFFFFFF#32)) ?_ ?_ ?_
        · rintro _ ⟨c0, c1, c2, c3, c4, cn, ok, _, ⟨⟩⟩ mb ⟨hm_eq, hok_c⟩
          subst mb
          refine LeanQbe.T.wp_unroll_group fun _ _ => ?_
          c0_hsplit
          · have hok_t : ok = true := hc; clear hc; c0_hsplit
            · have hcn_k : cn = k := hc; obtain ⟨hcov_c, hcbd_c, hc3m, hc4m⟩ := hok_c hok_t hc
              clear hc
              hck_cas9_head sw_a c0 c1 c2 c3 c4 cg0 ci1 ci2 ch3 ce4 mj {
                have hcas_c := hck_cas9_mem c0 c1 c2 c3 c4; c0_hsplit
                · have he0 := hc; clear hc; c0_hsplit
                  · have he1 := hc; clear hc; c0_hsplit
                    · have he2 := hc; clear hc; c0_hsteps_nogrp
                      refine LeanQbe.T.wp_join_group (ts := [])
                        (fun () mk' => mk' = mj ∧
                          (4 ≤ k.toNat → (hckCas9 c0 c1 c2 c3 c4).2.2.2.1 = h3))
                        (fun _ ⟨⟩ mk' ⟨hmk', he3_fn⟩ => by
                          subst mk'; c0_hsplit
                          · have he4_fn : 5 ≤ k.toNat → (hckCas9 c0 c1 c2 c3 c4).2.2.2.2 = e4 :=
                              fun _ => by exfalso; bv_omega
                            have hent := hck_match_arena_entails hw hcl0 hk3 hk5 htmp_lt hs_mem
                              hcr_ref hng hcsz_nat hbd_c hcov_c hcbd_c hcas_c.1
                              (fun hk3' => hcas_c.2.1 (hc3m hk3').1 (hc3m hk3').2)
                              (fun hk4' => hcas_c.2.2 (hc4m hk4')) he0 he1 he2 he3_fn
                              he4_fn hmx hcv_le
                            c0_hsteps_nogrp
                            exact hQ true mj (fun _ => hent) hmj
                          · clear hc; c0_hsplit
                            · have he4_eq : 5 ≤ k.toNat → (hckCas9 c0 c1 c2 c3 c4).2.2.2.2 = e4 :=
                                fun _ => hc
                              have hent := hck_match_arena_entails hw hcl0 hk3 hk5 htmp_lt hs_mem
                                hcr_ref hng hcsz_nat hbd_c hcov_c hcbd_c hcas_c.1
                                (fun hk3' => hcas_c.2.1 (hc3m hk3').1 (hc3m hk3').2)
                                (fun hk4' => hcas_c.2.2 (hc4m hk4')) he0 he1 he2 he3_fn
                                he4_eq hmx hcv_le
                              c0_hsteps_nogrp
                              exact hQ true mj (fun _ => hent) hmj
                            · c0_hsteps!; exact hJn (_, ()) mj rfl)
                        (fun J31 hJ31 => by
                          c0_hsplit
                          · have hk4 : k.toNat < 4 := hc
                            clear hc; c0_hsteps!
                            exact hJ31 () mj ⟨rfl, fun _ => by exfalso; omega⟩
                          · clear hc; c0_hsplit
                            · c0_hsteps!; exact hJ31 () mj ⟨rfl, fun _ => hc⟩
                            · c0_hsteps!; exact hJn (_, ()) mj rfl)
                    · c0_hsteps!; exact hJn (_, ()) mj rfl
                  · c0_hsteps!; exact hJn (_, ()) mj rfl
                · c0_hsteps!; exact hJn (_, ()) mj rfl}
            · c0_hsteps!; exact hJn (_, ()) mj rfl
          · c0_hsteps!; exact hJn (_, ()) mj rfl
        · rintro Bc Lc rem ⟨c0, c1, c2, c3, c4, cn, j, ⟨⟩⟩ ml hBc hLc
            ⟨hml_eq, hrem_eq, hj_le, hcn_le, hcov_j, hcbd_j, hc3_j, hc4_j⟩
          subst ml; subst rem
          c0_hsplit
          · have hj_lt : j.toNat < csz.toNat := hc
            obtain ⟨hcr3j, hcl_arr, hcl_ze, hcl_lt, hcl_vals, _⟩ :=
              hck_cl_elem_bounds hw hlen hcr_ref hng hcsz_nat hbd_c hj_lt (rfl : cr = cr)
            let cl := s.core.arena[(cr.setWidth 64 + 3#64 + j.setWidth 64).toNat]'hcl_arr
            have hcl_eq : cl = s.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 := by
              dsimp only [cl]
              have hcongr := list_getElem_congr hcr3j hcl_arr (by omega)
              simp only [show (3 : BitVec 64) = 3#64 from rfl] at hcongr
              rw [hcongr, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hcl_lt' : cl.toNat < 2 * s.core.cur_vars := by rw [hcl_eq]; exact hcl_lt
            have hcl_v : cl.toNat < s.core.vals.length := by
              rw [← bv_zext32_toNat, ← hcl_eq] at hcl_vals; exact hcl_vals
            have hmod : (ht_off.toNat + slot.toNat) % 2 ^ 64 = (ht_off + slot).toNat := rfl
            have hcr_at : s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) % 2 ^ 64]'(by
                rw [hmod]; exact hidx_arr) = cr :=
              list_getElem_congr hmod _ hidx_arr
            have ha_idx : ((s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) % 2 ^ 64]'(by
                rw [hmod]; exact hidx_arr)).toNat + BitVec.toNat (3 : BitVec 64) +
                j.toNat) % 2 ^ 64 = (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat := by
              rw [hcr_at]; dsimp only [cr]; simp only [BitVec.toNat_add, bv_zext32_toNat]
              rw [show BitVec.toNat (3 : BitVec 64) = 3 from rfl,
                show BitVec.toNat (3#64 : BitVec 64) = 3 from rfl]; omega
            have ha_arr' : (s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) % 2 ^ 64].toNat +
                BitVec.toNat (3 : BitVec 64) + j.toNat) % 2 ^ 64 < s.core.arena.length := by
              rw [ha_idx]; exact hcl_arr
            have hcl_g : s.core.arena[(s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) %
                2 ^ 64].toNat + BitVec.toNat (3 : BitVec 64) + j.toNat) % 2 ^ 64]'ha_arr' =
                cl :=
              list_getElem_congr ha_idx ha_arr' hcl_arr
            have hval_cl : s.core.vals[(s.core.arena[(s.scratch.scratch_buf[(ht_off.toNat +
                slot.toNat) % 2 ^ 64].toNat + BitVec.toNat (3 : BitVec 64) + j.toNat) %
                2 ^ 64]'ha_arr').toNat]'(by rw [hcl_g]; exact hcl_v) =
                s.core.vals[cl.toNat]'hcl_v :=
              list_getElem_congr (congrArg BitVec.toNat hcl_g) _ hcl_v
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
            clear hc; c0_hsplit
            · c0_hsteps!
              exact hBc (c0, c1, c2, c3, c4, cn, false, j, ()) mj ⟨rfl, fun hf => by cases hf⟩
            · have hnsgt : ¬ (0#32 : BitVec 32).slt
                  (BitVec.signExtend 32 (s.core.vals[cl.toNat]'hcl_v)) = true := by
                intro hs; rw [hval_cl] at hc; exact Bool.false_ne_true (hc.symm.trans hs)
              clear hc
              refine LeanQbe.T.wp_join_group (ts := [i32, i32, i32, i32, i32, i32, .bool])
                (fun (c0', c1', c2', c3', c4', cn', _ok', ()) mp => mp = mj ∧
                  cn'.toNat ≤ k.toNat ∧
                  (∀ q < j.toNat + 1,
                    let cl' := (s.core.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
                    s.core.vals[cl']?.getD 0#8 = 0xFF#8 ∨ ∃ r < cn'.toNat, cl' =
                      ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32).toNat) ∧
                  (∀ r < cn'.toNat,
                    ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32).toNat <
                      2 * s.core.cur_vars) ∧
                  (cn'.toNat ≤ 3 → c3' = 0xFFFFFFFF#32 ∧ c4' = 0xFFFFFFFF#32) ∧
                  (cn'.toNat ≤ 4 → c4' = 0xFFFFFFFF#32))
                (fun _ ⟨c0', c1', c2', c3', c4', cn', _ok', ⟨⟩⟩ mp
                  ⟨hmp, hcn'_le, hcov', hbd', hc3', hc4'⟩ => by
                  subst mp; c0_hsteps_nogrp
                  exact hLc (csz.toNat - (j + 1#32).toNat)
                    (c0', c1', c2', c3', c4', cn', j + 1#32, ()) mj (by omega)
                    ⟨rfl, rfl, by omega, hcn'_le, by rw [hj1]; exact hcov', hbd', hc3', hc4'⟩) ?_
              intro J22 hJ22
              c0_hstraight; c0_hsplit
              · clear hc; c0_hstraight; c0_hsplit
                · c0_hsteps!
                  exact hBc (c0, c1, c2, c3, c4, cn, false, j, ()) mj ⟨rfl, fun hf => by cases hf⟩
                · have hcn_lt : cn.toNat < k.toNat := by
                    have hne : cn.toNat ≠ k.toNat := fun h => hc (BitVec.eq_of_toNat_eq h); omega
                  have hcn1 : (cn + 1#32).toNat = cn.toNat + 1 := by bv_omega
                  clear hc; c0_hstraight
                  refine LeanQbe.T.wp_join_group (ts := [i32, i32, i32, i32, i32])
                    (fun (c0', c1', c2', c3', c4', ()) mp => mp = mj ∧
                      ∃ cn_n < 5, cn.toNat = cn_n ∧
                        (c0', c1', c2', c3', c4') = match cn_n with
                          | 0 => (cl, c1, c2, c3, c4) | 1 => (c0, cl, c2, c3, c4)
                          | 2 => (c0, c1, cl, c3, c4) | 3 => (c0, c1, c2, cl, c4)
                          | _ => (c0, c1, c2, c3, cl))
                    (fun _ ⟨c0', c1', c2', c3', c4', ⟨⟩⟩ mp ⟨hm_p, cn_n, hcn5, hcn_eq, htup⟩ => by
                      subst mp; c0_hstraight
                      obtain ⟨hbd', hprev', hcurr', hc3_step, hc4_step⟩ := hck_tuple5_set_step_val
                        htup hcn5 (hcn_eq ▸ hcbd_j) hcl_lt'
                      refine hJ22 (c0', c1', c2', c3', c4', cn + 1#32, true, ()) mj
                        ⟨rfl, by omega, fun q hq => ?_,
                          by rw [hcn1, hcn_eq]; exact hbd',
                          fun h => by
                            have h2 : cn_n ≤ 2 := by rw [hcn1, hcn_eq] at h; omega
                            have h3 := hc3_j (by omega)
                            exact ⟨(hc3_step h2).1.trans h3.1, (hc3_step h2).2.trans h3.2⟩,
                          fun h => by
                            have h3 : cn_n ≤ 3 := by rw [hcn1, hcn_eq] at h; omega
                            exact (hc4_step h3).trans (hc4_j (by omega))⟩
                      by_cases hqj : q = j.toNat
                      · subst hqj; right; exact ⟨cn_n, by omega, by rw [hcurr', hcl_eq]⟩
                      · rcases hcov_j q (by omega) with hff | ⟨r, hr, hcl_r⟩
                        · exact Or.inl hff
                        · right; exact ⟨r, by omega,
                            hcl_r.trans (congrArg BitVec.toNat (hprev' r (by omega)).symm)⟩) ?_
                  intro Jp5 hJp5; c0_hstraight; c0_hsplit
                  · c0_hsteps!; exact hJp5 (cl, c1, c2, c3, c4, ()) mj
                      ⟨rfl, 0, by omega, congrArg BitVec.toNat hc, rfl⟩
                  · have hne0 : cn.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
                    clear hc; c0_hstraight
                    refine LeanQbe.T.wp_join_group (ts := [i32, i32, i32, i32])
                      (fun (c1', c2', c3', c4', ()) mp => mp = mj ∧
                        ∃ cn_n < 5, cn_n ≠ 0 ∧ cn.toNat = cn_n ∧
                          (c1', c2', c3', c4') = match cn_n with
                            | 1 => (cl, c2, c3, c4) | 2 => (c1, cl, c3, c4)
                            | 3 => (c1, c2, cl, c4) | _ => (c1, c2, c3, cl))
                      (fun _ ⟨c1', c2', c3', c4', ⟨⟩⟩ mp ⟨hm_p, cn_n, h5, h0, heq, ht⟩ => by
                        subst mp; c0_hsteps!
                        rcases cn_n with _ | _ | _ | _ | _ <;>
                          (try exact absurd rfl h0) <;> (try omega) <;>
                          exact hJp5 (c0, c1', c2', c3', c4', ()) mj
                            ⟨rfl, _, by omega, heq, by cases ht; rfl⟩) ?_
                    intro Jp4 hJp4; c0_hstraight; c0_hsplit
                    · c0_hsteps!; exact hJp4 (cl, c2, c3, c4, ()) mj
                        ⟨rfl, 1, by omega, by omega, congrArg BitVec.toNat hc, rfl⟩
                    · have hne1 : cn.toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
                      clear hc; c0_hstraight
                      refine LeanQbe.T.wp_join_group (ts := [i32, i32, i32])
                        (fun (c2', c3', c4', ()) mp => mp = mj ∧
                          ∃ cn_n < 5, cn_n ≠ 0 ∧ cn_n ≠ 1 ∧ cn.toNat = cn_n ∧
                            (c2', c3', c4') = match cn_n with
                              | 2 => (cl, c3, c4) | 3 => (c2, cl, c4) | _ => (c2, c3, cl))
                        (fun _ ⟨c2', c3', c4', ⟨⟩⟩ mp ⟨hm_p, cn_n, h5, h0, h1, heq, ht⟩ => by
                          subst mp; c0_hsteps!
                          rcases cn_n with _ | _ | _ | _ | _ <;>
                            (try exact absurd rfl h0) <;> (try exact absurd rfl h1) <;>
                            (try omega) <;>
                            exact hJp4 (c1, c2', c3', c4', ()) mj
                              ⟨rfl, _, by omega, h0, heq, by cases ht; rfl⟩) ?_
                      intro Jp3 hJp3; c0_hstraight; c0_hsplit
                      · c0_hsteps!; exact hJp3 (cl, c3, c4, ()) mj
                          ⟨rfl, 2, by omega, by omega, by omega, congrArg BitVec.toNat hc, rfl⟩
                      · have hne2 : cn.toNat ≠ 2 := fun h => hc (BitVec.eq_of_toNat_eq h)
                        clear hc; c0_hstraight
                        refine LeanQbe.T.wp_join_group (ts := [i32, i32])
                          (fun (c3', c4', ()) mp => mp = mj ∧
                            ∃ cn_n < 5, cn_n ≠ 0 ∧ cn_n ≠ 1 ∧ cn_n ≠ 2 ∧ cn.toNat = cn_n ∧
                              (c3', c4') = match cn_n with
                                | 3 => (cl, c4) | _ => (c3, cl))
                          (fun _ ⟨c3', c4', ⟨⟩⟩ mp ⟨hm_p, cn_n, h5, h0, h1, h2, heq, ht⟩ => by
                            subst mp; c0_hsteps!
                            rcases cn_n with _ | _ | _ | _ | _ <;>
                              (try exact absurd rfl h0) <;> (try exact absurd rfl h1) <;>
                              (try exact absurd rfl h2) <;> (try omega) <;>
                              exact hJp3 (c2, c3', c4', ()) mj
                                ⟨rfl, _, by omega, h0, h1, heq, by cases ht; rfl⟩) ?_
                        intro Jp2 hJp2; c0_hstraight; c0_hsplit
                        · c0_hsteps!; exact hJp2 (cl, c4, ()) mj
                            ⟨rfl, 3, by omega, by omega, by omega, by omega,
                              congrArg BitVec.toNat hc, rfl⟩
                        · have hne3 : cn.toNat ≠ 3 := fun h => hc (BitVec.eq_of_toNat_eq h)
                          c0_hsteps!; exact hJp2 (c3, cl, ()) mj
                            ⟨rfl, 4, by omega, by omega, by omega, by omega, by omega, rfl⟩
              · have hv_ff : s.core.vals[cl.toNat]?.getD 0#8 = 0xFF#8 := by
                  have hdom := hw.vals_domain cl.toNat hcl_lt'
                  have hneq0 : ¬ BitVec.signExtend 32 (s.core.vals[cl.toNat]'hcl_v) = 0#32 := by
                    intro heq; rw [hval_cl] at hc; exact hc heq
                  rw [List.getElem?_eq_getElem hcl_v, Option.getD_some] at hdom ⊢
                  exact hck_bv8_ne0_not_sext_sgt0_eqff hdom hnsgt hneq0
                clear hc; c0_hsteps!
                refine hJ22 (c0, c1, c2, c3, c4, cn, true, ()) mj
                  ⟨rfl, hcn_le, fun q hq => ?_, hcbd_j, hc3_j, hc4_j⟩
                by_cases hqj : q = j.toNat
                · subst hqj; left; rwa [← hcl_eq]
                · exact hcov_j q (by omega)
          · have hmod : (ht_off.toNat + slot.toNat) % 2 ^ 64 = (ht_off + slot).toNat := by
              rw [hidx_eq]; exact Nat.mod_eq_of_lt (by omega)
            have hcr_at : s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) % 2 ^ 64]'(by
                rw [hmod]; exact hidx_arr) = cr :=
              list_getElem_congr hmod _ hidx_arr
            have hb1_idx : ((s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) % 2 ^ 64]'(by
                rw [hmod]; exact hidx_arr)).toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 =
                (cr.setWidth 64 + 2#64).toNat := by
              rw [hcr_at]; dsimp only [cr]; simp only [BitVec.toNat_add, bv_zext32_toNat]
              rw [show BitVec.toNat (2 : BitVec 64) = 2 from rfl,
                show BitVec.toNat (2#64 : BitVec 64) = 2 from rfl]
            have hb1_arr' : (s.scratch.scratch_buf[(ht_off.toNat + slot.toNat) % 2 ^ 64].toNat +
                BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 < s.core.arena.length := by
              rw [hb1_idx]; exact hcr2_arr
            have hb1_eq := list_getElem_congr hb1_idx hb1_arr' hcr2_arr
            rw [hb1_eq] at hc
            have hcj : ¬ j.toNat < csz.toNat := hc
            have hj_eq : j.toNat = csz.toNat := by omega
            c0_hsteps_nogrp
            exact hBc (c0, c1, c2, c3, c4, cn, true, j, ()) mj ⟨rfl, fun _ hcn_k =>
              ⟨by simpa [hj_eq, congrArg BitVec.toNat hcn_k] using hcov_j,
               by simpa [congrArg BitVec.toNat hcn_k] using hcbd_j,
               fun hk3' => hc3_j (by omega), fun hk4' => hc4_j (by omega)⟩⟩
        · intro _ Lc _ hLc; c0_hsteps!
          exact hLc csz.toNat (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32,
            0xFFFFFFFF#32, 0#32, 0#32, ()) mj
            ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h,
              fun _ h => by simp at h, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
      · c0_hsteps!; exact hJn (sw_a, ()) mj rfl
    · exact absurd hc (by decide)
  · intro _ Lp _ hLp; c0_hsteps!
    exact hLp _ (sw0, slot0, ()) mj ⟨rfl, rfl, hslot0⟩

private theorem hck_watch_scan_wp {Γ : Env} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {lm : List (BitVec 8)} {R : Mem 64 → Prop} {k i : BitVec 32}
    {res : Bool} {mj : Mem 64} {J3 : Cont [.bool]}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    (hlen : FullState.LengthsOk c s) (hw : FullWitnessInv c F0 F_cur s.core)
    (hcl0 : s.core.cur_level = 0)
    (hi_lt : i.toNat < k.toNat) (hk_cv : k.toNat ≤ s.core.cur_vars)
    (hlml : lm.length = 2 * c.max_vars)
    (htmp_lt : ∀ j < k.toNat, (s.core.tmp[j]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (htmp_mem : ∀ j < k.toNat, (s.core.tmp[j]?.getD 0#32).toNat ∈ hckUnass s.core.tmp k.toNat)
    (hagree : ∀ q, q ∉ hckUnass s.core.tmp k.toNat → lm[q]? = s.core.lit_mark[q]?)
    (hmk : FullLitMarksClear c s)
    (hres : res = true →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat)))
    (hmj : (FullMem c { s with core := { s.core with lit_mark := lm } } ⋆ R) mj)
    (hJ3 : ∀ res' m', m' = mj ∧
      (res' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat))) →
      wp Γ Q X (.jump J3 (.var res', ())) m') :
    wp Γ Q X (hck_watchScanExpr (V := Val) (L := Cont) i res
      (BitVec.ofNat 64 s.core.cur_vars <<< 1#64)
      c.pTmp c.pLitMark c.pWvec c.pWstk c.pVals J3) mj := by
  have hcv_le := hlen.core_ok.cur_vars_le; have htmpl := hlen.core_ok.tmp_len_arr
  have hwvl := hlen.core_ok.wvec_len; have hwsl := hlen.core_ok.wstk_len_arr
  have hvalsl := hlen.core_ok.vals_len; have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hi_tmp : (i.setWidth 64).toNat < s.core.tmp.length := by rw [bv_zext32_toNat]; omega
  let sl := s.core.tmp[(i.setWidth 64).toNat]'hi_tmp
  have hsl_eq : sl = s.core.tmp[i.toNat]?.getD 0#32 := by
    dsimp only [sl]
    rw [list_getElem_congr (bv_zext32_toNat i) hi_tmp (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hsl_lt : sl.toNat < 2 * s.core.cur_vars := by rw [hsl_eq]; exact htmp_lt i.toNat hi_lt
  have hsl_in : sl.toNat ∈ hckUnass s.core.tmp k.toNat := by
    rw [hsl_eq]; exact htmp_mem i.toNat hi_lt
  obtain ⟨hsw0_n', hsw1_n'⟩ := hck_bv32_shl1_lt (x := sl) (by omega)
  have hsw0_n : (sl.setWidth 64 <<< 1#64).toNat = 2 * sl.toNat := by simpa using hsw0_n'
  have hsw1_n : (sl.setWidth 64 <<< 1#64 + 1#64).toNat = 2 * sl.toNat + 1 := by simpa using hsw1_n'
  have hsw0_lt : (sl.setWidth 64 <<< 1#64).toNat < s.core.wvec.length := by omega
  have hsw1_lt : (sl.setWidth 64 <<< 1#64 + 1#64).toNat < s.core.wvec.length := by omega
  have hwbd : fullWatchOffCore s.core sl.toNat + fullWatchSizeCore s.core sl.toNat ≤ c.wcap := by
    have hw_le := hlen.core_ok.wlen_le; have hwt := hw.watches
    unfold ModeWatchesInv at hwt; split at hwt
    · exact Nat.le_trans (hwt.layout.bounds sl.toNat hsl_lt) hw_le
    · exact Nat.le_trans (hwt.layout.bounds sl.toNat hsl_lt) hw_le
  have hslice0 : if s.core.dense_mode = 0#64 then
        WatchSliceOk F_cur s.core sl.toNat (fullWatchOffCore s.core sl.toNat)
          (fullWatchSizeCore s.core sl.toNat)
      else DenseWatchSliceOk F_cur s.core sl.toNat (fullWatchOffCore s.core sl.toNat)
          (fullWatchSizeCore s.core sl.toNat) := by
    have hwt := hw.watches; unfold ModeWatchesInv at hwt; split at hwt
    · simpa [*] using hwt.slices sl.toNat hsl_lt
    · simpa [*] using hwt.slices sl.toNat hsl_lt
  let off := (s.core.wvec[(sl.setWidth 64 <<< 1#64).toNat]'hsw0_lt).setWidth 64
  let wsz := (s.core.wvec[(sl.setWidth 64 <<< 1#64 + 1#64).toNat]'hsw1_lt).setWidth 64
  have hoff_eq : off.toNat = fullWatchOffCore s.core sl.toNat := by
    dsimp only [off]; unfold fullWatchOffCore
    rw [bv_zext32_toNat, list_getElem_congr hsw0_n hsw0_lt (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hwsz_eq : wsz.toNat = fullWatchSizeCore s.core sl.toNat := by
    dsimp only [wsz]; unfold fullWatchSizeCore
    rw [bv_zext32_toNat, list_getElem_congr hsw1_n hsw1_lt (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hwcap := c.hwcap; unfold dimacsBound at hwcap
  have hend_eq : (off + wsz).toNat = off.toNat + wsz.toNat := by
    rw [BitVec.toNat_add, hoff_eq, hwsz_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hcur2 : (BitVec.ofNat 64 s.core.cur_vars <<< 1#64).toNat = 2 * s.core.cur_vars :=
    hck_nat_shl1_lt (by omega)
  have hsum_lt : (s.core.wvec[(sl.setWidth 64 <<< 1#64).toNat]'hsw0_lt).toNat +
      (s.core.wvec[(sl.setWidth 64 <<< 1#64 + 1#64).toNat]'hsw1_lt).toNat < 2 ^ 64 := by
    rw [list_getElem_congr hsw0_n hsw0_lt (by omega), list_getElem_congr hsw1_n hsw1_lt (by omega)]
    unfold fullWatchOffCore fullWatchSizeCore at hwbd
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some] at hwbd
    omega
  unfold hck_watchScanExpr
  dsimp only [hckL1, hckL2, hckCmp32, hckCmp64, hckLd32Idx, hckLd32, hckLd32Off,
    hckLdWvec, hckLd8, hckSgn0, hckLmNe0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  c0_hsteps_nogrp
  refine LeanQbe.T.wp_loop_break_group (brkTs := [.bool, i64]) (lpTs := [i64])
    (fun (res', _, ()) mb => mb = mj ∧
      (res' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat))))
    (fun rem (p, ()) mp => mp = mj ∧ off.toNat ≤ p.toNat ∧ p.toNat ≤ (off + wsz).toNat ∧
      p.toNat + rem = (off + wsz).toNat ∧
      (if s.core.dense_mode = 0#64 then WatchSliceOk F_cur s.core sl.toNat p.toNat rem
       else DenseWatchSliceOk F_cur s.core sl.toNat p.toNat rem)) ?_ ?_ ?_
  · rintro _ ⟨res', _, ⟨⟩⟩ mb ⟨rfl, hrb⟩; c0_hsteps!; exact hJ3 res' _ ⟨rfl, hrb⟩
  · rintro Bp Lp rem ⟨p, ⟨⟩⟩ mp hBp hLp ⟨hmp, hp_lo, hp_hi, hrm_eq, hslice⟩
    subst mp
    c0_hstraight!; c0_hsplit
    · have hp_lt : p.toNat < (off + wsz).toNat := by
        have h1 := hc
        have hsl_w0 : s.core.wvec[(2 * sl.toNat)].toNat ≤ c.wcap := by
          unfold fullWatchOffCore at hwbd
          rw [List.getElem?_eq_getElem (by rw [← hsw0_n]; exact hsw0_lt), Option.getD_some] at hwbd
          omega
        have hsl_w1 : s.core.wvec[(2 * sl.toNat + 1)].toNat ≤ c.wcap := by
          unfold fullWatchSizeCore at hwbd
          rw [List.getElem?_eq_getElem (by rw [← hsw1_n]; exact hsw1_lt), Option.getD_some] at hwbd
          omega
        have hsum_sl : s.core.wvec[2 * sl.toNat].toNat + s.core.wvec[2 * sl.toNat + 1].toNat <
            2 ^ 64 := by omega
        have h2sl : 2 * sl.toNat + 1 < 2 ^ 64 := by omega
        change p.toNat < (s.core.wvec[2 * sl.toNat % 2 ^ 64].toNat +
          s.core.wvec[(2 * sl.toNat + 1) % 2 ^ 64].toNat) % 2 ^ 64 at h1
        simp only [Nat.mod_eq_of_lt (by omega : 2 * sl.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt h2sl, Nat.mod_eq_of_lt hsum_sl] at h1
        rw [hend_eq, hoff_eq, hwsz_eq]; unfold fullWatchOffCore fullWatchSizeCore
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some, Option.getD_some]
        exact h1
      have hrem_pos : 0 < rem := by omega
      obtain ⟨w0, hw0_get, hpop⟩ := slice_pop_step hslice hrem_pos
      have hp_w : p.toNat < s.core.wstk.length := by omega
      have hw0_eq : s.core.wstk[p.toNat]'hp_w = w0 := by
        rw [List.getElem?_eq_getElem hp_w] at hw0_get; exact Option.some.inj hw0_get
      have hp1 : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
      clear hc; c0_hsteps_nogrp
      refine LeanQbe.T.wp_join_group (ts := [.bool, i64])
        (fun (_, p_nx, ()) mn => mn = mj ∧ p.toNat < p_nx.toNat ∧ p_nx.toNat ≤ (off + wsz).toNat ∧
          ∃ rm', p_nx.toNat + rm' = (off + wsz).toNat ∧
            (if s.core.dense_mode = 0#64 then WatchSliceOk F_cur s.core sl.toNat p_nx.toNat rm'
             else DenseWatchSliceOk F_cur s.core sl.toNat p_nx.toNat rm'))
        (fun _ ⟨_, p_nx, ⟨⟩⟩ mn ⟨hm_eq, hpg, hpl, rm', hrm', hsn⟩ => by
          rw [hm_eq]; c0_hsteps!
          exact hLp rm' (p_nx, ()) mj (by omega) ⟨rfl, by omega, hpl, hrm', hsn⟩) ?_
      intro Jp hJp; c0_hsplit
      · rcases hpop with ⟨hf_ne, hent_bin, hrest⟩ | ⟨hf0, _⟩
        · let other := s.core.wstk[p.toNat]'hp_w &&& 0x7FFFFFFF#32
          clear hc; c0_hsteps_nogrp
          refine LeanQbe.T.wp_join_group (ts := [.bool]) (fun (_, ()) mn => mn = mj)
            (fun _ ⟨_, ⟨⟩⟩ mn hm_eq => by
              rw [hm_eq]; c0_hsteps!; exact hJp (_, p + 1#64, ()) mj ⟨rfl, by omega, by omega,
                rem - 1, by omega, by rwa [hp1]⟩) ?_
          intro Jc hJc; c0_hsplit
          · have hoth_lt : other.toNat < 2 * s.core.cur_vars := by
              have h1 : other.toNat < (BitVec.ofNat 64 s.core.cur_vars <<< 1#64).toNat := hc
              rw [hcur2] at h1; exact h1
            have hoth_lm : (other.setWidth 64).toNat < lm.length := by
              rw [bv_zext32_toNat]; omega
            have hoth_v : (other.setWidth 64).toNat < s.core.vals.length := by
              rw [bv_zext32_toNat]; omega
            have hdom_o : s.core.vals[other.toNat]'(by omega) = 0#8 ∨
                s.core.vals[other.toNat]'(by omega) = 1#8 ∨
                s.core.vals[other.toNat]'(by omega) = 0xFF#8 := by
              have := hw.vals_domain other.toNat hoth_lt
              rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
            clear hc; c0_hsplit
            · have hv_ff : s.core.vals[other.toNat]?.getD 0#8 = 0xFF#8 := by
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                exact hck_bv8_eqff_of_sext_slt0 hdom_o hc
              c0_hsteps_nogrp; refine hBp (true, p + 1#64, ()) mj ⟨rfl, fun _ => ?_⟩
              exact bin_subsumes_unass hw hcl0 hoth_lt
                (by dsimp only [other]; rw [hw0_eq]; exact hent_bin) hsl_in (Or.inl hv_ff)
            · clear hc; c0_hsplit
              · clear hc; c0_hsplit
                · have hoth_in : other.toNat ∈ hckUnass s.core.tmp k.toNat := by
                    refine hck_unass_mem_of_litMark_ne0 hcv_le hmk.2 hagree hoth_lt ?_
                    intro h0; revert hc
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
                    have heq : lm[(other.setWidth 64).toNat]'hoth_lm = 0#8 := by
                      rw [list_getElem_congr (bv_zext32_toNat other) hoth_lm (by omega), h0]
                    change ¬ (BitVec.setWidth 32 (lm[(other.setWidth 64).toNat]'hoth_lm) ≠ 0#32)
                    rw [heq]; decide
                  c0_hsteps_nogrp; refine hBp (true, p + 1#64, ()) mj ⟨rfl, fun _ => ?_⟩
                  exact bin_subsumes_unass hw hcl0 hoth_lt
                    (by dsimp only [other]; rw [hw0_eq]; exact hent_bin) hsl_in (Or.inr hoth_in)
                · c0_hsteps!; exact hJc (res, ()) mj rfl
              · c0_hsteps!; exact hJc (res, ()) mj rfl
          · c0_hsteps!; exact hJc (res, ()) mj rfl
        · exfalso; apply hc; rw [hw0_eq]; exact hf0
      · rcases hpop with ⟨hf_ne, _⟩ | ⟨_, hrem2, _, _, _, hrest⟩
        · exfalso; exact hf_ne (by simpa [hw0_eq] using hc)
        · c0_hsplit
          · exfalso
            have hge : (off + wsz).toNat ≤ (p + 1#64).toNat := by
              have h1 := hc
              have hsl_w0 : s.core.wvec[(2 * sl.toNat)].toNat ≤ c.wcap := by
                unfold fullWatchOffCore at hwbd
                rw [List.getElem?_eq_getElem (by rw [← hsw0_n]; exact hsw0_lt),
                  Option.getD_some] at hwbd
                omega
              have hsl_w1 : s.core.wvec[(2 * sl.toNat + 1)].toNat ≤ c.wcap := by
                unfold fullWatchSizeCore at hwbd
                rw [List.getElem?_eq_getElem (by rw [← hsw1_n]; exact hsw1_lt),
                  Option.getD_some] at hwbd
                omega
              have hsum_sl : s.core.wvec[2 * sl.toNat].toNat +
                  s.core.wvec[2 * sl.toNat + 1].toNat < 2 ^ 64 := by omega
              have h2sl : 2 * sl.toNat + 1 < 2 ^ 64 := by omega
              change (s.core.wvec[2 * sl.toNat % 2 ^ 64].toNat +
                s.core.wvec[(2 * sl.toNat + 1) % 2 ^ 64].toNat) % 2 ^ 64 ≤
                (p.toNat + 1) % 2 ^ 64 at h1
              simp only [Nat.mod_eq_of_lt (by omega : 2 * sl.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt h2sl, Nat.mod_eq_of_lt hsum_sl] at h1
              rw [hend_eq, hoff_eq, hwsz_eq]; unfold fullWatchOffCore fullWatchSizeCore
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
                Option.getD_some, Option.getD_some, BitVec.toNat_add,
                show (1#64 : BitVec 64).toNat = 1 from rfl]
              exact h1
            omega
          · have hp11 : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by bv_omega
            c0_hsteps_nogrp; exact hJp (res, p + 1#64 + 1#64, ()) mj
              ⟨rfl, by omega, by omega, rem - 2, by omega, by rwa [hp11]⟩
    · c0_hsteps!; exact hBp (res, p, ()) mj ⟨rfl, hres⟩
  · intro _ Lp _ hLp; c0_hsteps!
    exact hLp wsz.toNat (off, ()) mj ⟨rfl, Nat.le_refl _, by omega, by omega,
      by rwa [hoff_eq, hwsz_eq]⟩

/-- Canonical `Func.wp` proof for `kissat_congruence_has_clause_k`. -/
theorem kissat_congruence_has_clause_k_wp (Γ : Env) :
    ∀ args m Q X, Spec.fullCongHasClauseKSpec args m Q X →
      Func.wp Γ kissat_congruence_has_clause_k_body args m Q X := by
  rintro ⟨h, k, ht_off, ht_sz, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hmk, hnd, hcl0, hk3, hk5, hkcv, hht, htmp_lt, _htmp_inj,
      hm0, hQ⟩
  have hmx := c.hmaxv; have hwc := c.hwcap; have hsc := c.hscr; unfold dimacsBound at hmx hwc hsc
  have hcv_le := hlen.core_ok.cur_vars_le; have htmpl := hlen.core_ok.tmp_len_arr
  have hwvl := hlen.core_ok.wvec_len; have hlml := hlen.core_ok.lit_mark_len
  have hscrl := hlen.scratch_ok.scratch_buf_len
  have htmp_mem : ∀ j < k.toNat,
      (s.core.tmp[j]?.getD 0#32).toNat ∈ hckUnass s.core.tmp k.toNat := fun j hj => by
    unfold hckUnass; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  unfold Func.wp kissat_congruence_has_clause_k_body
  c0_hsplit; · exfalso; change k.toNat < 3 at hc; omega
  clear hc; c0_hsplit; · exfalso; change 5 < k.toNat at hc; omega
  clear hc; c0_hsplit
  · exfalso; have : s.core.cur_vars % 2 ^ 64 = s.core.cur_vars := Nat.mod_eq_of_lt (by omega); omega
  clear hc
  have h0_lt : (BitVec.signExtend 64 0#32).toNat < s.core.tmp.length := by
    have : (BitVec.signExtend 64 0#32).toNat = 0 := by decide
    omega
  have hl0_lt : (s.core.tmp[(BitVec.signExtend 64 0#32).toNat]'h0_lt).toNat <
      2 * s.core.cur_vars := by
    have hz : (BitVec.signExtend 64 0#32).toNat = 0 := by decide
    have h1 := htmp_lt 0 (by omega)
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    rwa [list_getElem_congr hz h0_lt (by omega)]
  have hwvec0_lt :
      ((s.core.tmp[(BitVec.signExtend 64 0#32).toNat]'h0_lt).setWidth 64 <<< 1#64 + 1#64).toNat <
        s.core.wvec.length := by
    rw [show (1#64 : BitVec 64) = (1 : BitVec 64) from rfl,
      (hck_bv32_shl1_lt (by omega)).2]; omega
  c0_hsteps_nogrp
  refine LeanQbe.T.wp_loop_inv (ts := [i32, i32, i32])
    (fun (max_i, _max_d, i, ()) mi => i.toNat ≤ k.toNat ∧ ∃ lm' : List (BitVec 8),
      lm'.length = 2 * c.max_vars ∧
      (∀ q, (∀ j < i.toNat, q ≠ (s.core.tmp[j]?.getD 0#32).toNat) → lm'[q]? = s.core.lit_mark[q]?) ∧
      (FullMem c { s with core := { s.core with lit_mark := lm' } } ⋆ R) mi)
    (fun (_, _, i, ()) _ => k.toNat - i.toNat)
    (fun Jl hJl => by
      c0_hsteps!; exact hJl (0#32, _, 0#32, ()) m0 ⟨Nat.zero_le _, s.core.lit_mark, hlml,
        fun _ _ => rfl, hm0⟩)
    (fun Jl (max_i, max_d, i, ()) mi ⟨hi_le, lm', hlml', hagree, hmi⟩ ihl => ?_)
  c0_hsplit
  · have hi_lt : i.toNat < k.toNat := hc
    have hi_tmp : (i.setWidth 64).toNat < s.core.tmp.length := by rw [bv_zext32_toNat]; omega
    let li := s.core.tmp[(i.setWidth 64).toNat]'hi_tmp
    have hli_eq : li = s.core.tmp[i.toNat]?.getD 0#32 := by
      dsimp only [li]
      rw [list_getElem_congr (bv_zext32_toNat i) hi_tmp (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hli_lt : li.toNat < 2 * s.core.cur_vars := by rw [hli_eq]; exact htmp_lt i.toNat hi_lt
    have hli_lm : (li.setWidth 64).toNat < lm'.length := by rw [bv_zext32_toNat]; omega
    have hwvec_li : (li.setWidth 64 <<< 1#64 + 1#64).toNat < s.core.wvec.length := by
      rw [show (1#64 : BitVec 64) = (1 : BitVec 64) from rfl,
        (hck_bv32_shl1_lt (by omega)).2]; omega
    have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
    have hagree'' := hck_lm_mark_agree_step (val := BitVec.setWidth 8 (i + 1#32)) hagree hli_eq
    clear hc; cong_split
    · c0_hsteps!
      refine ihl (i, _, i + 1#32, ()) m (by dsimp only; omega)
        ⟨by omega, lm'.set li.toNat (BitVec.setWidth 8 (i + 1#32)), by simp [hlml'],
          by rw [hi1]; exact hagree'', ?_⟩
      rwa [bv_zext32_toNat] at hm
    · c0_hsteps!
      refine ihl (max_i, max_d, i + 1#32, ()) m (by dsimp only; omega)
        ⟨by omega, lm'.set li.toNat (BitVec.setWidth 8 (i + 1#32)), by simp [hlml'],
          by rw [hi1]; exact hagree'', ?_⟩
      rwa [bv_zext32_toNat] at hm
  · have hi_ge : ¬ i.toNat < k.toNat := hc
    have hi_eq : i.toNat = k.toNat := by omega
    have hagree_unass : ∀ q, q ∉ hckUnass s.core.tmp k.toNat →
        lm'[q]? = s.core.lit_mark[q]? := fun q hq => by
      refine hagree q fun j hj => ?_
      intro hqj; apply hq; rw [hqj]; exact htmp_mem j (by omega)
    clear hc; c0_hsteps_nogrp
    refine LeanQbe.T.wp_loop_inv (ts := [i32, .bool])
      (fun (ii, res, ()) m1 => m1 = mi ∧ ii.toNat ≤ k.toNat ∧
        (res = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat))))
      (fun (ii, _, ()) _ => k.toNat - ii.toNat) ?_
      (fun J1 (ii, res, ()) m1 ⟨hm1, hii_le, hres⟩ ih1 => ?_)
    · intro J1 hJ1; c0_hsteps!; exact hJ1 (0#32, false, ()) mi
        ⟨rfl, Nat.zero_le _, fun hf => by cases hf⟩
    rw [hm1]
    c0_hsteps_nogrp
    refine LeanQbe.T.wp_join_group (ts := []) (fun () m2 => m2 = mi ∧
      (res = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat))))
      ?_ ?_
    · rintro _ ⟨⟩ m2 ⟨hm2, hres2⟩
      subst m2
      c0_hsteps_nogrp
      refine LeanQbe.T.wp_loop_inv (ts := [i32])
        (fun (j, ()) mj => j.toNat ≤ k.toNat ∧ ∃ lmc : List (BitVec 8),
          lmc.length = 2 * c.max_vars ∧
          (∀ q, (∀ r, j.toNat ≤ r → r < k.toNat → q ≠ (s.core.tmp[r]?.getD 0#32).toNat) →
            lmc[q]? = s.core.lit_mark[q]?) ∧
          (FullMem c { s with core := { s.core with lit_mark := lmc } } ⋆ R) mj)
        (fun (j, ()) _ => k.toNat - j.toNat)
        (fun Jc hJc => by
          c0_hsteps_nogrp; exact hJc (0#32, ()) mi ⟨Nat.zero_le _, lm', hlml',
            fun q hq => hagree_unass q fun hm => by
              unfold hckUnass at hm; obtain ⟨r, hr, hqr⟩ := List.mem_map.mp hm
              rw [List.mem_range] at hr; exact hq r (Nat.zero_le _) hr hqr.symm, hmi⟩)
        (fun Jc (j, ()) mj ⟨hj_le, lmc, hlmcl, hagr_j, hmj⟩ ihc => ?_)
      c0_hsplit
      · have hj_lt : j.toNat < k.toNat := hc
        have hj_tmp : (j.setWidth 64).toNat < s.core.tmp.length := by rw [bv_zext32_toNat]; omega
        let lj := s.core.tmp[(j.setWidth 64).toNat]'hj_tmp
        have hlj_eq : lj = s.core.tmp[j.toNat]?.getD 0#32 := by
          dsimp only [lj]
          rw [list_getElem_congr (bv_zext32_toNat j) hj_tmp (by omega),
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hlj_lt : lj.toNat < 2 * s.core.cur_vars := by rw [hlj_eq]; exact htmp_lt j.toNat hj_lt
        have hlj_lm : (lj.setWidth 64).toNat < lmc.length := by rw [bv_zext32_toNat]; omega
        have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
        have hagr' := hck_lm_clear_agree_step hlmcl hlml hmk.2 hagr_j hlj_eq (by omega)
        c0_hsteps_nogrp
        refine ihc (j + 1#32, ()) m (by dsimp only; omega)
          ⟨by omega, lmc.set lj.toNat 0#8, by simp [hlmcl], by rw [hj1]; exact hagr', ?_⟩
        rwa [bv_zext32_toNat] at hm
      · have hj_eq : j.toNat = k.toNat := by omega
        have hlm_eq : lmc = s.core.lit_mark := by
          apply List.ext_getElem (by omega); intro q hq1 hq2
          rw [← Option.some_inj, ← List.getElem?_eq_getElem hq1, ← List.getElem?_eq_getElem hq2]
          exact hagr_j q fun r hr1 hr2 => by omega
        have hmj' : (FullMem c s ⋆ R) mj := by rwa [hlm_eq] at hmj
        have htmp_0k : (0#64 : BitVec 64).toNat < s.core.tmp.length := by
          change 0 < _; omega
        have htmp_1k : (1#64 : BitVec 64).toNat < s.core.tmp.length := by
          change 1 < _; omega
        have htmp_2k : (2#64 : BitVec 64).toNat < s.core.tmp.length := by
          change 2 < _; omega
        c0_hstraight!
        by_cases hres_t : res = true
        · subst hres_t; dsimp only
          refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl (fun _ => ?_) (fun hc => by cases hc)
          c0_hsteps!; exact hQ true s mj hlen rfl rfl hmk (fun _ => hres2 rfl) hmj'
        · have hres_f : res = false := Bool.eq_false_iff.mpr hres_t
          subst hres_f; dsimp only
          refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl (fun hc => by cases hc) (fun _ => ?_)
          c0_hsplit
          · c0_hsteps!; exact hQ false s mj hlen rfl rfl hmk (fun hf => by cases hf) hmj'
          · have hht64 : 64 ≤ ht_sz.toNat := by bv_omega
            obtain ⟨hht_bd, hpow, he, hht_refs⟩ := hht hht64
            have htmp0 : (BitVec.signExtend 64 0#32).toNat < s.core.tmp.length := by
              have : (BitVec.signExtend 64 0#32).toNat = 0 := by decide
              omega
            have htmp1 : (BitVec.signExtend 64 1#32).toNat < s.core.tmp.length := by
              have : (BitVec.signExtend 64 1#32).toNat = 1 := by decide
              omega
            have htmp2 : (BitVec.signExtend 64 2#32).toNat < s.core.tmp.length := by
              have : (BitVec.signExtend 64 2#32).toNat = 2 := by decide
              omega
            clear hc; c0_hsteps_nogrp
            refine LeanQbe.T.wp_join_group (ts := [i32])
              (fun (s3_0, ()) m3 => m3 = mj ∧
                (s3_0 = 0xFFFFFFFF#32 ∨ s3_0.toNat ∈ hckUnass s.core.tmp k.toNat) ∧
                (k.toNat = 3 → s3_0 = 0xFFFFFFFF#32)) ?_ ?_
            · rintro _ ⟨s3_0, ⟨⟩⟩ m3 ⟨hm3, hs3_mem, _⟩
              subst m3
              c0_hsteps_nogrp
              refine LeanQbe.T.wp_join_group (ts := [i32])
                (fun (s4_0, ()) m4 => m4 = mj ∧
                  (s4_0 = 0xFFFFFFFF#32 ∨ s4_0.toNat ∈ hckUnass s.core.tmp k.toNat) ∧
                  (k.toNat ≤ 4 → s4_0 = 0xFFFFFFFF#32)) ?_ ?_
              · rintro _ ⟨s4_0, ⟨⟩⟩ m4 ⟨hm4, hs4_mem, _⟩
                subst m4
                let s0_0 := s.core.tmp[(BitVec.signExtend 64 0#32).toNat]'htmp0
                let s1_0 := s.core.tmp[(BitVec.signExtend 64 1#32).toNat]'htmp1
                let s2_0 := s.core.tmp[(BitVec.signExtend 64 2#32).toNat]'htmp2
                hck_cas9_tail_keep sw9 s0_0 s1_0 s2_0 s3_0 s4_0 sg0 si1 si2 sh3 se4 hcas_s mj {
                  have hs_mem : ∀ z, (z = sg0 ∨ z = si1 ∨ z = si2 ∨ z = sh3 ∨ z = se4) →
                      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass s.core.tmp k.toNat := by
                    intro z hz
                    rcases hcas_s z hz with rfl | rfl | rfl | rfl | rfl
                    · right; dsimp only [s0_0]
                      rw [list_getElem_congr (j := 0) (by decide) htmp0 (by omega)]
                      have h := htmp_mem 0 (by omega)
                      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
                    · right; dsimp only [s1_0]
                      rw [list_getElem_congr (j := 1) (by decide) htmp1 (by omega)]
                      have h := htmp_mem 1 (by omega)
                      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
                    · right; dsimp only [s2_0]
                      rw [list_getElem_congr (j := 2) (by decide) htmp2 (by omega)]
                      have h := htmp_mem 2 (by omega)
                      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
                    · exact hs3_mem
                    · exact hs4_mem
                  c0_hsteps_nogrp
                  refine LeanQbe.T.wp_join_group (ts := [i64]) (fun (_hv1, ()) m10 => m10 = mj)
                    ?_ ?_
                  · rintro _ ⟨hv1, ⟨⟩⟩ m10 hm10
                    subst m10
                    c0_hsteps_nogrp
                    refine LeanQbe.T.wp_join_group (ts := [i64]) (fun (hv2, ()) m11 => m11 = mj)
                      ?_ ?_
                    · rintro _ ⟨hv2, ⟨⟩⟩ m11 hm11
                      subst m11
                      c0_hsteps_nogrp
                      have hpow_k := hpow
                      obtain ⟨p_ht, _, hp_ht⟩ := hpow
                      have hht_mask : (ht_sz - 1#64).toNat = 2 ^ p_ht - 1 := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                          rw [hp_ht]; exact Nat.two_pow_pos p_ht))]
                        change ht_sz.toNat - 1 = _; omega
                      have hslot0_lt : ((hv2 ^^^ (hv2 >>> 16#64)) &&& (ht_sz - 1#64)).toNat <
                          ht_sz.toNat := by
                        rw [BitVec.toNat_and, hht_mask, Nat.and_two_pow_sub_one_eq_mod, hp_ht]
                        exact Nat.mod_lt _ (Nat.two_pow_pos p_ht)
                      have hsh16 : ∀ x : BitVec 64, x >>> (16#64 : BitVec 64) = x >>> (16 : Nat) :=
                        fun _ => rfl
                      have hprobe := hck_ht_probe_loop_wp (Γ := Γ) (Q := Q) (X := X) (sw0 := sw9)
                        hlen hw hmk hcl0 hk3 hk5 (by omega) hht_bd hpow_k he
                        hht_refs htmp_lt hs_mem hslot0_lt hmj'
                        (fun res m hres_t hm_f => hQ res s m hlen rfl rfl hmk hres_t hm_f)
                      have hprobe' : wp Γ Q X (hck_htProbeLoopExpr (V := Val) (L := Cont)
                          ht_off ht_sz k se4 sg0 sh3 si1 si2 sw9
                          ((hv2 ^^^ (hv2 >>> (16 : Nat))) &&& (ht_sz - 1))
                          c.pArena c.pVals c.pScratchBuf) mj := by
                        rw [← hsh16, show (1 : BitVec 64) = 1#64 from rfl]
                        exact hprobe
                      dsimp only [hck_htProbeLoopExpr, hckL1, hckL2, hckCmp32, hckCmp64,
                        hckLd32Idx, hckLd32, hckLd32Off, hckLd8, hckSgn0, hckCasSortHead,
                        hckCasHead, hckHtPushLit] at hprobe'
                      exact hprobe'
                    · intro J5 hJ5; c0_hsplit <;> · c0_hsteps!; exact hJ5 (_, ()) mj rfl
                  · intro J4 hJ4; c0_hsplit <;> · c0_hsteps!; exact hJ4 (_, ()) mj rfl}
              · intro J4 hJ4; c0_hsplit
                · have hc5 : 5 ≤ k.toNat := by
                    simpa only [show (5 : BitVec 32).toNat = 5 from rfl] using hc
                  have h5 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4)).toNat <
                      s.core.tmp.length := by
                    change 4 < _; omega
                  have hk5_eq : k.toNat = 5 := by omega
                  c0_hsteps_nogrp; refine hJ4 (_, ()) mj ⟨rfl, Or.inr ?_, fun h => by omega⟩
                  have hz : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4)).toNat = 4 := rfl
                  rw [list_getElem_congr hz h5 (by omega)]
                  have htm := htmp_mem 4 (by omega)
                  have h4l : 4 < s.core.tmp.length := by omega
                  rwa [List.getElem?_eq_getElem h4l, Option.getD_some] at htm
                · c0_hsteps!; exact hJ4 (0xFFFFFFFF#32, ()) mj ⟨rfl, Or.inl rfl, fun _ => rfl⟩
            · intro J3 hJ3; c0_hsplit
              · have hc4 : 4 ≤ k.toNat := by
                  simpa only [show (4 : BitVec 32).toNat = 4 from rfl] using hc
                have h4 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 3)).toNat <
                    s.core.tmp.length := by
                  change 3 < _; omega
                have hk4_ge : 4 ≤ k.toNat := hc4
                c0_hsteps_nogrp; refine hJ3 (_, ()) mj ⟨rfl, Or.inr ?_, fun h => by omega⟩
                have hz : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 3)).toNat = 3 := rfl
                rw [list_getElem_congr hz h4 (by omega)]
                have htm := htmp_mem 3 (by omega)
                have h3l : 3 < s.core.tmp.length := by omega
                rwa [List.getElem?_eq_getElem h3l, Option.getD_some] at htm
              · c0_hsteps!; exact hJ3 (0xFFFFFFFF#32, ()) mj ⟨rfl, Or.inl rfl, fun _ => rfl⟩
    · intro J2 hJ2; c0_hsplit
      · have hii_lt : ii.toNat < k.toNat := hc
        have hii1 : (ii + 1#32).toNat = ii.toNat + 1 := by bv_omega
        clear hc; c0_hsplit
        · c0_hsteps!; exact hJ2 () mi ⟨rfl, hres⟩
        · clear hc; c0_hsteps_nogrp
          refine LeanQbe.T.wp_join_group (ts := [.bool])
            (fun (res', ()) mn => mn = mi ∧
              (res' = true →
                (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass s.core.tmp k.toNat))))
            (fun _ ⟨res', ⟨⟩⟩ mn ⟨hm_eq, hres'⟩ => by
              rw [hm_eq]; c0_hsteps!; exact ih1 (ii + 1#32, res', ()) mi (by dsimp only; omega)
                ⟨rfl, by omega, hres'⟩) ?_
          intro J3 hJ3; c0_hsplit
          · clear hc
            exact hck_watch_scan_wp hlen hw hcl0 hii_lt hkcv hlml' htmp_lt htmp_mem
              hagree_unass hmk hres hmi (fun res' m' hm' => hJ3 (res', ()) m' hm')
          · c0_hsteps!; exact hJ3 (res, ()) mi ⟨rfl, hres⟩
      · c0_hsteps!; exact hJ2 () mi ⟨rfl, hres⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
