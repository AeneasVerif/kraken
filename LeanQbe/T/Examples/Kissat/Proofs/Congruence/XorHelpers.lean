/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Shared XOR & Clause-Hash Semantic Helpers (`Proofs.Congruence.XorHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. XOR Gate Emission Helpers (`emit_xor`, `emit_xor4`) -/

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
  simp only [evalLitVal_litNeg] at c1 c2 c3 c4
  revert c1 c2 c3 c4
  cases evalLitVal α g <;> cases evalLitVal α a <;> cases evalLitVal α b <;> decide

public theorem bv32_bit0_eval (α : Nat → Bool) (x : BitVec 32) :
    evalLitVal α x.toNat =
      (evalLitVal α (x &&& ~~~1#32).toNat != decide ((x &&& 1#32) ≠ 0#32)) := by
  have hev := cg_bv32_and_not1_toNat x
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
    rcases Nat.mod_two_eq_zero_or_one y.toNat with hm | hm <;> simp only [hm] <;> rfl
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

private theorem bool_xor4_norm :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      ((!(a0 != b0)) = ((a1 != b1) != ((a2 != b2) != (a3 != b3)))) →
      (a0 != ((((true != b0) != b1) != b2) != b3)) = (a1 != (a2 != a3)) := by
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
  rw [← cg_bv32_xor1_eq_litNeg x0] at hx
  rw [bv32_bit0_eval α nx0, bv32_bit0_eval α x1, bv32_bit0_eval α x2] at hx
  rw [xorEvalList_pair]
  have hev_lhs :
      evalLitVal α lhs.toNat =
        (evalLitVal α (nx0 &&& ~~~1#32).toNat != decide ((lhs &&& 1#32) ≠ 0#32)) := by
    rw [bv32_bit0_eval α lhs]
    have hln : (lhs &&& ~~~1#32).toNat = (nx0 &&& ~~~1#32).toNat := by
      dsimp only [lhs]; rw [cg_bv32_and_not1_toNat, cg_bv32_and_not1_toNat]
      have hl : lhs.toNat / 2 = nx0.toNat / 2 := by
        dsimp only [lhs]; rw [cg_bv32_even_or_bit_toNat]; omega
      rw [hl]
    rw [hln]
  rw [hev_lhs]
  simp only [bv32_getLsb0_eq_and1] at hx ⊢
  have hbit_lhs : lhs.getLsbD 0 = ((nx0.getLsbD 0 != x1.getLsbD 0) != x2.getLsbD 0) := by
    dsimp only [lhs]; simp
  rw [hbit_lhs]; exact bool_xor3_norm _ _ _ _ _ _ hx

private theorem emit_xor4_sem {F_cur : List (List Nat)} {x0 x1 x2 x3 : BitVec 32}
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
      rw [cg_bv32_and_not1_toNat, cg_bv32_and_not1_toNat]
      have hl : lhs.toNat / 2 = x0.toNat / 2 := by
        dsimp only [lhs]; rw [cg_bv32_even_or_bit_toNat]; omega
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

public theorem sort3_perm (r0 r1 r2 : BitVec 32) :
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

public theorem emit_xor_post {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {scr : List (BitVec 32)} {g_len : BitVec 64} {x0 x1 x2 s0 s1 : BitVec 32}
    (hmax2 : 2 ≤ maxA) (hcv2 : 2 ≤ cur_vars)
    (hglen : g_len.toNat + 4 ≤ scr.length)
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
      dsimp only [lhs]; rw [cg_bv32_even_or_bit_toNat]
      have hnx0 : nx0.toNat < 2 * cur_vars := by
        dsimp only [nx0]; rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]; split <;> omega
      omega
    have hr_lt : ∀ b ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32], b.toNat < 2 * cur_vars := fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rw [cg_bv32_and_not1_toNat] <;> omega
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
    refine ⟨lhs, mword, 2, h0, h1, hlhs_lt, ?_, ?_, ?_, ?_, (by omega),
      fun h => absurd (by dsimp only [mword]; decide : (mword &&& 0x08000000#32) = 0#32) h,
      (fun h => absurd h (by omega)), ?_, fun _ => ⟨by omega, Or.inr (Or.inl ⟨htag, ?_, ?_, ?_⟩)⟩⟩
    · have : congGateStride mword = 2 := by dsimp only [mword]; decide
      rw [this]; omega
    · have : congGateStride mword = 2 := by dsimp only [mword]; decide
      rw [this, har]; omega
    · rw [har]; exact hcv2
    · rw [har]; exact hmax2
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hs0_ev : (s0 &&& 1#32) = 0#32 := by
          have hmem : s0 ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32] := hs_perm.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hmask0 : ~~~(1#32 : BitVec 32) &&& 1#32 = 0#32 := by decide
          rcases hmem with rfl | rfl <;> rw [BitVec.and_assoc, hmask0, BitVec.and_zero]
        have hs0_ne : s0 ≠ 0xFFFFFFFF#32 := fun h => by
          rw [h] at hs0_ev; exact absurd hs0_ev (by decide)
        exact ⟨s0, h2, hs0_ne, hs0_lt⟩
      · have hs1_ev : (s1 &&& 1#32) = 0#32 := by
          have hmem : s1 ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32] := hs_perm.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hmask0 : ~~~(1#32 : BitVec 32) &&& 1#32 = 0#32 := by decide
          rcases hmem with rfl | rfl <;> rw [BitVec.and_assoc, hmask0, BitVec.and_zero]
        have hs1_ne : s1 ≠ 0xFFFFFFFF#32 := fun h => by
          rw [h] at hs1_ev; exact absurd hs1_ev (by decide)
        exact ⟨s1, h3, hs1_ne, hs1_lt⟩
    · rw [har]; decide
    · rw [har]; decide
    · rw [hdrop]; exact hperm_xor
  exact ⟨hlen', hpres, hpres_hi, congGateSeqOk_append_gate hpres hseq0
    (.step hg_at (by
      have hst : congGateStride mword = 2 := by dsimp only [mword]; decide
      rw [h1, Option.getD_some, hst]; exact .done))
    (by omega)⟩

public theorem emit_xor4_post {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {scr : List (BitVec 32)} {g_len : BitVec 64} {x0 x1 x2 x3 s0 s1 s2 : BitVec 32}
    (hmax3 : 3 ≤ maxA) (hcv3 : 3 ≤ cur_vars)
    (hglen : g_len.toNat + 5 ≤ scr.length)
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
      dsimp only [lhs]; rw [cg_bv32_even_or_bit_toNat]; omega
    have hr_lt : ∀ b ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32, x3 &&& ~~~1#32],
        b.toNat < 2 * cur_vars := fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> rw [cg_bv32_and_not1_toNat] <;> omega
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
    have hsem := emit_xor4_sem hxor
    have hperm_xor :
        XorListGateDef (cnfOfClauses F_cur) lhs.toNat [s0.toNat, s1.toNat, s2.toNat] := by
      intro α hα; rw [hsem α hα]
      exact xorEvalList_perm α (hs_perm.map BitVec.toNat).symm
    refine ⟨lhs, mword, 3, h0, h1, hlhs_lt, ?_, ?_, ?_, ?_, (by omega),
      fun h => absurd (by dsimp only [mword]; decide : (mword &&& 0x08000000#32) = 0#32) h,
      (fun h => absurd h (by omega)), ?_, fun _ => ⟨by omega, Or.inr (Or.inl ⟨htag, ?_, ?_, ?_⟩)⟩⟩
    · have : congGateStride mword = 3 := by dsimp only [mword]; decide
      rw [this]; omega
    · have : congGateStride mword = 3 := by dsimp only [mword]; decide
      rw [this, har]; omega
    · rw [har]; exact hcv3
    · rw [har]; exact hmax3
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · have hs0_ev : (s0 &&& 1#32) = 0#32 := by
          have hmem : s0 ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32, x3 &&& ~~~1#32] :=
            hs_perm.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hmask0 : ~~~(1#32 : BitVec 32) &&& 1#32 = 0#32 := by decide
          rcases hmem with rfl | rfl | rfl <;> rw [BitVec.and_assoc, hmask0, BitVec.and_zero]
        have hs0_ne : s0 ≠ 0xFFFFFFFF#32 := fun h => by
          rw [h] at hs0_ev; exact absurd hs0_ev (by decide)
        exact ⟨s0, h2, hs0_ne, hs0_lt⟩
      · have hs1_ev : (s1 &&& 1#32) = 0#32 := by
          have hmem : s1 ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32, x3 &&& ~~~1#32] :=
            hs_perm.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hmask0 : ~~~(1#32 : BitVec 32) &&& 1#32 = 0#32 := by decide
          rcases hmem with rfl | rfl | rfl <;> rw [BitVec.and_assoc, hmask0, BitVec.and_zero]
        have hs1_ne : s1 ≠ 0xFFFFFFFF#32 := fun h => by
          rw [h] at hs1_ev; exact absurd hs1_ev (by decide)
        exact ⟨s1, h3, hs1_ne, hs1_lt⟩
      · have hs2_ev : (s2 &&& 1#32) = 0#32 := by
          have hmem : s2 ∈ [x1 &&& ~~~1#32, x2 &&& ~~~1#32, x3 &&& ~~~1#32] :=
            hs_perm.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hmask0 : ~~~(1#32 : BitVec 32) &&& 1#32 = 0#32 := by decide
          rcases hmem with rfl | rfl | rfl <;> rw [BitVec.and_assoc, hmask0, BitVec.and_zero]
        have hs2_ne : s2 ≠ 0xFFFFFFFF#32 := fun h => by
          rw [h] at hs2_ev; exact absurd hs2_ev (by decide)
        exact ⟨s2, h4, hs2_ne, hs2_lt⟩
    · rw [har]; decide
    · rw [har]; decide
    · rw [hdrop]; exact hperm_xor
  exact ⟨hlen', hpres, hpres_hi, congGateSeqOk_append_gate hpres hseq0
    (.step hg_at (by
      have hst : congGateStride mword = 3 := by dsimp only [mword]; decide
      rw [h1, Option.getD_some, hst]; exact .done))
    (by omega)⟩

/-! ## 2. Clause Hash-Table & `lit_mark` Helpers (`has_clause_k`) -/

@[expose] public def hckUnass (tmp : List (BitVec 32)) (k : Nat) : List Nat :=
  (List.range k).map fun j => (tmp[j]?.getD 0#32).toNat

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
    have hcl := hs_clr lj.toNat hlj_bd
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hcl
    rw [List.getElem?_eq_getElem (by omega), hcl]
  · rw [List.getElem?_set_ne (Ne.symm hqj)]
    refine hagree q fun r hr1 hr2 => ?_
    by_cases hrj : r = j
    · subst hrj; rw [← hlj_eq]; exact hqj
    · exact hq r (by omega) hr2

public theorem hck_unass_mem_of_litMark_ne0 {max_vars cur_vars : Nat}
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

public theorem hck_garb_false_of_and {hdr : BitVec 32}
    (h : (hdr &&& (524288#32 ||| 4194304#32)) = 0#32) :
    ((hdr &&& 0x00080000#32) != 0#32) = false := by
  have hm : (524288#32 ||| 4194304#32 : BitVec 32) = 0x00480000#32 := by decide
  rw [hm] at h
  have hmask : (0x00480000#32 &&& 0x00080000#32 : BitVec 32) = 0x00080000#32 := by decide
  have h0 : (hdr &&& 0x00080000#32) = 0#32 := by
    calc (hdr &&& 0x00080000#32)
        = hdr &&& (0x00480000#32 &&& 0x00080000#32) := by rw [hmask]
      _ = (hdr &&& 0x00480000#32) &&& 0x00080000#32 := (BitVec.and_assoc _ _ _).symm
      _ = 0#32 &&& 0x00080000#32 := by rw [h]
      _ = 0#32 := by decide
  simp [h0]

public theorem hck_bv8_eqff_of_sext_slt0 {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (h : (BitVec.signExtend 32 v).slt 0#32 = true) : v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · cases h
  · cases h
  · rfl

public theorem hck_bv8_ne0_not_sext_sgt0_eqff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hnsgt : ¬ (0#32 : BitVec 32).slt (BitVec.signExtend 32 v) = true)
    (hneq0 : ¬ BitVec.signExtend 32 v = 0#32) : v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd (by decide) hneq0
  · exact absurd (by decide) hnsgt
  · rfl

private theorem hck_arena_entails_step {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar) (hvs : CongValsSound F_cur cv vals)
    {cr sz : BitVec 32}
    (hcr : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hsz_nat : sz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ ar.length)
    {unass : List Nat}
    (hcov : ∀ q < sz.toNat,
      let cl := (ar[cr.toNat + 3 + q]?.getD 0#32).toNat
      vals[cl]?.getD 0#8 = 0xFF#8 ∨ cl ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine cg_unassigned_clause_entails har hvs hcr hng fun l hl => ?_
  unfold arenaClauseLits at hl
  rw [← hsz_nat, List.mem_map] at hl
  obtain ⟨bv, hbv_mem, rfl⟩ := hl
  have htake_len : ((ar.drop (cr.toNat + 3)).take sz.toNat).length = sz.toNat := by
    simp [List.length_take, List.length_drop]; omega
  obtain ⟨q, hq, hbq⟩ := List.getElem_of_mem hbv_mem
  rw [htake_len] at hq
  rw [List.getElem_take, List.getElem_drop] at hbq
  have hcl_eq : ar[cr.toNat + 3 + q]?.getD 0#32 = bv := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hbq]
  simpa [hcl_eq] using hcov q hq

@[expose] public def hckCas2 (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  if b < a then (b, a) else (a, b)

private theorem hck_cas2_perm (a b : BitVec 32) :
    [(hckCas2 a b).1, (hckCas2 a b).2].Perm [a, b] := by
  unfold hckCas2; split
  · exact List.Perm.swap a b []
  · exact List.Perm.refl _

private theorem hck_cas2_max_right {a b : BitVec 32} (hb : b = 0xFFFFFFFF#32) :
    (hckCas2 a b).2 = 0xFFFFFFFF#32 := by
  subst hb; unfold hckCas2
  have hnl : ¬ (0xFFFFFFFF#32 : BitVec 32) < a := by bv_alg
  simp [hnl]

private theorem hck_cas2_max_both {a b : BitVec 32} (ha : a = 0xFFFFFFFF#32)
    (hb : b = 0xFFFFFFFF#32) :
    hckCas2 a b = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := by
  subst ha; subst hb; decide

public theorem hck_cas9_mem (x0 x1 x2 x3 x4 : BitVec 32) :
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

private theorem hck_match_arena_entails {max_vars : Nat} {F_cur : List (List Nat)}
    {cv alen : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {tmp : List (BitVec 32)}
    (har : ArenaClausesInv F_cur cv alen ar) (hvs : CongValsSound F_cur cv vals)
    {k : BitVec 32} (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    {s0 s1 s2 s3 s4 : BitVec 32}
    (hs_mem : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ∨ z = s4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass tmp k.toNat)
    {cr csz c0 c1 c2 c3 c4 : BitVec 32}
    (hcr : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hcov : ∀ q < csz.toNat,
      let cl := (ar[cr.toNat + 3 + q]?.getD 0#32).toNat
      vals[cl]?.getD 0#8 = 0xFF#8 ∨
        (∃ r < k.toNat, cl = ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat))
    (hc_bd : ∀ r < k.toNat,
      ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv)
    {c0' c1' c2' c3' c4' : BitVec 32}
    (hc_perm : ∀ z, (z = c0' ∨ z = c1' ∨ z = c2' ∨ z = c3' ∨ z = c4') ↔
      (z = c0 ∨ z = c1 ∨ z = c2 ∨ z = c3 ∨ z = c4))
    (hc3_max : k.toNat = 3 → c3' = 0xFFFFFFFF#32 ∧ c4' = 0xFFFFFFFF#32)
    (hc4_max : k.toNat = 4 → c4' = 0xFFFFFFFF#32)
    (heq0 : c0' = s0) (heq1 : c1' = s1) (heq2 : c2' = s2)
    (heq3 : 4 ≤ k.toNat → c3' = s3) (heq4 : 5 ≤ k.toNat → c4' = s4)
    (hmaxv : max_vars < 2 * dimacsBound) (hcv_le : cv ≤ max_vars) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass tmp k.toNat)) := by
  refine hck_arena_entails_step har hvs hcr hng hsz_nat hbd fun q hq => ?_
  rcases hcov q hq with hff | ⟨r, hr, hcl⟩
  · exact Or.inl hff
  · right
    let cr_bv := [c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32
    have hcr_lt : cr_bv.toNat < 2 * cv := hc_bd r hr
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

public theorem hck_slot_step_lt {ht_sz slot : BitVec 64} {e : Nat}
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
  have hs1 : (slot + 1#64).toNat = slot.toNat + 1 := by bv_alg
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

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
