/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers

/-!
# Shared XOR-k & Try-XOR-ITE Helpers (`Proofs.Congruence.XorExtHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. BitVec, Parity & Try-XOR-ITE Gate Helpers -/

public theorem cg_bv_zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  simp [Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (show (2 ^ 32 : Nat) < 2 ^ 64 by decide))]

public theorem cg_nat_xor1 (l : Nat) : (l ^^^ 1) / 2 = l / 2 ∧ (l ^^^ 1) % 2 = 1 - l % 2 := by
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

public theorem cg_litNeg_lt_two_mul {l mv : Nat} (hl : l < 2 * mv) : (l ^^^ 1) < 2 * mv := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := (cg_nat_xor1 l).1
  omega

private theorem xorK_bv32_bit0_eval (α : Nat → Bool) (x : BitVec 32) :
    evalLitVal α x.toNat =
      (evalLitVal α (x &&& ~~~1#32).toNat != decide ((x &&& 1#32) ≠ 0#32)) := by
  rw [cg_bv32_and_not1_toNat]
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

public theorem cg_tryIte_xorDefs {f : CNF Nat} {a b cl : Nat}
    (h1 : f.EntailsClause (cnfClause [a, b, cl]))
    (h2 : f.EntailsClause (cnfClause [a, b ^^^ 1, cl ^^^ 1]))
    (h3 : f.EntailsClause (cnfClause [a ^^^ 1, b, cl ^^^ 1]))
    (h4 : f.EntailsClause (cnfClause [a ^^^ 1, b ^^^ 1, cl])) :
    XorGateDef f (litNeg a) b cl ∧ XorGateDef f (litNeg b) a cl ∧
      XorGateDef f (litNeg cl) a b := by
  have hsem : ∀ α : Nat → Bool, f.Sat α →
      (evalLitVal α a != (evalLitVal α b != evalLitVal α cl)) = true := fun α hα => by
    have c1 := (CNF.entails_clause_def.mp h1) α hα
    have c2 := (CNF.entails_clause_def.mp h2) α hα
    have c3 := (CNF.entails_clause_def.mp h3) α hα
    have c4 := (CNF.entails_clause_def.mp h4) α hα
    rw [← clauseEvalVal_iff] at c1 c2 c3 c4
    have hlit_neg : ∀ x, evalLitVal α (x ^^^ 1) = !evalLitVal α x := fun x => by
      simpa [litNeg] using evalLitVal_litNeg α x
    simp only [clauseEvalVal] at c1 c2 c3 c4
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;>
      cases hc : evalLitVal α cl <;> simp_all
  refine ⟨xorGateDef_of_eval_eq fun α hα => ?_, xorGateDef_of_eval_eq fun α hα => ?_,
    xorGateDef_of_eval_eq fun α hα => ?_⟩ <;>
  · have ht := hsem α hα; rw [evalLitVal_litNeg]
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;>
      cases hc : evalLitVal α cl <;> simp_all

public theorem cg_clht_of_tmp_lm {h : FullHdr} {vs vs' : ArrVals} {ht_off ht_sz : Nat}
    (hht : CongClHtInv h vs ht_off ht_sz)
    (har : vs'.arena = vs.arena) (hscr : vs'.scratch_buf = vs.scratch_buf) :
    CongClHtInv h vs' ht_off ht_sz := by
  intro h64; obtain ⟨h1, h2, h3, h4⟩ := hht h64
  refine ⟨h1, h2, by rw [hscr]; exact h3, fun idx hidx => ?_⟩
  rw [hscr, har]; exact h4 idx hidx

public theorem tryXorIte_tmp3_ok {h : FullHdr} {vs : ArrVals}
    {ht_off ht_sz : Nat} (hlen : ArrLensOk h congHasClauseKArrs vs)
    (hht : CongClHtInv h vs ht_off ht_sz) {x0 x1 x2 : BitVec 32}
    (hx0 : x0.toNat < 2 * h.cur_vars.toNat) (hx1 : x1.toNat < 2 * h.cur_vars.toNat)
    (hx2 : x2.toNat < 2 * h.cur_vars.toNat)
    (h01 : x0.toNat / 2 ≠ x1.toNat / 2) (h02 : x0.toNat / 2 ≠ x2.toNat / 2)
    (h12 : x1.toNat / 2 ≠ x2.toNat / 2) (h3_le : 3 ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) :
    let tmp' := ((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2
    let vs' := vs.set .tmp_lits tmp'
    ArrLensOk h congHasClauseKArrs vs' ∧ CongClHtInv h vs' ht_off ht_sz ∧
    (∀ i < 3, (tmp'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    (∀ i j, i < j → j < 3 →
      (tmp'[i]?.getD 0#32).toNat / 2 ≠ (tmp'[j]?.getD 0#32).toNat / 2) ∧
    tmp'[0]?.getD 0#32 = x0 ∧ tmp'[1]?.getD 0#32 = x1 ∧ tmp'[2]?.getD 0#32 = x2 := by
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hlen' : ArrLensOk h congHasClauseKArrs
      (vs.set .tmp_lits (((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)) :=
    cg_arrLensOk_set hlen (by
      change (((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2).length = h.max_vars.toNat
      simp [htl])
  have h0 : (((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)[0]?.getD 0#32 = x0 := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by omega), Option.getD_some]
  have h1 : (((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)[1]?.getD 0#32 = x1 := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by simp [htl]; omega),
      Option.getD_some]
  have h2 : (((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)[2]?.getD 0#32 = x2 := by
    rw [List.getElem?_set_self (by simp [htl]; omega), Option.getD_some]
  refine ⟨hlen', cg_clht_of_tmp_lm hht rfl rfl, fun i hi => ?_, fun i j hij hj => ?_, h0, h1, h2⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · change ((((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)[0]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat
      rw [h0]; exact hx0
    · change ((((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)[1]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat
      rw [h1]; exact hx1
    · change ((((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2)[2]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat
      rw [h2]; exact hx2
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [h0, h1]; exact h01
    · rw [h0, h2]; exact h02
    · omega
    · rw [h1, h2]; exact h12

/-! ## 2. XOR-k Parity Mask, Clause & Gate Extraction Helpers -/

@[expose] public def xorKClause (ws : List (BitVec 32)) (k mask : Nat) : List Nat :=
  (List.range k).map fun j => (ws[j]?.getD 0#32).toNat ^^^ ((mask >>> j) &&& 1)

@[expose] public def xorKBitParity : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => xorKBitParity n m ^^^ ((m >>> n) &&& 1)

private theorem xorKBitParity_lt2 : ∀ n m : Nat, xorKBitParity n m < 2
  | 0, _ => by simp [xorKBitParity]
  | n + 1, m => by
    have ih := xorKBitParity_lt2 n m
    have hb : ((m >>> n) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    unfold xorKBitParity
    rcases (by omega : xorKBitParity n m = 0 ∨ xorKBitParity n m = 1) with h1 | h1 <;>
      rcases (by omega : (m >>> n) &&& 1 = 0 ∨ (m >>> n) &&& 1 = 1) with h2 | h2 <;>
      simp [h1, h2]

private def xorKMaskRec (α : Nat → Bool) (ws : List (BitVec 32)) : Nat → Nat
  | 0 => 0
  | n + 1 => xorKMaskRec α ws n + if evalLitVal α (ws[n]?.getD 0#32).toNat then 2 ^ n else 0

private theorem xorKMaskRec_lt (α : Nat → Bool) (ws : List (BitVec 32)) :
    ∀ n : Nat, xorKMaskRec α ws n < 2 ^ n
  | 0 => by simp [xorKMaskRec]
  | n + 1 => by
    have ih := xorKMaskRec_lt α ws n
    unfold xorKMaskRec; rw [Nat.pow_succ]; split <;> omega

private theorem xorK_nat_add_two_pow_testBit {x n j : Nat} (hx : x < 2 ^ n) :
    (x + 2 ^ n).testBit j = if j = n then true else x.testBit j := by
  by_cases hjn : j = n
  · subst hjn
    have hd : (x + 2 ^ j) / 2 ^ j = 1 := by
      have h1 : x + 2 ^ j = x + 2 ^ j * 1 := by simp
      rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hx]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
  · simp only [hjn, ↓reduceIte]
    by_cases hlt : j < n
    · simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ n = 2 ^ j * (2 ^ (n - j - 1) * 2) := by
        rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_right]
    · have hgt : n < j := by omega
      have hp : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt
      rw [Nat.pow_succ] at hp
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem xorKMaskRec_bit (α : Nat → Bool) (ws : List (BitVec 32)) :
    ∀ n j : Nat, ((xorKMaskRec α ws n >>> j) &&& 1) =
      if j < n ∧ evalLitVal α (ws[j]?.getD 0#32).toNat = true then 1 else 0
  | 0, j => by simp [xorKMaskRec]
  | n + 1, j => by
    have ih := xorKMaskRec_bit α ws n j
    have hlt := xorKMaskRec_lt α ws n
    have hbit_eq : ∀ x : Nat, ((x >>> j) &&& 1) = if x.testBit j then 1 else 0 := fun x => by
      rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]
    unfold xorKMaskRec
    rw [hbit_eq (xorKMaskRec α ws n + _)]
    have htb :
        (xorKMaskRec α ws n + if evalLitVal α (ws[n]?.getD 0#32).toNat then 2 ^ n else 0).testBit
            j =
          if j = n then evalLitVal α (ws[n]?.getD 0#32).toNat
          else (xorKMaskRec α ws n).testBit j := by
      cases evalLitVal α (ws[n]?.getD 0#32).toNat
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hjn : j = n
        · subst hjn; simp [Nat.testBit_lt_two_pow hlt]
        · simp [hjn]
      · simpa using xorK_nat_add_two_pow_testBit hlt
    rw [htb]
    by_cases hjn : j = n
    · subst hjn
      cases evalLitVal α (ws[j]?.getD 0#32).toNat <;> simp
    · simp only [hjn, ↓reduceIte]
      rw [← hbit_eq (xorKMaskRec α ws n), ih]
      have hlt_iff : (j < n + 1) ↔ (j < n) := by omega
      simp [hlt_iff]

private theorem xorKMaskRec_parity (α : Nat → Bool) (ws : List (BitVec 32)) :
    ∀ n : Nat, xorKBitParity n (xorKMaskRec α ws n) =
      if xorEvalList α ((List.range n).map fun j => (ws[j]?.getD 0#32).toNat) then 1 else 0
  | 0 => by simp [xorKBitParity, xorEvalList]
  | n + 1 => by
    have ih := xorKMaskRec_parity α ws n
    have hbn := xorKMaskRec_bit α ws (n + 1) n
    have hlow : xorKBitParity n (xorKMaskRec α ws (n + 1)) =
        xorKBitParity n (xorKMaskRec α ws n) := by
      have hrec : ∀ q ≤ n,
          xorKBitParity q (xorKMaskRec α ws (n + 1)) =
            xorKBitParity q (xorKMaskRec α ws n) := fun q => by
        induction q with
        | zero => intro _; rfl
        | succ q ihq =>
          intro hqn
          unfold xorKBitParity
          rw [ihq (by omega), xorKMaskRec_bit α ws (n + 1) q, xorKMaskRec_bit α ws n q]
          have h1 : q < n + 1 ↔ q < n := by omega
          simp [h1]
      exact hrec n (Nat.le_refl _)
    rw [xorKBitParity, hlow, ih, List.range_succ, List.map_append, List.map_singleton,
      xorEvalList_append, xorEvalList_cons, xorEvalList_nil, Bool.bne_false]
    simp only [Nat.lt_succ_self, true_and] at hbn
    rw [hbn]
    cases xorEvalList α ((List.range n).map fun j => (ws[j]?.getD 0#32).toNat) <;>
      cases evalLitVal α (ws[n]?.getD 0#32).toNat <;> simp

private theorem xorK_clauseEvalVal_mem (α : Nat → Bool) :
    ∀ {l : List Nat}, clauseEvalVal α l = true → ∃ x ∈ l, evalLitVal α x = true
  | [], h => by simp [clauseEvalVal] at h
  | x :: xs, h => by
    simp only [clauseEvalVal] at h
    rcases (Bool.or_eq_true _ _).mp h with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨y, hy, hyt⟩ := xorK_clauseEvalVal_mem α hxs
      exact ⟨y, List.mem_cons_of_mem x hy, hyt⟩

public theorem xorK_eval_odd_of_even_clauses {ws : List (BitVec 32)} {k : Nat}
    {F_cur : List (List Nat)}
    (heven : ∀ m < 2 ^ k, xorKBitParity k m = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorKClause ws k m))) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k).map fun j => (ws[j]?.getD 0#32).toNat) = true := by
  intro α hα
  cases hxf : xorEvalList α ((List.range k).map fun j => (ws[j]?.getD 0#32).toNat)
  case true => rfl
  case false =>
    let m := xorKMaskRec α ws k
    have hm_lt : m < 2 ^ k := xorKMaskRec_lt α ws k
    have hpar0 : xorKBitParity k m = 0 := by
      dsimp only [m]; rw [xorKMaskRec_parity, hxf]; rfl
    have hcl := (CNF.entails_clause_def.mp (heven m hm_lt hpar0)) α hα
    rw [← clauseEvalVal_iff] at hcl
    obtain ⟨l, hl_mem, hl_true⟩ := xorK_clauseEvalVal_mem α hcl
    unfold xorKClause at hl_mem
    rw [List.mem_map] at hl_mem
    obtain ⟨j, hj_mem, rfl⟩ := hl_mem
    rw [List.mem_range] at hj_mem
    rw [xorKMaskRec_bit α ws k j] at hl_true
    simp only [hj_mem, true_and] at hl_true
    cases hb : evalLitVal α (ws[j]?.getD 0#32).toNat
    · simp [hb] at hl_true
    · simp only [hb, ↓reduceIte] at hl_true
      change evalLitVal α (litNeg (ws[j]?.getD 0#32).toNat) = true at hl_true
      rw [evalLitVal_litNeg, hb] at hl_true; cases hl_true

private theorem xorK_gate4_defs {F_cur : List (List Nat)} {l0 l1 l2 l3 : Nat}
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α [l0, l1, l2, l3] = true) :
    XorListGateDef (cnfOfClauses F_cur) (litNeg l0) [l1, l2, l3] ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg l1) [l0, l2, l3] ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg l2) [l0, l1, l3] ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg l3) [l0, l1, l2] := by
  have hbase : ∀ a b c d : Nat, List.Perm [a, b, c, d] [l0, l1, l2, l3] →
      XorListGateDef (cnfOfClauses F_cur) (litNeg a) [b, c, d] := fun a b c d hp α hα => by
    have hx := hodd α hα
    rw [← xorEvalList_perm α hp, xorEvalList_cons] at hx
    rw [evalLitVal_litNeg]
    cases ha : evalLitVal α a <;> cases hbcd : xorEvalList α [b, c, d] <;> simp_all
  exact ⟨hbase _ _ _ _ (List.Perm.refl _),
    hbase _ _ _ _ (List.Perm.swap l0 l1 [l2, l3]),
    hbase _ _ _ _ ((List.Perm.swap l0 l2 [l1, l3]).trans
      (List.Perm.cons l0 (List.Perm.swap l1 l2 [l3]))),
    hbase _ _ _ _ ((List.Perm.swap l0 l3 [l1, l2]).trans
      ((List.Perm.cons l0 (List.Perm.swap l1 l3 [l2])).trans
        (List.Perm.cons l0 (List.Perm.cons l1 (List.Perm.swap l2 l3 [])))))⟩

private theorem xorK_foldl_parity_step (zs : List (BitVec 32)) :
    ∀ init : Nat, init < 2 →
      zs.foldl (fun acc y => acc ^^^ (y.toNat % 2)) init < 2 ∧
      zs.foldl (fun acc y => acc ^^^ (y.toNat % 2)) init =
        (init ^^^ zs.foldl (fun acc y => acc ^^^ (y.toNat % 2)) 0) := by
  induction zs with
  | nil => intro init h2; simp [h2]
  | cons z zs ih =>
    intro init h2
    have hz : z.toNat % 2 = 0 ∨ z.toNat % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hi : init = 0 ∨ init = 1 := by omega
    have hlt1 : init ^^^ (z.toNat % 2) < 2 := by
      rcases hi with rfl | rfl <;> rcases hz with h | h <;> simp [h]
    have ⟨h1, he1⟩ := ih (init ^^^ (z.toNat % 2)) hlt1
    have ⟨_, he2⟩ := ih (z.toNat % 2) (by omega)
    refine ⟨h1, ?_⟩
    simp only [List.foldl_cons, Nat.zero_xor]
    rw [he1, he2, Nat.xor_assoc]

private theorem xorK_gateK_def {F_cur : List (List Nat)} {ws : List (BitVec 32)} {k i : Nat}
    {neg_p : BitVec 32} {rhs_s : List (BitVec 32)}
    (hik : i < k)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k).map fun j => (ws[j]?.getD 0#32).toNat) = true)
    (hnp : (neg_p &&& 1#32).toNat = (List.range k).foldl
      (fun acc j => acc ^^^ ((ws[j]?.getD 0#32).toNat % 2)) 0)
    (hperm : List.Perm rhs_s
      (((List.range k).filter (· ≠ i)).map fun j => ws[j]?.getD 0#32 &&& ~~~1#32)) :
    let lhs := (ws[i]?.getD 0#32 &&& ~~~1#32) ||| (1#32 ^^^ (neg_p &&& 1#32))
    XorListGateDef (cnfOfClauses F_cur) lhs.toNat (rhs_s.map BitVec.toNat) := by
  intro lhs α hα
  have hodd_α := hodd α hα
  rw [xorEvalList_perm α (hperm.map BitVec.toNat)]
  have hsplit : ∀ n, i < n →
      List.Perm ((List.range n).map fun j => ws[j]?.getD 0#32)
        (ws[i]?.getD 0#32 :: ((List.range n).filter (· ≠ i)).map fun j =>
          ws[j]?.getD 0#32) := by
    intro n hin; induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
        List.filter_cons, List.filter_nil]
      by_cases hni : n = i
      · subst hni
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        have hfilt : (List.range n).filter (· ≠ n) = List.range n := by
          rw [List.filter_eq_self]
          intro q hq; rw [List.mem_range] at hq; simp [Nat.ne_of_lt hq]
        rw [hfilt]
        exact List.perm_append_singleton (ws[n]?.getD 0#32) _
      · simp only [ne_eq, hni, not_false_eq_true, decide_true, ↓reduceIte, List.map_append,
          List.map_singleton]
        exact (ih (by omega)).append_right _
  have hperm_all := hsplit k hik
  have hfold_parity : ∀ l : List (BitVec 32),
      xorEvalList α (l.map BitVec.toNat) =
        (xorEvalList α (l.map fun x => (x &&& ~~~1#32).toNat) !=
          decide (l.foldl (fun acc x => acc ^^^ (x.toNat % 2)) 0 = 1)) := fun l => by
    induction l with
    | nil => simp [xorEvalList]
    | cons x xs ih =>
      simp only [List.map_cons, xorEvalList_cons, ih, List.foldl_cons, Nat.zero_xor]
      rw [xorK_bv32_bit0_eval α x]
      have ⟨hf2, _⟩ := xorK_foldl_parity_step xs 0 (by decide)
      have ⟨_, heq⟩ := xorK_foldl_parity_step xs (x.toNat % 2) (Nat.mod_lt _ (by decide))
      rw [heq]
      have hhb : decide ((x &&& 1#32) ≠ 0#32) = decide (x.toNat % 2 = 1) := by
        have h1 : (x &&& 1#32).toNat = x.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm
        · have hz : x &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, hm]; rfl)
          simp [hz, hm]
        · have hnz : x &&& 1#32 ≠ 0#32 := fun hz => by
            have := congrArg BitVec.toNat hz; rw [h1, hm] at this; cases this
          simp [hnz, hm]
      rw [hhb]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with hx | hx <;>
        rcases (by omega : xs.foldl (fun acc y => acc ^^^ (y.toNat % 2)) 0 = 0 ∨
          xs.foldl (fun acc y => acc ^^^ (y.toNat % 2)) 0 = 1) with hxs | hxs <;>
        cases evalLitVal α (x &&& ~~~1#32).toNat <;>
        cases xorEvalList α (xs.map fun y => (y &&& ~~~1#32).toNat) <;>
        simp [hx, hxs]
  let raw_list := (List.range k).map fun j => ws[j]?.getD 0#32
  have hev_all : xorEvalList α (raw_list.map BitVec.toNat) = true := by
    simpa [raw_list, Function.comp_def] using hodd_α
  rw [hfold_parity raw_list] at hev_all
  have hfold_eq : raw_list.foldl (fun acc x => acc ^^^ (x.toNat % 2)) 0 =
      (neg_p &&& 1#32).toNat := by
    rw [hnp]; dsimp only [raw_list]; clear hev_all
    have hgen : ∀ n init, (List.map (fun j => ws[j]?.getD 0#32) (List.range n)).foldl
        (fun acc x => acc ^^^ (x.toNat % 2)) init = (List.range n).foldl
          (fun acc j => acc ^^^ ((ws[j]?.getD 0#32).toNat % 2)) init := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro init
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
          List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
    exact hgen k 0
  have hlhs_eval : evalLitVal α lhs.toNat =
      (evalLitVal α (ws[i]?.getD 0#32 &&& ~~~1#32).toNat !=
        !(decide ((neg_p &&& 1#32).toNat = 1))) := by
    have hnp_lt : (neg_p &&& 1#32).toNat = 0 ∨ (neg_p &&& 1#32).toNat = 1 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
      exact Nat.mod_two_eq_zero_or_one _
    rcases hnp_lt with h | h
    · have hb0 : neg_p &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq h
      have hln : lhs.toNat = litNeg (ws[i]?.getD 0#32 &&& ~~~1#32).toNat := by
        have hx : (1#32 : BitVec 32) ^^^ 0#32 = 1#32 &&& 1#32 := by decide
        have hl1 : lhs.toNat = 2 * ((ws[i]?.getD 0#32).toNat / 2) + 1 := by
          dsimp only [lhs]; rw [hb0, hx, cg_bv32_even_or_bit_toNat]; rfl
        have hev := cg_bv32_and_not1_toNat (ws[i]?.getD 0#32)
        rw [litNeg_eq, hev]
        have hev0 : (2 * ((ws[i]?.getD 0#32).toNat / 2)) % 2 = 0 := by omega
        simp [hev0, hl1]
      rw [hln, evalLitVal_litNeg, h, show decide (0 = 1) = false from rfl, Bool.not_false,
        Bool.bne_true]
    · have hb1 : neg_p &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq h
      have hln : lhs = ws[i]?.getD 0#32 &&& ~~~1#32 := by
        dsimp only [lhs]
        rw [hb1, show (1#32 : BitVec 32) ^^^ 1#32 = 0#32 from by decide, BitVec.or_zero]
      rw [hln, h, show decide (1 = 1) = true from rfl, Bool.not_true, Bool.bne_false]
  have hperm_pos : List.Perm (raw_list.map fun x => (x &&& ~~~1#32).toNat)
      ((ws[i]?.getD 0#32 &&& ~~~1#32).toNat ::
        (((List.range k).filter (· ≠ i)).map fun j =>
          (ws[j]?.getD 0#32 &&& ~~~1#32).toNat)) := by
    have hp := hperm_all.map fun x => (x &&& ~~~1#32).toNat
    dsimp only [raw_list] at hp ⊢
    simp only [List.map_cons, List.map_map, Function.comp_def] at hp ⊢
    exact hp
  have hx_pos := xorEvalList_perm α hperm_pos
  rw [xorEvalList_cons] at hx_pos
  rw [hfold_eq] at hev_all
  change (xorEvalList α (raw_list.map fun x => (x &&& ~~~1#32).toNat) != _) = true at hev_all
  rw [hx_pos] at hev_all
  rw [hlhs_eval]
  simp only [List.map_map, Function.comp_def]
  cases h1 : evalLitVal α (ws[i]?.getD 0#32 &&& ~~~1#32).toNat <;>
    cases h2 : xorEvalList α (((List.range k).filter (· ≠ i)).map fun j =>
      (ws[j]?.getD 0#32 &&& ~~~1#32).toNat) <;>
    cases h3 : decide ((neg_p &&& 1#32).toNat = 1) <;> simp_all

private theorem xorK_emit_gateAt {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {scr : List (BitVec 32)} {g_len k : Nat} {lhs mword : BitVec 32}
    (hmax4 : 4 ≤ maxA) (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (hkcv : k ≤ cur_vars)
    (_hbd : g_len + 2 + (k - 1) ≤ scr.length)
    (h0 : scr[g_len]? = some lhs) (h1 : scr[g_len + 1]? = some mword)
    (hmword : mword = (1#32 <<< 28) ||| BitVec.ofNat 32 (k - 1))
    (hlhs : lhs.toNat < 2 * cur_vars)
    (hrhs : ∀ q < k - 1, ∃ r : BitVec 32,
      scr[g_len + 2 + q]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cur_vars)
    (hdef : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_len + 2)).take (k - 1)).map BitVec.toNat)) :
    CongGateAt maxA F_cur cur_vars scr (g_len + 2 + (k - 1)) g_len := by
  have har : congGateArity mword = k - 1 := by
    rw [hmword]; rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> decide
  have hstr : congGateStride mword = k - 1 := by
    rw [hmword]; rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> decide
  have htag : (mword >>> 28).toNat = 1 := by
    rw [hmword]; rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> decide
  have hno8 : mword &&& 0x08000000#32 = 0#32 := by
    rw [hmword]; rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> decide
  refine ⟨lhs, mword, k - 1, h0, h1, hlhs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrhs, fun _ => ?_⟩
  · rw [hstr]; exact le_refl _
  · rw [hstr, har]; exact le_refl _
  · rw [har]; omega
  · rw [har]; omega
  · rw [har]; exact le_refl _
  · intro h; exact absurd hno8 h
  · intro hlt; rw [har] at hlt; omega
  · refine ⟨by omega, Or.inr (Or.inl ⟨htag, ?_, ?_, hdef⟩)⟩ <;> rw [har] <;> omega

private theorem xorK_take_eq_range_map {α : Type _} [Inhabited α] (xs : List α) (n : Nat)
    (hn : n ≤ xs.length) : xs.take n = (List.range n).map fun q => xs[q]?.getD default := by
  apply List.ext_getElem
  · simp [List.length_take, hn]
  · intro i hi _
    simp only [List.length_take, Nat.min_eq_left hn] at hi
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

public theorem xorK_perm_set_step {xs ws : List (BitVec 32)} {cnt j i : Nat}
    (hlen : cnt < xs.length) (hj : j < ws.length)
    (hperm : List.Perm ((List.range cnt).map fun q => xs[q]?.getD 0#32)
      (((List.range j).filter (· ≠ i)).map fun q => ws[q]?.getD 0#32 &&& ~~~1#32))
    (hne : j ≠ i) :
    List.Perm ((List.range (cnt + 1)).map fun q =>
        (xs.set cnt (ws[j] &&& ~~~1#32))[q]?.getD 0#32)
      (((List.range (j + 1)).filter (· ≠ i)).map fun q => ws[q]?.getD 0#32 &&& ~~~1#32) := by
  have hL : ((List.range (cnt + 1)).map fun q =>
      (xs.set cnt (ws[j] &&& ~~~1#32))[q]?.getD 0#32) =
      ((List.range cnt).map fun q => xs[q]?.getD 0#32) ++ [ws[j] &&& ~~~1#32] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun q hq => ?_
      rw [List.mem_range] at hq
      rw [List.getElem?_set_ne (by omega)]
    · rw [List.getElem?_set_self hlen, Option.getD_some]
  have hR : (((List.range (j + 1)).filter (· ≠ i)).map fun q => ws[q]?.getD 0#32 &&& ~~~1#32) =
      (((List.range j).filter (· ≠ i)).map fun q => ws[q]?.getD 0#32 &&& ~~~1#32) ++
        [ws[j] &&& ~~~1#32] := by
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hd : decide (j ≠ i) = true := by simp [hne]
    rw [hd]; simp only [↓reduceIte, List.map_append, List.map_singleton]
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hL, hR]; exact hperm.append_right _

private theorem xorK_scr_drop_take_eq (scr tmps : List (BitVec 32)) (g k1 : Nat)
    (hlen : g + k1 ≤ scr.length) (htmpl : k1 ≤ tmps.length)
    (hcov : ∀ r < k1, scr[g + r]? = tmps[r]?) :
    (scr.drop g).take k1 = tmps.take k1 := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro q hq _
    simp only [List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : k1 ≤ scr.length - g)] at hq
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, ← Option.some_inj,
      ← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem (by omega)]
    exact hcov q hq

private theorem xorK_cap_ok {k : BitVec 32} {g_len g_cap : BitVec 64} {scratch_cap : Nat}
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ scratch_cap)
    (hsc : scratch_cap < 2 ^ 28)
    (hc : ¬g_cap.toNat < (g_len.toNat + k.toNat * ((k.toNat + 1) % 2 ^ 32)) % 2 ^ 64) :
    g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat := by
  have hk1 : (k.toNat + 1) % 2 ^ 32 = k.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  have hk_prod : k.toNat * (k.toNat + 1) ≤ 30 := by
    rcases (by omega : k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5) with h | h | h <;> simp [h]
  rw [hk1, Nat.mod_eq_of_lt (by omega)] at hc; omega

public theorem xorK_wvec_bounds {w3 : BitVec 32}
    {cur_vars max_vars wvec_len ws1_len trj_len : Nat}
    (hw3 : w3.toNat < 2 * cur_vars) (hcv : cur_vars ≤ max_vars)
    (hwvl : wvec_len = 4 * max_vars) (hws1l : ws1_len = 2 * max_vars)
    (htrjl : trj_len = 2 * max_vars) :
    (((w3 &&& ~~~1#32).setWidth 64 <<< 1#64) + 1#64).toNat < wvec_len ∧
    ((((w3 &&& ~~~1#32) ||| 1#32).setWidth 64 <<< 1#64) + 1#64).toNat < wvec_len ∧
    (((w3 &&& ~~~1#32) ^^^ 1#32).setWidth 64).toNat < ws1_len ∧
    ((((w3 &&& ~~~1#32) ||| 1#32) ^^^ 1#32).setWidth 64).toNat < ws1_len ∧
    ((((w3 &&& ~~~1#32) ^^^ 1#32).setWidth 64 <<< 1#64) + 1#64).toNat < wvec_len ∧
    (((((w3 &&& ~~~1#32) ||| 1#32) ^^^ 1#32).setWidth 64 <<< 1#64) + 1#64).toNat < wvec_len ∧
    ((w3 &&& ~~~1#32).setWidth 64).toNat < trj_len ∧
    (((w3 &&& ~~~1#32) ||| 1#32).setWidth 64).toNat < trj_len := by
  have hev := cg_bv32_and_not1_toNat w3
  have hpos : (w3 &&& ~~~1#32).toNat < 2 * cur_vars := by rw [hev]; omega
  have hor : ((w3 &&& ~~~1#32) ||| 1#32).toNat < 2 * cur_vars := by
    rw [show (w3 &&& ~~~1#32 ||| 1#32) = (w3 &&& ~~~1#32 ||| 1#32 &&& 1#32) from rfl,
      cg_bv32_even_or_bit_toNat]; omega
  have hx1 : ((w3 &&& ~~~1#32) ^^^ 1#32).toNat < 2 * cur_vars := by
    rw [cg_bv32_xor1_eq_litNeg]; exact cg_litNeg_lt_two_mul hpos
  have ho1 : (((w3 &&& ~~~1#32) ||| 1#32) ^^^ 1#32).toNat < 2 * cur_vars := by
    rw [cg_bv32_xor1_eq_litNeg]; exact cg_litNeg_lt_two_mul hor
  have hw1 : ∀ x : BitVec 32, x.toNat < 2 * cur_vars → (x.setWidth 64).toNat < ws1_len :=
    fun x hx => by rw [cg_bv_zext32_toNat]; omega
  have htr : ∀ x : BitVec 32, x.toNat < 2 * cur_vars → (x.setWidth 64).toNat < trj_len :=
    fun x hx => by rw [cg_bv_zext32_toNat]; omega
  have hstep : ∀ x : BitVec 32, x.toNat < 2 * cur_vars →
      ((x.setWidth 64 <<< 1#64) + 1#64).toNat < wvec_len := fun x hx => by
    have hsh : (x.setWidth 64 <<< 1#64).toNat = 2 * x.toNat := by
      change (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat
      rw [BitVec.toNat_shiftLeft, cg_bv_zext32_toNat, Nat.shiftLeft_eq, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hstep _ hpos, hstep _ hor, hw1 _ hx1, hw1 _ ho1, hstep _ hx1, hstep _ ho1,
    htr _ hpos, htr _ hor⟩

public theorem xorK_tmp_bounds {tmp ws2 : List (BitVec 32)} {k cur_vars : Nat}
    {mask : BitVec 32} (hcov : ∀ r < k, (tmp[r]?.getD 0#32).toNat =
      (ws2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1))
    (hws2 : ∀ j < k, (ws2[j]?.getD 0#32).toNat < 2 * cur_vars)
    (hnodup : ∀ a b, a < b → b < k →
      (ws2[a]?.getD 0#32).toNat / 2 ≠ (ws2[b]?.getD 0#32).toNat / 2) :
    (∀ j < k, (tmp[j]?.getD 0#32).toNat < 2 * cur_vars) ∧
      (∀ a b, a < b → b < k →
        (tmp[a]?.getD 0#32).toNat / 2 ≠ (tmp[b]?.getD 0#32).toNat / 2) := by
  have hbit : ∀ r, ((mask.toNat >>> r) &&& 1) = 0 ∨ ((mask.toNat >>> r) &&& 1) = 1 := fun r => by
    rw [Nat.and_one_is_mod]; exact Nat.mod_two_eq_zero_or_one _
  have hdiv : ∀ x m : Nat, (m = 0 ∨ m = 1) → (x ^^^ m) / 2 = x / 2 := fun x m hm => by
    rcases hm with rfl | rfl
    · simp
    · exact (cg_nat_xor1 x).1
  refine ⟨fun j hj => ?_, fun a b hab hbk => ?_⟩
  · rw [hcov j hj]
    rcases hbit j with h | h
    · simp [h, hws2 j hj]
    · rw [h]; exact cg_litNeg_lt_two_mul (hws2 j hj)
  · rw [hcov a (by omega), hcov b hbk, hdiv _ _ (hbit a), hdiv _ _ (hbit b)]
    exact hnodup a b hab hbk

private theorem xorK_emit_gate_post {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {ws2 scr0 scr5 scr_q tmp_s : List (BitVec 32)} {g_len g_cap k i scratch_cap tmp_len : Nat}
    {cur_g : BitVec 64} {kv neg_p lhs mword : BitVec 32}
    (hmax4 : 4 ≤ maxA) (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (hkcv : k ≤ cur_vars) (hkv : kv.toNat = k)
    (hi_lt : i < k) (hcg_eq : cur_g.toNat = g_len + i * (k + 1))
    (hcap_le : g_len + (i + 1) * (k + 1) ≤ g_cap) (hgcap : g_cap ≤ scratch_cap)
    (hsc : scratch_cap < 2 ^ 28)
    (hscr5l : scr5.length = scratch_cap) (hscrl_q : scr_q.length = scratch_cap)
    (htmpl_s : tmp_s.length = tmp_len) (hk1_le : k - 1 ≤ tmp_len)
    (hws2_lt : ∀ j < k, (ws2[j]?.getD 0#32).toNat < 2 * cur_vars)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k).map fun j => (ws2[j]?.getD 0#32).toNat) = true)
    (hnp_par : (neg_p &&& 1#32).toNat = (List.range k).foldl
      (fun acc j => acc ^^^ ((ws2[j]?.getD 0#32).toNat % 2)) 0)
    (hlhs : lhs = (ws2[i]?.getD 0#32 &&& ~~~1#32) ||| (1#32 ^^^ (neg_p &&& 1#32)))
    (hmword : mword = (1#32 <<< 28) ||| (kv - 1#32))
    (hpres5 : ∀ idx < g_len, scr5[idx]? = scr0[idx]?)
    (hpres5_hi : ∀ idx, g_cap ≤ idx → scr5[idx]? = scr0[idx]?)
    (hseq5 : CongGateSeqOk maxA F_cur cur_vars scr5 cur_g.toNat 0)
    (hpres_q : ∀ idx < cur_g.toNat + 2,
      scr_q[idx]? = ((scr5.set cur_g.toNat lhs).set (cur_g + 1#64).toNat mword)[idx]?)
    (hpres_q_hi : ∀ idx, g_cap ≤ idx →
      scr_q[idx]? = ((scr5.set cur_g.toNat lhs).set (cur_g + 1#64).toNat mword)[idx]?)
    (hcov_q : ∀ r < k - 1, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?)
    (hperm_all : List.Perm (tmp_s.take (k - 1))
      (((List.range k).filter (· ≠ i)).map fun q => ws2[q]?.getD 0#32 &&& ~~~1#32)) :
    (∀ idx < g_len, scr_q[idx]? = scr0[idx]?) ∧
    (∀ idx, g_cap ≤ idx → scr_q[idx]? = scr0[idx]?) ∧
      CongGateSeqOk maxA F_cur cur_vars scr_q (g_len + (i + 1) * (k + 1)) 0 := by
  have hcap_exp : g_len + i * (k + 1) + (k + 1) ≤ scratch_cap := by
    rw [Nat.add_mul, Nat.one_mul] at hcap_le; omega
  have hcg1_eq : (cur_g + 1#64).toNat = cur_g.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt]
    rw [hcg_eq]; omega
  have hdrop_s : (scr_q.drop (cur_g.toNat + 2)).take (k - 1) = tmp_s.take (k - 1) :=
    xorK_scr_drop_take_eq scr_q tmp_s (cur_g.toNat + 2) (k - 1)
      (by omega) (by omega) hcov_q
  have h0_scr : scr_q[cur_g.toNat]? = some lhs := by
    rw [hpres_q _ (by omega), List.getElem?_set_ne (by rw [hcg1_eq]; omega),
      List.getElem?_set_self (by omega)]
  have h1_scr : scr_q[cur_g.toNat + 1]? = some mword := by
    rw [hpres_q _ (by omega), ← hcg1_eq]
    exact List.getElem?_set_self (by rw [List.length_set, hscr5l, hcg1_eq]; omega)
  have hk_eq : kv = BitVec.ofNat 32 k := BitVec.eq_of_toNat_eq (by simp [hkv]; omega)
  have hmword_eq : mword = (1#32 <<< 28) ||| BitVec.ofNat 32 (k - 1) := by
    rw [hmword, hk_eq]
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> decide
  have hgate_at : CongGateAt maxA F_cur cur_vars scr_q (g_len + (i + 1) * (k + 1))
      cur_g.toNat := by
    have hext : cur_g.toNat + 2 + (k - 1) = g_len + (i + 1) * (k + 1) := by
      rw [hcg_eq, Nat.add_mul]; omega
    rw [← hext]
    refine xorK_emit_gateAt hmax4 hk3 hk5 hkcv (by omega) h0_scr h1_scr hmword_eq ?_ ?_ ?_
    · have hl_ws := hws2_lt i hi_lt
      have hm2 : (neg_p &&& 1#32).toNat = 0 ∨ (neg_p &&& 1#32).toNat = 1 := by
        rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
        exact Nat.mod_two_eq_zero_or_one _
      rcases hm2 with hnp_v | hnp_v
      · have h0' : neg_p &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq hnp_v
        rw [hlhs, h0', show (1#32 : BitVec 32) ^^^ 0#32 = 1#32 &&& 1#32 from by decide,
          cg_bv32_even_or_bit_toNat]; omega
      · have h1' : neg_p &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq hnp_v
        rw [hlhs, h1', show (1#32 : BitVec 32) ^^^ 1#32 = 0#32 from by decide, BitVec.or_zero,
          cg_bv32_and_not1_toNat]; omega
    · intro r hr
      have hr_lt : r < (tmp_s.take (k - 1)).length := by simp [List.length_take, htmpl_s]; omega
      have hrm : tmp_s[r]'(by rw [htmpl_s]; omega) ∈ tmp_s.take (k - 1) := by
        rw [← List.getElem_take (i := r) (h := hr_lt)]; exact List.getElem_mem _
      have hm2 := hperm_all.mem_iff.mp hrm
      rw [List.mem_map] at hm2
      obtain ⟨u, hu, hu_eq⟩ := hm2
      rw [List.mem_filter, List.mem_range] at hu
      refine ⟨ws2[u]?.getD 0#32 &&& ~~~1#32, ?_, ?_, ?_⟩
      · rw [hcov_q r hr, List.getElem?_eq_getElem (by rw [htmpl_s]; omega), hu_eq]
      · intro hsent
        have h1bit := congrArg (· &&& 1#32) hsent
        rw [BitVec.and_assoc] at h1bit
        have hmask0 : (~~~(1#32 : BitVec 32) &&& 1#32) = 0#32 := by decide
        have hmask1 : (0xFFFFFFFF#32 &&& (1#32 : BitVec 32)) = 1#32 := by decide
        rw [hmask0, BitVec.and_zero, hmask1] at h1bit
        exact absurd h1bit (by decide)
      · rw [cg_bv32_and_not1_toNat]; have := hws2_lt u hu.1; omega
    · rw [hdrop_s, hlhs]; exact xorK_gateK_def hi_lt hodd hnp_par hperm_all
  refine ⟨fun idx hidx => ?_, fun idx hidx => ?_, ?_⟩
  · rw [hpres_q idx (by omega), List.getElem?_set_ne (by rw [hcg1_eq]; omega),
      List.getElem?_set_ne (by omega)]
    exact hpres5 idx hidx
  · have hcur_lt : cur_g.toNat + 2 ≤ g_cap := by
      rw [hcg_eq]; rw [Nat.add_mul] at hcap_le; omega
    rw [hpres_q_hi idx hidx, List.getElem?_set_ne (by rw [hcg1_eq]; omega),
      List.getElem?_set_ne (by omega)]
    exact hpres5_hi idx hidx
  · refine congGateSeqOk_append_gate (g_len := cur_g.toNat) (scr := scr5) (scr' := scr_q)
      (fun idx hidx => ?_) hseq5 ?_ (by rw [hcg_eq, Nat.add_mul]; omega)
    · rw [hpres_q idx (by omega), List.getElem?_set_ne (by rw [hcg1_eq]; omega),
        List.getElem?_set_ne (by omega)]
    · have hstr_m : congGateStride mword = k - 1 := by
        rw [hmword_eq]; rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> decide
      exact .step hgate_at (by
        rw [h1_scr, Option.getD_some, hstr_m,
          show cur_g.toNat + 2 + (k - 1) = g_len + (i + 1) * (k + 1) by
            rw [hcg_eq, Nat.add_mul]; omega]
        exact .done)

public theorem xorK_distinct_j_step {ws : List (BitVec 32)} {j li : BitVec 32}
    (hjw : (j.setWidth 64).toNat < ws.length) (hj_lt : j.toNat < ws.length)
    (hdist : ∀ a < j.toNat, (ws[a]?.getD 0#32).toNat / 2 ≠ li.toNat / 2)
    (hc : (ws[(j.setWidth 64).toNat]'hjw >>> (1 : BitVec 32)) ≠ li >>> (1 : BitVec 32)) :
    ∀ a < j.toNat + 1, (ws[a]?.getD 0#32).toNat / 2 ≠ li.toNat / 2 := fun a ha => by
  by_cases haj : a = j.toNat
  · subst haj
    have hlj : (ws[(j.setWidth 64).toNat]'hjw).toNat / 2 =
        (ws[j.toNat]?.getD 0#32).toNat / 2 := by
      rw [wt_list_getElem_congr hjw (cg_bv_zext32_toNat j),
        List.getElem?_eq_getElem hj_lt, Option.getD_some]
    intro heq; apply hc; apply BitVec.eq_of_toNat_eq
    change (ws[(j.setWidth 64).toNat]'hjw >>> (1 : Nat)).toNat = (li >>> (1 : Nat)).toNat
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, hlj, heq]
  · exact hdist a (by omega)

public theorem xorK_distinct_i_step {ws : List (BitVec 32)} {i : BitVec 32}
    (hiw : (i.setWidth 64).toNat < ws.length) (hi_lt : i.toNat < ws.length)
    (hdi : ∀ a b, a < b → b < i.toNat →
      (ws[a]?.getD 0#32).toNat / 2 ≠ (ws[b]?.getD 0#32).toNat / 2)
    (hdj : ∀ a < i.toNat,
      (ws[a]?.getD 0#32).toNat / 2 ≠ (ws[(i.setWidth 64).toNat]'hiw).toNat / 2) :
    ∀ a b, a < b → b < i.toNat + 1 →
      (ws[a]?.getD 0#32).toNat / 2 ≠ (ws[b]?.getD 0#32).toNat / 2 := fun a b hab hbi => by
  by_cases hbi' : b = i.toNat
  · subst hbi'
    have hli : ws[(i.setWidth 64).toNat]'hiw = ws[i.toNat]?.getD 0#32 := by
      rw [wt_list_getElem_congr hiw (cg_bv_zext32_toNat i),
        List.getElem?_eq_getElem hi_lt, Option.getD_some]
    rw [← hli]; exact hdj a hab
  · exact hdi a b hab (by omega)

public theorem xorK_tmp_set_step {tmp_q ws2 : List (BitVec 32)} {q mask val : BitVec 32}
    (hq_tmp : (q.setWidth 64).toNat < tmp_q.length)
    (hval : val.toNat = (ws2[q.toNat]?.getD 0#32).toNat ^^^ ((mask.toNat >>> q.toNat) &&& 1))
    (hcov : ∀ r < q.toNat, (tmp_q[r]?.getD 0#32).toNat =
      (ws2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1)) :
    ∀ r < q.toNat + 1, ((tmp_q.set (q.setWidth 64).toNat val)[r]?.getD 0#32).toNat =
      (ws2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1) := fun r hr => by
  by_cases hrq : r = q.toNat
  · subst hrq; rw [cg_bv_zext32_toNat] at hq_tmp ⊢
    rw [List.getElem?_set_self hq_tmp, Option.getD_some, hval]
  · rw [List.getElem?_set_ne (by rw [cg_bv_zext32_toNat]; exact Ne.symm hrq)]
    exact hcov r (by omega)

public theorem xorK_clause_map_eq {tmp_q ws2 : List (BitVec 32)} {k mask : Nat}
    (hcov : ∀ r < k, (tmp_q[r]?.getD 0#32).toNat =
      (ws2[r]?.getD 0#32).toNat ^^^ ((mask >>> r) &&& 1)) :
    ((List.range k).map fun j => (tmp_q[j]?.getD 0#32).toNat) = xorKClause ws2 k mask := by
  apply List.ext_getElem (by simp [xorKClause])
  intro r hr _; simp only [List.length_map, List.length_range] at hr
  simp only [List.getElem_map, List.getElem_range, xorKClause]; exact hcov r hr

public theorem xorK_k4_gates {F_cur : List (List Nat)}
    {ws2 : List (BitVec 32)} {k len : Nat} (hk4 : k = 4)
    (hws2_lt : ∀ j < k, (ws2[j]?.getD 0#32).toNat < 2 * len)
    (hws_len : 4 ≤ ws2.length)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k).map fun j => (ws2[j]?.getD 0#32).toNat) = true) :
    let l := fun q (hq : q < 4) => (ws2[q]'(by omega)).toNat
    (l 0 (by omega) < 2 * len ∧ l 1 (by omega) < 2 * len ∧
     l 2 (by omega) < 2 * len ∧ l 3 (by omega) < 2 * len) ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg (l 0 (by omega)))
      [l 1 (by omega), l 2 (by omega), l 3 (by omega)] ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg (l 1 (by omega)))
      [l 0 (by omega), l 2 (by omega), l 3 (by omega)] ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg (l 2 (by omega)))
      [l 0 (by omega), l 1 (by omega), l 3 (by omega)] ∧
    XorListGateDef (cnfOfClauses F_cur) (litNeg (l 3 (by omega)))
      [l 0 (by omega), l 1 (by omega), l 2 (by omega)] := by
  have hws_idx : ∀ q (hq : q < 4),
      (ws2[q]'(by omega)) = ws2[q]?.getD 0#32 := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hodd4 : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → xorEvalList α
      [(ws2[0]?.getD 0#32).toNat, (ws2[1]?.getD 0#32).toNat,
       (ws2[2]?.getD 0#32).toNat, (ws2[3]?.getD 0#32).toNat] = true := fun α hα => by
    have h := hodd α hα; rwa [hk4] at h
  obtain ⟨hd0, hd1, hd2, hd3⟩ := xorK_gate4_defs hodd4
  dsimp only
  rw [hws_idx 0 (by omega), hws_idx 1 (by omega), hws_idx 2 (by omega), hws_idx 3 (by omega)]
  exact ⟨⟨hws2_lt 0 (by omega), hws2_lt 1 (by omega), hws2_lt 2 (by omega),
    hws2_lt 3 (by omega)⟩, hd0, hd1, hd2, hd3⟩

public theorem xorK_k35_q_step {scr_q scr_h tmp_s : List (BitVec 32)}
    {cur_g : BitVec 64} {g_cap k : Nat} {q : BitVec 32}
    (hq_tmp : (q.setWidth 64).toNat < tmp_s.length)
    (hq_nat : q.toNat < tmp_s.length)
    (hq_scr : (cur_g + 2#64 + q.setWidth 64).toNat < scr_q.length)
    (hcg_add : (cur_g + 2#64 + q.setWidth 64).toNat = cur_g.toNat + 2 + q.toNat)
    (hq_k : q.toNat < k - 1) (hk_cap : cur_g.toNat + 2 + (k - 1) ≤ g_cap)
    (hpres_q : ∀ idx < cur_g.toNat + 2, scr_q[idx]? = scr_h[idx]?)
    (hpres_q_hi : ∀ idx, g_cap ≤ idx → scr_q[idx]? = scr_h[idx]?)
    (hcov_q : ∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?) :
    let scr' := scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat
      (tmp_s[(q.setWidth 64).toNat]'hq_tmp)
    (∀ idx < cur_g.toNat + 2, scr'[idx]? = scr_h[idx]?) ∧
    (∀ idx, g_cap ≤ idx → scr'[idx]? = scr_h[idx]?) ∧
    (∀ r < q.toNat + 1, scr'[cur_g.toNat + 2 + r]? = tmp_s[r]?) := by
  refine ⟨fun idx hidx => ?_, fun idx hidx => ?_, fun r hr => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hpres_q idx hidx
  · rw [List.getElem?_set_ne (by omega)]; exact hpres_q_hi idx hidx
  · by_cases hrq : r = q.toNat
    · subst hrq; rw [← hcg_add, List.getElem?_set_self hq_scr,
        wt_list_getElem_congr hq_tmp (cg_bv_zext32_toNat q), List.getElem?_eq_getElem hq_nat]
    · rw [List.getElem?_set_ne (by omega)]; exact hcov_q r (by omega)

public theorem xorK_k35_post_ok {maxA cur_vars g_cap_n scratch_cap tmp_len : Nat}
    {F_cur : List (List Nat)} {ws2 scr0 scr5 scr_q tmp_j tmp_s : List (BitVec 32)}
    {g_len cur_g : BitVec 64} {k neg_p i q lhs mword : BitVec 32}
    (hmw : mword = (1#32 <<< 28) ||| (k - 1#32))
    (hmax4 : 4 ≤ maxA) (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ cur_vars)
    (hi_lt : i.toNat < k.toNat) (hcg_eq : cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1))
    (hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap_n) (hgcap : g_cap_n ≤ scratch_cap)
    (hsc : scratch_cap < 2 ^ 28)
    (hscr5l : scr5.length = scratch_cap) (hscrl_q : scr_q.length = scratch_cap)
    (htmpl_j : tmp_j.length = tmp_len) (htmpl_s : tmp_s.length = tmp_j.length)
    (hk1_le : k.toNat - 1 ≤ tmp_len) (hi_ws2 : (i.setWidth 64).toNat < ws2.length)
    (hws2_len : k.toNat ≤ ws2.length)
    (hws2_lt : ∀ j < k.toNat, (ws2[j]?.getD 0#32).toNat < 2 * cur_vars)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k.toNat).map fun j => (ws2[j]?.getD 0#32).toNat) = true)
    (hnp_par : (neg_p &&& 1#32).toNat = (List.range k.toNat).foldl
      (fun acc j => acc ^^^ ((ws2[j]?.getD 0#32).toNat % 2)) 0)
    (hlhs : lhs = (ws2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
      (1#32 ^^^ (neg_p &&& 1#32)))
    (hpres5 : ∀ idx < g_len.toNat, scr5[idx]? = scr0[idx]?)
    (hpres5_hi : ∀ idx, g_cap_n ≤ idx → scr5[idx]? = scr0[idx]?)
    (hseq5 : CongGateSeqOk maxA F_cur cur_vars scr5 cur_g.toNat 0)
    (hpres_q : ∀ idx < cur_g.toNat + 2,
      scr_q[idx]? = ((scr5.set cur_g.toNat lhs).set (cur_g + 1#64).toNat mword)[idx]?)
    (hpres_q_hi : ∀ idx, g_cap_n ≤ idx →
      scr_q[idx]? = ((scr5.set cur_g.toNat lhs).set (cur_g + 1#64).toNat mword)[idx]?)
    (hc_q : ¬q.toNat < (2 ^ 32 - (1 : BitVec 32).toNat + k.toNat) % 2 ^ 32)
    (hq_le : q.toNat ≤ k.toNat - 1)
    (hcov_q : ∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?)
    (hperm_s : List.Perm (tmp_s.take (k - 1#32).toNat) (tmp_j.take (k - 1#32).toNat))
    (hperm_j : List.Perm ((List.range (k.toNat - 1)).map fun q => tmp_j[q]?.getD 0#32)
      (((List.range k.toNat).filter (· ≠ i.toNat)).map fun q => ws2[q]?.getD 0#32 &&& ~~~1#32)) :
    (cur_g + 2#64 + (k - 1#32).setWidth 64).toNat =
      g_len.toNat + (i.toNat + 1) * (k.toNat + 1) ∧
    (∀ idx < g_len.toNat, scr_q[idx]? = scr0[idx]?) ∧
    (∀ idx, g_cap_n ≤ idx → scr_q[idx]? = scr0[idx]?) ∧
    CongGateSeqOk maxA F_cur cur_vars scr_q
      (cur_g + 2#64 + (k - 1#32).setWidth 64).toNat 0 := by
  have hkm1 : (k - 1#32).toNat = k.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ k.toNat; omega))]; rfl
  have hkm1_alt : (2 ^ 32 - (1 : BitVec 32).toNat + k.toNat) % 2 ^ 32 = k.toNat - 1 := by
    have hsub : 2 ^ 32 - (1 : BitVec 32).toNat + k.toNat = 2 ^ 32 + (k.toNat - 1) := by
      have : (1 : BitVec 32).toNat = 1 := rfl; omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hq_eq : q.toNat = k.toNat - 1 := by omega
  have hi_mul0 : i.toNat * (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmul_bd : (i.toNat + 1) * (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hadd_eq : (i.toNat + 1) * (k.toNat + 1) = i.toNat * (k.toNat + 1) + (k.toNat + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hcap_step : g_len.toNat + (i.toNat + 1) * (k.toNat + 1) ≤ g_cap_n := by omega
  have hcgr_eq : (cur_g + 2#64 + (k - 1#32).setWidth 64).toNat =
      g_len.toNat + (i.toNat + 1) * (k.toNat + 1) := by
    have hcg2_eq : (cur_g + 2#64).toNat = cur_g.toNat + 2 := by
      rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hcg2_eq, cg_bv_zext32_toNat, hkm1, Nat.mod_eq_of_lt (by omega)]; omega
  have hlhs_eq : lhs = (ws2[i.toNat]?.getD 0#32 &&& ~~~1#32) ||| (1#32 ^^^ (neg_p &&& 1#32)) := by
    have hli : ws2[(i.setWidth 64).toNat]'hi_ws2 = ws2[i.toNat]?.getD 0#32 := by
      rw [wt_list_getElem_congr hi_ws2 (cg_bv_zext32_toNat i),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hlhs, hli]
  have htake : tmp_j.take (k.toNat - 1) =
      (List.range (k.toNat - 1)).map fun q => tmp_j[q]?.getD 0#32 :=
    xorK_take_eq_range_map tmp_j (k.toNat - 1) (by omega)
  have hperm_j' : List.Perm (tmp_j.take (k - 1#32).toNat)
      (((List.range k.toNat).filter (· ≠ i.toNat)).map fun q => ws2[q]?.getD 0#32 &&& ~~~1#32) := by
    rw [hkm1, htake]; exact hperm_j
  have hperm_all : List.Perm (tmp_s.take (k.toNat - 1))
      (((List.range k.toNat).filter (· ≠ i.toNat)).map fun q => ws2[q]?.getD 0#32 &&& ~~~1#32) := by
    rw [← hkm1]; exact hperm_s.trans hperm_j'
  have ⟨hpres_next, hpres_hi_next, hseq_next⟩ := xorK_emit_gate_post hmax4 hk3 hk5 hkcv rfl hi_lt
    hcg_eq hcap_step hgcap hsc hscr5l hscrl_q (by omega) (by omega) hws2_lt hodd hnp_par
    hlhs_eq hmw hpres5 hpres5_hi hseq5 hpres_q hpres_q_hi
    (fun r hr => hcov_q r (by omega)) hperm_all
  exact ⟨hcgr_eq, hpres_next, hpres_hi_next, by rwa [hcgr_eq]⟩

private theorem xorK_k4_pre_steps {maxA cur_vars : Nat} {F_cur : List (List Nat)}
    {g_len g_cap : BitVec 64} {scr0 scr1 scr2 scr3 scr4 : List (BitVec 32)}
    (hl1' : scr1.length = scr0.length)
    (hl2' : scr2.length = scr1.length) (hl3' : scr3.length = scr2.length)
    (hl4' : scr4.length = scr3.length)
    (hgp : g_len.toNat + 20 ≤ g_cap.toNat) (hg20 : (g_len + 20#64).toNat = g_len.toNat + 20)
    (hp1 : ∀ idx < g_len.toNat, scr1[idx]? = scr0[idx]?)
    (hp2 : ∀ idx < g_len.toNat + 5, scr2[idx]? = scr1[idx]?)
    (hp3 : ∀ idx < g_len.toNat + 10, scr3[idx]? = scr2[idx]?)
    (hp4 : ∀ idx < g_len.toNat + 15, scr4[idx]? = scr3[idx]?)
    (hp1_hi : ∀ idx, g_cap.toNat ≤ idx → scr1[idx]? = scr0[idx]?)
    (hp2_hi : ∀ idx, g_cap.toNat ≤ idx → scr2[idx]? = scr1[idx]?)
    (hp3_hi : ∀ idx, g_cap.toNat ≤ idx → scr3[idx]? = scr2[idx]?)
    (hp4_hi : ∀ idx, g_cap.toNat ≤ idx → scr4[idx]? = scr3[idx]?)
    (hs4_seq : CongGateSeqOk maxA F_cur cur_vars scr4 (g_len.toNat + 15 + 5) 0) :
    scr4.length = scr0.length ∧
    g_len.toNat ≤ (g_len + 20#64).toNat ∧ (g_len + 20#64).toNat ≤ g_cap.toNat ∧
    (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scr4[idx]? = scr0[idx]?) ∧
    CongGateSeqOk maxA F_cur cur_vars scr4 (g_len + 20#64).toNat 0 :=
  ⟨by rw [hl4', hl3', hl2', hl1'], by omega, by omega,
    fun idx hidx => by
      rw [hp4 idx (by omega), hp3 idx (by omega), hp2 idx (by omega), hp1 idx hidx],
    fun idx hidx => by rw [hp4_hi idx hidx, hp3_hi idx hidx, hp2_hi idx hidx, hp1_hi idx hidx],
    by rw [hg20, show g_len.toNat + 20 = g_len.toNat + 15 + 5 by omega]; exact hs4_seq⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
