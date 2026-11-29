module
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpFwdSubsume0
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.ControlComb

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

public section

/-! ### Shared pure BitVec, clause, and layout helpers -/

private theorem bv32_and1_eq0_iff (x : BitVec 32) : x &&& 1#32 = 0#32 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h; have h0 := congrArg BitVec.toNat h; rw [BitVec.toNat_and] at h0
    simp only [BitVec.toNat_ofNat] at h0; rwa [Nat.and_one_is_mod] at h0
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat]; rw [Nat.and_one_is_mod]; exact h

private theorem bv32_or1_eq_xor1 (x : BitVec 32) (hx : x &&& 1#32 = 0#32) :
    x ||| 1#32 = x ^^^ 1#32 := by
  have hx0 : x.toNat % 2 = 0 := (bv32_and1_eq0_iff x).mp hx
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_xor]; rcases i with _ | i
  · simp [BitVec.getElem_eq_testBit_toNat, hx0]
  · simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero i))]

private theorem u64_pack32_hi (a b : BitVec 32) :
    ((BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) >>> 32).toNat = a.toNat := by
  have heq :
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) >>> 32 = BitVec.setWidth 64 a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, show i + 32 < 64 by omega, show ¬(i + 32 < 32) by omega, hi, Nat.add_comm]
    · simp [BitVec.getLsbD_of_ge a i (by omega), hi]
  rw [heq, bv_zext32_toNat]

private theorem u64_pack32_lo (a b : BitVec 32) :
    ((BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) &&& 4294967295#64).toNat =
      b.toNat := by
  have heq :
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) &&& 4294967295#64 =
        BitVec.setWidth 64 b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (4294967295#64 : BitVec 64).getLsbD i = decide (i < 32) := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hm]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · simp [h32, hi, BitVec.getLsbD_of_ge b i (by omega)]
  rw [heq, bv_zext32_toNat]

private theorem u64_trunc_shr32 (w : BitVec 64) :
    (BitVec.setWidth 32 (w >>> 32#64)).toNat = (w >>> 32).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (show w.toNat >>> 32 < 2 ^ 32 by
    rw [Nat.shiftRight_eq_div_pow]; have := w.isLt; omega)

private theorem u64_trunc_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w).toNat = (w &&& 4294967295#64).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  have h1 : (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem sortedRange64_sub {xs : List (BitVec 64)} {lo hi m : Nat}
    (hs : SortedRange64 xs 0 m) (_hlo : lo ≤ hi) (hhi : hi ≤ m) : SortedRange64 xs lo hi :=
  fun i j _ hij _ => hs i j (by omega) hij (by omega)

private theorem cnf_clause_three_eval {f : Std.Sat.CNF Nat} {a b c : Nat}
    (h : f.EntailsClause (cnfClause [a, b, c]))
    {α : Nat → Bool} (hα : Std.Sat.CNF.Sat α f) :
    evalLitVal α a = true ∨ evalLitVal α b = true ∨ evalLitVal α c = true := by
  rw [Std.Sat.CNF.entails_clause_def] at h
  have hs := h α hα; rw [Std.Sat.CNF.Clause.sat_iff_exists_mem_eq] at hs
  rcases hs with ⟨⟨v, pol⟩, hmem, heq⟩
  have hmem' : (v, pol) ∈ Std.Sat.CNF.Clause.literals (cnfClause [a, b, c]) := hmem
  rw [cnfClause, Std.Sat.CNF.Clause.literals_ofLiterals] at hmem'
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem'
  rcases hmem' with ⟨l, hl, hpair⟩; cases hpair
  rcases hl with rfl | rfl | rfl
  · exact Or.inl (by simp only [evalLitVal] at *; rw [heq]; cases litSign l <;> decide)
  · exact Or.inr (Or.inl (by simp only [evalLitVal] at *; rw [heq]; cases litSign l <;> decide))
  · exact Or.inr (Or.inr (by simp only [evalLitVal] at *; rw [heq]; cases litSign l <;> decide))

private theorem condEqElemOk_of_clauses {F_cur : List (List Nat)} {cv lit : Nat}
    {a b : BitVec 32} (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hab : a.toNat / 2 ≠ b.toNat / 2) (hal : a.toNat / 2 ≠ lit / 2)
    (hbl : b.toNat / 2 ≠ lit / 2)
    (hc1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, a.toNat, litNeg b.toNat]))
    (hc2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, litNeg a.toNat, b.toNat])) :
    CondEqElemOk F_cur cv lit (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) := by
  simp only [CondEqElemOk, u64_pack32_hi, u64_pack32_lo]; exact ⟨ha, hb, hab, hal, hbl, hc1, hc2⟩

private theorem cnf_swap23 {f : Std.Sat.CNF Nat} {a b c : Nat}
    (hc : f.EntailsClause (cnfClause [a, b, c])) : f.EntailsClause (cnfClause [a, c, b]) :=
  entails_perm_clause (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp) hc

private theorem condEqElemOk_flip {F_cur : List (List Nat)} {cv lit : Nat}
    {a b : BitVec 32} (hw : CondEqElemOk F_cur cv lit
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b)) :
    CondEqElemOk F_cur cv lit
      (BitVec.setWidth 64 (b ^^^ 1#32) <<< 32 ||| BitVec.setWidth 64 (a ^^^ 1#32)) := by
  simp only [CondEqElemOk, u64_pack32_hi, u64_pack32_lo] at hw ⊢
  rcases hw with ⟨ha, hb, hab, hal, hbl, hc1, hc2⟩
  refine ⟨bv32_xor1_lt_even hb, bv32_xor1_lt_even ha, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv32_xor1_eq_litNeg, bv32_xor1_eq_litNeg, litNeg_div2, litNeg_div2]
    exact fun h => hab h.symm
  · rw [bv32_xor1_eq_litNeg, litNeg_div2]; exact hbl
  · rw [bv32_xor1_eq_litNeg, litNeg_div2]; exact hal
  · rw [bv32_xor1_eq_litNeg, bv32_xor1_eq_litNeg, litNeg_litNeg]; exact cnf_swap23 hc1
  · rw [bv32_xor1_eq_litNeg, bv32_xor1_eq_litNeg, litNeg_litNeg]; exact cnf_swap23 hc2

private theorem condEqElemOk_swap {F_cur : List (List Nat)} {cv lit : Nat}
    {a b : BitVec 32} (hw : CondEqElemOk F_cur cv lit
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b)) :
    CondEqElemOk F_cur cv lit (BitVec.setWidth 64 b <<< 32 ||| BitVec.setWidth 64 a) := by
  simp only [CondEqElemOk, u64_pack32_hi, u64_pack32_lo] at hw ⊢
  rcases hw with ⟨ha, hb, hab, hal, hbl, hc1, hc2⟩
  exact ⟨hb, ha, fun h => hab h.symm, hbl, hal, cnf_swap23 hc2, cnf_swap23 hc1⟩

private theorem condEqElemOk_emit2 {F_cur : List (List Nat)} {cv lit : Nat}
    {a b v520 v12 : BitVec 32}
    (hv12_even : v12 &&& 1#32 = 0#32) (hv520 : v520 = v12 ||| 1#32) (ha : a = v12)
    (hw1 : CondEqElemOk F_cur cv lit
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b)) :
    CondEqElemOk F_cur cv lit
      (BitVec.setWidth 64 (if b &&& 1#32 ≠ 0#32 then b ^^^ 1#32 else b) <<< 32 |||
        BitVec.setWidth 64 (if b &&& 1#32 ≠ 0#32 then v520 else v12)) := by
  by_cases h : b &&& 1#32 ≠ 0#32
  · have hneg : v520 = a ^^^ 1#32 := by rw [hv520, ha, bv32_or1_eq_xor1 v12 hv12_even]
    have h1 : (if b &&& 1#32 ≠ 0#32 then b ^^^ 1#32 else b) = b ^^^ 1#32 := by simp [h]
    have h2 : (if b &&& 1#32 ≠ 0#32 then v520 else v12) = v520 := by simp [h]
    rw [h1, h2, hneg]; exact condEqElemOk_flip hw1
  · have h1 : (if b &&& 1#32 ≠ 0#32 then b ^^^ 1#32 else b) = b := by simp [h]
    have h2 : (if b &&& 1#32 ≠ 0#32 then v520 else v12) = v12 := by simp [h]
    rw [h1, h2, ← ha]; exact condEqElemOk_swap hw1

/-! ### `extract_condeq_m7` invariants & loop helpers -/

private def ExtractCondeqOuterInv (F_cur : List (List Nat)) (cur_vars lit : Nat)
    (cb ceq cap : BitVec 64) (cb_xs : List (BitVec 64)) (m : BitVec 64)
    (R : Mem 64 → Prop) (u i : BitVec 64) (mem : Mem 64) : Prop :=
  ∃ ceq_c,
    u.toNat ≤ cap.toNat ∧
      i.toNat ≤ m.toNat ∧
      ceq_c.length = cap.toNat ∧
      (∀ k, k < u.toNat → CondEqElemOk F_cur cur_vars lit (ceq_c[k]?.getD 0#64)) ∧
      (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem

private def ExtractCondeqRunInv (cb_xs : List (BitVec 64)) (m : BitVec 64)
    (target : BitVec 32) (lo j : BitVec 64) : Prop :=
  lo.toNat ≤ j.toNat ∧ j.toNat ≤ m.toNat ∧
    ∀ t, lo.toNat ≤ t → t < j.toNat → (cb_xs[t]?.getD 0#64 >>> 32).toNat = target.toNat

private def ExtractCondeqScanInv (F_cur : List (List Nat)) (cur_vars lit : Nat)
    (cb ceq cap : BitVec 64) (cb_xs : List (BitVec 64)) (lo hi : BitVec 64)
    (R : Mem 64 → Prop) (u idx : BitVec 64) (mem : Mem 64) : Prop :=
  ∃ ceq_c,
    u.toNat ≤ cap.toNat ∧
      lo.toNat ≤ idx.toNat ∧ idx.toNat ≤ hi.toNat ∧
      ceq_c.length = cap.toNat ∧
      (∀ k, k < u.toNat → CondEqElemOk F_cur cur_vars lit (ceq_c[k]?.getD 0#64)) ∧
      (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem

private def ExtractCondeqDedupInv (F_cur : List (List Nat)) (cur_vars lit : Nat)
    (cb ceq cap : BitVec 64) (cb_xs : List (BitVec 64)) (u : BitVec 64)
    (R : Mem 64 → Prop) (v10 v11 : BitVec 64) (mem : Mem 64) : Prop :=
  ∃ ceq_c,
    1 ≤ v10.toNat ∧ v10.toNat ≤ v11.toNat ∧
      v11.toNat ≤ u.toNat ∧ u.toNat ≤ cap.toNat ∧
      ceq_c.length = cap.toNat ∧
      (∀ k, k < u.toNat → CondEqElemOk F_cur cur_vars lit (ceq_c[k]?.getD 0#64)) ∧
      (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem

private theorem extract_condeq_emit_le_ok {F_cur : List (List Nat)} {cv lit : Nat}
    {cb_xs : List (BitVec 64)} {v12 v520 : BitVec 32} {idx1 idx2 : Nat}
    (hidx1 : idx1 < cb_xs.length)
    (hbin1 : CondBinElemOk F_cur cv lit (cb_xs[idx1]?.getD 0#64))
    (hbin2 : CondBinElemOk F_cur cv lit (cb_xs[idx2]?.getD 0#64))
    (hv12_even : v12 &&& 1#32 = 0#32) (hv520 : v520 = v12 ||| 1#32)
    (hhi1 : (cb_xs[idx1]?.getD 0#64 >>> 32).toNat = v12.toNat)
    (hkey2 : cb_xs[idx2]? = some (BitVec.setWidth 64 v520 <<< 32 |||
      BitVec.setWidth 64 (BitVec.setWidth 32 cb_xs[idx1] ^^^ 1#32))) :
    let nb := BitVec.setWidth 32 cb_xs[idx1] ^^^ 1#32
    CondEqElemOk F_cur cv lit (BitVec.setWidth 64 v12 <<< 32 ||| BitVec.setWidth 64 nb) := by
  intro nb; have h1 := hbin1; have h2 := hbin2; simp only [CondBinElemOk] at h1 h2
  rw [List.getElem?_eq_getElem hidx1, Option.getD_some] at h1 hhi1
  rw [hkey2, Option.getD_some, u64_pack32_hi, u64_pack32_lo] at h2
  have hb_eq : (BitVec.setWidth 32 cb_xs[idx1]).toNat = (cb_xs[idx1] &&& 4294967295#64).toNat :=
    u64_trunc_toNat _
  refine condEqElemOk_of_clauses (by rw [← hhi1]; exact h1.1) h2.2.1
    (by rw [← hhi1, bv32_xor1_eq_litNeg, litNeg_div2, hb_eq]; exact h1.2.2.1)
    (by rw [← hhi1]; exact h1.2.2.2.1)
    (by rw [bv32_xor1_eq_litNeg, litNeg_div2, hb_eq]; exact h1.2.2.2.2.1) ?_ ?_
  · rw [bv32_xor1_eq_litNeg, litNeg_litNeg, ← hhi1, hb_eq]; exact h1.2.2.2.2.2
  · have hneg : v520.toNat = litNeg v12.toNat := by
      rw [hv520, bv32_or1_eq_xor1 v12 hv12_even, bv32_xor1_eq_litNeg]
    rw [← hneg]; exact h2.2.2.2.2.2

private theorem extract_condeq_emit_gt_ok {F_cur : List (List Nat)} {cv lit : Nat}
    {cb_xs : List (BitVec 64)} {v12 v520 : BitVec 32} {idx1 idx2 : Nat}
    (hidx1 : idx1 < cb_xs.length)
    (hbin1 : CondBinElemOk F_cur cv lit (cb_xs[idx1]?.getD 0#64))
    (hbin2 : CondBinElemOk F_cur cv lit (cb_xs[idx2]?.getD 0#64))
    (hv12_even : v12 &&& 1#32 = 0#32) (hv520 : v520 = v12 ||| 1#32)
    (hhi1 : (cb_xs[idx1]?.getD 0#64 >>> 32).toNat = v520.toNat)
    (hkey2 : cb_xs[idx2]? = some (BitVec.setWidth 64 v12 <<< 32 |||
      BitVec.setWidth 64 (BitVec.setWidth 32 cb_xs[idx1] ^^^ 1#32))) :
    let c := BitVec.setWidth 32 cb_xs[idx1]
    CondEqElemOk F_cur cv lit (BitVec.setWidth 64 v12 <<< 32 ||| BitVec.setWidth 64 c) := by
  intro c; have h1 := hbin1; have h2 := hbin2; simp only [CondBinElemOk] at h1 h2
  rw [List.getElem?_eq_getElem hidx1, Option.getD_some] at h1 hhi1
  rw [hkey2, Option.getD_some, u64_pack32_hi, u64_pack32_lo] at h2
  have hc_eq : c.toNat = (cb_xs[idx1] &&& 4294967295#64).toNat := u64_trunc_toNat _
  have hneg : v520.toNat = litNeg v12.toNat := by
    rw [hv520, bv32_or1_eq_xor1 v12 hv12_even, bv32_xor1_eq_litNeg]
  refine condEqElemOk_of_clauses h2.1 (by rw [hc_eq]; exact h1.2.1)
    (by rw [← litNeg_div2 v12.toNat, ← hneg, ← hhi1, hc_eq]; exact h1.2.2.1)
    h2.2.2.2.1 (by rw [hc_eq]; exact h1.2.2.2.2.1) ?_ ?_
  · rw [← bv32_xor1_eq_litNeg]; exact h2.2.2.2.2.2
  · rw [← hneg, ← hhi1, hc_eq]; exact h1.2.2.2.2.2

private theorem extract_condeq_scan_step_mem {F_cur : List (List Nat)} {cv lit : Nat}
    {cb ceq cap : BitVec 64} {cb_xs ceq_c : List (BitVec 64)} {R : Mem 64 → Prop}
    {u lo idx hi : BitVec 64} {mem : Mem 64} {w1 w2 : BitVec 64}
    (hcap_lt : cap.toNat < 2 ^ 61) (hadd2 : u.toNat + 2 ≤ cap.toNat)
    (hlo_idx : lo.toNat ≤ (idx + 1#64).toNat) (hidx_hi : (idx + 1#64).toNat ≤ hi.toNat)
    (hlen : ceq_c.length = cap.toNat)
    (hok : ∀ k, k < u.toNat → CondEqElemOk F_cur cv lit (ceq_c[k]?.getD 0#64))
    (hw1 : CondEqElemOk F_cur cv lit w1) (hw2 : CondEqElemOk F_cur cv lit w2)
    (hmem : (array64 cb cb_xs ⋆
      array64 ceq ((ceq_c.set u.toNat w1).set (u.toNat + 1) w2) ⋆ R) mem) :
    ExtractCondeqScanInv F_cur cv lit cb ceq cap cb_xs lo hi R
      (u + 2#64) (idx + 1#64) mem := by
  have hu2 : (u + 2#64).toNat = u.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨(ceq_c.set u.toNat w1).set (u.toNat + 1) w2, by omega, hlo_idx, hidx_hi,
    by simp [hlen], fun k hk => ?_, hmem⟩
  rw [hu2] at hk
  have hu1_lt : u.toNat + 1 < (ceq_c.set u.toNat w1).length := by simp [hlen]; omega
  by_cases hk2 : k = u.toNat + 1
  · subst hk2; rw [List.getElem?_set_self hu1_lt, Option.getD_some]; exact hw2
  · rw [List.getElem?_set_ne (by omega)]; by_cases hk1 : k = u.toNat
    · subst hk1; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hw1
    · rw [List.getElem?_set_ne (by omega)]; exact hok k (by omega)

private theorem extract_condeq_sort_ok {F_cur : List (List Nat)} {cv lit u : Nat}
    {ceq0 ceq_s : List (BitVec 64)}
    (hok : ∀ k, k < u → CondEqElemOk F_cur cv lit (ceq0[k]?.getD 0#64))
    (hperm : ∀ k, k < u → ∃ j, j < u ∧ ceq_s[k]? = ceq0[j]?) :
    ∀ k, k < u → CondEqElemOk F_cur cv lit (ceq_s[k]?.getD 0#64) := by
  intro k hk; rcases hperm k hk with ⟨j, hj, heq⟩; rw [heq]; exact hok j hj

private theorem extract_condeq_dedup_set {F_cur : List (List Nat)} {cv lit u cap : Nat}
    {ceq_c : List (BitVec 64)} {v10 v11 : Nat}
    (hv10_lt : v10 < u) (hv11_lt : v11 < u) (_hu_le : u ≤ cap) (hlen : ceq_c.length = cap)
    (hok : ∀ k, k < u → CondEqElemOk F_cur cv lit (ceq_c[k]?.getD 0#64)) :
    (ceq_c.set v10 (ceq_c[v11]'(by omega))).length = cap ∧
      ∀ k, k < u → CondEqElemOk F_cur cv lit
        (((ceq_c.set v10 (ceq_c[v11]'(by omega)))[k]?).getD 0#64) := by
  refine ⟨by simp [hlen], fun k hk => ?_⟩
  by_cases hkv : k = v10
  · subst hkv; rw [List.getElem?_set_self (by omega), Option.getD_some]
    have := hok v11 hv11_lt; rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  · rw [List.getElem?_set_ne (by omega)]; exact hok k hk

/-! ### `full_cong_extract_condeq_m7_wp` -/

theorem full_cong_extract_condeq_m7_wp (Γ : Env)
    (hBs : Γ.Has "full_cong_bsearch_u64_m7" Spec.fullCongBsearchU64M7Spec)
    (hSort : Γ.Has "full_cong_u64_sort_m7" Spec.fullCongU64SortM7Spec) :
    ∀ a m Q X, Spec.fullCongExtractCondeqM7Spec a m Q X →
      Func.wp Γ full_cong_extract_condeq_m7_body a m Q X := by
  rintro ⟨cb, m, ceq, cap, ⟨⟩⟩ mem0 Q X
    ⟨F_cur, cur_vars, lit, cb_xs, ceq0, R, hm_le, hcb_len, hsorted, hbins,
      hceq0_len, hcap_lt, hmem0, hQ⟩
  c0_hsteps_nogrp
  refine wp_loop_inv
    (Inv := fun (u, i, ()) mem =>
      ExtractCondeqOuterInv F_cur cur_vars lit cb ceq cap cb_xs m R u i mem)
    (μ := fun (_, i, ()) _ => m.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps!
      exact hJ (0#64, 0#64, ()) mem0 ⟨ceq0, Nat.zero_le _, Nat.zero_le _, hceq0_len,
        fun _ hk => absurd hk (Nat.not_lt_zero _), hmem0⟩)
    (fun J ⟨u, i, ⟨⟩⟩ mg ⟨ceq_c, hu_le, hi_le, hceq_len, hok, hmg⟩ ih => ?_)
  c0_hsteps_nogrp
  c0_hsplit
  · have hi_lt : i.toNat < m.toNat := hc
    have hi_cb : i.toNat < cb_xs.length := Nat.lt_of_lt_of_le hi_lt hm_le
    c0_hsteps_nogrp
    refine wp_join_group
      (fun (u', i', ()) mem' =>
        i.toNat < i'.toNat ∧
          ExtractCondeqOuterInv F_cur cur_vars lit cb ceq cap cb_xs m R u' i' mem')
      (fun J13 ⟨u', i', ⟨⟩⟩ mem' ⟨hlt, hinv'⟩ => by
        c0_hsteps!; exact ih (u', i', ()) mem' (by dsimp only; omega) hinv')
      (fun J13 hJ13 => ?_)
    c0_hsteps_nogrp
    c0_hsplit
    · have hi1_lt : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt (by omega)
      c0_hsteps_nogrp
      refine wp_loop_inv
        (Inv := fun (j, ()) mem' =>
          i.toNat < j.toNat ∧ j.toNat ≤ m.toNat ∧
            (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem')
        (μ := fun (j, ()) _ => m.toNat - j.toNat)
        (fun J517 hJ517 => by c0_hsteps!; exact hJ517 (i + 1#64, ()) mg ⟨by omega, by omega, hmg⟩)
        (fun J517 ⟨j, ⟨⟩⟩ mj ⟨hij_lt, hj_le, hmj⟩ ih517 => ?_)
      c0_hsteps_nogrp
      c0_hsplit
      · have hj1_nat : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt (by omega)
        c0_hsteps!; exact ih517 (j + 1#64, ()) mj (by dsimp only; omega) ⟨by omega, by omega, hmj⟩
      · c0_hsteps!; exact hJ13 (u, j, ()) mj ⟨hij_lt, ceq_c, hu_le, hj_le, hceq_len, hok, hmj⟩
      · c0_hsteps!; exact hJ13 (u, j, ()) mj ⟨hij_lt, ceq_c, hu_le, hj_le, hceq_len, hok, hmj⟩
    · have hv12_even : BitVec.setWidth 32 (cb_xs[i.toNat] >>> 32#64) &&& 1#32 = 0#32 := by
        simpa using hc
      have hi1_lt : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt (by omega)
      let v12 : BitVec 32 := BitVec.setWidth 32 (cb_xs[i.toNat] >>> 32#64)
      have hhi_i : (cb_xs[i.toNat]?.getD 0#64 >>> 32).toNat = v12.toNat := by
        rw [List.getElem?_eq_getElem hi_cb, Option.getD_some]; exact (u64_trunc_shr32 _).symm
      c0_hsteps_nogrp
      refine wp_loop_inv
        (Inv := fun (j, ()) mem' =>
          i.toNat < j.toNat ∧ ExtractCondeqRunInv cb_xs m v12 i j ∧
            (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem')
        (μ := fun (j, ()) _ => m.toNat - j.toNat)
        (fun J517 hJ517 => by
          c0_hsteps!
          exact hJ517 (i + 1#64, ()) mg ⟨by omega, ⟨by omega, by omega,
            fun t _ _ => by rcases (by omega : t = i.toNat) with rfl; exact hhi_i⟩, hmg⟩)
        (fun J517 ⟨j, ⟨⟩⟩ mj ⟨hij_lt, ⟨hji_le, hj_le, hrun1⟩, hmj⟩ ih517 => ?_)
      c0_hsteps_nogrp
      refine wp_join_group
        (fun () mem' =>
          i.toNat < j.toNat ∧ ExtractCondeqRunInv cb_xs m v12 i j ∧
            (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem')
        (fun J519 ⟨⟩ m519 ⟨hij519, hrun1', hm519⟩ => ?_)
        (fun J519 hJ519 => ?_)
      · let v520 : BitVec 32 := v12 ||| 1#32
        c0_hsteps_nogrp
        refine wp_loop_inv
          (Inv := fun (k, ()) mem' =>
            ExtractCondeqRunInv cb_xs m v520 j k ∧
              (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem')
          (μ := fun (k, ()) _ => m.toNat - k.toNat)
          (fun J521 hJ521 => by
            c0_hsteps!
            exact hJ521 (j, ()) m519 ⟨⟨Nat.le_refl _, hj_le, fun _ _ _ => by omega⟩, hm519⟩)
          (fun J521 ⟨k, ⟨⟩⟩ mk ⟨⟨hjk_le, hk_le, hrun2⟩, hmk⟩ ih521 => ?_)
        c0_hsteps_nogrp
        refine wp_join_group
          (fun () mem' => (array64 cb cb_xs ⋆ array64 ceq ceq_c ⋆ R) mem')
          (fun J523 ⟨⟩ m523 hm523 => ?_)
          (fun J523 hJ523 => ?_)
        · c0_hsteps_nogrp
          refine wp_join_group
            (fun (u', ()) mem' =>
              ExtractCondeqOuterInv F_cur cur_vars lit cb ceq cap cb_xs m R u' k mem')
            (fun J526 ⟨u', ⟨⟩⟩ m526 hinv526 => by
              c0_hsteps!; exact hJ13 (u', k, ()) m526 ⟨by omega, hinv526⟩)
            (fun J526 hJ526 => ?_)
          c0_hsteps_nogrp
          c0_hsplit
          · c0_hsteps_nogrp
            refine wp_join_group
              (fun (u', ()) mem' =>
                ExtractCondeqOuterInv F_cur cur_vars lit cb ceq cap cb_xs m R u' k mem')
              (fun J1028 ⟨u', ⟨⟩⟩ m1028 hinv1028 => by
                c0_hsteps!; exact hJ526 (u', ()) m1028 hinv1028)
              (fun J1028 hJ1028 => ?_)
            c0_hsteps_nogrp
            c0_hsplit
            · c0_hsteps_nogrp
              refine wp_loop_inv
                (Inv := fun (u1, idx, ()) mem' =>
                  ExtractCondeqScanInv F_cur cur_vars lit cb ceq cap cb_xs i j R u1 idx mem')
                (μ := fun (_, idx, ()) _ => j.toNat - idx.toNat)
                (fun J1530 hJ1530 => by
                  c0_hsteps!
                  exact hJ1530 (u, i, ()) m523 ⟨ceq_c, hu_le, Nat.le_refl _, by omega,
                    hceq_len, hok, hm523⟩)
                (fun J1530 ⟨u1, idx, ⟨⟩⟩ ms ⟨ceq_s, hu1_le, hi_idx, hidx_j, hlen_s, hok_s, hms⟩
                  ihs => ?_)
              c0_hsteps_nogrp
              c0_hsplit
              · have hidx_lt : idx.toNat < j.toNat := hc
                have hidx_cb : idx.toNat < cb_xs.length := by omega
                have hidx1_nat : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_lt (by omega)
                c0_hsteps_nogrp
                refine wp_join_group
                  (fun (u2, ()) mem' =>
                    ExtractCondeqScanInv F_cur cur_vars lit cb ceq cap cb_xs i j R
                      u2 (idx + 1#64) mem')
                  (fun J1543 ⟨u2, ⟨⟩⟩ m1543 hinv => by
                    c0_hsteps!; exact ihs (u2, idx + 1#64, ()) m1543 (by dsimp only; omega) hinv)
                  (fun J1543 hJ1543 => ?_)
                c0_hsteps_nogrp
                c0_hcall hBs
                · refine ⟨cb_xs, array64 ceq ceq_s ⋆ R, hjk_le, by omega, hcb_len,
                    sortedRange64_sub hsorted hjk_le (by omega), by simpa [sep_assoc] using hms,
                    fun r hr => ?_⟩
                  c0_hsteps_nogrp
                  c0_hsplit
                  · rcases hr.mp hc with ⟨idx2, _, hidx2_k, hcb_idx2⟩
                    have hw1 := extract_condeq_emit_le_ok hidx_cb
                      (hbins idx.toNat (by omega)) (hbins idx2 (by omega))
                      hv12_even rfl (hrun1 idx.toNat hi_idx hidx_lt) hcb_idx2
                    let nb : BitVec 32 := BitVec.setWidth 32 cb_xs[idx.toNat] ^^^ 1#32
                    c0_hsteps_nogrp
                    refine wp_join_group
                      (fun (u2, ()) mem' =>
                        ExtractCondeqScanInv F_cur cur_vars lit cb ceq cap cb_xs i j R
                          u2 (idx + 1#64) mem')
                      (fun J2045 ⟨u2, ⟨⟩⟩ m2045 hinv => by
                        c0_hsteps!; exact hJ1543 (u2, ()) m2045 hinv)
                      (fun J2045 hJ2045 => ?_)
                    c0_hsteps_nogrp
                    c0_hsplit
                    · have hadd2_le : u1.toNat + 2 ≤ cap.toNat := by
                        have hle : (u1 + 2#64).toNat ≤ cap.toNat := hc
                        rwa [BitVec.toNat_add, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)] at hle
                      have hu1_ceq : u1.toNat < ceq_s.length := by omega
                      have hu1_1_nat : (u1 + 1 : BitVec 64).toNat = u1.toNat + 1 :=
                        bv64_add1_lt (by omega)
                      have hu1_p1 : u1.toNat + 1 < (ceq_s.set u1.toNat
                          (BitVec.setWidth 64 v12 <<< 32 ||| BitVec.setWidth 64 nb)).length := by
                        simp [hlen_s]; omega
                      have hms' : (array64 ceq ceq_s ⋆ (array64 cb cb_xs ⋆ R)) ms := by
                        rw [← sep_assoc, sep_comm (array64 ceq ceq_s)]; exact hms
                      c0_hsteps_nogrp
                      refine wp_join_group
                        (fun (v2549, ()) mem' =>
                          mem' = ms ∧
                            v2549 = if nb &&& 1#32 ≠ 0#32 then nb ^^^ 1#32 else nb)
                        (fun J2548 ⟨v2549, ⟨⟩⟩ m2548 ⟨hm2548, hv2549⟩ => ?_)
                        (fun J2548 hJ2548 => ?_)
                      · rw [hm2548]
                        c0_hsteps_nogrp
                        refine wp_join_group
                          (fun (v2551, ()) mem' =>
                            mem' = ms ∧
                              v2551 = if nb &&& 1#32 ≠ 0#32 then v520 else v12)
                          (fun J2550 ⟨v2551, ⟨⟩⟩ m2550 ⟨hm2550, hv2551⟩ => by
                            have hw2 := condEqElemOk_emit2 hv12_even rfl rfl hw1
                            rw [← hv2549, ← hv2551] at hw2
                            rw [hm2550]
                            c0_hsteps!
                            refine hJ2045 (u1 + 2#64, ()) _
                              (extract_condeq_scan_step_mem hcap_lt hadd2_le
                                (hidx1_nat ▸ by omega) (hidx1_nat ▸ by omega)
                                hlen_s hok_s hw1 hw2 ?_)
                            rw [hu1_1_nat] at *
                            rw [sep_comm (array64 cb cb_xs), sep_assoc]; assumption)
                          (fun J2550 hJ2550 => ?_)
                        c0_hsplit
                        · have h1 : nb &&& 1#32 ≠ 0#32 := by simpa using hc
                          c0_hsteps!; exact hJ2550 (v520, ()) ms ⟨rfl, by simp [h1]⟩
                        · have h0 : nb &&& 1#32 = 0#32 := by simpa using hc
                          c0_hsteps!; exact hJ2550 (v12, ()) ms ⟨rfl, by simp [h0]⟩
                      · c0_hsplit
                        · c0_hsteps!
                          have h1 : nb &&& 1#32 ≠ 0#32 := by simpa using hc
                          have hxx : nb ^^^ 1#32 = BitVec.setWidth 32 cb_xs[idx.toNat] := by
                            apply BitVec.eq_of_toNat_eq
                            simp only [nb, bv32_xor1_eq_litNeg, litNeg_litNeg]
                          have hif : (if nb &&& 1#32 ≠ 0#32 then nb ^^^ 1#32 else nb) =
                              BitVec.setWidth 32 cb_xs[idx.toNat] := by simp [h1, hxx]
                          exact hJ2548 (BitVec.setWidth 32 cb_xs[idx.toNat], ()) ms ⟨rfl, hif.symm⟩
                        · have h0 : nb &&& 1#32 = 0#32 := by simpa using hc
                          c0_hsteps!; exact hJ2548 (nb, ()) ms ⟨rfl, by simp [h0]⟩
                    · c0_hsteps!
                      exact hJ2045 (u1, ()) ms ⟨ceq_s, hu1_le, hidx1_nat ▸ by omega,
                        hidx1_nat ▸ by omega, hlen_s, hok_s, hms⟩
                  · c0_hsteps!
                    exact hJ1543 (u1, ()) ms ⟨ceq_s, hu1_le, hidx1_nat ▸ by omega,
                      hidx1_nat ▸ by omega, hlen_s, hok_s, hms⟩
              · c0_hsteps!; exact hJ1028 (u1, ()) ms ⟨ceq_s, hu1_le, by omega, hlen_s, hok_s, hms⟩
            · c0_hsteps_nogrp
              refine wp_loop_inv
                (Inv := fun (u1, idx, ()) mem' =>
                  ExtractCondeqScanInv F_cur cur_vars lit cb ceq cap cb_xs j k R u1 idx mem')
                (μ := fun (_, idx, ()) _ => k.toNat - idx.toNat)
                (fun J1530 hJ1530 => by
                  c0_hsteps!
                  exact hJ1530 (u, j, ()) m523 ⟨ceq_c, hu_le, Nat.le_refl _, hjk_le,
                    hceq_len, hok, hm523⟩)
                (fun J1530 ⟨u1, idx, ⟨⟩⟩ ms ⟨ceq_s, hu1_le, hj_idx, hidx_k, hlen_s, hok_s, hms⟩
                  ihs => ?_)
              c0_hsteps_nogrp
              c0_hsplit
              · have hidx_lt : idx.toNat < k.toNat := hc
                have hidx_cb : idx.toNat < cb_xs.length := by omega
                have hidx1_nat : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_lt (by omega)
                c0_hsteps_nogrp
                refine wp_join_group
                  (fun (u2, ()) mem' =>
                    ExtractCondeqScanInv F_cur cur_vars lit cb ceq cap cb_xs j k R
                      u2 (idx + 1#64) mem')
                  (fun J1543 ⟨u2, ⟨⟩⟩ m1543 hinv => by
                    c0_hsteps!; exact ihs (u2, idx + 1#64, ()) m1543 (by dsimp only; omega) hinv)
                  (fun J1543 hJ1543 => ?_)
                c0_hsteps_nogrp
                c0_hcall hBs
                · refine ⟨cb_xs, array64 ceq ceq_s ⋆ R, Nat.le_of_lt hij519, by omega, hcb_len,
                    sortedRange64_sub hsorted (Nat.le_of_lt hij519) (by omega),
                    by simpa [sep_assoc] using hms, fun r hr => ?_⟩
                  c0_hsteps_nogrp
                  c0_hsplit
                  · rcases hr.mp hc with ⟨idx2, _, hidx2_j, hcb_idx2⟩
                    have hw1 := extract_condeq_emit_gt_ok hidx_cb
                      (hbins idx.toNat (by omega)) (hbins idx2 (by omega))
                      hv12_even rfl (hrun2 idx.toNat hj_idx hidx_lt) hcb_idx2
                    let c0 : BitVec 32 := BitVec.setWidth 32 cb_xs[idx.toNat]
                    c0_hsteps_nogrp
                    refine wp_join_group
                      (fun (u2, ()) mem' =>
                        ExtractCondeqScanInv F_cur cur_vars lit cb ceq cap cb_xs j k R
                          u2 (idx + 1#64) mem')
                      (fun J2045 ⟨u2, ⟨⟩⟩ m2045 hinv => by
                        c0_hsteps!; exact hJ1543 (u2, ()) m2045 hinv)
                      (fun J2045 hJ2045 => ?_)
                    c0_hsteps_nogrp
                    c0_hsplit
                    · have hadd2_le : u1.toNat + 2 ≤ cap.toNat := by
                        have hle : (u1 + 2#64).toNat ≤ cap.toNat := hc
                        rwa [BitVec.toNat_add, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)] at hle
                      have hu1_ceq : u1.toNat < ceq_s.length := by omega
                      have hu1_1_nat : (u1 + 1 : BitVec 64).toNat = u1.toNat + 1 :=
                        bv64_add1_lt (by omega)
                      have hu1_p1 : u1.toNat + 1 < (ceq_s.set u1.toNat
                          (BitVec.setWidth 64 v12 <<< 32 ||| BitVec.setWidth 64 c0)).length := by
                        simp [hlen_s]; omega
                      have hms' : (array64 ceq ceq_s ⋆ (array64 cb cb_xs ⋆ R)) ms := by
                        rw [← sep_assoc, sep_comm (array64 ceq ceq_s)]; exact hms
                      c0_hsteps_nogrp
                      refine wp_join_group
                        (fun (v2549, ()) mem' =>
                          mem' = ms ∧
                            v2549 = if c0 &&& 1#32 ≠ 0#32 then c0 ^^^ 1#32 else c0)
                        (fun J2548 ⟨v2549, ⟨⟩⟩ m2548 ⟨hm2548, hv2549⟩ => ?_)
                        (fun J2548 hJ2548 => ?_)
                      · rw [hm2548]
                        c0_hsteps_nogrp
                        refine wp_join_group
                          (fun (v2551, ()) mem' =>
                            mem' = ms ∧
                              v2551 = if c0 &&& 1#32 ≠ 0#32 then v520 else v12)
                          (fun J2550 ⟨v2551, ⟨⟩⟩ m2550 ⟨hm2550, hv2551⟩ => by
                            have hw2 := condEqElemOk_emit2 hv12_even rfl rfl hw1
                            rw [← hv2549, ← hv2551] at hw2
                            rw [hm2550]
                            c0_hsteps!
                            refine hJ2045 (u1 + 2#64, ()) _
                              (extract_condeq_scan_step_mem hcap_lt hadd2_le
                                (hidx1_nat ▸ by omega) (hidx1_nat ▸ by omega)
                                hlen_s hok_s hw1 hw2 ?_)
                            rw [hu1_1_nat] at *
                            rw [sep_comm (array64 cb cb_xs), sep_assoc]; assumption)
                          (fun J2550 hJ2550 => ?_)
                        c0_hsplit
                        · have h1 : c0 &&& 1#32 ≠ 0#32 := by simpa using hc
                          c0_hsteps!; exact hJ2550 (v520, ()) ms ⟨rfl, by simp [h1]⟩
                        · have h0 : c0 &&& 1#32 = 0#32 := by simpa using hc
                          c0_hsteps!; exact hJ2550 (v12, ()) ms ⟨rfl, by simp [h0]⟩
                      · c0_hsplit
                        · c0_hsteps!
                          have h1 : c0 &&& 1#32 ≠ 0#32 := by simpa using hc
                          exact hJ2548 (c0 ^^^ 1#32, ()) ms ⟨rfl, by simp [h1]⟩
                        · have h0 : c0 &&& 1#32 = 0#32 := by simpa using hc
                          c0_hsteps!; exact hJ2548 (c0, ()) ms ⟨rfl, by simp [h0]⟩
                    · c0_hsteps!
                      exact hJ2045 (u1, ()) ms ⟨ceq_s, hu1_le, hidx1_nat ▸ by omega,
                        hidx1_nat ▸ by omega, hlen_s, hok_s, hms⟩
                  · c0_hsteps!
                    exact hJ1543 (u1, ()) ms ⟨ceq_s, hu1_le, hidx1_nat ▸ by omega,
                      hidx1_nat ▸ by omega, hlen_s, hok_s, hms⟩
              · c0_hsteps!; exact hJ1028 (u1, ()) ms ⟨ceq_s, hu1_le, by omega, hlen_s, hok_s, hms⟩
          · c0_hsteps!; exact hJ526 (u, ()) m523 ⟨ceq_c, hu_le, hk_le, hceq_len, hok, hm523⟩
        · c0_hsteps_nogrp
          c0_hsplit
          · have hk_lt : k.toNat < m.toNat := by assumption
            have hk_cb : k.toNat < cb_xs.length := by omega
            have hk1_nat : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_lt (by omega)
            have hk_hi : (cb_xs[k.toNat]?.getD 0#64 >>> 32).toNat = v520.toNat := by
              rw [List.getElem?_eq_getElem hk_cb, Option.getD_some, ← u64_trunc_shr32]
              exact congrArg BitVec.toNat hc
            c0_hsteps!
            exact ih521 (k + 1#64, ()) mk (by dsimp only; omega)
              ⟨⟨by omega, by omega, fun t h1 h2 => by
                by_cases htk : t = k.toNat
                · subst htk; exact hk_hi
                · exact hrun2 t h1 (by omega)⟩, hmk⟩
          · c0_hsteps!; exact hJ523 () mk hmk
          · c0_hsteps!; exact hJ523 () mk hmk
      · c0_hsteps_nogrp
        c0_hsplit
        · have hj_lt : j.toNat < m.toNat := by assumption
          have hj_cb : j.toNat < cb_xs.length := by omega
          have hj1_nat : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt (by omega)
          have hj_hi : (cb_xs[j.toNat]?.getD 0#64 >>> 32).toNat = v12.toNat := by
            rw [List.getElem?_eq_getElem hj_cb, Option.getD_some, ← u64_trunc_shr32]
            exact congrArg BitVec.toNat hc
          c0_hsteps!
          exact ih517 (j + 1#64, ()) mj (by dsimp only; omega)
            ⟨by omega, ⟨by omega, by omega, fun t h1 h2 => by
              by_cases htj : t = j.toNat
              · subst htj; exact hj_hi
              · exact hrun1 t h1 (by omega)⟩, hmj⟩
        · c0_hsteps!; exact hJ519 () mj ⟨hij_lt, ⟨hji_le, hj_le, hrun1⟩, hmj⟩
        · c0_hsteps!; exact hJ519 () mj ⟨hij_lt, ⟨hji_le, hj_le, hrun1⟩, hmj⟩
  · c0_hsteps!; exact hQ u ceq_c mg hceq_len hu_le hok hmg
  · have hu_gt1 : 1 < u.toNat := by
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have hnot : ¬ u.toNat ≤ (1#64 : BitVec 64).toNat := by assumption
      rw [h1] at hnot; omega
    have hmg_swap : (array64 ceq ceq_c ⋆ (array64 cb cb_xs ⋆ R)) mg := by
      rw [← sep_assoc, sep_comm (array64 ceq ceq_c)]; exact hmg
    c0_hsteps_nogrp
    c0_hcall hSort
    · refine ⟨ceq_c, array64 cb cb_xs ⋆ R, by omega, by omega, hmg_swap, ?_⟩
      intro ceq_s ms hlen_s _ hperm _ hms
      have hok_s := extract_condeq_sort_ok hok hperm
      have hms_rest : (array64 cb cb_xs ⋆ array64 ceq ceq_s ⋆ R) ms := by
        rw [sep_comm (array64 cb cb_xs), sep_assoc]; exact hms
      c0_hsteps_nogrp
      refine wp_loop_inv
        (Inv := fun (v10, v11, ()) mem' =>
          ExtractCondeqDedupInv F_cur cur_vars lit cb ceq cap cb_xs u R v10 v11 mem')
        (μ := fun (_, v11, ()) _ => u.toNat - v11.toNat)
        (fun J9 hJ9 => by
          c0_hsteps!
          exact hJ9 (1#64, 1#64, ()) ms ⟨ceq_s, by decide, Nat.le_refl _,
            by change 1 ≤ u.toNat; omega, hu_le, hlen_s.trans hceq_len, hok_s, hms_rest⟩)
        (fun J9 ⟨v10, v11, ⟨⟩⟩ m9 ⟨ceq_d, h1_v10, hv10_v11, hv11_u, hu_le', hlen_d, hok_d, hm9⟩
          ih9 => ?_)
      c0_hsteps_nogrp
      c0_hsplit
      · have hv11_lt : v11.toNat < u.toNat := hc
        have hv11_len : v11.toNat < ceq_d.length := by omega
        have hv10m1_nat : (v10 - 1#64).toNat = v10.toNat - 1 := by
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_sub, h1]; have := v10.isLt; omega
        have hv10m1_len : (v10 - 1#64).toNat < ceq_d.length := by omega
        have hv11_1 : (v11 + 1#64).toNat = v11.toNat + 1 := bv64_add1_lt (by omega)
        have hm9_swap : (array64 ceq ceq_d ⋆ (array64 cb cb_xs ⋆ R)) m9 := by
          rw [← sep_assoc, sep_comm (array64 ceq ceq_d)]; exact hm9
        c0_hsteps_nogrp
        refine wp_join_group
          (fun (v14, ()) mem' =>
            ExtractCondeqDedupInv F_cur cur_vars lit cb ceq cap cb_xs u R
              v14 (v11 + 1#64) mem')
          (fun J13 ⟨v14, ⟨⟩⟩ m13 hinv13 => by
            c0_hsteps!; exact ih9 (v14, v11 + 1#64, ()) m13 (by dsimp only; omega) hinv13)
          (fun J13 hJ13 => ?_)
        c0_hsteps!
        c0_hsplit
        · have hv10_lt_u : v10.toNat < u.toNat := by omega
          have hv10_len : v10.toNat < ceq_d.length := by omega
          have hv10_1 : (v10 + 1#64).toNat = v10.toNat + 1 := bv64_add1_lt (by omega)
          have hset := extract_condeq_dedup_set hv10_lt_u hv11_lt hu_le' hlen_d hok_d
          c0_hsteps!
          refine hJ13 (v10 + 1#64, ()) _
            ⟨ceq_d.set v10.toNat ceq_d[v11.toNat], by omega, by omega, by omega, hu_le',
              hset.1, hset.2, ?_⟩
          rw [sep_comm (array64 cb cb_xs), sep_assoc]; assumption
        · c0_hsteps!
          exact hJ13 (v10, ()) m9
            ⟨ceq_d, h1_v10, by omega, by omega, hu_le', hlen_d, hok_d, hm9⟩
      · c0_hsteps!
        exact hQ v10 ceq_d m9 hlen_d (by omega) (fun k hk => hok_d k (by omega)) hm9

/-! ### `merge_condeq_m7` pure helpers & invariant -/

private theorem iteGateDef_of_condEq {F_cur : List (List Nat)} {cv : Nat} {cond : BitVec 32}
    {w1 w2 : BitVec 64}
    (hw1 : CondEqElemOk F_cur cv (litNeg cond.toNat) w1)
    (hw2 : CondEqElemOk F_cur cv cond.toNat w2)
    (hlhs : BitVec.setWidth 32 (w2 >>> 32#64) = BitVec.setWidth 32 (w1 >>> 32#64)) :
    let l := BitVec.setWidth 32 (w1 >>> 32#64)
    let rhs1 := BitVec.setWidth 32 w1
    let rhs2 := BitVec.setWidth 32 w2
    IteGateDef (cnfOfClauses F_cur) l.toNat cond.toNat rhs1.toNat rhs2.toNat ∧
      IteGateDef (cnfOfClauses F_cur) (l ^^^ 1#32).toNat cond.toNat
        (rhs1 ^^^ 1#32).toNat (rhs2 ^^^ 1#32).toNat := by
  intro l rhs1 rhs2
  have hl1 : l.toNat = (w1 >>> 32).toNat := u64_trunc_shr32 w1
  have hl2 : l.toNat = (w2 >>> 32).toNat := by
    dsimp only [l]; rw [← hlhs, u64_trunc_shr32 w2]
  have hr1 : rhs1.toNat = (w1 &&& 4294967295#64).toNat := u64_trunc_toNat w1
  have hr2 : rhs2.toNat = (w2 &&& 4294967295#64).toNat := u64_trunc_toNat w2
  have heq : ∀ α : Nat → Bool, Std.Sat.CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α l.toNat =
        if evalLitVal α cond.toNat = true then evalLitVal α rhs1.toNat
        else evalLitVal α rhs2.toNat := by
    intro α hα
    by_cases hcond : evalLitVal α cond.toNat = true
    · have hite : (if evalLitVal α cond.toNat = true then evalLitVal α rhs1.toNat
          else evalLitVal α rhs2.toNat) = evalLitVal α rhs1.toNat := by simp [hcond]
      rw [hite]
      have hc1 := cnf_clause_three_eval hw1.2.2.2.2.2.1 hα
      have hc2 := cnf_clause_three_eval hw1.2.2.2.2.2.2 hα
      rw [evalLitVal_litNeg, hcond] at hc1 hc2
      simp only [← hl1, ← hr1, evalLitVal_litNeg] at hc1 hc2
      cases hl_val : evalLitVal α l.toNat <;> cases hr_val : evalLitVal α rhs1.toNat <;>
        simp_all
    · have hite : (if evalLitVal α cond.toNat = true then evalLitVal α rhs1.toNat
          else evalLitVal α rhs2.toNat) = evalLitVal α rhs2.toNat := by simp [hcond]
      rw [hite]
      have hcf : evalLitVal α cond.toNat = false := Bool.eq_false_iff.mpr hcond
      have hc1 := cnf_clause_three_eval hw2.2.2.2.2.2.1 hα
      have hc2 := cnf_clause_three_eval hw2.2.2.2.2.2.2 hα
      simp only [hcf, ← hl2, ← hr2, evalLitVal_litNeg] at hc1 hc2
      cases hl_val : evalLitVal α l.toNat <;> cases hr_val : evalLitVal α rhs2.toNat <;>
        simp_all
  refine ⟨iteGateDef_of_eval_eq heq, iteGateDef_of_eval_eq (fun α hα => ?_)⟩
  rw [bv32_xor1_eq_litNeg, bv32_xor1_eq_litNeg, bv32_xor1_eq_litNeg,
    evalLitVal_litNeg, evalLitVal_litNeg, evalLitVal_litNeg, heq α hα]
  cases evalLitVal α cond.toNat <;> rfl

private theorem merge_condeq_append_gate_ok {maxA : Nat} {F_cur : List (List Nat)}
    {c : FullCfg} {s : FullState} {scr : List (BitVec 32)}
    {g_len g_cap gl : BitVec 32} {cond g_w t_w e_w : BitVec 32}
    (hmax3 : 3 ≤ maxA) (hcv3 : 3 ≤ s.core.cur_vars)
    (hcond : cond.toNat < 2 * s.core.cur_vars) (hg : g_w.toNat < 2 * s.core.cur_vars)
    (ht : t_w.toNat < 2 * s.core.cur_vars) (he : e_w.toNat < 2 * s.core.cur_vars)
    (hite : IteGateDef (cnfOfClauses F_cur) g_w.toNat cond.toNat t_w.toNat e_w.toNat)
    (hgl_ge : g_len.toNat ≤ gl.toNat) (hgl5_le : gl.toNat + 5 ≤ g_cap.toNat)
    (_hcap_scr : g_cap.toNat ≤ c.scratch_cap) (hlen : scr.length = c.scratch_cap)
    (hpref : ∀ idx, idx < g_len.toNat → scr[idx]? = s.scratch.scratch_buf[idx]?)
    (hseq : CongGateSeqOk maxA F_cur s.core.cur_vars scr gl.toNat 0) :
    let mw : BitVec 32 := (2#32 <<< 28#32) ||| 3#32
    let scr' :=
      ((((scr.set gl.toNat g_w).set (gl.toNat + 1) mw).set
        (gl.toNat + 2) cond).set (gl.toNat + 3) t_w).set (gl.toNat + 4) e_w
    (gl + 5#32).toNat = gl.toNat + 5 ∧
      g_len.toNat ≤ (gl + 5#32).toNat ∧
      (gl + 5#32).toNat ≤ g_cap.toNat ∧
      scr'.length = c.scratch_cap ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars scr' (gl + 5#32).toNat 0 := by
  intro mw scr'
  have hgl5_nat : (gl + 5#32).toNat = gl.toNat + 5 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hgcap_lt := g_cap.isLt; exact Nat.mod_eq_of_lt (by omega)
  have hlen1 : (scr.set gl.toNat g_w).length = c.scratch_cap := by simp [hlen]
  have hlen2 : ((scr.set gl.toNat g_w).set (gl.toNat + 1) mw).length = c.scratch_cap := by
    simp [hlen]
  have hlen3 : (((scr.set gl.toNat g_w).set (gl.toNat + 1) mw).set
      (gl.toNat + 2) cond).length = c.scratch_cap := by simp [hlen]
  have hlen4 : ((((scr.set gl.toNat g_w).set (gl.toNat + 1) mw).set
      (gl.toNat + 2) cond).set (gl.toNat + 3) t_w).length = c.scratch_cap := by simp [hlen]
  have hlen' : scr'.length = c.scratch_cap := by simp [scr', hlen]
  have hpref_gl : ∀ idx, idx < gl.toNat → scr'[idx]? = scr[idx]? := fun idx hidx => by
    simp only [scr', List.getElem?_set_ne (by omega : gl.toNat + 4 ≠ idx),
      List.getElem?_set_ne (by omega : gl.toNat + 3 ≠ idx),
      List.getElem?_set_ne (by omega : gl.toNat + 2 ≠ idx),
      List.getElem?_set_ne (by omega : gl.toNat + 1 ≠ idx),
      List.getElem?_set_ne (by omega : gl.toNat ≠ idx)]
  have hs0 : scr'[gl.toNat]? = some g_w := by
    simp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  have hs1 : scr'[gl.toNat + 1]? = some mw := by
    simp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hlen1]; omega)]
  have hs2 : scr'[gl.toNat + 2]? = some cond := by
    simp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [hlen2]; omega)]
  have hs3 : scr'[gl.toNat + 3]? = some t_w := by
    simp only [scr']; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [hlen3]; omega)]
  have hs4 : scr'[gl.toNat + 4]? = some e_w := by
    simp only [scr']; rw [List.getElem?_set_self (by rw [hlen4]; omega)]
  have hmw_tag : (mw >>> 28).toNat = 2 := by decide
  have hmw_ar : congGateArity mw = 3 := by decide
  have hmw_str : congGateStride mw = 3 := by decide
  have hmw_fl : (mw &&& 0x08000000#32) = 0#32 := by decide
  have hgat : CongGateAt maxA F_cur s.core.cur_vars scr' (gl.toNat + 5) gl.toNat := by
    refine ⟨g_w, mw, hs0, hs1, hg, by rw [hmw_str]; omega,
      by rw [hmw_ar, hmw_str]; exact Nat.le_refl _,
      by rw [hmw_ar]; exact hcv3, by rw [hmw_ar]; exact hmax3, fun h => absurd hmw_fl h,
      ?_, Or.inr (Or.inr ⟨hmw_tag, hmw_ar, ?_⟩)⟩
    · intro k hk; rw [hmw_ar] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨cond, hs2, hcond⟩
      · exact ⟨t_w, hs3, ht⟩
      · exact ⟨e_w, hs4, he⟩
    · rw [hs2, hs3, hs4, Option.getD_some, Option.getD_some, Option.getD_some]; exact hite
  have htail : CongGateSeqOk maxA F_cur s.core.cur_vars scr' (gl.toNat + 5)
      (gl.toNat + 2 + congGateStride (scr'[gl.toNat + 1]?.getD 0#32)) := by
    rw [hs1, Option.getD_some, hmw_str]; exact CongGateSeqOk.done
  refine ⟨hgl5_nat, by omega, by omega, hlen', ?_, ?_⟩
  · intro idx hidx; rw [hpref_gl idx (by omega)]; exact hpref idx hidx
  · rw [hgl5_nat]
    exact congGateSeqOk_append_gate hpref_gl hseq (CongGateSeqOk.step hgat htail) (by omega)

private def MergeCondeqState (s : FullState) (scr : List (BitVec 32)) : FullState :=
  { core := s.core, scratch := { s.scratch with scratch_buf := scr } }

private def MergeCondeqInv (maxA : Nat) (F_cur : List (List Nat)) (c : FullCfg) (s : FullState)
    (wk1 wk2 : List (BitVec 64)) (pos_n neg_n : BitVec 64) (g_len g_cap : BitVec 32)
    (R : Mem 64 → Prop) (gl : BitVec 32) (i j : BitVec 64) (mem : Mem 64) : Prop :=
  ∃ scr,
    g_len.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧
      i.toNat ≤ pos_n.toNat ∧ j.toNat ≤ neg_n.toNat ∧ scr.length = c.scratch_cap ∧
      (∀ idx, idx < g_len.toNat → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars scr gl.toNat 0 ∧
      (FullMemNoWks3 c (MergeCondeqState s scr) ⋆
        (array64 c.pWorkStk1 wk1 ⋆ (array64 c.pWorkStk2 wk2 ⋆ R))) mem

/-! ### `full_cong_merge_condeq_m7_wp` -/

theorem full_cong_merge_condeq_m7_wp (Γ : Env) :
    ∀ a m Q X, Spec.fullCongMergeCondeqM7Spec a m Q X →
      Func.wp Γ full_cong_merge_condeq_m7_body a m Q X := by
  rintro ⟨h, cond, pos_n, neg_n, g_len, g_cap, ⟨⟩⟩ m0 Q X
    ⟨maxA, c, F0, F_cur, s, wk1, wk2, R, hmax3, _hmax64, hh, hlen_ok, _hw, hcv3, hcond,
      hcap_scr, hpos_len, hneg_len, hwk1_len, hwk2_len, hwk1_ok, hwk2_ok, hseq0, hm0, hQ⟩
  subst hh
  have hscr_lt64 : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr (by decide)
  have hm0_r : (FullMemNoWks3 c s ⋆
      (array64 c.pWorkStk1 wk1 ⋆ (array64 c.pWorkStk2 wk2 ⋆ R))) m0 := by
    simpa [sep_assoc] using hm0
  c0_hsteps_nogrp
  c0_hsplit
  · c0_hsteps!; exact hQ g_len s.scratch.scratch_buf m0 hlen_ok.scratch_ok.scratch_buf_len
      (fun h => ⟨Nat.le_refl _, h⟩) (fun _ _ => rfl) hseq0 hm0
  · c0_hsteps!; exact hQ g_len s.scratch.scratch_buf m0 hlen_ok.scratch_ok.scratch_buf_len
      (fun h => ⟨Nat.le_refl _, h⟩) (fun _ _ => rfl) hseq0 hm0
  · have hnot : ¬ g_len.toNat ≤ g_cap.toNat := by omega
    c0_hsteps!; exact hQ g_len s.scratch.scratch_buf m0 hlen_ok.scratch_ok.scratch_buf_len
      (fun h => absurd h hnot) (fun _ _ => rfl) hseq0 hm0
  · have hg_le : g_len.toNat ≤ g_cap.toNat := by omega
    c0_hsteps_nogrp
    refine wp_loop_inv
      (Inv := fun (gl, i, j, ()) mem' =>
        MergeCondeqInv maxA F_cur c s wk1 wk2 pos_n neg_n g_len g_cap R gl i j mem')
      (μ := fun (_, i, j, ()) _ => (pos_n.toNat - i.toNat) + (neg_n.toNat - j.toNat))
      (fun J19 hJ19 => by
        c0_hsteps!
        exact hJ19 (g_len, 0#64, 0#64, ()) m0 ⟨s.scratch.scratch_buf, Nat.le_refl _, hg_le,
          Nat.zero_le _, Nat.zero_le _, hlen_ok.scratch_ok.scratch_buf_len,
          fun _ _ => rfl, hseq0, hm0_r⟩)
      (fun J19 ⟨gl, i, j, ⟨⟩⟩ m19 ⟨scr, hgl_ge, hgl_le, hi_pos, hj_neg, hscr_len, hpref,
        hseq, hm19⟩ ih19 => ?_)
    c0_hsteps_nogrp
    c0_hsplit
    · have hi_lt : i.toNat < pos_n.toNat := by assumption
      have hj_lt : j.toNat < neg_n.toNat := by assumption
      have hi_wk1 : i.toNat < wk1.length := Nat.lt_of_lt_of_le hi_lt hpos_len
      have hj_wk2 : j.toNat < wk2.length := Nat.lt_of_lt_of_le hj_lt hneg_len
      have hm19_wk1 : (array64 c.pWorkStk1 wk1 ⋆
          (FullMemNoWks3 c (MergeCondeqState s scr) ⋆ (array64 c.pWorkStk2 wk2 ⋆ R))) m19 := by
        rw [← sep_assoc, sep_comm (array64 c.pWorkStk1 wk1), sep_assoc]
        exact hm19
      have hm19_wk2 : (array64 c.pWorkStk2 wk2 ⋆
          (FullMemNoWks3 c (MergeCondeqState s scr) ⋆ (array64 c.pWorkStk1 wk1 ⋆ R))) m19 := by
        rw [← sep_assoc, sep_comm (array64 c.pWorkStk2 wk2), sep_assoc]
        rw [← sep_assoc (array64 c.pWorkStk2 wk2), sep_comm (array64 c.pWorkStk2 wk2), sep_assoc]
        exact hm19
      c0_hsteps_nogrp
      refine wp_join_group
        (fun (gl', i', j', ()) mem' =>
          (pos_n.toNat - i'.toNat) + (neg_n.toNat - j'.toNat) <
            (pos_n.toNat - i.toNat) + (neg_n.toNat - j.toNat) ∧
            MergeCondeqInv maxA F_cur c s wk1 wk2 pos_n neg_n g_len g_cap R gl' i' j' mem')
        (fun J39 ⟨gl', i', j', ⟨⟩⟩ m39 ⟨hdec, hinv39⟩ => by
          c0_hsteps!; exact ih19 (gl', i', j', ()) m39 hdec hinv39)
        (fun J39 hJ39 => ?_)
      c0_hsteps_nogrp
      c0_hsplit
      · have hi1_nat : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt (by omega)
        c0_hsteps!
        exact hJ39 (gl, i + 1#64, j, ()) m19 ⟨by omega, scr, hgl_ge, hgl_le, by omega,
          hj_neg, hscr_len, hpref, hseq, hm19⟩
      · refine wp_join_group
          (fun (gl', i', j', ()) mem' =>
            (pos_n.toNat - i'.toNat) + (neg_n.toNat - j'.toNat) <
              (pos_n.toNat - i.toNat) + (neg_n.toNat - j.toNat) ∧
              MergeCondeqInv maxA F_cur c s wk1 wk2 pos_n neg_n g_len g_cap R gl' i' j' mem')
          (fun J541 ⟨gl', i', j', ⟨⟩⟩ m541 ⟨hdec, hinv541⟩ => by
            c0_hsteps!; exact hJ39 (gl', i', j', ()) m541 ⟨hdec, hinv541⟩)
          (fun J541 hJ541 => ?_)
        c0_hsteps_nogrp
        c0_hsplit
        · have hj1_nat : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt (by omega)
          c0_hsteps!
          exact hJ541 (gl, i, j + 1#64, ()) m19 ⟨by omega, scr, hgl_ge, hgl_le, hi_pos,
            by omega, hscr_len, hpref, hseq, hm19⟩
        · c0_hsteps_nogrp
          refine wp_join_group
            (fun (gl', j', ()) mem' =>
              MergeCondeqInv maxA F_cur c s wk1 wk2 pos_n neg_n g_len g_cap R gl' i j' mem')
            (fun J1043 ⟨gl', _j', ⟨⟩⟩ m1043 hinv1043 => by
              have hi1_nat : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt (by omega)
              c0_hsteps!
              rcases hinv1043 with ⟨scr', hgl'_ge, hgl'_le, _, _, hscr'_len, hpref', hseq', hm'⟩
              exact hJ541 (gl', i + 1#64, j, ()) m1043
                ⟨by omega, scr', hgl'_ge, hgl'_le, by omega, hj_neg,
                  hscr'_len, hpref', hseq', hm'⟩)
            (fun J1043 hJ1043 => ?_)
          c0_hsteps_nogrp
          refine wp_loop_inv
            (Inv := fun (gl_in, j_in, ()) mem' =>
              j.toNat ≤ j_in.toNat ∧
                MergeCondeqInv maxA F_cur c s wk1 wk2 pos_n neg_n g_len g_cap R
                  gl_in i j_in mem')
            (μ := fun (_, j_in, ()) _ => neg_n.toNat - j_in.toNat)
            (fun J1544 hJ1544 => by
              c0_hsteps!
              exact hJ1544 (gl, j, ()) m19 ⟨Nat.le_refl _, scr, hgl_ge, hgl_le, hi_pos,
                hj_neg, hscr_len, hpref, hseq, hm19⟩)
            (fun J1544 ⟨gl_in, j_in, ⟨⟩⟩ m_in ⟨hjj_in, scr_in, hglin_ge, hglin_le,
              _, hjin_neg, hscrin_len, hpref_in, hseq_in, hm_in⟩ ih1544 => ?_)
          c0_hsteps_nogrp
          c0_hsplit
          · c0_hsteps!
            exact hJ1043 (gl_in, j_in, ()) m_in ⟨scr_in, hglin_ge, hglin_le, hi_pos,
              hjin_neg, hscrin_len, hpref_in, hseq_in, hm_in⟩
          · have hjin_lt : j_in.toNat < neg_n.toNat := by assumption
            have hjin_wk2 : j_in.toNat < wk2.length := Nat.lt_of_lt_of_le hjin_lt hneg_len
            have hglin5_le : gl_in.toNat + 5 ≤ g_cap.toNat := by
              have hle : (BitVec.setWidth 64 gl_in + 5#64).toNat ≤
                  (BitVec.setWidth 64 g_cap).toNat := by assumption
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext32_toNat, bv_zext32_toNat] at hle
              have := gl_in.isLt
              rwa [Nat.mod_eq_of_lt (by omega)] at hle
            have hm_in_wk2 : (array64 c.pWorkStk2 wk2 ⋆
                (FullMemNoWks3 c (MergeCondeqState s scr_in) ⋆ (array64 c.pWorkStk1 wk1 ⋆ R)))
                m_in := by
              rw [← sep_assoc, sep_comm (array64 c.pWorkStk2 wk2), sep_assoc]
              rw [← sep_assoc (array64 c.pWorkStk2 wk2), sep_comm (array64 c.pWorkStk2 wk2),
                sep_assoc]
              exact hm_in
            have hlhs_eq_in : BitVec.setWidth 32 (wk2[j_in.toNat] >>> 32#64) =
                BitVec.setWidth 32 (wk1[i.toNat] >>> 32#64) := by simpa using hc
            have hjin1_nat : (j_in + 1#64).toNat = j_in.toNat + 1 := bv64_add1_lt (by omega)
            c0_hsteps_nogrp
            refine wp_join_group
              (fun (gl_n, ()) mem' =>
                MergeCondeqInv maxA F_cur c s wk1 wk2 pos_n neg_n g_len g_cap R
                  gl_n i j_in mem')
              (fun J1560 ⟨gl_n, ⟨⟩⟩ m1560 hinv1560 => by
                c0_hsteps!
                rcases hinv1560 with
                  ⟨scr_n, hgln_ge, hgln_le, _, _, hscrn_len, hpref_n, hseq_n, hm_n⟩
                exact ih1544 (gl_n, j_in + 1#64, ()) m1560 (by dsimp only; omega)
                  ⟨by omega, scr_n, hgln_ge, hgln_le, hi_pos, by omega,
                    hscrn_len, hpref_n, hseq_n, hm_n⟩)
              (fun J1560 hJ1560 => ?_)
            c0_hsteps_nogrp; c0_hsplit
            · have hw1_el : CondEqElemOk F_cur s.core.cur_vars (litNeg cond.toNat)
                  wk1[i.toNat] := by
                have := hwk1_ok i.toNat hi_lt
                rwa [List.getElem?_eq_getElem hi_wk1, Option.getD_some] at this
              have hw2_el : CondEqElemOk F_cur s.core.cur_vars cond.toNat wk2[j_in.toNat] := by
                have := hwk2_ok j_in.toNat hjin_lt
                rwa [List.getElem?_eq_getElem hjin_wk2, Option.getD_some] at this
              have hite_pair := iteGateDef_of_condEq hw1_el hw2_el hlhs_eq_in
              have hl_lt : (BitVec.setWidth 32 (wk1[i.toNat] >>> 32#64)).toNat <
                  2 * s.core.cur_vars := by rw [u64_trunc_shr32]; exact hw1_el.1
              have hr1_lt : (BitVec.setWidth 32 wk1[i.toNat]).toNat <
                  2 * s.core.cur_vars := by rw [u64_trunc_toNat]; exact hw1_el.2.1
              have hr2_lt : (BitVec.setWidth 32 wk2[j_in.toNat]).toNat <
                  2 * s.core.cur_vars := by rw [u64_trunc_toNat]; exact hw2_el.2.1
              c0_hsteps_nogrp
              refine wp_join_group
                (fun (g_w, t_w, e_w, ()) mem' =>
                  mem' = m_in ∧ g_w.toNat < 2 * s.core.cur_vars ∧
                    t_w.toNat < 2 * s.core.cur_vars ∧ e_w.toNat < 2 * s.core.cur_vars ∧
                    IteGateDef (cnfOfClauses F_cur) g_w.toNat cond.toNat t_w.toNat e_w.toNat)
                (fun J2063 ⟨g_w, t_w, e_w, ⟨⟩⟩ m2063 ⟨hm2063, hgw, htw, hew, hite⟩ => ?_)
                (fun J2063 hJ2063 => ?_)
              · rw [← hm2063] at hm_in; dsimp only [MergeCondeqState] at hm_in
                have hs0_lt : (BitVec.setWidth 64 gl_in).toNat < scr_in.length := by
                  rw [bv_zext32_toNat]; omega
                have hs1_lt : (BitVec.setWidth 64 gl_in + 1#64).toNat <
                    (scr_in.set gl_in.toNat g_w).length := by simp [hscrin_len]; omega
                have hs2_lt : (BitVec.setWidth 64 gl_in + 2#64).toNat < ((scr_in.set gl_in.toNat
                    g_w).set (gl_in.toNat + 1) ((2#32 <<< 28#32) ||| 3#32)).length := by
                  simp [hscrin_len]; omega
                have hs3_lt : (BitVec.setWidth 64 gl_in + 3#64).toNat < (((scr_in.set gl_in.toNat
                    g_w).set (gl_in.toNat + 1) ((2#32 <<< 28#32) ||| 3#32)).set (gl_in.toNat + 2)
                    cond).length := by simp [hscrin_len]; omega
                have hs4_lt : (BitVec.setWidth 64 gl_in + 4#64).toNat < ((((scr_in.set gl_in.toNat
                    g_w).set (gl_in.toNat + 1) ((2#32 <<< 28#32) ||| 3#32)).set (gl_in.toNat + 2)
                    cond).set (gl_in.toNat + 3) t_w).length := by simp [hscrin_len]; omega
                c0_hsteps!
                have happ := merge_condeq_append_gate_ok hmax3 hcv3 hcond hgw htw hew
                  hite hglin_ge hglin5_le hcap_scr hscrin_len hpref_in hseq_in
                have hz : ∀ (k : BitVec 64) (n : Nat), k.toNat = n → n < 5 →
                    (BitVec.setWidth 64 gl_in + k).toNat = gl_in.toNat + n := by
                  rintro k n rfl hn; rw [BitVec.toNat_add, bv_zext32_toNat]
                  have := g_cap.isLt; exact Nat.mod_eq_of_lt (by omega)
                refine hJ1560 (gl_in + 5#32, ()) _
                  ⟨_, happ.2.1, happ.2.2.1, hi_pos, hjin_neg, happ.2.2.2.1,
                    happ.2.2.2.2.1, happ.2.2.2.2.2, ?_⟩
                dsimp only [MergeCondeqState] at hm ⊢
                rw [bv_zext32_toNat gl_in, hz 1 1 rfl (by omega), hz 2 2 rfl (by omega),
                  hz 3 3 rfl (by omega), hz 4 4 rfl (by omega)] at hm
                exact hm
              · c0_hsplit
                · c0_hsteps!; exact hJ2063 (BitVec.setWidth 32 (wk1[i.toNat] >>> 32#64) ^^^ 1#32,
                    BitVec.setWidth 32 wk1[i.toNat] ^^^ 1#32,
                    BitVec.setWidth 32 wk2[j_in.toNat] ^^^ 1#32, ()) m_in
                    ⟨rfl, bv32_xor1_lt_even hl_lt, bv32_xor1_lt_even hr1_lt,
                      bv32_xor1_lt_even hr2_lt, hite_pair.2⟩
                · c0_hsteps!; exact hJ2063 (BitVec.setWidth 32 (wk1[i.toNat] >>> 32#64),
                    BitVec.setWidth 32 wk1[i.toNat], BitVec.setWidth 32 wk2[j_in.toNat], ()) m_in
                    ⟨rfl, hl_lt, hr1_lt, hr2_lt, hite_pair.1⟩
            · c0_hsteps!; exact hJ1560 (gl_in, ()) m_in ⟨scr_in, hglin_ge, hglin_le, hi_pos,
                hjin_neg, hscrin_len, hpref_in, hseq_in, hm_in⟩
          · c0_hsteps!; exact hJ1043 (gl_in, j_in, ()) m_in ⟨scr_in, hglin_ge,
              hglin_le, hi_pos, hjin_neg, hscrin_len, hpref_in, hseq_in, hm_in⟩
          · c0_hsteps!; exact hJ1043 (gl_in, j_in, ()) m_in ⟨scr_in, hglin_ge,
              hglin_le, hi_pos, hjin_neg, hscrin_len, hpref_in, hseq_in, hm_in⟩
    · c0_hsteps!; exact hQ gl scr m19 hscr_len (fun _ => ⟨hgl_ge, hgl_le⟩) hpref hseq
        (by simpa [MergeCondeqState, sep_assoc] using hm19)
    · c0_hsteps!; exact hQ gl scr m19 hscr_len (fun _ => ⟨hgl_ge, hgl_le⟩) hpref hseq
        (by simpa [MergeCondeqState, sep_assoc] using hm19)
    · c0_hsteps!; exact hQ gl scr m19 hscr_len (fun _ => ⟨hgl_ge, hgl_le⟩) hpref hseq
        (by simpa [MergeCondeqState, sep_assoc] using hm19)

/-! ### `extract_ite_all_m7` invariants & helpers -/

private theorem fullDenseInvW_with_wks3_scr {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s)
    {ws32 k1 k2 scr' : List (BitVec 32)}
    (hws : ws32.length = 2 * c.max_vars) (hk1 : k1.length = 2 * c.max_vars)
    (hk2 : k2.length = 2 * c.max_vars) (hscr : scr'.length = c.scratch_cap) :
    FullDenseInvW c F0 F_cur
      { core := s.core
        scratch := { s.scratch with
          wsort := ws32, work_stk1 := k1, work_stk2 := k2, scratch_buf := scr' } } := by
  have h1 := fullDenseInvW_with_ws1 hd hk1
  have h2 := fullDenseInvW_with_ws2 h1 hk2
  have h3 := fullDenseInvW_with_scr h2 hscr
  refine ⟨⟨hd.1.core_ok, { h3.1.scratch_ok with wsort_len := hws }⟩,
    hd.2.1, hd.2.2.1, hd.2.2.2.1,
    fullExtScratchOk_of_eq hd.2.2.2.2.1 rfl rfl rfl rfl,
    hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

private def IteStatePres (s s' : FullState) : Prop :=
  s'.core.cur_vars = s.core.cur_vars ∧ s'.core.fuel = s.core.fuel ∧
  s'.core.repr = s.core.repr ∧ s'.core.inconsistent = s.core.inconsistent ∧
  s'.core.arena = s.core.arena ∧ s'.core.arena_len = s.core.arena_len ∧
  s'.core.vals = s.core.vals ∧ s'.core.flags = s.core.flags ∧
  s'.scratch.tarjan_mark = s.scratch.tarjan_mark ∧ s'.scratch.extend_stk = s.scratch.extend_stk ∧
  s'.scratch.extend_len = s.scratch.extend_len ∧
  s'.scratch.last_learned = s.scratch.last_learned ∧
  s'.scratch.ant_sz = s.scratch.ant_sz ∧ s'.scratch.res_sz = s.scratch.res_sz

private theorem iteStatePres_refl (s : FullState) : IteStatePres s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def ItePrepassInv (F0 : CNF Nat) (F_cur : List (List Nat)) (c : FullCfg)
    (s : FullState) (g_cap : BitVec 32) (R : Mem 64 → Prop)
    (p t_cnt : BitVec 64) (m : Mem 64) : Prop :=
  ∃ s',
    FullDenseInvW c F0 F_cur s' ∧ IteStatePres s s' ∧
    p.toNat ≤ s.core.arena_len ∧
    (p.toNat = s.core.arena_len ∨ p.toNat ∈ fullArenaClauseRefs s) ∧
    t_cnt.toNat ≤ c.scratch_cap - g_cap.toNat ∧
    (∀ idx, idx < g_cap.toNat → s'.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) ∧
    (∀ j, j < t_cnt.toNat →
      let cr := (s'.scratch.scratch_buf[g_cap.toNat + j]?.getD 0#32).toNat
      cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧
      3 ≤ fullArenaClauseSize s cr) ∧
    (FullMem c s' ⋆ R) m

private def ItePushInv (F0 : CNF Nat) (F_cur : List (List Nat)) (c : FullCfg)
    (s s_pre : FullState) (g_cap : BitVec 32) (t_cnt : BitVec 64) (R : Mem 64 → Prop)
    (ti : BitVec 64) (m : Mem 64) : Prop :=
  ∃ s',
    FullDenseInvW c F0 F_cur s' ∧ IteStatePres s s' ∧
    s'.scratch.tarjan_reach = s_pre.scratch.tarjan_reach ∧
    s'.scratch.scratch_buf = s_pre.scratch.scratch_buf ∧
    ti.toNat ≤ t_cnt.toNat ∧
    (∀ j, j < t_cnt.toNat →
      let cr := (s'.scratch.scratch_buf[g_cap.toNat + j]?.getD 0#32).toNat
      cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧
      3 ≤ fullArenaClauseSize s cr) ∧
    (FullMem c s' ⋆ R) m

private theorem ite_prepass_push_scr_ok {s s' : FullState} {g_cap : BitVec 32} {t_cnt : BitVec 64}
    {p : BitVec 64} (hlen : s'.scratch.scratch_buf.length = s.scratch.scratch_buf.length)
    (hcap : g_cap.toNat ≤ s.scratch.scratch_buf.length)
    (ht_lt : t_cnt.toNat < s.scratch.scratch_buf.length - g_cap.toNat)
    (hpref : ∀ idx, idx < g_cap.toNat →
      s'.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?)
    (hold : ∀ j, j < t_cnt.toNat →
      let cr := (s'.scratch.scratch_buf[g_cap.toNat + j]?.getD 0#32).toNat
      cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧
      3 ≤ fullArenaClauseSize s cr)
    (hp_lt32 : p.toNat < 2 ^ 32) (hp_ref : p.toNat ∈ fullArenaClauseRefs s)
    (hp_ng : fullArenaClauseGarb s p.toNat = false) (hp_sz3 : 3 ≤ fullArenaClauseSize s p.toNat) :
    let scr' := s'.scratch.scratch_buf.set (g_cap.toNat + t_cnt.toNat) (p.setWidth 32)
    (∀ idx, idx < g_cap.toNat → scr'[idx]? = s.scratch.scratch_buf[idx]?) ∧
    (∀ j, j < t_cnt.toNat + 1 →
      let cr := (scr'[g_cap.toNat + j]?.getD 0#32).toNat
      cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧
      3 ≤ fullArenaClauseSize s cr) := by
  intro scr'
  have hidx_lt : g_cap.toNat + t_cnt.toNat < s'.scratch.scratch_buf.length := by omega
  refine ⟨fun idx hidx => by
    dsimp only [scr']; rw [List.getElem?_set_ne (by omega)]; exact hpref idx hidx, fun j hj => ?_⟩
  by_cases hjt : j = t_cnt.toNat
  · subst hjt; dsimp only [scr']
    rw [List.getElem?_set_self hidx_lt, Option.getD_some, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hp_lt32]
    exact ⟨hp_ref, hp_ng, hp_sz3⟩
  · dsimp only [scr']; rw [List.getElem?_set_ne (by omega)]; exact hold j (by omega)

private theorem ite_call_watch_push_wp (Γ : Env)
    (hWatchPush : Γ.Has "full_watch_push" fullWatchPushSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s s0 : FullState}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {lit w0p cr : Val i32} {k : Tup Val [.bool] → Expr Val Cont [i32]}
    (hd : FullDenseInvW c F0 F_cur s) (hpres : IteStatePres s0 s)
    (_hlit : lit.toNat < 2 * s.core.cur_vars)
    (hw0 : (w0p &&& 0x80000000#32) = 0#32 ∧ w0p ≠ 0xFFFFFFFF#32 ∧ 3 ≤ w0p.toNat)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ref : cr.toNat ∈ fullArenaClauseRefs s)
    (hm : (FullMem c s ⋆ R) m)
    (hk : ∀ (ok : Bool) (s' : FullState) (m' : Mem 64),
      FullDenseInvW c F0 F_cur s' → IteStatePres s0 s' →
      s'.scratch.tarjan_reach = s.scratch.tarjan_reach →
      s'.scratch.scratch_buf = s.scratch.scratch_buf →
      (FullMem c s' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
      "full_watch_push" (Arg.var c.hdr, Arg.var lit, Arg.var w0p, Arg.var cr, Arg.imm 2, ()) k)
      m := by
  have hcr_ne : cr ≠ 0xFFFFFFFF#32 := fun h => by rw [h] at hcr_lt; revert hcr_lt; decide
  refine wp_call_of_spec _ k
    (hWatchPush (c.hdr, lit, w0p, cr, 2#32, ()) m (fun r m' => wp Γ Q X (k r) m') X
      ⟨c, s, R, rfl, hd.1, (fid_denseWatchesInv hd).layout,
       (fun h1 => by cases h1), (fun _ => ⟨hw0.2.1, hcr_ne⟩), hm,
       fun ok wvec' wstk' wlen' wu' wsort' m' hlen' hlay' hoth hok_t hok_f hm' => ?_⟩)
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } }
  have hd' : FullDenseInvW c F0 F_cur s' :=
    fid_full_watch_push_occ_inv hd hlen' hlay' hw0.1 hw0.2.2 hcr_lt hcr_ref
      (fun l hl hne => ⟨(hoth l hl hne).1, (hoth l hl hne).2⟩)
      (fun ht => let ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht
        ⟨h1, h3, h4, h5, h6 rfl⟩)
      (fun hf hl => (hok_f hf).1 hl)
  exact hk ok s' m' hd' hpres rfl rfl hm'

private def ExtractIteAllInv (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (c : FullCfg) (s s_base : FullState) (g_len g_cap : BitVec 32) (R : Mem 64 → Prop)
    (v : BitVec 64) (gl : BitVec 32) (m : Mem 64) : Prop :=
  ∃ s',
    FullDenseInvW c F0 F_cur s' ∧ s'.core = s_base.core ∧ IteStatePres s s' ∧
      s'.scratch.tarjan_reach = s_base.scratch.tarjan_reach ∧
      v.toNat ≤ s.core.cur_vars ∧ g_len.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧
      (∀ idx, idx < g_len.toNat → s'.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars s'.scratch.scratch_buf gl.toNat 0 ∧
      (FullMem c s' ⋆ R) m

private def ExtractItePairPre (c : FullCfg) (s' : FullState) (v552 v553 : BitVec 32)
    (R : Mem 64 → Prop) (l1 l2 : BitVec 32) (stk1 stk2 : BitVec 64) (swapped : Bool)
    (m : Mem 64) : Prop :=
  ∃ ws64 sa sb,
    ws64.length = c.max_vars ∧ sa.length = c.max_vars ∧ sb.length = c.max_vars ∧
      (if swapped then l1 = v553 ∧ l2 = v552 ∧ stk1 = c.pWorkStk1 ∧ stk2 = c.pWorkStk2
      else l1 = v552 ∧ l2 = v553 ∧ stk1 = c.pWorkStk2 ∧ stk2 = c.pWorkStk1) ∧
      (FullMemNoWks3 c s' ⋆ array64 c.pWsort ws64 ⋆ array64 stk1 sa ⋆ array64 stk2 sb ⋆ R) m

private theorem sep_s12 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm B A, sep_assoc]; exact h
private theorem sep_s23 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (A ⋆ (C ⋆ (B ⋆ D))) m := by rw [← sep_assoc C, sep_comm C B, sep_assoc B]; exact h
private theorem sep_s34 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (A ⋆ (B ⋆ (D ⋆ (C ⋆ E)))) m := by
  rw [← sep_assoc D, sep_comm D C, sep_assoc C]; exact h
private theorem sep5_r2l {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  rw [sep_assoc, sep_assoc, sep_assoc]; exact h
private theorem sep5_l2r {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m := by
  rw [← sep_assoc, ← sep_assoc, ← sep_assoc]; exact h
private theorem sep4_l2r {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ (B ⋆ (C ⋆ D))) m := by rw [← sep_assoc, ← sep_assoc]; exact h
private theorem sep3_l2r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h

private def ExtractItePairPost (maxA : Nat) (F_cur : List (List Nat)) (c : FullCfg)
    (s s' : FullState) (g_len g_cap : BitVec 32) (stk1 stk2 : BitVec 64) (R : Mem 64 → Prop)
    (gl' : BitVec 32) (mem' : Mem 64) : Prop :=
  ∃ scr' ws64' sa' sb',
    ws64'.length = c.max_vars ∧ sa'.length = c.max_vars ∧ sb'.length = c.max_vars ∧
      scr'.length = c.scratch_cap ∧ g_len.toNat ≤ gl'.toNat ∧ gl'.toNat ≤ g_cap.toNat ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars scr' gl'.toNat 0 ∧
      (FullMemNoWks3 c { core := s'.core, scratch := { s'.scratch with scratch_buf := scr' } } ⋆
        array64 c.pWsort ws64' ⋆ array64 stk1 sa' ⋆ array64 stk2 sb' ⋆ R) mem'

private theorem extract_ite_post_merge {maxA : Nat} {F_cur : List (List Nat)} {c : FullCfg}
    {s s' : FullState} {g_len g_cap : BitVec 32} {ws64 sa sb : List (BitVec 64)}
    {scr' : List (BitVec 32)} {stk1 stk2 : BitVec 64} {R : Mem 64 → Prop} {gl' : BitVec 32}
    {m' : Mem 64}
    (hws : ws64.length = c.max_vars) (hsa : sa.length = c.max_vars) (hsb : sb.length = c.max_vars)
    (hscr : scr'.length = c.scratch_cap) (hgl1 : g_len.toNat ≤ gl'.toNat)
    (hgl2 : gl'.toNat ≤ g_cap.toNat)
    (hpref : ∀ idx, idx < g_len.toNat → scr'[idx]? = s.scratch.scratch_buf[idx]?)
    (hseq : CongGateSeqOk maxA F_cur s.core.cur_vars scr' gl'.toNat 0)
    (hm : (FullMemNoWks3 c { core := s'.core, scratch := { s'.scratch with scratch_buf := scr' } } ⋆
      array64 c.pWsort ws64 ⋆ array64 stk1 sa ⋆ array64 stk2 sb ⋆ R) m') :
    ExtractItePairPost maxA F_cur c s s' g_len g_cap stk1 stk2 R gl' m' :=
  ⟨scr', ws64, sa, sb, hws, hsa, hsb, hscr, hgl1, hgl2, hpref, hseq, hm⟩

private theorem ite_call_copy_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hCopy : Γ.Has "full_cong_copy_condbin_m7" Spec.fullCongCopyCondbinM7Spec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s : FullState}
    {ws64 sa sb : List (BitVec 64)} {stk1 stk2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {l : Val i32} {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hd : FullDenseInvW c F0 F_cur s) (hl : l.toNat < 2 * s.core.cur_vars)
    (hws : ws64.length = c.max_vars) (hmax61 : c.max_vars < 2 ^ 61)
    (hm : (FullMemNoWks3 c s ⋆ array64 c.pWsort ws64 ⋆
      (array64 stk1 sa ⋆ (array64 stk2 sb ⋆ R))) m)
    (hk : ∀ (cnt : Val i64) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = c.max_vars → cnt.toNat ≤ c.max_vars → SortedRange64 ws' 0 cnt.toNat →
      (∀ i < cnt.toNat, CondBinElemOk F_cur s.core.cur_vars l.toNat (ws'[i]?.getD 0#64)) →
      (FullMemNoWks3 c s ⋆ array64 c.pWsort ws' ⋆ (array64 stk1 sa ⋆ (array64 stk2 sb ⋆ R))) m' →
      wp Γ Q X (k (cnt, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i64, i64]) (bs := [i64])
      "full_cong_copy_condbin_m7"
      (Arg.var c.hdr, Arg.var l, Arg.var c.pWsort, Arg.var (BitVec.ofNat 64 c.max_vars), ()) k)
      m := by
  have hmax64 : c.max_vars < 2 ^ 64 := Nat.lt_trans hmax61 (by decide)
  have hofn : (BitVec.ofNat 64 c.max_vars).toNat = c.max_vars := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmax64
  refine wp_call_of_spec _ k (hCopy (c.hdr, l, c.pWsort, BitVec.ofNat 64 c.max_vars, ()) m
    (fun r m' => wp Γ Q X (k r) m') X ⟨c, F0, F_cur, s, ws64,
     array64 stk1 sa ⋆ (array64 stk2 sb ⋆ R), rfl, hd.1, hd.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2,
     hl, hws.trans hofn.symm, by rw [hofn]; exact hmax61, hm, fun cnt ws' m' h1 h2 h3 h4 hm' => by
       rw [hofn] at h1 h2; exact hk cnt ws' m' h1 h2 h3 h4 hm'⟩)

private theorem ite_call_ext_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hExt : Γ.Has "full_cong_extract_condeq_m7" Spec.fullCongExtractCondeqM7Spec)
    {c : FullCfg} {F_cur : List (List Nat)} {cv lit : Nat}
    {ws64 dst sa_other : List (BitVec 64)} {m_cnt : Val i64} {dst_ptr other_ptr : BitVec 64}
    {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hm_le : m_cnt.toNat ≤ ws64.length) (hws_lt : ws64.length < 2 ^ 61)
    (hsort : SortedRange64 ws64 0 m_cnt.toNat)
    (hbins : ∀ i < m_cnt.toNat, CondBinElemOk F_cur cv lit (ws64[i]?.getD 0#64))
    (hdst : dst.length = c.max_vars) (hmax61 : c.max_vars < 2 ^ 61)
    (hm : (array64 c.pWsort ws64 ⋆ array64 dst_ptr dst ⋆
      (FullMemNoWks3 c s ⋆ (array64 other_ptr sa_other ⋆ R))) m)
    (hk : ∀ (u : Val i64) (dst' : List (BitVec 64)) (m' : Mem 64),
      dst'.length = c.max_vars → u.toNat ≤ c.max_vars →
      (∀ i < u.toNat, CondEqElemOk F_cur cv lit (dst'[i]?.getD 0#64)) →
      (array64 c.pWsort ws64 ⋆ array64 dst_ptr dst' ⋆
        (FullMemNoWks3 c s ⋆ (array64 other_ptr sa_other ⋆ R))) m' →
      wp Γ Q X (k (u, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "full_cong_extract_condeq_m7" (Arg.var c.pWsort, Arg.var m_cnt, Arg.var dst_ptr,
        Arg.var (BitVec.ofNat 64 c.max_vars), ()) k) m := by
  have hmax64 : c.max_vars < 2 ^ 64 := Nat.lt_trans hmax61 (by decide)
  have hofn : (BitVec.ofNat 64 c.max_vars).toNat = c.max_vars := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmax64
  refine wp_call_of_spec _ k (hExt (c.pWsort, m_cnt, dst_ptr, BitVec.ofNat 64 c.max_vars, ()) m
    (fun r m' => wp Γ Q X (k r) m') X ⟨F_cur, cv, lit, ws64, dst,
     FullMemNoWks3 c s ⋆ (array64 other_ptr sa_other ⋆ R), hm_le, hws_lt, hsort, hbins,
     hdst.trans hofn.symm, by rw [hofn]; exact hmax61, hm, fun u dst' m' h1 h2 h3 hm' => by
       rw [hofn] at h1 h2; exact hk u dst' m' h1 h2 h3 hm'⟩)

private def ite_all_prepass_expr {V : Ty → Type} {L : List Ty → Type}
    (h tick_lim pVals pArena pScr pLcnt t_off t_max : V i64)
    (kExit : Tup V [i64, i64, i64] → Expr V L [i32]) : Expr V L [i32] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ld32u (b : V i64) (idx : V i32) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => ld32 b z.1 k
  let incL (lit : V i32) (k : Expr V L [i32]) : Expr V L [i32] :=
    let ptr (k' : V i64 → Expr V L [i32]) :=
      .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, (.imm 4, ()))⟩ fun m =>
      .let_ ⟨.add i64, (.var pLcnt, (.var m.1, ()))⟩ fun p => k' p.1
    ptr fun pa => ptr fun pl => .load i32 (.var pl) fun v =>
    .let_ ⟨.add i32, (.var v, (.imm 1, ()))⟩ fun v1 => .store (t := i32) (.var v1.1) (.var pa) k
  let diffV (a b : V i32) (ok no : Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.lshr i32, (.var a, (.imm 1, ()))⟩ fun va =>
    .let_ ⟨.lshr i32, (.var b, (.imm 1, ()))⟩ fun vb =>
    .let_ ⟨.cmp .ne i32, (.var va.1, (.var vb.1, ()))⟩ fun d => .jnz (.var d.1) ok no
  let cmp0 (op : CmpOp) (lv : V i8) (t e : Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z => .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun sl =>
    .let_ ⟨.sext 8 32, (.var z.1, ())⟩ fun sz =>
    .let_ ⟨.cmp op i32, (.var sl.1, (.var sz.1, ()))⟩ fun c => .jnz (.var c.1) t e
  .group (sig := [[i64, i64, i64]]) (fun Jp => .cons (fun pp =>
    .group (sig := [[]]) (fun Jpe => .cons (fun _ => kExit pp) .nil) fun Jpe =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
    .let_ ⟨.cmp .ult i64, (.var pp.2.2.1, (.var alen, ()))⟩ fun pc1 =>
    .jnz (.var pc1.1) (.let_ ⟨.cmp .ult i64, (.var pp.2.1, (.var tick_lim, ()))⟩ fun pc2 =>
      .jnz (.var pc2.1) (ld32 pArena pp.2.2.1 fun hdr =>
        .let_ ⟨.add i64, (.var pp.2.2.1, (.imm 2, ()))⟩ fun pa3 => ld32 pArena pa3.1 fun sz =>
        .let_ ⟨.trunc 64 32, (.var pp.2.2.1, ())⟩ fun p32 =>
        .call "full_arena_next" (as := [i64, i32]) (bs := [i32])
          (Arg.var h, (Arg.var p32.1, ())) fun pnp32 =>
        .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
        .let_ ⟨.add i64, (.var pp.2.1, (.imm 1, ()))⟩ fun ptk1 =>
        .group (sig := [[i64]]) (fun Jtc => .cons (fun ptc =>
          .jump Jp.1 (.var ptc.1, (.var ptk1.1, (.var np.1, ())))) .nil) fun Jtc =>
        let skip := .jump Jtc.1 (.var pp.1, ())
        .let_ ⟨.or i32, (.imm 524288, (.imm 4194304, ()))⟩ fun pm =>
        .let_ ⟨.and i32, (.var hdr, (.var pm.1, ()))⟩ fun phm =>
        .let_ ⟨.cmp .eq i32, (.var phm.1, (.imm 0, ()))⟩ fun p1 => .jnz (.var p1.1)
          (.let_ ⟨.cmp .uge i32, (.var sz, (.imm 3, ()))⟩ fun p2 => .jnz (.var p2.1)
            (.group (sig := [[i32, i32, i32, i32, .bool, i32]]) (fun Jk_ex => .cons (fun pk_e =>
              .group (sig := [[i64]]) (fun Jtc2 => .cons (fun ptc =>
                .jump Jtc.1 (.var ptc.1, ())) .nil) fun Jtc2 =>
              let skip2 := .jump Jtc2.1 (.var pp.1, ())
              .jnz (.var pk_e.2.2.2.2.1) skip2
                (.let_ ⟨.cmp .eq i32, (.var pk_e.2.2.2.1, (.imm 3, ()))⟩ fun pu3 =>
                 .jnz (.var pu3.1) (diffV pk_e.1 pk_e.2.1
                   (diffV pk_e.1 pk_e.2.2.1 (diffV pk_e.2.1 pk_e.2.2.1
                     (incL pk_e.1 <| incL pk_e.2.1 <| incL pk_e.2.2.1 <|
                      .group (sig := [[i64]]) (fun Jtc3 => .cons (fun ptc =>
                        .jump Jtc2.1 (.var ptc.1, ())) .nil) fun Jtc3 =>
                      .let_ ⟨.cmp .ult i64, (.var pp.1, (.var t_max, ()))⟩ fun ptc =>
                      .jnz (.var ptc.1)
                        (.let_ ⟨.add i64, (.var t_off, (.var pp.1, ()))⟩ fun ps1 =>
                         .let_ ⟨.mul i64, (.var ps1.1, (.imm 4, ()))⟩ fun ps2 =>
                         .let_ ⟨.add i64, (.var pScr, (.var ps2.1, ()))⟩ fun ps3 =>
                         .let_ ⟨.trunc 64 32, (.var pp.2.2.1, ())⟩ fun p32b =>
                         .store (t := i32) (.var p32b.1) (.var ps3.1)
                           (.let_ ⟨.add i64, (.var pp.1, (.imm 1, ()))⟩ fun pt1 =>
                            .jump Jtc3.1 (.var pt1.1, ()))) (.jump Jtc3.1 (.var pp.1, ())))
                     skip2) skip2) skip2) skip2)) .nil)
            fun Jk_ex => .group (sig := [[i32, i32, i32, i32, i32]]) (fun Jk => .cons
              (fun pk => .let_ ⟨.cmp .ult i32, (.var pk.2.2.2.2.1, (.var sz, ()))⟩ fun pk1 =>
                .jnz (.var pk1.1)
                  (.let_ ⟨.add i64, (.var pp.2.2.1, (.imm 3, ()))⟩ fun pl1 =>
                   .let_ ⟨.zext 32 64, (.var pk.2.2.2.2.1, ())⟩ fun pl2 =>
                   .let_ ⟨.add i64, (.var pl1.1, (.var pl2.1, ()))⟩ fun pl3 =>
                   ld32 pArena pl3.1 fun l => .let_ ⟨.zext 32 64, (.var l, ())⟩ fun pl6 =>
                   .let_ ⟨.add i64, (.var pVals, (.var pl6.1, ()))⟩ fun pl7 =>
                   .load i8 (.var pl7.1) fun lv =>
                   cmp0 .sgt lv
                     (.jump Jk_ex.1 (.var pk.1, (.var pk.2.1, (.var pk.2.2.1,
                       (.var pk.2.2.2.1, (.imm true, (.var pk.2.2.2.2.1, ())))))))
                     (.group (sig := [[i32, i32, i32, i32]]) (fun Jsk => .cons (fun psk =>
                        .let_ ⟨.add i32, (.var pk.2.2.2.2.1, (.imm 1, ()))⟩ fun pk_1 =>
                        .jump Jk.1 (.var psk.1, (.var psk.2.1, (.var psk.2.2.1, (.var psk.2.2.2.1,
                          (.var pk_1.1, ())))))) .nil) fun Jsk =>
                      cmp0 .eq lv
                        (.group (sig := [[i32, i32, i32]]) (fun Ju => .cons (fun pu =>
                           .let_ ⟨.add i32, (.var pk.2.2.2.1, (.imm 1, ()))⟩ fun pu1 =>
                           .let_ ⟨.cmp .ugt i32, (.var pu1.1, (.imm 3, ()))⟩ fun pu2 =>
                           .jnz (.var pu2.1)
                             (.jump Jk_ex.1 (.var pu.1, (.var pu.2.1, (.var pu.2.2.1, (.var pu1.1,
                               (.imm false, (.var pk.2.2.2.2.1, ())))))))
                             (.jump Jsk.1 (.var pu.1, (.var pu.2.1, (.var pu.2.2.1,
                               (.var pu1.1, ())))))) .nil) fun Ju =>
                         .let_ ⟨.cmp .eq i32, (.var pk.2.2.2.1, (.imm 0, ()))⟩ fun pb0 =>
                         .jnz (.var pb0.1) (.jump Ju.1 (.var l, (.var pk.2.1, (.var pk.2.2.1, ()))))
                           (.group (sig := [[i32, i32]]) (fun Ju1 => .cons (fun pu1 =>
                              .jump Ju.1 (.var pk.1, (.var pu1.1, (.var pu1.2.1, ())))) .nil)
                            fun Ju1 =>
                            .let_ ⟨.cmp .eq i32, (.var pk.2.2.2.1, (.imm 1, ()))⟩ fun pb1 =>
                            .jnz (.var pb1.1) (.jump Ju1.1 (.var l, (.var pk.2.2.1, ())))
                              (.group (sig := [[i32]]) (fun Ju2 => .cons (fun pu2 =>
                                 .jump Ju1.1 (.var pk.2.1, (.var pu2.1, ()))) .nil) fun Ju2 =>
                               .let_ ⟨.cmp .eq i32, (.var pk.2.2.2.1, (.imm 2, ()))⟩ fun pb2 =>
                               .jnz (.var pb2.1) (.jump Ju2.1 (.var l, ()))
                                 (.jump Ju2.1 (.var pk.2.2.1, ())))))
                        (.jump Jsk.1 (.var pk.1, (.var pk.2.1, (.var pk.2.2.1,
                          (.var pk.2.2.2.1, ())))))))
                  (.jump Jk_ex.1 (.var pk.1, (.var pk.2.1, (.var pk.2.2.1, (.var pk.2.2.2.1,
                    (.imm false, (.var pk.2.2.2.2.1, ())))))))) .nil)
              fun Jk => .jump Jk.1 (.imm 0, (.imm 0, (.imm 0, (.imm 0, (.imm 0, ())))))) skip) skip)
          (.jump Jpe.1 ())) (.jump Jpe.1 ())) .nil)
  fun Jp => .jump Jp.1 (.imm 0, (.imm 0, (.imm 0, ())))

private theorem ite_all_prepass_wp (Γ : Env) (hNext : Γ.Has "full_arena_next" fullArenaNextSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s s_lc : FullState}
    {g_cap : BitVec 32} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {mlc : Mem 64}
    {tick_lim pVals pArena pScr pLcnt t_off t_max : Val i64}
    {kExit : Tup Val [i64, i64, i64] → Expr Val Cont [i32]}
    (hVals : pVals = c.pVals) (hAr : pArena = c.pArena) (hScr : pScr = c.pScratchBuf)
    (hLcnt : pLcnt = c.pTarjanReach) (hoff : t_off = g_cap.setWidth 64)
    (hmax : t_max = BitVec.ofNat 64 c.scratch_cap - g_cap.setWidth 64)
    (hd0 : FullDenseInvW c F0 F_cur s) (hd_lc : FullDenseInvW c F0 F_cur s_lc)
    (hpr_lc : IteStatePres s s_lc) (hscr_lc : s_lc.scratch.scratch_buf = s.scratch.scratch_buf)
    (hcap_scr : g_cap.toNat ≤ c.scratch_cap) (hcv3 : 3 ≤ s.core.cur_vars)
    (hmlc : (FullMem c s_lc ⋆ R) mlc)
    (hk : ∀ (t_cnt_f ticks_f p_f : Val i64) (mpe : Mem 64),
      (∃ s_pe : FullState, FullDenseInvW c F0 F_cur s_pe ∧ IteStatePres s s_pe ∧
        t_cnt_f.toNat ≤ c.scratch_cap - g_cap.toNat ∧
        (∀ idx, idx < g_cap.toNat →
          s_pe.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) ∧
        (∀ j, j < t_cnt_f.toNat →
          let cr := (s_pe.scratch.scratch_buf[g_cap.toNat + j]?.getD 0#32).toNat
          cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧
          3 ≤ fullArenaClauseSize s cr) ∧
        (FullMem c s_pe ⋆ R) mpe) →
      wp Γ Q X (kExit (t_cnt_f, ticks_f, p_f, ())) mpe) :
    wp Γ Q X (ite_all_prepass_expr c.hdr tick_lim pVals pArena pScr pLcnt t_off t_max kExit)
      mlc := by
  subst hVals hAr hScr hLcnt hoff hmax
  have hmx := c.hmaxv; have hac := c.harena; have hsc := c.hscr; unfold dimacsBound at hmx hac hsc
  have hscr_lt64 : c.scratch_cap < 2 ^ 64 := by omega
  have hto_n : (g_cap.setWidth 64).toNat = g_cap.toNat := bv_zext32_toNat g_cap
  have htmax_n : (BitVec.ofNat 64 c.scratch_cap - g_cap.setWidth 64).toNat =
      c.scratch_cap - g_cap.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [hto_n, bv64_ofNat_toNat_lt hscr_lt64]; exact hcap_scr)),
      bv64_ofNat_toNat_lt hscr_lt64, hto_n]
  unfold ite_all_prepass_expr
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (t_cnt, _ticks, p, ()) mp => ItePrepassInv F0 F_cur c s g_cap R p t_cnt mp)
    (fun (_, _, p, ()) _ => s.core.arena_len - p.toNat)
    (fun Jp hJp => by
      have h0_mem : 0 = s.core.arena_len ∨ 0 ∈ fullArenaClauseRefs s :=
        (Nat.eq_zero_or_pos s.core.arena_len).elim (Or.inl ∘ Eq.symm)
          (fun hp => Or.inr (fullArenaClauseRefs_zero_mem hd0.2.1 hp))
      c0_hsteps!; exact hJp (0#64, 0#64, 0#64, ()) mlc ⟨s_lc, hd_lc, hpr_lc, Nat.zero_le _,
        h0_mem, Nat.zero_le _, fun _ _ => by rw [hscr_lc],
        fun _ hj => absurd hj (Nat.not_lt_zero _), hmlc⟩)
    (fun Jp (t_cnt, ticks, p, ()) mp ⟨s_p, hd_p, hpr_p, hp_le, hp_mem, ht_le, hpref_p, hcr_p,
      hmp⟩ ihp => ?_)
  c0_hsteps_nogrp
  refine wp_join_group (ts := [])
    (fun () mpe => ∃ s_pe : FullState,
      FullDenseInvW c F0 F_cur s_pe ∧ IteStatePres s s_pe ∧
      t_cnt.toNat ≤ c.scratch_cap - g_cap.toNat ∧
      (∀ idx, idx < g_cap.toNat → s_pe.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) ∧
      (∀ j, j < t_cnt.toNat →
        let cr := (s_pe.scratch.scratch_buf[g_cap.toNat + j]?.getD 0#32).toNat
        cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧
        3 ≤ fullArenaClauseSize s cr) ∧
      (FullMem c s_pe ⋆ R) mpe)
    (fun _ ⟨⟩ mpe h => by c0_hsteps!; exact hk t_cnt ticks p mpe h) ?_
  intro Jpe hJpe; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJpe () mp ⟨s_p, hd_p, hpr_p, ht_le, hpref_p, hcr_p, hmp⟩
  have hlt_p := hc; have := hd_p.1.core_ok.arena_len_le
  rw [Nat.mod_eq_of_lt (by omega)] at hlt_p
  have hp_lt : p.toNat < s.core.arena_len := by rw [← hpr_p.2.2.2.2.2.1]; exact hlt_p
  clear hc; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJpe () mp ⟨s_p, hd_p, hpr_p, ht_le, hpref_p, hcr_p, hmp⟩
  have hp_ref : p.toNat ∈ fullArenaClauseRefs s := hp_mem.resolve_left (by omega)
  have hp_ref_p : p.toNat ∈ fullArenaClauseRefs s_p := by
    unfold fullArenaClauseRefs fullArenaClauseRefsCore
    rw [hpr_p.2.2.2.2.1, hpr_p.2.2.2.2.2.1]; exact hp_ref
  have hp_wf := hd_p.2.1.arena.refs_wf p.toNat hp_ref_p
  have hp_arr0 : p.toNat < s_p.core.arena.length := by
    have := hd_p.1.core_ok.arena_len_le; have := hd_p.1.core_ok.arena_len_arr; omega
  have hp2_n : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
  have hp_arr2 : (p + 2#64).toNat < s_p.core.arena.length := by
    rw [hp2_n]; have := hd_p.1.core_ok.arena_len_le; have := hd_p.1.core_ok.arena_len_arr; omega
  have hp_32n : (p.setWidth 32).toNat = p.toNat := by bv_omega
  clear hc; c0_hsteps!; c0_hcall hNext
  refine ⟨c, s_p, R, rfl, hd_p.1, hmp, ?_⟩
  let np_nat := fullArenaNextOff s_p.core.arena s_p.core.arena_len p.toNat
  have hnp_bds := fullArenaNextOff_bounds (ar := s_p.core.arena) (alen := s_p.core.arena_len)
    (cref := p.toNat) hp_wf.1
  let np := (BitVec.ofNat 32 (fullArenaNextOff s_p.core.arena s_p.core.arena_len
    (p.setWidth 32).toNat)).setWidth 64
  have hnp_n : np.toNat = np_nat := by
    dsimp only [np, np_nat]; rw [hp_32n, bv_zext32_toNat, bv32_ofNat_toNat_lt (by omega)]
  have hnp_mem : np_nat = s.core.arena_len ∨ np_nat ∈ fullArenaClauseRefs s := by
    have h := fullArenaClauseRefs_next_or_end hd_p.2.1 hp_ref_p
    rcases h with h | h
    · exact Or.inl (by dsimp only [np_nat]; rw [← hpr_p.2.2.2.2.2.1]; exact h)
    · refine Or.inr ?_; unfold fullArenaClauseRefs fullArenaClauseRefsCore
      rw [← hpr_p.2.2.2.2.1, ← hpr_p.2.2.2.2.2.1]; exact h
  have hsz_eq : fullArenaClauseSizeCore s_p.core p.toNat =
      (s_p.core.arena[(p + 2#64).toNat]'hp_arr2).toNat := by
    unfold fullArenaClauseSizeCore; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hp2_n.symm _ _)
  let hdr := s_p.core.arena[p.toNat]'hp_arr0
  let sz := s_p.core.arena[(p + 2#64).toNat]'hp_arr2
  have hnp_r : np.toNat ≤ s.core.arena_len := by rw [hnp_n, ← hpr_p.2.2.2.2.2.1]; exact hnp_bds.2
  have hnp_m : np.toNat = s.core.arena_len ∨ np.toNat ∈ fullArenaClauseRefs s := hnp_n ▸ hnp_mem
  c0_hsteps_nogrp
  refine wp_join_group (ts := [i64])
    (fun (t_cnt', ()) m' => ItePrepassInv F0 F_cur c s g_cap R np t_cnt' m')
    (fun _ ⟨t_cnt', ⟨⟩⟩ m' hinv' => by
      c0_hsteps!; exact ihp (t_cnt', ticks + 1#64, np, ()) m' (by dsimp only; rw [hnp_n]; omega)
        hinv') ?_
  intro Jtc hJtc; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJtc (t_cnt, ()) mp ⟨s_p, hd_p, hpr_p, hnp_r, hnp_m, ht_le, hpref_p, hcr_p,
      hmp⟩
  have h48_0 : (hdr &&& 0x00480000#32) = 0#32 := hc; clear hc
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJtc (t_cnt, ()) mp ⟨s_p, hd_p, hpr_p, hnp_r, hnp_m, ht_le, hpref_p, hcr_p,
      hmp⟩
  have hsz3 : 3 ≤ sz.toNat := by
    have hp2_hc : (p.toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 = (p + 2#64).toNat := by
      bv_omega
    have hhc := hc; rw [list_getElem_congr hp2_hc (hp2_hc ▸ hp_arr2) hp_arr2] at hhc
    simpa only [sz, show BitVec.toNat (3 : BitVec 32) = 3 from rfl, Nat.not_lt] using hhc
  have hng_p : fullArenaClauseGarb s_p p.toNat = false := by
    unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
    rw [List.getElem?_eq_getElem hp_arr0, Option.getD_some]; exact garb_false_of_and_480000 h48_0
  have hng_s : fullArenaClauseGarb s p.toNat = false := by
    unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore at hng_p ⊢
    rwa [← hpr_p.2.2.2.2.1]
  have hsz_s : 3 ≤ fullArenaClauseSize s p.toNat := by
    rw [show fullArenaClauseSize s p.toNat = fullArenaClauseSizeCore s_p.core p.toNat by
      unfold fullArenaClauseSize fullArenaClauseSizeCore; rw [hpr_p.2.2.2.2.1], hsz_eq]; exact hsz3
  have htr_p_lt : ∀ x : BitVec 32, x.toNat < 2 * s.core.cur_vars →
      (x.setWidth 64).toNat < s_p.scratch.tarjan_reach.length := fun x hx => by
    rw [bv_zext32_toNat, hd_p.1.scratch_ok.tarjan_reach_len]
    have := hd_p.1.core_ok.cur_vars_le; rw [hpr_p.1] at this; omega
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [i32, i32, i32, i32, .bool, i32])
    (fun (c0, c1, c2, _u, _s, _k, ()) mk => mk = mp ∧ c0.toNat < 2 * s.core.cur_vars ∧
      c1.toNat < 2 * s.core.cur_vars ∧ c2.toNat < 2 * s.core.cur_vars) ?_ ?_
  · rintro _ ⟨c0, c1, c2, usz, sat, _k, ⟨⟩⟩ mk ⟨hmk, hc0, hc1, hc2⟩; subst mk
    refine wp_join_group (ts := [i64])
      (fun (t_cnt', ()) m' => ItePrepassInv F0 F_cur c s g_cap R np t_cnt' m')
      (fun _ ⟨t_cnt', ⟨⟩⟩ m' hinv' => by c0_hsteps!; exact hJtc (t_cnt', ()) m' hinv') ?_
    intro Jtc2 hJtc2
    have hc0_tr := htr_p_lt c0 hc0; have hc1_tr := htr_p_lt c1 hc1; have hc2_tr := htr_p_lt c2 hc2
    let tr1 := s_p.scratch.tarjan_reach.set (c0.setWidth 64).toNat
      (s_p.scratch.tarjan_reach[(c0.setWidth 64).toNat]'hc0_tr + 1#32)
    have hc1_tr1 : (c1.setWidth 64).toNat < tr1.length := by rw [List.length_set]; exact hc1_tr
    let tr2 := tr1.set (c1.setWidth 64).toNat (tr1[(c1.setWidth 64).toNat]'hc1_tr1 + 1#32)
    have hc2_tr2 : (c2.setWidth 64).toNat < tr2.length := by
      rw [List.length_set, List.length_set]; exact hc2_tr
    let tr3 := tr2.set (c2.setWidth 64).toNat (tr2[(c2.setWidth 64).toNat]'hc2_tr2 + 1#32)
    let s_p3 : FullState := { s_p with scratch := { s_p.scratch with tarjan_reach := tr3 } }
    have hd_p3 := fid_denseInvW_with_tr hd_p (tr' := tr3)
      (by simp [tr1, tr2, tr3, hd_p.1.scratch_ok.tarjan_reach_len])
    c0_hsteps_nogrp
    · c0_hsteps!; exact hJtc2 (t_cnt, ()) mp ⟨s_p, hd_p, hpr_p, hnp_r, hnp_m, ht_le, hpref_p,
        hcr_p, hmp⟩
    · refine wp_join_group (ts := [i64])
        (fun (t_cnt', ()) m' => ItePrepassInv F0 F_cur c s g_cap R np t_cnt' m')
        (fun _ ⟨t_cnt', ⟨⟩⟩ m' hinv' => by c0_hsteps!; exact hJtc2 (t_cnt', ()) m' hinv') ?_
      intro Jtc3 hJtc3; c0_hsplit
      · have ht_lt : t_cnt.toNat < c.scratch_cap - g_cap.toNat := by bv_omega
        have ht1 : (t_cnt + 1#64).toNat = t_cnt.toNat + 1 := by bv_omega
        have ht_idx : (g_cap.setWidth 64 + t_cnt).toNat = g_cap.toNat + t_cnt.toNat := by
          rw [BitVec.toNat_add, hto_n, Nat.mod_eq_of_lt (by omega)]
        have hscr_len_p := hd_p3.1.scratch_ok.scratch_buf_len
        have ht_arr : (g_cap.setWidth 64 + t_cnt).toNat < s_p3.scratch.scratch_buf.length := by
          rw [ht_idx, hscr_len_p]; omega
        have hpush := ite_prepass_push_scr_ok (s := s) (s' := s_p3)
          (by rw [hscr_len_p, hd0.1.scratch_ok.scratch_buf_len])
          (by rw [hd0.1.scratch_ok.scratch_buf_len]; exact hcap_scr)
          (by rw [hd0.1.scratch_ok.scratch_buf_len]; exact ht_lt)
          hpref_p hcr_p (by omega) hp_ref hng_s hsz_s
        clear hc; c0_hsteps!
        exact hJtc3 (t_cnt + 1#64, ()) _ ⟨_, fullDenseInvW_with_scr hd_p3
          (by simp [hscr_len_p]), hpr_p, hnp_r, hnp_m, by omega, by rw [ht_idx]; exact hpush.1,
          by rw [ht1, ht_idx]; exact hpush.2, hm⟩
      · c0_hsteps!; exact hJtc3 (t_cnt, ()) _ ⟨s_p3, hd_p3, hpr_p, hnp_r, hnp_m, ht_le, hpref_p,
          hcr_p, hm⟩
    all_goals (c0_hsteps!; exact hJtc2 (t_cnt, ()) mp ⟨s_p, hd_p, hpr_p, hnp_r, hnp_m, ht_le,
      hpref_p, hcr_p, hmp⟩)
  · intro Jk_ex hJk_ex
    refine wp_loop_inv (ts := [i32, i32, i32, i32, i32])
      (fun (c0, c1, c2, usz, k, ()) mk => mk = mp ∧ k.toNat ≤ sz.toNat ∧
        c0.toNat < 2 * s.core.cur_vars ∧ c1.toNat < 2 * s.core.cur_vars ∧
        c2.toNat < 2 * s.core.cur_vars)
      (fun (_, _, _, _, k, ()) _ => sz.toNat - k.toNat) ?_ ?_
    · intro Jk hJk; c0_hsteps!; exact hJk (0#32, 0#32, 0#32, 0#32, 0#32, ()) mp
        ⟨rfl, Nat.zero_le _, by simp; omega, by simp; omega, by simp; omega⟩
    rintro Jk ⟨c0, c1, c2, usz, k, ⟨⟩⟩ mk ⟨hmk, hk_le, hc0, hc1, hc2⟩ ihk; subst mk
    c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJk_ex (c0, c1, c2, usz, false, k, ()) mp ⟨rfl, hc0, hc1, hc2⟩
    have hk_lt : k.toNat < sz.toNat := hc; have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
    have h_a1 : (p + 3#64).toNat = p.toNat + 3 := by bv_omega
    have hl_idx : (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by bv_omega
    have hpf_ar : p.toNat + 3 + sz.toNat ≤ s_p.core.arena.length := by
      have := hp_wf.2.2.1; have := hd_p.1.core_ok.arena_len_le
      have := hd_p.1.core_ok.arena_len_arr; have := hsz_eq; dsimp only [sz]; omega
    have hl_arr : (p + 3#64 + k.setWidth 64).toNat < s_p.core.arena.length := by rw [hl_idx]; omega
    let l := s_p.core.arena[(p + 3#64 + k.setWidth 64).toNat]'hl_arr
    have hl_mem : l.toNat ∈ fullArenaClauseLitsCore s_p.core p.toNat :=
      (mem_fullArenaClauseLitsCore_iff
        (by dsimp only [sz] at hpf_ar; rw [hsz_eq]; exact hpf_ar)).mpr
        ⟨k.toNat, by dsimp only [sz] at hk_lt; rw [hsz_eq]; exact hk_lt,
        congrArg BitVec.toNat (list_getElem_congr hl_idx.symm _ _)⟩
    have hl_lt : l.toNat < 2 * s.core.cur_vars := by
      rw [← hpr_p.1]; exact hd_p.2.1.arena.lits_lt p.toNat hp_ref_p hng_p l.toNat hl_mem
    have hl_vals : (l.setWidth 64).toNat < s_p.core.vals.length := by
      rw [bv_zext32_toNat, hd_p.1.core_ok.vals_len]
      have := hd_p.1.core_ok.cur_vars_le; rw [hpr_p.1] at this; omega
    clear hc; c0_hsteps_nogrp; c0_hsplit
    · c0_hsteps!; exact hJk_ex (c0, c1, c2, usz, true, k, ()) mp ⟨rfl, hc0, hc1, hc2⟩
    clear hc; refine wp_join_group (ts := [i32, i32, i32, i32]) (fun (c0', c1', c2', usz', ()) mk =>
        mk = mp ∧ c0'.toNat < 2 * s.core.cur_vars ∧ c1'.toNat < 2 * s.core.cur_vars ∧
        c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c0', c1', c2', usz', ⟨⟩⟩ mk' ⟨hmk', hc0', hc1', hc2'⟩ => by
        subst mk'; c0_hsteps!; exact ihk (c0', c1', c2', usz', k + 1#32, ()) mp
          (by dsimp only; omega) ⟨rfl, by omega, hc0', hc1', hc2'⟩) ?_
    intro Jsk hJsk; c0_hsteps_nogrp; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJsk (c0, c1, c2, usz, ()) mp ⟨rfl, hc0, hc1, hc2⟩
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [i32, i32, i32]) (fun (c0', c1', c2', ()) mk =>
        mk = mp ∧ c0'.toNat < 2 * s.core.cur_vars ∧ c1'.toNat < 2 * s.core.cur_vars ∧
        c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c0', c1', c2', ⟨⟩⟩ mk ⟨_hmk2, hc0', hc1', hc2'⟩ => by
        subst mk; c0_hsplit
        · c0_hsteps!; exact hJk_ex (c0', c1', c2', usz + 1#32, false, k, ()) mp
            ⟨rfl, hc0', hc1', hc2'⟩
        · c0_hsteps!; exact hJsk (c0', c1', c2', usz + 1#32, ()) mp ⟨rfl, hc0', hc1', hc2'⟩) ?_
    intro Ju hJu; c0_hsplit
    · c0_hsteps!; exact hJu (l, c1, c2, ()) mp ⟨rfl, hl_lt, hc1, hc2⟩
    refine wp_join_group (ts := [i32, i32]) (fun (c1', c2', ()) mk =>
        mk = mp ∧ c1'.toNat < 2 * s.core.cur_vars ∧ c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c1', c2', ⟨⟩⟩ mk' ⟨hmk', hc1', hc2'⟩ => by
        subst mk'; c0_hsteps!; exact hJu (c0, c1', c2', ()) mp ⟨rfl, hc0, hc1', hc2'⟩) ?_
    intro Ju1 hJu1; c0_hsplit
    · c0_hsteps!; exact hJu1 (l, c2, ()) mp ⟨rfl, hl_lt, hc2⟩
    refine wp_join_group (ts := [i32])
      (fun (c2', ()) mk => mk = mp ∧ c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c2', ⟨⟩⟩ mk2 ⟨hmk2, hc2'⟩ => by
        subst mk2; c0_hsteps!; exact hJu1 (c1, c2', ()) mp ⟨rfl, hc1, hc2'⟩) ?_
    intro Ju2 hJu2; c0_hsplit
    · c0_hsteps!; exact hJu2 (l, ()) mp ⟨rfl, hl_lt⟩
    · c0_hsteps!; exact hJu2 (c2, ()) mp ⟨rfl, hc2⟩

private def ite_all_push_expr {V : Ty → Type} {L : List Ty → Type}
    (h tick_lim pVals pArena pScr pLcnt t_off t_cnt ticks_in : V i64)
    (kExit : Tup V [i64, .bool, i64] → Expr V L [i32]) : Expr V L [i32] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ldLcnt (lit : V i32) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun z => ld32 pLcnt z.1 k
  let ldLcntX (lit : V i32) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.xor i32, (.var lit, (.imm 1, ()))⟩ fun x => ldLcnt x.1 k
  let chkTw (lit : V i32) (acc : Arg V i32) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .group (sig := [[i32]]) (fun J => .cons (fun r => k r.1) .nil) fun J =>
    ldLcnt lit fun v0 => .let_ ⟨.cmp .ugt i32, (.var v0, (.imm 1, ()))⟩ fun c0 =>
    .jnz (.var c0.1) (ldLcntX lit fun v1 =>
      .let_ ⟨.cmp .ugt i32, (.var v1, (.imm 1, ()))⟩ fun c1 => .jnz (.var c1.1)
        (.let_ ⟨.add i32, (acc, (.imm 1, ()))⟩ fun a1 => .jump J.1 (.var a1.1, ()))
        (.jump J.1 (acc, ()))) (.jump J.1 (acc, ()))
  .group (sig := [[i64, .bool, i64]]) (fun Jbr => .cons kExit .nil) fun Jbr =>
  .group (sig := [[i64, .bool, i64]]) (fun Jti => .cons (fun pt =>
    let brk := .jump Jbr.1 (.var pt.1, (.var pt.2.1, (.var pt.2.2.1, ())))
    .let_ ⟨.cmp .ult i64, (.var pt.2.2.1, (.var t_cnt, ()))⟩ fun pc1 => .jnz (.var pc1.1)
      (.let_ ⟨.cmp .ult i64, (.var pt.1, (.var tick_lim, ()))⟩ fun pc2 => .jnz (.var pc2.1)
        (.let_ ⟨.add i64, (.var t_off, (.var pt.2.2.1, ()))⟩ fun pa1 => ld32 pScr pa1.1 fun cr =>
         .let_ ⟨.zext 32 64, (.var cr, ())⟩ fun pa4 =>
         .let_ ⟨.add i64, (.var pa4.1, (.imm 2, ()))⟩ fun pa5 => ld32 pArena pa5.1 fun sz =>
         .group (sig := [[i32, i32, i32, i32, i32]]) (fun Jk => .cons (fun pk =>
           .let_ ⟨.cmp .ult i32, (.var pk.2.2.2.2.1, (.var sz, ()))⟩ fun pk1 => .jnz (.var pk1.1)
             (.let_ ⟨.zext 32 64, (.var cr, ())⟩ fun pl1 =>
              .let_ ⟨.add i64, (.var pl1.1, (.imm 3, ()))⟩ fun pl2 =>
              .let_ ⟨.zext 32 64, (.var pk.2.2.2.2.1, ())⟩ fun pl3 =>
              .let_ ⟨.add i64, (.var pl2.1, (.var pl3.1, ()))⟩ fun pl4 => ld32 pArena pl4.1 fun l =>
              .group (sig := [[i32, i32, i32, i32]]) (fun Jlv => .cons (fun plv =>
                .let_ ⟨.add i32, (.var pk.2.2.2.2.1, (.imm 1, ()))⟩ fun pk_1 =>
                .jump Jk.1 (.var plv.1, (.var plv.2.1, (.var plv.2.2.1,
                  (.var plv.2.2.2.1, (.var pk_1.1, ())))))) .nil) fun Jlv =>
              .let_ ⟨.zext 32 64, (.var l, ())⟩ fun pv1 =>
              .let_ ⟨.add i64, (.var pVals, (.var pv1.1, ()))⟩ fun pv2 => .load i8 (.var pv2.1)
                fun lv => .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pv3 =>
              .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun pv4 =>
              .let_ ⟨.sext 8 32, (.var pv3.1, ())⟩ fun pv5 => .let_ ⟨.cmp .eq i32,
                (.var pv4.1, (.var pv5.1, ()))⟩ fun pv6 => .jnz (.var pv6.1)
                (.group (sig := [[i32, i32, i32]]) (fun Ju => .cons (fun pu =>
                   .let_ ⟨.add i32, (.var pk.2.2.2.1, (.imm 1, ()))⟩ fun pu1 =>
                   .jump Jlv.1 (.var pu.1, (.var pu.2.1, (.var pu.2.2.1, (.var pu1.1, ()))))) .nil)
                 fun Ju => .let_ ⟨.cmp .eq i32, (.var pk.2.2.2.1, (.imm 0, ()))⟩ fun pu0 =>
                 .jnz (.var pu0.1) (.jump Ju.1 (.var l, (.var pk.2.1, (.var pk.2.2.1, ()))))
                   (.group (sig := [[i32, i32]]) (fun Ju1 => .cons (fun pu1 =>
                      .jump Ju.1 (.var pk.1, (.var pu1.1, (.var pu1.2.1, ())))) .nil) fun Ju1 =>
                    .let_ ⟨.cmp .eq i32, (.var pk.2.2.2.1, (.imm 1, ()))⟩ fun pu1b =>
                    .jnz (.var pu1b.1) (.jump Ju1.1 (.var l, (.var pk.2.2.1, ())))
                      (.jump Ju1.1 (.var pk.2.1, (.var l, ())))))
                (.jump Jlv.1 (.var pk.1, (.var pk.2.1, (.var pk.2.2.1, (.var pk.2.2.2.1, ()))))))
             (.group (sig := [[i64, .bool]]) (fun Jtw => .cons (fun ptw =>
                .let_ ⟨.add i64, (.var pt.2.2.1, (.imm 1, ()))⟩ fun pti1 =>
                .jump Jti.1 (.var ptw.1, (.var ptw.2.1, (.var pti1.1, ())))) .nil) fun Jtw =>
              let noPush := .jump Jtw.1 (.var pt.1, (.var pt.2.1, ()))
              let failOom (ap : Arg V .bool) :=
                .let_ ⟨.add i64, (.var h, (.imm 760, ()))⟩ fun po =>
                .store (t := i64) (.imm 0) (.var po.1)
                  (.jump Jbr.1 (.var pt.1, (ap, (.var pt.2.2.1, ()))))
              .let_ ⟨.cmp .eq i32, (.var pk.2.2.2.1, (.imm 3, ()))⟩ fun q1 => .jnz (.var q1.1)
                (ldLcntX pk.1 fun c0n => .let_ ⟨.cmp .ugt i32, (.var c0n, (.imm 0, ()))⟩ fun qc0 =>
                 .jnz (.var qc0.1) (ldLcntX pk.2.1 fun c1n =>
                  .let_ ⟨.cmp .ugt i32, (.var c1n, (.imm 0, ()))⟩ fun qc1 => .jnz (.var qc1.1)
                    (ldLcntX pk.2.2.1 fun c2n =>
                     .let_ ⟨.cmp .ugt i32, (.var c2n, (.imm 0, ()))⟩ fun qc2 => .jnz (.var qc2.1)
                       (chkTw pk.1 (.imm 0) fun tw1 => chkTw pk.2.1 (.var tw1) fun tw2 =>
                        chkTw pk.2.2.1 (.var tw2) fun tw3 =>
                        .group (sig := [[i64, .bool]]) (fun Jtw2 => .cons (fun ptw =>
                           .jump Jtw.1 (.var ptw.1, (.var ptw.2.1, ()))) .nil) fun Jtw2 =>
                        .let_ ⟨.cmp .uge i32, (.var tw3, (.imm 2, ()))⟩ fun pw =>
                        .jnz (.var pw.1)
                          (.let_ ⟨.and i32, (.var sz, (.imm 2147483647, ()))⟩ fun w0p =>
                           .call "full_watch_push" (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                             (Arg.var h, (Arg.var pk.1, (Arg.var w0p.1, (Arg.var cr,
                             (Arg.imm 2, ()))))) fun pok0 => .jnz (.var pok0.1)
                            (.call "full_watch_push" (as := [i64, i32, i32, i32, i32])
                               (bs := [.bool]) (Arg.var h, (Arg.var pk.2.1, (Arg.var w0p.1,
                               (Arg.var cr, (Arg.imm 2, ()))))) fun pok1 => .jnz (.var pok1.1)
                               (.call "full_watch_push" (as := [i64, i32, i32, i32, i32])
                                  (bs := [.bool]) (Arg.var h, (Arg.var pk.2.2.1, (Arg.var w0p.1,
                                  (Arg.var cr, (Arg.imm 2, ()))))) fun pok2 => .jnz (.var pok2.1)
                                  (.let_ ⟨.add i64, (.var pt.1, (.imm 3, ()))⟩ fun pt3 =>
                                   .jump Jtw2.1 (.var pt3.1, (.imm true, ())))
                                  (failOom (.imm true)))
                               (failOom (.imm true)))
                            (failOom (.var pt.2.1)))
                          (.jump Jtw2.1 (.var pt.1, (.var pt.2.1, ()))))
                        noPush) noPush) noPush) noPush)) .nil)
         fun Jk => .jump Jk.1 (.imm 0, (.imm 0, (.imm 0, (.imm 0, (.imm 0, ())))))) brk) brk) .nil)
  fun Jti => .jump Jti.1 (.var ticks_in, (.imm false, (.imm 0, ())))

private theorem ite_all_push_wp (Γ : Env)
    (hWatchPush : Γ.Has "full_watch_push" fullWatchPushSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s s_pe : FullState}
    {g_cap : BitVec 32} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {mpe : Mem 64}
    {tick_lim pVals pArena pScr pLcnt t_off t_cnt ticks_in : Val i64}
    {kExit : Tup Val [i64, .bool, i64] → Expr Val Cont [i32]}
    (hVals : pVals = c.pVals) (hAr : pArena = c.pArena) (hScr : pScr = c.pScratchBuf)
    (hLcnt : pLcnt = c.pTarjanReach) (hoff : t_off = g_cap.setWidth 64)
    (hd_pe : FullDenseInvW c F0 F_cur s_pe) (hpr_pe : IteStatePres s s_pe)
    (ht_f : t_cnt.toNat ≤ c.scratch_cap - g_cap.toNat)
    (hcr_f : ∀ j, j < t_cnt.toNat →
      let cr := (s_pe.scratch.scratch_buf[g_cap.toNat + j]?.getD 0#32).toNat
      cr ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s cr = false ∧ 3 ≤ fullArenaClauseSize s cr)
    (hmpe : (FullMem c s_pe ⋆ R) mpe)
    (hk : ∀ (ticks_b : Val i64) (any_pushed : Bool) (ti_b : Val i64) (mpb : Mem 64),
      (∃ s_pb : FullState, FullDenseInvW c F0 F_cur s_pb ∧ IteStatePres s s_pb ∧
        s_pb.scratch.tarjan_reach = s_pe.scratch.tarjan_reach ∧
        s_pb.scratch.scratch_buf = s_pe.scratch.scratch_buf ∧ (FullMem c s_pb ⋆ R) mpb) →
      wp Γ Q X (kExit (ticks_b, any_pushed, ti_b, ())) mpb) :
    wp Γ Q X (ite_all_push_expr c.hdr tick_lim pVals pArena pScr pLcnt t_off t_cnt ticks_in
      kExit) mpe := by
  subst hVals hAr hScr hLcnt hoff
  have hmx := c.hmaxv; have hac := c.harena; have hsc := c.hscr; unfold dimacsBound at hmx hac hsc
  have hto_n : (g_cap.setWidth 64).toNat = g_cap.toNat := bv_zext32_toNat g_cap
  unfold ite_all_push_expr; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64, .bool, i64]) (fun (_ticks_b, _any_p, _ti, ()) mpb =>
      ∃ s_pb : FullState, FullDenseInvW c F0 F_cur s_pb ∧ IteStatePres s s_pb ∧
      s_pb.scratch.tarjan_reach = s_pe.scratch.tarjan_reach ∧
      s_pb.scratch.scratch_buf = s_pe.scratch.scratch_buf ∧ (FullMem c s_pb ⋆ R) mpb)
    (fun _ ⟨ticks_b, any_p, ti_b, ⟨⟩⟩ mpb h => by c0_hsteps!; exact hk ticks_b any_p ti_b mpb h) ?_
  intro Jbr hJbr
  refine wp_loop_inv (ts := [i64, .bool, i64])
    (fun (_ticks_t, _any_p, ti, ()) mt => ItePushInv F0 F_cur c s s_pe g_cap t_cnt R ti mt)
    (fun (_, _, ti, ()) _ => t_cnt.toNat - ti.toNat)
    (fun Jti hJti => by
      c0_hsteps!; exact hJti (ticks_in, false, 0#64, ()) mpe
        ⟨s_pe, hd_pe, hpr_pe, rfl, rfl, Nat.zero_le _, hcr_f, hmpe⟩)
    (fun Jti (ticks_t, any_p, ti, ()) mt ⟨s_t, hd_t, hpr_t, htr_t, hscr_t, hti_le, hcr_t,
      hmt⟩ ihti => ?_)
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJbr (ticks_t, any_p, ti, ()) mt ⟨s_t, hd_t, hpr_t, htr_t, hscr_t, hmt⟩
  have hti_lt : ti.toNat < t_cnt.toNat := hc; clear hc
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJbr (ticks_t, any_p, ti, ()) mt ⟨s_t, hd_t, hpr_t, htr_t, hscr_t, hmt⟩
  have hti1 : (ti + 1#64).toNat = ti.toNat + 1 := by bv_omega
  have ht_idx : (g_cap.setWidth 64 + ti).toNat = g_cap.toNat + ti.toNat := by
    rw [BitVec.toNat_add, hto_n, Nat.mod_eq_of_lt (by omega)]
  have hscr_len_t := hd_t.1.scratch_ok.scratch_buf_len
  have ht_arr : (g_cap.setWidth 64 + ti).toNat < s_t.scratch.scratch_buf.length := by
    rw [ht_idx, hscr_len_t]; omega
  let cr := s_t.scratch.scratch_buf[(g_cap.setWidth 64 + ti).toNat]'ht_arr
  have hcr_info := hcr_t ti.toNat hti_lt
  have hcr_eq : (s_t.scratch.scratch_buf[g_cap.toNat + ti.toNat]?.getD 0#32).toNat = cr.toNat := by
    rw [List.getElem?_eq_getElem (by rw [← ht_idx]; exact ht_arr), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr ht_idx.symm _ _)
  rw [hcr_eq] at hcr_info
  have hcr_ref_t : cr.toNat ∈ fullArenaClauseRefs s_t := by
    unfold fullArenaClauseRefs fullArenaClauseRefsCore
    rw [hpr_t.2.2.2.2.1, hpr_t.2.2.2.2.2.1]; exact hcr_info.1
  have hcr_wf := hd_t.2.1.arena.refs_wf cr.toNat hcr_ref_t
  have hcr_ng : fullArenaClauseGarb s_t cr.toNat = false := by
    unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
    rw [hpr_t.2.2.2.2.1]; exact hcr_info.2.1
  have hcr_sz3 : 3 ≤ fullArenaClauseSize s_t cr.toNat := by
    unfold fullArenaClauseSize fullArenaClauseSizeCore; rw [hpr_t.2.2.2.2.1]; exact hcr_info.2.2
  have hcr_lt31 : cr.toNat < 0x80000000 := by
    have := hcr_wf.1; have := hd_t.1.core_ok.arena_len_le; rw [hpr_t.2.2.2.2.2.1] at *; omega
  have hcr_z : (cr.setWidth 64).toNat = cr.toNat := bv_zext32_toNat cr
  have hcr2_n : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by bv_omega
  have hcr2_arr : (cr.setWidth 64 + 2#64).toNat < s_t.core.arena.length := by
    rw [hcr2_n]; have := hd_t.1.core_ok.arena_len_le; have := hd_t.1.core_ok.arena_len_arr; omega
  let sz := s_t.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_arr
  have hsz_eq : fullArenaClauseSizeCore s_t.core cr.toNat = sz.toNat := by
    unfold fullArenaClauseSizeCore; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hcr2_n.symm _ _)
  have hsz_le_cv : sz.toNat ≤ s_t.core.cur_vars := by
    rw [← hsz_eq]
    exact fullArenaClauseSize_le_cur_vars hd_t.1 hd_t.2.1 hd_t.2.2.2.1 hcr_ref_t hcr_ng
  have hcv3_s : 3 ≤ s.core.cur_vars := by rw [← hpr_t.1]; omega
  clear hc; c0_hsteps_nogrp
  refine wp_loop_inv (ts := [i32, i32, i32, i32, i32])
    (fun (c0, c1, c2, _usz, k, ()) mk => mk = mt ∧ k.toNat ≤ sz.toNat ∧
      c0.toNat < 2 * s.core.cur_vars ∧ c1.toNat < 2 * s.core.cur_vars ∧
      c2.toNat < 2 * s.core.cur_vars) (fun (_, _, _, _, k, ()) _ => sz.toNat - k.toNat)
    (fun Jl hJl => by
      c0_hsteps!; exact hJl (0#32, 0#32, 0#32, 0#32, 0#32, ()) mt
        ⟨rfl, Nat.zero_le _, by bv_omega, by bv_omega, by bv_omega⟩)
    (fun Jl (c0, c1, c2, usz, k, ()) mk ⟨hmk_eq, hk_le, hc0, hc1, hc2⟩ ihl => ?_)
  subst mk; c0_hsplit
  · have hk_lt : k.toNat < sz.toNat := hc; have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
    have hl_idx : (cr.setWidth 64 + 3#64 + k.setWidth 64).toNat = cr.toNat + 3 + k.toNat := by
      bv_omega
    have hl_arr : (cr.setWidth 64 + 3#64 + k.setWidth 64).toNat < s_t.core.arena.length := by
      rw [hl_idx]; have := hcr_wf.2.2.1; have := hd_t.1.core_ok.arena_len_le
      have := hd_t.1.core_ok.arena_len_arr; omega
    let l := s_t.core.arena[(cr.setWidth 64 + 3#64 + k.setWidth 64).toNat]'hl_arr
    have hl_mem : l.toNat ∈ fullArenaClauseLitsCore s_t.core cr.toNat :=
      (mem_fullArenaClauseLitsCore_iff (by
        have := hcr_wf.2.2.1; have := hd_t.1.core_ok.arena_len_le
        have := hd_t.1.core_ok.arena_len_arr; omega)).mpr
        ⟨k.toNat, by rw [hsz_eq]; exact hk_lt,
          congrArg BitVec.toNat (list_getElem_congr hl_idx.symm _ _)⟩
    have hl_lt : l.toNat < 2 * s.core.cur_vars := by
      rw [← hpr_t.1]; exact hd_t.2.1.arena.lits_lt cr.toNat hcr_ref_t hcr_ng l.toNat hl_mem
    have hl_vals : (l.setWidth 64).toNat < s_t.core.vals.length := by
      rw [bv_zext32_toNat, hd_t.1.core_ok.vals_len]
      have := hd_t.1.core_ok.cur_vars_le; rw [hpr_t.1] at this; omega
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [i32, i32, i32, i32]) (fun (c0', c1', c2', _usz', ()) mk =>
        mk = mt ∧ c0'.toNat < 2 * s.core.cur_vars ∧ c1'.toNat < 2 * s.core.cur_vars ∧
        c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c0', c1', c2', usz', ⟨⟩⟩ mk ⟨_hmk1, hc0', hc1', hc2'⟩ => by
        subst mk; c0_hsteps!; exact ihl (c0', c1', c2', usz', k + 1#32, ()) mt
          (by dsimp only; omega) ⟨rfl, by omega, hc0', hc1', hc2'⟩) ?_
    intro Jlv hJlv; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJlv (c0, c1, c2, usz, ()) mt ⟨rfl, hc0, hc1, hc2⟩
    refine wp_join_group (ts := [i32, i32, i32]) (fun (c0', c1', c2', ()) mk =>
        mk = mt ∧ c0'.toNat < 2 * s.core.cur_vars ∧ c1'.toNat < 2 * s.core.cur_vars ∧
        c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c0', c1', c2', ⟨⟩⟩ mk ⟨hmk2, hc0', hc1', hc2'⟩ => by
        subst mk; c0_hsteps!; exact hJlv (c0', c1', c2', usz + 1#32, ()) mt
          ⟨rfl, hc0', hc1', hc2'⟩) ?_
    intro Ju hJu
    c0_hsplit; · c0_hsteps!; exact hJu (l, c1, c2, ()) mt ⟨rfl, hl_lt, hc1, hc2⟩
    refine wp_join_group (ts := [i32, i32]) (fun (c1', c2', ()) mk =>
        mk = mt ∧ c1'.toNat < 2 * s.core.cur_vars ∧ c2'.toNat < 2 * s.core.cur_vars)
      (fun _ ⟨c1', c2', ⟨⟩⟩ mk1 ⟨hmk1, hc1', hc2'⟩ => by
        subst mk1; c0_hsteps!; exact hJu (c0, c1', c2', ()) mt ⟨rfl, hc0, hc1', hc2'⟩) ?_
    intro Ju1 hJu1; c0_hsplit
    · c0_hsteps!; exact hJu1 (l, c2, ()) mt ⟨rfl, hl_lt, hc2⟩
    · c0_hsteps!; exact hJu1 (c1, l, ()) mt ⟨rfl, hc1, hl_lt⟩
  clear hc; have htr_l : ∀ x : BitVec 32, x.toNat < 2 * s.core.cur_vars →
      (x.setWidth 64).toNat < s_t.scratch.tarjan_reach.length := fun x hx => by
    rw [bv_zext32_toNat, hd_t.1.scratch_ok.tarjan_reach_len]
    have := hd_t.1.core_ok.cur_vars_le; rw [hpr_t.1] at this; omega
  have hc0_tr := htr_l c0 hc0; have hc1_tr := htr_l c1 hc1; have hc2_tr := htr_l c2 hc2
  have hc0x_tr := htr_l (c0 ^^^ 1#32) (by rw [bv32_xor1_eq_litNeg]; exact bv32_xor1_lt_even hc0)
  have hc1x_tr := htr_l (c1 ^^^ 1#32) (by rw [bv32_xor1_eq_litNeg]; exact bv32_xor1_lt_even hc1)
  have hc2x_tr := htr_l (c2 ^^^ 1#32) (by rw [bv32_xor1_eq_litNeg]; exact bv32_xor1_lt_even hc2)
  c0_hsteps_nogrp
  refine wp_join_group (ts := [i64, .bool])
    (fun (_ticks_t', _any_p', ()) mj => ∃ s_j : FullState, FullDenseInvW c F0 F_cur s_j ∧
      IteStatePres s s_j ∧ s_j.scratch.tarjan_reach = s_pe.scratch.tarjan_reach ∧
      s_j.scratch.scratch_buf = s_pe.scratch.scratch_buf ∧ (FullMem c s_j ⋆ R) mj)
    (fun _ ⟨ticks_t', any_p', ⟨⟩⟩ mj ⟨s_j, hd_j, hpr_j, htr_j, hscr_j, hmj⟩ => by
      c0_hsteps!; exact ihti (ticks_t', any_p', ti + 1#64, ()) mj (by dsimp only; omega)
        ⟨s_j, hd_j, hpr_j, htr_j, hscr_j, by omega,
         fun j hj => by rw [hscr_j, ← hscr_t]; exact hcr_t j hj, hmj⟩) ?_
  intro Jtw hJtw
  iterate 4
    c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJtw (ticks_t, any_p, ()) mt ⟨s_t, hd_t, hpr_t, htr_t, hscr_t, hmt⟩
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [i32]) (fun _ m1 => m1 = mt) (fun _ ⟨_, ⟨⟩⟩ m1 hm1 => ?_) ?_
  · subst m1
    refine wp_join_group (ts := [i32]) (fun _ m2 => m2 = mt) (fun _ ⟨_, ⟨⟩⟩ m2 hm2 => ?_) ?_
    · subst m2; refine wp_join_group (ts := [i32]) (fun _ m3 => m3 = mt)
        (fun _ ⟨tw, ⟨⟩⟩ m3 hm3 => ?_) ?_
      · subst m3
        refine wp_join_group (ts := [i64, .bool])
          (fun (_ticks_t', _any_p', ()) mj => ∃ s_j : FullState, FullDenseInvW c F0 F_cur s_j ∧
            IteStatePres s s_j ∧ s_j.scratch.tarjan_reach = s_pe.scratch.tarjan_reach ∧
            s_j.scratch.scratch_buf = s_pe.scratch.scratch_buf ∧ (FullMem c s_j ⋆ R) mj)
          (fun _ ⟨ticks_t', any_p', ⟨⟩⟩ mj h => by
            c0_hsteps!; exact hJtw (ticks_t', any_p', ()) mj h) ?_
        intro Jtw2 hJtw2; c0_hsplit; rotate_left 1
        · c0_hsteps!; exact hJtw2 (ticks_t, any_p, ()) mt ⟨s_t, hd_t, hpr_t, htr_t, hscr_t, hmt⟩
        have hsz3 : 3 ≤ sz.toNat := by rw [← hsz_eq]; exact hcr_sz3
        have hw0p := fid_w0p_sz_props (sz := sz) hsz3 (by
          have := hd_t.1.core_ok.cur_vars_le; have := c.hmaxv; unfold dimacsBound at *; omega)
        c0_hsteps_nogrp
        refine ite_call_watch_push_wp Γ hWatchPush hd_t hpr_t (hpr_t.1 ▸ hc0) hw0p hcr_lt31
          hcr_ref_t hmt fun _ s_p0 m_p0 hd_p0 hpr_p0 htr_p0 hscr_p0 hm_p0 => ?_
        c0_hsplit; rotate_left 1
        · c0_hsteps!; exact hJbr (ticks_t, any_p, ti, ()) _ ⟨_, fid_denseInvW_with_oom hd_p0 0#64,
            hpr_p0, htr_p0.trans htr_t, hscr_p0.trans hscr_t, hm⟩
        clear hc; c0_hsteps_nogrp
        refine ite_call_watch_push_wp Γ hWatchPush hd_p0 hpr_p0 (hpr_p0.1 ▸ hc1) hw0p hcr_lt31
          (by unfold fullArenaClauseRefs fullArenaClauseRefsCore
              rw [hpr_p0.2.2.2.2.1, hpr_p0.2.2.2.2.2.1]; exact hcr_info.1)
          hm_p0 fun _ s_p1 m_p1 hd_p1 hpr_p1 htr_p1 hscr_p1 hm_p1 => ?_
        c0_hsplit; rotate_left 1
        · c0_hsteps!; exact hJbr (ticks_t, true, ti, ()) _ ⟨_, fid_denseInvW_with_oom hd_p1 0#64,
            hpr_p1, htr_p1.trans (htr_p0.trans htr_t), hscr_p1.trans (hscr_p0.trans hscr_t), hm⟩
        clear hc; c0_hsteps_nogrp
        refine ite_call_watch_push_wp Γ hWatchPush hd_p1 hpr_p1 (hpr_p1.1 ▸ hc2) hw0p hcr_lt31
          (by unfold fullArenaClauseRefs fullArenaClauseRefsCore
              rw [hpr_p1.2.2.2.2.1, hpr_p1.2.2.2.2.2.1]; exact hcr_info.1)
          hm_p1 fun _ s_p2 m_p2 hd_p2 hpr_p2 htr_p2 hscr_p2 hm_p2 => ?_
        c0_hsplit; rotate_left 1
        · c0_hsteps!; exact hJbr (ticks_t, true, ti, ()) _ ⟨_, fid_denseInvW_with_oom hd_p2 0#64,
            hpr_p2, htr_p2.trans (htr_p1.trans (htr_p0.trans htr_t)),
            hscr_p2.trans (hscr_p1.trans (hscr_p0.trans hscr_t)), hm⟩
        · c0_hsteps!; exact hJtw2 (ticks_t + 3#64, true, ()) m_p2 ⟨s_p2, hd_p2, hpr_p2,
            htr_p2.trans (htr_p1.trans (htr_p0.trans htr_t)),
            hscr_p2.trans (hscr_p1.trans (hscr_p0.trans hscr_t)), hm_p2⟩
      all_goals (intro J_t hJ_t; c0_hsplit <;> (try c0_hsplit) <;> c0_hsteps! <;>
        exact hJ_t _ mt rfl)
    · intro Jb hJb; c0_hsplit <;> (try c0_hsplit) <;> c0_hsteps! <;> exact hJb (_, ()) mt rfl
  · intro Ja hJa; c0_hsplit <;> (try c0_hsplit) <;> c0_hsteps! <;> exact hJa (_, ()) mt rfl

private def ite_all_flush_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pLcnt pWvec pWstk : V i64) (gl : V i32) : Expr V L [i32] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i32]) : Expr V L [i32] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Jfl => .cons (fun pli =>
    .let_ ⟨.cmp .ult i64, (.var pli.1, (.var nlits, ()))⟩ fun pc1 => .jnz (.var pc1.1)
      (.group (sig := [[]]) (fun Jfl2 => .cons (fun _ =>
         .let_ ⟨.add i64, (.var pli.1, (.imm 1, ()))⟩ fun pli1 =>
         .jump Jfl.1 (.var pli1.1, ())) .nil) fun Jfl2 =>
       ld32 pLcnt pli.1 fun lc0 =>
       .let_ ⟨.cmp .ugt i32, (.var lc0, (.imm 0, ()))⟩ fun pc2 => .jnz (.var pc2.1)
         (.let_ ⟨.xor i64, (.var pli.1, (.imm 1, ()))⟩ fun pb1 => ld32 pLcnt pb1.1 fun lc1 =>
          .let_ ⟨.cmp .ugt i32, (.var lc1, (.imm 0, ()))⟩ fun pc3 => .jnz (.var pc3.1)
            (.let_ ⟨.shl i64, (.var pli.1, (.imm 1, ()))⟩ fun pw1 => ld32 pWvec pw1.1 fun woff32 =>
             .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
             .let_ ⟨.shl i64, (.var pli.1, (.imm 1, ()))⟩ fun pw4 =>
             .let_ ⟨.add i64, (.var pw4.1, (.imm 1, ()))⟩ fun pw5 => ld32 pWvec pw5.1 fun wsz32 =>
             .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
             .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
             .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
               .let_ ⟨.cmp .ult i64, (.var pw.1, (.var wend.1, ()))⟩ fun pwc => .jnz (.var pwc.1)
                 (ld32 pWstk pw.1 fun w0 =>
                  .group (sig := [[i64, i64]]) (fun Jwif => .cons (fun pwif =>
                     .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                  .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                  .let_ ⟨.cmp .ne i32, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 => .jnz (.var pm2.1)
                    (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                     .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                     .store (t := i32) (.var w0) (.var pq2.1)
                       (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                        .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                        .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                    (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                     .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
          (.let_ ⟨.shl i64, (.var pli.1, (.imm 1, ()))⟩ fun q1 =>
           .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
           .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
           .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
           .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
           .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
           .store (t := i32) (.var q6.1) (.var q4.1)
             (.group (sig := [[i64]]) (fun Jwu => .cons (fun _ => .jump Jfl2.1 ()) .nil) fun Jwu =>
              .let_ ⟨.cmp .ult i64, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc => .jnz (.var qc.1)
                (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                  .load i64 (.var pu1.1) fun wus =>
                 .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                 .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                 .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                 .store (t := i64) (.var pu3.1) (.var pu4.1)
                   (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                      .let_ ⟨.cmp .ult i64, (.var pf.1, (.var wend.1, ()))⟩ fun pfc =>
                      .jnz (.var pfc.1)
                        (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                         .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                         .store (t := i32) (.imm 4294967295) (.var pf2.1)
                           (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                            .jump Jf.1 (.var pf3.1, ())))
                        (.jump Jwu.1 (.var pf.1, ()))) .nil)
                    fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
             fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ()))) (.jump Jfl2.1 ()))
         (.jump Jfl2.1 ())) (.ret (.var gl, ()))) .nil) fun Jfl => .jump Jfl.1 (.imm 0, ())

private theorem ite_all_flush_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)} {c : FullCfg}
    {s s' : FullState} {g_len g_cap gl : BitVec 32}
    {nlits pLcnt pWvec pWstk : Val i64} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    {m28 : Mem 64}
    (hnl : nlits = BitVec.ofNat 64 s.core.cur_vars <<< 1#64)
    (hLcnt : pLcnt = c.pTarjanReach) (hWvec : pWvec = c.pWvec) (hWstk : pWstk = c.pWstk)
    (hcv_lt64 : s.core.cur_vars < 2 ^ 64)
    (hd' : FullDenseInvW c F0 F_cur s') (hpr' : IteStatePres s s')
    (hgl_ge : g_len.toNat ≤ gl.toNat) (hgl_le : gl.toNat ≤ g_cap.toNat)
    (hpref : ∀ idx, idx < g_len.toNat → s'.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?)
    (hseq : CongGateSeqOk maxA F_cur s.core.cur_vars s'.scratch.scratch_buf gl.toNat 0)
    (hm28 : (FullMem c s' ⋆ R) m28)
    (hQ : ∀ gl' s'' m'', FullDenseInvW c F0 F_cur s'' →
      s''.core.cur_vars = s.core.cur_vars → s''.core.fuel = s.core.fuel →
      s''.core.repr = s.core.repr → s''.core.inconsistent = s.core.inconsistent →
      s''.scratch.tarjan_mark = s.scratch.tarjan_mark →
      s''.scratch.extend_stk = s.scratch.extend_stk →
      s''.scratch.extend_len = s.scratch.extend_len →
      s''.scratch.last_learned = s.scratch.last_learned →
      s''.scratch.ant_sz = s.scratch.ant_sz → s''.scratch.res_sz = s.scratch.res_sz →
      g_len.toNat ≤ gl'.toNat → gl'.toNat ≤ g_cap.toNat →
      (∀ idx, idx < g_len.toNat →
        s''.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur s.core.cur_vars s''.scratch.scratch_buf gl'.toNat 0 →
      (FullMem c s'' ⋆ R) m'' → Q (gl', ()) m'') :
    wp Γ Q X (ite_all_flush_expr c.hdr nlits pLcnt pWvec pWstk gl) m28 := by
  subst hnl hLcnt hWvec hWstk
  have hmx := c.hmaxv; have hac := c.harena; have hwc := c.hwcap; unfold dimacsBound at hmx hac hwc
  have hcv_le_mx : s.core.cur_vars ≤ c.max_vars := hpr'.1 ▸ hd'.1.core_ok.cur_vars_le
  have hnlits_n : ((BitVec.ofNat 64 s.core.cur_vars) <<< 1#64).toNat = 2 * s.core.cur_vars := by
    rw [bv64_shl1_lt (by rw [bv64_ofNat_toNat_lt hcv_lt64]; omega), bv64_ofNat_toNat_lt hcv_lt64]
  unfold ite_all_flush_expr
  refine wp_loop_inv (ts := [i64]) (fun (li, ()) mf => ∃ s_f : FullState,
      li.toNat ≤ 2 * s.core.cur_vars ∧ FullDenseInvW c F0 F_cur s_f ∧ IteStatePres s s_f ∧
      s_f.scratch.scratch_buf = s'.scratch.scratch_buf ∧ (FullMem c s_f ⋆ R) mf)
    (fun (li, ()) _ => 2 * s.core.cur_vars - li.toNat) (fun Jfl hJfl => by
      c0_hsteps!; exact hJfl (0#64, ()) m28 ⟨s', Nat.zero_le _, hd', hpr', rfl, hm28⟩)
    (fun Jfl (li, ()) mf ⟨s_f, hli_le, hd_f, hpr_f, hscr_f, hmf⟩ ihfl => ?_)
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hQ gl s_f mf hd_f hpr_f.1 hpr_f.2.1 hpr_f.2.2.1 hpr_f.2.2.2.1
      hpr_f.2.2.2.2.2.2.2.2.1 hpr_f.2.2.2.2.2.2.2.2.2.1 hpr_f.2.2.2.2.2.2.2.2.2.2.1
      hpr_f.2.2.2.2.2.2.2.2.2.2.2.1 hpr_f.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr_f.2.2.2.2.2.2.2.2.2.2.2.2.2
      hgl_ge hgl_le (fun idx hidx => by rw [hscr_f]; exact hpref idx hidx)
      (by rw [hscr_f]; exact hseq) hmf
  have hli_lt : li.toNat < 2 * s.core.cur_vars := by
    have h : li.toNat < ((BitVec.ofNat 64 s.core.cur_vars) <<< 1#64).toNat := hc; omega
  have hli1 : (li + 1#64).toNat = li.toNat + 1 := bv64_add1_lt (by omega)
  have hli_tr : li.toNat < s_f.scratch.tarjan_reach.length := by
    rw [hd_f.1.scratch_ok.tarjan_reach_len]; omega
  have hli_x : (li ^^^ 1#64).toNat < s_f.scratch.tarjan_reach.length := by
    rw [BitVec.toNat_xor, show (1#64 : BitVec 64).toNat = 1 from rfl,
      hd_f.1.scratch_ok.tarjan_reach_len]
    have := litNeg_lt_two_mul hli_lt; unfold litNeg at this
    have := hpr_f.1 ▸ hd_f.1.core_ok.cur_vars_le; omega
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () mf2 => ∃ s_f2 : FullState, FullDenseInvW c F0 F_cur s_f2 ∧
      IteStatePres s s_f2 ∧ s_f2.scratch.scratch_buf = s'.scratch.scratch_buf ∧
      (FullMem c s_f2 ⋆ R) mf2) (fun _ ⟨⟩ mf2 ⟨s_f2, hd2, hpr2, hscr2, hmf2⟩ => by
      c0_hsteps!; exact ihfl (li + 1#64, ()) mf2 (by dsimp only; omega)
        ⟨s_f2, by omega, hd2, hpr2, hscr2, hmf2⟩) ?_
  intro Jfl2 hJfl2; iterate 2
    c0_hsplit; rotate_left 1; · c0_hsteps!; exact hJfl2 () mf ⟨s_f, hd_f, hpr_f, hscr_f, hmf⟩
  clear hc; have hcv_le_f : s.core.cur_vars ≤ c.max_vars := hpr_f.1 ▸ hd_f.1.core_ok.cur_vars_le
  have hli_wv0 : (li <<< 1#64).toNat = 2 * li.toNat := bv64_shl1_lt (by omega)
  have hli_wv1 : (li <<< 1#64 + 1#64).toNat = 2 * li.toNat + 1 := bv64_shl1_add1_lt (by omega)
  have hli_wv0_len : (li <<< 1#64).toNat < s_f.core.wvec.length := by
    rw [hli_wv0, hd_f.1.core_ok.wvec_len]; omega
  have hli_wv1_len : (li <<< 1#64 + 1#64).toNat < s_f.core.wvec.length := by
    rw [hli_wv1, hd_f.1.core_ok.wvec_len]; omega
  have hdw_f := fid_denseWatchesInv hd_f
  have hli_f : li.toNat < 2 * s_f.core.cur_vars := hpr_f.1 ▸ hli_lt
  have hbd_f : fullWatchOffCore s_f.core li.toNat + fullWatchSizeCore s_f.core li.toNat ≤
      c.wcap := by
    have := hdw_f.layout.bounds li.toNat hli_f; have := hd_f.1.core_ok.wlen_le; omega
  let woff := BitVec.setWidth 64 (s_f.core.wvec[(li <<< 1#64).toNat]'hli_wv0_len)
  let wsz := BitVec.setWidth 64 (s_f.core.wvec[(li <<< 1#64 + 1#64).toNat]'hli_wv1_len)
  have hwoff_n : woff.toNat = fullWatchOffCore s_f.core li.toNat := by
    dsimp only [woff, fullWatchOffCore]; rw [bv_zext32_toNat]
    rw [List.getElem?_eq_getElem (by rw [← hli_wv0]; exact hli_wv0_len), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hli_wv0 _ _)
  have hwsz_n : wsz.toNat = fullWatchSizeCore s_f.core li.toNat := by
    dsimp only [wsz, fullWatchSizeCore]; rw [bv_zext32_toNat]
    rw [List.getElem?_eq_getElem (by rw [← hli_wv1]; exact hli_wv1_len), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hli_wv1 _ _)
  let wend := woff + wsz; have := hd_f.1.core_ok.cur_vars_le
  have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
    dsimp only [wend]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hwend_hc := fid_flush_wend_hc (li := li) (wend := wend) hd_f.1.core_ok.wvec_len (by omega)
    (by omega) (by rw [hwend_n, hwoff_n, hwsz_n])
    (by rw [hd_f.1.core_ok.wvec_len]; bv_omega) (by rw [hd_f.1.core_ok.wvec_len]; bv_omega)
  have hwend_bv := fid_flush_wend_bv (li := li) (wend := wend) hd_f.1.core_ok.wvec_len (by omega)
    (by omega) (by rw [hwend_n, hwoff_n, hwsz_n])
    (by rw [hd_f.1.core_ok.wvec_len]; bv_omega) (by rw [hd_f.1.core_ok.wvec_len]; bv_omega)
  c0_hsteps_nogrp
  let FlushLoopInv (wp wq : Val i64) (mw : Mem 64) : Prop :=
    ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧ wq.toNat ≤ wp.toNat ∧
      wp.toNat ≤ wend.toNat ∧ wstk1.length = c.wcap ∧
      (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx → wstk1[idx]? = s_f.core.wstk[idx]?) ∧
      DenseWatchSliceOk F_cur s_f.core li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      DenseWatchSliceOk F_cur { s_f.core with wstk := wstk1 } li.toNat woff.toNat
        (wq.toNat - woff.toNat) ∧
      (FullMem c { s_f with core := { s_f.core with wstk := wstk1 } } ⋆ R) mw
  refine wp_loop_inv (ts := [i64, i64]) (fun (wp, wq, ()) mw => FlushLoopInv wp wq mw)
    (fun (wp, _, ()) _ => wend.toNat - wp.toNat) (fun Jw hJw => by
      c0_hsteps!; exact hJw (woff, woff, ()) mf ⟨s_f.core.wstk, Nat.le_refl _, Nat.le_refl _,
        by omega, hd_f.1.core_ok.wstk_len_arr, fun _ _ => rfl,
        by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
           exact hdw_f.slices li.toNat hli_f,
        by rw [Nat.sub_self]; exact .empty, hmf⟩)
    (fun Jw (wp, wq, ()) mw ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1, hsl_rem,
      hsl_pre, hmw⟩ ihw => ?_)
  c0_hsplit
  · have hwp_lt : wp.toNat < wend.toNat := hwend_hc ▸ hc
    have hwp_arr : wp.toNat < wstk1.length := by omega
    have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 := bv64_add1_lt (by omega)
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [i64, i64])
      (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧ FlushLoopInv wp' wq' mw')
      (fun _ ⟨wp', wq', ⟨⟩⟩ mw' ⟨hinc, hinv⟩ => by
        c0_hsteps!; exact ihw (wp', wq', ()) mw' (by dsimp only; omega) hinv) ?_
    intro Jwif hJwif; c0_hsplit
    · have hwq1 : (wq + 1#64).toNat = wq.toNat + 1 := bv64_add1_lt (by omega)
      have hwq_arr : wq.toNat < wstk1.length := by omega
      have hstep := fid_flush_bin_step hwl1 (by rw [← hwoff_n]; exact hwq_lo) hwq_wp hwp_lt
        (by omega) (by simpa only [hwoff_n] using hkeep1) hsl_rem
        (by simpa only [hwoff_n] using hsl_pre) (List.getElem?_eq_getElem hwp_arr) hc
      clear hc; c0_hsteps!; exact hJwif (wp + 1#64, wq + 1#64, ()) _ ⟨by omega,
        _, by omega, by omega, by omega, hstep.1,
        by rw [hwp1]; simpa only [hwoff_n] using hstep.2.1,
        by rw [hwp1]; exact hstep.2.2.1, by rw [hwq1]; simpa only [hwoff_n] using hstep.2.2.2, hm⟩
    · have hw0_z : (wstk1[wp.toNat]'hwp_arr) &&& 0x80000000#32 = 0#32 := hc
      have hw0_s : s_f.core.wstk[wp.toNat]? = some (wstk1[wp.toNat]'hwp_arr) := by
        rw [← List.getElem?_eq_getElem hwp_arr]
        exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
      obtain ⟨w0', hw0', _, hocc⟩ := fid_denseWatchSlice_step hwp_lt hsl_rem
      rw [hw0_s] at hw0'; cases hw0'; obtain ⟨hwp2_le, _, hrest⟩ := hocc hw0_z
      have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 := bv64_add2_lt (by omega)
      clear hc; c0_hsteps!; exact hJwif (wp + 2#64, wq, ()) mw ⟨by omega, wstk1, hwq_lo, by omega,
        by omega, hwl1, fun idx hidx => hkeep1 idx (by rw [hwp2] at hidx; omega),
        by rw [hwp2]; exact hrest, hsl_pre, hmw⟩
  have hwp_eq : wp.toNat = wend.toNat := by rw [hwend_hc] at hc; omega
  clear hc Jw ihw hsl_rem
  have hwv1_s : (li <<< 1#64 + 1#64).toNat < s_f.core.wvec.length := hli_wv1_len
  let new_sz : Nat := wq.toNat - woff.toNat
  have hnsz_le : new_sz ≤ fullWatchSizeCore s_f.core li.toNat := by omega
  have hset_sz' := fun hidx => fid_flush_set_sz hd_f.1.core_ok.wvec_len (by omega) (by omega)
    hwoff_n hwq_lo (by omega) hidx
  clear hwp_eq hwq_wp hwp_end; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64])
    (fun (_wq', ()) mw2 => ∃ wstk2 : List (BitVec 32), wstk2.length = c.wcap ∧
      (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = s_f.core.wstk[idx]?) ∧
      DenseWatchSliceOk F_cur { s_f.core with wstk := wstk2 } li.toNat woff.toNat new_sz ∧
      (FullMem c { s_f with core := { s_f.core with
        wvec := s_f.core.wvec.set (li <<< 1#64 + 1#64).toNat (BitVec.ofNat 32 new_sz),
        wstk := wstk2, wusable := s_f.core.wusable + (wend - wq) } } ⋆ R) mw2)
    (fun _ ⟨_wq', ⟨⟩⟩ mw2 ⟨wstk2, hwl2, hout2, hsl2, hmw2⟩ => by
      have hd_f2 := fid_dense_shrink_slice_inv hd_f hli_f hnsz_le hwl2
        (s_f.core.wusable + (wend - wq))
        (by simpa only [hwoff_n, hwend_n, hwsz_n] using hout2) (by simpa only [hwoff_n] using hsl2)
      rw [← hli_wv1] at hd_f2; exact hJfl2 () mw2 ⟨_, hd_f2, hpr_f, hscr_f, hmw2⟩)
    (fun Jwu hJwu => by
      c0_hsplit; rotate_left 1
      · have hq_eq : wq = wend := BitVec.eq_of_toNat_eq (by dsimp only [new_sz] at hnsz_le; omega)
        have hdz : s_f.core.wusable + (wend - wq) = s_f.core.wusable := by simp [hq_eq]
        c0_hsteps!; exact hJwu (wq, ()) _ ⟨wstk1, hwl1, fun idx hidx => hkeep1 idx (by omega),
          hsl_pre, (congrArg (fun st => (FullMem c st ⋆ R) _) (by
            dsimp only; congr 1; congr 1
            · exact hdz.symm
            · congr 1
              simp only [show (li <<< (1 : Nat)).toNat = 2 * li.toNat % 2 ^ 64 from by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
              exact hset_sz' (by rw [hd_f.1.core_ok.wvec_len]; omega))).mp hm⟩
      clear hc; c0_hsteps_nogrp
      refine wp_loop_inv (ts := [i64])
        (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32), wq.toNat ≤ wq2.toNat ∧
          wq2.toNat ≤ wend.toNat ∧ wstk2.length = c.wcap ∧
          (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = wstk1[idx]?) ∧
          (FullMem c { s_f with core := { s_f.core with
            wvec := s_f.core.wvec.set (li <<< 1#64 + 1#64).toNat (BitVec.ofNat 32 new_sz),
            wstk := wstk2, wusable := s_f.core.wusable + (wend - wq) } } ⋆ R) mw2)
        (fun (wq2, ()) _ => wend.toNat - wq2.toNat) (fun Jf hJf => by
          c0_hsteps!; exact hJf (wq, ()) _ ⟨wstk1, Nat.le_refl _, by omega, hwl1, fun _ _ => rfl,
            (congrArg (fun st => (FullMem c st ⋆ R) _) (by
              dsimp only; congr 1; congr 1
              · congr 1
                simp only [show (li <<< (1 : Nat)).toNat = 2 * li.toNat % 2 ^ 64 from by
                  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
                exact hset_sz' (by rw [hd_f.1.core_ok.wvec_len]; omega))).mp hm⟩)
        (fun Jf (wq2, ()) mw2 ⟨wstk2, hq2_lo, hq2_end, hwl2, hkeep2, hmw2⟩ ihf => ?_)
      c0_hsplit
      · have hq2_lt : wq2.toNat < wend.toNat := hwend_hc ▸ hc
        have hq2_arr : wq2.toNat < wstk2.length := by omega
        have hq21 : (wq2 + 1#64).toNat = wq2.toNat + 1 := bv64_add1_lt (by omega)
        clear hc; c0_hsteps!; exact ihf (wq2 + 1#64, ()) _ (by dsimp only; omega)
          ⟨_, by omega, by omega, by simp [hwl2],
            fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hkeep2 idx hidx, hm⟩
      · have hq2_eq : wq2.toNat = wend.toNat := by rw [hwend_hc] at hc; omega
        have hsl2 : DenseWatchSliceOk F_cur { s_f.core with wstk := wstk2 } li.toNat woff.toNat
            new_sz := DenseWatchSliceOk.relocate (k := { s_f.core with wstk := wstk1 })
            (k' := { s_f.core with wstk := wstk2 }) (p := woff.toNat) (p' := woff.toNat)
            (by rw [CNF.entails_def]; exact fun _ h => h) (Nat.le_refl _) (fun _ r => r)
            (fun idx hidx => by
              have hi : woff.toNat + idx < wq.toNat := by omega
              simp [hkeep2 (woff.toNat + idx) (Or.inl hi)]) hsl_pre
        c0_hsteps!; exact hJwu (wq2, ()) mw2 ⟨wstk2, hwl2,
          fun idx hidx => by rw [hkeep2 idx (by omega), hkeep1 idx (by omega)], hsl2, hmw2⟩)

/-! ### `full_cong_extract_ite_all_m7_wp` -/

theorem full_cong_extract_ite_all_m7_wp (Γ : Env)
    (hCopy : Γ.Has "full_cong_copy_condbin_m7" Spec.fullCongCopyCondbinM7Spec)
    (hExt : Γ.Has "full_cong_extract_condeq_m7" Spec.fullCongExtractCondeqM7Spec)
    (hMerge : Γ.Has "full_cong_merge_condeq_m7" Spec.fullCongMergeCondeqM7Spec)
    (hNext : Γ.Has "full_arena_next" fullArenaNextSpec)
    (hWatchPush : Γ.Has "full_watch_push" fullWatchPushSpec) :
    ∀ a m Q X, Spec.fullCongExtractIteAllM7Spec a m Q X →
      Func.wp Γ full_cong_extract_ite_all_m7_body a m Q X := by
  rintro ⟨h, g_len, g_cap, tick_lim, ⟨⟩⟩ m Q X
    ⟨maxA, c, F0, F_cur, s, R, hmax3, hmax64, hh, hd0, hg_le, hcap_scr, hseq0, hm0, hQ⟩
  subst hh; have hmx := c.hmaxv; have hac := c.harena; have hwc := c.hwcap; have hsc := c.hscr
  unfold dimacsBound at hmx hac hwc hsc
  have hmax_lt61 : c.max_vars < 2 ^ 61 := by omega
  have hmax_lt64 : c.max_vars < 2 ^ 64 := by omega
  have hscr_lt64 : c.scratch_cap < 2 ^ 64 := by omega
  have hcv_le_max : s.core.cur_vars ≤ c.max_vars := hd0.1.core_ok.cur_vars_le
  have hcv_lt64 : s.core.cur_vars < 2 ^ 64 := by omega
  have hpres0 := iteStatePres_refl s; c0_hsteps_nogrp; iterate 2
    c0_hsplit
    · c0_hsteps!; exact hQ g_len s m hd0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (Nat.le_refl _) hg_le (fun _ _ => rfl) hseq0 hm0
  have hcv3 : 3 ≤ s.core.cur_vars := by
    have hnot : ¬ s.core.cur_vars % 2 ^ 64 < (3#64 : BitVec 64).toNat := by assumption
    rw [Nat.mod_eq_of_lt hcv_lt64, BitVec.toNat_ofNat] at hnot; exact Nat.le_of_not_lt hnot
  have htick_pos : 0 < tick_lim.toNat :=
    Nat.pos_of_ne_zero fun h => (by assumption : tick_lim ≠ 0#64) (BitVec.eq_of_toNat_eq h)
  clear hc; c0_hsteps_nogrp; have hnlits_n :
      ((BitVec.ofNat 64 s.core.cur_vars) <<< 1#64).toNat = 2 * s.core.cur_vars := by
    rw [bv64_shl1_lt (by rw [bv64_ofNat_toNat_lt hcv_lt64]; omega), bv64_ofNat_toNat_lt hcv_lt64]
  refine wp_loop_inv (ts := [i64]) (fun (li, ()) mlc => ∃ s_lc : FullState,
      li.toNat ≤ 2 * s.core.cur_vars ∧ FullDenseInvW c F0 F_cur s_lc ∧ IteStatePres s s_lc ∧
      s_lc.scratch.scratch_buf = s.scratch.scratch_buf ∧ (FullMem c s_lc ⋆ R) mlc)
    (fun (li, ()) _ => 2 * s.core.cur_vars - li.toNat) (fun Jlc hJlc => by
      c0_hsteps!; exact hJlc (0#64, ()) m ⟨s, Nat.zero_le _, hd0, hpres0, rfl, hm0⟩)
    fun Jlc (li, ()) mlc ⟨s_lc, hli_le, hd_lc, hpr_lc, hscr_lc, hmlc⟩ ihlc => ?_
  c0_hsplit
  · have hli_lt : li.toNat < 2 * s.core.cur_vars := by
      have h : li.toNat < ((BitVec.ofNat 64 s.core.cur_vars) <<< 1#64).toNat := hc; omega
    have hli_tr : li.toNat < s_lc.scratch.tarjan_reach.length := by
      rw [hd_lc.1.scratch_ok.tarjan_reach_len]; omega
    have hli1 : (li + 1#64).toNat = li.toNat + 1 := bv64_add1_lt (by omega)
    clear hc; c0_hsteps!; exact ihlc (li + 1#64, ()) _ (by dsimp only; omega) ⟨_, by omega,
      fid_denseInvW_with_tr hd_lc (tr' := s_lc.scratch.tarjan_reach.set li.toNat 0#32)
        (by simp [hd_lc.1.scratch_ok.tarjan_reach_len]), hpr_lc, hscr_lc, hm⟩
  clear hc Jlc hli_le ihlc; c0_hsteps_nogrp
  refine ite_all_prepass_wp Γ hNext rfl rfl rfl rfl rfl rfl hd0 hd_lc hpr_lc hscr_lc hcap_scr hcv3
    hmlc fun t_cnt_f _ _ mpe ⟨s_pe, hd_pe, hpr_pe, ht_f, hpref_f, hcr_f, hmpe⟩ => ?_
  c0_hsteps_nogrp; refine ite_all_push_wp Γ hWatchPush rfl rfl rfl rfl rfl hd_pe hpr_pe ht_f hcr_f
    hmpe fun ticks_b any_pushed _ mpb ⟨s_pb, hd_pb, hpr_pb, htr_pb, hscr_pb, hmpb⟩ => ?_
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hQ g_len s_pb mpb hd_pb hpr_pb.1 hpr_pb.2.1 hpr_pb.2.2.1 hpr_pb.2.2.2.1
      hpr_pb.2.2.2.2.2.2.2.2.1 hpr_pb.2.2.2.2.2.2.2.2.2.1 hpr_pb.2.2.2.2.2.2.2.2.2.2.1
      hpr_pb.2.2.2.2.2.2.2.2.2.2.2.1 hpr_pb.2.2.2.2.2.2.2.2.2.2.2.2.1
      hpr_pb.2.2.2.2.2.2.2.2.2.2.2.2.2 (Nat.le_refl _) hg_le
      (fun idx hidx => by rw [hscr_pb]; exact hpref_f idx (by omega))
      (by rw [hscr_pb]
          exact congGateSeqOk_frame_slice (g_len := g_len.toNat)
            (fun i _ hi => hpref_f i (Nat.lt_of_lt_of_le hi hg_le)) hseq0) hmpb
  have hseq_pb : CongGateSeqOk maxA F_cur s.core.cur_vars s_pb.scratch.scratch_buf g_len.toNat
      0 := by
    rw [hscr_pb]; exact congGateSeqOk_frame_slice (g_len := g_len.toNat)
      (fun idx _ hidx => hpref_f idx (Nat.lt_of_lt_of_le hidx hg_le)) hseq0
  clear hc; c0_hsteps_nogrp
  refine wp_loop_inv (ts := [i64, i64, i32]) (fun (_ticks, v, gl, ()) mem' =>
      ExtractIteAllInv maxA F0 F_cur c s s_pb g_len g_cap R v gl mem') (fun (_, v, _, ()) _ =>
      s.core.cur_vars - v.toNat) ?_ ?_
  · intro J28 hJ28; c0_hsteps!; exact hJ28 (ticks_b, 0#64, g_len, ()) mpb ⟨s_pb, hd_pb, rfl,
      hpr_pb, rfl, Nat.zero_le _, Nat.le_refl _, hg_le,
      (fun idx hidx => by rw [hscr_pb]; exact hpref_f idx (by omega)), hseq_pb, hmpb⟩
  rintro J28 ⟨ticks_v, v, gl, ⟨⟩⟩ m28 ⟨s', hd', hcore, hpr', htr', hv_le, hgl_ge, hgl_le, hpref,
    hseq, hm28⟩ ih28
  c0_hsteps_nogrp; refine wp_join_group (ts := []) (fun () mem' => ∃ s_ex, FullDenseInvW c F0
      F_cur s_ex ∧ IteStatePres s s_ex ∧ g_len.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧
      (∀ idx, idx < g_len.toNat →
        s_ex.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars s_ex.scratch.scratch_buf gl.toNat 0 ∧
      (FullMem c s_ex ⋆ R) mem') ?_ fun J28ex hJ28ex => ?_
  · rintro _ ⟨⟩ m_ex ⟨s_ex, hd_ex, hpr_ex, hgl_ge_ex, hgl_le_ex, hpref_ex, hseq_ex, hm_ex⟩
    c0_hsteps_nogrp; exact ite_all_flush_wp Γ rfl rfl rfl rfl hcv_lt64 hd_ex hpr_ex
      hgl_ge_ex hgl_le_ex hpref_ex hseq_ex hm_ex hQ
  c0_hsteps_nogrp; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJ28ex () m28 ⟨s', hd', hpr', hgl_ge, hgl_le, hpref, hseq, hm28⟩
  have hv_lt : v.toNat < s.core.cur_vars := by
    have hlt : v.toNat < s.core.cur_vars % 2 ^ 64 := by assumption
    rw [Nat.mod_eq_of_lt hcv_lt64] at hlt; exact hlt
  clear hc; iterate 2 (c0_hsplit; rotate_left 1; { c0_hsteps!; exact hJ28ex () m28 ⟨s', hd', hpr',
    hgl_ge, hgl_le, hpref, hseq, hm28⟩ }; clear hc)
  have hv_flags : v.toNat < s'.core.flags.length := by rw [hd'.1.core_ok.flags_len]; omega
  have hv1_nat : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_lt (by omega)
  have h2v_nat : (v <<< 1#64).toNat = 2 * v.toNat := bv64_shl1_lt (by omega)
  have h2v_vals : (v <<< 1#64).toNat < s'.core.vals.length := by
    rw [hd'.1.core_ok.vals_len]; omega
  let v552 : BitVec 32 := BitVec.setWidth 32 (v <<< 1#64)
  have hv552_nat : v552.toNat = 2 * v.toNat := by
    dsimp only [v552]; rw [BitVec.toNat_setWidth, h2v_nat]; exact Nat.mod_eq_of_lt (by omega)
  have hv552_even : v552 &&& 1#32 = 0#32 :=
    (bv32_and1_eq0_iff v552).mpr (by rw [hv552_nat]; omega)
  let v553 : BitVec 32 := v552 ||| 1#32
  have hv553_lt : v553.toNat < 2 * s.core.cur_vars := by
    dsimp only [v553]; rw [bv32_or1_eq_xor1 v552 hv552_even]; exact bv32_xor1_lt_even (by omega)
  have hv553_lit : v553.toNat = litNeg v552.toNat := by
    dsimp only [v553]; rw [bv32_or1_eq_xor1 v552 hv552_even, bv32_xor1_eq_litNeg]
  have hl0_tr : (v552.setWidth 64).toNat < s'.scratch.tarjan_reach.length := by
    rw [bv_zext32_toNat, hv552_nat, hd'.1.scratch_ok.tarjan_reach_len]; omega
  have hl1_tr : (v553.setWidth 64).toNat < s'.scratch.tarjan_reach.length := by
    rw [bv_zext32_toNat, hd'.1.scratch_ok.tarjan_reach_len]; omega
  have hwv0_nat : ((BitVec.setWidth 64 v552) <<< 1#64 + 1#64).toNat = 2 * v552.toNat + 1 :=
    bv64_shl1_add1_lt (by rw [bv_zext32_toNat]; omega)
  have hwv1_nat : ((BitVec.setWidth 64 v553) <<< 1#64 + 1#64).toNat = 2 * v553.toNat + 1 :=
    bv64_shl1_add1_lt (by rw [bv_zext32_toNat]; omega)
  have hwv0_len : ((BitVec.setWidth 64 v552) <<< 1#64 + 1#64).toNat < s'.core.wvec.length := by
    rw [hwv0_nat, hv552_nat, hd'.1.core_ok.wvec_len]; omega
  have hwv1_len : ((BitVec.setWidth 64 v553) <<< 1#64 + 1#64).toNat < s'.core.wvec.length := by
    rw [hwv1_nat, hd'.1.core_ok.wvec_len]; omega
  c0_hsteps_nogrp; refine wp_join_group (fun (ticks', gl', ()) mem' =>
      ExtractIteAllInv maxA F0 F_cur c s s_pb g_len g_cap R (v + 1#64) gl' mem')
    (fun _ ⟨ticks', gl', ⟨⟩⟩ m38 hinv38 => by
      c0_hsteps!; exact ih28 (ticks', v + 1#64, gl', ()) m38 (by dsimp only; omega) hinv38)
    (fun J38 hJ38 => ?_)
  c0_hsteps_nogrp; c0_hsplit
  · c0_hsteps_nogrp; refine wp_join_group (fun (ticks', gl', ()) mem' =>
        ExtractIteAllInv maxA F0 F_cur c s s_pb g_len g_cap R (v + 1#64) gl' mem')
      (fun _ ⟨ticks', gl', ⟨⟩⟩ m566 hinv566 => by
        c0_hsteps!; exact hJ38 (ticks', gl', ()) m566 hinv566) fun J566 hJ566 => ?_
    c0_hsteps_nogrp; refine wp_join_group (ts := []) (fun () mem' => mem' = m28) ?_
      fun J570 hJ570 => ?_
    · rintro _ ⟨⟩ m570 hm570; rw [hm570]; c0_hsteps!; exact hJ566 (ticks_v + 1#64, gl, ()) m28
        ⟨s', hd', hcore, hpr', htr', by omega, hgl_ge, hgl_le, hpref, hseq, hm28⟩
    c0_hsteps_nogrp; c0_hsplit; · c0_hsteps!; exact hJ570 () m28 rfl
    · c0_hsteps!; exact hJ570 () m28 rfl
    c0_hsteps_nogrp; refine wp_join_group (fun (ticks', gl', ()) mem' =>
        ExtractIteAllInv maxA F0 F_cur c s s_pb g_len g_cap R (v + 1#64) gl' mem')
      (fun _ ⟨ticks', gl', ⟨⟩⟩ m580 hinv580 => by
        c0_hsteps!; exact hJ566 (ticks', gl', ()) m580 hinv580) fun J580 hJ580 => ?_
    c0_hsteps_nogrp; refine wp_join_group (ts := []) (fun () mem' => mem' = m28) ?_
      fun J1067 hJ1067 => ?_
    · rintro _ ⟨⟩ m1067 hm1067; rw [hm1067]; c0_hsteps!; exact hJ580 (ticks_v + 1#64, gl, ())
        m28 ⟨s', hd', hcore, hpr', htr', by omega, hgl_ge, hgl_le, hpref, hseq, hm28⟩
    c0_hsteps_nogrp; c0_hsplit; · c0_hsteps!; exact hJ1067 () m28 rfl
    · c0_hsteps!; exact hJ1067 () m28 rfl
    · c0_hsteps_nogrp; refine wp_join_group (fun (l1, l2, stk1, stk2, sw, ()) mem' =>
          ExtractItePairPre c s' v552 v553 R l1 l2 stk1 stk2 sw mem')
        (fun _ ⟨l1, l2, stk1, stk2, sw, ⟨⟩⟩ m1575 ⟨ws64, sa, sb, hws_len, hsa_len, hsb_len,
          hargs, hm1575⟩ => ?_) fun J1575 hJ1575 => ?_
      · have hl1_lt : l1.toNat < 2 * s'.core.cur_vars := by
          cases sw <;> simp at hargs <;> rcases hargs with ⟨rfl, _⟩ <;> rw [hpr'.1] <;> omega
        have hl2_lt : l2.toNat < 2 * s'.core.cur_vars := by
          cases sw <;> simp at hargs <;> rcases hargs with ⟨_, rfl, _⟩ <;> rw [hpr'.1] <;> omega
        have hv552_lt : (BitVec.setWidth 32 (v <<< (1 : BitVec 64))).toNat <
            2 * s'.core.cur_vars := by
          rw [hpr'.1, show BitVec.setWidth 32 (v <<< (1 : BitVec 64)) = v552 from rfl,
            hv552_nat]; omega
        have hm_cp1 : (FullMemNoWks3 c s' ⋆ array64 c.pWsort ws64 ⋆
            (array64 stk1 sa ⋆ (array64 stk2 sb ⋆ R))) m1575 := by
          rw [sep_assoc (FullMemNoWks3 c s')]; exact sep5_l2r hm1575
        c0_hsteps_nogrp; refine ite_call_copy_wp hCopy hd' hl1_lt hws_len hmax_lt61 hm_cp1
          fun cnt1 ws64_1 m_cp1 hws1_len hcnt1_le hsort1 hbins1 hm1 => ?_
        c0_hsteps_nogrp; refine wp_join_group (fun (gl', ()) mem' =>
            ExtractItePairPost maxA F_cur c s s' g_len g_cap stk1 stk2 R gl' mem')
          (fun _ ⟨gl', ⟨⟩⟩ m1582 ⟨scr', ws64', sa', sb', hws', hsa', hsb', hscr'',
            hgl'1, hgl'2, hpref', hseq', hm1582⟩ => ?_) fun J1582 hJ1582 => ?_
        · have hm_reord : (FullMemNoWks3 c { core := s'.core, scratch := { s'.scratch with
                scratch_buf := scr' } } ⋆ array64 c.pWsort ws64' ⋆ array64 c.pWorkStk1
                (if sw then sa' else sb') ⋆ array64 c.pWorkStk2 (if sw then sb' else sa') ⋆ R)
              m1582 := by
            cases sw
            · rcases (by simpa using hargs : l1 = v552 ∧ l2 = v553 ∧ stk1 = c.pWorkStk2 ∧
                  stk2 = c.pWorkStk1) with ⟨_, _, rfl, rfl⟩
              simpa using sep5_r2l (sep_s34 (sep5_l2r hm1582))
            · rcases (by simpa using hargs : l1 = v553 ∧ l2 = v552 ∧ stk1 = c.pWorkStk1 ∧
                  stk2 = c.pWorkStk2) with ⟨_, _, rfl, rfl⟩
              simpa using hm1582
          rcases unfocus_full_wks3_u64 hws' (by cases sw <;> simp [hsa', hsb'])
            (by cases sw <;> simp [hsa', hsb']) hm_reord with
            ⟨ws32, k1, k2, hws32, hk1, hk2, hm_unf⟩
          let s_f : FullState := { core := s'.core, scratch := { s'.scratch with
            wsort := ws32, work_stk1 := k1, work_stk2 := k2, scratch_buf := scr' } }
          have hd_f := fullDenseInvW_with_wks3_scr hd' hws32 hk1 hk2 hscr''
          c0_hsteps!; exact hJ580 (ticks_v + 1#64 + BitVec.setWidth 64
            s'.core.wvec[(BitVec.setWidth 64 v552 <<< 1#64 + 1#64).toNat] + BitVec.setWidth 64
            s'.core.wvec[(BitVec.setWidth 64 v553 <<< 1#64 + 1#64).toNat], gl', ()) m1582
            ⟨s_f, hd_f, hcore, hpr', htr', by omega, hgl'1, hgl'2, hpref', hseq', hm_unf⟩
        · c0_hsteps_nogrp; c0_hsplit
          · have hm_ext1 : (array64 c.pWsort ws64_1 ⋆ array64 stk1 sa ⋆
                (FullMemNoWks3 c s' ⋆ (array64 stk2 sb ⋆ R))) m_cp1 := by
              rw [sep_assoc (array64 c.pWsort ws64_1)]; exact sep_s23 (sep_s12 (sep3_l2r hm1))
            c0_hsteps_nogrp; refine ite_call_ext_wp hExt (hws1_len ▸ hcnt1_le) (by omega) hsort1
              hbins1 hsa_len hmax_lt61 hm_ext1 fun u1 sa_1 m_ext1 hsa1_len hu1_le hceq1 hm_e1 => ?_
            c0_hsteps_nogrp; refine wp_join_group (fun (gl', ()) mem' =>
                ExtractItePairPost maxA F_cur c s s' g_len g_cap stk1 stk2 R gl' mem')
              (fun _ ⟨gl', ⟨⟩⟩ m2085 hinv => by c0_hsteps!; exact hJ1582 (gl', ()) m2085 hinv)
              fun J2085 hJ2085 => ?_
            c0_hsteps_nogrp; c0_hsplit
            · have hm_cp2 : (FullMemNoWks3 c s' ⋆ array64 c.pWsort ws64_1 ⋆
                  (array64 stk1 sa_1 ⋆ (array64 stk2 sb ⋆ R))) m_ext1 := by
                rw [sep_assoc (FullMemNoWks3 c s')]; exact sep_s12 (sep_s23 (sep3_l2r hm_e1))
              refine ite_call_copy_wp hCopy hd' hl2_lt hws1_len hmax_lt61 hm_cp2
                fun cnt2 ws64_2 m_cp2 hws2_len hcnt2_le hsort2 hbins2 hm2 => ?_
              c0_hsteps_nogrp; refine wp_join_group (fun (gl', ()) mem' =>
                  ExtractItePairPost maxA F_cur c s s' g_len g_cap stk1 stk2 R gl' mem')
                (fun _ ⟨gl', ⟨⟩⟩ m2588 hinv => by c0_hsteps!; exact hJ2085 (gl', ()) m2588 hinv)
                fun J2588 hJ2588 => ?_
              c0_hsteps_nogrp; c0_hsplit
              · have hm_ext2 : (array64 c.pWsort ws64_2 ⋆ array64 stk2 sb ⋆
                    (FullMemNoWks3 c s' ⋆ (array64 stk1 sa_1 ⋆ R))) m_cp2 := by
                  rw [sep_assoc (array64 c.pWsort ws64_2)]
                  exact sep_s23 (sep_s34 (sep_s12 (sep3_l2r hm2)))
                c0_hsteps_nogrp; refine ite_call_ext_wp hExt (hws2_len ▸ hcnt2_le) (by omega) hsort2
                  hbins2 hsb_len hmax_lt61 hm_ext2 fun u2 sb_1 m_ext2 hsb1_len hu2_le hceq2
                    hm_e2 => ?_
                c0_hsteps_nogrp; refine wp_join_group (fun (gl', ()) mem' =>
                    ExtractItePairPost maxA F_cur c s s' g_len g_cap stk1 stk2 R gl' mem')
                  (fun _ ⟨gl', ⟨⟩⟩ m3091 hinv => by c0_hsteps!; exact hJ2588 (gl', ()) m3091 hinv)
                  fun J3091 hJ3091 => ?_
                c0_hsteps_nogrp; c0_hsplit
                · refine wp_join_group (fun (gl', ()) mem' =>
                      ExtractItePairPost maxA F_cur c s s' g_len g_cap stk1 stk2 R gl' mem')
                    (fun _ ⟨gl', ⟨⟩⟩ m3593 hinv => by
                      c0_hsteps!; exact hJ3091 (gl', ()) m3593 hinv) fun J3593 hJ3593 => ?_
                  c0_hsteps_nogrp; c0_hsplit
                  · have hsw : sw = true := hc; subst hsw
                    rcases (by simpa using hargs : l1 = v553 ∧ l2 = v552 ∧
                      stk1 = c.pWorkStk1 ∧ stk2 = c.pWorkStk2) with ⟨rfl, rfl, rfl, rfl⟩
                    have hm_mg : (FullMemNoWks3 c s' ⋆ array64 c.pWorkStk1 sa_1 ⋆
                        array64 c.pWorkStk2 sb_1 ⋆ (array64 c.pWsort ws64_2 ⋆ R)) m_ext2 := by
                      rw [sep_assoc (FullMemNoWks3 c s' ⋆ array64 c.pWorkStk1 sa_1),
                        sep_assoc (FullMemNoWks3 c s')]
                      exact sep_s34 (sep_s23 (sep_s34 (sep_s12 (sep_s23 (sep3_l2r hm_e2)))))
                    c0_hcall hMerge
                    · refine ⟨maxA, c, F0, F_cur, s', sa_1, sb_1, array64 c.pWsort ws64_2 ⋆ R,
                        hmax3, hmax64, rfl, hd'.1, hd'.2.1, hpr'.1 ▸ hcv3, hv552_lt, hcap_scr,
                        by omega, by omega, by omega, by omega, by rwa [hv553_lit] at hceq1,
                        hceq2, hpr'.1 ▸ hseq, hm_mg, fun ret scr' m_mg hscr' hret_rng hpref'
                          hseq' hm_m => ?_⟩
                      rcases hret_rng hgl_le with ⟨hret1, hret2⟩; c0_hsteps!
                      refine hJ3593 (ret, ()) m_mg (extract_ite_post_merge hws2_len hsa1_len
                        hsb1_len hscr' (by omega) hret2
                        (fun k hk => by rw [hpref' k (by omega)]; exact hpref k hk)
                        (hpr'.1 ▸ hseq') (sep5_r2l (sep_s23 (sep_s34 (sep4_l2r hm_m)))))
                  · have hsw_f : sw = false := hc; subst hsw_f
                    rcases (by simpa using hargs : l1 = v552 ∧ l2 = v553 ∧
                      stk1 = c.pWorkStk2 ∧ stk2 = c.pWorkStk1) with ⟨rfl, rfl, rfl, rfl⟩
                    have hm_mg : (FullMemNoWks3 c s' ⋆ array64 c.pWorkStk1 sb_1 ⋆
                        array64 c.pWorkStk2 sa_1 ⋆ (array64 c.pWsort ws64_2 ⋆ R)) m_ext2 := by
                      rw [sep_assoc (FullMemNoWks3 c s' ⋆ array64 c.pWorkStk1 sb_1), sep_assoc _]
                      exact sep_s34 (sep_s23 (sep_s12 (sep_s23 (sep3_l2r hm_e2))))
                    c0_hcall hMerge
                    · refine ⟨maxA, c, F0, F_cur, s', sb_1, sa_1, array64 c.pWsort ws64_2 ⋆ R,
                        hmax3, hmax64, rfl, hd'.1, hd'.2.1, hpr'.1 ▸ hcv3, hv552_lt, hcap_scr,
                        by omega, by omega, by omega, by omega, by rwa [hv553_lit] at hceq2,
                        hceq1, hpr'.1 ▸ hseq, hm_mg, fun ret scr' m_mg hscr' hret_rng hpref'
                          hseq' hm_m => ?_⟩
                      rcases hret_rng hgl_le with ⟨hret1, hret2⟩; c0_hsteps!
                      refine hJ3593 (ret, ()) m_mg (extract_ite_post_merge hws2_len hsa1_len
                        hsb1_len hscr' (by omega) hret2
                        (fun k hk => by rw [hpref' k (by omega)]; exact hpref k hk)
                        (hpr'.1 ▸ hseq') (sep5_r2l (sep_s34 (sep_s23 (sep_s34 (sep4_l2r hm_m))))))
                · c0_hsteps!; exact hJ3091 (gl, ()) m_ext2 ⟨_, ws64_2, sa_1, sb_1, hws2_len,
                    hsa1_len, hsb1_len, hd'.1.scratch_ok.scratch_buf_len, hgl_ge, hgl_le, hpref,
                    hpr'.1 ▸ hseq, sep5_r2l (sep_s34 (sep_s12 (sep_s23 (sep3_l2r hm_e2))))⟩
              · c0_hsteps!; exact hJ2588 (gl, ()) m_cp2 ⟨_, ws64_2, sa_1, sb, hws2_len, hsa1_len,
                  hsb_len, hd'.1.scratch_ok.scratch_buf_len, hgl_ge, hgl_le, hpref,
                  hpr'.1 ▸ hseq, sep5_r2l (sep3_l2r hm2)⟩
            · c0_hsteps!; exact hJ2085 (gl, ()) m_ext1 ⟨_, ws64_1, sa_1, sb, hws1_len, hsa1_len,
                hsb_len, hd'.1.scratch_ok.scratch_buf_len, hgl_ge, hgl_le, hpref,
                hpr'.1 ▸ hseq, sep5_r2l (sep_s12 (sep_s23 (sep3_l2r hm_e1)))⟩
          · c0_hsteps!; exact hJ1582 (gl, ()) m_cp1 ⟨_, ws64_1, sa, sb, hws1_len, hsa_len,
              hsb_len, hd'.1.scratch_ok.scratch_buf_len, hgl_ge, hgl_le, hpref,
              hpr'.1 ▸ hseq, sep5_r2l (sep3_l2r hm1)⟩
      · rcases focus_full_wks3_u64 hd'.1 hm28 with ⟨ws64, s1, s2, hws, hs1, hs2, hm_foc⟩
        c0_hsteps_nogrp; c0_hsplit
        · c0_hsteps!; exact hJ1575 (v553, v552, c.pWorkStk1, c.pWorkStk2, true, ()) _
            ⟨ws64, s1, s2, hws, hs1, hs2, by simp, hm_foc⟩
        · c0_hsteps!; refine hJ1575 (v552, v553, c.pWorkStk2, c.pWorkStk1, false, ()) _
            ⟨ws64, s2, s1, hws, hs2, hs1, by simp, ?_⟩
          rw [sep_assoc (FullMemNoWks3 c s' ⋆ array64 c.pWsort ws64), sep_comm
            (array64 c.pWorkStk2 s2), ← sep_assoc (FullMemNoWks3 c s' ⋆ array64 c.pWsort ws64)]
          exact hm_foc
  all_goals (c0_hsteps!; exact hJ38 (ticks_v, gl, ()) m28 ⟨s', hd', hcore, hpr', htr', by omega,
    hgl_ge, hgl_le, hpref, hseq, hm28⟩)

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
