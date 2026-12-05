/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.U64Helpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic

/-!
# Shared Pure Helpers for Conditional Equivalence / ITE Congruence Proofs
(`Proofs.Congruence.IteHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

public theorem litNeg_lt {x n : Nat} (hx : x < 2 * n) : litNeg x < 2 * n := by
  rw [litNeg_eq]
  split <;> omega

public theorem litNeg_div2 (x : Nat) : litNeg x / 2 = x / 2 := litVar_litNeg x

public theorem litNeg_invol (x : Nat) : litNeg (litNeg x) = x := by
  rw [litNeg_eq, litNeg_eq]
  split
  · rename_i h
    have h1 : ¬(x + 1) % 2 = 0 := by omega
    simp [h1]
  · rename_i h
    have h1 : (x - 1) % 2 = 0 := by omega
    simp [h1]; omega

public theorem bv32_and1_ne0_iff (x : BitVec 32) :
    (x &&& 1#32) ≠ 0#32 ↔ x.toNat % 2 = 1 := by
  have h := bv32_and1_eq0_iff x
  refine ⟨fun hne => ?_, fun h1 he => by have h0 := h.mp he; omega⟩
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h1
  · exact absurd (h.mpr h0) hne
  · exact h1

public theorem bv32_even_of_and1_eq0 {x : BitVec 32} (h : x &&& 1#32 = 0#32) :
    x.toNat % 2 = 0 :=
  (bv32_and1_eq0_iff x).mp h

public theorem bv32_xor1_cmp (x : BitVec 32) :
    ((x &&& 1#32) ≠ 0#32 → (x ^^^ 1#32).toNat < x.toNat) ∧
    (x &&& 1#32 = 0#32 → (x ^^^ 1#32).toNat = x.toNat + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmod : x.toNat % 2 = 1 := (bv32_and1_ne0_iff x).mp h
    rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]
    have hne : x.toNat % 2 ≠ 0 := by omega
    simp [hne]; omega
  · have hmod : x.toNat % 2 = 0 := (bv32_and1_eq0_iff x).mp h
    rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]
    simp [hmod]

public theorem bv32_xor1_ne (x : BitVec 32) : x ^^^ 1#32 ≠ x := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [cg_bv32_xor1_eq_litNeg, litNeg_eq] at h
  split at h <;> omega

public theorem bv64_pack32_hi_shr (a b : BitVec 32) :
    BitVec.setWidth 32
      (((BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 b) >>> 32#64) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [u64_trunc_shr32]
  exact u64_pack32_hi a b

public theorem bv64_pack32_lo_trunc (a b : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 b) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [u64_trunc_toNat]
  exact u64_pack32_lo a b

public theorem bv64_pack32_inj {a1 b1 a2 b2 : BitVec 32}
    (h : (BitVec.setWidth 64 a1 <<< 32 ||| BitVec.setWidth 64 b1) =
         (BitVec.setWidth 64 a2 <<< 32 ||| BitVec.setWidth 64 b2)) :
    a1 = a2 ∧ b1 = b2 := by
  have hhi := congrArg (fun w => BitVec.setWidth 32 (w >>> 32#64)) h
  have hlo := congrArg (fun w => BitVec.setWidth 32 w) h
  rw [bv64_pack32_hi_shr, bv64_pack32_hi_shr] at hhi
  rw [bv64_pack32_lo_trunc, bv64_pack32_lo_trunc] at hlo
  exact ⟨hhi, hlo⟩

public theorem entails_swap23 {f : CNF Nat} {c a b : Nat}
    (h : f.EntailsClause (cnfClause [c, a, b])) :
    f.EntailsClause (cnfClause [c, b, a]) :=
  cg_entails_perm_clause (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)) h

public theorem entails_perm_213 {f : CNF Nat} {c a b : Nat}
    (h : f.EntailsClause (cnfClause [c, a, b])) :
    f.EntailsClause (cnfClause [a, c, b]) :=
  cg_entails_perm_clause (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)) h

public theorem condBinElemOk_mk {F_cur : List (List Nat)} {cv lit : Nat} {a b : BitVec 32}
    (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hne_ab : a.toNat / 2 ≠ b.toNat / 2)
    (hne_al : a.toNat / 2 ≠ lit / 2) (hne_bl : b.toNat / 2 ≠ lit / 2)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, a.toNat, b.toNat])) :
    CondBinElemOk F_cur cv lit ((BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 b) := by
  dsimp only [CondBinElemOk]
  rw [u64_pack32_hi, u64_pack32_lo]
  exact ⟨ha, hb, hne_ab, hne_al, hne_bl, hent⟩

public theorem condBinElemOk_mk_swap {F_cur : List (List Nat)} {cv lit : Nat} {a b : BitVec 32}
    (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hne_ab : a.toNat / 2 ≠ b.toNat / 2)
    (hne_al : a.toNat / 2 ≠ lit / 2) (hne_bl : b.toNat / 2 ≠ lit / 2)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, a.toNat, b.toNat])) :
    CondBinElemOk F_cur cv lit ((BitVec.setWidth 64 b <<< 32) ||| BitVec.setWidth 64 a) :=
  condBinElemOk_mk hb ha (Ne.symm hne_ab) hne_bl hne_al (entails_swap23 hent)

public theorem condEqElemOk_mk {F_cur : List (List Nat)} {cv lit : Nat} {lhs rhs : BitVec 32}
    (hlhs : lhs.toNat < 2 * cv) (hrhs : rhs.toNat < 2 * cv)
    (hne_lr : lhs.toNat / 2 ≠ rhs.toNat / 2)
    (hne_ll : lhs.toNat / 2 ≠ lit / 2) (hne_rl : rhs.toNat / 2 ≠ lit / 2)
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, lhs.toNat, litNeg rhs.toNat]))
    (h2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, litNeg lhs.toNat, rhs.toNat])) :
    CondEqElemOk F_cur cv lit ((BitVec.setWidth 64 lhs <<< 32) ||| BitVec.setWidth 64 rhs) := by
  dsimp only [CondEqElemOk]
  rw [u64_pack32_hi, u64_pack32_lo]
  exact ⟨hlhs, hrhs, hne_lr, hne_ll, hne_rl, h1, h2⟩

public theorem iteGateDef_of_condEq {F_cur : List (List Nat)} {cv cond g t e : Nat}
    {w1 w2 : BitVec 64}
    (hpos : CondEqElemOk F_cur cv (litNeg cond) w1)
    (hneg : CondEqElemOk F_cur cv cond w2)
    (hg1 : (w1 >>> 32).toNat = g) (ht : (w1 &&& 4294967295#64).toNat = t)
    (hg2 : (w2 >>> 32).toNat = g) (he : (w2 &&& 4294967295#64).toNat = e) :
    IteGateDef (cnfOfClauses F_cur) g cond t e := by
  rcases hpos with ⟨_, _, _, _, _, hp1, hp2⟩
  rcases hneg with ⟨_, _, _, _, _, hn1, hn2⟩
  rw [hg1, ht] at hp1 hp2
  rw [hg2, he] at hn1 hn2
  exact ⟨entails_perm_213 hp1, entails_perm_213 hn1, entails_perm_213 hp2, entails_perm_213 hn2⟩

public theorem iteGateDef_of_condEq_neg {F_cur : List (List Nat)} {cv cond g t e : Nat}
    {w1 w2 : BitVec 64}
    (hpos : CondEqElemOk F_cur cv (litNeg cond) w1)
    (hneg : CondEqElemOk F_cur cv cond w2)
    (hg1 : (w1 >>> 32).toNat = g) (ht : (w1 &&& 4294967295#64).toNat = t)
    (hg2 : (w2 >>> 32).toNat = litNeg g) (he : (w2 &&& 4294967295#64).toNat = e) :
    IteGateDef (cnfOfClauses F_cur) g cond t (litNeg e) := by
  rcases hpos with ⟨_, _, _, _, _, hp1, hp2⟩
  rcases hneg with ⟨_, _, _, _, _, hn1, hn2⟩
  rw [hg1, ht] at hp1 hp2
  rw [hg2, he] at hn1 hn2
  rw [litNeg_invol] at hn2
  exact ⟨entails_perm_213 hp1, by rw [litNeg_invol]; exact entails_perm_213 hn2,
    entails_perm_213 hp2, entails_perm_213 hn1⟩

public theorem congGateSeqOk_push_ite {maxA : Nat} {F_cur : List (List Nat)}
    {cv g : Nat} {scr scr' : List (BitVec 32)}
    (hmaxA : 3 ≤ maxA) (hcv : 3 ≤ cv) (hcv_bd : 2 * cv < 0xFFFFFFFF)
    (_hlen : g + 5 ≤ scr'.length)
    (hpref : ∀ idx < g, scr'[idx]? = scr[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr g 0)
    {lhs cond32 t32 e32 : BitVec 32}
    (hs0 : scr'[g]? = some lhs)
    (hs1 : scr'[g + 1]? = some 536870915#32)
    (hs2 : scr'[g + 2]? = some cond32)
    (hs3 : scr'[g + 3]? = some t32)
    (hs4 : scr'[g + 4]? = some e32)
    (hlhs : lhs.toNat < 2 * cv) (hcond : cond32.toNat < 2 * cv)
    (ht : t32.toNat < 2 * cv) (he : e32.toNat < 2 * cv)
    (hite : IteGateDef (cnfOfClauses F_cur) lhs.toNat cond32.toNat t32.toNat e32.toNat) :
    CongGateSeqOk maxA F_cur cv scr' (g + 5) 0 := by
  have harity : congGateArity 536870915#32 = 3 := by decide
  have hstride : congGateStride 536870915#32 = 3 := by decide
  have htag : (536870915#32 >>> 28).toNat = 2 := by decide
  have hmnot : 536870915#32 &&& 134217728#32 = 0#32 := by decide
  have hat : CongGateAt maxA F_cur cv scr' (g + 5) g := by
    refine ⟨lhs, 536870915#32, 3, hs0, hs1, hlhs, ?_⟩
    dsimp only
    rw [harity, hstride, htag]
    refine ⟨by omega, by omega, by omega, hmaxA, by omega, fun h => absurd hmnot h,
      fun h => absurd h (by omega), ?_, fun _ => ⟨by omega, ?_⟩⟩
    · intro k hk
      have hne : ∀ x : BitVec 32, x.toNat < 2 * cv → x ≠ 0xFFFFFFFF#32 := fun x hx h => by
        rw [h] at hx; simp at hx; omega
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨cond32, hs2, hne cond32 hcond, hcond⟩
      · exact ⟨t32, hs3, hne t32 ht, ht⟩
      · exact ⟨e32, hs4, hne e32 he, he⟩
    · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, ?_⟩)
      rw [hs2, hs3, hs4, Option.getD_some, Option.getD_some, Option.getD_some]
      exact hite
  have htail : CongGateSeqOk maxA F_cur cv scr' (g + 5) g := by
    refine CongGateSeqOk.step hat ?_
    rw [hs1, Option.getD_some, hstride]
    have heq : g + 2 + 3 = g + 5 := by omega
    rw [heq]
    exact CongGateSeqOk.done
  exact congGateSeqOk_append_gate hpref hseq htail (by omega)

public theorem condBin_of_clause_cov {F_cur : List (List Nat)} {cv alen cr lit : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar)
    (hvs : CongValsSound F_cur cv vals)
    (hcr : cr ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr = false)
    (a b : BitVec 32)
    (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hne_ab : a.toNat / 2 ≠ b.toNat / 2)
    (hne_al : a.toNat / 2 ≠ lit / 2) (hne_bl : b.toNat / 2 ≠ lit / 2)
    (hcov : ∀ l ∈ arenaClauseLits ar cr,
      vals[l]?.getD 0#8 = 255#8 ∨ l = lit ∨ l = a.toNat ∨ l = b.toNat) :
    CondBinElemOk F_cur cv lit ((BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 b) := by
  refine condBinElemOk_mk ha hb hne_ab hne_al hne_bl ?_
  refine cg_unassigned_clause_entails har hvs hcr hng (unass := [lit, a.toNat, b.toNat]) ?_
  intro l hl
  rcases hcov l hl with hfalse | rfl | rfl | rfl
  · exact Or.inl hfalse
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)

public theorem sortedRange64_dedup_step {xs : List (BitVec 64)} {q p : Nat}
    (hq : q ≤ p) (hp : p < xs.length)
    (hsort : SortedRange64 xs 0 q)
    (hprev : 0 < q → xs[q - 1]?.getD 0#64 ≤ xs[p]?.getD 0#64) :
    SortedRange64 (xs.set q (xs[p]'hp)) 0 (q + 1) := by
  intro i j hi hij hj
  have get_lt : ∀ k < q, (xs.set q (xs[p]'hp))[k]? = xs[k]? := fun k hk =>
    List.getElem?_set_ne (by omega)
  have get_q : (xs.set q (xs[p]'hp))[q]? = xs[p]? := by
    rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hp]
  by_cases hjq : j = q
  · rw [hjq] at hij ⊢
    by_cases hiq : i = q
    · rw [hiq]; exact BitVec.le_refl _
    · rw [get_lt i (by omega), get_q]
      exact BitVec.le_trans (hsort i (q - 1) (Nat.zero_le _) (by omega) (by omega))
        (hprev (by omega))
  · rw [get_lt i (by omega), get_lt j (by omega)]
    exact hsort i j hi hij (by omega)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
