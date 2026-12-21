/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Clause Hash-Table & Watch-Scan Helpers (`Proofs.Congruence.HckHelpers`)

Modular helper definitions, CAS-network lemmas, and loop WP lemmas for
`kissat_congruence_has_clause_k`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Separation-Logic Memory Footprints & Pure `FC.Head` Micro-Kit -/

public abbrev HckMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R

fc_unfold HckMem

public abbrev HckHtMem (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R

fc_unfold HckHtMem

private theorem hck_sep8_eq {H A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    ((H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ emp)))))))) ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ R) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6]

public theorem hckMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs ⋆ R) m) :
    HckMem hp h vs vs.lit_mark R m := by
  dsimp only [HckMem, congHasClauseKArrs, ArrSet, ArrSet.sepL, List.map, arrAtom] at hm ⊢
  exact hck_sep8_eq ▸ hm

public theorem hckMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HckMem hp h vs lm R m) :
    (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs (vs.set .lit_mark lm) ⋆ R) m := by
  dsimp only [HckMem, congHasClauseKArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, arrset_simp]
    at hm ⊢
  exact hck_sep8_eq.symm ▸ hm

private theorem hck_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem hck_ld_ar {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {i : Nat} (hi : i < vs.arena.length) (hm : HckHtMem h vs R m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  hck_ld_l hm fun a => hck_ld_l a (loadVal_array (by decide) hi)

private theorem hck_ld_val {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {i : Nat} (hi : i < vs.values.length) (hm : HckHtMem h vs R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  hck_ld_l hm fun a => hck_ld_l a fun b =>
    loadVal_array (t := i8) (by decide) hi
      (sep_comm (array (t := i32) h.arena vs.arena) _ ▸ b)

private theorem hck_ld_scr {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {i : Nat} (hi : i < vs.scratch_buf.length) (hm : HckHtMem h vs R m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.scratch_buf[i]'hi) :=
  hck_ld_l hm fun a => loadVal_array (t := i32) (by decide) hi
    (sep_comm (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values) _ ▸ a)

private theorem hck_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem hck_addr1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx.setWidth 64).toNat = (BitVec.ofNat 64 (1 * idx.toNat)).toNat
    rw [Common.bv32_setWidth64_toNat, Nat.one_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

private theorem hck_bv32_ne_toNat {a b : BitVec 32} (h : a ≠ b) : a.toNat ≠ b.toNat :=
  fun heq => h (BitVec.eq_of_toNat_eq heq)

private theorem hck_lt5_cases {n : Nat} (h : n < 5) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | k + 5 => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))

private def hckSet5 (cn : Nat) (c0 c1 c2 c3 c4 cl : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  match cn with
  | 0 => (cl, c1, c2, c3, c4) | 1 => (c0, cl, c2, c3, c4)
  | 2 => (c0, c1, cl, c3, c4) | 3 => (c0, c1, c2, cl, c4)
  | _ => (c0, c1, c2, c3, cl)

private def HckColInv (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (cv cr : Nat) (c0 c1 c2 c3 c4 : BitVec 32) (cn j : Nat) : Prop :=
  (∀ q < j,
    let cl := (ar[cr + 3 + q]?.getD 0#32).toNat
    vals[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < cn, cl =
      ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
  (∀ r < cn, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv) ∧
  (cn ≤ 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
  (cn ≤ 4 → c4 = 0xFFFFFFFF#32)

/-! ## 2. Pure Arena & Tuple-5 Helpers -/

private theorem hck_arena_entails_false_step {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar)
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    {cr sz : BitVec 32} (hcr : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false) (hsz_nat : sz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ ar.length) {unass : List Nat}
    (hcov : ∀ q < sz.toNat,
      let cl := (ar[cr.toNat + 3 + q]?.getD 0#32).toNat
      vals[cl]?.getD 0#8 = 0xFF#8 ∨ cl ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hsat := (clauseEvalVal_iff α _).mpr
    ((CNF.entails_clause_def.mp (har.entails cr.toNat hcr hng)) α hα)
  rw [clauseEvalVal, List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_t⟩ := hsat
  have hl_lt : l < 2 * cv := har.lits_lt cr.toNat hcr hng l hl_mem
  unfold arenaClauseLits at hl_mem
  rw [← hsz_nat, List.mem_map] at hl_mem
  obtain ⟨bv, hbv_mem, rfl⟩ := hl_mem
  have htake_len : ((ar.drop (cr.toNat + 3)).take sz.toNat).length = sz.toNat := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)
  obtain ⟨q, hq, hbq⟩ := List.getElem_of_mem hbv_mem
  rw [htake_len] at hq; rw [List.getElem_take, List.getElem_drop] at hbq
  have hcl_eq : ar[cr.toNat + 3 + q]?.getD 0#32 = bv := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) hbd),
      Option.getD_some, hbq]
  rcases hcov q hq with hff | hin
  · exfalso; rw [hcl_eq] at hff
    have hfn := hvf bv.toNat hl_lt hff
    rw [show bv.toNat ^^^ 1 = litNeg bv.toNat from rfl] at hfn
    have hf := cg_entails_neg_eval_false hfn hα; rw [hl_t] at hf; cases hf
  · rw [hcl_eq] at hin; exact ⟨bv.toNat, hin, hl_t⟩

private theorem hck_match_arena_false_entails {max_vars : Nat} {F_cur : List (List Nat)}
    {cv alen : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {tmp : List (BitVec 32)} (har : ArenaClausesInv F_cur cv alen ar)
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    {k : BitVec 32} (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    {s0 s1 s2 s3 s4 : BitVec 32}
    (hs_mem : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ∨ z = s4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass tmp k.toNat)
    {cr csz c0 c1 c2 c3 c4 : BitVec 32}
    (hcr : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hcol : HckColInv ar vals cv cr.toNat c0 c1 c2 c3 c4 k.toNat csz.toNat)
    {c0' c1' c2' c3' c4' : BitVec 32}
    (hc_perm : ∀ z, (z = c0' ∨ z = c1' ∨ z = c2' ∨ z = c3' ∨ z = c4') ↔
      (z = c0 ∨ z = c1 ∨ z = c2 ∨ z = c3 ∨ z = c4))
    (hc3_max : k.toNat = 3 → c3' = 0xFFFFFFFF#32 ∧ c4' = 0xFFFFFFFF#32)
    (hc4_max : k.toNat = 4 → c4' = 0xFFFFFFFF#32)
    (heq0 : c0' = s0) (heq1 : c1' = s1) (heq2 : c2' = s2)
    (heq3 : 4 ≤ k.toNat → c3' = s3) (heq4 : 5 ≤ k.toNat → c4' = s4)
    (hmaxv : max_vars < 2 * dimacsBound) (hcv_le : cv ≤ max_vars) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass tmp k.toNat)) := by
  refine hck_arena_entails_false_step har hvf hcr hng hsz_nat hbd fun q hq => ?_
  rcases hcol.1 q hq with hff | ⟨r, hr, hcl⟩
  · exact Or.inl hff
  · right
    let cr_bv := [c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32
    have hcr_lt : cr_bv.toNat < 2 * cv := hcol.2.1 r hr
    have hcr_ne : cr_bv ≠ 0xFFFFFFFF#32 := fun h => by
      unfold dimacsBound at hmaxv
      have hlt : cr_bv.toNat < (0xFFFFFFFF#32).toNat :=
        Nat.lt_trans (Nat.lt_of_lt_of_le hcr_lt (Nat.mul_le_mul_left 2 hcv_le))
          (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmaxv (by decide)) (by decide))
      rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hmem_pre : cr_bv = c0 ∨ cr_bv = c1 ∨ cr_bv = c2 ∨ cr_bv = c3 ∨ cr_bv = c4 := by
      dsimp only [cr_bv]
      rcases hck_lt5_cases (Nat.lt_of_lt_of_le hr hk5) with rfl | rfl | rfl | rfl | rfl <;> simp
    have hs_or : cr_bv = s0 ∨ cr_bv = s1 ∨ cr_bv = s2 ∨ cr_bv = s3 ∨ cr_bv = s4 := by
      rcases (hc_perm cr_bv).mpr hmem_pre with h | h | h | h | h
      · exact Or.inl (h.trans heq0)
      · exact Or.inr (Or.inl (h.trans heq1))
      · exact Or.inr (Or.inr (Or.inl (h.trans heq2)))
      · by_cases hk4 : 4 ≤ k.toNat
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (heq3 hk4)))))
        · exact absurd (h.trans (hc3_max
            (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le hk4)) hk3)).1) hcr_ne
      · by_cases hk5' : 5 ≤ k.toNat
        · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (heq4 hk5')))))
        · rcases Nat.eq_or_lt_of_le hk3 with hk3' | hk_gt3
          · exact absurd (h.trans (hc3_max hk3'.symm).2) hcr_ne
          · exact absurd (h.trans (hc4_max
              (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le hk5')) hk_gt3))) hcr_ne
    rcases hs_mem cr_bv hs_or with hbad | hin
    · exact absurd hbad hcr_ne
    · rwa [hcl]

private theorem hck_cl_elem_bounds {F_cur : List (List Nat)} {cv mv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar) (hcv : cv ≤ mv) (hvl : vals.length = 2 * mv)
    {cr sz j : BitVec 32} (hcr : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false) (hsz : sz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ ar.length) (hj : j.toNat < sz.toNat) :
    cr.toNat + 3 + j.toNat < ar.length ∧
    (ar[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * cv ∧
    (ar[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < vals.length := by
  have hlt_a : cr.toNat + 3 + j.toNat < ar.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbd
  let cl := ar[cr.toNat + 3 + j.toNat]?.getD 0#32
  have hcl_mem : cl.toNat ∈ arenaClauseLits ar cr.toNat := by
    unfold arenaClauseLits; rw [← hsz, List.mem_map]; refine ⟨cl, ?_, rfl⟩
    have htake_lt : j.toNat < ((ar.drop (cr.toNat + 3)).take sz.toNat).length := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)]; exact hj
    have htake : ((ar.drop (cr.toNat + 3)).take sz.toNat)[j.toNat]'htake_lt = cl := by
      simp only [List.getElem_take, List.getElem_drop, cl]
      rw [List.getElem?_eq_getElem hlt_a, Option.getD_some]
    rw [← htake]; exact List.getElem_mem _
  have hcl_lt : cl.toNat < 2 * cv := har.lits_lt cr.toNat hcr hng cl.toNat hcl_mem
  exact ⟨hlt_a, hcl_lt, hvl ▸ Nat.lt_of_lt_of_le hcl_lt (Nat.mul_le_mul_left 2 hcv)⟩

private theorem hckSet5_list {c0 c1 c2 c3 c4 c0' c1' c2' c3' c4' cl : BitVec 32} {cn : Nat}
    (htup : (c0', c1', c2', c3', c4') = hckSet5 cn c0 c1 c2 c3 c4 cl) (hcn : cn < 5) :
    [c0', c1', c2', c3', c4'] = [c0, c1, c2, c3, c4].set cn cl ∧
    (cn ≤ 2 → c3' = c3 ∧ c4' = c4) ∧ (cn ≤ 3 → c4' = c4) := by
  rcases hck_lt5_cases hcn with rfl | rfl | rfl | rfl | rfl <;> (
    cases htup
    exact ⟨rfl, fun h => by first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide),
      fun h => by first | rfl | exact absurd h (by decide)⟩)

private theorem hck_colInv_push {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {cv cr cn j : Nat} {c0 c1 c2 c3 c4 c0' c1' c2' c3' c4' cl : BitVec 32}
    (htup : (c0', c1', c2', c3', c4') = hckSet5 cn c0 c1 c2 c3 c4 cl)
    (hcn : cn < 5) (hcl_eq : cl = ar[cr + 3 + j]?.getD 0#32) (hcl_lt : cl.toNat < 2 * cv)
    (hinv : HckColInv ar vals cv cr c0 c1 c2 c3 c4 cn j) :
    HckColInv ar vals cv cr c0' c1' c2' c3' c4' (cn + 1) (j + 1) := by
  obtain ⟨hl, hc3s, hc4s⟩ := hckSet5_list htup hcn
  have hget_self : ([c0', c1', c2', c3', c4'][cn]?.getD 0xFFFFFFFF#32) = cl := by
    rw [hl, List.getElem?_set_self hcn, Option.getD_some]
  have hget_ne : ∀ r, r ≠ cn → ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32) =
      ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32) := fun r hr => by
    rw [hl, List.getElem?_set_ne (Ne.symm hr)]
  refine ⟨fun q hq => ?_, fun r hr => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hqj : q = j
    · subst hqj; right
      exact ⟨cn, Nat.lt_succ_self _, by rw [hget_self, hcl_eq]⟩
    · rcases hinv.1 q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hqj) with hff | ⟨r, hr, hcl_r⟩
      · exact Or.inl hff
      · right; exact ⟨r, Nat.lt_succ_of_lt hr, by rw [hget_ne r (Nat.ne_of_lt hr)]; exact hcl_r⟩
  · by_cases hrc : r = cn
    · subst hrc; rw [hget_self]; exact hcl_lt
    · rw [hget_ne r hrc]; exact hinv.2.1 r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hrc)
  · have h2 : cn ≤ 2 := Nat.le_of_succ_le_succ h
    have h3 := hinv.2.2.1 (Nat.le_trans h2 (by decide))
    exact ⟨(hc3s h2).1.trans h3.1, (hc3s h2).2.trans h3.2⟩
  · have h3 : cn ≤ 3 := Nat.le_of_succ_le_succ h
    exact (hc4s h3).trans (hinv.2.2.2 (Nat.le_trans h3 (by decide)))

private theorem hckCas2_lt {x y : BitVec 32} (h : y < x) :
    (hckCas2 x y).1 = y ∧ (hckCas2 x y).2 = x := by
  dsimp only [hckCas2]; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨rfl, rfl⟩

private theorem hckCas2_nlt {x y : BitVec 32} (h : ¬ y < x) :
    (hckCas2 x y).1 = x ∧ (hckCas2 x y).2 = y := by
  dsimp only [hckCas2]; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact ⟨rfl, rfl⟩

public abbrev hckCas9 (x0 x1 x2 x3 x4 : BitVec 32) :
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

/-! ## 3. Extracted Loop ASTs -/

public noncomputable abbrev hckL1 {V : Ty → Type} {L : List Ty → Type} {t1 t2 : Ty}
    (op : OpCode [t1] [t2]) (x : Arg V t1) (k : V t2 → Expr V L [.bool]) :
    Expr V L [.bool] :=
  .let_ ⟨op, (x, ())⟩ fun (z, ()) => k z

public noncomputable abbrev hckL2 {V : Ty → Type} {L : List Ty → Type} {t1 t2 t3 : Ty}
    (op : OpCode [t1, t2] [t3]) (x : Arg V t1) (y : Arg V t2)
    (k : V t3 → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨op, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev hckCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev hckLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  hckL2 (.add i64) (.var arr) (.var b) fun c => .load i32 (.var c) k

public noncomputable abbrev hckLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a => hckLd32Idx arr a k

public noncomputable abbrev hckLd32Off {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (off : BitVec 64)
    (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a =>
  hckL2 (.add i64) (.var a) (.imm off) fun b => hckLd32Idx arr b k

public noncomputable abbrev hckLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a =>
  hckL2 (.add i64) (.var arr) (.var a) fun b => .load i8 (.var b) k

public noncomputable abbrev hckSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  hckL1 (.sext 8 32) (.var x) fun b =>
  hckL1 (.sext 8 32) (.var a) fun c =>
  hckCmp32 op (.var b) (.var c) k

@[expose] public noncomputable def hckCasHead {V : Ty → Type} {L : List Ty → Type}
    (sw x y : V i32) (k : V i32 → V i32 → V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J, ()) =>
    .cons (fun (sw', (x', (y', ()))) => k sw' x' y') .nil) fun (J, ()) =>
  hckCmp32 .ugt (.var x) (.var y) fun c => .jnz (.var c)
    (.jump J (.var x, (.var y, (.var x, ())))) (.jump J (.var sw, (.var x, (.var y, ()))))

@[expose] public noncomputable def hckCasSortHead {V : Ty → Type} {L : List Ty → Type}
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

@[expose] public noncomputable def hckHtPushLit {V : Ty → Type} {L : List Ty → Type}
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

@[expose] public noncomputable def hckHtMatchExpr {V : Ty → Type} {L : List Ty → Type}
    (sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 : V i32) (ok : V .bool)
    (J19 : L [i32]) : Expr V L [.bool] :=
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

@[expose] public noncomputable def hckHtCollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar vals : V i64) (cr csz k : V i32)
    (J20 : L [i32, i32, i32, i32, i32, i32, .bool, i32]) : Expr V L [.bool] :=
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

@[expose] public noncomputable def hck_htProbeLoopExpr {V : Ty → Type} {L : List Ty → Type}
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
              hckHtMatchExpr sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 ok J19)
            .nil) fun (J20, ()) =>
          hckHtCollectExpr ar vals cr csz k J20
        ) (.jump J19 (.var sw_a, ())))
    ) (.jump J17 (.var sw_a, (.var slot, ())))) .nil) fun (J18, ()) =>
  .jump J18 (.var sw0, (.var slot0, ()))

/-! ## 4. Pure `FC.Head` Step Kit for `hck*` ASTs -/

section HckHead
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem hck_wp_eq32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (hckCmp32 .eq a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))

private theorem hck_wp_ult32 {a b : Arg Val i32} {va vb : BitVec 32}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (hckCmp32 .ult a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem hck_wp_ld32Idx {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (hckLd32Idx base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (hck_addr4 base idx hn ▸ hl) hk

private theorem hck_wp_ld32 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [.bool]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (hckLd32 base idx k) m :=
  head_wp_zext rfl (by decide) <| hck_wp_ld32Idx (Common.bv32_setWidth64_toNat idx) hl hk

private theorem hck_wp_ld32Off {base off : BitVec 64} {idx : BitVec 32} {n : Nat}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : (idx.setWidth 64 + off).toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (hckLd32Off base idx off k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| hck_wp_ld32Idx hn hl hk

private theorem hck_wp_ld8 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont [.bool]}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (hckLd8 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (hck_addr1 base idx ▸ hl) hk

private theorem hck_wp_col_ld {ar vals : BitVec 64} {cr j cl : BitVec 32} {lv : BitVec 8}
    {e₁ e₂ : Val i32 → Val i8 → Expr Val Cont [.bool]}
    (hl1 : loadVal m i32 (ar + BitVec.ofNat 64 (i32.bytes * (cr.toNat + 3 + j.toNat))) = some cl)
    (hl2 : loadVal m i8 (vals + BitVec.ofNat 64 (i8.bytes * cl.toNat)) = some lv)
    (hT : wp Γ Q X (e₁ cl lv) m)
    (hF : ¬ (0#32 : BitVec 32).slt (BitVec.signExtend 32 lv) = true → wp Γ Q X (e₂ cl lv) m) :
    wp Γ Q X (hckL1 (.zext 32 64) (.var cr) fun cr64 =>
      hckL2 (.add i64) (.var cr64) (.imm (3 : BitVec 64)) fun c3' =>
      hckL1 (.zext 32 64) (.var j) fun j64 =>
      hckL2 (.add i64) (.var c3') (.var j64) fun off =>
      hckLd32Idx ar off fun cl' => hckLd8 vals cl' fun lv' =>
      hckSgn0 .sgt lv' fun hp => .jnz (.var hp) (e₁ cl' lv') (e₂ cl' lv')) m := by
  have hcr3 : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 := by
    rw [Common.bv64_add3_toNat (Common.bv32_setWidth64_toNat cr ▸
      Nat.lt_trans (Nat.add_lt_add_right cr.isLt 3) (by decide)), Common.bv32_setWidth64_toNat]
  have hoff : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
    rw [Common.bv64_add_toNat, hcr3, Common.bv32_setWidth64_toNat]
    rw [hcr3, Common.bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cr.isLt 3) j.isLt) (by decide)
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| hck_wp_ld32Idx hoff hl1 <| hck_wp_ld8 hl2 <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) fun hf => hF (Bool.eq_false_iff.mp hf)

private theorem hck_wp_sgn0_eq {lv : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : wp Γ Q X e₁ m) (hF : BitVec.signExtend 32 lv ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (hckSgn0 .eq lv fun hz => .jnz (.var hz) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| hck_wp_eq32 rfl rfl (fun _ => hT) hF

/-! ## 5. CAS Network, Push-Literal, Match, Collect & Hash-Probe WP Lemmas -/

private theorem hck_cas_head_wp {sw x y : BitVec 32}
    {k : Val i32 → Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hk : ∀ sw' x' y', x' = (hckCas2 x y).1 → y' = (hckCas2 x y).2 →
      wp Γ Q X (k sw' x' y') m) :
    wp Γ Q X (hckCasHead sw x y k) m := by
  unfold hckCasHead
  refine wp_join_group (ts := [i32, i32, i32])
    (fun p mp => m = mp ∧ p.2.1 = (hckCas2 x y).1 ∧ p.2.2.1 = (hckCas2 x y).2)
    (fun _ ⟨sw', x', y', ⟨⟩⟩ _ ⟨hm, hx, hy⟩ => by
      subst hm; rw [Blocks.get_here]; exact hk sw' x' y' hx hy)
    fun _ hJ => head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
      (fun h =>
        have hc := hckCas2_lt (BitVec.lt_def.mpr (of_decide_eq_true h))
        head_wp_jump rfl rfl <| hJ (x, y, x, ()) m ⟨rfl, hc.1.symm, hc.2.symm⟩)
      (fun h =>
        have hc := hckCas2_nlt fun hl =>
          Bool.false_ne_true (h.symm.trans (decide_eq_true (BitVec.lt_def.mp hl)))
        head_wp_jump rfl rfl <| hJ (sw, x, y, ()) m ⟨rfl, hc.1.symm, hc.2.symm⟩)

private theorem hck_cas9_head_wp {sw0 x0 x1 x2 x3 x4 : BitVec 32}
    {k : Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hk : ∀ sw9 g0 i1 i2 h3 e4,
      g0 = (hckCas9 x0 x1 x2 x3 x4).1 → i1 = (hckCas9 x0 x1 x2 x3 x4).2.1 →
      i2 = (hckCas9 x0 x1 x2 x3 x4).2.2.1 → h3 = (hckCas9 x0 x1 x2 x3 x4).2.2.2.1 →
      e4 = (hckCas9 x0 x1 x2 x3 x4).2.2.2.2 → wp Γ Q X (k sw9 g0 i1 i2 h3 e4) m) :
    wp Γ Q X (hckCasSortHead sw0 x0 x1 x2 x3 x4 k) m := by
  unfold hckCasSortHead
  refine hck_cas_head_wp fun _ _ _ ha0 ha1 => hck_cas_head_wp fun _ _ _ hb3 hb4 =>
    hck_cas_head_wp fun _ _ _ hc2 hc4 => hck_cas_head_wp fun _ _ _ hd2 hd3 =>
    hck_cas_head_wp fun _ _ _ he1 he4 => hck_cas_head_wp fun _ _ _ hf0 hf3 =>
    hck_cas_head_wp fun _ _ _ hg0 hg2 => hck_cas_head_wp fun _ _ _ hh1 hh3 =>
    hck_cas_head_wp fun sw9 _ _ hi1 hi2 => ?_
  subst ha0 ha1 hb3 hb4 hc2 hc4 hd2 hd3 he1 he4 hf0 hf3 hg0 hg2 hh1 hh3 hi1 hi2
  exact hk sw9 _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem hck_ht_push_lit_wp {c0 c1 c2 c3 c4 cn cl : BitVec 32}
    {J : Cont [i32, i32, i32, i32, i32, i32, .bool]} (hcn : cn.toNat < 5)
    (hJ : ∀ c0' c1' c2' c3' c4',
      (c0', c1', c2', c3', c4') = hckSet5 cn.toNat c0 c1 c2 c3 c4 cl →
      J (c0', c1', c2', c3', c4', cn + 1#32, true, ()) m) :
    wp Γ Q X (hckHtPushLit c0 c1 c2 c3 c4 cn cl J) m := by
  unfold hckHtPushLit
  let tgt := hckSet5 cn.toNat c0 c1 c2 c3 c4 cl
  refine wp_join_group (ts := [i32, i32, i32, i32, i32])
    (fun p mp => m = mp ∧ (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1) = tgt)
    (fun _ ⟨a, b, c, d, e, ⟨⟩⟩ _ ⟨hm, ht⟩ => by
      subst hm; rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJ a b c d e ht))
    fun _ hJp5 => hck_wp_eq32 (va := cn) (vb := 0#32) rfl rfl
      (fun h0 => head_wp_jump rfl rfl <|
        hJp5 (cl, c1, c2, c3, c4, ()) m ⟨rfl, by dsimp only [tgt]; rw [h0]; rfl⟩)
      fun hne0 =>
    wp_join_group (ts := [i32, i32, i32, i32])
      (fun p mp => m = mp ∧ (c0, p.1, p.2.1, p.2.2.1, p.2.2.2.1) = tgt)
      (fun _ ⟨b, c, d, e, ⟨⟩⟩ _ ⟨hm, ht⟩ => by
        subst hm; rw [Blocks.get_here]
        exact head_wp_jump rfl rfl <| hJp5 (c0, b, c, d, e, ()) m ⟨rfl, ht⟩)
      fun _ hJp4 => hck_wp_eq32 (va := cn) (vb := 1#32) rfl rfl
        (fun h1 => head_wp_jump rfl rfl <|
          hJp4 (cl, c2, c3, c4, ()) m ⟨rfl, by dsimp only [tgt]; rw [h1]; rfl⟩)
        fun hne1 =>
    wp_join_group (ts := [i32, i32, i32])
      (fun p mp => m = mp ∧ (c0, c1, p.1, p.2.1, p.2.2.1) = tgt)
      (fun _ ⟨c, d, e, ⟨⟩⟩ _ ⟨hm, ht⟩ => by
        subst hm; rw [Blocks.get_here]
        exact head_wp_jump rfl rfl <| hJp4 (c1, c, d, e, ()) m ⟨rfl, ht⟩)
      fun _ hJp3 => hck_wp_eq32 (va := cn) (vb := 2#32) rfl rfl
        (fun h2 => head_wp_jump rfl rfl <|
          hJp3 (cl, c3, c4, ()) m ⟨rfl, by dsimp only [tgt]; rw [h2]; rfl⟩)
        fun hne2 =>
    wp_join_group (ts := [i32, i32])
      (fun p mp => m = mp ∧ (c0, c1, c2, p.1, p.2.1) = tgt)
      (fun _ ⟨d, e, ⟨⟩⟩ _ ⟨hm, ht⟩ => by
        subst hm; rw [Blocks.get_here]
        exact head_wp_jump rfl rfl <| hJp3 (c2, d, e, ()) m ⟨rfl, ht⟩)
      fun _ hJp2 => hck_wp_eq32 (va := cn) (vb := 3#32) rfl rfl
        (fun h3 => head_wp_jump rfl rfl <|
          hJp2 (cl, c4, ()) m ⟨rfl, by dsimp only [tgt]; rw [h3]; rfl⟩)
        fun hne3 => by
          have h4 : cn.toNat = 4 := by
            rcases hck_lt5_cases hcn with h | h | h | h | h
            · exact absurd h (hck_bv32_ne_toNat hne0)
            · exact absurd h (hck_bv32_ne_toNat hne1)
            · exact absurd h (hck_bv32_ne_toNat hne2)
            · exact absurd h (hck_bv32_ne_toNat hne3)
            · exact h
          exact head_wp_jump rfl rfl <|
            hJp2 (c3, cl, ()) m ⟨rfl, by dsimp only [tgt]; rw [h4]; rfl⟩
end HckHead

private theorem hck_ht_match_body_wp {Γ : Env} {F_cur : List (List Nat)}
    {max_vars cv alen : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {tmp : List (BitVec 32)} {Q : Post [.bool]} {X : XPost}
    {sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 cr csz : BitVec 32} {ok : Bool}
    {mj : Mem 64} {J19 : Cont [i32]}
    (har : ArenaClausesInv F_cur cv alen ar)
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hmaxv : max_vars < 2 * dimacsBound) (hcv_le : cv ≤ max_vars)
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (hs_mem : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ∨ z = s4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass tmp k.toNat)
    (hcr : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hok_c : ok = true → cn = k → HckColInv ar vals cv cr.toNat c0 c1 c2 c3 c4 k.toNat csz.toNat)
    (hRetTrue : (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass tmp k.toNat)) →
      wp Γ Q X (.ret (.imm (true : Bool), ())) mj)
    (hJ19 : ∀ sw', J19 (sw', ()) mj) :
    wp Γ Q X (hckHtMatchExpr sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 ok J19) mj := by
  unfold hckHtMatchExpr
  refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32]) (fun _ mp => mj = mp)
    (fun _ p _ hm => by subst hm; rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ19 p.1))
    fun _ hJ21 => head_wp_jnz rfl ?_ (fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl))
  intro hok_t
  refine hck_wp_eq32 rfl rfl ?_ (fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl))
  intro hcn_k
  have hcol := hok_c hok_t hcn_k
  refine hck_cas9_head_wp fun sw9 g0 i1 i2 h3 e4 hg0 hi1 hi2 hh3 he4 => ?_
  have hcas_c := hck_cas9_mem c0 c1 c2 c3 c4
  refine hck_wp_eq32 rfl rfl ?_ (fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl)); intro he0
  refine hck_wp_eq32 rfl rfl ?_ (fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl)); intro he1
  refine hck_wp_eq32 rfl rfl ?_ (fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl)); intro he2
  refine wp_join0 (fun mp => mj = mp ∧ (4 ≤ k.toNat → h3 = s3)) ?_ fun _ hJ31 =>
    hck_wp_ult32 rfl rfl (fun hlt4 => head_wp_jump rfl rfl <|
      hJ31 mj ⟨rfl, fun hge => absurd hge (Nat.not_le_of_gt hlt4)⟩) fun _ =>
    hck_wp_eq32 rfl rfl (fun he3 => head_wp_jump rfl rfl <| hJ31 mj ⟨rfl, fun _ => he3⟩)
      fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl)
  rintro _ _ ⟨rfl, he3_fn⟩; rw [Blocks.get_here]
  have hwin : (5 ≤ k.toNat → e4 = s4) → wp Γ Q X (.ret (.imm (true : Bool), ())) mj := fun he4f =>
    hRetTrue (hck_match_arena_false_entails har hvf hk3 hk5 hs_mem hcr hng hsz_nat hbd hcol
      hcas_c.1 (fun hk3' => hcas_c.2.1 (hcol.2.2.1 (hk3' ▸ Nat.le_refl _)).1
        (hcol.2.2.1 (hk3' ▸ Nat.le_refl _)).2)
      (fun hk4' => hcas_c.2.2 (hcol.2.2.2 (hk4' ▸ Nat.le_refl _)))
      (hg0.symm.trans he0) (hi1.symm.trans he1) (hi2.symm.trans he2)
      (fun hk4 => hh3.symm.trans (he3_fn hk4)) (fun hk5' => he4.symm.trans (he4f hk5'))
      hmaxv hcv_le)
  exact hck_wp_ult32 rfl rfl (fun hlt5 => hwin fun hge => absurd hge (Nat.not_le_of_gt hlt5))
    fun _ => hck_wp_eq32 rfl rfl (fun he4s => hwin fun _ => he4s)
      fun _ => head_wp_jump rfl rfl (hJ21 _ mj rfl)

private theorem hck_ht_collect_lits_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {cr csz k : BitVec 32} {mj : Mem 64}
    {J20 : Cont [i32, i32, i32, i32, i32, i32, .bool, i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize vs.arena cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ vs.arena.length)
    (hk5 : k.toNat ≤ 5) (hmj : HckHtMem h vs R mj)
    (hJ20 : ∀ c0 c1 c2 c3 c4 cn ok j,
      (ok = true → cn = k →
        HckColInv vs.arena vs.values h.cur_vars.toNat cr.toNat c0 c1 c2 c3 c4 k.toNat csz.toNat) →
      J20 (c0, c1, c2, c3, c4, cn, ok, j, ()) mj) :
    wp Γ Q X (hckHtCollectExpr h.arena h.values cr csz k J20) mj := by
  unfold hckHtCollectExpr
  refine wp_loop_inv (ts := [i32, i32, i32, i32, i32, i32, i32])
    (fun p ml => mj = ml ∧ p.2.2.2.2.2.2.1.toNat ≤ csz.toNat ∧ p.2.2.2.2.2.1.toNat ≤ k.toNat ∧
      HckColInv vs.arena vs.values h.cur_vars.toNat cr.toNat
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1.toNat p.2.2.2.2.2.2.1.toNat)
    (fun p _ => csz.toNat - p.2.2.2.2.2.2.1.toNat)
    (fun _ hJ21 => head_wp_jump rfl rfl <|
      hJ21 (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32,
        0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) mj
        ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩)
    fun _ ⟨c0, c1, c2, c3, c4, cn, j, ⟨⟩⟩ _ ⟨hm_eq, hj_le, hcn_le, hinv⟩ hLc => by
    subst hm_eq; rw [Blocks.get_here]
    refine hck_wp_ult32 (va := j) (vb := csz) rfl rfl ?_ fun hj_ge => head_wp_jump rfl rfl <|
      hJ20 c0 c1 c2 c3 c4 cn true j fun _ hcn_k =>
        Nat.le_antisymm hj_le hj_ge ▸ congrArg BitVec.toNat hcn_k ▸ hinv
    intro hj_lt
    obtain ⟨hcl_arr, hcl_lt', hcl_v⟩ :=
      hck_cl_elem_bounds har hcv_le hvals_len hcr hng hsz_nat hbd hj_lt
    let cl := vs.arena[cr.toNat + 3 + j.toNat]'hcl_arr
    have hcl_eq : cl = vs.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 := by
      dsimp only [cl]; rw [List.getElem?_eq_getElem hcl_arr, Option.getD_some]
    have hcl_nat_eq : cl.toNat = (vs.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat :=
      congrArg BitVec.toNat hcl_eq
    have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := hcl_nat_eq ▸ hcl_lt'
    have hcl_v' : cl.toNat < vs.values.length := hcl_nat_eq ▸ hcl_v
    have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
      Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hj_lt csz.isLt)
    refine hck_wp_col_ld (hck_ld_ar hcl_arr hmj) (hck_ld_val hcl_v' hmj)
      (head_wp_jump rfl rfl <| hJ20 c0 c1 c2 c3 c4 cn false j fun hf => by cases hf)
      fun hnsgt => ?_
    refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32, .bool])
      (fun p mp => mj = mp ∧ p.2.2.2.2.2.1.toNat ≤ k.toNat ∧
        HckColInv vs.arena vs.values h.cur_vars.toNat cr.toNat
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1.toNat (j.toNat + 1))
      (fun _ ⟨c0', c1', c2', c3', c4', cn', _ok', ⟨⟩⟩ _ ⟨hm_eq, hcn'_le, hinv'⟩ => by
        subst hm_eq; rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hLc (c0', c1', c2', c3', c4', cn', j + 1#32, ()) mj
            (hj1 ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
            ⟨rfl, hj1 ▸ hj_lt, hcn'_le, hj1 ▸ hinv'⟩)
      fun _ hJ22 => hck_wp_sgn0_eq ?_ ?_
    · refine hck_wp_eq32 rfl rfl (fun _ => head_wp_jump rfl rfl <|
        hJ20 c0 c1 c2 c3 c4 cn false j fun hf => by cases hf) fun hne_k => ?_
      have hcn_lt : cn.toNat < k.toNat := Nat.lt_of_le_of_ne hcn_le (hck_bv32_ne_toNat hne_k)
      have hcn1 : (cn + 1#32).toNat = cn.toNat + 1 :=
        Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hcn_lt k.isLt)
      exact hck_ht_push_lit_wp (Nat.lt_of_lt_of_le hcn_lt hk5) fun c0' c1' c2' c3' c4' htup =>
        hJ22 (c0', c1', c2', c3', c4', cn + 1#32, true, ()) mj ⟨rfl, hcn1 ▸ hcn_lt,
          hcn1 ▸ hck_colInv_push htup (Nat.lt_of_lt_of_le hcn_lt hk5) hcl_eq hcl_lt hinv⟩
    · intro hne0
      have hv_ff : vs.values[cl.toNat]?.getD 0#8 = 0xFF#8 := by
        have hdom := hvdom cl.toNat hcl_lt
        rw [List.getElem?_eq_getElem hcl_v', Option.getD_some] at hdom ⊢
        exact hck_bv8_ne0_not_sext_sgt0_eqff hdom hnsgt hne0
      refine head_wp_jump rfl rfl <| hJ22 (c0, c1, c2, c3, c4, cn, true, ()) mj
        ⟨rfl, hcn_le, fun q hq => ?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩
      by_cases hqj : q = j.toNat
      · subst hqj; left; rwa [← hcl_eq]
      · exact hinv.1 q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hqj)

public theorem hck_ht_probe_loop_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k g0 i1 i2 h3 e4 sw0 : BitVec 32} {ht_off ht_sz slot0 : BitVec 64} {mj : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    (hwb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congHasClauseKArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hvf : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (hht_lt : ht_sz.toNat < 2 ^ 30) (hht_bd : ht_off.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat)
    (hpow : ∃ p, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p)
    (he : ∃ e < ht_sz.toNat, vs.scratch_buf[ht_off.toNat + e]? = some 0xFFFFFFFF#32)
    (hht_refs : ∀ j < ht_sz.toNat,
      let cr := vs.scratch_buf[ht_off.toNat + j]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hs_mem : ∀ z, (z = g0 ∨ z = i1 ∨ z = i2 ∨ z = h3 ∨ z = e4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass vs.tmp_lits k.toNat)
    (hslot0 : slot0.toNat < ht_sz.toNat) (hmj : HckHtMem h vs R mj)
    (hRet : ∀ res : Bool,
      (res = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass vs.tmp_lits k.toNat))) →
      wp Γ Q X (.ret (.imm res, ())) mj) :
    wp Γ Q X (hck_htProbeLoopExpr (V := Val) (L := Cont) ht_off ht_sz
      k e4 g0 h3 i1 i2 sw0 slot0 h.arena h.values h.scratch_buf) mj := by
  have hmx := hwb.max_vars_lt; have hsc := hcb.scratch_cap_lt; unfold dimacsBound at hmx hsc
  have hcv_le := hwb.cur_vars_le; have hal_le := hwb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  obtain ⟨e, he_lt, he_empty⟩ := he
  unfold hck_htProbeLoopExpr
  refine wp_loop_break_group (brkTs := [i32, i64]) (lpTs := [i32, i64])
    (fun _ mb => mj = mb)
    (fun rem p ms => mj = ms ∧ rem = (e + ht_sz.toNat - p.2.1.toNat) % ht_sz.toNat ∧
      p.2.1.toNat < ht_sz.toNat) ?_ ?_ fun _ _ _ hLp =>
    head_wp_jump rfl rfl <| hLp _ (sw0, slot0, ()) mj ⟨rfl, rfl, hslot0⟩
  · rintro _ ⟨_, _, ⟨⟩⟩ _ rfl; rw [Blocks.get_here]; exact hRet false fun hf => by cases hf
  · rintro _ _ _ ⟨sw_a, slot, ⟨⟩⟩ _ hBs hLs ⟨rfl, rfl, hslot_lt⟩
    rw [Blocks.get_here]
    have hidx_scr : ht_off.toNat + slot.toNat < vs.scratch_buf.length :=
      hscr_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot_lt _) hht_bd
    have hidx_eq : (ht_off + slot).toNat = ht_off.toNat + slot.toNat :=
      Common.bv64_add_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot_lt _)
        (Nat.le_trans hht_bd (Nat.le_of_lt hsc))) (by decide))
    refine head_wp_jnz rfl ?_ (fun hf => by cases hf)
    intro _
    refine head_wp_add rfl rfl <| hck_wp_ld32Idx hidx_eq (hck_ld_scr hidx_scr hmj) <|
      hck_wp_eq32 rfl rfl (fun _ => head_wp_jump rfl rfl (hBs (sw_a, slot, ()) mj rfl))
        fun hcr_ne => ?_
    let cr := vs.scratch_buf[ht_off.toNat + slot.toNat]'hidx_scr
    have hslot_ne : slot.toNat ≠ e := fun hse => hcr_ne <| by
      have h1 : vs.scratch_buf[ht_off.toNat + slot.toNat]? = some cr :=
        List.getElem?_eq_getElem hidx_scr
      rw [hse, he_empty] at h1; exact (Option.some.inj h1).symm
    have hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
      have h1 := hht_refs slot.toNat hslot_lt; dsimp only at h1
      rw [List.getElem?_eq_getElem hidx_scr, Option.getD_some] at h1
      exact h1.resolve_left hcr_ne
    have hwf := har.refs_wf cr.toNat hcr_ref
    have hcr3_le : cr.toNat + 3 ≤ vs.arena.length := har_len.symm ▸ Nat.le_trans hwf.1 hal_le
    have hcr_arr : cr.toNat < vs.arena.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hcr3_le
    have hcr2_arr : cr.toNat + 2 < vs.arena.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hcr3_le
    have ⟨hstep_lt, hstep_dec⟩ := hck_slot_step_lt hpow hht_lt he_lt hslot_lt hslot_ne
    refine hck_wp_ld32 (hck_ld_ar hcr_arr hmj) <|
      wp_join_group (ts := [i32]) (fun _ mn => mj = mn)
        (fun _ ⟨sw_n, ⟨⟩⟩ _ hm => by
          subst hm; rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl <|
            head_wp_jump rfl rfl <|
              hLs _ (sw_n, (slot + 1#64) &&& (ht_sz - 1#64), ()) mj hstep_dec ⟨rfl, rfl, hstep_lt⟩)
        fun _ hJn => head_wp_or rfl rfl <| head_wp_and rfl rfl <|
          hck_wp_eq32 rfl rfl ?_ (fun _ => head_wp_jump rfl rfl (hJn (sw_a, ()) mj rfl))
    intro hng_raw
    have hng : arenaClauseGarb vs.arena cr.toNat = false := by
      unfold arenaClauseGarb arenaHdr
      rw [List.getElem?_eq_getElem hcr_arr, Option.getD_some]
      exact hck_garb_false_of_and hng_raw
    let csz := vs.arena[cr.toNat + 2]'hcr2_arr
    have hcsz_nat : csz.toNat = arenaClauseSize vs.arena cr.toNat := by
      dsimp only [csz]; unfold arenaClauseSize
      rw [List.getElem?_eq_getElem hcr2_arr, Option.getD_some]
    have hbd_c : cr.toNat + 3 + csz.toNat ≤ vs.arena.length :=
      hcsz_nat.symm ▸ har_len.symm ▸ Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal_le)
    have hcr2_n : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
      rw [Common.bv64_add2_toNat (Common.bv32_setWidth64_toNat cr ▸
        Nat.lt_trans (Nat.add_lt_add_right cr.isLt 2) (by decide)), Common.bv32_setWidth64_toNat]
    refine hck_wp_ld32Off hcr2_n (hck_ld_ar hcr2_arr hmj) <|
      wp_join_group (ts := [i32, i32, i32, i32, i32, i32, .bool, i32])
        (fun p mb => mj = mb ∧ (p.2.2.2.2.2.2.1 = true → p.2.2.2.2.2.1 = k →
          HckColInv vs.arena vs.values h.cur_vars.toNat cr.toNat
            p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 k.toNat csz.toNat))
        (fun _ ⟨c0, c1, c2, c3, c4, cn, ok, _, ⟨⟩⟩ _ ⟨hm, hok_c⟩ => by
          subst hm; rw [Blocks.get_here]
          exact hck_ht_match_body_wp har hvf hmx hcv_le hk3 hk5 hs_mem hcr_ref hng hcsz_nat hbd_c
            hok_c (fun hent => hRet true fun _ => hent) fun sw' => hJn (sw', ()) mj rfl)
        fun _ hJ20 => hck_ht_collect_lits_wp hcv_le hvals_len har hvdom hcr_ref hng hcsz_nat hbd_c
          hk5 hmj fun c0 c1 c2 c3 c4 cn ok j hok_c =>
            hJ20 (c0, c1, c2, c3, c4, cn, ok, j, ()) mj ⟨rfl, hok_c⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
