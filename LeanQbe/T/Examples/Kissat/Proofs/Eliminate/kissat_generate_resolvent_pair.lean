/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_generate_resolvent_pair`
(`Proofs.Eliminate.kissat_generate_resolvent_pair`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

private theorem res_nodup_lt_length_le :
    ∀ (n : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ xs.erase n, x < n := fun x hx => by
        have hx0 := hlt x (List.mem_of_mem_erase hx)
        have hne : x ≠ n := fun heq => hnd.not_mem_erase (heq ▸ hx)
        omega
      have hih := res_nodup_lt_length_le n (xs.erase n) hnd' hlt'
      have hlen : (xs.erase n).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ xs, x < n := fun x hx => by
        have hx0 := hlt x hx
        have hne : x ≠ n := fun heq => hmem (heq ▸ hx)
        omega
      have hih := res_nodup_lt_length_le n xs hnd hlt'
      omega

private abbrev resTmpLits (tmp : List (BitVec 32)) (n : Nat) : List Nat :=
  (tmp.take n).map BitVec.toNat

private structure ResBufState (mv cv n : Nat) (lm : List (BitVec 8))
    (tmp : List (BitVec 32)) : Prop where
  lm_len : lm.length = 2 * mv
  tmp_len : tmp.length = mv
  n_le : n ≤ cv
  lits_lt : ∀ k < n, (tmp[k]?.getD 0#32).toNat < 2 * cv
  vars_nodup : ((tmp.take n).map fun x => x.toNat / 2).Nodup
  lm_iff : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ resTmpLits tmp n

private theorem resBufState_init {mv cv : Nat} {lm : List (BitVec 8)} {tmp : List (BitVec 32)}
    (hlm : lm.length = 2 * mv) (htmp : tmp.length = mv) (hclr : LitMarksClear mv lm) :
    ResBufState mv cv 0 lm tmp :=
  ⟨hlm, htmp, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), by simp,
   fun x hx => ⟨fun hnz => absurd (hclr x hx) hnz, fun hm => by simp [resTmpLits] at hm⟩⟩

private theorem resBufState_var_not_mem {mv cv n : Nat} {lm : List (BitVec 8)}
    {tmp : List (BitVec 32)} {l : BitVec 32}
    (hst : ResBufState mv cv n lm tmp) (hcv : cv ≤ mv) (hl : l.toNat < 2 * cv)
    (hmk0 : lm[l.toNat]?.getD 0#8 = 0#8) (hmk1 : lm[l.toNat ^^^ 1]?.getD 0#8 = 0#8) :
    l.toNat / 2 ∉ ((tmp.take n).map fun x => x.toNat / 2) := by
  intro hmem
  obtain ⟨y, hy_mem, hy_div⟩ := List.mem_map.mp hmem
  have hy_in : y.toNat ∈ resTmpLits tmp n := List.mem_map.mpr ⟨y, hy_mem, rfl⟩
  have hmod : y.toNat = l.toNat ∨ y.toNat = l.toNat ^^^ 1 := by
    have hxor := fwd_xor1_mod2 l.toNat
    have hdiv := nat_xor1_div2 l.toNat
    omega
  rcases hmod with h0 | h1
  · exact (hst.lm_iff l.toNat (by omega)).mpr (h0 ▸ hy_in) hmk0
  · have hlt1 : l.toNat ^^^ 1 < 2 * mv := elim_nat_xor1_lt_two_mul (by omega)
    exact (hst.lm_iff (l.toNat ^^^ 1) hlt1).mpr (h1 ▸ hy_in) hmk1

private theorem resBufState_lt_cv {mv cv n : Nat} {lm : List (BitVec 8)}
    {tmp : List (BitVec 32)} {l : BitVec 32}
    (hst : ResBufState mv cv n lm tmp) (hcv : cv ≤ mv) (hl : l.toNat < 2 * cv)
    (hmk0 : lm[l.toNat]?.getD 0#8 = 0#8) (hmk1 : lm[l.toNat ^^^ 1]?.getD 0#8 = 0#8) :
    n < cv := by
  have hnm := resBufState_var_not_mem hst hcv hl hmk0 hmk1
  have hnd : (l.toNat / 2 :: ((tmp.take n).map fun x => x.toNat / 2)).Nodup :=
    List.nodup_cons.mpr ⟨hnm, hst.vars_nodup⟩
  have hlt : ∀ v ∈ (l.toNat / 2 :: ((tmp.take n).map fun x => x.toNat / 2)), v < cv := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hrest
    · omega
    · obtain ⟨y, hy_mem, rfl⟩ := List.mem_map.mp hrest
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hy_mem
      have hk_n : k < n := by simp [List.length_take, hst.tmp_len] at hk; omega
      have h0 := hst.lits_lt k hk_n
      have hn_le := hst.n_le
      have htl_len := hst.tmp_len
      have heq : tmp[k]?.getD 0#32 = y := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hget, List.getElem_take]
      rw [heq] at h0; omega
  have hlen := res_nodup_lt_length_le cv _ hnd hlt
  have htl : ((tmp.take n).map fun x => x.toNat / 2).length = n := by
    have hn_le := hst.n_le
    rw [List.length_map, List.length_take, hst.tmp_len]; omega
  rw [List.length_cons, htl] at hlen; omega

private theorem resBufState_push {mv cv n : Nat} {lm : List (BitVec 8)}
    {tmp : List (BitVec 32)} {l : BitVec 32}
    (hst : ResBufState mv cv n lm tmp) (hcv : cv ≤ mv) (hl : l.toNat < 2 * cv)
    (hmk0 : lm[l.toNat]?.getD 0#8 = 0#8) (hmk1 : lm[l.toNat ^^^ 1]?.getD 0#8 = 0#8) :
    let lm' := lm.set l.toNat 1#8
    let tmp' := tmp.set n l
    ResBufState mv cv (n + 1) lm' tmp' ∧
    resTmpLits tmp' (n + 1) = resTmpLits tmp n ++ [l.toNat] := by
  intro lm' tmp'
  have hn_lt : n < cv := resBufState_lt_cv hst hcv hl hmk0 hmk1
  have hn_tmp : n < tmp.length := by rw [hst.tmp_len]; omega
  have hnm := resBufState_var_not_mem hst hcv hl hmk0 hmk1
  have htake : tmp'.take (n + 1) = tmp.take n ++ [l] := by
    apply List.ext_getElem
    · simp [tmp', List.length_take, List.length_set, hst.tmp_len]; omega
    · intro k hk1 hk2
      have hlen_t : (tmp.take n).length = n := by rw [List.length_take, hst.tmp_len]; omega
      by_cases hkn : k < n
      · rw [List.getElem_take, List.getElem_append_left (by omega), List.getElem_take]
        dsimp only [tmp']; rw [List.getElem_set_ne (by omega)]
      · have hke : k = n := by
          simp [tmp', List.length_take, List.length_set, hst.tmp_len] at hk1; omega
        subst hke
        rw [List.getElem_take, List.getElem_append_right (by omega)]
        simp [tmp', hlen_t]
  have hlits_eq : resTmpLits tmp' (n + 1) = resTmpLits tmp n ++ [l.toNat] := by
    unfold resTmpLits; rw [htake, List.map_append]; rfl
  refine ⟨⟨by rw [List.length_set, hst.lm_len], by rw [List.length_set, hst.tmp_len],
    by omega, ?_, ?_, ?_⟩, hlits_eq⟩
  · intro k hk
    by_cases hkn : k = n
    · subst hkn; dsimp only [tmp']; rw [List.getElem?_set_self hn_tmp, Option.getD_some]; exact hl
    · dsimp only [tmp']; rw [List.getElem?_set_ne (by omega)]; exact hst.lits_lt k (by omega)
  · rw [htake, List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hst.vars_nodup, by simp, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro heq; exact hnm (heq ▸ ha)⟩
  · intro x hx
    rw [hlits_eq, List.mem_append, List.mem_singleton]
    by_cases hxl : x = l.toNat
    · subst hxl; dsimp only [lm']
      rw [List.getElem?_set_self (by rw [hst.lm_len]; omega), Option.getD_some]
      simp
    · dsimp only [lm']; rw [List.getElem?_set_ne (Ne.symm hxl), hst.lm_iff x hx]
      simp [hxl]

private theorem res_u8_eq_zero_of_zext32 {b : BitVec 8}
    (h : BitVec.setWidth 32 b = 0#32) : b = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at h1
  exact h1

private theorem res_u8_ne_zero_of_zext32 {b : BitVec 8}
    (h : ¬BitVec.setWidth 32 b = 0#32) : b ≠ 0#8 :=
  fun h0 => h (by rw [h0]; rfl)

private theorem res_vals_false_entails {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} {l : Nat}
    (hvs : Level0ValsSound F_cur cv vals) (hl : l < 2 * cv) (hl_va : l < vals.length)
    (hnp : (0#32 : BitVec 32).slt (vals[l].signExtend 32) = false)
    (hnz : ¬vals[l].signExtend 32 = 0#32) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  have hget : vals[l]?.getD 0#8 = vals[l] := by
    rw [List.getElem?_eq_getElem hl_va, Option.getD_some]
  have hdom := hvs.domain l hl
  rw [hget] at hdom
  rcases hdom with h0 | h1 | hff
  · exact absurd (by rw [h0]; rfl) hnz
  · exfalso; rw [h1] at hnp; exact absurd hnp (by decide)
  · exact hvs.false_sound l hl (by rw [hget]; exact hff)

private def resEntryClause (ar : List (BitVec 32)) (lit : Nat) (w : BitVec 32) : List Nat :=
  if (w &&& 0x80000000#32) ≠ 0#32 then [lit, (w &&& 0x7FFFFFFF#32).toNat]
  else arenaClauseLits ar w.toNat

private theorem resEntryClause_entails {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (ha : ArenaClausesInv F_cur cv al ar) (hb : BveEntryOk F_cur cv al ar lit w) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (resEntryClause ar lit w)) := by
  unfold BveEntryOk at hb; unfold resEntryClause
  split at hb
  · rename_i hc; rw [ite_eq_left hc]; exact hb.2
  · rename_i hc; rw [ite_eq_right hc]; exact ha.entails w.toNat hb.1 hb.2

private def ResCover (F_cur : List (List Nat)) (piv : Nat) (C : List Nat)
    (tmp : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ l ∈ C, l = piv ∨ l ∈ resTmpLits tmp n ∨
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])

private def ResPrefixCover (F_cur : List (List Nat)) (piv cr k : Nat)
    (ar tmp : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ j < k,
    let l := (ar[cr + 3 + j]?.getD 0#32).toNat
    l = piv ∨ l ∈ resTmpLits tmp n ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])

private theorem resCover_mono {F_cur : List (List Nat)} {piv : Nat} {C : List Nat}
    {tmp tmp' : List (BitVec 32)} {n n' : Nat}
    (hc : ResCover F_cur piv C tmp n)
    (hsub : ∀ x ∈ resTmpLits tmp n, x ∈ resTmpLits tmp' n') :
    ResCover F_cur piv C tmp' n' := fun l hl => by
  rcases hc l hl with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (hsub l h2))
  · exact Or.inr (Or.inr h3)

private theorem resPrefixCover_step {F_cur : List (List Nat)} {piv cr k : Nat}
    {ar tmp tmp' : List (BitVec 32)} {n n' : Nat}
    (hc : ResPrefixCover F_cur piv cr k ar tmp n)
    (hsub : ∀ x ∈ resTmpLits tmp n, x ∈ resTmpLits tmp' n')
    (hcur : let l := (ar[cr + 3 + k]?.getD 0#32).toNat
      l = piv ∨ l ∈ resTmpLits tmp' n' ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) :
    ResPrefixCover F_cur piv cr (k + 1) ar tmp' n' := fun j hj => by
  by_cases hjk : j = k
  · subst hjk; exact hcur
  · rcases hc j (by omega) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hsub _ h2))
    · exact Or.inr (Or.inr h3)

private theorem resPrefixCover_done {F_cur : List (List Nat)} {piv cr : Nat}
    {ar tmp : List (BitVec 32)} {n : Nat}
    (hcr2 : cr + 2 < ar.length) (hbd : cr + 3 + (ar[cr + 2]).toNat ≤ ar.length)
    (hcov : ResPrefixCover F_cur piv cr (ar[cr + 2]).toNat ar tmp n) :
    ResCover F_cur piv (arenaClauseLits ar cr) tmp n := by
  intro l hl
  have hsz : arenaClauseSize ar cr = (ar[cr + 2]).toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2, Option.getD_some]
  rw [arenaClauseLits_mem_iff (by rw [hsz]; exact hbd)] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  exact hcov j (by rw [← hsz]; exact hj)

private theorem res_bv32_xor1_toNat (l : BitVec 32) : (l ^^^ 1#32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl

private theorem res_large_lit_lt {F_cur : List (List Nat)} {cv al cr i : Nat}
    {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar) (href : cr ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr = false)
    (hcr2 : cr + 2 < ar.length) (hbd : cr + 3 + (ar[cr + 2]).toNat ≤ ar.length)
    (hi : i < (ar[cr + 2]).toNat) :
    (ar[cr + 3 + i]'(by omega)).toNat < 2 * cv := by
  have hsz : arenaClauseSize ar cr = (ar[cr + 2]).toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2, Option.getD_some]
  have hmem : (ar[cr + 3 + i]'(by omega)).toNat ∈ arenaClauseLits ar cr := by
    rw [arenaClauseLits_mem_iff (by rw [hsz]; exact hbd)]
    refine ⟨i, by rw [hsz]; exact hi, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact ha.lits_lt cr href hng _ hmem

private theorem res_large_iter_bounds {F_cur : List (List Nat)} {mv cv al cr : Nat}
    {ar : List (BitVec 32)} {vals lm : List (BitVec 8)} {iL : BitVec 32}
    (hcv : cv ≤ mv)
    (hva_len : vals.length = 2 * mv) (hlm_len : lm.length = 2 * mv)
    (ha : ArenaClausesInv F_cur cv al ar) (href : cr ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr = false) (hcr2 : cr + 2 < ar.length)
    (hbd : cr + 3 + (ar[cr + 2]).toNat ≤ ar.length) (hi : iL.toNat < (ar[cr + 2]).toNat) :
    ∃ (hcr3i : cr + iL.toNat + 3 < ar.length),
      let l := ar[cr + iL.toNat + 3]'hcr3i
      (iL + 1#32).toNat = iL.toNat + 1 ∧
      l.toNat < 2 * cv ∧ l.toNat < vals.length ∧ l.toNat < lm.length ∧
      (l ^^^ 1#32).toNat = l.toNat ^^^ 1 ∧ (l ^^^ 1#32).toNat < lm.length ∧
      (ar[cr + 3 + iL.toNat]?.getD 0#32).toNat = l.toNat := by
  have hcr3i : cr + iL.toNat + 3 < ar.length := by omega
  have hl_eq : ar[cr + iL.toNat + 3]'hcr3i = ar[cr + 3 + iL.toNat]'(by omega) := by congr 1; omega
  have hl_lt : (ar[cr + iL.toNat + 3]'hcr3i).toNat < 2 * cv := by
    rw [hl_eq]; exact res_large_lit_lt ha href hng hcr2 hbd hi
  have hln_n := res_bv32_xor1_toNat (ar[cr + iL.toNat + 3]'hcr3i)
  refine ⟨hcr3i, by rw [BitVec.toNat_add]; simp; omega, hl_lt, by omega, by omega, hln_n,
    by rw [hln_n, hlm_len]; exact elim_nat_xor1_lt_two_mul (by omega), ?_⟩
  rw [show cr + 3 + iL.toNat = cr + iL.toNat + 3 by omega,
    List.getElem?_eq_getElem hcr3i, Option.getD_some]

private theorem res_large_entry_bounds {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hb : BveEntryOk F_cur cv al ar lit w) (hnb : (w &&& 0x80000000#32) = 0#32) :
    resEntryClause ar lit w = arenaClauseLits ar w.toNat ∧
    w.toNat ∈ arenaClauseRefs ar al ∧ arenaClauseGarb ar w.toNat = false ∧
    ∃ (hcr2 : w.toNat + 2 < ar.length), w.toNat + 3 + (ar[w.toNat + 2]'hcr2).toNat ≤ ar.length := by
  unfold BveEntryOk at hb; rw [ite_eq_right (fun h => h hnb)] at hb
  have hwf := ha.refs_wf w.toNat hb.1
  have hcr2 : w.toNat + 2 < ar.length := by omega
  have hsz : (ar[w.toNat + 2]'hcr2).toNat = arenaClauseSize ar w.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2, Option.getD_some]
  refine ⟨by unfold resEntryClause; rw [ite_eq_right (fun h => h hnb)], hb.1, hb.2, hcr2, by omega⟩

private theorem res_bin_entry_bounds {F_cur : List (List Nat)} {mv cv al : Nat}
    {ar : List (BitVec 32)} {vals lm : List (BitVec 8)} {lit : Nat} {w : BitVec 32}
    (hcv : cv ≤ mv) (hva_len : vals.length = 2 * mv) (hlm_len : lm.length = 2 * mv)
    (hb : BveEntryOk F_cur cv al ar lit w) (hbin : (w &&& 0x80000000#32) ≠ 0#32) :
    resEntryClause ar lit w = [lit, (w &&& 0x7FFFFFFF#32).toNat] ∧
    (w &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (w &&& 0x7FFFFFFF#32).toNat < vals.length ∧ (w &&& 0x7FFFFFFF#32).toNat < lm.length ∧
    ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat = (w &&& 0x7FFFFFFF#32).toNat ^^^ 1 ∧
    ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < lm.length := by
  unfold BveEntryOk at hb; rw [ite_eq_left hbin] at hb
  have hln := res_bv32_xor1_toNat (w &&& 0x7FFFFFFF#32)
  exact ⟨by unfold resEntryClause; rw [ite_eq_left hbin], hb.1, by omega, by omega, hln,
    by rw [hln, hlm_len]; exact elim_nat_xor1_lt_two_mul (by omega)⟩

private theorem res_prefix_step_same {F_cur : List (List Nat)} {piv cr k n : Nat}
    {ar tmp : List (BitVec 32)} {l : Nat}
    (hcov : ResPrefixCover F_cur piv cr k ar tmp n)
    (hl_get : (ar[cr + 3 + k]?.getD 0#32).toNat = l)
    (hl : l = piv ∨ l ∈ resTmpLits tmp n ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) :
    ResPrefixCover F_cur piv cr (k + 1) ar tmp n :=
  resPrefixCover_step hcov (fun _ h => h) (hl_get ▸ hl)

private theorem res_bin_cover_of_lit {F_cur : List (List Nat)} {piv ot n : Nat}
    {tmp : List (BitVec 32)}
    (h : ot ∈ resTmpLits tmp n ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [ot ^^^ 1])) :
    ResCover F_cur piv [piv, ot] tmp n := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx2
  · exact Or.inl rfl
  · rw [List.mem_singleton.mp hx2]; exact Or.inr h

private theorem res_push_prefix_step {F_cur : List (List Nat)} {mv cv piv cr k : Nat}
    {ar tmp tmp' : List (BitVec 32)} {lm lm' : List (BitVec 8)} {rl l : BitVec 32}
    (hmx : mv < 2 * 2 ^ 28) (hcv : cv ≤ mv)
    (hst : ResBufState mv cv rl.toNat lm tmp) (hl : l.toNat < 2 * cv)
    (hmk0 : lm[l.toNat]?.getD 0#8 = 0#8) (hmk1 : lm[l.toNat ^^^ 1]?.getD 0#8 = 0#8)
    (hlm' : lm' = lm.set l.toNat 1#8) (htmp' : tmp' = tmp.set rl.toNat l)
    (hl_get : (ar[cr + 3 + k]?.getD 0#32).toNat = l.toNat)
    (hcov : ResPrefixCover F_cur piv cr k ar tmp rl.toNat) :
    ResBufState mv cv (rl + 1#32).toNat lm' tmp' ∧
    (∀ x ∈ resTmpLits tmp rl.toNat, x ∈ resTmpLits tmp' (rl + 1#32).toNat) ∧
    ResPrefixCover F_cur piv cr (k + 1) ar tmp' (rl + 1#32).toNat := by
  have hr_lt := resBufState_lt_cv hst hcv hl hmk0 hmk1
  have hr1_n : (rl + 1#32).toNat = rl.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hpush := resBufState_push hst hcv hl hmk0 hmk1
  have hsub : ∀ x ∈ resTmpLits tmp rl.toNat, x ∈ resTmpLits tmp' (rl + 1#32).toNat :=
    fun x hx => by rw [hr1_n, htmp', hpush.2, List.mem_append]; exact Or.inl hx
  refine ⟨by rw [hr1_n, hlm', htmp']; exact hpush.1, hsub, resPrefixCover_step hcov hsub ?_⟩
  rw [hl_get, hr1_n, htmp', hpush.2]
  exact Or.inr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))

/-- Helper WP proof for the `lit_mark` cleanup loop and final store/return of
`kissat_generate_resolvent_pair`. -/
private theorem res_lm_zero {lm : List (BitVec 8)} {i : Nat} (hi : i < lm.length)
    (hz : BitVec.setWidth 32 lm[i] = 0#32) : lm[i]?.getD 0#8 = 0#8 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact res_u8_eq_zero_of_zext32 hz

private theorem res_lm_mem {mv cv rl i : Nat} {lm : List (BitVec 8)} {tmp : List (BitVec 32)}
    (hst : ResBufState mv cv rl lm tmp) (hcv : cv ≤ mv) (hi_lt : i < 2 * cv)
    (hi_lm : i < lm.length) (hnz : ¬BitVec.setWidth 32 lm[i] = 0#32) :
    i ∈ resTmpLits tmp rl :=
  (hst.lm_iff i (by omega)).mp (by
    rw [List.getElem?_eq_getElem hi_lm, Option.getD_some]; exact res_u8_ne_zero_of_zext32 hnz)

private theorem res_cleanup_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vals : List (BitVec 8)) (ar : List (BitVec 32)) (R : Mem 64 → Prop)
    (rlen : BitVec 32) (taut : Bool) (lmC : List (BitVec 8)) (tmpC : List (BitVec 32))
    (mC : Mem 64)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hst : ResBufState h.max_vars.toNat h.cur_vars.toNat rlen.toNat lmC tmpC)
    (hent : taut = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (resTmpLits tmpC rlen.toNat)))
    (hmC : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lmC ⋆
      array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.arena ar ⋆ R) mC)
    (hQ : ∀ (ok : Bool) (tl' : BitVec 64) (lm' : List (BitVec 8)) (tmp' : List (BitVec 32))
      (m' : Mem 64),
      tl'.toNat ≤ h.cur_vars.toNat →
      lm'.length = 2 * h.max_vars.toNat →
      LitMarksClear h.max_vars.toNat lm' →
      tmp'.length = h.max_vars.toNat →
      (ok = true →
        (∀ k < tl'.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        ((tmp'.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((tmp'.take tl'.toNat).map BitVec.toNat))) →
      (Eq ((h.set_tmp_len tl').At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.tmp_lits tmp' ⋆
        array (t := i32) h.arena ar ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 .bool (by decide),
                  args := (Arg.var p.fst, Arg.var rlen, PUnit.unit) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, PUnit.unit) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_2.fst, Arg.imm 4, PUnit.unit) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h.tmp_lits, Arg.var p_3.fst, PUnit.unit) }
                        fun p_4 =>
                        Expr.load i32 (Arg.var p_4.fst) fun ld =>
                          Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var ld, PUnit.unit) }
                            fun p_5 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h.lit_mark, Arg.var p_5.fst, PUnit.unit) }
                              fun p_6 =>
                              Expr.let_
                                { sig := [i32], code := OpCode.trunc 32 8,
                                  args := (Arg.imm 0, PUnit.unit) }
                                fun p_7 =>
                                Expr.store (Arg.var p_7.fst) (Arg.var p_6.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                                    fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var rlen, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 192, PUnit.unit) }
                      fun p_1 =>
                      Expr.store (Arg.var p.fst) (Arg.var p_1.fst)
                        (Expr.let_
                          { sig := [.bool], code := OpCode.not .bool,
                            args := (Arg.var taut, PUnit.unit) }
                          fun p_2 => Expr.ret (Arg.var p_2.fst, PUnit.unit))))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit)) mC := by
  let LpSt := BitVec 32 × List (BitVec 8)
  let LpInv : LpSt → Mem 64 → Prop := fun (k, lmK) mK =>
    k.toNat ≤ rlen.toNat ∧ lmK.length = 2 * h.max_vars.toNat ∧
    (∀ x < 2 * h.max_vars.toNat, lmK[x]?.getD 0#8 ≠ 0#8 →
      x ∈ (resTmpLits tmpC rlen.toNat).drop k.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lmK ⋆
      array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.arena ar ⋆ R) mK
  refine wp_while_state1 (t := i32) (α := LpSt) (fun s => s.1)
    (fun s => rlen.toNat - s.1.toNat) LpInv ?_ ?_
  · intro _ hL
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL (0#32, lmC) mC
          ⟨by simp, hst.lm_len, fun x hx hnz => by
            simpa using (hst.lm_iff x hx).mp hnz, hmC⟩
  · rintro _ ⟨k, lmK⟩ mK ⟨hk_le, hlmK, hremK, hmK⟩ hL
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < rlen.toNat := by assumption
          have hk_tmp : k.toNat < tmpC.length := by rw [hst.tmp_len]; have := hst.n_le; omega
          have hlk_lt : tmpC[k.toNat].toNat < 2 * h.cur_vars.toNat := by
            have h0 := hst.lits_lt k.toNat hk_lt
            rwa [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at h0
          have hlk_lm : tmpC[k.toNat].toNat < lmK.length := by omega
          have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; have := hst.n_le; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m1 lm1 hlm1 _ hm1
              have hlen_rl : (resTmpLits tmpC rlen.toNat).length = rlen.toNat := by
                unfold resTmpLits; rw [List.length_map, List.length_take, hst.tmp_len]
                have := hst.n_le; omega
              have hget_rl : (resTmpLits tmpC rlen.toNat)[k.toNat]'(by omega) =
                  tmpC[k.toNat].toNat := by
                unfold resTmpLits; rw [List.getElem_map, List.getElem_take]
              refine hL (k + 1#32, lm1) m1 (by dsimp only; rw [hk1_n]; omega)
                ⟨by rw [hk1_n]; omega, by rw [hlm1, List.length_set]; exact hlmK, ?_,
                 by simpa only [sep_assoc] using hm1⟩
              rw [hlm1, hk1_n]
              exact litMark_clear_step hlmK (by rw [hlen_rl]; exact hk_lt) hget_rl hremK
      · ftactic =>
          rename_i m1 hm1
          have hk_eq : k.toNat = rlen.toNat := by omega
          have hclr : LitMarksClear h.max_vars.toNat lmK := fun x hx =>
            Classical.byContradiction fun hnz => by
              have hmem := hremK x hx hnz
              have hlen_rl : (resTmpLits tmpC rlen.toNat).length = rlen.toNat := by
                unfold resTmpLits; rw [List.length_map, List.length_take, hst.tmp_len]
                have := hst.n_le; omega
              rw [hk_eq, List.drop_of_length_le (by rw [hlen_rl]; exact Nat.le_refl _)] at hmem
              exact List.not_mem_nil hmem
          have htl_n : (BitVec.setWidth 64 rlen).toNat = rlen.toNat :=
            Dense.bv32_setWidth64_toNat rlen
          refine hQ (!taut) (BitVec.setWidth 64 rlen) lmK tmpC m1
            (by rw [htl_n]; exact hst.n_le) hlmK hclr hst.tmp_len ?_
            (by simpa only [sep_assoc] using hm1)
          intro hok
          have htf : taut = false := by cases taut <;> simp_all
          rw [htl_n]
          exact ⟨hst.lits_lt, hst.vars_nodup, hent htf⟩

/-- Canonical FrameCalc WP soundness proof for `kissat_generate_resolvent_pair`. -/
public theorem kissat_generate_resolvent_pair_wp (Γ : Env) :
    ∀ a m Q X, generateResolventPairSpec a m Q X →
      Func.wp Γ kissat_generate_resolvent_pair_body a m Q X := by
  rintro ⟨hp, v, pc, nc, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vals, lm, tmp, ar, R, hok, ha, hvs, hlm0, hv_lt, hpc, hnc, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  unfold dimacsBound at hmx hac
  have hcv := hok.cur_vars_le; have hal := hok.arena_len_le
  have hva_len := hok.vals_len; have hlm_len := hok.lm_len
  have htmp_len := hok.tmp_len; have har_len := hok.ar_len
  have ⟨hpl_n, hnl_n⟩ := elim_bv32_shl1_bv_eq v (by unfold dimacsBound; omega)
  let C1 := resEntryClause ar (2 * v.toNat) pc
  let C2 := resEntryClause ar (2 * v.toNat + 1) nc
  have hC1_ent := resEntryClause_entails ha hpc
  have hC2_ent := resEntryClause_entails ha hnc
  let Heap : List (BitVec 8) → List (BitVec 32) → Mem 64 → Prop := fun lmC tmpC mC =>
    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lmC ⋆
      array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.arena ar ⋆ R) mC
  let J1St := BitVec 32 × Bool × List (BitVec 8) × List (BitVec 32)
  let J1Inv : J1St → Mem 64 → Prop := fun (rlen, taut, lm1, tmp1) m1 =>
    ResBufState h.max_vars.toNat h.cur_vars.toNat rlen.toNat lm1 tmp1 ∧
    (taut = false → ResCover F_cur (2 * v.toNat) C1 tmp1 rlen.toNat) ∧ Heap lm1 tmp1 m1
  let J2St := BitVec 32 × Bool × List (BitVec 8) × List (BitVec 32)
  let J2Inv : J2St → Mem 64 → Prop := fun (rlen, taut, lm2, tmp2) m2 =>
    ResBufState h.max_vars.toNat h.cur_vars.toNat rlen.toNat lm2 tmp2 ∧
    (taut = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (resTmpLits tmp2 rlen.toNat))) ∧
    Heap lm2 tmp2 m2
  unfold Func.wp kissat_generate_resolvent_pair_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (α := J1St) (fun s => (s.1, s.2.1, ())) J1Inv ?_ ?_
      · rintro _ ⟨rlen1, taut1, lm1, tmp1⟩ m1 ⟨hst1, hcov1, hm1⟩
        rw [Blocks.get_here]; dsimp only; dsimp only [Heap] at hm1
        refine wp_join_state (α := J2St) (fun s => (s.1, s.2.1, ())) J2Inv ?_ ?_
        · rintro _ ⟨rlen2, taut2, lm2, tmp2⟩ m2 ⟨hst2, hent2, hm2⟩
          rw [Blocks.get_here]; dsimp only; dsimp only [Heap] at hm2
          exact res_cleanup_wp Γ Q X F_cur h hp vals ar R rlen2 taut2 lm2 tmp2 m2
            hmx hcv hst2 hent2 hm2 hQ
        · intro _ hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hJ2 (rlen1, taut1, lm1, tmp1) m1
                  ⟨hst1, fun hf => by cases taut1 <;> simp_all, hm1⟩
            · ftactic =>
                have ht1_f : taut1 = false := by cases taut1 <;> simp_all
                subst ht1_f
                refine wp_join_state (α := J2St) (fun s => (s.1, s.2.1, ())) J2Inv ?_ ?_
                · rintro _ st m' hinv
                  rw [Blocks.get_here]; dsimp only; rw [wp_jump]; exact hJ2 st m' hinv
                · intro _ hJnc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hnc_bin : (nc &&& 0x80000000#32) ≠ 0#32 := fun heq =>
                          (by assumption : ¬(nc &&& 2147483648) = 0) (by simpa using heq)
                        obtain ⟨hC2_eq, hl_lt, hl_va, hl_lm, hln_n, hln_lm⟩ :=
                          res_bin_entry_bounds hcv hva_len hst1.lm_len hnc hnc_bin
                        refine wp_join_state (α := J2St) (fun s => (s.1, s.2.1, ())) J2Inv ?_ ?_
                        · rintro _ st m' hinv
                          rw [Blocks.get_here]; dsimp only; rw [wp_jump]; exact hJnc st m' hinv
                        · intro _ hJb
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hJb (rlen1, true, lm1, tmp1) m1
                                  ⟨hst1, fun hf => absurd hf (by decide), hm1⟩
                            · ftactic =>
                                exact hJb (rlen1, true, lm1, tmp1) m1
                                  ⟨hst1, fun hf => absurd hf (by decide), hm1⟩
                            · ftactic =>
                                have hmk1 : lm1[(nc &&& 0x7FFFFFFF#32).toNat ^^^ 1]?.getD 0#8 =
                                    0#8 := hln_n ▸ res_lm_zero hln_lm (by assumption)
                                let JbSt := BitVec 32 × List (BitVec 8) × List (BitVec 32)
                                refine wp_join_state1 (t := i32) (α := JbSt) (fun s => s.1)
                                  (fun s m' => J2Inv (s.1, false, s.2.1, s.2.2) m') ?_ ?_
                                · rintro _ ⟨rl, lmb, tmpb⟩ mb hinv
                                  rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                                  exact hJb (rl, false, lmb, tmpb) mb hinv
                                · intro _ hJe
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hmk0 := res_lm_zero hl_lm
                                          (by simp only [bv32_and_7fffffff_toNat]; assumption)
                                        have hr_lt := resBufState_lt_cv hst1 hcv hl_lt hmk0 hmk1
                                        have hr_tmp : rlen1.toNat < tmp1.length := by
                                          rw [hst1.tmp_len]; omega
                                        have hr1_n : (rlen1 + 1#32).toNat = rlen1.toNat + 1 := by
                                          rw [BitVec.toNat_add]; simp; omega
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i lm2 hlm2 _ _ m2 tmp2 htmp2 _ hm2
                                            have hpush := resBufState_push hst1 hcv hl_lt hmk0 hmk1
                                            have hsub : ∀ x ∈ resTmpLits tmp1 rlen1.toNat,
                                                x ∈ resTmpLits tmp2 (rlen1 + 1#32).toNat :=
                                              fun x hx => by
                                                rw [hr1_n, htmp2, hpush.2, List.mem_append]
                                                exact Or.inl hx
                                            refine hJe (rlen1 + 1#32, lm2, tmp2) m2
                                              ⟨by rw [hr1_n, hlm2, htmp2, ← bv32_and_7fffffff_toNat]
                                                  exact hpush.1,
                                               fun _ => bve_resolve_sound hC1_ent hC2_ent
                                                 (resCover_mono (hcov1 rfl) hsub)
                                                 (hC2_eq ▸ res_bin_cover_of_lit (Or.inl (by
                                                   rw [hr1_n, htmp2, hpush.2]
                                                   exact List.mem_append.mpr
                                                     (Or.inr (List.mem_singleton.mpr rfl))))),
                                               by simpa only [Heap, sep_assoc] using hm2⟩
                                    · ftactic =>
                                        have hmem : (nc &&& 0x7FFFFFFF#32).toNat ∈
                                            resTmpLits tmp1 rlen1.toNat :=
                                          (hst1.lm_iff _ (by omega)).mp (by
                                            rw [List.getElem?_eq_getElem hl_lm, Option.getD_some]
                                            exact res_u8_ne_zero_of_zext32
                                              (by simp only [bv32_and_7fffffff_toNat]; assumption))
                                        exact hJe (rlen1, lm1, tmp1) m1 ⟨hst1, fun _ =>
                                          bve_resolve_sound hC1_ent hC2_ent (hcov1 rfl)
                                            (hC2_eq ▸ res_bin_cover_of_lit (Or.inl hmem)), hm1⟩
                                    · ftactic =>
                                        have hfals := res_vals_false_entails hvs hl_lt hl_va
                                          (by simp only [bv32_and_7fffffff_toNat]; assumption)
                                          (by simp only [bv32_and_7fffffff_toNat]; assumption)
                                        exact hJe (rlen1, lm1, tmp1) m1 ⟨hst1, fun _ =>
                                          bve_resolve_sound hC1_ent hC2_ent (hcov1 rfl)
                                            (hC2_eq ▸ res_bin_cover_of_lit (Or.inr hfals)), hm1⟩
                    · ftactic =>
                        have hnc_nb : (nc &&& 0x80000000#32) = 0#32 := by
                          simpa using (by assumption : (nc &&& 2147483648) = 0)
                        obtain ⟨hC2_eq, hnc1, hnc2, hcr2_lt, hbd⟩ :=
                          res_large_entry_bounds (by omega) ha hnc hnc_nb
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            let BrkSt := BitVec 32 × Bool × BitVec 32 ×
                              List (BitVec 8) × List (BitVec 32)
                            let LpSt := BitVec 32 × BitVec 32 × List (BitVec 8) × List (BitVec 32)
                            let LpInv : LpSt → Mem 64 → Prop := fun (rlL, iL, lmL, tmpL) mL =>
                              iL.toNat ≤ (ar[nc.toNat + 2]).toNat ∧
                              ResBufState h.max_vars.toNat h.cur_vars.toNat rlL.toNat lmL tmpL ∧
                              (∀ x ∈ resTmpLits tmp1 rlen1.toNat, x ∈ resTmpLits tmpL rlL.toNat) ∧
                              ResPrefixCover F_cur (2 * v.toNat + 1) nc.toNat iL.toNat ar
                                tmpL rlL.toNat ∧ Heap lmL tmpL mL
                            refine wp_while_break_state (β := BrkSt) (α := LpSt)
                              (fun s => (s.1, s.2.1, s.2.2.1, ()))
                              (fun s mB => J2Inv (s.1, s.2.1, s.2.2.2.1, s.2.2.2.2) mB)
                              (fun s => (s.1, s.2.1, ()))
                              (fun s => (ar[nc.toNat + 2]).toNat - s.2.1.toNat) LpInv ?_ ?_ ?_
                            · rintro _ ⟨rlB, tB, _iB, lmB, tmpB⟩ mB hinvB
                              rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                              exact hJnc (rlB, tB, lmB, tmpB) mB hinvB
                            · rintro _ _ ⟨rlL, iL, lmL, tmpL⟩ mL hB hL
                                ⟨hi_le, hstL, hsubL, hcovL, hmL⟩
                              dsimp only [Heap] at hmL; rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hi_lt : iL.toNat < (ar[nc.toNat + 2]).toNat := by
                                      assumption
                                    obtain ⟨hcr3i, hi1_n, hl_lt, hl_va, hl_lm, hln_n, hln_lm,
                                      hl_get⟩ := res_large_iter_bounds hcv hva_len hstL.lm_len
                                        ha hnc1 hnc2 hcr2_lt hbd hi_lt
                                    let SSt := BitVec 32 × Bool × List (BitVec 8) × List (BitVec 32)
                                    let SInv : SSt → Mem 64 → Prop :=
                                      fun (rlJ, _tJ, lmJ, tmpJ) mJ =>
                                        ResBufState h.max_vars.toNat h.cur_vars.toNat rlJ.toNat
                                          lmJ tmpJ ∧
                                        (∀ x ∈ resTmpLits tmp1 rlen1.toNat,
                                          x ∈ resTmpLits tmpJ rlJ.toNat) ∧
                                        ResPrefixCover F_cur (2 * v.toNat + 1) nc.toNat
                                          (iL.toNat + 1) ar tmpJ rlJ.toNat ∧ Heap lmJ tmpJ mJ
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_state (α := SSt) (fun s => (s.1, s.2.1, ()))
                                          SInv ?_ ?_
                                        · rintro _ ⟨rlJ, _tJ, lmJ, tmpJ⟩ mJ
                                            ⟨hstJ, hsubJ, hcovJ, hmJ⟩
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact hL (rlJ, iL + 1#32, lmJ, tmpJ) mJ
                                                (by dsimp only; rw [hi1_n]; omega)
                                                ⟨by rw [hi1_n]; omega, hstJ, hsubJ,
                                                 by rw [hi1_n]; exact hcovJ, hmJ⟩
                                        · intro _ hJ
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hB (rlL, true, iL, lmL, tmpL) mL
                                                  ⟨hstL, (fun hf => by cases hf), hmL⟩
                                            · ftactic =>
                                                exact hB (rlL, true, iL, lmL, tmpL) mL
                                                  ⟨hstL, (fun hf => by cases hf), hmL⟩
                                            · ftactic =>
                                                have hmk1 : lmL[(ar[nc.toNat + iL.toNat + 3]).toNat
                                                    ^^^ 1]?.getD 0#8 = 0#8 :=
                                                  hln_n ▸ res_lm_zero hln_lm (by assumption)
                                                let JbSt := BitVec 32 × List (BitVec 8) ×
                                                  List (BitVec 32)
                                                refine wp_join_state1 (t := i32) (α := JbSt)
                                                  (fun s => s.1)
                                                  (fun s m' => SInv (s.1, false, s.2.1, s.2.2) m')
                                                  ?_ ?_
                                                · rintro _ ⟨rl, lmb, tmpb⟩ mb hinv
                                                  rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                                                  exact hJ (rl, false, lmb, tmpb) mb hinv
                                                · intro _ hJe
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have hmk0 := res_lm_zero hl_lm
                                                          (by assumption)
                                                        have hr_lt := resBufState_lt_cv hstL hcv
                                                          hl_lt hmk0 hmk1
                                                        have hr_tmp : rlL.toNat < tmpL.length := by
                                                          rw [hstL.tmp_len]; omega
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rename_i lm2 hlm2 _ _ m2 tmp2 htmp2 _
                                                              hm2
                                                            obtain ⟨hst2, hsub2, hcov2⟩ :=
                                                              res_push_prefix_step hmx hcv hstL
                                                                hl_lt hmk0 hmk1 hlm2 htmp2 hl_get
                                                                hcovL
                                                            exact hJe (rlL + 1#32, lm2, tmp2) m2
                                                              ⟨hst2, fun x hx =>
                                                                hsub2 x (hsubL x hx), hcov2,
                                                               by simpa only [Heap, sep_assoc] using
                                                                 hm2⟩
                                                    · ftactic =>
                                                        have hmem := res_lm_mem hstL hcv hl_lt hl_lm
                                                          (by assumption)
                                                        exact hJe (rlL, lmL, tmpL) mL
                                                          ⟨hstL, hsubL, res_prefix_step_same hcovL
                                                            hl_get (Or.inr (Or.inl hmem)), hmL⟩
                                                    · ftactic =>
                                                        have hfals := res_vals_false_entails hvs
                                                          hl_lt hl_va (by assumption)
                                                          (by assumption)
                                                        exact hJe (rlL, lmL, tmpL) mL
                                                          ⟨hstL, hsubL, res_prefix_step_same hcovL
                                                            hl_get (Or.inr (Or.inr hfals)), hmL⟩
                                            · ftactic =>
                                                have h1 : ar[nc.toNat + iL.toNat + 3] =
                                                    (v <<< 1#32) ||| 1#32 := by assumption
                                                exact hJ (rlL, false, lmL, tmpL) mL
                                                  ⟨hstL, hsubL, res_prefix_step_same hcovL hl_get
                                                    (Or.inl (by rw [h1, hnl_n])), hmL⟩
                                · ftactic =>
                                    have hi_eq : iL.toNat = (ar[nc.toNat + 2]).toNat := by omega
                                    exact hB (rlL, false, iL, lmL, tmpL) mL
                                      ⟨hstL, fun _ => bve_resolve_sound hC1_ent hC2_ent
                                        (resCover_mono (hcov1 rfl) hsubL)
                                        (by dsimp only [C2]; rw [hC2_eq]; exact
                                          resPrefixCover_done hcr2_lt hbd (hi_eq ▸ hcovL)), hmL⟩
                            · intro _ _ _ hL
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hL (rlen1, 0#32, lm1, tmp1) m1
                                    ⟨by simp, hst1, fun _ h => h, fun _ hj => by simp at hj, hm1⟩
      · intro _ hJ1
        have hst0 : ResBufState h.max_vars.toNat h.cur_vars.toNat (0#32).toNat lm tmp :=
          resBufState_init hlm_len htmp_len hlm0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hpc_bin : (pc &&& 0x80000000#32) ≠ 0#32 := fun heq =>
                (by assumption : ¬(pc &&& 2147483648) = 0) (by simpa using heq)
              obtain ⟨hC1_eq, hl_lt, hl_va, hl_lm, _, _⟩ :=
                res_bin_entry_bounds hcv hva_len hlm_len hpc hpc_bin
              refine wp_join_state (α := J1St) (fun s => (s.1, s.2.1, ())) J1Inv ?_ ?_
              · rintro _ st m' hinv
                rw [Blocks.get_here]; dsimp only; rw [wp_jump]; exact hJ1 st m' hinv
              · intro _ hJb
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJb (0#32, true, lm, tmp) m ⟨hst0, (fun hf => by cases hf), hm⟩
                  · ftactic =>
                      let JbSt := BitVec 32 × List (BitVec 8) × List (BitVec 32)
                      refine wp_join_state1 (t := i32) (α := JbSt) (fun s => s.1)
                        (fun s m' => J1Inv (s.1, false, s.2.1, s.2.2) m') ?_ ?_
                      · rintro _ ⟨rl, lmb, tmpb⟩ mb hinv
                        rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                        exact hJb (rl, false, lmb, tmpb) mb hinv
                      · intro _ hJe
                        have hmk0 := hlm0 (pc &&& 0x7FFFFFFF#32).toNat (by omega)
                        have hmk1 := hlm0 ((pc &&& 0x7FFFFFFF#32).toNat ^^^ 1)
                          (elim_nat_xor1_lt_two_mul (by omega))
                        have hr_tmp : (0#32 : BitVec 32).toNat < tmp.length := by simp; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i lm1 hlm1 _ _ m1 tmp1 htmp1 _ hm1
                              have hpush := resBufState_push hst0 hcv hl_lt hmk0 hmk1
                              have hpush2 : resTmpLits (tmp.set 0 (pc &&& 0x7FFFFFFF#32)) 1 =
                                  resTmpLits tmp 0 ++ [(pc &&& 0x7FFFFFFF#32).toNat] := hpush.2
                              refine hJe (1#32, lm1, tmp1) m1
                                ⟨by rw [hlm1, htmp1, ← bv32_and_7fffffff_toNat]
                                    simpa using hpush.1, fun _ => by
                                   dsimp only [C1]; rw [hC1_eq]
                                   refine res_bin_cover_of_lit (Or.inl ?_)
                                   rw [htmp1, show (1#32 : BitVec 32).toNat = 1 from rfl, hpush2]
                                   exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),
                                 by simpa only [Heap, sep_assoc] using hm1⟩
                          · ftactic =>
                              have hfals := res_vals_false_entails hvs hl_lt hl_va
                                (by simp only [bv32_and_7fffffff_toNat]; assumption)
                                (by simp only [bv32_and_7fffffff_toNat]; assumption)
                              exact hJe (0#32, lm, tmp) m ⟨hst0, fun _ => by
                                dsimp only [C1]; rw [hC1_eq]
                                exact res_bin_cover_of_lit (Or.inr hfals), hm⟩
          · ftactic =>
              have hpc_nb : (pc &&& 0x80000000#32) = 0#32 := by
                simpa using (by assumption : (pc &&& 2147483648) = 0)
              obtain ⟨hC1_eq, hpc1, hpc2, hcr2_lt, hbd⟩ :=
                res_large_entry_bounds (by omega) ha hpc hpc_nb
              sym =>
                fsteps_nogrp
                ftactic =>
                  let BrkSt := BitVec 32 × Bool × BitVec 32 × List (BitVec 8) × List (BitVec 32)
                  let LpSt := BitVec 32 × BitVec 32 × List (BitVec 8) × List (BitVec 32)
                  let LpInv : LpSt → Mem 64 → Prop := fun (rlL, iL, lmL, tmpL) mL =>
                    iL.toNat ≤ (ar[pc.toNat + 2]).toNat ∧
                    ResBufState h.max_vars.toNat h.cur_vars.toNat rlL.toNat lmL tmpL ∧
                    ResPrefixCover F_cur (2 * v.toNat) pc.toNat iL.toNat ar tmpL rlL.toNat ∧
                    Heap lmL tmpL mL
                  refine wp_while_break_state (β := BrkSt) (α := LpSt)
                    (fun s => (s.1, s.2.1, s.2.2.1, ()))
                    (fun s mB => J1Inv (s.1, s.2.1, s.2.2.2.1, s.2.2.2.2) mB)
                    (fun s => (s.1, s.2.1, ()))
                    (fun s => (ar[pc.toNat + 2]).toNat - s.2.1.toNat) LpInv ?_ ?_ ?_
                  · rintro _ ⟨rlB, tB, _iB, lmB, tmpB⟩ mB hinvB
                    rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                    exact hJ1 (rlB, tB, lmB, tmpB) mB hinvB
                  · rintro _ _ ⟨rlL, iL, lmL, tmpL⟩ mL hB hL ⟨hi_le, hstL, hcovL, hmL⟩
                    dsimp only [Heap] at hmL; rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hi_lt : iL.toNat < (ar[pc.toNat + 2]).toNat := by assumption
                          obtain ⟨hcr3i, hi1_n, hl_lt, hl_va, hl_lm, hln_n, hln_lm, hl_get⟩ :=
                            res_large_iter_bounds hcv hva_len hstL.lm_len ha hpc1 hpc2
                              hcr2_lt hbd hi_lt
                          let SSt := BitVec 32 × Bool × List (BitVec 8) × List (BitVec 32)
                          let SInv : SSt → Mem 64 → Prop := fun (rlJ, _tJ, lmJ, tmpJ) mJ =>
                            ResBufState h.max_vars.toNat h.cur_vars.toNat rlJ.toNat lmJ tmpJ ∧
                            ResPrefixCover F_cur (2 * v.toNat) pc.toNat (iL.toNat + 1) ar
                              tmpJ rlJ.toNat ∧ Heap lmJ tmpJ mJ
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state (α := SSt) (fun s => (s.1, s.2.1, ())) SInv ?_ ?_
                              · rintro _ ⟨rlJ, _tJ, lmJ, tmpJ⟩ mJ ⟨hstJ, hcovJ, hmJ⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hL (rlJ, iL + 1#32, lmJ, tmpJ) mJ
                                      (by dsimp only; rw [hi1_n]; omega)
                                      ⟨by rw [hi1_n]; omega, hstJ, by rw [hi1_n]; exact hcovJ, hmJ⟩
                              · intro _ hJ
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hB (rlL, true, iL, lmL, tmpL) mL
                                        ⟨hstL, (fun hf => by cases hf), hmL⟩
                                  · ftactic =>
                                      exact hB (rlL, true, iL, lmL, tmpL) mL
                                        ⟨hstL, (fun hf => by cases hf), hmL⟩
                                  · ftactic =>
                                      have hmk1 : lmL[(ar[pc.toNat + iL.toNat + 3]).toNat ^^^
                                          1]?.getD 0#8 = 0#8 :=
                                        hln_n ▸ res_lm_zero hln_lm (by assumption)
                                      let JbSt := BitVec 32 × List (BitVec 8) × List (BitVec 32)
                                      refine wp_join_state1 (t := i32) (α := JbSt) (fun s => s.1)
                                        (fun s m' => SInv (s.1, false, s.2.1, s.2.2) m') ?_ ?_
                                      · rintro _ ⟨rl, lmb, tmpb⟩ mb hinv
                                        rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                                        exact hJ (rl, false, lmb, tmpb) mb hinv
                                      · intro _ hJe
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hmk0 := res_lm_zero hl_lm (by assumption)
                                              have hr_lt := resBufState_lt_cv hstL hcv hl_lt
                                                hmk0 hmk1
                                              have hr_tmp : rlL.toNat < tmpL.length := by
                                                rw [hstL.tmp_len]; omega
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  rename_i lm2 hlm2 _ _ m2 tmp2 htmp2 _ hm2
                                                  obtain ⟨hst2, _, hcov2⟩ :=
                                                    res_push_prefix_step hmx hcv hstL hl_lt hmk0
                                                      hmk1 hlm2 htmp2 hl_get hcovL
                                                  exact hJe (rlL + 1#32, lm2, tmp2) m2
                                                    ⟨hst2, hcov2,
                                                     by simpa only [Heap, sep_assoc] using hm2⟩
                                          · ftactic =>
                                              have hmem := res_lm_mem hstL hcv hl_lt hl_lm
                                                (by assumption)
                                              exact hJe (rlL, lmL, tmpL) mL
                                                ⟨hstL, res_prefix_step_same hcovL hl_get
                                                  (Or.inr (Or.inl hmem)), hmL⟩
                                          · ftactic =>
                                              have hfals := res_vals_false_entails hvs hl_lt hl_va
                                                (by assumption) (by assumption)
                                              exact hJe (rlL, lmL, tmpL) mL
                                                ⟨hstL, res_prefix_step_same hcovL hl_get
                                                  (Or.inr (Or.inr hfals)), hmL⟩
                                  · ftactic =>
                                      have h1 : ar[pc.toNat + iL.toNat + 3] = v <<< 1#32 := by
                                        assumption
                                      exact hJ (rlL, false, lmL, tmpL) mL
                                        ⟨hstL, res_prefix_step_same hcovL hl_get
                                          (Or.inl (by rw [h1, hpl_n])), hmL⟩
                      · ftactic =>
                          have hi_eq : iL.toNat = (ar[pc.toNat + 2]).toNat := by omega
                          exact hB (rlL, false, iL, lmL, tmpL) mL ⟨hstL, fun _ => by
                            dsimp only [C1]; rw [hC1_eq]
                            exact resPrefixCover_done hcr2_lt hbd (hi_eq ▸ hcovL), hmL⟩
                  · intro _ _ _ hL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL (0#32, 0#32, lm, tmp) m
                          ⟨by simp, hst0, fun _ hj => by simp at hj, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
