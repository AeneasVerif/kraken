/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_record_inconsistent_cid
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_record_inconsistent_cid`

Proves `Func.wp Γ kitten_record_inconsistent_cid_body` against `kittenRecordInconsistentCidSpec`
under canonical `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure Unsat, Reason, BFS-Push, and Empty-Clause Helpers -/

private theorem kric_confl_unsat {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {confl : BitVec 32} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hlvl0 : ks.lvl = 0#32) (hconfl_lt : confl.toNat < ks.nc.toNat)
    (hfals : ∀ l ∈ kittenClauseLits ks confl.toNat, ks.vals[l]? = some 2#8) :
    ∀ β, ¬ P β := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwf := hcl.cl_wf confl.toNat hconfl_lt
  refine kittenSemEntails_unsat_of_falsified hwf.2.2.1 fun l hl => ?_
  have hl_lt := hwf.2.1 l hl
  have hlv : ks.vals[l]? = some 2#8 := hfals l hl
  have hnz : ks.vals[l]?.getD 0#8 ≠ 0#8 := by simp [hlv]
  obtain ⟨j, hj_lt, hj_var⟩ := (hinv.assign.vals_nz_iff_trl l hl_lt).mp hnz
  have hj_le := hinv.assign.trl_lvl_le (l / 2) (by omega)
  rw [hlvl0] at hj_le
  have hj_lvl0 : ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
    rw [hj_var]; apply BitVec.eq_of_toNat_eq; simp at hj_le ⊢; omega
  obtain ⟨ht1, _, hent⟩ := hinv.assign.lvl0_ok j hj_lt hj_lvl0
  let t := (ks.trl[j]?.getD 0#32).toNat
  have hne : l ≠ t := by intro h; rw [h, ht1] at hlv; cases hlv
  have ht_eq : t = l ^^^ 1 := by
    rcases k1_nat_xor1_cases l with ⟨hl0, hx⟩ | ⟨hl1, hx⟩ <;> omega
  rwa [← ht_eq]

private theorem kric_rsn_bound {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {v : Nat} (hv : v < ks.nv.toNat) :
    ks.rsn[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (ks.rsn[v]?.getD 0xFFFFFFFF#32).toNat < ks.nc.toNat := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hr_len : v < ks.rsn.length := by rw [hsh.rsn_len]; omega
  by_cases hz : ks.vals[2 * v]?.getD 0#8 = 0#8
  · left
    have h0 := (hinv.assign.unass_lvl_zero v hv hz).2
    rw [List.getElem?_eq_getElem hr_len, Option.getD_some] at h0 ⊢
    exact h0
  · obtain ⟨i, hi_lt, hiv⟩ := (hinv.assign.vals_nz_iff_trl (2 * v) (by omega)).mp hz
    have hi_r := hinv.reasons i hi_lt
    have hv_eq : (ks.trl[i]?.getD 0#32).toNat / 2 = v := by omega
    dsimp only at hi_r
    rw [hv_eq] at hi_r
    rcases hi_r with hneg | ⟨hlt, _⟩
    · exact Or.inl hneg
    · exact Or.inr hlt

private theorem kric_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => exact Nat.zero_le 0
    | cons x _ => exfalso; exact Nat.not_lt_zero x (hlt x List.mem_cons_self)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hnd' : (xs.erase m).Nodup := hnd.erase m
      have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx => by
        have hne : x ≠ m := fun heq => by
          subst heq
          have hmem : ∀ {k : Nat} {ys : List Nat}, ys.Nodup → k ∉ ys.erase k := by
            intro k ys hny; induction ys with
            | nil => simp
            | cons y tl ihy =>
              rw [List.nodup_cons] at hny; rw [List.erase_cons]; split
              · next he => have : y = k := beq_iff_eq.mp he; subst this; exact hny.1
              · next hne =>
                rw [List.mem_cons]; rintro (rfl | hm')
                · simp at hne
                · exact ihy hny.2 hm'
          exact hmem hnd hx
        have hxm := hlt x (List.mem_of_mem_erase hx)
        omega
      have hlen := ih hnd' hlt'
      have hle : xs.length ≤ (xs.erase m).length + 1 := by
        rw [List.length_erase_of_mem hm]; cases xs <;> simp_all <;> omega
      omega
    · exact Nat.le_trans (ih hnd fun x hx => by
        have h1 := hlt x hx; have hne : x ≠ m := fun heq => hm (heq ▸ hx); omega) (Nat.le_succ m)

private theorem kric_ana_push_preserves {nv effV : Nat} {v_bv nana : BitVec 32}
    {fls ana : List (BitVec 32)}
    (hnv : nv ≤ effV) (heff : effV ≤ 8192)
    (hfl_len : fls.length = effV) (hana_len : ana.length = effV)
    (hv_lt : v_bv.toNat < nv) (hfl0 : (fls[v_bv.toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hna_le : nana.toNat ≤ effV)
    (hseen : ∀ w < nv, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < nana.toNat, (ana[i]?.getD 0#32).toNat = w)
    (hana_lt : ∀ i < nana.toNat, (ana[i]?.getD 0#32).toNat < nv)
    (hnd : ((ana.take nana.toNat).map BitVec.toNat).Nodup) :
    let fls' := fls.set v_bv.toNat (fls[v_bv.toNat]?.getD 0#32 ||| 2#32)
    let ana' := ana.set nana.toNat v_bv
    nana.toNat < effV ∧ (nana + 1#32).toNat = nana.toNat + 1 ∧ (nana + 1#32).toNat ≤ effV ∧
    fls'.length = effV ∧ ana'.length = effV ∧
    (∀ w < nv, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < (nana + 1#32).toNat, (ana'[i]?.getD 0#32).toNat = w) ∧
    (∀ i < (nana + 1#32).toNat, (ana'[i]?.getD 0#32).toNat < nv) ∧
    ((ana'.take (nana + 1#32).toNat).map BitVec.toNat).Nodup ∧
    (∀ w, nv ≤ w → w < effV → fls'[w]? = fls[w]?) := by
  intro fls' ana'
  have hnot_mem : v_bv.toNat ∉ (ana.take nana.toNat).map BitVec.toNat := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hxv⟩ := hmem
    obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hi_len
    have hi_na : i < nana.toNat := by omega
    have hget : (ana[i]?.getD 0#32).toNat = v_bv.toNat := by
      rw [List.getElem_take] at hxv
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hxv]
    have hnz := (hseen v_bv.toNat hv_lt).mpr ⟨i, hi_na, hget⟩
    exact hnz hfl0
  have hsub_len : (v_bv.toNat :: (ana.take nana.toNat).map BitVec.toNat).length ≤ nv := by
    refine kric_nodup_subset_length (List.nodup_cons.mpr ⟨hnot_mem, hnd⟩) fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · exact hv_lt
    · rw [List.mem_map] at hx_tl
      obtain ⟨y, hy, rfl⟩ := hx_tl
      obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_take] at hi_len
      have hi_na : i < nana.toNat := by omega
      have h1 := hana_lt i hi_na
      rw [List.getElem_take]
      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
  have hna_lt_nv : nana.toNat < nv := by
    simp only [List.length_cons, List.length_map, List.length_take, hana_len] at hsub_len
    have : Nat.min nana.toNat effV = nana.toNat := Nat.min_eq_left hna_le
    omega
  have hna_lt_eff : nana.toNat < effV := Nat.lt_of_lt_of_le hna_lt_nv hnv
  have hna1 : (nana + 1#32).toNat = nana.toNat + 1 := by
    have : nana.toNat < 8192 := by omega
    bv_omega
  have hfls_v : (fls'[v_bv.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
    have hv_l : v_bv.toNat < fls.length := by omega
    simp only [fls', List.getElem?_set_self hv_l, Option.getD_some]
    intro hc
    have h2 : ((fls[v_bv.toNat]?.getD 0#32 ||| 2#32) &&& 2#32) = 2#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases (2#32 : BitVec 32).getLsbD i <;> simp
    rw [h2] at hc; exact absurd hc (by decide)
  have htake1 : ana'.take (nana.toNat + 1) = ana.take nana.toNat ++ [v_bv] := by
    apply List.ext_getElem
    · simp only [ana', List.length_take, List.length_set, List.length_append, List.length_singleton,
        hana_len]
      omega
    · intro i hi1 hi2
      simp only [List.length_take] at hi1
      simp only [ana', List.getElem_take]
      by_cases hil : i < nana.toNat
      · rw [List.getElem_set_ne (by omega),
          List.getElem_append_left (by simp [hana_len, Nat.min_eq_left hna_le]; omega),
          List.getElem_take]
      · have hie : i = nana.toNat := by omega
        subst hie
        have hlen_a : nana.toNat < ana.length := by rw [hana_len]; exact hna_lt_eff
        rw [List.getElem_set_self (by simp [hana_len]; exact hna_lt_eff),
          List.getElem_append_right (by simp [hana_len, Nat.min_eq_left hna_le])]
        simp [hana_len, Nat.min_eq_left hna_le]
  refine ⟨hna_lt_eff, hna1, by omega, by simp [fls', hfl_len], by simp [ana', hana_len],
    ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hna1]
    constructor
    · intro hne
      by_cases hvw : w = v_bv.toNat
      · refine ⟨nana.toNat, by omega, ?_⟩
        rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hvw.symm
      · have hw_old : (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
          dsimp only [fls'] at hne; rw [List.getElem?_set_ne (Ne.symm hvw)] at hne; exact hne
        obtain ⟨i, hi, hie⟩ := (hseen w hw).mp hw_old
        refine ⟨i, by omega, ?_⟩
        rw [List.getElem?_set_ne (by omega)]; exact hie
    · rintro ⟨i, hi, hie⟩
      by_cases hin : i = nana.toNat
      · subst hin
        rw [List.getElem?_set_self (by omega), Option.getD_some] at hie
        rw [← hie]; exact hfls_v
      · rw [List.getElem?_set_ne (by omega)] at hie
        have hw_old : (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 :=
          (hseen w hw).mpr ⟨i, by omega, hie⟩
        by_cases hvw : w = v_bv.toNat
        · subst hvw; exact hfls_v
        · dsimp only [fls']; rw [List.getElem?_set_ne (Ne.symm hvw)]; exact hw_old
  · intro i hi; rw [hna1] at hi
    by_cases hin : i = nana.toNat
    · subst hin; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hv_lt
    · rw [List.getElem?_set_ne (by omega)]; exact hana_lt i (by omega)
  · rw [hna1, htake1, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, by simp, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; subst hxy
    exact hnot_mem hx
  · intro w hw _; exact List.getElem?_set_ne (by omega)

private theorem kric_hdr_set_alen_nc (ks : KittenState) (al' nc' : BitVec 32) :
    ((kittenHdrWords ks).set (52 / 4) al').set (4 / 4) nc' =
      kittenHdrWords { ks with alen := al', nc := nc' } := by
  rcases ks; rfl

private theorem kric_hdr_set_ticks (ks : KittenState) (tk' : BitVec 32) :
    (kittenHdrWords ks).set (44 / 4) tk' = kittenHdrWords { ks with ticks := tk' } := by
  rcases ks; rfl

private theorem kric_learn_empty_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {fls ana ar : List (BitVec 32)} {nant enc_na tk' : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hunsat : ∀ β, ¬ P β)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hal_le : ks.alen.toNat + nant.toNat ≤ E.acap)
    (henc_le : enc_na.toNat ≤ nant.toNat) (henc_16 : enc_na.toNat ≤ 65535)
    (hant : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?)
    (har_len : ar.length = E.acap) (hfl_len : fls.length = E.effV)
    (hana_len : ana.length = E.effV)
    (hfl_cln : ∀ v < ks.nv.toNat, (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hfl_tail : ∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?) :
    let st' : KittenState := { ks with
      flags := fls
      ana := ana
      clOff := ks.clOff.set ks.nc.toNat (ks.alen + nant)
      clSz := ks.clSz.set ks.nc.toNat ((0#32 ||| 16384#32) ||| (enc_na <<< 16#32))
      ticks := tk'
      alen := ks.alen + nant
      nc := ks.nc + 1#32
      arena := ar }
    KittenInv E.cap P st' ∧ KittenTrailSynced st' ∧ kittenTailEq E.cap ks st' ∧
      ks.nc.toNat < st'.nc.toNat := by
  intro st'
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 := by
    have : ks.nc.toNat < E.maxCl := hnc_lt; bv_omega
  have hal1 : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
    unfold Ref.dimacsBound at hac_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hco_len : ks.nc.toNat < ks.clOff.length := by rw [hsh.clOff_len]; exact hnc_lt
  have hcs_len : ks.nc.toNat < ks.clSz.length := by rw [hsh.clSz_len]; exact hnc_lt
  have hsh' : st'.ShapesOk E :=
    { hsh with
      flags_len := hfl_len
      ana_len := hana_len
      clOff_len := by simp [st', hsh.clOff_len]
      clSz_len := by simp [st', hsh.clSz_len]
      arena_len := har_len }
  let cszVal : BitVec 32 := (0#32 ||| 16384#32) ||| (enc_na <<< 16#32)
  have henc16 : enc_na.toNat < 2 ^ 16 := by omega
  have hbit_lt : ∀ {x : BitVec 32} {k i : Nat}, x.toNat < 2 ^ k → k ≤ i →
      x.getLsbD i = false := fun {x k i} hx hk => by
    simp only [BitVec.getLsbD]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hp)]
    simp
  have h_3fff : ∀ j : Fin 32, (0x3FFF#32 : BitVec 32).getLsbD j.1 = decide (j.1 < 14) := by
    decide
  have h_4000 : ∀ j : Fin 32, (0x4000#32 : BitVec 32).getLsbD j.1 = decide (j.1 = 14) := by
    decide
  have h_8000 : ∀ j : Fin 32, (0x8000#32 : BitVec 32).getLsbD j.1 = decide (j.1 = 15) := by
    decide
  have h_shl : ∀ i, (enc_na <<< 16#32).getLsbD i =
      (decide (i < 32) && !decide (i < 16) && enc_na.getLsbD (i - 16)) := by
    intro i; simp [BitVec.getLsbD_shiftLeft]
  have hcsz_sz : (cszVal &&& 0x3FFF#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cszVal, BitVec.getLsbD_and, BitVec.getLsbD_or, h_3fff ⟨i, hi⟩,
      h_4000 ⟨i, hi⟩, h_shl i, BitVec.getLsbD_zero]
    by_cases h14 : i < 14 <;> simp [h14]; omega
  have hcsz_res : (cszVal &&& 0x8000#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cszVal, BitVec.getLsbD_and, BitVec.getLsbD_or, h_8000 ⟨i, hi⟩,
      h_4000 ⟨i, hi⟩, h_shl i, BitVec.getLsbD_zero]
    by_cases h15 : i = 15 <;> simp [h15]
  have hcsz_na : (cszVal >>> 16).toNat = enc_na.toNat := by
    suffices h : cszVal >>> 16 = enc_na by rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cszVal, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, h_shl]
    by_cases h16 : i < 16
    · have hi32 : 16 + i < 32 := by omega
      have hc16 : (0x4000#32 : BitVec 32)[16 + i] = false := by
        change (0x4000#32 : BitVec 32).getLsbD (16 + i) = false
        rw [h_4000 ⟨16 + i, hi32⟩]; simp; omega
      simp [hi32, hc16, show ¬ (16 + i < 16) by omega]
    · simp only [show ¬ 16 + i < 32 by omega, decide_false, Bool.false_and,
        BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 16 + i), Bool.or_false]
      exact (hbit_lt henc16 (by omega : 16 ≤ i)).symm
  have hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff st' c = kittenClauseOff ks c ∧
      kittenClauseSize st' c = kittenClauseSize ks c ∧
      kittenClauseLits st' c = kittenClauseLits ks c := fun c hc => by
    have ho : kittenClauseOff st' c = kittenClauseOff ks c := by
      unfold kittenClauseOff; dsimp only [st']; rw [List.getElem?_set_ne (by omega)]
    have hs : kittenClauseSize st' c = kittenClauseSize ks c := by
      unfold kittenClauseSize; dsimp only [st']; rw [List.getElem?_set_ne (by omega)]
    have hwf := hcl.cl_wf c hc
    refine ⟨ho, hs, ?_⟩
    unfold kittenClauseLits; rw [ho, hs]; dsimp only [st']; congr 1
    apply List.ext_getElem (by simp [List.length_take, List.length_drop, har_len, hsh.arena_len])
    intro k hk1 _
    have hk_sz : k < kittenClauseSize ks c := by simp [List.length_take] at hk1; omega
    have := hcl.alen_le; have := hsh.arena_len
    simp only [List.getElem_take, List.getElem_drop]
    have hg := har_old (kittenClauseOff ks c + k) (by have := hwf.1; omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  have hnew_off : kittenClauseOff st' ks.nc.toNat = (ks.alen + nant).toNat := by
    unfold kittenClauseOff; dsimp only [st']
    rw [List.getElem?_set_self hco_len, Option.getD_some]
  have hnew_sz : kittenClauseSize st' ks.nc.toNat = 0 := by
    unfold kittenClauseSize; dsimp only [st']
    rw [List.getElem?_set_self hcs_len, Option.getD_some, hcsz_sz]; rfl
  have hnew_lits : kittenClauseLits st' ks.nc.toNat = [] := by
    unfold kittenClauseLits; rw [hnew_sz]; simp
  have hcl' : KittenClausesOk E P st' := by
    refine ⟨hcl.acap_eq, hcl.max_v_eq, hcl.max_orig_eq, hcl.max_cl_eq, hcl.nv_le,
      by dsimp only [st']; rw [hnc1]; omega,
      by dsimp only [st']; rw [hal1]; exact hal_le,
      hcl.nassump_le, hcl.nkl_le, hcl.nana_le, hcl.nunits_le,
      fun cid hc => ?_, fun c1 c2 h12 h2 => ?_, fun i hi => ?_, ?_,
      hcl.incons_ok, hcl.assump_ok, hfl_cln⟩
    · dsimp only [st'] at hc ⊢; rw [hnc1] at hc; rw [hal1]
      by_cases hcid : cid = ks.nc.toNat
      · subst hcid; rw [hnew_off, hnew_sz, hnew_lits, hal1]
        have hcs_self : (ks.clSz.set ks.nc.toNat cszVal)[ks.nc.toNat]?.getD 0#32 = cszVal := by
          rw [List.getElem?_set_self hcs_len, Option.getD_some]
        refine ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil,
          fun β hβ => absurd hβ (hunsat β), by rw [hcs_self]; exact hcsz_res, fun _ => ?_⟩
        rw [hcs_self, hcsz_na]
        refine ⟨by omega, fun c1 hc1 => ?_, fun j hj => ?_⟩
        · obtain ⟨ho1, hs1, _⟩ := hcl_old c1 hc1; rw [ho1, hs1]
          have := (hcl.cl_wf c1 hc1).1; omega
        · have hg := hant (nant.toNat - enc_na.toNat + j) (by omega)
          have hidx_eq : ks.alen.toNat + nant.toNat - enc_na.toNat + j =
              ks.alen.toNat + (nant.toNat - enc_na.toNat + j) := by omega
          rw [hidx_eq]; omega
      · obtain ⟨ho, hs, hl⟩ := hcl_old cid (by omega); rw [ho, hs, hl]
        have hw := hcl.cl_wf cid (by omega)
        have hcs_ne : (ks.clSz.set ks.nc.toNat cszVal)[cid]?.getD 0#32 =
            ks.clSz[cid]?.getD 0#32 := by
          rw [List.getElem?_set_ne (by omega)]
        refine ⟨by omega, hw.2.1, hw.2.2.1, by rw [hcs_ne]; exact hw.2.2.2.1, fun hlr => ?_⟩
        rw [hcs_ne] at hlr ⊢
        obtain ⟨hna_le, hna_prev, hna_ant⟩ := hw.2.2.2.2 hlr
        refine ⟨hna_le, fun c1 hc1 => ?_, fun j hj => ?_⟩
        · obtain ⟨ho1, hs1, _⟩ := hcl_old c1 (by omega); rw [ho1, hs1]; exact hna_prev c1 hc1
        · have := hcl.alen_le; rw [har_old _ (by have := hw.1; omega)]; exact hna_ant j hj
    · dsimp only [st'] at h2; rw [hnc1] at h2
      have ho1 := hcl_old c1 (by omega); rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = ks.nc.toNat
      · subst h2e; rw [hnew_off, hal1]; have := (hcl.cl_wf c1 (by omega)).1; omega
      · rw [(hcl_old c2 (by omega)).1]; exact hcl.cl_mono c1 c2 h12 (by omega)
    · obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i hi
      refine ⟨by dsimp only [st']; rw [hnc1]; omega, by rw [(hcl_old _ hu_nc).2.1]; exact hu_sz⟩
    · rcases hcl.fail_cid_ok with hf | hf
      · exact Or.inl hf
      · exact Or.inr (by dsimp only [st']; rw [hnc1]; omega)
  have hw' : KittenWatchesOk st' := by
    obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hinv.watches
    refine ⟨chains, fun w => if w / 2 < ks.nc.toNat then wslot w else w % 2, hlen, hnd, ?_, hwc,
      fun l hl w hw => ?_⟩
    · intro cid hcid; dsimp only [st'] at hcid; rw [hnc1] at hcid
      by_cases hco : cid < ks.nc.toNat
      · have h20 : (2 * cid) / 2 = cid := by omega
        have h21 : (2 * cid + 1) / 2 = cid := by omega
        simp only [h20, h21, hco, ↓reduceIte]; exact hwsum cid hco
      · have h20 : (2 * cid) / 2 = cid := by omega
        have h21 : (2 * cid + 1) / 2 = cid := by omega
        simp only [h20, h21, hco, ↓reduceIte]; omega
    · obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
      have hcid : w / 2 < ks.nc.toNat := by omega
      have hws_eq : (if w / 2 < ks.nc.toNat then wslot w else w % 2) = wslot w := by
        simp [hcid]
      have hws_lt : wslot w < 2 := by
        have hs := hwsum (w / 2) hcid
        rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
        · rw [show 2 * (w / 2) = w by omega] at hs; omega
        · rw [show 2 * (w / 2) + 1 = w by omega] at hs; omega
      have ho := hcl_old (w / 2) hcid; have hwf := hcl.cl_wf (w / 2) hcid
      have har_get : ∀ d < 2, st'.arena[kittenClauseOff ks (w / 2) + d]? =
          ks.arena[kittenClauseOff ks (w / 2) + d]? := fun d hd => by
        dsimp only [st']; exact har_old _ (by have := hwf.1; omega)
      dsimp only; rw [hws_eq]
      refine ⟨by dsimp only [st']; rw [hnc1]; omega, by rw [ho.2.1]; exact hw2,
        by rw [ho.1, har_get (wslot w) hws_lt]; exact hw3,
        hw4, by change (ks.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∈
          kittenClauseLits st' (w / 2); rw [ho.2.2]; exact hw5,
        by rw [ho.2.1]; exact hw6, fun h2 => by
          rw [ho.2.1] at h2
          change (ks.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = _
          rw [ho.1, har_get (wslot w ^^^ 1) (by
            rcases (show wslot w = 0 ∨ wslot w = 1 by omega) with h | h <;> simp [h])]
          exact hw7 h2⟩
  have hre' : KittenReasonOk st' := fun i hi => by
    rcases hinv.reasons i hi with hnone | ⟨hr_lt, hmem, hoth⟩
    · exact Or.inl hnone
    · right; rw [(hcl_old _ hr_lt).2.2]; dsimp only [st']; rw [hnc1]
      exact ⟨by omega, hmem, hoth⟩
  have htl' : kittenTailEq E.cap ks st' := ⟨rfl, rfl, fun v hv hvm => by
    have hv_e : v < E.effV := by rw [← kittenSub_mv32_toNat hE, ← hmv]; exact hvm
    exact ⟨rfl, rfl, hfl_tail v hv hv_e, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨kittenInv_of_sub hE hsh' hcl' hw' (kittenBaseAssignOk_cast hinv.assign) hre',
    kittenTrailSynced_cast hsync, htl', by dsimp only [st']; rw [hnc1]; omega⟩

/-! ## 2. Cleanup & Inner Clause-Scan Helpers -/

@[reducible] private def kricCleanupTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (nc alen nant enc_na : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nc, ()) } fun p_62 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_62.fst, Arg.imm 4, ()) }
    fun p_63 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_63.fst, ()) }
    fun p_64 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.imm 0, Arg.imm 16384, ()) }
    fun p_65 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var enc_na, Arg.imm 16, ()) }
    fun p_66 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p_65.fst, Arg.var p_66.fst, ()) }
    fun p_67 =>
  Expr.store (Arg.var (t := i32) p_67.fst) (Arg.var p_64.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) } fun p_68 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_68.fst, Arg.imm 4, ()) }
      fun p_69 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_69.fst, ()) }
      fun p_70 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var alen, Arg.var nant, ()) }
      fun p_71 =>
    Expr.store (Arg.var (t := i32) p_71.fst) (Arg.var p_70.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) } fun p_72 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_72.fst, Arg.imm 4, ()) }
        fun p_73 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_73.fst, ()) } fun p_74 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var nc, Arg.imm 1, ()) }
        fun p_75 =>
      Expr.store (Arg.var (t := i32) p_75.fst) (Arg.var p_74.fst)
        (Expr.group (sig := [[]])
          (fun _Js_t =>
            Blocks.cons (fun _ => Expr.ret (Arg.var nc, ())) Blocks.nil)
          fun Js_t =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) }
              fun p_76 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_76.fst, Arg.imm 4, ()) } fun p_77 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_77.fst, ()) } fun p_78 =>
            Expr.load i32 (Arg.var p_78.fst) fun ld_79 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var ld_79, Arg.imm 4294967295, ()) } fun p_80 =>
            Expr.jnz (Arg.var p_80.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) }
                fun p_81 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_81.fst, Arg.imm 4, ()) } fun p_82 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_82.fst, ()) } fun p_83 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) }
                fun p_84 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_84.fst, Arg.imm 4, ()) } fun p_85 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_85.fst, ()) } fun p_86 =>
              Expr.load i32 (Arg.var p_86.fst) fun ld_87 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var ld_87, Arg.imm 1, ()) } fun p_88 =>
              Expr.store (Arg.var (t := i32) p_88.fst) (Arg.var p_83.fst)
                (Expr.jump Js_t.fst ()))
              (Expr.jump Js_t.fst ()))))

@[reducible] private def kricCleanupExpr (E : KittenSub) (kPtr : BitVec 64)
    (nc alen nana nant : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons
        (fun p_55 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_55.fst, Arg.var nana, ()) } fun p_56 =>
          Expr.jnz (Arg.var p_56.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_55.fst, ()) }
              fun p_56b =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_56b.fst, Arg.imm 4, ()) } fun p_56c =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_56c.fst, ()) }
              fun p_56d =>
            Expr.load i32 (Arg.var p_56d.fst) fun ld_v1 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v1, ()) }
              fun p_56e =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_56e.fst, Arg.imm 4, ()) } fun p_56f =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                  Arg.var p_56f.fst, ()) } fun p_fl =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_55.fst, ()) }
              fun p_57 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_57.fst, Arg.imm 4, ()) } fun p_58 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_58.fst, ()) }
              fun p_59 =>
            Expr.load i32 (Arg.var p_59.fst) fun ld_v2 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v2, ()) }
              fun p_60 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_60.fst, Arg.imm 4, ()) } fun p_61 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                  Arg.var p_61.fst, ()) } fun p_62 =>
            Expr.load i32 (Arg.var p_62.fst) fun ld_f =>
            Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 2, ()) } fun p_63 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_f, Arg.var p_63.fst, ()) } fun p_64 =>
            Expr.store (Arg.var (t := i32) p_64.fst) (Arg.var p_fl.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_55.fst, Arg.imm 1, ()) } fun p_nx =>
              Expr.jump Js.fst (Arg.var p_nx.fst, ())))
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nc, ()) }
              fun p_57 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_57.fst, Arg.imm 4, ()) } fun p_58 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_58.fst, ()) }
              fun p_59 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var alen, Arg.var nant, ()) } fun p_60 =>
            Expr.store (Arg.var (t := i32) p_60.fst) (Arg.var p_59.fst)
              (Expr.group (sig := [[i32]])
                (fun _Js =>
                  Blocks.cons (fun p_61 => kricCleanupTailExpr E kPtr nc alen nant p_61.fst)
                    Blocks.nil)
                fun Js =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                      args := (Arg.var nant, Arg.imm 65535, ()) } fun p_gt =>
                  Expr.jnz (Arg.var p_gt.fst)
                    (Expr.jump Js.fst (Arg.imm 65535, ()))
                    (Expr.jump Js.fst (Arg.var nant, ())))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem kric_cleanup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fls ana ar : List (BitVec 32)} {nana nant : BitVec 32}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hunsat : ∀ β, ¬ P β)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hal_le : ks.alen.toNat + nant.toNat ≤ E.acap)
    (hant : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?)
    (har_len : ar.length = E.acap)
    (hna_le : nana.toNat ≤ E.effV) (hfl_len : fls.length = E.effV) (hana_len : ana.length = E.effV)
    (hseen : ∀ v < ks.nv.toNat, ((fls[v]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      ∃ i < nana.toNat, (ana[i]?.getD 0#32).toNat = v)
    (hana_lt : ∀ i < nana.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hfl_tail : ∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?)
    (hm0 : K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar } R m0)
    (hQ : ∀ cid ks' m',
      KittenInv E.cap P ks' → KittenTrailSynced ks' → kittenTailEq E.cap ks ks' →
      ks'.nv = ks.nv → ks'.lvl = ks.lvl → ks'.nassump = ks.nassump →
      ks'.assump = ks.assump → ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kricCleanupExpr E kPtr ks.nc ks.alen nana nant) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  dsimp only [kricCleanupExpr, K2AnalyzeMem] at hm0 ⊢
  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun p => nana.toNat - p.1.toNat)
    (fun p m_i => p.1.toNat ≤ nana.toNat ∧ p.2.length = E.effV ∧
      (∀ v < ks.nv.toNat, (∃ j < p.1.toNat, (ana[j]?.getD 0#32).toNat = v) →
        (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
      (∀ v < ks.nv.toNat, (fls[v]?.getD 0#32 &&& 2#32) = 0#32 →
        (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
      (∀ v, ks.nv.toNat ≤ v → v < E.effV → p.2[v]? = ks.flags[v]?) ∧
      K2AnalyzeMem E kPtr { ks with flags := p.2, ana := ana, arena := ar } R m_i)
    (fun Js hJs => by
      dsimp only
      exact hJs (0#32, fls) m0
        ⟨Nat.zero_le _, hfl_len, fun _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
         fun _ _ h0 => h0, hfl_tail, hm0⟩)
    (fun _Js ⟨ai, fls_i⟩ m_i ⟨hai_le, hfl_i_len, hcl_done, hcl_orig, htl_fl_i, hm_i⟩ ih => by
      rw [Blocks.get_here]
      dsimp only at *
      dsimp only [K2AnalyzeMem] at hm_i
      sym =>
        fstep
        ftactic =>
          refine ⟨fun hai_t => ?_, fun hai_f => ?_⟩
          · have hai_lt : ai.toNat < nana.toNat := by
              simpa [Arg.val, BitVec.ult] using hai_t
            have hav_lt : (ana[ai.toNat]?.getD 0#32).toNat < ks.nv.toNat :=
              hana_lt ai.toNat hai_lt
            have hai_ana : ai.toNat < ana.length := by rw [hana_len]; omega
            have hav_fl : (ana[ai.toNat]'hai_ana).toNat < fls_i.length := by
              rw [hfl_i_len, List.getElem?_eq_getElem hai_ana, Option.getD_some] at *
              omega
            have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := by
              have : nana.toNat ≤ 8192 := by omega
              bv_omega
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ pFl pFl_h _ hm_fl
                have hfl_eq : pFl = fls_i.set (ana[ai.toNat]?.getD 0#32).toNat
                    (fls_i[(ana[ai.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& ~~~2#32) := by
                  rw [pFl_h, List.getElem?_eq_getElem hai_ana, Option.getD_some,
                    List.getElem?_eq_getElem hav_fl, Option.getD_some]
                rw [hfl_eq] at hm_fl
                let stB : KittenState := { ks with flags := fls, ana := ana, nana := nana }
                have htl_fl_i' : ∀ v, ks.nv.toNat ≤ v → v < E.effV →
                    fls_i[v]? = stB.flags[v]? :=
                  fun v h1 h2 => (htl_fl_i v h1 h2).trans (hfl_tail v h1 h2).symm
                have hst := k2a_clear_flags_step_inv (stB := stB) hfl_i_len hnv hai_lt hav_lt
                  hai1 hcl_done hcl_orig htl_fl_i'
                exact ih (ai + 1#32, _) _ (by dsimp only; omega)
                  ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1,
                    fun v h1 h2 => (hst.2.2.2.2 v h1 h2).trans (hfl_tail v h1 h2), hm_fl⟩
          · have hai_eq : ai.toNat = nana.toNat := by
              have hc : ¬ ai.toNat < nana.toNat := by simpa [Arg.val, BitVec.ult] using hai_f
              omega
            have hfl_cln : ∀ v < ks.nv.toNat, (fls_i[v]?.getD 0#32 &&& 2#32) = 0#32 := by
              intro v hv
              by_cases hz : (fls[v]?.getD 0#32 &&& 2#32) = 0#32
              · exact hcl_orig v hv hz
              · exact hcl_done v hv (by rw [hai_eq]; exact hseen v hv hz)
            have hco_len : ks.nc.toNat < ks.clOff.length := by rw [hsh.clOff_len]; exact hnc_lt
            have hcs_len : ks.nc.toNat < ks.clSz.length := by rw [hsh.clSz_len]; exact hnc_lt
            let stCo : KittenState :=
              { ks with
                flags := fls_i, ana := ana,
                clOff := ks.clOff.set ks.nc.toNat (ks.alen + nant), arena := ar }
            have hkh_len : (kittenHdrWords stCo).length = 32 :=
              kittenHdrWords_length hsh.hdrTail_len
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ pCo pCo_h _ hm_co
                refine wp_unroll_group fun JsE hJsE => ?_
                have hrunE : ∀ (enc_na : BitVec 32), enc_na.toNat ≤ nant.toNat →
                    enc_na.toNat ≤ 65535 → ∀ mE,
                    (array (t := i32) kPtr (kittenHdrWords stCo) ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fls_i ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ana ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) pCo ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
                      (kittenAnalyzeRest E kPtr stCo ⋆ R))))))))))) mE →
                    JsE (enc_na, ()) mE := fun enc_na henc_le henc_16 mE hmE =>
                  hJsE (enc_na, ()) mE (by
                    rw [Blocks.get_here]
                    dsimp only [kricCleanupTailExpr]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i _ pCs2 pCs2_h _ _ _ pHdr1 pHdr1_h _ _ _ pHdr2 pHdr2_h _ hmFin
                        rw [pHdr2_h, pHdr1_h, pCs2_h, pCo_h, kric_hdr_set_alen_nc] at hmFin
                        have h_or16 : (0#32 ||| 16384#32 : BitVec 32) = 16384#32 := by decide
                        let stFin : KittenState :=
                          { ks with
                            flags := fls_i, ana := ana,
                            clOff := ks.clOff.set ks.nc.toNat (ks.alen + nant),
                            clSz := ks.clSz.set ks.nc.toNat
                              ((0#32 ||| 16384#32) ||| (enc_na <<< 16#32)),
                            alen := ks.alen + nant, nc := ks.nc + 1#32, arena := ar }
                        have hkh_fin : kittenHdrWords
                            { stCo with alen := ks.alen + nant, nc := ks.nc + 1#32 } =
                            kittenHdrWords stFin := rfl
                        have hrest_fin : kittenAnalyzeRest E kPtr stCo =
                            kittenAnalyzeRest E kPtr stFin := rfl
                        have hcs_fin :
                            ks.clSz.set ks.nc.toNat (16384#32 ||| enc_na <<< 16#32) =
                            stFin.clSz := by simp [stFin, h_or16]
                        rw [hkh_fin, hrest_fin] at hmFin
                        try rw [hcs_fin] at hmFin
                        have hkh_fin_len : (kittenHdrWords stFin).length = 32 :=
                          kittenHdrWords_length hsh.hdrTail_len
                        refine wp_unroll_group fun JsT hJsT => ?_
                        sym =>
                          fstep; fstep; fstep; fstep; fstep
                          ftactic =>
                            refine ⟨fun _ => ?_, fun _ => ?_⟩
                            · sym =>
                                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                                ftactic =>
                                  rename_i _ pTk pTk_h _ pCo2 pCo2_h _ pCs3 pCs3_h _ hmTk
                                  rw [pTk_h, pCo2_h, pCs3_h, kric_hdr_set_ticks] at hmTk
                                  have hcs_fin' :
                                      ks.clSz.set ks.nc.toNat (16384#32 ||| enc_na <<< 16) =
                                        stFin.clSz := hcs_fin
                                  rw [hcs_fin'] at hmTk
                                  refine hJsT () _ ?_
                                  rw [Blocks.get_here]
                                  have ⟨hinv', hsync', htl', hnc_lt'⟩ :=
                                    kric_learn_empty_preserves
                                      (tk' := (kittenHdrWords stFin)[11] + 1#32)
                                      hE hinv hmv hsync hunsat hnc_lt hal_le henc_le henc_16 hant
                                      har_old har_len hfl_i_len hana_len hfl_cln htl_fl_i
                                  exact hQ ks.nc _ _ hinv' hsync' htl' rfl rfl rfl rfl rfl rfl
                                    (Or.inr hnc_lt') (k2Analyze_to_kittenMem hmTk)
                            · have hcs_fin' :
                                  ks.clSz.set ks.nc.toNat (16384#32 ||| enc_na <<< 16) =
                                    stFin.clSz := hcs_fin
                              rw [hcs_fin'] at hmFin
                              refine hJsT () _ ?_
                              rw [Blocks.get_here]
                              have ⟨hinv', hsync', htl', hnc_lt'⟩ :=
                                kric_learn_empty_preserves (tk' := stFin.ticks) hE hinv hmv hsync
                                  hunsat hnc_lt hal_le henc_le henc_16 hant har_old har_len
                                  hfl_i_len hana_len hfl_cln htl_fl_i
                              exact hQ ks.nc _ _ hinv' hsync' htl' rfl rfl rfl rfl rfl rfl
                                (Or.inr hnc_lt') (k2Analyze_to_kittenMem hmFin))
                sym =>
                  fstep
                  ftactic =>
                    refine ⟨fun hgt_t => ?_, fun hgt_f => ?_⟩
                    · have hle : 65535 ≤ nant.toNat := by
                        have hlt : 65535 < nant.toNat := by
                          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_t
                        omega
                      sym =>
                        fstep
                        ftactic =>
                          exact hrunE 65535#32 hle (by decide) _ hm_co
                    · have hle : nant.toNat ≤ 65535 := by
                        have hc : ¬ 65535 < nant.toNat := by
                          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_f
                        omega
                      sym =>
                        fstep
                        ftactic =>
                          exact hrunE nant (Nat.le_refl _) hle _ hm_co)

@[reducible] private def kricJStepPushExpr (E : KittenSub) (kPtr : BitVec 64)
    (na v_lit : BitVec 32) (Js : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_65 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_65.fst, Arg.imm 4, ()) }
    fun p_66 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p_66.fst, ()) } fun p_67 =>
  Expr.load i32 (Arg.var p_67.fst) fun ld_8 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var ld_8, Arg.imm 0, ()) } fun p_68 =>
  Expr.jnz (Arg.var p_68.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_69 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_69.fst, Arg.imm 4, ()) }
      fun p_70 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_70.fst, ()) }
      fun p_71 =>
    Expr.load i32 (Arg.var p_71.fst) fun ld_9 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld_9, Arg.imm 2, ()) }
      fun p_72 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        args := (Arg.var p_72.fst, Arg.imm 0, ()) } fun p_73 =>
    Expr.jnz (Arg.var p_73.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) }
        fun p_74 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_74.fst, Arg.imm 4, ()) }
        fun p_75 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_75.fst, ()) }
        fun p_76 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) }
        fun p_77 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_77.fst, Arg.imm 4, ()) }
        fun p_78 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_78.fst, ()) }
        fun p_79 =>
      Expr.load i32 (Arg.var p_79.fst) fun ld_10 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld_10, Arg.imm 2, ()) }
        fun p_80 =>
      Expr.store (Arg.var (t := i32) p_80.fst) (Arg.var p_76.fst)
        (Expr.group (sig := [[i32]])
          (fun _Js_4 =>
            Blocks.cons
              (fun p_in => Expr.jump Js (Arg.var p_in.fst, ()))
              Blocks.nil)
          fun Js_4 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var na, Arg.var E.mv32, ()) } fun p_81 =>
            Expr.jnz (Arg.var p_81.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var na, ()) }
                fun p_82 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_82.fst, Arg.imm 4, ()) } fun p_83 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_83.fst, ()) }
                fun p_84 =>
              Expr.store (Arg.var (t := i32) v_lit) (Arg.var p_84.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var na, Arg.imm 1, ()) } fun p_ni =>
                Expr.jump Js_4.fst (Arg.var p_ni.fst, ())))
              (Expr.jump Js_4.fst (Arg.var na, ()))))
      (Expr.jump Js (Arg.var na, ())))
    (Expr.jump Js (Arg.var na, ()))

private theorem kric_j_step_push {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fls ana ar : List (BitVec 32)} {na v_lit : BitVec 32}
    {Js : Cont [i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hv_lt : v_lit.toNat < ks.nv.toNat) (hv_lvl : v_lit.toNat < ks.lvlArr.length)
    (hv_fl : v_lit.toNat < fls.length)
    (hna_le : na.toNat ≤ E.effV) (hfl_len : fls.length = E.effV) (hana_len : ana.length = E.effV)
    (hseen : ∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w)
    (hana_lt : ∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hnd : ((ana.take na.toNat).map BitVec.toNat).Nodup)
    (hfl_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?)
    (hm0 : K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar } R m0)
    (hJs : ∀ na' fls' ana' m',
      na'.toNat ≤ E.effV → fls'.length = E.effV → ana'.length = E.effV →
      (∀ w < ks.nv.toNat, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
        ∃ i < na'.toNat, (ana'[i]?.getD 0#32).toNat = w) →
      (∀ i < na'.toNat, (ana'[i]?.getD 0#32).toNat < ks.nv.toNat) →
      ((ana'.take na'.toNat).map BitVec.toNat).Nodup →
      (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]?) →
      K2AnalyzeMem E kPtr { ks with flags := fls', ana := ana', arena := ar } R m' →
      Js (na', ()) m') :
    wp Γ Q X (kricJStepPushExpr E kPtr na v_lit Js) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  dsimp only [kricJStepPushExpr, K2AnalyzeMem] at hm0 ⊢
  sym =>
    fstep; fstep; fstep; fstep; fstep
    ftactic =>
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · sym =>
          fstep; fstep; fstep; fstep; fstep; fstep
          ftactic =>
            refine ⟨fun hfl0_t => ?_, fun _ => ?_⟩
            · have hfl0 : (fls[v_lit.toNat]?.getD 0#32 &&& 2#32) = 0#32 := by
                have h0 : (fls[v_lit.toNat]'hv_fl &&& 2#32) = 0#32 := by
                  simpa [Arg.val, liftCmp] using hfl0_t
                rwa [← Option.getD_some (a := fls[v_lit.toNat]'hv_fl) (b := 0#32),
                  ← List.getElem?_eq_getElem hv_fl] at h0
              have hpush := kric_ana_push_preserves hnv hev.2.1 hfl_len hana_len hv_lt hfl0
                hna_le hseen hana_lt hnd
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pFl'_h _ _
                  refine wp_unroll_group fun Js4 hJs4 => ?_
                  sym =>
                    fstep
                    ftactic =>
                      refine ⟨fun _ => ?_, fun hna_f => ?_⟩
                      · have hna_ana : na.toNat < ana.length := by rw [hana_len]; exact hpush.1
                        sym =>
                          fstep; fstep; fstep; fstep; fstep; fstep
                          ftactic =>
                            rename_i _ pAn'_h _ hm_an'
                            rw [pAn'_h, pFl'_h] at hm_an'
                            rw [← Option.getD_some (a := fls[v_lit.toNat]'hv_fl) (b := 0#32),
                              ← List.getElem?_eq_getElem hv_fl] at hm_an'
                            let stOut : KittenState :=
                              { ks with
                                flags := fls.set v_lit.toNat
                                  (fls[v_lit.toNat]?.getD 0#32 ||| 2#32),
                                ana := ana.set na.toNat v_lit, arena := ar }
                            have hkh_out :
                                kittenHdrWords { ks with flags := fls, ana := ana, arena := ar } =
                                  kittenHdrWords stOut := rfl
                            have hrest_out :
                                kittenAnalyzeRest E kPtr
                                    { ks with flags := fls, ana := ana, arena := ar } =
                                  kittenAnalyzeRest E kPtr stOut := rfl
                            rw [hkh_out, hrest_out] at hm_an'
                            exact hJs4 (na + 1#32, ()) _ (by
                              rw [Blocks.get_here]; dsimp only
                              exact hJs (na + 1#32) _ _ _ hpush.2.2.1 hpush.2.2.2.1
                                hpush.2.2.2.2.1 hpush.2.2.2.2.2.1 hpush.2.2.2.2.2.2.1
                                hpush.2.2.2.2.2.2.2.1
                                (fun w hw1 hw2 => by
                                  rw [hpush.2.2.2.2.2.2.2.2 w hw1 hw2]; exact hfl_tail w hw1 hw2)
                                hm_an')
                      · exfalso
                        have hc : ¬ na.toNat < E.effV := by
                          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult, hmv_nat] using hna_f
                        exact hc hpush.1
            · exact hJs na fls ana m0 hna_le hfl_len hana_len hseen hana_lt hnd hfl_tail hm0
      · exact hJs na fls ana m0 hna_le hfl_len hana_len hseen hana_lt hnd hfl_tail hm0

@[reducible] private def kricJLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (c_off c_sz nana head nant cid : BitVec 32)
    (B L : Cont [i32, i32, i32, i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_3 =>
      Blocks.cons
        (fun p_63 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_63.snd.fst, Arg.var c_sz, ()) } fun p_64 =>
          Expr.jnz (Arg.var p_64.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var c_off, Arg.var p_63.snd.fst, ()) } fun p_a0 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_a0.fst, ()) }
              fun p_a1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_a1.fst, Arg.imm 4, ()) } fun p_a2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_a2.fst, ()) }
              fun p_a3 =>
            Expr.load i32 (Arg.var p_a3.fst) fun ld_7 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.lshr i32,
                args := (Arg.var ld_7, Arg.imm 1, ()) } fun v_lit =>
            Expr.group (sig := [[i32]])
              (fun _Js =>
                Blocks.cons
                  (fun p_na =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_63.snd.fst, Arg.imm 1, ()) } fun p_65 =>
                    Expr.jump Js_3.fst (Arg.var p_na.fst, Arg.var p_65.fst, ()))
                  Blocks.nil)
              fun Js => kricJStepPushExpr E kPtr p_63.fst v_lit.fst Js.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
                args := (Arg.var head, Arg.var p_63.fst, ()) } fun p_65 =>
            Expr.jnz (Arg.var p_65.fst)
              (Expr.jump B (Arg.var p_63.fst, Arg.var head, Arg.var nant, Arg.var cid, ()))
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var head, ()) } fun p_66 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_66.fst, Arg.imm 4, ()) } fun p_67 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                    Arg.var p_67.fst, ()) } fun p_68 =>
              Expr.load i32 (Arg.var p_68.fst) fun ld_v =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v, ()) }
                fun p_69 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_69.fst, Arg.imm 4, ()) } fun p_70 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)),
                    Arg.var p_70.fst, ()) } fun p_71 =>
              Expr.load i32 (Arg.var p_71.fst) fun ld_nxt =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var head, Arg.imm 1, ()) } fun p_h1 =>
              Expr.jump L (Arg.var p_63.fst, Arg.var p_h1.fst, Arg.var nant, Arg.var ld_nxt, ()))))
        Blocks.nil)
    fun Js_3 => Expr.jump Js_3.fst (Arg.var nana, Arg.imm 0, ())

@[reducible] private def KricJInv (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (ar : List (BitVec 32)) (R : Mem 64 → Prop) (c_sz : BitVec 32)
    (st : BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32)) (m : Mem 64) : Prop :=
  let (na, j, fls, ana) := st
  j.toNat ≤ c_sz.toNat ∧ na.toNat ≤ E.effV ∧
  fls.length = E.effV ∧ ana.length = E.effV ∧
  (∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
    ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w) ∧
  (∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
  ((ana.take na.toNat).map BitVec.toNat).Nodup ∧
  (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?) ∧
  K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar } R m

private theorem kric_j_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fls ana ar : List (BitVec 32)}
    {c_off c_sz nana head nant cid : BitVec 32}
    {B L : Cont [i32, i32, i32, i32]}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hcid : cid.toNat < ks.nc.toNat)
    (hc_off : c_off = ks.clOff[cid.toNat]?.getD 0#32)
    (hc_sz : c_sz = (ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) (har_len : ar.length = E.acap)
    (hna_le : nana.toNat ≤ E.effV) (hfl_len : fls.length = E.effV) (hana_len : ana.length = E.effV)
    (hseen : ∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < nana.toNat, (ana[i]?.getD 0#32).toNat = w)
    (hana_lt : ∀ i < nana.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hnd : ((ana.take nana.toNat).map BitVec.toNat).Nodup)
    (hfl_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?)
    (hhead_le : head.toNat ≤ nana.toNat)
    (hm0 : K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar } R m0)
    (hB : ∀ na' fls' ana' m',
      na'.toNat ≤ E.effV → fls'.length = E.effV → ana'.length = E.effV →
      (∀ w < ks.nv.toNat, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) →
        ∃ i < na'.toNat, (ana'[i]?.getD 0#32).toNat = w) →
      (∀ i < na'.toNat, (ana'[i]?.getD 0#32).toNat < ks.nv.toNat) →
      (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]?) →
      K2AnalyzeMem E kPtr { ks with flags := fls', ana := ana', arena := ar } R m' →
      B (na', head, nant, cid, ()) m')
    (hL : ∀ na' nxt' fls' ana' m',
      head.toNat < na'.toNat → (head + 1#32).toNat = head.toNat + 1 →
      (head + 1#32).toNat ≤ na'.toNat → na'.toNat ≤ E.effV →
      fls'.length = E.effV → ana'.length = E.effV →
      (nxt' = 0xFFFFFFFF#32 ∨ nxt'.toNat < ks.nc.toNat) →
      (∀ w < ks.nv.toNat, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
        ∃ i < na'.toNat, (ana'[i]?.getD 0#32).toNat = w) →
      (∀ i < na'.toNat, (ana'[i]?.getD 0#32).toNat < ks.nv.toNat) →
      ((ana'.take na'.toNat).map BitVec.toNat).Nodup →
      (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]?) →
      K2AnalyzeMem E kPtr { ks with flags := fls', ana := ana', arena := ar } R m' →
      L (na', head + 1#32, nant, nxt', ()) m') :
    wp Γ Q X (kricJLoopExpr E kPtr c_off c_sz nana head nant cid B L) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hwf := hcl.cl_wf cid.toNat hcid
  have hco_eq : c_off.toNat = kittenClauseOff ks cid.toNat := by rw [hc_off]; rfl
  have hcs_eq : c_sz.toNat = kittenClauseSize ks cid.toNat := by rw [hc_sz]; rfl
  dsimp only [kricJLoopExpr, K2AnalyzeMem] at hm0 ⊢
  refine wp_while_state (fun p : BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) =>
      (p.1, p.2.1, ()))
    (fun p => c_sz.toNat - p.2.1.toNat) (KricJInv E kPtr ks ar R c_sz)
    (fun Js hJs => by
      dsimp only
      exact hJs (nana, 0#32, fls, ana) m0
        ⟨Nat.zero_le _, hna_le, hfl_len, hana_len, hseen, hana_lt, hnd, hfl_tail, hm0⟩)
    (fun _Js ⟨na, j, fls_j, ana_j⟩ m_j
        ⟨hj_le, hna_j_le, hfl_j_len, hana_j_len, hseen_j, hana_j_lt, hnd_j, hfl_j_tail, hm_j⟩
        ih => by
      rw [Blocks.get_here]
      dsimp only at *
      dsimp only [K2AnalyzeMem] at hm_j
      sym =>
        fstep
        ftactic =>
          refine ⟨fun hj_t => ?_, fun hj_f => ?_⟩
          · have hj_lt : j.toNat < c_sz.toNat := by
              simpa [Arg.val, BitVec.ult] using hj_t
            have hcs_le : c_off.toNat + c_sz.toNat ≤ ks.alen.toNat := by
              rw [hco_eq, hcs_eq]; exact hwf.1
            have hadd : (c_off + j).toNat = c_off.toNat + j.toNat := by
              unfold Ref.dimacsBound at hac_b
              have := hcl.alen_le
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have har_len_idx : (c_off + j).toNat < ar.length := by
              have := hcl.alen_le; rw [har_len]; omega
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
              unfold Ref.dimacsBound at hac_b; bv_omega
            have hlit_ar : ar[(c_off + j).toNat]?.getD 0#32 =
                ks.arena[kittenClauseOff ks cid.toNat + j.toNat]?.getD 0#32 := by
              rw [hadd, hco_eq]
              have := har_old (kittenClauseOff ks cid.toNat + j.toNat) (by have := hwf.1; omega)
              rw [this]
            let lit := ar[(c_off + j).toNat]?.getD 0#32
            have hlit_mem : lit.toNat ∈ kittenClauseLits ks cid.toNat := by
              change (ar[(c_off + j).toNat]?.getD 0#32).toNat ∈ _
              rw [hlit_ar]; unfold kittenClauseLits
              rw [List.mem_map]
              refine ⟨ks.arena[kittenClauseOff ks cid.toNat + j.toNat]?.getD 0#32, ?_, rfl⟩
              have hlt_a : kittenClauseOff ks cid.toNat + j.toNat < ks.arena.length := by
                rw [hsh.arena_len]; have := hwf.1; have := hcl.alen_le; omega
              have hget_l : ((ks.arena.drop (kittenClauseOff ks cid.toNat)).take
                  (kittenClauseSize ks cid.toNat))[j.toNat]? =
                  some (ks.arena[kittenClauseOff ks cid.toNat + j.toNat]?.getD 0#32) := by
                rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
                  List.getElem?_eq_getElem hlt_a, Option.getD_some]
              exact List.mem_of_getElem? hget_l
            have hlit_lt : lit.toNat < 2 * ks.nv.toNat := hwf.2.1 _ hlit_mem
            let v_bv := lit >>> 1#32
            have hv_eq : v_bv.toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit_lt).1
            have hv_lt : v_bv.toNat < ks.nv.toNat := by omega
            have hlit_get : (ar[(c_off + j).toNat]'har_len_idx >>> 1).toNat < ks.nv.toNat := by
              change ((ar[(c_off + j).toNat]'har_len_idx) >>> 1#32).toNat < ks.nv.toNat
              rwa [← Option.getD_some (a := ar[(c_off + j).toNat]'har_len_idx) (b := 0#32),
                ← List.getElem?_eq_getElem har_len_idx]
            have hv_lvl : (ar[(c_off + j).toNat]'har_len_idx >>> 1).toNat < ks.lvlArr.length := by
              rw [hsh.lvlArr_len]; omega
            have hv_fl : (ar[(c_off + j).toNat]'har_len_idx >>> 1).toNat < fls_j.length := by
              rw [hfl_j_len]; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_unroll_group fun JsI hJsI => ?_
                have hnext : ∀ na' fls' ana' m',
                    na'.toNat ≤ E.effV → fls'.length = E.effV → ana'.length = E.effV →
                    (∀ w < ks.nv.toNat, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
                      ∃ i < na'.toNat, (ana'[i]?.getD 0#32).toNat = w) →
                    (∀ i < na'.toNat, (ana'[i]?.getD 0#32).toNat < ks.nv.toNat) →
                    ((ana'.take na'.toNat).map BitVec.toNat).Nodup →
                    (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]?) →
                    K2AnalyzeMem E kPtr { ks with flags := fls', ana := ana', arena := ar } R m' →
                    JsI (na', ()) m' :=
                  fun na' fls' ana' m' h1 h2 h3 h4 h5 h6 h7 hm' => hJsI (na', ()) m' (by
                    rw [Blocks.get_here]
                    dsimp only
                    sym =>
                      fstep
                      ftactic =>
                        exact ih (na', j + 1#32, fls', ana') m' (by dsimp only; omega)
                          ⟨by omega, h1, h2, h3, h4, h5, h6, h7, hm'⟩)
                exact kric_j_step_push hE hinv hmv hlit_get hv_lvl hv_fl hna_j_le hfl_j_len
                  hana_j_len hseen_j hana_j_lt hnd_j hfl_j_tail hm_j hnext
          · have hj_eq : j.toNat = c_sz.toNat := by
              have hc : ¬ j.toNat < c_sz.toNat := by simpa [Arg.val, BitVec.ult] using hj_f
              omega
            sym =>
              fstep
              ftactic =>
                refine ⟨fun hhd_t => ?_, fun hhd_f => ?_⟩
                · exact hB na fls_j ana_j m_j hna_j_le hfl_j_len hana_j_len
                    (fun w hw h => (hseen_j w hw).mp h) hana_j_lt hfl_j_tail hm_j
                · have hhd_lt : head.toNat < na.toNat := by
                    have hc : ¬ na.toNat ≤ head.toNat := by
                      simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule] using hhd_f
                    omega
                  have hhd1 : (head + 1#32).toNat = head.toNat + 1 := by
                    have : na.toNat ≤ 8192 := by omega
                    bv_omega
                  have hhd_ana : head.toNat < ana_j.length := by rw [hana_j_len]; omega
                  have hv_lt : (ana_j[head.toNat]?.getD 0#32).toNat < ks.nv.toNat :=
                    hana_j_lt head.toNat hhd_lt
                  have hv_rsn : (ana_j[head.toNat]'hhd_ana).toNat < ks.rsn.length := by
                    rw [hsh.rsn_len, List.getElem?_eq_getElem hhd_ana, Option.getD_some] at *
                    exact Nat.lt_of_lt_of_le hv_lt hnv
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let nxt := ks.rsn[(ana_j[head.toNat]'hhd_ana).toNat]'hv_rsn
                      have hnxt_eq : nxt =
                          ks.rsn[(ana_j[head.toNat]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 := by
                        simp only [nxt, List.getElem?_eq_getElem hhd_ana,
                          List.getElem?_eq_getElem hv_rsn, Option.getD_some]
                      have hnxt_b := kric_rsn_bound hE hinv hmv hv_lt
                      rw [← hnxt_eq] at hnxt_b
                      exact hL na nxt fls_j ana_j _ hhd_lt hhd1 (by omega) hna_j_le hfl_j_len
                        hana_j_len hnxt_b hseen_j hana_j_lt hnd_j hfl_j_tail hm_j)

/-! ## 3. Main `Func.wp` Theorem for `kitten_record_inconsistent_cid` -/

@[reducible] private def KricBrkState : Type :=
  BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

@[reducible] private def kricProj (st : KricBrkState) : Tup Val [i32, i32, i32, i32] :=
  (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ())

/-- FrameCalc `Func.wp` proof for `kitten_record_inconsistent_cid`. -/
public theorem kitten_record_inconsistent_cid_wp (Γ : Env) :
    ∀ args m Q X, kittenRecordInconsistentCidSpec args m Q X →
      Func.wp Γ kitten_record_inconsistent_cid_body args m Q X := by
  rintro ⟨kPtr, confl, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hlvl0, hconfl_ok, hconfl_fals, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmc : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hac_nat : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at *; omega)
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hmc_nat : E.mc32.toNat = E.maxCl := kittenSub_mc32_toNat hE
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h1 : (kittenHdrWords ks)[4 / 4]'(by rw [hkh]; decide) = ks.nc := rfl
  have h13 : (kittenHdrWords ks)[52 / 4]'(by rw [hkh]; decide) = ks.alen := rfl
  have h14 : (kittenHdrWords ks)[56 / 4]'(by rw [hkh]; decide) = ks.acap := rfl
  have h21 : (kittenHdrWords ks)[84 / 4]'(by rw [hkh]; decide) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by rw [hkh]; decide) = E.mc32 := by rw [← hmc]; rfl
  have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rs := k1_ptr_rsn kPtr hE
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_an := k1_ptr_ana kPtr hE
  have hptr_co := k2a_ptr_cloff kPtr hE
  have hptr_cs := k1_ptr_clsz_step kPtr hE
  have hptr_ar := k1_ptr_arena_step kPtr hE
  have hmA := kittenMem_to_k2Analyze hm
  dsimp only [K2AnalyzeMem] at hmA
  unfold Func.wp kitten_record_inconsistent_cid_body
  sym =>
    fsteps_nogrp
    ftactic =>
      exact hQ confl ks m hinv hsync (kittenTailEq_refl E.cap ks)
        rfl rfl rfl rfl rfl rfl hconfl_ok hm
    ftactic =>
      refine hQ confl ks m hinv hsync (kittenTailEq_refl E.cap ks)
        rfl rfl rfl rfl rfl rfl (Or.inl ?_) hm
      assumption
    ftactic =>
      rename_i hnc_f
      have hnc_lt : ks.nc.toNat < E.maxCl := by simpa [h1, h23, hmc_nat] using hnc_f
      have hcf_ne1 : confl ≠ 0xFFFFFFFF#32 := by assumption
      have hconfl_lt : confl.toNat < ks.nc.toNat := by
        rcases hconfl_ok with h | h
        · exact absurd h hcf_ne1
        · exact h
      have hunsat : ∀ β, ¬ P β :=
        kric_confl_unsat hE hinv hmv hlvl0 hconfl_lt (hconfl_fals hcf_ne1)
      rw [h21, h23, hptr_lv, hptr_rs, hptr_fl, hptr_an, hptr_co, hptr_cs, hptr_ar]
      let BrkPost : KricBrkState → Mem 64 → Prop := fun st mb =>
        let (na, _, nant, _, fls, ana, ar) := st
        na.toNat ≤ E.effV ∧ fls.length = E.effV ∧ ana.length = E.effV ∧
        ar.length = E.acap ∧ ks.alen.toNat + nant.toNat ≤ E.acap ∧
        (∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) ∧
        (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
        (∀ v < ks.nv.toNat, ((fls[v]?.getD 0#32 &&& 2#32) ≠ 0#32) →
          ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = v) ∧
        (∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
        (∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?) ∧
        K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar } R mb
      let Inv : KricBrkState → Mem 64 → Prop := fun st mi =>
        let (na, head, nant, cid, fls, ana, ar) := st
        head.toNat ≤ na.toNat ∧ na.toNat ≤ E.effV ∧
        fls.length = E.effV ∧ ana.length = E.effV ∧ ar.length = E.acap ∧
        ks.alen.toNat + nant.toNat ≤ E.acap ∧
        (∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) ∧
        (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
        (∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
          ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w) ∧
        (∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
        ((ana.take na.toNat).map BitVec.toNat).Nodup ∧
        (∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?) ∧
        (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) ∧
        K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar } R mi
      refine wp_while_break_state kricProj BrkPost kricProj
        (fun st => E.effV - st.2.1.toNat) Inv
        (fun B ⟨na, head, nant, cid, fls, ana, ar⟩ mb
            ⟨hna_le, hfl_len, hana_len, har_len, hal_le, hant, har_old, hseen, hana_lt,
              hfl_tail, hmb⟩ => by
          rw [Blocks.get_here]
          dsimp only
          exact kric_cleanup_wp hE hinv hmv hsync hunsat hnc_lt hal_le hant har_old har_len
            hna_le hfl_len hana_len hseen hana_lt hfl_tail hmb hQ)
        (fun B L ⟨na, head, nant, cid, fls, ana, ar⟩ mi hB hL
            ⟨hhd_le, hna_le, hfl_len, hana_len, har_len, hal_le, hant, har_old, hseen,
              hana_lt, hnd, hfl_tail, hcid_ok, hmi⟩ => by
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fstep
            ftactic =>
              refine ⟨fun hcid_ne => ?_, fun hcid_neg => ?_⟩
              · have hcid_ne1 : cid ≠ 0xFFFFFFFF#32 := by simpa [Arg.val] using hcid_ne
                have hcid_lt : cid.toNat < ks.nc.toNat := by
                  rcases hcid_ok with h | h
                  · exact absurd h hcid_ne1
                  · exact h
                have hco_len : cid.toNat < ks.clOff.length := by rw [hsh.clOff_len]; omega
                have hcs_len : cid.toNat < ks.clSz.length := by rw [hsh.clSz_len]; omega
                refine wp_unroll_group fun Js2 hJs2 => ?_
                have hrun2 : ∀ nant' ar' m2,
                    ks.alen.toNat + nant'.toNat ≤ E.acap → ar'.length = E.acap →
                    (∀ j < nant'.toNat,
                      (ar'[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) →
                    (∀ i < ks.alen.toNat, ar'[i]? = ks.arena[i]?) →
                    K2AnalyzeMem E kPtr { ks with flags := fls, ana := ana, arena := ar' }
                      R m2 →
                    Js2 (nant', ()) m2 :=
                  fun nant' ar' m2 hal' har_len' hant' har_old' hm2 => hJs2 (nant', ()) m2
                    (by
                      rw [Blocks.get_here]
                      dsimp only
                      dsimp only [K2AnalyzeMem] at hm2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact kric_j_loop_wp
                            (c_off := ks.clOff[cid.toNat]'hco_len)
                            (c_sz := ks.clSz[cid.toNat]'hcs_len &&& 16383#32)
                            hE hinv hmv hcid_lt
                            (by simp only [List.getElem?_eq_getElem hco_len, Option.getD_some])
                            (by simp only [List.getElem?_eq_getElem hcs_len, Option.getD_some])
                            har_old' har_len'
                            hna_le hfl_len hana_len hseen hana_lt hnd hfl_tail hhd_le hm2
                            (fun na' fls' ana' m' h1 h2 h3 h4 h5 h6 hm' =>
                              hB (na', head, nant', cid, fls', ana', ar') m'
                                ⟨h1, h2, h3, har_len', hal', hant', har_old', h4, h5, h6,
                                  hm'⟩)
                            (fun na' nxt' fls' ana' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                                hm' =>
                              have hmu : E.effV - (head + 1#32).toNat <
                                  E.effV - head.toNat := by omega
                              hL (na', head + 1#32, nant', nxt', fls', ana', ar') m' hmu
                                ⟨h3, h4, h5, h6, har_len', hal', hant', har_old', h8, h9,
                                  h10, h11, h7, hm'⟩))
                dsimp only [K2AnalyzeMem] at hmi
                have hal_add : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
                  unfold Ref.dimacsBound at hac_b
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fstep; fstep
                  ftactic =>
                    refine ⟨fun halt_t => ?_, fun halt_f => ?_⟩
                    · have halt : ks.alen.toNat + nant.toNat < E.acap := by
                        simpa [Arg.val, liftCmp, BitVec.ult, h13, h14, hal_add,
                          hac_nat] using halt_t
                      have har_idx : (ks.alen + nant).toNat < ar.length := by
                        rw [har_len]; omega
                      have hna1 : (nant + 1#32).toNat = nant.toNat + 1 := by
                        unfold Ref.dimacsBound at hac_b; bv_omega
                      sym =>
                        fstep; fstep; fstep; fstep; fstep; fstep
                        ftactic =>
                          rename_i _ pAr pAr_h _ hm_ar
                          rw [pAr_h] at hm_ar
                          refine hrun2 (nant + 1#32) (ar.set (ks.alen + nant).toNat cid) _
                            (by omega) (by simp [har_len]) ?_ ?_ hm_ar
                          · intro j hj; rw [hna1] at hj
                            by_cases hje : j = nant.toNat
                            · subst hje
                              have hie : ks.alen.toNat + nant.toNat =
                                  (ks.alen + nant).toNat := hal_add.symm
                              rw [hie, List.getElem?_set_self har_idx, Option.getD_some]
                              exact hcid_lt
                            · rw [List.getElem?_set_ne (by omega)]
                              exact hant j (by omega)
                          · intro i hi
                            rw [List.getElem?_set_ne (by omega)]
                            exact har_old i hi
                    · exact hrun2 nant ar _ hal_le har_len hant har_old hmi
              · exact hB (na, head, nant, cid, fls, ana, ar) mi
                  ⟨hna_le, hfl_len, hana_len, har_len, hal_le, hant, har_old,
                    fun w hw h => (hseen w hw).mp h, hana_lt, hfl_tail, hmi⟩)
        (fun B L hB hL => by
          dsimp only
          exact hL (0#32, 0#32, 0#32, confl, ks.flags, ks.ana, ks.arena) m
            ⟨Nat.zero_le _, Nat.zero_le _, hsh.flags_len, hsh.ana_len, hsh.arena_len,
              by simpa using hcl.alen_le, fun _ hj => absurd hj (Nat.not_lt_zero _),
              fun _ _ => rfl,
              fun w hw => ⟨fun h => absurd (hcl.flags_clean w hw) h,
                fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩,
              fun _ hj => absurd hj (Nat.not_lt_zero _),
              by simp, fun _ _ _ => rfl, Or.inr hconfl_lt, hmA⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
