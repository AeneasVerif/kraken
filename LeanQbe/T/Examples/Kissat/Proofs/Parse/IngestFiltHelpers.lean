/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Parse.IngestHelpers

/-!
# Filter, Clearing & Exit Helpers for `kissat_parse_clause` (`Proofs.Parse.IngestFiltHelpers`)

Pure Loop-1 (`mark` clearing), Loop-2 (level-0 false-literal filtering), and unit/empty/clause
exit lemmas over `FullHdr` + `ArrVals` (`set_option framecalc.check true`, zero `Proof.*`
imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Dimacs

/-! ## 1. Loop-1 (`mark` Clearing) Invariants -/

/-- State invariant for Loop 1 clearing `vs.mark[tmp_lits[k]/2] := 0#8` for `k < cnt`. -/
public structure ClearMarksInv (cnt i mx : Nat) (tmp : List (BitVec 32))
    (mrk0 mrk : List (BitVec 8)) : Prop where
  hi : i ≤ cnt
  hmrk_len : mrk.length = mx
  hcleared : ∀ k < i, mrk[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8
  hsub_zero : ∀ v < mx, mrk0[v]?.getD 0#8 = 0#8 → mrk[v]?.getD 0#8 = 0#8

public theorem ingest_clear_init {cnt mx : Nat} {tmp : List (BitVec 32)}
    {mrk0 : List (BitVec 8)} (hmrk_len : mrk0.length = mx) :
    ClearMarksInv cnt 0 mx tmp mrk0 mrk0 :=
  { hi := Nat.zero_le _
    hmrk_len := hmrk_len
    hcleared := fun _ hk => absurd hk (Nat.not_lt_zero _)
    hsub_zero := fun _ _ h => h }

public theorem ingest_clear_step {cnt i mx : Nat} {tmp : List (BitVec 32)}
    {mrk0 mrk : List (BitVec 8)}
    (hcl : ClearMarksInv cnt i mx tmp mrk0 mrk)
    (hi_lt : i < cnt)
    (hidx_lt : (tmp[i]?.getD 0#32).toNat / 2 < mx) :
    ClearMarksInv cnt (i + 1) mx tmp mrk0 (mrk.set ((tmp[i]?.getD 0#32).toNat / 2) 0#8) :=
  { hi := hi_lt
    hmrk_len := by rw [List.length_set, hcl.hmrk_len]
    hcleared := fun k hk => by
      let idx := (tmp[i]?.getD 0#32).toNat / 2
      have hlen : idx < mrk.length := hcl.hmrk_len ▸ hidx_lt
      by_cases hki : k = i
      · subst hki; change (mrk.set idx 0#8)[idx]?.getD 0#8 = 0#8
        rw [List.getElem?_set_self hlen]; rfl
      · have hk' : k < i := by omega
        by_cases heq : (tmp[k]?.getD 0#32).toNat / 2 = idx
        · rw [heq]; change (mrk.set idx 0#8)[idx]?.getD 0#8 = 0#8
          rw [List.getElem?_set_self hlen]; rfl
        · rw [List.getElem?_set_ne (Ne.symm heq)]
          exact hcl.hcleared k hk'
    hsub_zero := fun v hv hz => by
      by_cases hvi : v = (tmp[i]?.getD 0#32).toNat / 2
      · subst hvi
        rw [List.getElem?_set_self (hcl.hmrk_len ▸ hidx_lt)]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hvi)]
        exact hcl.hsub_zero v hv hz }

public theorem ingest_mrk_zero_of_done {cnt mx : Nat} {tmp : List (BitVec 32)}
    {mrk0 mrk : List (BitVec 8)}
    (hcl : ClearMarksInv cnt cnt mx tmp mrk0 mrk)
    (honly : ∀ v < mx, mrk0[v]?.getD 0#8 ≠ 0#8 → ∃ k < cnt, (tmp[k]?.getD 0#32).toNat / 2 = v) :
    ∀ v < mx, mrk[v]?.getD 0#8 = 0#8 := by
  intro v hv
  by_cases hz : mrk0[v]?.getD 0#8 = 0#8
  · exact hcl.hsub_zero v hv hz
  · obtain ⟨k, hk, hdiv⟩ := honly v hv hz
    rw [← hdiv]
    exact hcl.hcleared k hk

/-! ## 2. Loop-2 (Level-0 False-Literal Filter) Invariants -/

private theorem list_take_succ_set_kept {α : Type} {xs : List α} {n : Nat} {v : α}
    (hn : n < xs.length) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ k => simp [List.take_succ_cons, ih (by simp at hn; omega)]

/-- State invariant for Loop 2 filtering false literals from `vs0_tmp[0..cnt)`. -/
public structure IngestFiltState (h : FullHdr) (vs0_tmp : List (BitVec 32))
    (cnt kept i : Nat) (vs : ArrVals) : Prop where
  bounds : ParseHdrBounds h
  lens : ArrLensOk h parseClauseArrs vs
  hcl0 : h.cur_level = 0#64
  hdm0 : h.dense_mode = 0#64
  h0_len : vs0_tmp.length = h.max_vars.toNat
  hcnt_le : cnt ≤ h.cur_vars.toNat
  hkept_le : kept ≤ i
  hi_le : i ≤ cnt
  h0_wf : ∀ j < cnt, (vs0_tmp[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  h0_nd : ((vs0_tmp.take cnt).map fun x => x.toNat / 2).Nodup
  hsuffix : ∀ j, i ≤ j → j < cnt → vs.tmp_lits[j]?.getD 0#32 = vs0_tmp[j]?.getD 0#32
  hkept_lt : ∀ k < kept, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  hkept_zero : ∀ k < kept, vs.values[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0#8
  hkept_from : ∀ k < kept, ∃ j < i, vs.tmp_lits[k]?.getD 0#32 = vs0_tmp[j]?.getD 0#32
  hkept_nd : ((vs.tmp_lits.take kept).map fun x => x.toNat / 2).Nodup
  hproc : ∀ j < i,
    let x := (vs0_tmp[j]?.getD 0#32).toNat
    (∃ k < kept, (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∨ vs.values[x]?.getD 0#8 = 0xFF#8

public theorem ingest_filt_init {h : FullHdr} {vs : ArrVals} {cnt : Nat}
    (hb : ParseHdrBounds h) (hl : ArrLensOk h parseClauseArrs vs)
    (hcl0 : h.cur_level = 0#64) (hdm0 : h.dense_mode = 0#64)
    (hcnt_le : cnt ≤ h.cur_vars.toNat)
    (h0_wf : ∀ j < cnt, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (h0_nd : ((vs.tmp_lits.take cnt).map fun x => x.toNat / 2).Nodup) :
    IngestFiltState h vs.tmp_lits cnt 0 0 vs :=
  { bounds := hb
    lens := hl
    hcl0 := hcl0
    hdm0 := hdm0
    h0_len := hl .tmp_lits (by decide)
    hcnt_le := hcnt_le
    hkept_le := Nat.le_refl 0
    hi_le := Nat.zero_le _
    h0_wf := h0_wf
    h0_nd := h0_nd
    hsuffix := fun _ _ _ => rfl
    hkept_lt := fun _ hk => absurd hk (Nat.not_lt_zero _)
    hkept_zero := fun _ hk => absurd hk (Nat.not_lt_zero _)
    hkept_from := fun _ hk => absurd hk (Nat.not_lt_zero _)
    hkept_nd := by simp
    hproc := fun _ hj => absurd hj (Nat.not_lt_zero _) }

private theorem nodup_getElem_ne {α : Type} : ∀ {xs : List α},
    xs.Nodup → ∀ {j i : Nat}, j ≠ i → (hj : j < xs.length) → (hi : i < xs.length) →
      xs[j] ≠ xs[i]
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, hij, _, _ => absurd rfl hij
  | _ :: xs, hnd, 0, i + 1, _, _, hi => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    intro h; rw [h] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.getElem_mem (by simp at hi; omega))
  | _ :: xs, hnd, j + 1, 0, _, hj, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    intro h; rw [← h] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.getElem_mem (by simp at hj; omega))
  | _ :: xs, hnd, j + 1, i + 1, hij, hj, hi =>
    nodup_getElem_ne (List.nodup_cons.mp hnd).2 (by omega)
      (by simp at hj; omega) (by simp at hi; omega)

public theorem ingest_filt_step_keep {h : FullHdr} {vs0_tmp : List (BitVec 32)}
    {cnt kept i : Nat} {vs : ArrVals} {lit : BitVec 32}
    (hfs : IngestFiltState h vs0_tmp cnt kept i vs)
    (hi_lt : i < cnt)
    (hlit_eq : lit = vs.tmp_lits[i]?.getD 0#32)
    (hval0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) :
    let vs' := { vs with tmp_lits := vs.tmp_lits.set kept lit }
    IngestFiltState h vs0_tmp cnt (kept + 1) (i + 1) vs' := by
  intro vs'
  have hcv_le_mx : h.cur_vars.toNat ≤ h.max_vars.toNat := hfs.bounds.dense.cur_vars_le
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hfs.lens .tmp_lits (by decide)
  have hkept_lt_cnt : kept < cnt := by have := hfs.hkept_le; omega
  have hkept_lt_len : kept < vs.tmp_lits.length := by have := hfs.hcnt_le; omega
  have hlit_0 : lit = vs0_tmp[i]?.getD 0#32 := hlit_eq.trans (hfs.hsuffix i (Nat.le_refl i) hi_lt)
  have hlit_wf : lit.toNat < 2 * h.cur_vars.toNat := hlit_0 ▸ hfs.h0_wf i hi_lt
  have hlen' : ArrLensOk h parseClauseArrs vs' := fun a ha => by
    have ha0 := hfs.lens a ha
    cases a <;>
      first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, expectedArrLen, vs'] at *
         simp [htmp_len])
  have hnotin : ∀ j < i, (vs0_tmp[j]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := by
    intro j hj hdiv
    rw [hlit_0] at hdiv
    have hnd := hfs.h0_nd
    have hc_len : cnt ≤ vs0_tmp.length := by
      have := hfs.h0_len; have := hfs.hcnt_le; omega
    have htake_len : ((vs0_tmp.take cnt).map fun x => x.toNat / 2).length = cnt := by
      simp [List.length_take, Nat.min_eq_left hc_len]
    have hj_lt : j < ((vs0_tmp.take cnt).map fun x => x.toNat / 2).length := by omega
    have hi_lt' : i < ((vs0_tmp.take cnt).map fun x => x.toNat / 2).length := by omega
    have hj_eq : ((vs0_tmp.take cnt).map fun x => x.toNat / 2)[j] =
        (vs0_tmp[j]?.getD 0#32).toNat / 2 := by
      have hj0 : j < vs0_tmp.length := by omega
      simp [List.getElem_take, List.getElem?_eq_getElem hj0]
    have hi_eq : ((vs0_tmp.take cnt).map fun x => x.toNat / 2)[i] =
        (vs0_tmp[i]?.getD 0#32).toNat / 2 := by
      have hi0 : i < vs0_tmp.length := by omega
      simp [List.getElem_take, List.getElem?_eq_getElem hi0]
    have hne := nodup_getElem_ne hnd (by omega) hj_lt hi_lt'
    rw [hj_eq, hi_eq] at hne
    exact hne hdiv
  refine
    { bounds := hfs.bounds
      lens := hlen'
      hcl0 := hfs.hcl0
      hdm0 := hfs.hdm0
      h0_len := hfs.h0_len
      hcnt_le := hfs.hcnt_le
      hkept_le := Nat.succ_le_succ hfs.hkept_le
      hi_le := hi_lt
      h0_wf := hfs.h0_wf
      h0_nd := hfs.h0_nd
      hsuffix := fun j hj1 hj2 => by
        dsimp only [vs']
        have hne : kept ≠ j := by have := hfs.hkept_le; omega
        rw [List.getElem?_set_ne hne]
        exact hfs.hsuffix j (by omega) hj2
      hkept_lt := fun k hk => by
        dsimp only [vs']
        by_cases hkk : k = kept
        · subst hkk; rw [List.getElem?_set_self hkept_lt_len, Option.getD_some]; exact hlit_wf
        · rw [List.getElem?_set_ne (Ne.symm hkk)]
          exact hfs.hkept_lt k (by omega)
      hkept_zero := fun k hk => by
        dsimp only [vs']
        by_cases hkk : k = kept
        · subst hkk; rw [List.getElem?_set_self hkept_lt_len, Option.getD_some]; exact hval0
        · rw [List.getElem?_set_ne (Ne.symm hkk)]
          exact hfs.hkept_zero k (by omega)
      hkept_from := fun k hk => by
        dsimp only [vs']
        by_cases hkk : k = kept
        · subst hkk; rw [List.getElem?_set_self hkept_lt_len, Option.getD_some]
          exact ⟨i, Nat.lt_succ_self i, hlit_0⟩
        · rw [List.getElem?_set_ne (Ne.symm hkk)]
          obtain ⟨j, hj, hjeq⟩ := hfs.hkept_from k (by omega)
          exact ⟨j, Nat.lt_succ_of_lt hj, hjeq⟩
      hkept_nd := by
        dsimp only [vs']
        change (((vs.tmp_lits.set kept lit).take (kept + 1)).map fun x => x.toNat / 2).Nodup
        rw [list_take_succ_set_kept hkept_lt_len, List.map_append, List.map_singleton,
          List.nodup_append]
        refine ⟨hfs.hkept_nd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb
        rw [List.mem_map] at ha
        obtain ⟨x, hx, hxd⟩ := ha
        rw [List.mem_iff_getElem] at hx
        obtain ⟨k, hk, hget⟩ := hx
        have hk_kept : k < kept := by simp [List.length_take] at hk; omega
        have hk_tmp : k < vs.tmp_lits.length := by omega
        have hx_eq : vs.tmp_lits[k]?.getD 0#32 = x := by
          rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some]
          simpa [List.getElem_take] using hget
        obtain ⟨j, hj, hjeq⟩ := hfs.hkept_from k hk_kept
        have hdiv : (vs0_tmp[j]?.getD 0#32).toNat / 2 = lit.toNat / 2 := by
          rw [← hjeq, hx_eq, hxd, ← heq]
        exact hnotin j hj hdiv
      hproc := fun j hj => by
        by_cases hji : j = i
        · subst hji
          left
          refine ⟨kept, Nat.lt_succ_self kept, ?_⟩
          dsimp only [vs']; rw [List.getElem?_set_self hkept_lt_len, Option.getD_some, hlit_0]
        · rcases hfs.hproc j (by omega) with ⟨k, hk, hkeq⟩ | hff
          · left
            refine ⟨k, Nat.lt_succ_of_lt hk, ?_⟩
            dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]; exact hkeq
          · right; exact hff }

public theorem ingest_filt_step_skip {h : FullHdr} {vs0_tmp : List (BitVec 32)}
    {cnt kept i : Nat} {vs : ArrVals}
    (hfs : IngestFiltState h vs0_tmp cnt kept i vs)
    (hi_lt : i < cnt)
    (hff : vs.values[(vs.tmp_lits[i]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    IngestFiltState h vs0_tmp cnt kept (i + 1) vs :=
  { bounds := hfs.bounds
    lens := hfs.lens
    hcl0 := hfs.hcl0
    hdm0 := hfs.hdm0
    h0_len := hfs.h0_len
    hcnt_le := hfs.hcnt_le
    hkept_le := Nat.le_trans hfs.hkept_le (Nat.le_succ i)
    hi_le := hi_lt
    h0_wf := hfs.h0_wf
    h0_nd := hfs.h0_nd
    hsuffix := fun j hj1 hj2 => hfs.hsuffix j (by omega) hj2
    hkept_lt := hfs.hkept_lt
    hkept_zero := hfs.hkept_zero
    hkept_from := fun k hk =>
      let ⟨j, hj, hjeq⟩ := hfs.hkept_from k hk
      ⟨j, Nat.lt_succ_of_lt hj, hjeq⟩
    hkept_nd := hfs.hkept_nd
    hproc := fun j hj => by
      by_cases hji : j = i
      · subst hji
        right
        rwa [← hfs.hsuffix j (Nat.le_refl j) hi_lt]
      · exact hfs.hproc j (by omega) }

/-! ## 3. CNF, Witness, Filter-Done & Unit/Clause Exit Helpers -/

private theorem kissatLitToDimacsLiteral_inj {a b : Nat}
    (h : kissatLitToDimacsLiteral a = kissatLitToDimacsLiteral b) : a = b := by
  unfold kissatLitToDimacsLiteral litVar litSign at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp_all <;> omega

private theorem map_kissatLit_inj {xs ys : List Nat}
    (h : xs.map kissatLitToDimacsLiteral = ys.map kissatLitToDimacsLiteral) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [kissatLitToDimacsLiteral_inj h.1, ih h.2]

private theorem cnfOfClauses_cons_entails {c : List Nat} {F_cur : List (List Nat)} :
    (cnfOfClauses (c :: F_cur)).Entails (cnfOfClauses F_cur) := by
  rw [CNF.entails_def]
  intro α hsat
  rw [cnf_sat_cnfOfClauses_iff] at hsat ⊢
  intro cl hcl
  exact hsat cl (List.mem_cons_of_mem _ hcl)

private theorem watchSliceOk_add_clause {c : List Nat} {F_cur : List (List Nat)}
    {cur_vars alen : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cur_vars alen ar wstk lit p rem) :
    WatchSliceOk (c :: F_cur) cur_vars alen ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih =>
    exact .bin hp hf hne hlt (CNF.entails_clause_trans cnfOfClauses_cons_entails hent) ih
  | large hp1 hp2 hf hlt href _ ih => exact .large hp1 hp2 hf hlt href ih

private theorem coreWitnessInv_add_clause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {c : List Nat} {h : FullHdr} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) (hdm0 : h.dense_mode = 0#64)
    (hcl_lt : ∀ l ∈ c, l < 2 * h.cur_vars.toNat)
    (hF0_ent : F0.Entails (cnfOfClauses F_cur))
    (hcl_ent : F0.EntailsClause (cnfClause c)) :
    CoreWitnessInv F0 (c :: F_cur) h vs ∧ F0.Entails (cnfOfClauses (c :: F_cur)) := by
  have hF0_new : F0.Entails (cnfOfClauses (c :: F_cur)) :=
    ing_cnf_entails_cnfOfClauses_cons hF0_ent hcl_ent
  have hvb_new : VarsBounded h.cur_vars.toNat (c :: F_cur) := by
    intro cl hcl l hl
    rcases List.mem_cons.mp hcl with rfl | hmem
    · have := hcl_lt l hl; unfold litVar; omega
    · exact hw.ext_sound.1 cl hmem l hl
  have hw_mode : ModeWatchesInv (c :: F_cur) h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hw.watches
    unfold ModeWatchesInv at hmw ⊢
    simp only [hdm0, ↓reduceIte] at hmw ⊢
    exact ⟨hmw.layout, fun l hl => watchSliceOk_add_clause (hmw.slices l hl)⟩
  refine ⟨?_, hF0_new⟩
  exact
    { ext_sound := ⟨hvb_new, fun hu => CNF.unsat_of_entails_unsat hu hF0_new⟩
      inconsistent_sound := fun hinc =>
        CNF.unsat_of_entails_unsat (hw.inconsistent_sound hinc) cnfOfClauses_cons_entails
      arena :=
        { len_ok := hw.arena.len_ok
          refs_wf := hw.arena.refs_wf
          shrk_term := hw.arena.shrk_term
          lits_lt := hw.arena.lits_lt
          entails := fun r hr hg =>
            CNF.entails_clause_trans cnfOfClauses_cons_entails (hw.arena.entails r hr hg) }
      watches := hw_mode
      cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_true_iff := hw.vals_true_iff
      vals_false_iff := hw.vals_false_iff
      lvl_le := hw.lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      level0_sound := fun i hi hl0 =>
        CNF.entails_clause_trans cnfOfClauses_cons_entails (hw.level0_sound i hi hl0)
      trail_pos_inv := hw.trail_pos_inv
      level0_rsn_none := hw.level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt
      frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt
      reason_inv := fun idx hidx hrsn => by
        dsimp only
        have hri := hw.reason_inv idx hidx hrsn
        dsimp only at hri
        split at hri <;> rename_i h1 <;> split <;> rename_i h2
        · exact ⟨hri.1, CNF.entails_clause_trans cnfOfClauses_cons_entails hri.2.1, hri.2.2⟩
        · exact absurd h1 h2
        · exact absurd h2 h1
        · exact hri
      reason_lit_mem := hw.reason_lit_mem }

public theorem ingest_level0_false_entails_neg {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) (hcl0 : h.cur_level = 0#64)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hvf : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  obtain ⟨i, hi, hi_eq⟩ := (hw.vals_false_iff l hl).mp hvf
  have hlvl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    have := hw.lvl_le i hi
    have hcl0n : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
    omega
  have hent := hw.level0_sound i hi hlvl0
  rwa [hi_eq] at hent

public theorem ingest_clause_common {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut : Bool}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (hcvb : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hF_ent : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur)) :
    let tum := decide (h0.d.mv.toNat < h0.extend_cap.toNat)
    let cl := CNF.Clause.ofLiterals (acc.reverse.map kissatLitToDimacsLiteral)
    let π := tumblePi tum vs.frame_dec
    (∀ lit ∈ cl.literals, 1 ≤ lit.fst) ∧
    TumbleCovers tum vs.frame_dec (shiftDownCnf (accCnf.add cl)) ∧
    CnfVarsLt h0.d.mv.toNat (shiftDownCnf (accCnf.add cl)) ∧
    (CNF.relabel π (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur) ∧
    (CNF.relabel π (shiftDownCnf (accCnf.add cl))).EntailsClause
      (cnfClause (acc.reverse.map (tumbleLit tum vs.frame_dec))) := by
  intro tum cl π
  have hlits_ge1 : ∀ lit ∈ cl.literals, 1 ≤ lit.fst := by
    intro lit hmem
    simp only [cl, CNF.Clause.literals_ofLiterals, List.mem_map] at hmem
    obtain ⟨u, _, rfl⟩ := hmem
    simp [kissatLitToDimacsLiteral]
  have hcov' : TumbleCovers tum vs.frame_dec (shiftDownCnf (accCnf.add cl)) := by
    simpa only [cl, List.map_reverse] using
      tumbleCovers_add_clause hcs.hcov (fun ht l hl => hcs.hacc_map ht l (List.mem_reverse.mp hl))
  have hcvb' : CnfVarsLt h0.d.mv.toNat (shiftDownCnf (accCnf.add cl)) := by
    simpa only [cl, List.map_reverse] using
      cnfVarsLt_add_clause hcvb (fun l hl => hcs.hacc_pos l (List.mem_reverse.mp hl))
  have hadd_ent : (CNF.relabel π (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur) :=
    ing_cnf_entails_trans (ing_cnf_relabel_entails_mono (ing_shiftDownCnf_entails_add accCnf cl))
      (hcs.hrel_eq ▸ hF_ent)
  have hcl_ent : (CNF.relabel π (shiftDownCnf (accCnf.add cl))).EntailsClause
      (cnfClause (acc.reverse.map (tumbleLit tum vs.frame_dec))) := by
    have h1 : (CNF.relabel π (shiftDownCnf (accCnf.add cl))).EntailsClause
        (CNF.Clause.relabel π (shiftDownClause cl)) := by
      have hs := shiftDownCnf_entails_added accCnf cl
      rw [CNF.entails_clause_def] at hs ⊢
      intro α hsat
      rw [CNF.sat_def, CNF.eval_relabel, ← CNF.sat_def] at hsat
      rw [CNF.Clause.sat_def, CNF.Clause.eval_relabel, ← CNF.Clause.sat_def]
      exact hs (α ∘ π) hsat
    have h2 : CNF.Clause.relabel π (shiftDownClause cl) =
        cnfClause (acc.reverse.map (tumbleLit tum vs.frame_dec)) := by
      simp only [cl]; exact cnfClause_relabel_eq
    rwa [h2] at h1
  exact ⟨hlits_ge1, hcov', hcvb', hadd_ent, hcl_ent⟩

public theorem ingest_singleton_acc {acc : List Nat} {l : Nat}
    (h : CNF.Clause.ofLiterals (acc.reverse.map kissatLitToDimacsLiteral) =
      CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l]) :
    acc = [l] := by
  have h1 := congrArg CNF.Clause.literals h
  simp only [CNF.Clause.literals_ofLiterals] at h1
  have h2 : acc.reverse = [l] :=
    map_kissatLit_inj (by simpa only [List.map_cons, List.map_nil] using h1)
  simpa using congrArg List.reverse h2

public theorem ingest_singleton_tmp0 {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs) :
    taut = false ∧ cnt.toNat = 1 ∧
    (vs.tmp_lits[0]?.getD 0#32).toNat =
      tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l := by
  have htf : taut = false := by
    cases ht : taut
    · rfl
    · have := hcs.htaut_len ht; simp at this
  have hle : cnt.toNat ≤ 1 := by simpa using hcs.hcnt_le_acc
  obtain ⟨k, hk, hkeq⟩ := hcs.htmp_cov htf l List.mem_cons_self
  have hcnt1 : cnt.toNat = 1 := by omega
  have hk0 : k = 0 := by omega
  subst hk0
  exact ⟨htf, hcnt1, hkeq⟩

public theorem ingest_taut_unit0 {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs) :
    taut = false :=
  (ingest_singleton_tmp0 hcs).1

public theorem ingest_sat_unit_absurd {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs)
    (hl_lt : l < 2 * h0.d.mv.toNat) (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hu0 : TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values)
    (hvt : vs.values[(vs.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hvext : vext[l]?.getD 0#8 = 0#8 ∨ vext[l]?.getD 0#8 = 0xFF#8) :
    False := by
  obtain ⟨_, _, htmp0⟩ := ingest_singleton_tmp0 hcs
  obtain ⟨hr, _⟩ := hcs.hval_rel vext hvl hr0 hu0
  have hrel := hr l hl_lt
  have hmap : ¬(decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true ∧
      vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) := by
    rintro ⟨ht, heq⟩
    exact hcs.hacc_map ht l List.mem_cons_self heq
  simp only [hmap, ↓reduceIte, ← htmp0, hvt] at hrel
  cases hvext with
  | inl hv0 => rw [hv0] at hrel; cases hrel
  | inr hvff => rw [hvff] at hrel; cases hrel

public theorem ingest_val_zero_of_vext {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs)
    (hl_lt : l < 2 * h0.d.mv.toNat) (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hu0 : TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values)
    (hvext0 : vext[l]?.getD 0#8 = 0#8) :
    vs.values[(vs.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0#8 := by
  obtain ⟨_, _, htmp0⟩ := ingest_singleton_tmp0 hcs
  obtain ⟨hr, _⟩ := hcs.hval_rel vext hvl hr0 hu0
  have hrel := hr l hl_lt
  have hmap : ¬(decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true ∧
      vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) := by
    rintro ⟨ht, heq⟩; exact hcs.hacc_map ht l List.mem_cons_self heq
  simp only [hmap, ↓reduceIte, ← htmp0, hvext0] at hrel
  exact hrel.symm

public theorem ingest_val_false_of_vext {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs)
    (hl_lt : l < 2 * h0.d.mv.toNat) (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hu0 : TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values)
    (hvextf : vext[l]?.getD 0#8 = 0xFF#8) :
    vs.values[(vs.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  obtain ⟨_, _, htmp0⟩ := ingest_singleton_tmp0 hcs
  obtain ⟨hr, _⟩ := hcs.hval_rel vext hvl hr0 hu0
  have hrel := hr l hl_lt
  have hmap : ¬(decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true ∧
      vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) := by
    rintro ⟨ht, heq⟩; exact hcs.hacc_map ht l List.mem_cons_self heq
  simp only [hmap, ↓reduceIte, ← htmp0, hvextf] at hrel
  exact hrel.symm

public theorem ingest_empty_unit0_absurd {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs1 vs2 : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs1)
    (hfs : IngestFiltState h vs1.tmp_lits cnt.toNat 0 cnt.toNat vs2)
    (hl_lt : l < 2 * h0.d.mv.toNat) (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hu0 : TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values)
    (hvals2 : vs2.values = vs1.values)
    (hvext0 : vext[l]?.getD 0#8 = 0#8) :
    False := by
  obtain ⟨_, hcnt1, _⟩ := ingest_singleton_tmp0 hcs
  have h0_lt : 0 < cnt.toNat := by omega
  rcases hfs.hproc 0 h0_lt with ⟨k, hk, _⟩ | hff
  · omega
  · have hv0 := ingest_val_zero_of_vext hcs hl_lt hvl hr0 hu0 hvext0
    rw [hvals2, hv0] at hff
    cases hff

public theorem ingest_unit_false_absurd {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs1 vs2 : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {kept : Nat} {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs1)
    (hfs : IngestFiltState h vs1.tmp_lits cnt.toNat kept cnt.toNat vs2)
    (hl_lt : l < 2 * h0.d.mv.toNat) (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hu0 : TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values)
    (hvals2 : vs2.values = vs1.values)
    (hkept_pos : 0 < kept)
    (hvextf : vext[l]?.getD 0#8 = 0xFF#8) :
    False := by
  obtain ⟨_, hcnt1, _⟩ := ingest_singleton_tmp0 hcs
  have hk0 := hfs.hkept_zero 0 hkept_pos
  obtain ⟨j, hj, hjeq⟩ := hfs.hkept_from 0 hkept_pos
  have hj0 : j = 0 := by omega
  subst hj0
  have hvff := ingest_val_false_of_vext hcs hl_lt hvl hr0 hu0 hvextf
  rw [hjeq, hvals2, hvff] at hk0
  cases hk0

public theorem ingest_take_one_eq {xs : List (BitVec 32)} (h : 0 < xs.length) :
    (xs.take 1).map BitVec.toNat = [(xs[0]?.getD 0#32).toNat] := by
  cases xs with
  | nil => simp at h
  | cons x _ => simp

public theorem ingest_filt_done_entails {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs1 vs2 : ArrVals} {acc : List Nat} {cnt : BitVec 32} {kept : Nat}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt false h vs1)
    (hfs : IngestFiltState h vs1.tmp_lits cnt.toNat kept cnt.toNat vs2)
    (hw2 : CoreWitnessInv
      (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs1.frame_dec)
        (shiftDownCnf accCnf))
      F_cur h vs2)
    (hcvb : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hF_ent : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur)) :
    let tum := decide (h0.d.mv.toNat < h0.extend_cap.toNat)
    let cl := CNF.Clause.ofLiterals (acc.reverse.map kissatLitToDimacsLiteral)
    let F0' := CNF.relabel (tumblePi tum vs1.frame_dec) (shiftDownCnf (accCnf.add cl))
    F0'.EntailsClause (cnfClause ((vs2.tmp_lits.take kept).map BitVec.toNat)) := by
  intro tum cl F0'
  obtain ⟨_, _, _, hadd_ent, hcl_ent⟩ := ingest_clause_common hcs hcvb hF_ent
  refine entails_of_mem_or_false hcl_ent fun tl htl => ?_
  rw [List.mem_map] at htl
  obtain ⟨u, hu_rev, rfl⟩ := htl
  have hu := List.mem_reverse.mp hu_rev
  obtain ⟨k, hk_cnt, hk_eq⟩ := hcs.htmp_cov rfl u hu
  rcases hfs.hproc k hk_cnt with ⟨k', hk', hk'_eq⟩ | hff
  · left
    rw [List.mem_map]
    refine ⟨vs2.tmp_lits[k']?.getD 0#32, ?_, by rw [hk'_eq, hk_eq]⟩
    have hk'_len : k' < (vs2.tmp_lits.take kept).length := by
      have hlen : vs2.tmp_lits.length = h.max_vars.toNat := hfs.lens .tmp_lits (by decide)
      have := hfs.bounds.dense.cur_vars_le; have := hfs.hcnt_le; have := hfs.hkept_le
      simp [List.length_take]; omega
    rw [List.mem_iff_getElem]
    refine ⟨k', hk'_len, ?_⟩
    have hk'_l : k' < vs2.tmp_lits.length := by
      have hlen : vs2.tmp_lits.length = h.max_vars.toNat := hfs.lens .tmp_lits (by decide)
      have := hfs.bounds.dense.cur_vars_le; have := hfs.hcnt_le; have := hfs.hkept_le; omega
    simp [List.getElem_take, List.getElem?_eq_getElem hk'_l]
  · right
    have hlt_cv := (hcs.htmp_wf k hk_cnt).1
    rw [hk_eq] at hlt_cv hff
    have hneg := ingest_level0_false_entails_neg hw2 hfs.hcl0 hlt_cv hff
    exact CNF.entails_clause_trans hadd_ent hneg

public theorem ingest_exit_keep_Fcur {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {tum : Bool} {fd : List (BitVec 32)} {cl : CNF.Clause Nat}
    {h : FullHdr} {vs : ArrVals}
    (hsp : ParseSparseInvW (CNF.relabel (tumblePi tum fd) (shiftDownCnf accCnf)) F_cur h vs)
    (hF_ent : (CNF.relabel (tumblePi tum fd) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur)) :
    ParseSparseInvW (CNF.relabel (tumblePi tum fd) (shiftDownCnf (accCnf.add cl))) F_cur h vs ∧
    (CNF.relabel (tumblePi tum fd) (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur) :=
  have hent := cnf_relabel_add_entails (tumblePi tum fd) accCnf cl
  ⟨parseSparseInvW_weaken_F0 hent hsp, ing_cnf_entails_trans hent hF_ent⟩

public theorem ingest_add_cl_pre {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {tum : Bool} {fd : List (BitVec 32)} {cl : CNF.Clause Nat}
    {h : FullHdr} {vs : ArrVals} {kept : Nat}
    (hb : ParseHdrBounds h) (hl : ArrLensOk h parseClauseArrs vs)
    (hsp : ParseSparseInvW (CNF.relabel (tumblePi tum fd) (shiftDownCnf accCnf)) F_cur h vs)
    (hF_ent : (CNF.relabel (tumblePi tum fd) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hc_lt : ∀ l ∈ (vs.tmp_lits.take kept).map BitVec.toNat, l < 2 * h.cur_vars.toNat)
    (hc_ent : (CNF.relabel (tumblePi tum fd) (shiftDownCnf (accCnf.add cl))).EntailsClause
      (cnfClause ((vs.tmp_lits.take kept).map BitVec.toNat))) :
    let c := (vs.tmp_lits.take kept).map BitVec.toNat
    let F0' := CNF.relabel (tumblePi tum fd) (shiftDownCnf (accCnf.add cl))
    ParseHdrBounds h ∧ ArrLensOk h parseClauseArrs vs ∧
    CoreWitnessInv F0' (c :: F_cur) h vs ∧
    F0'.Entails (cnfOfClauses (c :: F_cur)) ∧
    (cnfOfClauses (c :: F_cur)).EntailsClause (cnfClause c) := by
  intro c F0'
  have hent_0 : F0'.Entails (CNF.relabel (tumblePi tum fd) (shiftDownCnf accCnf)) :=
    cnf_relabel_add_entails (tumblePi tum fd) accCnf cl
  have hw_weak : CoreWitnessInv F0' F_cur h vs :=
    (parseSparseInvW_weaken_F0 hent_0 hsp).witness
  obtain ⟨hw', hF'⟩ :=
    coreWitnessInv_add_clause hw_weak hsp.dense_zero hc_lt
      (ing_cnf_entails_trans hent_0 hF_ent) hc_ent
  have hc_self : (cnfOfClauses (c :: F_cur)).EntailsClause (cnfClause c) := by
    rw [CNF.entails_clause_def]
    intro α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hsat
    exact hsat c List.mem_cons_self
  exact ⟨hb, hl, hw', hF', hc_self⟩

public theorem ingest_exit_ge2 {F0' : CNF Nat} {F_cur' : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw' : CoreWitnessInv F0' F_cur' h' vs')
    (hcl0' : h'.cur_level = 0#64)
    (hmrk' : vs'.mark = vs.mark) (hlmrk' : vs'.lit_mark = vs.lit_mark)
    (hmrk0 : ParseMarksZero h vs.mark vs.lit_mark)
    (hcfg : h.CfgEq h')
    (han' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hrefs : ∀ ref ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      ref ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat)
    (hll0 : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hll_eq : vs'.last_learned = vs.last_learned)
    (hext_le' : h'.extend_len.toNat ≤ h'.extend_cap.toNat)
    (hdm0' : h'.dense_mode = 0#64) :
    ParseSparseInvW F0' F_cur' h' vs' := by
  have hmx_eq : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  refine
    { witness := hw'
      cur_level_zero := hcl0'
      marks_clear := ⟨fun v hv => by rw [hmrk']; exact hmrk0.1 v (hmx_eq ▸ hv),
                      fun l hl => by rw [hlmrk']; exact hmrk0.2 l (hmx_eq ▸ hl)⟩
      arena_nodup := han'
      last_learned := fun i hi => by
        rw [hll_eq]
        rcases hll0 i hi with hff | href
        · exact Or.inl hff
        · exact Or.inr (hrefs _ href)
      extend_len_le := hext_le'
      dense_zero := hdm0' }

public theorem ingest_unit_rel_post {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {acc : List Nat} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {vext : List (BitVec 8)} {lit : BitVec 32}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h1 vs1)
    (hl_lt : l < 2 * h0.d.mv.toNat)
    (hl_map : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true →
      vs1.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hilit : lit.toNat =
      tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs1.frame_dec l)
    (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hvals_len : vs1.values.length = 2 * h0.max_vars.toNat)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hu0 : TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values) :
    let tum := decide (h0.d.mv.toNat < h0.extend_cap.toNat)
    let vals2 := (vs1.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
    TumbleValsRel tum h0.d.mv.toNat vs1.frame_dec ((vext.set l 1#8).set (l ^^^ 1) 0xFF#8) vals2 ∧
    TumbleUnusedZero tum h0.d.mv.toNat h1.extend_len.toNat vals2 := by
  intro tum vals2
  obtain ⟨hr1, hu1⟩ := hcs.hval_rel vext hvl hr0 hu0
  have hmv_lt : h0.d.mv.toNat < 2 ^ 28 := hcs.hd_mv ▸ hcs.bounds.mv_lt
  have hmx_eq : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcs.pres.cfg
  have hmv_le_mx : h0.d.mv.toNat ≤ h0.max_vars.toNat :=
    hcs.hd_mv ▸ hmx_eq ▸ hcs.bounds.mv_le_max
  have hlit_lt_cv : lit.toNat < 2 * h1.cur_vars.toNat := by
    rw [hilit, hcs.hcv]; simpa using tumbleLit_lt_cv hcs.htm hl_lt hl_map
  have hcv_le_mv := ingest_cs_cur_vars_le_mv hcs
  have hlit_lt_vals : lit.toNat < vs1.values.length := by omega
  have hlitn_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := tum_nat_xor1_div2 lit.toNat
  have hln_div : (l ^^^ 1) / 2 = l / 2 := tum_nat_xor1_div2 l
  have hm1 := Nat.div_add_mod (lit.toNat ^^^ 1) 2
  have hm1' : (lit.toNat ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm2 := Nat.div_add_mod (l ^^^ 1) 2
  have hm2' : (l ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlitn_lt_vals : lit.toNat ^^^ 1 < vs1.values.length := by omega
  have hln_lt : l ^^^ 1 < 2 * h0.d.mv.toNat := by omega
  have hln_ne : l ^^^ 1 ≠ l := fun h => by
    have hmod := congrArg (· % 2) h
    have hx := congrArg (· % 2) (litNeg_eq l); unfold litNeg at hx
    split at hx <;> omega
  have hlitn_ne : lit.toNat ^^^ 1 ≠ lit.toNat := fun h => by
    have hmod := congrArg (· % 2) h
    have hx := congrArg (· % 2) (litNeg_eq lit.toNat); unfold litNeg at hx
    split at hx <;> omega
  have hlitn_eq : lit.toNat ^^^ 1 = tumbleLit tum vs1.frame_dec (l ^^^ 1) := by
    rw [tumbleLit_xor1, hilit]
  have hvals_rel' : TumbleValsRel tum h0.d.mv.toNat vs1.frame_dec
      ((vext.set l 1#8).set (l ^^^ 1) 0xFF#8) vals2 := by
    intro u hu_lt
    by_cases h1 : u = l ^^^ 1
    · subst u
      rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
      have hm : ¬(tum = true ∧ vs1.frame_dec[(l ^^^ 1) / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :=
        fun ⟨ht, heq⟩ => hl_map ht (by rwa [← hln_div])
      simp only [hm, ↓reduceIte, ← hlitn_eq]
      dsimp only [vals2]
      rw [List.getElem?_set_self (by rw [List.length_set]; exact hlitn_lt_vals), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : u = l
      · subst u
        rw [List.getElem?_set_self (by omega), Option.getD_some]
        have hm : ¬(tum = true ∧ vs1.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :=
          fun ⟨ht, heq⟩ => hl_map ht heq
        simp only [hm, ↓reduceIte]
        rw [show tumbleLit tum vs1.frame_dec l = lit.toNat from hilit.symm]
        dsimp only [vals2]
        rw [List.getElem?_set_ne hlitn_ne, List.getElem?_set_self hlit_lt_vals, Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm h2)]
        have hr_u := hr1 u hu_lt
        rw [hr_u]
        split <;> rename_i hmap
        · rfl
        · have huv_ne : u / 2 ≠ l / 2 := by omega
          have htu_ne : tumbleLit tum vs1.frame_dec u / 2 ≠ lit.toNat / 2 := by
            rw [hilit, tumbleLit_div2, tumbleLit_div2]
            by_cases htum : tum = true
            · have htum_lt : h0.d.mv.toNat < h0.extend_cap.toNat := by simpa [tum] using htum
              have htm' := hcs.htm htum
              have hfd_ne : vs1.frame_dec[u / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
                fun h => hmap ⟨htum, h⟩
              unfold tumblePi
              simp only [htum, ↓reduceIte]
              intro heq
              simp only [htum_lt] at heq
              exact huv_ne (htm'.2.2.2 (u / 2) (by omega) (l / 2) (by omega)
                (BitVec.eq_of_toNat_eq heq) hfd_ne)
            · have htumf : tum = false := Bool.eq_false_iff.mpr htum
              unfold tumblePi
              simp only [htumf, Bool.false_eq_true, ↓reduceIte]
              intro heq
              have htum_nlt : ¬(h0.d.mv.toNat < h0.extend_cap.toNat) := by
                simpa [tum] using htum
              simp only [htum_nlt] at heq
              exact huv_ne heq
          have hmt := Nat.div_add_mod (tumbleLit tum vs1.frame_dec u) 2
          have hmt' : tumbleLit tum vs1.frame_dec u % 2 < 2 := Nat.mod_lt _ (by decide)
          have hml := Nat.div_add_mod lit.toNat 2
          have hml' : lit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
          have hne_tu1 : lit.toNat ^^^ 1 ≠ tumbleLit tum vs1.frame_dec u := by omega
          have hne_tu0 : lit.toNat ≠ tumbleLit tum vs1.frame_dec u := by omega
          dsimp only [vals2]
          rw [List.getElem?_set_ne hne_tu1, List.getElem?_set_ne hne_tu0]
  refine ⟨hvals_rel', ?_⟩
  intro ht u hu_lo hu_hi
  have hlt_cv : lit.toNat / 2 < h1.extend_len.toNat := by
    have h1cv := hcs.hcv
    have ht_lt : h0.d.mv.toNat < h0.extend_cap.toNat := by simpa [tum] using ht
    simp only [ht_lt, ↓reduceIte] at h1cv
    omega
  have hml := Nat.div_add_mod lit.toNat 2
  have hml' : lit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hne_u1 : lit.toNat ^^^ 1 ≠ u := by omega
  have hne_u0 : lit.toNat ≠ u := by omega
  have hu_0 := hu1 ht u hu_lo hu_hi
  dsimp only [vals2]
  rw [List.getElem?_set_ne hne_u1, List.getElem?_set_ne hne_u0]
  exact hu_0

public theorem ingest_activateCall_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hbh : ParseClauseBodyHdrPres h h')
    (hd : h'.d = h.d) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hel : h'.extend_len = h.extend_len)
    (hb : ParseHdrBounds h) (_hlens : ArrLensOk h parseClauseArrs vs)
    (hsp : ParseSparseInvW F0 F_cur h vs)
    (hlens' : ArrLensOk h' parseClauseArrs vs')
    (hnact : ∀ a, a ∈ parseClauseArrs → a ∉ activateArrs → a ≠ .phases → a ≠ .wsort →
      vs' a = vs a) :
    h.CfgEq h' ∧ ParseClauseBodyHdrPres h h' ∧ ParseHdrBounds h' ∧
    ArrLensOk h' parseClauseArrs vs' ∧ ParseSparseInvW F0 F_cur h' vs' ∧
    vs'.tmp_lits = vs.tmp_lits ∧ vs'.values = vs.values ∧ vs'.frame_dec = vs.frame_dec := by
  have hcfg : h.CfgEq h' := hbh.cfg
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hdb' : DenseHdrBounds h' :=
    denseHdrBounds_congr_hdr hb.dense hcfg hcv hal hwl hte hbh.propagated
  have hb' : ParseHdrBounds h' :=
    { dense := hdb'
      mv_lt := hd ▸ hb.mv_lt
      mv_le_max := hd ▸ hmax ▸ hb.mv_le_max
      nc_lt := hd ▸ hb.nc_lt
      delayed_cap_lt := hdc ▸ hb.delayed_cap_lt
      extend_cap_lt := hec ▸ hb.extend_cap_lt
      extend_len_le := hel ▸ hec ▸ hb.extend_len_le
      tmp_len_le := hbh.tmp_len ▸ hmax ▸ hb.tmp_len_le }
  have hval : vs'.values = vs.values :=
    hnact .values (by decide) (by decide) (by decide) (by decide)
  have hfd : vs'.frame_dec = vs.frame_dec :=
    hnact .frame_dec (by decide) (by decide) (by decide) (by decide)
  have htmp : vs'.tmp_lits = vs.tmp_lits :=
    hnact .tmp_lits (by decide) (by decide) (by decide) (by decide)
  have hw_v : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := vs')
      hval
      (hnact .level (by decide) (by decide) (by decide) (by decide))
      (hnact .reason (by decide) (by decide) (by decide) (by decide))
      (hnact .trail (by decide) (by decide) (by decide) (by decide))
      (hnact .trail_pos (by decide) (by decide) (by decide) (by decide))
      (hnact .frame_trail (by decide) (by decide) (by decide) (by decide))
      (hnact .watch_vec (by decide) (by decide) (by decide) (by decide))
      (hnact .arena (by decide) (by decide) (by decide) (by decide))
      (hnact .watch_stk (by decide) (by decide) (by decide) (by decide))
      hsp.witness
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_congr_hdr hw_v hcv hal hwl hte hbh.cur_level hbh.dense_mode hbh.inconsistent
  have hmrk : vs'.mark = vs.mark := hnact .mark (by decide) (by decide) (by decide) (by decide)
  have hlmt : vs'.lit_mark = vs.lit_mark :=
    hnact .lit_mark (by decide) (by decide) (by decide) (by decide)
  have harn : vs'.arena = vs.arena := hnact .arena (by decide) (by decide) (by decide) (by decide)
  have hll : vs'.last_learned = vs.last_learned :=
    hnact .last_learned (by decide) (by decide) (by decide) (by decide)
  have hsp' : ParseSparseInvW F0 F_cur h' vs' :=
    { witness := hw'
      cur_level_zero := hbh.cur_level.trans hsp.cur_level_zero
      marks_clear := ⟨hmax ▸ hmrk ▸ hsp.marks_clear.1, hmax ▸ hlmt ▸ hsp.marks_clear.2⟩
      arena_nodup := hal ▸ harn ▸ hsp.arena_nodup
      last_learned := hal ▸ harn ▸ hll ▸ hsp.last_learned
      extend_len_le := hb'.extend_len_le
      dense_zero := hbh.dense_mode.trans hsp.dense_zero }
  exact ⟨hcfg, hbh, hb', hlens', hsp', htmp, hval, hfd⟩

public theorem ingest_activateHdr_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs_act : ArrVals}
    (unass ql qf qcs qsi qss hl : BitVec 64)
    (hb : ParseHdrBounds h) (hlens : ArrLensOk h parseClauseArrs vs)
    (hsp : ParseSparseInvW F0 F_cur h vs)
    (hact_lens : ArrLensOk (activateHdr h unass ql qf qcs qsi qss hl) activateArrs vs_act) :
    let h' := activateHdr h unass ql qf qcs qsi qss hl
    let vs' := mergeArrVals activateArrs vs_act vs
    h.CfgEq h' ∧ ParseClauseHdrPres h h' ∧ ParseHdrBounds h' ∧
    ArrLensOk h' parseClauseArrs vs' ∧ ParseSparseInvW F0 F_cur h' vs' ∧
    vs'.tmp_lits = vs.tmp_lits ∧ vs'.values = vs.values ∧ vs'.frame_dec = vs.frame_dec := by
  intro h' vs'
  have hbh : ParseClauseBodyHdrPres h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcall := ingest_activateCall_pres hbh rfl rfl rfl rfl rfl rfl hb hlens hsp
    (arrLensOk_merge_sub rfl hact_lens hlens) (fun _ _ hna _ _ => mergeArrVals_not_mem hna)
  have hpres : ParseClauseHdrPres h h' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hcall.1, hpres, hcall.2.2⟩

/-! ## 4. Read-Loop State Packaging (`IngestReadInv` & `IngestAfterReadInv`) -/

/-- Pure Loop-0 invariant pairing `IngestClauseState` with DIMACS `parseClauseAux` cursor state. -/
public structure IngestReadInv (accCnf : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8)
    (i0 : Nat) (acc : List Nat) (cnt : BitVec 32) (taut : Bool) (i : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs
  hi0_le : i0 ≤ i
  hi_le : i ≤ cnfBytes.length
  hd_cur : h.d.cur = cnf_ptr + BitVec.ofNat 64 i
  hpca : parseClauseAux (cnfBytes.length - i + 1) h0.d.mv.toNat
    (acc.map kissatLitToDimacsLiteral) (cnfBytes.drop i) =
    parseClause h0.d.mv.toNat (cnfBytes.drop i0)

/-- Post-Loop-0 state when `kissat_next_lit` returns `endClause` (`0` terminator). -/
public structure IngestAfterReadInv (accCnf : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (cnfBytes : List UInt8) (i0 j : Nat)
    (cl : CNF.Clause Nat) (rest : List UInt8) (acc : List Nat) (cnt : BitVec 32)
    (taut : Bool) (h : FullHdr) (vs : ArrVals) : Prop where
  hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs
  hi0_lt : i0 < j
  hj_le : j ≤ cnfBytes.length
  hdrop : cnfBytes.drop j = rest
  hcl_eq : cl = CNF.Clause.ofLiterals (acc.reverse.map kissatLitToDimacsLiteral)
  hsome : parseClause h0.d.mv.toNat (cnfBytes.drop i0) = some (cl, rest)
  hlits_ge1 : ∀ lit ∈ cl.literals, 1 ≤ lit.fst
  hcv : h.cur_vars.toNat =
    if h0.d.mv.toNat < h0.extend_cap.toNat then h.extend_len.toNat else h0.d.mv.toNat
  htm' : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
    h.extend_len.toNat vs.frame_dec
  hcov' : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec
    (shiftDownCnf (accCnf.add cl))
  hcvb' : CnfVarsLt h0.d.mv.toNat (shiftDownCnf (accCnf.add cl))

public theorem ingest_read_init {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {i0 : Nat}
    (hb0 : ParseHdrBounds h0) (hl0 : ArrLensOk h0 parseClauseArrs vs0)
    (hcv0 : h0.cur_vars.toNat =
      (if h0.d.mv.toNat < h0.extend_cap.toNat then h0.extend_len.toNat else h0.d.mv.toNat))
    (hcl0 : h0.cur_level = 0#64)
    (htm0 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.frame_dec)
    (hcov0 : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec
      (shiftDownCnf accCnf))
    (hsp0 : ParseSparseInvW
      (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
        (shiftDownCnf accCnf))
      F_cur h0 vs0)
    (hi0 : i0 ≤ cnfBytes.length)
    (hcur0 : h0.d.cur = cnf_ptr + BitVec.ofNat 64 i0) :
    IngestReadInv accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0 [] 0#32 false i0 h0 vs0 :=
  { hcs := ingest_cs_init hb0 hl0 hcv0 hcl0 htm0 hcov0 hsp0
    hi0_le := Nat.le_refl i0
    hi_le := hi0
    hd_cur := hcur0
    hpca := by simp [parseClause, List.length_drop] }

public theorem ingest_after_read_unpack {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {i0 i j : Nat} {acc : List Nat} {cnt : BitVec 32} {taut : Bool} {rest : List UInt8}
    (hr : IngestReadInv accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0 acc cnt taut i h vs)
    (hend : nextLitPure h0.d.mv.toNat (cnfBytes.drop i) = .endClause rest)
    (hij : i < j) (hj_le : j ≤ cnfBytes.length) (hdrop : cnfBytes.drop j = rest)
    (hcvb : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hF_ent : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur)) :
    IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j
      (CNF.Clause.ofLiterals (acc.reverse.map kissatLitToDimacsLiteral))
      rest acc cnt taut h vs := by
  have hpca := hr.hpca
  rw [parseClauseAux_eq_nextLitPure, hend] at hpca
  dsimp only at hpca
  rw [← List.map_reverse] at hpca
  obtain ⟨hlits_ge1, hcov', hcvb', _, _⟩ := ingest_clause_common hr.hcs hcvb hF_ent
  exact
    { hcs := hr.hcs
      hi0_lt := Nat.lt_of_le_of_lt hr.hi0_le hij
      hj_le := hj_le
      hdrop := hdrop
      hcl_eq := rfl
      hsome := hpca.symm
      hlits_ge1 := hlits_ge1
      hcv := hr.hcs.hcv
      htm' := hr.hcs.htm
      hcov' := hcov'
      hcvb' := hcvb' }

end LeanQbe.T.Examples.Kissat.Proofs.Parse
