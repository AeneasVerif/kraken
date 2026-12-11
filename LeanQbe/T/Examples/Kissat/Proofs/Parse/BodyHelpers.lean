/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.TumbleHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Invariants & Memory Helpers for `kissat_parse_dimacs_body{,_impl}` (`Proofs.Parse.BodyHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. Pure `CNF`, `parseClauses`, `skipWsComments`, and `UnitUnsatTrace` progression helpers.
2. `ParseM6Mem` carving/merging adapters and header preservation lemmas.
3. `ParseBodyLoopInv` definition and single-step transition / exit lemmas.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open Kraken.Bedrock2.Test

/-! ## 1. Pure `CNF`, `parseClauses` & `UnitUnsatTrace` Helpers -/

public theorem cnf_unsat_add {c : CNF Nat} {cl : CNF.Clause Nat} (hu : c.Unsat) :
    (c.add cl).Unsat := by
  rw [CNF.unsat_iff_not_sat] at hu ⊢
  intro α hsat
  exact hu α (CNF.sat_add.mp hsat).2

public theorem entails_cnfOfClauses_of_forall {F0 : CNF Nat} {F_cur : List (List Nat)}
    (h : ∀ c ∈ F_cur, F0.EntailsClause (cnfClause c)) :
    F0.Entails (cnfOfClauses F_cur) := by
  rw [CNF.entails_def]
  intro α hα
  exact (cnf_sat_cnfOfClauses_iff α F_cur).mpr fun c hc =>
    CNF.entails_clause_def.mp (h c hc) α hα

public theorem entails_cnfOfClauses_empty (F0 : CNF Nat) :
    F0.Entails (cnfOfClauses []) :=
  entails_cnfOfClauses_of_forall fun _ hc => nomatch hc

public theorem relabel_shiftDownEmpty (f : Nat → Nat) :
    CNF.relabel f (shiftDownCnf CNF.empty) = shiftDownCnf CNF.empty := by
  simp [CNF.relabel, shiftDownCnf, CNF.empty]

private theorem dimacs_skipWsComments_eq : Dimacs.skipWsComments = skipWsComments := rfl
private theorem dimacs_parseClause_eq : Dimacs.parseClause = parseClause := rfl

public theorem parseClauses_step {mv k : Nat} {acc : CNF Nat} {bs rest : List UInt8}
    {cl : CNF.Clause Nat} (hp : parseClause mv bs = some (cl, rest)) :
    parseClauses mv (k + 1) acc bs = parseClauses mv k (acc.add cl) rest := by
  simp [parseClauses, Dimacs.parseClauses, dimacs_parseClause_eq, hp]

public theorem parseClauses_isSome_indep (mv : Nat) :
    ∀ (k : Nat) (c1 c2 : CNF Nat) (bs : List UInt8),
      (∃ r, parseClauses mv k c1 bs = some r) → ∃ r, parseClauses mv k c2 bs = some r
  | 0, c1, c2, bs, ⟨r, hr⟩ => by
    simp only [parseClauses, Dimacs.parseClauses, dimacs_skipWsComments_eq] at hr ⊢
    by_cases he : (skipWsComments bs).isEmpty
    · simp [he]
    · simp [he] at hr
  | k + 1, c1, c2, bs, ⟨r, hr⟩ => by
    simp only [parseClauses, Dimacs.parseClauses, dimacs_parseClause_eq] at hr ⊢
    cases hpc : parseClause mv bs with
    | none => simp [hpc] at hr
    | some p =>
      rcases p with ⟨cl, rest⟩
      simp only [hpc] at hr ⊢
      exact parseClauses_isSome_indep mv k (c1.add cl) (c2.add cl) rest ⟨r, hr⟩

public theorem parseClauses_succ_unfold {mv k : Nat} {bs : List UInt8}
    (h : ∃ cnf, parseClauses mv (k + 1) CNF.empty bs = some cnf) :
    ∃ cl rest, parseClause mv bs = some (cl, rest) ∧
      ∃ cnf', parseClauses mv k CNF.empty rest = some cnf' := by
  obtain ⟨cnf, hcnf⟩ := h
  simp only [parseClauses, Dimacs.parseClauses, dimacs_parseClause_eq] at hcnf
  cases hpc : parseClause mv bs with
  | none => simp [hpc] at hcnf
  | some p =>
    rcases p with ⟨cl, rest⟩
    simp only [hpc] at hcnf
    exact ⟨cl, rest, rfl, parseClauses_isSome_indep mv k (CNF.empty.add cl) CNF.empty rest
      ⟨cnf, hcnf⟩⟩

public theorem parseClauses_zero_skipEmpty {mv : Nat} {bs : List UInt8}
    (h : ∃ cnf, parseClauses mv 0 CNF.empty bs = some cnf) :
    (skipWsComments bs).isEmpty = true := by
  obtain ⟨cnf, hcnf⟩ := h
  simp only [parseClauses, Dimacs.parseClauses, dimacs_skipWsComments_eq] at hcnf
  by_cases he : (skipWsComments bs).isEmpty
  · exact he
  · simp [he] at hcnf

public theorem parseClauses_zero_of_skipEmpty {mv : Nat} {acc : CNF Nat} {bs : List UInt8}
    (hs : (skipWsComments bs).isEmpty = true) :
    parseClauses mv 0 acc bs = some acc := by
  simp [parseClauses, Dimacs.parseClauses, dimacs_skipWsComments_eq, hs]

public theorem skipWsComments_drop_eq_len {cnfBytes : List UInt8} {j j' : Nat}
    (hj' : j' ≤ cnfBytes.length)
    (hdrop : List.drop j' cnfBytes = skipWsComments (List.drop j cnfBytes))
    (hs : (skipWsComments (List.drop j cnfBytes)).isEmpty = true) :
    j' = cnfBytes.length := by
  have hnil : (List.drop j' cnfBytes).isEmpty = true := hdrop ▸ hs
  rw [List.isEmpty_iff] at hnil
  have hlen : (List.drop j' cnfBytes).length = 0 := by rw [hnil]; rfl
  rw [List.length_drop] at hlen
  omega

public theorem bv64_add_ofNat_eq_iff {p : BitVec 64} {a b len : Nat}
    (ha : a ≤ len) (hb : b ≤ len) (hfit : p.toNat + len < 2 ^ 64) :
    (p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b) ↔ a = b := by grind

/-! ## 2. Header Bounds, Array Lengths & `ParseSparseInvW` Preservation -/

public theorem parseHdrBounds_set_oom {h : FullHdr} (hb : ParseHdrBounds h) (o : BitVec 64) :
    ParseHdrBounds (h.set_oom o) :=
  { dense := { hb.dense with cur_vars_le := hb.dense.cur_vars_le }
    mv_lt := hb.mv_lt
    mv_le_max := hb.mv_le_max
    nc_lt := hb.nc_lt
    delayed_cap_lt := hb.delayed_cap_lt
    extend_cap_lt := hb.extend_cap_lt
    extend_len_le := hb.extend_len_le
    tmp_len_le := hb.tmp_len_le }

public theorem parseHdrBounds_set_fuel {h : FullHdr} (hb : ParseHdrBounds h)
    (f : BitVec 64) :
    ParseHdrBounds (h.set_fuel f) :=
  { dense := { hb.dense with cur_vars_le := hb.dense.cur_vars_le }
    mv_lt := hb.mv_lt
    mv_le_max := hb.mv_le_max
    nc_lt := hb.nc_lt
    delayed_cap_lt := hb.delayed_cap_lt
    extend_cap_lt := hb.extend_cap_lt
    extend_len_le := hb.extend_len_le
    tmp_len_le := hb.tmp_len_le }

public theorem parseHdrBounds_tumble_init {h : FullHdr} (hb : ParseHdrBounds h)
    (hte : h.trail_end = 0#64) (hprop : h.propagated = 0#64) :
    ParseHdrBounds ((h.set_extend_len 0#64).set_cur_vars 0#64) :=
  { dense :=
      { max_vars_lt := hb.dense.max_vars_lt
        arena_cap_lt := hb.dense.arena_cap_lt
        wcap_lt := hb.dense.wcap_lt
        cur_vars_le := by change (0#64).toNat ≤ h.max_vars.toNat; simp
        arena_len_le := hb.dense.arena_len_le
        wlen_le := hb.dense.wlen_le
        trail_end_le := by change h.trail_end.toNat ≤ (0#64).toNat; rw [hte]; decide
        propagated_le := by
          change h.propagated.toNat ≤ h.trail_end.toNat; rw [hprop, hte]; decide }
    mv_lt := hb.mv_lt
    mv_le_max := hb.mv_le_max
    nc_lt := hb.nc_lt
    delayed_cap_lt := hb.delayed_cap_lt
    extend_cap_lt := hb.extend_cap_lt
    extend_len_le := by change (0#64).toNat ≤ h.extend_cap.toNat; simp
    tmp_len_le := hb.tmp_len_le }

public theorem arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hl a ha).trans (expectedArrLen_congr_hdr hc a).symm

public theorem arrLensOk_set_glue_used {h : FullHdr} {vs : ArrVals} (hl : ArrLensOk h parseArrs vs)
    {gu' : List (BitVec 32)} (hgu : gu'.length = 64) :
    ArrLensOk h parseArrs { vs with glue_used := gu' } := fun a ha => by
  cases a with
  | glue_used => exact hgu
  | _ => exact hl _ ha

public theorem arrLensOk_set_frame_dec {h : FullHdr} {vs : ArrVals} (hl : ArrLensOk h parseArrs vs)
    {fd' : List (BitVec 32)} (hfd : fd'.length = h.max_vars.toNat + 1) :
    ArrLensOk h parseArrs { vs with frame_dec := fd' } := fun a ha => by
  cases a with
  | frame_dec => exact hfd
  | _ => exact hl _ ha

public theorem parseSparseInvW_set_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs) (o : BitVec 64)
    (ho : o = 0#64 → h.oom = 0#64) :
    ParseSparseInvW F0 F_cur (h.set_oom o) vs :=
  { hsp with
    witness := coreWitnessInv_congr_hdr hsp.witness rfl rfl rfl rfl rfl rfl rfl
    watch_ok := fun hdm' l hl => by
      by_cases ho0 : o = 0#64
      · exact (Proofs.Dense.denseWatchLargeOk_congr (h' := h.set_oom o) hsp.watch_ok
          rfl rfl rfl (ho0.trans (ho ho0).symm) rfl rfl rfl) hdm' l hl
      · have hso := (Proofs.Dense.denseWatchLargeOk_set_oom hsp.watch_ok) hdm' l hl
        exact ⟨hso.1, fun pr hpr =>
          ⟨(hso.2 pr hpr).1, (hso.2 pr hpr).2.1,
            fun h0 => absurd h0 (by simpa [FullHdr.set_oom] using ho0)⟩⟩
    cur_level_zero := hsp.cur_level_zero }

public theorem parseSparseInvW_set_fuel {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs) (f : BitVec 64) :
    ParseSparseInvW F0 F_cur (h.set_fuel f) vs :=
  { hsp with
    witness := coreWitnessInv_congr_hdr hsp.witness rfl rfl rfl rfl rfl rfl rfl
    watch_ok := Proofs.Dense.denseWatchLargeOk_congr hsp.watch_ok rfl rfl rfl rfl rfl rfl rfl
    cur_level_zero := hsp.cur_level_zero }

public theorem parseSparseInvW_tumble_init_any {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {fd' : List (BitVec 32)}
    (hsp : ParseSparseInvW F0 F_cur h vs) (hal : h.arena_len = 0#64) (hte : h.trail_end = 0#64)
    (hin : h.inconsistent = 0#64) :
    let h' := (h.set_extend_len 0#64).set_cur_vars 0#64
    let vs' := { vs with frame_dec := fd' }
    ParseSparseInvW (shiftDownCnf CNF.empty) [] h' vs' := by
  intro h' vs'
  have hext : ExtUnsatSound (shiftDownCnf CNF.empty) 0 [] :=
    ⟨(fun _ hc => nomatch hc), (fun hu => by
      rw [CNF.unsat_iff_not_sat] at hu
      exact absurd ((cnf_sat_cnfOfClauses_iff (fun _ => false) []).mpr
        fun _ hc => False.elim (List.not_mem_nil hc)) (hu (fun _ => false)))⟩
  have hcl0 : h'.cur_level.toNat = 0 := by
    change h.cur_level.toNat = 0; rw [hsp.cur_level_zero]; rfl
  have hte0 : h'.trail_end.toNat = 0 := by change h.trail_end.toNat = 0; rw [hte]; rfl
  have hal_h : h.arena_len.toNat = 0 := by rw [hal]; rfl
  have hal0 : h'.arena_len.toNat = 0 := by change h.arena_len.toNat = 0; rw [hal]; rfl
  have hcv0 : h'.cur_vars.toNat = 0 := rfl
  have hdm' : h'.dense_mode = 0#64 := hsp.dense_zero
  have hw' : CoreWitnessInv (shiftDownCnf CNF.empty) [] h' vs' :=
    { ext_sound := hext
      inconsistent_sound := fun hne => absurd hin hne
      arena :=
        { len_ok := Or.inl hal0
          refs_wf := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal0] at hr
          shrk_term := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal0] at hr
          lits_lt := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal0] at hr
          entails := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal0] at hr }
      watches := by
        unfold ModeWatchesInv
        simp only [hdm', ↓reduceIte]
        exact
          { layout :=
              { bounds := fun _ hl => by omega
                pos_off := fun _ hl => by omega
                disjoint := fun _ _ hl => by omega
                no_sentinel := fun _ hl => by omega }
            slices := fun _ hl => by omega }
      cur_level_le := by omega
      trail_lits_lt := fun _ hi => by omega
      trail_vars_nodup := fun _ _ hi => by omega
      vals_domain := fun _ hl => by omega
      vals_neg_iff := fun _ hl => by omega
      trail_vals_true := fun _ hi => by omega
      vals_pos_on_trail := fun _ hl => by omega
      vals_lvl_le := fun _ hl => by omega
      dec_earliest := fun _ _ hi => by omega
      levels_inhabited := fun _ h1 hle => by omega
      vals_level0_sound := fun _ hl => by omega
      trail_pos_inv := fun _ hi => by omega
      vals_level0_rsn_none := fun _ hl => by omega
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun _ h1 hL => by omega
      reason_inv := fun _ hi => by omega
      reason_lit_mem := fun _ hi => by omega
      srch_ok := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal0] at hr }
  exact
    { witness := hw'
      watch_ok := fun _ l hl => by rw [hcv0] at hl; omega
      cur_level_zero := hsp.cur_level_zero
      marks_clear := hsp.marks_clear
      arena_nodup := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal0] at hr
      last_learned := fun i hi => by
        rcases hsp.last_learned i hi with heq | href
        · exact Or.inl heq
        · simp [arenaClauseRefs, arenaScanRefs, hal_h] at href
      first_red_ok := hsp.first_red_ok
      extend_len_le := by change (0#64).toNat ≤ h.extend_cap.toNat; simp
      dense_zero := hsp.dense_zero }

public theorem parseSparseInvW_tumble_init_false {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {gu' : List (BitVec 32)}
    (hsp : ParseSparseInvW (shiftDownCnf CNF.empty) F_cur h vs) (hal : h.arena_len = 0#64)
    (hte : h.trail_end = 0#64) (hin : h.inconsistent = 0#64)
    (hmv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwv : vs.watch_vec = List.replicate (4 * h.max_vars.toNat) 0#32)
    (hval0 : vs.values = List.replicate (2 * h.max_vars.toNat) 0#8) :
    let vs' := { vs with glue_used := gu' }
    ParseSparseInvW (shiftDownCnf CNF.empty) [] h vs' := by
  intro vs'
  have hte0 : h.trail_end.toNat = 0 := by rw [hte]; rfl
  have hext : ExtUnsatSound (shiftDownCnf CNF.empty) h.cur_vars.toNat [] :=
    ⟨(fun _ hc => nomatch hc), (fun hu => by
      rw [CNF.unsat_iff_not_sat] at hu
      exact absurd ((cnf_sat_cnfOfClauses_iff (fun _ => false) []).mpr
        fun _ hc => False.elim (List.not_mem_nil hc)) (hu (fun _ => false)))⟩
  have hsp1 := parseSparseInvW_with_gu hsp gu'
  have hal_h : h.arena_len.toNat = 0 := by rw [hal]; rfl
  have hwat0 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hsp.witness.watches
    unfold ModeWatchesInv at hm
    simp only [hsp.dense_zero, ↓reduceIte] at hm
    exact hm
  have hwat' : ModeWatchesInv [] h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    unfold ModeWatchesInv
    simp only [hsp.dense_zero, ↓reduceIte]
    refine ⟨hwat0.layout, fun l hl => ?_⟩
    have h2l1 : 2 * l + 1 < 4 * h.max_vars.toNat := by omega
    have hsz0 : watchSize vs'.watch_vec l = 0 := by
      change watchSize vs.watch_vec l = 0
      simp [watchSize, hwv, h2l1]
    change WatchSliceOk [] h.cur_vars.toNat h.arena_len.toNat vs'.arena vs'.watch_stk l
      (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)
    rw [hsz0]
    exact .empty
  have hw' : CoreWitnessInv (shiftDownCnf CNF.empty) [] h vs' :=
    { ext_sound := hext
      inconsistent_sound := fun hne => absurd hin hne
      arena :=
        { len_ok := Or.inl hal_h
          refs_wf := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal_h] at hr
          shrk_term := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal_h] at hr
          lits_lt := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal_h] at hr
          entails := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal_h] at hr }
      watches := hwat'
      cur_level_le := hsp1.witness.cur_level_le
      trail_lits_lt := hsp1.witness.trail_lits_lt
      trail_vars_nodup := hsp1.witness.trail_vars_nodup
      vals_domain := hsp1.witness.vals_domain
      vals_neg_iff := hsp1.witness.vals_neg_iff
      trail_vals_true := hsp1.witness.trail_vals_true
      vals_pos_on_trail := hsp1.witness.vals_pos_on_trail
      vals_lvl_le := hsp1.witness.vals_lvl_le
      dec_earliest := hsp1.witness.dec_earliest
      levels_inhabited := hsp1.witness.levels_inhabited
      vals_level0_sound := fun l hl hv _ => by
        have h2l : l < 2 * h.max_vars.toNat := by omega
        simp [vs', hval0, h2l] at hv
      trail_pos_inv := hsp1.witness.trail_pos_inv
      vals_level0_rsn_none := hsp1.witness.vals_level0_rsn_none
      frame_trail_lt := hsp1.witness.frame_trail_lt
      frame_trail_mono := hsp1.witness.frame_trail_mono
      frame_trail_before_lt := hsp1.witness.frame_trail_before_lt
      reason_inv := fun _ hi => by omega
      reason_lit_mem := fun _ hi => by omega
      srch_ok := fun r hr => by simp [arenaClauseRefs, arenaScanRefs, hal_h] at hr }
  exact
    { witness := hw'
      watch_ok := fun _ l hl => by
        have h2l1 : 2 * l + 1 < 4 * h.max_vars.toNat := by omega
        have hsz0 : watchSize vs'.watch_vec l = 0 := by
          change watchSize vs.watch_vec l = 0
          simp [watchSize, hwv, h2l1]
        change arenaWatchLargePairsOk _ _ _ _ _
          (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l))
        rw [hsz0]
        exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      cur_level_zero := hsp1.cur_level_zero
      marks_clear := hsp1.marks_clear
      arena_nodup := hsp1.arena_nodup
      last_learned := hsp1.last_learned
      first_red_ok := hsp1.first_red_ok
      extend_len_le := hsp1.extend_len_le
      dense_zero := hsp1.dense_zero }

@[expose] public def propSearchVs (vs : ArrVals) (vals' phases' : List (BitVec 8))
    (flags' lvl' rsns' trl' tp' wvec' arena' wstk' wsort' delayed'
      qp' qn' qs' hp' ps' gu' : List (BitVec 32))
    (sc' : List (BitVec 64)) : ArrVals :=
  { vs with
    values := vals', flags := flags', level := lvl', reason := rsns', trail := trl',
    trail_pos := tp', watch_vec := wvec', arena := arena', watch_stk := wstk',
    phases := phases', wsort := wsort', delayed := delayed',
    q_prev := qp', q_next := qn', q_stamp := qs', heap := hp', pos := ps',
    score := sc', glue_used := gu' }

public theorem parseSparseInvW_of_propSearch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs)
    {unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
      qsi' qss' qf' ql' hl' : BitVec 64}
    {vals' phases' : List (BitVec 8)}
    {flags' lvl' rsns' trl' tp' wvec' arena' wstk' wsort' delayed'
      qp' qn' qs' hp' ps' gu' : List (BitVec 32)}
    {sc' : List (BitVec 64)}
    (hcw' : CoreWitnessInv F0 F_cur
      (propSearchHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
        qsi' qss' qf' ql' hl')
      (propSearchVs vs vals' phases' flags' lvl' rsns' trl' tp' wvec' arena' wstk'
        wsort' delayed' qp' qn' qs' hp' ps' gu' sc'))
    (hwat' : DenseWatchLargeOk
      (propSearchHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
        qsi' qss' qf' ql' hl')
      (propSearchVs vs vals' phases' flags' lvl' rsns' trl' tp' wvec' arena' wstk'
        wsort' delayed' qp' qn' qs' hp' ps' gu' sc'))
    (hperm : ArenaPermEq h.arena_len.toNat vs.arena arena') :
    ParseSparseInvW F0 F_cur
      (propSearchHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
        qsi' qss' qf' ql' hl')
      (propSearchVs vs vals' phases' flags' lvl' rsns' trl' tp' wvec' arena' wstk'
        wsort' delayed' qp' qn' qs' hp' ps' gu' sc') := by
  refine
    { witness := hcw'
      watch_ok := hwat'
      cur_level_zero := hsp.cur_level_zero
      marks_clear := hsp.marks_clear
      arena_nodup := fun r hr hng => by
        change r ∈ arenaClauseRefs arena' h.arena_len.toNat at hr
        have hr0 : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := hperm.1 ▸ hr
        obtain ⟨_, hgb, hp⟩ := hperm.2 r hr0
        exact (hp.map (· / 2)).nodup_iff.mpr (hsp.arena_nodup r hr0 (hgb.symm.trans hng))
      last_learned := fun i hi => by
        rcases hsp.last_learned i hi with hff | href
        · exact Or.inl hff
        · exact Or.inr (by
            change _ ∈ arenaClauseRefs arena' h.arena_len.toNat; rw [hperm.1]; exact href)
      first_red_ok := by
        rcases hsp.first_red_ok with hff | href
        · exact Or.inl hff
        · exact Or.inr (by
            change _ ∈ arenaClauseRefs arena' h.arena_len.toNat; rw [hperm.1]; exact href)
      extend_len_le := hsp.extend_len_le
      dense_zero := hsp.dense_zero }

public theorem parseSparseInvW_watchStackLayout {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs) :
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  have hw := hsp.witness.watches
  unfold ModeWatchesInv at hw
  simp only [hsp.dense_zero, ↓reduceIte] at hw
  exact hw.layout

/-! ## 3. `mergeArrVals`, `ParseM6Mem` Carving & Merging Adapters -/

public theorem mergeArrVals_eq_set_gu {vs : ArrVals} {gu' : List (BitVec 32)} :
    mergeArrVals [.glue_used] { vs with glue_used := gu' } vs = { vs with glue_used := gu' } := by
  cases vs; rfl

public theorem mergeArrVals_eq_set_fd {vs : ArrVals} {fd' : List (BitVec 32)} :
    mergeArrVals [.frame_dec] { vs with frame_dec := fd' } vs = { vs with frame_dec := fd' } := by
  cases vs; rfl

public theorem mergeArrVals_tumble_finish {vs vs' : ArrVals} :
    mergeArrVals tumbleFinishArrs vs' vs =
      { vs with frame_dec := vs'.frame_dec, extend_stk := vs'.extend_stk } := by
  cases vs; cases vs'; rfl

public theorem mergeArrVals_clause_eq {vs vs' : ArrVals} :
    mergeArrVals parseClauseArrs vs' vs =
      { vs with
        values := vs'.values, lit_mark := vs'.lit_mark, mark := vs'.mark, flags := vs'.flags,
        level := vs'.level, reason := vs'.reason, trail := vs'.trail, trail_pos := vs'.trail_pos,
        tmp_lits := vs'.tmp_lits, frame_trail := vs'.frame_trail, frame_dec := vs'.frame_dec,
        watch_vec := vs'.watch_vec, arena := vs'.arena, watch_stk := vs'.watch_stk,
        phases := vs'.phases, heap := vs'.heap, pos := vs'.pos, q_prev := vs'.q_prev,
        q_next := vs'.q_next, q_stamp := vs'.q_stamp, wsort := vs'.wsort, score := vs'.score,
        glue_used := vs'.glue_used, last_learned := vs'.last_learned } := by
  cases vs; cases vs'; rfl

public theorem parseM6Mem_to_gu {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ [.glue_used]))) vs ⋆
        F hp h ⋆ R)) m := by
  have hm1 : (ParseM6Mem hp h ext vs ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R)) m := by
    exact sep_cast hm (by ac_rfl)
  have hc := parseM6Mem_carve_sub [.glue_used] (by decide) (by decide) hp h ext vs
    (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) m hm1
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hc
  exact sep_cast hc (by ac_rfl)

public theorem parseM6Mem_from_gu {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {gu' : List (BitVec 32)}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ [.glue_used]))) vs ⋆
        F hp h ⋆ R)) m') :
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext { vs with glue_used := gu' } ⋆
      F hp h ⋆ R) m' := by
  let vs' := { vs with glue_used := gu' }
  have hm1 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h [.glue_used] vs' ⋆
      (ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ [.glue_used]))) vs ⋆
        (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R))) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, vs']
    exact sep_cast hm' (by ac_rfl)
  have hm2 := parseM6Mem_merge_sub [.glue_used] (by decide) (by decide) hp (h' := h) rfl hm1
  rw [mergeArrVals_eq_set_gu] at hm2
  exact sep_cast hm2 (by ac_rfl)

public theorem parseM6Mem_to_fd {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.frame_dec vs.frame_dec ⋆
      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ [.frame_dec]))) vs ⋆
        F hp h ⋆ R)) m := by
  have hm1 : (ParseM6Mem hp h ext vs ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hc := parseM6Mem_carve_sub [.frame_dec] (by decide) (by decide) hp h ext vs
    (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) m hm1
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hc
  exact sep_cast hc (by ac_rfl)

public theorem parseM6Mem_from_fd {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h h' : FullHdr} (hc : h.CfgEq h') (hmcl : h'.min_clr_len = h.min_clr_len)
    {ext : List (BitVec 64)} {vs : ArrVals}
    {fd' : List (BitVec 32)} {F : ParseExtraFrame} (hF : ParseExtraFrameOk F)
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ array (t := i32) h.frame_dec fd' ⋆
      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ [.frame_dec]))) vs ⋆
        F hp h ⋆ R)) m') :
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext { vs with frame_dec := fd' } ⋆
      F hp h' ⋆ R) m' := by
  let vs' := { vs with frame_dec := fd' }
  have hfd_ptr : h'.frame_dec = h.frame_dec := congrArg FullHdrCfg.frame_dec hc
  have hm1 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' [.frame_dec] vs' ⋆
      (ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ [.frame_dec]))) vs ⋆
        (bytes cnf_ptr cnfBytes ⋆ F hp h' ⋆ R))) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, vs', hfd_ptr]
    rw [← hF hp h h' hc hmcl]
    exact sep_cast hm' (by ac_rfl)
  have hm2 := parseM6Mem_merge_sub [.frame_dec] (by decide) (by decide) hp hc hm1
  rw [mergeArrVals_eq_set_fd] at hm2
  exact sep_cast hm2 (by ac_rfl)

public theorem parseM6Mem_to_skipClause {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆ Eq (h.d.At hp) ⋆
      (bytes (hp + 32#64) (List.drop 32 h.toBytes) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h parseArrs vs ⋆ F hp h ⋆ R)) m := by
  have hsplit := fullHdr_set_d_sep h h.d hp
  change Eq (h.d.At hp) ⋆ bytes (hp + 32#64) (List.drop 32 h.toBytes) = Eq (h.At hp) at hsplit
  dsimp only [ParseM6Mem] at hm
  rw [← hsplit] at hm
  exact sep_cast hm (by ac_rfl)

public theorem parseM6Mem_from_skipClause {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} (cur' val' : BitVec 64) {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (bytes cnf_ptr cnfBytes ⋆
      Eq ({ mv := h.d.mv, nc := h.d.nc, cur := cur', val := val' : KissatDimacs }.At hp) ⋆
      (bytes (hp + 32#64) (List.drop 32 h.toBytes) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h parseArrs vs ⋆ F hp h ⋆ R)) m') :
    let h' := h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := val' }
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs ⋆ F hp h' ⋆ R) m' := by
  let d' : KissatDimacs := { mv := h.d.mv, nc := h.d.nc, cur := cur', val := val' }
  have hc : h.CfgEq (h.set_d d') := rfl
  have hjoin := fullHdr_set_d_sep h d' hp
  dsimp only [ParseM6Mem]
  rw [← hjoin, ← ArrSet.congr_hdr hc, ← hF hp h (h.set_d d') hc rfl]
  exact sep_cast hm' (by ac_rfl)

public theorem parseM6Mem_to_clause {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h vs ⋆
      parseBodyToClauseFrame hp ext vs.delayed vs.extend_stk F hp h ⋆ R) m := by
  have hm1 : (ParseM6Mem hp h ext vs ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hc := parseM6Mem_carve_sub parseClauseArrs parseClauseArrs_sub_parse (by decide)
    hp h ext vs (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) m hm1
  have hfilt : parseArrs.filter (fun x => decide (¬ x ∈ parseClauseArrs)) =
      [.delayed, .extend_stk] := by decide
  rw [hfilt] at hc
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hc
  dsimp only [ParseClauseMem, parseBodyToClauseFrame]
  exact sep_cast hc (by ac_rfl)

public theorem parseM6Mem_from_clause {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h h' : FullHdr} (hc : h.CfgEq h') {ext : List (BitVec 64)} {vs vs' : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆
      parseBodyToClauseFrame hp ext vs.delayed vs.extend_stk F hp h' ⋆ R) m') :
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext (mergeArrVals parseClauseArrs vs' vs) ⋆
      F hp h' ⋆ R) m' := by
  have hfilt : parseArrs.filter (fun x => decide (¬ x ∈ parseClauseArrs)) =
      [.delayed, .extend_stk] := by decide
  have hdel : h'.delayed = h.delayed := congrArg FullHdrCfg.delayed hc
  have hext : h'.extend_stk = h.extend_stk := congrArg FullHdrCfg.extend_stk hc
  dsimp only [ParseClauseMem, parseBodyToClauseFrame] at hm'
  rw [hdel, hext] at hm'
  have hm1 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' parseClauseArrs vs' ⋆
      (ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ parseClauseArrs))) vs ⋆
        (bytes cnf_ptr cnfBytes ⋆ F hp h' ⋆ R))) m' := by
    rw [hfilt]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
    exact sep_cast hm' (by ac_rfl)
  have hm2 := parseM6Mem_merge_sub parseClauseArrs parseClauseArrs_sub_parse (by decide) hp hc hm1
  exact sep_cast hm2 (by ac_rfl)

public theorem parseM6Mem_to_tumbleFinish {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (TumbleFinishMem hp h vs ⋆ (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ tumbleFinishArrs))) vs ⋆
      F hp h ⋆ R)) m := by
  have hm1 : (ParseM6Mem hp h ext vs ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hc := parseM6Mem_carve_sub tumbleFinishArrs tumbleFinishArrs_sub_parse (by decide)
    hp h ext vs (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) m hm1
  dsimp only [TumbleFinishMem]
  exact sep_cast hc (by ac_rfl)

public theorem parseM6Mem_from_tumbleFinish {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h h' : FullHdr} (hc : h.CfgEq h') (hmcl : h'.min_clr_len = h.min_clr_len)
    {ext : List (BitVec 64)} {vs vs' : ArrVals}
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (TumbleFinishMem hp h' vs' ⋆ (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ tumbleFinishArrs))) vs ⋆
      F hp h ⋆ R)) m') :
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext
      { vs with frame_dec := vs'.frame_dec, extend_stk := vs'.extend_stk } ⋆ F hp h' ⋆ R) m' := by
  dsimp only [TumbleFinishMem] at hm'
  have hm1 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' tumbleFinishArrs vs' ⋆
      (ArrSet h (parseArrs.filter (fun x => decide (¬ x ∈ tumbleFinishArrs))) vs ⋆
        (bytes cnf_ptr cnfBytes ⋆ F hp h' ⋆ R))) m' := by
    rw [← hF hp h h' hc hmcl]
    exact sep_cast hm' (by ac_rfl)
  have hm2 := parseM6Mem_merge_sub tumbleFinishArrs tumbleFinishArrs_sub_parse (by decide) hp hc hm1
  rw [mergeArrVals_tumble_finish] at hm2
  exact sep_cast hm2 (by ac_rfl)

/-! ## 4. Loop Invariant & Step / Exit Lemmas -/

public theorem cfgEq_mv {h h' : FullHdr} (hc : h.CfgEq h') : h'.d.mv = h.d.mv :=
  congrArg FullHdrCfg.mv hc

public theorem cfgEq_nc {h h' : FullHdr} (hc : h.CfgEq h') : h'.d.nc = h.d.nc :=
  congrArg FullHdrCfg.nc hc

public theorem cfgEq_extend_cap {h h' : FullHdr} (hc : h.CfgEq h') :
    h'.extend_cap = h.extend_cap :=
  congrArg FullHdrCfg.extend_cap hc

public theorem cfgEq_max_vars {h h' : FullHdr} (hc : h.CfgEq h') : h'.max_vars = h.max_vars :=
  congrArg FullHdrCfg.max_vars hc

@[expose] public def parseBodyTum (h : FullHdr) : Bool :=
  decide (h.d.mv.toNat < h.extend_cap.toNat)

@[expose] public def parseOrigVals (h : FullHdr) (vs : ArrVals) : List (BitVec 8) :=
  List.take (2 * h.d.mv.toNat) vs.values

public structure ParseBodyLoopState (strict : Bool) (hp cnf_ptr : BitVec 64)
    (cnfBytes : List UInt8) (origI0 : Nat) (h_init : FullHdr) (vs_init : ArrVals)
    (unsat oom has_cl : Bool) (i : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (accCnf : CNF Nat) (F_cur : List (List Nat)) (j : Nat)
    (origVals : List (BitVec 8)) : Prop where
  m6 : M6Geom hp ext
  cfg : h_init.CfgEq h
  bounds : ParseHdrSoftBounds ((!unsat && !oom) || strict) h
  lens : ArrLensOk h parseArrs vs
  fuel : h.fuel = h_init.fuel
  probing : h.probing = 0#64
  min_clr_len : strict = true → h.min_clr_len = h_init.min_clr_len
  cur_level : h.cur_level = 0#64
  dense_mode : unsat = false → oom = false → h.dense_mode = 0#64
  i_le : i.toNat ≤ h_init.d.nc.toNat
  cur_vars_eq : h.cur_vars.toNat =
    if h_init.d.mv.toNat < h_init.extend_cap.toNat then h.extend_len.toNat else h_init.d.mv.toNat
  oom_false : oom = false → h.oom = 0#64
  unsat_no_oom : unsat = true → oom = false
  j_le : j ≤ cnfBytes.length
  d_cur : h.d.cur = cnf_ptr + BitVec.ofNat 64 j
  parse_prefix : oom = false →
    parseClauses h_init.d.mv.toNat h_init.d.nc.toNat CNF.empty (List.drop origI0 cnfBytes) =
      parseClauses h_init.d.mv.toNat (h_init.d.nc.toNat - i.toNat) accCnf (List.drop j cnfBytes)
  vars_pos : unsat = false → oom = false → CnfVarsPos accCnf
  tumble_inv : unsat = false → oom = false →
    TumbleInv (parseBodyTum h_init) h_init.d.mv.toNat h.extend_len.toNat vs.frame_dec
  tumble_covers : unsat = false → oom = false →
    TumbleCovers (parseBodyTum h_init) vs.frame_dec (shiftDownCnf accCnf)
  vars_lt : unsat = false → oom = false → CnfVarsLt h_init.d.mv.toNat (shiftDownCnf accCnf)
  sparse : unsat = false → oom = false →
    ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h_init) vs.frame_dec)
      (shiftDownCnf accCnf)) F_cur h vs
  entails : unsat = false → oom = false →
    (CNF.relabel (tumblePi (parseBodyTum h_init) vs.frame_dec) (shiftDownCnf accCnf)).Entails
      (cnfOfClauses F_cur)
  unsat_sound : unsat = true → accCnf.Unsat
  unit_inv :
    UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat →
    (unsat = false ∧ oom = false ∧ has_cl = false ∧
      origVals.length = 2 * h_init.d.mv.toNat ∧
      TumbleValsRel (parseBodyTum h_init) h_init.d.mv.toNat vs.frame_dec origVals vs.values ∧
      TumbleUnusedZero (parseBodyTum h_init) h_init.d.mv.toNat h.extend_len.toNat vs.values ∧
      UnitUnsatTrace h_init.d.mv.toNat origVals (List.drop j cnfBytes)
        (h_init.d.nc.toNat - i.toNat)) ∨
    (unsat = true ∧ oom = false ∧ ∃ cnf_tail,
      parseClauses h_init.d.mv.toNat (h_init.d.nc.toNat - i.toNat) CNF.empty
        (List.drop j cnfBytes) = some cnf_tail)
  gu23 : vs.glue_used[23]? = vs_init.glue_used[23]?

@[expose] public def ParseBodyLoopInv (strict : Bool) (hp cnf_ptr : BitVec 64)
    (cnfBytes : List UInt8) (origI0 : Nat) (h_init : FullHdr) (vs_init : ArrVals)
    (unsat oom has_cl : Bool) (i : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Prop :=
  ∃ accCnf F_cur j origVals,
    ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init
      unsat oom has_cl i h ext vs accCnf F_cur j origVals

public theorem pb_tumble_init_true {strict : Bool} {hp cend cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 : Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hpre : ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs)
    {gu' fd' : List (BitVec 32)} (hgu : gu'.length = 64)
    (hgu23 : gu'[23]? = vs.glue_used[23]?)
    (hfd : fd'.length = h.max_vars.toNat + 1)
    (htum : h.d.mv.toNat < h.extend_cap.toNat)
    (hfd_init : ∀ k < h.d.mv.toNat, fd'[k]? = some 0xFFFFFFFF#32) :
    let h' := (h.set_extend_len 0#64).set_cur_vars 0#64
    let vs' := { { vs with glue_used := gu' } with frame_dec := fd' }
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes i0 h vs false false false 0#64 h' ext vs' := by
  intro h' vs'
  obtain ⟨F_cur, hsp0⟩ := hpre.sparse
  have hsp1 := parseSparseInvW_with_gu hsp0 gu'
  have hsp' := parseSparseInvW_tumble_init_any hsp1 hpre.arena_len_zero hpre.trail_end_zero
    hpre.inconsistent_zero (fd' := fd')
  have hrel0 : CNF.relabel (tumblePi (parseBodyTum h) fd') (shiftDownCnf CNF.empty) =
      shiftDownCnf CNF.empty := relabel_shiftDownEmpty _
  have hv_len : vs.values.length = 2 * h.max_vars.toNat := hpre.lens .values (by decide)
  have hov_len : (parseOrigVals h vs).length = 2 * h.d.mv.toNat := by
    simp [parseOrigVals, hv_len]; have := hpre.bounds.mv_le_max; omega
  have hvalz : ∀ l < 2 * h.d.mv.toNat, vs.values[l]?.getD 0#8 = 0#8 := fun l hl => by
    have := hpre.bounds.mv_le_max
    simp [hpre.values_zero, show l < 2 * h.max_vars.toNat by omega]
  have htvr : TumbleValsRel (parseBodyTum h) h.d.mv.toNat fd' (parseOrigVals h vs) vs'.values := by
    intro l hl
    have ho : (parseOrigVals h vs)[l]?.getD 0#8 = 0#8 := by
      simp [parseOrigVals, hl, hvalz l hl]
    rw [ho]
    have hff : fd'[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      rw [hfd_init (l / 2) (by omega)]; rfl
    have ht_eq : parseBodyTum h = true := decide_eq_true htum
    simp only [ht_eq, hff, and_self, ↓reduceIte]
  have hunz : TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat vs'.values :=
    fun _ l _ hl => hvalz l hl
  have hti : TumbleInv (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat fd' := fun _ =>
    tumbleMapInv_init fun k hk => by rw [hfd_init k hk]; rfl
  refine ⟨CNF.empty, [], i0, parseOrigVals h vs,
    { m6 := hpre.m6
      cfg := rfl
      bounds := parseHdrBounds_to_soft true
        (parseHdrBounds_tumble_init hpre.bounds hpre.trail_end_zero hpre.propagated_zero)
      lens := arrLensOk_set_frame_dec (arrLensOk_set_glue_used hpre.lens hgu) hfd
      fuel := rfl
      probing := hpre.probing_zero
      min_clr_len := fun _ => rfl
      cur_level := hpre.cur_level_zero
      dense_mode := fun _ _ => hsp0.dense_zero
      i_le := Nat.zero_le _
      cur_vars_eq := by
        change (0#64).toNat =
          if h.d.mv.toNat < h.extend_cap.toNat then (0#64).toNat else h.d.mv.toNat
        simp [htum]
      oom_false := fun _ => hpre.oom_zero
      unsat_no_oom := fun hu => absurd hu Bool.false_ne_true
      j_le := hpre.i0_le
      d_cur := hpre.d_cur_eq
      parse_prefix := fun _ => by simp
      vars_pos := fun _ _ => cnfVarsPos_empty
      tumble_inv := fun _ _ => hti
      tumble_covers := fun _ _ => tumbleCovers_empty _ _
      vars_lt := fun _ _ => cnfVarsLt_empty _
      sparse := fun _ _ => by rw [hrel0]; exact hsp'
      entails := fun _ _ => entails_cnfOfClauses_empty _
      unsat_sound := fun hu => absurd hu Bool.false_ne_true
      unit_inv := fun hut => Or.inl ⟨rfl, rfl, rfl, hov_len, htvr, hunz, by simpa using hut⟩
      gu23 := hgu23 }⟩

public theorem pb_tumble_init_false {strict : Bool} {hp cend cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 : Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hpre : ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs)
    {gu' : List (BitVec 32)} (hgu : gu'.length = 64)
    (hgu23 : gu'[23]? = vs.glue_used[23]?)
    (hnot_tum : ¬ h.d.mv.toNat < h.extend_cap.toNat) :
    let vs' := { vs with glue_used := gu' }
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes i0 h vs false false false 0#64 h ext vs' := by
  intro vs'
  obtain ⟨F_cur, hsp0⟩ := hpre.sparse
  have hsp' := parseSparseInvW_tumble_init_false hsp0 hpre.arena_len_zero hpre.trail_end_zero
    hpre.inconsistent_zero hpre.bounds.dense.cur_vars_le hpre.wvec_zero hpre.values_zero
    (gu' := gu')
  have htum_f : parseBodyTum h = false := decide_eq_false hnot_tum
  have hrel0 : CNF.relabel (tumblePi (parseBodyTum h) vs'.frame_dec) (shiftDownCnf CNF.empty) =
      shiftDownCnf CNF.empty := relabel_shiftDownEmpty _
  have hv_len : vs.values.length = 2 * h.max_vars.toNat := hpre.lens .values (by decide)
  have hov_len : (parseOrigVals h vs).length = 2 * h.d.mv.toNat := by
    simp [parseOrigVals, hv_len]; have := hpre.bounds.mv_le_max; omega
  have htvr : TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs'.frame_dec
      (parseOrigVals h vs) vs'.values := fun l hl => by
    simp only [htum_f, Bool.false_eq_true, false_and, ↓reduceIte, tumbleLit_false]
    simp [parseOrigVals, hl, vs']
  have hunz : TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h.extend_len.toNat vs'.values :=
    fun ht => absurd ht (by simp [htum_f])
  refine ⟨CNF.empty, [], i0, parseOrigVals h vs,
    { m6 := hpre.m6
      cfg := rfl
      bounds := parseHdrBounds_to_soft true hpre.bounds
      lens := arrLensOk_set_glue_used hpre.lens hgu
      fuel := rfl
      probing := hpre.probing_zero
      min_clr_len := fun _ => rfl
      cur_level := hpre.cur_level_zero
      dense_mode := fun _ _ => hsp0.dense_zero
      i_le := Nat.zero_le _
      cur_vars_eq := by simp [hnot_tum, hpre.cur_vars_eq]
      oom_false := fun _ => hpre.oom_zero
      unsat_no_oom := fun hu => absurd hu Bool.false_ne_true
      j_le := hpre.i0_le
      d_cur := hpre.d_cur_eq
      parse_prefix := fun _ => by simp
      vars_pos := fun _ _ => cnfVarsPos_empty
      tumble_inv := fun _ _ ht => absurd ht (by simp [htum_f])
      tumble_covers := fun _ _ => tumbleCovers_empty _ _
      vars_lt := fun _ _ => cnfVarsLt_empty _
      sparse := fun _ _ => by rw [hrel0]; exact hsp'
      entails := fun _ _ => entails_cnfOfClauses_empty _
      unsat_sound := fun hu => absurd hu Bool.false_ne_true
      unit_inv := fun hut => Or.inl ⟨rfl, rfl, rfl, hov_len, htvr, hunz, by simpa using hut⟩
      gu23 := hgu23 }⟩

public theorem pb_i_add1 {h_init : FullHdr} (hb : ParseHdrBounds h_init) {i : BitVec 64}
    (hi_lt : i.toNat < h_init.d.nc.toNat) :
    (i + 1#64).toNat = i.toNat + 1 ∧ (i + 1#64).toNat ≤ h_init.d.nc.toNat ∧
    h_init.d.nc.toNat - i.toNat = (h_init.d.nc.toNat - (i + 1#64).toNat) + 1 := by
  have := hb.nc_lt; grind [dimacsBound]

public theorem pb_mk_post_zero {strict : Bool} {hp : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h' : FullHdr} {ext' : List (BitVec 64)} {vs_init vs' : ArrVals}
    (hm6 : M6Geom hp ext') (hcfg : h_init.CfgEq h') (hb : ParseHdrSoftBounds strict h')
    (hl : ArrLensOk h' parseArrs vs') (hfl : h'.fuel = h_init.fuel) (hpr : h'.probing = 0#64)
    (hmcl : strict = true → h'.min_clr_len = h_init.min_clr_len)
    (hno_ut : UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False)
    (hgu23 : vs'.glue_used[23]? = vs_init.glue_used[23]?) :
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 0#64 h' ext' vs' :=
  { m6 := hm6
    cfg := hcfg
    bounds := hb
    lens := hl
    fuel := hfl
    probing := hpr
    min_clr_len := hmcl
    ret_cases := Or.inl rfl
    oom_ok := fun hne => absurd rfl hne
    r20_unsat := fun h20 => absurd h20 (by decide)
    r1_inv := fun h1 => absurd h1 (by decide)
    unit_trace := fun hut => False.elim (hno_ut hut)
    glue_used23_eq := hgu23 }

public theorem parseBodyTum_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') :
    parseBodyTum h' = parseBodyTum h := by
  simp only [parseBodyTum, cfgEq_mv hc, cfgEq_extend_cap hc]

public theorem mergeArrVals_clause_values {vs vs' : ArrVals} :
    (mergeArrVals parseClauseArrs vs' vs).values = vs'.values := by
  rw [mergeArrVals_clause_eq]

public theorem mergeArrVals_clause_frame_dec {vs vs' : ArrVals} :
    (mergeArrVals parseClauseArrs vs' vs).frame_dec = vs'.frame_dec := by
  rw [mergeArrVals_clause_eq]

public theorem parseSparseInvW_congr_not_tf {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hsp : ParseSparseInvW F0 F_cur h
      { vs with frame_dec := vs'.frame_dec, extend_stk := vs'.extend_stk })
    (hntf : ∀ a, a ∈ parseArrs → a ∉ tumbleFinishArrs → vs'.get a = vs.get a) :
    ParseSparseInvW F0 F_cur h vs' := by
  have hcw := coreWitnessInv_congr_vals
    (vs₁ := { vs with frame_dec := vs'.frame_dec, extend_stk := vs'.extend_stk }) (vs₂ := vs')
    (hntf .values (by decide) (by decide))
    (hntf .level (by decide) (by decide))
    (hntf .reason (by decide) (by decide))
    (hntf .trail (by decide) (by decide))
    (hntf .trail_pos (by decide) (by decide))
    (hntf .frame_trail (by decide) (by decide))
    (hntf .watch_vec (by decide) (by decide))
    (hntf .arena (by decide) (by decide))
    (hntf .watch_stk (by decide) (by decide))
    hsp.witness
  have hmk : vs'.mark = vs.mark := hntf .mark (by decide) (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := hntf .lit_mark (by decide) (by decide)
  have har : vs'.arena = vs.arena := hntf .arena (by decide) (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := hntf .watch_vec (by decide) (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hntf .watch_stk (by decide) (by decide)
  have hll : vs'.last_learned = vs.last_learned := hntf .last_learned (by decide) (by decide)
  have hwat : DenseWatchLargeOk h vs' :=
    Proofs.Dense.denseWatchLargeOk_congr
      (vs := { vs with frame_dec := vs'.frame_dec, extend_stk := vs'.extend_stk })
      (vs' := vs') hsp.watch_ok rfl rfl rfl rfl har hwv hws
  exact ⟨hcw, hwat, hsp.cur_level_zero, by simpa [hmk, hlm] using hsp.marks_clear,
    by simpa [har] using hsp.arena_nodup, by simpa [har, hll] using hsp.last_learned,
    by simpa [FirstReducibleOk, har] using hsp.first_red_ok,
    hsp.extend_len_le, hsp.dense_zero⟩

end LeanQbe.T.Examples.Kissat.Proofs.Parse
