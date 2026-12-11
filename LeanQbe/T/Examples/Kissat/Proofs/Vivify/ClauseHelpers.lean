/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_implied
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_mark_garbage
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.ControlComb

/-!
# Shared `VivRel` Lifting, Pure & Call Helpers for `kissat_vivify_clause`
(`Proofs.Vivify.ClauseHelpers`)

Standalone FrameCalc V2 helper module (`framecalc.check = true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `VivRel` Post, Update & Clear-`PH_VIV` Helpers -/

public theorem viv_rel_ret_done {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {m : Mem 64} {R : Mem 64 → Prop}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hres : res = 1#64 ∨ res = 2#64 ∨ res = 20#64) (huns : res = 20#64 → F0.Unsat)
    (Q : Post [i64])
    (hQ : ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
      ArrLensOk h' vivFullArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      VivFrameDecOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_vars = h0.cur_vars → h'.probing = h0.probing → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.red_refs = vs0.red_refs → (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rv, ()) m')
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    Q (res, ()) m :=
  hQ res ext h vs m r.cfg r.m6 r.m6_rel r.bounds r.lens r.core r.fdec r.nodup r.lm r.mrk r.dm r.cv
    r.prob r.fuel r.alen r.fred r.tl r.mcl r.extl r.dw r.refs r.rr r.unowned r.gu23 hres huns hm

public theorem viv_rel_of_tmp {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    {tmp' : List (BitVec 32)} (htmp' : tmp'.length = h.max_vars.toNat) :
    VivRel F0 F_cur hp h0 vs0 ext0 h { vs with tmp_lits := tmp' } ext :=
  r.trans
    { cfg := FullHdr.CfgEq.refl h
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := r.bounds
      cap := r.cap
      lens := viv_arrLensOk_with_tag r.lens fun a _ => by
        cases a <;> first | exact htmp'.trans (r.lens .tmp_lits (by decide)).symm | rfl
      core := viv_core_congr r.core rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      fdec := r.fdec
      nodup := r.nodup
      lm := r.lm
      mrk := r.mrk
      dm := r.dm
      cv := rfl
      prob := rfl
      fuel := Nat.le_refl _
      alen := rfl
      fred := rfl
      tl := rfl
      mcl := rfl
      extl := rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho)
        rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
      refs := rfl
      rr := rfl
      unowned := fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
      gu23 := rfl }

public theorem viv_rel_of_confl_clear {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) :
    let h' := (h.set_confl_type 0#64).set_confl_ref 0xFFFFFFFF#64
    VivRel F0 F_cur hp h0 vs0 ext0 h' vs ext ∧ h.CfgEq h' := by
  intro h'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have hcl : h'.cur_level = h.cur_level := by cases h; rfl
  have hdm : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hin : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hpb : h'.probing = h.probing := by cases h; rfl
  have hfl : h'.fuel = h.fuel := by cases h; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact r.bounds.max_vars_lt
      arena_cap_lt := by rw [hac]; exact r.bounds.arena_cap_lt
      wcap_lt := by rw [hwc]; exact r.bounds.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact r.bounds.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact r.bounds.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact r.bounds.wlen_le
      trail_end_le := by rw [hte, hcv]; exact r.bounds.trail_end_le
      propagated_le := by rw [hpr, hte]; exact r.bounds.propagated_le }
  refine ⟨r.trans
    { cfg := hcfg
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := hdb'
      cap := viv_capBounds_of_cfgEq hcfg r.cap
      lens := viv_arrLensOk_of_cfgEq hcfg r.lens
      core := viv_core_congr r.core hcv hal hwl hte hcl hdm hin
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      fdec := viv_frameDecOk_congr r.fdec (by rw [hcl]; exact Nat.le_refl _) hcv rfl rfl rfl rfl
      nodup := by rw [hal]; exact r.nodup
      lm := by rw [hmv]; exact r.lm
      mrk := by rw [hmv]; exact r.mrk
      dm := hdm.trans r.dm
      cv := hcv
      prob := hpb
      fuel := by rw [hfl]; exact Nat.le_refl _
      alen := hal
      fred := by cases h; rfl
      tl := by cases h; rfl
      mcl := by cases h; rfl
      extl := by cases h; rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw hdm hcv hal
        (fun ho => by cases h; exact ho) rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      refs := by rw [hal]
      rr := rfl
      unowned := fun _ _ => rfl
      gu23 := rfl }, hcfg⟩

public theorem viv_rel_of_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (huns : (cnfOfClauses F_cur).Unsat) :
    let h' := h.set_inconsistent 1#64
    VivRel F0 F_cur hp h0 vs0 ext0 h' vs ext ∧ h.CfgEq h' := by
  intro h'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have hcl : h'.cur_level = h.cur_level := by cases h; rfl
  have hdm : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hpb : h'.probing = h.probing := by cases h; rfl
  have hfl : h'.fuel = h.fuel := by cases h; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact r.bounds.max_vars_lt
      arena_cap_lt := by rw [hac]; exact r.bounds.arena_cap_lt
      wcap_lt := by rw [hwc]; exact r.bounds.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact r.bounds.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact r.bounds.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact r.bounds.wlen_le
      trail_end_le := by rw [hte, hcv]; exact r.bounds.trail_end_le
      propagated_le := by rw [hpr, hte]; exact r.bounds.propagated_le }
  have hcw' : CoreWitnessInv F0 F_cur h' vs :=
    { ext_sound := by rw [hcv]; exact r.core.ext_sound
      inconsistent_sound := fun _ => huns
      arena := by rw [hcv, hal]; exact r.core.arena
      watches := by rw [hcv, hal, hwl, hdm]; exact r.core.watches
      cur_level_le := by rw [hcl, hte]; exact r.core.cur_level_le
      trail_lits_lt := by rw [hte, hcv]; exact r.core.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact r.core.trail_vars_nodup
      vals_domain := by rw [hcv]; exact r.core.vals_domain
      vals_neg_iff := by rw [hcv]; exact r.core.vals_neg_iff
      trail_vals_true := by rw [hte]; exact r.core.trail_vals_true
      vals_pos_on_trail := by rw [hcv, hte]; exact r.core.vals_pos_on_trail
      vals_lvl_le := by rw [hcv, hcl]; exact r.core.vals_lvl_le
      dec_earliest := by rw [hte]; exact r.core.dec_earliest
      levels_inhabited := by rw [hcl, hte]; exact r.core.levels_inhabited
      vals_level0_sound := by rw [hcv]; exact r.core.vals_level0_sound
      trail_pos_inv := by rw [hte]; exact r.core.trail_pos_inv
      vals_level0_rsn_none := by rw [hcv]; exact r.core.vals_level0_rsn_none
      frame_trail_lt := by rw [hcl, hte]; exact r.core.frame_trail_lt
      frame_trail_mono := by rw [hcl]; exact r.core.frame_trail_mono
      frame_trail_before_lt := by rw [hcl]; exact r.core.frame_trail_before_lt
      reason_inv := by rw [hte, hcv, hal]; exact r.core.reason_inv
      reason_lit_mem := by rw [hte]; exact r.core.reason_lit_mem
      srch_ok := by rw [hal]; exact r.core.srch_ok }
  refine ⟨r.trans
    { cfg := hcfg
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := hdb'
      cap := viv_capBounds_of_cfgEq hcfg r.cap
      lens := viv_arrLensOk_of_cfgEq hcfg r.lens
      core := hcw'
      fdec := viv_frameDecOk_congr r.fdec (by rw [hcl]; exact Nat.le_refl _) hcv rfl rfl rfl rfl
      nodup := by rw [hal]; exact r.nodup
      lm := by rw [hmv]; exact r.lm
      mrk := by rw [hmv]; exact r.mrk
      dm := hdm.trans r.dm
      cv := hcv
      prob := hpb
      fuel := by rw [hfl]; exact Nat.le_refl _
      alen := hal
      fred := by cases h; rfl
      tl := by cases h; rfl
      mcl := by cases h; rfl
      extl := by cases h; rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw hdm hcv hal
        (fun ho => by cases h; exact ho) rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      refs := by rw [hal]
      rr := rfl
      unowned := fun _ _ => rfl
      gu23 := rfl }, hcfg⟩

public theorem viv_rel_clear_viv {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {cref : BitVec 32}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr : cref.toNat < vs.arena.length) :
    let hdr_v := (vs.arena[cref.toNat]'hcr) &&& ~~~0x00100000#32
    let vs' : ArrVals := { vs with arena := vs.arena.set cref.toNat hdr_v }
    VivRel F0 F_cur hp h0 vs0 ext0 h vs' ext := by
  intro hdr_v vs'
  have har_len : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    rw [har_len]; exact r.bounds.arena_len_le
  have hhd : arenaHdr vs.arena cref.toNat = vs.arena[cref.toNat]'hcr := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr, Option.getD_some]
  obtain ⟨ha', hnd', hvp⟩ := viv_arena_hdr_update_viv_pres (v := hdr_v) hal r.core.arena
    r.nodup href hcr
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
  exact r.trans
    { cfg := FullHdr.CfgEq.refl h
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := r.bounds
      cap := r.cap
      lens := viv_arrLensOk_with_tag r.lens fun a _ => by
        cases a <;> first | exact List.length_set .. | rfl
      core := viv_coreWitnessInv_vivArenaPres r.core ha' hvp rfl rfl rfl rfl rfl rfl rfl rfl
      fdec := r.fdec
      nodup := hnd'
      lm := r.lm
      mrk := r.mrk
      dm := r.dm
      cv := rfl
      prob := rfl
      fuel := Nat.le_refl _
      alen := rfl
      fred := rfl
      tl := rfl
      mcl := rfl
      extl := rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_vivArenaPres (F_cur := F_cur) hdw hal
        (by dsimp [vs']; rw [List.length_set]; exact hal) r.core.arena ha' hvp.1
        (fun q hq => let p := hvp.2 q hq; ⟨p.1, p.2.1, p.2.2.1⟩) rfl rfl
      refs := by change arenaClauseRefs (vs.arena.set cref.toNat hdr_v) _ = _; exact hvp.1
      rr := rfl
      unowned := fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
      gu23 := rfl }

/-! ## 2. Pure Trail, Filter, Entailment & Decision Helpers -/

public theorem viv_clause_val0_xor1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hv0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) :
    vs.values[(lit ^^^ 1#32).toNat]?.getD 0#8 = 0#8 := by
  have h1 : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := bv32_xor1_toNat lit
  have hlt : (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
    rw [h1]; exact xor1_lt_two_mul hlit
  rw [h1] at hlt ⊢
  rcases hw.vals_domain (lit.toNat ^^^ 1) hlt with h0 | h1t | hff
  · exact h0
  · have hbad := (hw.vals_neg_iff lit.toNat hlit).mpr h1t
    rw [hv0] at hbad; cases hbad
  · have hbad := (hw.vals_neg_iff (lit.toNat ^^^ 1) hlt).mp hff
    rw [nat_xor1_xor1, hv0] at hbad; cases hbad

public theorem viv_clause_vals_ff_of_ne {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_vals : lit.toNat < vs.values.length)
    (hne0 : (vs.values[lit.toNat]'hlit_vals).signExtend 32 ≠ 0#32)
    (hnslt : (0#32).slt ((vs.values[lit.toNat]'hlit_vals).signExtend 32) = false) :
    vs.values[lit.toNat]?.getD 0#8 = 0xFF#8 := by
  have hget : vs.values[lit.toNat]? = some (vs.values[lit.toNat]'hlit_vals) :=
    List.getElem?_eq_getElem hlit_vals
  rw [hget, Option.getD_some]
  rcases (by simpa [hget] using hw.vals_domain lit.toNat hlit) with h0 | h1 | hff
  · exact absurd (congrArg (BitVec.signExtend 32) h0) hne0
  · have hgt : (0#32).slt ((vs.values[lit.toNat]'hlit_vals).signExtend 32) = true := by
      rw [h1]; decide
    exact absurd (hnslt.symm.trans hgt) (by decide)
  · exact hff

public theorem viv_clause_vals_one_of_sgt0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_vals : lit.toNat < vs.values.length)
    (hsgt : (0#32).slt ((vs.values[lit.toNat]'hlit_vals).signExtend 32) = true) :
    vs.values[lit.toNat]?.getD 0#8 = 1#8 := by
  have hget : vs.values[lit.toNat]? = some (vs.values[lit.toNat]'hlit_vals) :=
    List.getElem?_eq_getElem hlit_vals
  rw [hget, Option.getD_some]
  rcases (by simpa [hget] using hw.vals_domain lit.toNat hlit) with h0 | h1 | hff
  · rw [h0] at hsgt; cases hsgt
  · exact h1
  · rw [hff] at hsgt; cases hsgt

public theorem viv_clause_vals_ff_of_slt0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_vals : lit.toNat < vs.values.length)
    (hslt : ((vs.values[lit.toNat]'hlit_vals).signExtend 32).slt 0#32 = true) :
    vs.values[lit.toNat]?.getD 0#8 = 0xFF#8 := by
  have hget : vs.values[lit.toNat]? = some (vs.values[lit.toNat]'hlit_vals) :=
    List.getElem?_eq_getElem hlit_vals
  rw [hget, Option.getD_some]
  rcases (by simpa [hget] using hw.vals_domain lit.toNat hlit) with h0 | h1 | hff
  · rw [h0] at hslt; cases hslt
  · rw [h1] at hslt; cases hslt
  · exact hff

public theorem viv_clause_vals_zero_of_nlt_ngt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_vals : lit.toNat < vs.values.length)
    (hnlt : ((vs.values[lit.toNat]'hlit_vals).signExtend 32).slt 0#32 = false)
    (hngt : (0#32).slt ((vs.values[lit.toNat]'hlit_vals).signExtend 32) = false) :
    vs.values[lit.toNat]?.getD 0#8 = 0#8 := by
  have hget : vs.values[lit.toNat]? = some (vs.values[lit.toNat]'hlit_vals) :=
    List.getElem?_eq_getElem hlit_vals
  rw [hget, Option.getD_some]
  rcases (by simpa [hget] using hw.vals_domain lit.toNat hlit) with h0 | h1 | hff
  · exact h0
  · rw [h1] at hngt; cases hngt
  · rw [hff] at hnlt; cases hnlt

public theorem viv_clause_entails_tmp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref nsz : Nat}
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hcr : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref = false)
    (har_sub : ∀ l ∈ arenaClauseLits vs.arena cref,
      l ∈ (vs.tmp_lits.take nsz).map BitVec.toNat ∨
      (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((vs.tmp_lits.take nsz).map BitVec.toNat)) := by
  refine entails_of_mem_or_false (hcw.arena.entails cref hcr hng) fun q hqin => ?_
  rcases har_sub q hqin with hmem | ⟨hvf, hlv0⟩
  · exact Or.inl hmem
  · right
    have hqlt := hcw.arena.lits_lt cref hcr hng q hqin
    have h1 := (hcw.vals_neg_iff q hqlt).mp hvf
    have hq1 : q ^^^ 1 < 2 * h.cur_vars.toNat := xor1_lt_two_mul hqlt
    have hdiv : (q ^^^ 1) / 2 = q / 2 := by
      have : (q ^^^ 1) = litNeg q := rfl
      rw [this, litNeg_eq]; split <;> omega
    exact hcw.vals_level0_sound (q ^^^ 1) hq1 h1 (by rw [hdiv]; exact hlv0)

public theorem viv_clause_take_set_succ {tmp : List (BitVec 32)} {n : Nat} {v : BitVec 32}
    (hn : n < tmp.length) :
    (tmp.set n v).take (n + 1) = tmp.take n ++ [v] := by
  have hle : n ≤ tmp.length := Nat.le_of_lt hn
  have hle1 : n + 1 ≤ tmp.length := Nat.succ_le_of_lt hn
  refine List.ext_getElem (by simp [Nat.min_eq_left hle, Nat.min_eq_left hle1])
    fun k hk _ => ?_
  rw [List.getElem_take]
  simp only [List.length_take, List.length_set, Nat.min_eq_left hle1] at hk
  by_cases hkn : k < n
  · rw [List.getElem_set_ne (by omega)]
    rw [List.getElem_append_left (by simp [Nat.min_eq_left hle, hkn])]
    rw [List.getElem_take]
  · have hkeq : k = n := by omega
    subst hkeq
    rw [List.getElem_set_self]
    rw [List.getElem_append_right (by simp [Nat.min_eq_left hle])]
    simp [Nat.min_eq_left hle]

public theorem viv_clause_filter_push_nodup {ar tmp : List (BitVec 32)} {cref sz nsz i : Nat}
    (hsz : arenaClauseSize ar cref = sz) (hbd : cref + 3 + sz ≤ ar.length)
    (hnd_ar : ((arenaClauseLits ar cref).map (· / 2)).Nodup)
    (hi : i < sz) (hnsz : nsz < tmp.length)
    (hnd : ((tmp.take nsz).map fun x => x.toNat / 2).Nodup)
    (hsrc : ∀ k < nsz, ∃ j < i, tmp[k]? = ar[cref + 3 + j]?) :
    (((tmp.set nsz (ar[cref + 3 + i]'(by omega))).take (nsz + 1)).map
      fun x => x.toNat / 2).Nodup := by
  rw [viv_clause_take_set_succ hnsz, List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb; subst hb
  intro heq
  obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
  obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hnsz)] at hk
  rw [List.getElem_take] at hxk
  obtain ⟨j, hj, hkj⟩ := hsrc k hk
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hkj
  have hxar : x = ar[cref + 3 + j]'(by omega) := hxk.symm.trans (Option.some.inj hkj)
  have hlits_len : ((arenaClauseLits ar cref).map (· / 2)).length = sz := by
    unfold arenaClauseLits
    rw [hsz]
    simp [Nat.min_eq_left (show sz ≤ ar.length - (cref + 3) by omega)]
  have hget_m : ∀ t (ht : t < sz),
      ((arenaClauseLits ar cref).map (· / 2))[t]'(by omega) =
        (ar[cref + 3 + t]'(by omega)).toNat / 2 := fun t ht => by
    unfold arenaClauseLits
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_drop]
  have hne_m := List.pairwise_iff_getElem.mp hnd_ar j i (by omega) (by omega) hj
  rw [hget_m j (by omega), hget_m i hi, ← hxar, hxa] at hne_m
  exact hne_m heq

public theorem viv_clause_filter_exit {ar tmp : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {cref sz nsz : Nat}
    (hsz : arenaClauseSize ar cref = sz) (hbd : cref + 3 + sz ≤ ar.length)
    (hnsz_tl : nsz ≤ tmp.length)
    (hsrc : ∀ k < nsz, ∃ j < sz, tmp[k]? = ar[cref + 3 + j]?)
    (hcov : ∀ j < sz,
      (ar[cref + 3 + j]?.getD 0#32).toNat ∈ (tmp.take nsz).map BitVec.toNat ∨
      (vals[(ar[cref + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
       (lvl[(ar[cref + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0)) :
    (∀ l ∈ (tmp.take nsz).map BitVec.toNat, l ∈ arenaClauseLits ar cref) ∧
    (∀ l ∈ arenaClauseLits ar cref,
      l ∈ (tmp.take nsz).map BitVec.toNat ∨
      (vals[l]?.getD 0#8 = 0xFF#8 ∧ (lvl[l / 2]?.getD 0#32).toNat = 0)) := by
  have hmem_ar : ∀ j (hj : j < sz),
      (ar[cref + 3 + j]'(by omega)).toNat ∈ arenaClauseLits ar cref := fun j hj => by
    unfold arenaClauseLits
    rw [hsz, List.mem_iff_getElem]
    refine ⟨j, by simp [Nat.min_eq_left (show sz ≤ ar.length - (cref + 3) by omega), hj], ?_⟩
    rw [List.getElem_map, List.getElem_take, List.getElem_drop]
  constructor
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, Nat.min_eq_left hnsz_tl] at hk
    rw [List.getElem_take] at hxk
    obtain ⟨j, hj, hkj⟩ := hsrc k hk
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hkj
    have hxeq : x = ar[cref + 3 + j]'(by omega) := hxk.symm.trans (Option.some.inj hkj)
    rw [hxeq]; exact hmem_ar j hj
  · intro l hl
    unfold arenaClauseLits at hl
    rw [hsz, List.mem_iff_getElem] at hl
    obtain ⟨j, hj, hjl⟩ := hl
    simp only [List.length_map, List.length_take, List.length_drop,
      Nat.min_eq_left (show sz ≤ ar.length - (cref + 3) by omega)] at hj
    rw [List.getElem_map, List.getElem_take, List.getElem_drop] at hjl
    have hc := hcov j hj
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hjl] at hc
    exact hc

public theorem viv_clause_tmp_mem_take {tmp : List (BitVec 32)} {nsz k : Nat}
    (hnsz : nsz ≤ tmp.length) (hk : k < nsz) :
    (tmp[k]?.getD 0#32).toNat ∈ (tmp.take nsz).map BitVec.toNat := by
  refine List.mem_map.mpr ⟨tmp[k]'(by omega), ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    exact ⟨k, by simp [List.length_take, hnsz, hk], by rw [List.getElem_take]⟩
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

public theorem viv_clause_mem_take_idx {tmp : List (BitVec 32)} {nsz l : Nat}
    (hnsz : nsz ≤ tmp.length) (hl : l ∈ (tmp.take nsz).map BitVec.toNat) :
    ∃ k < nsz, (tmp[k]?.getD 0#32).toNat = l := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
  simp only [List.length_take, Nat.min_eq_left hnsz] at hk
  rw [List.getElem_take] at hget
  refine ⟨k, hk, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hget]

public theorem viv_clause_perm_pres {tmp tmp' : List (BitVec 32)} {lits : List Nat}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {nsz : Nat}
    (hperm : (tmp'.take nsz).Perm (tmp.take nsz))
    (hnd : ((tmp.take nsz).map fun x => x.toNat / 2).Nodup)
    (htmp_sub : ∀ l ∈ (tmp.take nsz).map BitVec.toNat, l ∈ lits)
    (har_sub : ∀ l ∈ lits,
      l ∈ (tmp.take nsz).map BitVec.toNat ∨
      (vals[l]?.getD 0#8 = 0xFF#8 ∧ (lvl[l / 2]?.getD 0#32).toNat = 0)) :
    ((tmp'.take nsz).map fun x => x.toNat / 2).Nodup ∧
    (∀ l ∈ (tmp'.take nsz).map BitVec.toNat, l ∈ lits) ∧
    (∀ l ∈ lits,
      l ∈ (tmp'.take nsz).map BitVec.toNat ∨
      (vals[l]?.getD 0#8 = 0xFF#8 ∧ (lvl[l / 2]?.getD 0#32).toNat = 0)) := by
  have hp_map := hperm.map BitVec.toNat
  refine ⟨(hperm.map fun x => x.toNat / 2).nodup_iff.mpr hnd,
    fun l hl => htmp_sub l (hp_map.mem_iff.mp hl),
    fun l hl => (har_sub l hl).imp (fun h => hp_map.mem_iff.mpr h) id⟩

public theorem viv_clause_ar_perm_pres {ar ar' tmp : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {cref nsz : Nat}
    (hperm : (arenaClauseLits ar' cref).Perm (arenaClauseLits ar cref))
    (htmp_sub : ∀ l ∈ (tmp.take nsz).map BitVec.toNat, l ∈ arenaClauseLits ar cref)
    (har_sub : ∀ l ∈ arenaClauseLits ar cref,
      l ∈ (tmp.take nsz).map BitVec.toNat ∨
      (vals[l]?.getD 0#8 = 0xFF#8 ∧ (lvl[l / 2]?.getD 0#32).toNat = 0)) :
    (∀ l ∈ (tmp.take nsz).map BitVec.toNat, l ∈ arenaClauseLits ar' cref) ∧
    (∀ l ∈ arenaClauseLits ar' cref,
      l ∈ (tmp.take nsz).map BitVec.toNat ∨
      (vals[l]?.getD 0#8 = 0xFF#8 ∧ (lvl[l / 2]?.getD 0#32).toNat = 0)) :=
  ⟨fun l hl => hperm.mem_iff.mpr (htmp_sub l hl),
   fun l hl => har_sub l (hperm.mem_iff.mp hl)⟩

public theorem viv_clause_fdec_to_trail_dec {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hfd : VivFrameDecOk h vs)
    (hdec : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
      (vs.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs.arena cref) :
    ∀ idx < h.trail_end.toNat,
      let p := (vs.trail[idx]?.getD 0#32).toNat
      0 < (vs.level[p / 2]?.getD 0#32).toNat →
      (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
      vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      p ^^^ 1 ∈ arenaClauseLits vs.arena cref := by
  intro idx hidx p hpos hlt hrsn
  let L := (vs.level[p / 2]?.getD 0#32).toNat
  obtain ⟨hdl_lt, hval, hlvl, hrsn_d⟩ := hfd L (by omega) (by omega)
  let dl := (vs.frame_dec[L]?.getD 0#32).toNat
  obtain ⟨j, hj, htr_j⟩ := hw.vals_pos_on_trail dl hdl_lt hval (by rw [hlvl]; exact hpos)
  have hlv_eq : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    rw [htr_j]; exact hlvl.symm
  have hj_le : j ≤ idx := hw.dec_earliest idx j hidx hj hlv_eq
    ⟨by rw [htr_j, hlvl]; exact hpos, by rw [htr_j]; exact hrsn_d⟩
  have hidx_le : idx ≤ j := hw.dec_earliest j idx hj hidx hlv_eq.symm ⟨hpos, hrsn⟩
  have heq_ij : idx = j := Nat.le_antisymm hidx_le hj_le
  have hp_eq : p = dl := by dsimp only [p]; rw [heq_ij, htr_j]
  change p ^^^ 1 ∈ arenaClauseLits vs.arena cref
  rw [hp_eq]
  exact hdec L (by omega) (by omega)

public theorem viv_clause_fdec_reuse_ff {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {L : Nat} {lit : BitVec 32}
    (hw : CoreWitnessInv F0 F_cur h vs) (hfd : VivFrameDecOk h vs)
    (h1L : 1 ≤ L) (hL : L ≤ h.cur_level.toNat)
    (heq : vs.frame_dec[L]?.getD 0#32 = lit ^^^ 1#32) :
    vs.values[lit.toNat]?.getD 0#8 = 0xFF#8 ∧ (vs.level[lit.toNat / 2]?.getD 0#32).toNat = L := by
  obtain ⟨hdl_lt, hval, hlvl, _⟩ := hfd L h1L hL
  rw [heq, bv32_xor1_toNat] at hdl_lt hval hlvl
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    have := xor1_lt_two_mul hdl_lt
    rwa [nat_xor1_xor1] at this
  have hdiv : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
    have : lit.toNat ^^^ 1 = litNeg lit.toNat := rfl
    rw [this, litNeg_eq]; split <;> omega
  rw [hdiv] at hlvl
  exact ⟨(hw.vals_neg_iff lit.toNat hlit_lt).mpr hval, hlvl⟩

public theorem viv_clause_decide_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {lit : BitVec 32}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hvl_lt : lit.toNat < vs.values.length)
    (hv0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) :
    let dlit := lit ^^^ 1#32
    let nlvl := h.cur_level + 1#64
    let h1 := h.set_cur_level nlvl
    let vs1 : ArrVals :=
      { vs with
        frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl.toNat dlit }
    let vs' := assignVals h1 vs1 dlit 0xFFFFFFFF#32
    vs'.values[lit.toNat]?.getD 0#8 = 0xFF#8 ∧
    (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      vs'.values[l]?.getD 0#8 = 0xFF#8) ∧
    (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (vs.level[l / 2]?.getD 0#32).toNat = 0 →
      (vs'.level[l / 2]?.getD 0#32).toNat = 0) := by
  intro dlit nlvl h1 vs1 vs'
  have hdlit_nat : dlit.toNat = lit.toNat ^^^ 1 := bv32_xor1_toNat lit
  have hdlit_xor : dlit.toNat ^^^ 1 = lit.toNat := by rw [hdlit_nat, nat_xor1_xor1]
  have hv0_d : vs.values[dlit.toNat]?.getD 0#8 = 0#8 := viv_clause_val0_xor1 hw hlit hv0
  have hval_eq : vs'.values = (vs.values.set dlit.toNat 1#8).set lit.toNat 0xFF#8 := by
    show (vs.values.set dlit.toNat 1#8).set (dlit.toNat ^^^ 1) 0xFF#8 = _
    rw [hdlit_xor]
  refine ⟨?_, fun l hl hff => ?_, fun l hl hff hlv0 => ?_⟩
  · rw [hval_eq, List.getElem?_set_self (by rw [List.length_set]; exact hvl_lt)]
    rfl
  · have hne1 : l ≠ lit.toNat := fun heq => by rw [heq, hv0] at hff; cases hff
    have hne2 : l ≠ dlit.toNat := fun heq => by rw [heq, hv0_d] at hff; cases hff
    rw [hval_eq, List.getElem?_set_ne (Ne.symm hne1), List.getElem?_set_ne (Ne.symm hne2)]
    exact hff
  · have hne1 : l ≠ lit.toNat := fun heq => by rw [heq, hv0] at hff; cases hff
    have hne2 : l ≠ dlit.toNat := fun heq => by rw [heq, hv0_d] at hff; cases hff
    have hne_var : l / 2 ≠ dlit.toNat / 2 := by
      intro heq
      have hdiv : dlit.toNat / 2 = lit.toNat / 2 := by
        rw [hdlit_nat]; have : lit.toNat ^^^ 1 = litNeg lit.toNat := rfl
        rw [this, litNeg_eq]; split <;> omega
      rw [hdiv] at heq
      have : lit.toNat ^^^ 1 = litNeg lit.toNat := rfl
      rw [litNeg_eq] at this
      split at this <;> omega
    have hlvl_eq : vs'.level[l / 2]? = vs.level[l / 2]? := by
      show (vs.level.set (dlit.toNat / 2) _)[l / 2]? = vs.level[l / 2]?
      exact List.getElem?_set_ne (Ne.symm hne_var)
    rw [hlvl_eq]; exact hlv0

/-! ## 3. `ArrSet` Carving & `VivRel` Call Lifting Helpers -/

public theorem viv_rel_carve_tags {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} (sub : List ArrayFieldTag) (hsub : sub ⊆ vivFullArrs) (hnd : sub.Nodup)
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) =
      (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h (vivFullArrs.filter (· ∉ sub)) vs ⋆ R)) := by
  ext m
  exact ⟨viv_carve_x hsub vivFullArrs_nodup hnd,
    viv_merge_x hsub vivFullArrs_nodup hnd rfl fun _ _ => rfl⟩

public theorem viv_rel_markgarb_tmp_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (carg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hcr : carg.val.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      vs'.tmp_lits = vs.tmp_lits →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_mark_garbage" [i64, i32] []
      (Arg.var hp, carg, ()) k .auto) m := by
  have hsub : vivMarkGarbArrs ⊆ vivFullArrs := by decide
  refine wp_call_of_spec _ _ (hMark (hp, carg.val, ()) m _ X
    ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) e ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivMarkGarbArrs)) vs ⋆ R,
      r.bounds, viv_arrLensOk_subset hsub r.lens, vivDeduceCoreOk_of_core r.core, r.nodup, hcr,
      viv_carve_x hsub vivFullArrs_nodup vivMarkGarbArrs_nodup hm,
      fun h' vs' m' hmp hdb' hlen' hd' hfd' hnd' _ hrefs hgarb_c hother hun hm' => ?_⟩)
  have hcfg : h.CfgEq h' := hmp.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hun .red_refs (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hun .glue_used (by decide)
  have htmp : vs'.tmp_lits = vs.tmp_lits := hun .tmp_lits (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := hun .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hun .watch_stk (by decide)
  have hlen_m : ArrLensOk h' vivFullArrs vs' := viv_arrLensOk_merge hcfg r.lens hlen' hun
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [hmp.cur_vars, hmp.wlen, hmp.dense_mode, hwv, hws]
    have hs1 : ∀ l al wstk sz,
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk l al sz →
        WatchSliceOk F_cur h.cur_vars.toNat h'.arena_len.toNat vs'.arena wstk l al sz := by
      intro l al wstk sz hs
      induction hs with
      | empty => exact .empty
      | bin h0 h1 h2 h3 h4 _ ih => exact .bin h0 h1 h2 h3 h4 ih
      | large h0 h1 h2 h3 hmem _ ih => exact .large h0 h1 h2 h3 (hrefs ▸ hmem) ih
    have hs2 : ∀ l al wstk sz,
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk l al sz →
        DenseWatchSliceOk F_cur h.cur_vars.toNat h'.arena_len.toNat vs'.arena wstk l al sz := by
      intro l al wstk sz hs
      induction hs with
      | empty => exact .empty
      | bin h0 h1 h2 h3 h4 _ ih => exact .bin h0 h1 h2 h3 h4 ih
      | occ h0 h1 h2 h3 h4 hmem _ ih => exact .occ h0 h1 h2 h3 h4 (hrefs ▸ hmem) ih
    have hwm := r.core.watches
    unfold ModeWatchesInv at hwm ⊢
    split at hwm <;> simp only [*, ↓reduceIte] at *
    · exact ⟨hwm.layout, fun l hl => hs1 l _ vs.watch_stk _ (hwm.slices l hl)⟩
    · exact ⟨hwm.layout, fun l hl => hs2 l _ vs.watch_stk _ (hwm.slices l hl)⟩
  have hw' : CoreWitnessInv F0 F_cur h' vs' := coreWitnessInv_of_vivDeduceCoreOk hd' hwt'
  have hal0 : h.arena_len.toNat ≤ vs.arena.length := by
    have : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
    have := r.bounds.arena_len_le; omega
  have hal' : h'.arena_len.toNat ≤ vs'.arena.length := by
    have : vs'.arena.length = h'.arena_cap.toNat := hlen_m .arena (by decide)
    have := hdb'.arena_len_le; omega
  have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
    viv_denseWatchLargeOk_markGarb_gen hdw0 hmp.dense_mode hmp.cur_vars hmp.arena_len
      (fun ho => hmp.oom.symm.trans ho) hrefs
      (fun l _ => by rw [hwv, hws]; exact List.Sublist.refl _)
      hgarb_c fun q hq hne => by
        obtain ⟨hg, hsz, hlits⟩ := hother q hq hne
        have hwf := r.core.arena.refs_wf q hq
        have hwf' := hd'.arena.refs_wf q (hrefs ▸ hq)
        have hs34 := viv_arena_slot34_of_lits hwf.2.1
          (Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal0))
          (Nat.le_trans hwf'.2.2.1 (Nat.le_trans hwf'.2.2.2.1 hal')) hsz hlits
        exact ⟨hg, hs34.1, hs34.2⟩
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      hlen_m, hw', hfd' r.fdec, hnd', by rw [hmv, hlm_eq]; exact r.lm,
      by rw [hmv, hmrk_eq]; exact r.mrk, hmp.dense_mode.trans r.dm, hmp.cur_vars, hmp.probing,
      by rw [hmp.fuel]; exact Nat.le_refl _, hmp.arena_len, hmp.first_reducible, hmp.tmp_len,
      hmp.min_clr_len,
      hmp.extend_len, hdw', hrefs, hrr, fun a ha => hun a (fun hs => ha (hsub hs)), by rw [hgu]⟩
  exact hk h' vs' m' (r.trans r1) htmp
    (viv_merge_x hsub vivFullArrs_nodup vivMarkGarbArrs_nodup hcfg hun hm')

public theorem viv_rel_unit_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    {hp : BitVec 64} {lit : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_assign_unit" [i64, i32] [Ty.bool]
      (Arg.var hp, Arg.var lit, ()) k .auto) m := by
  have hsub : assignUnitArrs ⊆ vivFullArrs := by decide
  have hm_c := viv_carve_x hsub vivFullArrs_nodup (by decide) hm
  refine wp_call_of_spec _ _ (hUnit (hp, lit, ()) m _ X ?_)
  have hlen_au := viv_arrLensOk_subset hsub r.lens
  have hct := Clause.coreWitnessInv_toClauseTrailOk r.core
  have hauok : AssignUnitOk F0 F_cur h vs :=
    ⟨r.bounds.max_vars_lt, r.bounds.cur_vars_le, r.bounds.trail_end_le, r.bounds.propagated_le,
      h.cur_level.isLt, hlen_au, hct⟩
  refine ⟨F0, F_cur, h, vs, _, hauok, fun _ => hent, hm_c, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs_au m' h' hpost hm'
  have hcfg : h.CfgEq h' := by rfl
  have hok' := hpost.ok_post
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := r.bounds.max_vars_lt
      arena_cap_lt := r.bounds.arena_cap_lt
      wcap_lt := r.bounds.wcap_lt
      cur_vars_le := hok'.cur_vars_le
      arena_len_le := r.bounds.arena_len_le
      wlen_le := r.bounds.wlen_le
      trail_end_le := hok'.trail_end_le
      propagated_le := hok'.propagated_le }
  have hlen' : ArrLensOk h' vivFullArrs vs_au :=
    viv_arrLensOk_merge hcfg r.lens hok'.arr_lens hpost.unowned_eq
  have har_eq : vs_au.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hwv_eq : vs_au.watch_vec = vs.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws_eq : vs_au.watch_stk = vs.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hlm_eq : vs_au.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hmrk_eq : vs_au.mark = vs.mark := hpost.unowned_eq .mark (by decide)
  have hrr_eq : vs_au.red_refs = vs.red_refs := hpost.unowned_eq .red_refs (by decide)
  have hgu_eq : vs_au.glue_used = vs.glue_used := hpost.unowned_eq .glue_used (by decide)
  have har_inv : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs_au.arena := by
    rw [har_eq]; exact r.core.arena
  have hmw_inv : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_au.arena vs_au.watch_vec vs_au.watch_stk := by
    rw [har_eq, hwv_eq, hws_eq]; exact r.core.watches
  have hcw' := Forward.coreWitnessInv_of_clauseTrailOk_lvl0 hok'.trail_ok hpost.cur_level_zero
    har_inv hmw_inv (har_eq ▸ r.core.srch_ok)
  have hfd' : VivFrameDecOk h' vs_au := viv_frameDecOk_of_curLevel_zero hpost.cur_level_zero
  have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs_au := fun hdw hdm l hl => by
    rw [hwv_eq, hws_eq, har_eq]; exact hdw hdm l hl
  have r1 : VivRel F0 F_cur hp h vs e h' vs_au e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hb', viv_capBounds_of_cfgEq hcfg r.cap, hlen', hcw', hfd',
      by rw [har_eq]; exact r.nodup, by rw [hlm_eq]; exact r.lm, by rw [hmrk_eq]; exact r.mrk,
      r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, hdw', by rw [har_eq]; rfl, hrr_eq,
      fun a ha => hpost.unowned_eq a (fun hs => ha (hsub hs)), by rw [hgu_eq]⟩
  exact hk ok h' vs_au m' (r.trans r1) (fun h => (hpost.on_false_lt hlit_lt h).1)
    (viv_merge_x hsub vivFullArrs_nodup (by decide) hcfg hpost.unowned_eq hm')

public theorem viv_rel_bt_pres_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (targ : Arg Val i64)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      h'.cur_level.toNat = min h.cur_level.toNat targ.val.toNat →
      h'.oom = h.oom →
      h'.confl_type = h.confl_type →
      (∀ a, a ∉ vivUnreasonArrs → vs' a = vs a) →
      (∀ l < 2 * h.cur_vars.toNat, (vs.level[l / 2]?.getD 0#32).toNat ≤ targ.val.toNat →
        vs'.values[l]?.getD 0#8 = vs.values[l]?.getD 0#8 ∧
        (vs'.level[l / 2]?.getD 0#32).toNat = (vs.level[l / 2]?.getD 0#32).toNat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
      (Arg.var hp, targ, ()) k .auto) m := by
  have hBtArr := backtrackArrSetSpec_of_spec vivFullArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivFullArrs) hBt
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h vivFullArrs vs ⋆
      (array64 (hp - 2304#64) e ⋆ R)) m := by framecalc using hm
  refine wp_call_of_spec _ _ (hBtArr (hp, targ.val, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) e ⋆ R,
      viv_tier_backtrackOk r.bounds r.core.cur_level_le r.lens, hm1, ?_⟩)
  dsimp only
  split
  · rename_i hle
    exact hk h vs m (r.trans (VivRel.self r)) (Nat.min_eq_left hle).symm rfl rfl
      (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩) hm
  · rename_i hne
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' hbt hm'
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' targ.val
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    have hcfg : h.CfgEq h' := by cases h; rfl
    have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
    have hal : h'.arena_len = h.arena_len := by cases h; rfl
    have hwl : h'.wlen = h.wlen := by cases h; rfl
    have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
    have hinc : h'.inconsistent = h.inconsistent := by cases h; rfl
    have hcl : h'.cur_level = targ.val := by cases h; rfl
    have hprob : h'.probing = h.probing := by cases h; rfl
    have hfl : h'.fuel = h.fuel := by cases h; rfl
    have hte1 : h'.trail_end = te' := by cases h; rfl
    have hpr1 : h'.propagated = prop' := by cases h; rfl
    have ⟨hpt, hpb, hvl, hll, hrl, htrl, htp, hhp, hps, hte_le, hpr_le, _, _, _,
      hlvl_p, _, hti⟩ := hbt
    have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
    have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
    have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
    have hdb : DenseHdrBounds h := r.bounds
    have hdb' : DenseHdrBounds h' :=
      { max_vars_lt := by rw [hmv]; exact hdb.max_vars_lt
        arena_cap_lt := by rw [hac]; exact hdb.arena_cap_lt
        wcap_lt := by rw [hwc]; exact hdb.wcap_lt
        cur_vars_le := by rw [hcv, hmv]; exact hdb.cur_vars_le
        arena_len_le := by rw [hal, hac]; exact hdb.arena_len_le
        wlen_le := by rw [hwl, hwc]; exact hdb.wlen_le
        trail_end_le := by rw [hte1, hcv]; exact Nat.le_trans hte_le hdb.trail_end_le
        propagated_le := by rw [hte1, hpr1]; exact hpr_le }
    have hlen : ArrLensOk h vivFullArrs vs := r.lens
    have hlen_u : ArrLensOk h' vivFullArrs vs' := fun a ha => by
      have hel : expectedArrLen h' a = expectedArrLen h a := expectedArrLen_congr_hdr hcfg a
      rw [hel]
      cases a <;> first
        | exact hvl.trans (hlen .values ha)
        | exact hpt.trans (hlen .phases_target ha)
        | exact hpb.trans (hlen .phases_best ha)
        | exact hll.trans (hlen .level ha)
        | exact hrl.trans (hlen .reason ha)
        | exact htrl.trans (hlen .trail ha)
        | exact htp.trans (hlen .trail_pos ha)
        | exact hhp.trans (hlen .heap ha)
        | exact hps.trans (hlen .pos ha)
        | exact hlen _ ha
    have hcl_lt : targ.val.toNat < h.cur_level.toNat := Nat.lt_of_not_le hne
    have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
      have htl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
      have := hdb.trail_end_le; have := hdb.cur_vars_le; omega
    have hbti := coreWitnessInv_toBacktrackTrailInv r.core hte_len
    have hw' := coreWitnessInv_of_backtrack (h' := h') (vs' := vs')
      r.core hte_len hcl_lt hcv hal hwl hdm' hinc hcl rfl rfl rfl rfl hbt
    have hfd' : VivFrameDecOk h' vs' :=
      viv_frameDecOk_of_backtrack r.fdec hcv hcl hcl_lt rfl hbti hbt
    have hun : ∀ a, a ∉ vivUnreasonArrs → vs' a = vs a := fun a ha => by
      cases a <;> first | exact absurd (by decide) ha | rfl
    have hpres : ∀ l < 2 * h.cur_vars.toNat,
        (vs.level[l / 2]?.getD 0#32).toNat ≤ targ.val.toNat →
        vs'.values[l]?.getD 0#8 = vs.values[l]?.getD 0#8 ∧
        (vs'.level[l / 2]?.getD 0#32).toNat = (vs.level[l / 2]?.getD 0#32).toNat := by
      intro l hl hle
      have ⟨_, _, _, hval_p, _, _⟩ := hti hbti
      refine ⟨?_, ?_⟩
      · show vals'[l]?.getD 0#8 = vs.values[l]?.getD 0#8
        rw [hval_p l hl, ite_eq_left hle]
      · show (lvl'[l / 2]?.getD 0#32).toNat = (vs.level[l / 2]?.getD 0#32).toNat
        rw [hlvl_p (l / 2) (by omega) hle]
    have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
      ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap, hlen_u, hw', hfd',
        by rw [hal]; exact r.nodup, by rw [hmv]; exact r.lm, by rw [hmv]; exact r.mrk,
        hdm'.trans r.dm, hcv, hprob, by rw [hfl]; exact Nat.le_refl _, hal, (by cases h; rfl),
        (by cases h; rfl), (by cases h; rfl), (by cases h; rfl),
        fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep hdw0 hdm' hcv hal
          (fun ho => by cases h; exact ho) rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩),
        by rw [hal], rfl,
        fun a ha => hun a (fun hu => ha ((by decide : vivUnreasonArrs ⊆ vivFullArrs) hu)), rfl⟩
    exact hk h' vs' m' (r.trans r1) (by rw [hcl]; exact (Nat.min_eq_right (by omega)).symm)
      (by cases h; rfl) (by cases h; rfl) hun hpres (by framecalc using hm')

public theorem viv_rel_sort_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {sz : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hsz : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 h { vs with tmp_lits := tmp' } ext →
      (tmp'.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h vivFullArrs { vs with tmp_lits := tmp' } ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_sort_by_counts" [i64, i32] []
      (Arg.var hp, Arg.var sz, ()) k .auto) m := by
  have hsub : vivSiftCountsArrs ⊆ vivFullArrs := by decide
  have hm1 := viv_carve_x hsub vivFullArrs_nodup vivSiftCountsArrs_nodup hm
  refine wp_call_of_spec _ _ (hSort (hp, sz, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivSiftCountsArrs)) vs ⋆ R,
      r.bounds.max_vars_lt, viv_arrLensOk_subset hsub r.lens, hsz, htmp, hm1,
      fun tmp' m' htl' hperm _ hm' => ?_⟩)
  exact hk tmp' m' (viv_rel_of_tmp r htl') hperm
    (viv_merge_x hsub vivFullArrs_nodup vivSiftCountsArrs_nodup rfl
      (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl) hm')

public theorem viv_rel_best_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {sz : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hsz : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ bi : BitVec 32,
      (bi ≠ 0xFFFFFFFF#32 → bi.toNat < 2 * h.cur_vars.toNat ∧ vs.values[bi.toNat]?.getD 0#8 = 1#8) →
      wp Γ Q X (k (bi, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_best_implied" [i64, i32] [i32]
      (Arg.var hp, Arg.var sz, ()) k .auto) m := by
  have hsub : vivBestImpliedArrs ⊆ vivFullArrs := by decide
  have hm1 := viv_carve_x hsub vivFullArrs_nodup vivBestImpliedArrs_nodup hm
  exact wp_call_of_spec _ _ (hBest (hp, sz, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivBestImpliedArrs)) vs ⋆ R,
      r.bounds.max_vars_lt, r.bounds.cur_vars_le, hsz,
      viv_arrLensOk_subset hsub r.lens, r.core.vals_domain, htmp, hm1, hk⟩)

public theorem viv_rel_finish_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {cref nsz implied : BitVec 32} {confl all_done : Bool}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hoom : h.oom = 0#64)
    (hsz_le : nsz.toNat ≤ h.max_vars.toNat)
    (hcr : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz_ar : nsz.toNat ≤ arenaClauseSize vs.arena cref.toNat)
    (hnd_tmp : ((vs.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub : ∀ l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vs.arena cref.toNat)
    (har_sub : ∀ l ∈ arenaClauseLits vs.arena cref.toNat,
      l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
      (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0))
    (hdec : implied = 0xFFFFFFFF#32 → h.cur_level.toNat = nsz.toNat →
      ∀ i < h.trail_end.toNat,
        let p := (vs.trail[i]?.getD 0#32).toNat
        0 < (vs.level[p / 2]?.getD 0#32).toNat →
        (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
        vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
        p ^^^ 1 ∈ arenaClauseLits vs.arena cref.toNat)
    (hcok : confl = true → VivConflictOk F_cur h vs)
    (himp : confl = false → implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    (hall : confl = false → implied = 0xFFFFFFFF#32 → all_done = true →
      h.confl_type = 0#64 ∧
      ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 h' vs' ext' →
      (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (rv, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_finish" [i64, i32, i32, .bool, i32, .bool]
      [i64] (Arg.var hp, Arg.var cref, Arg.var nsz, Arg.var confl, Arg.var implied,
        Arg.var all_done, ()) k .auto) m := by
  refine wp_call_of_spec _ _ (hFinish (hp, cref, nsz, confl, implied, all_done, ()) m _ X
    ⟨F0, F_cur, ext, h, vs, R, r.m6, r.bounds, r.cap, r.lens, r.core, r.fdec,
      r.nodup, r.dw hdw0, r.lm, r.mrk, r.dm, hoom, hsz_le, hcr, hng, hsz_ar, hnd_tmp, htmp_sub,
      har_sub, hdec, hcok, himp, hall, hm,
      fun rv ext' h' vs' m' hcfg hm6' hmrel' hdb' hlen' hw' hfd' hnd' hlm' hmrk' hdm'
        hcv' hpb' hfl' _ hal' hfr' htl' hmcl' hext' hdw' harefs' hrr' hun' hgu23' hret huns
        hm' => ?_⟩)
  exact hk rv ext' h' vs' m'
    (r.trans ⟨hcfg, hm6', hmrel', hdb', viv_capBounds_of_cfgEq hcfg r.cap, hlen', hw', hfd', hnd',
      hlm', hmrk', hdm', hcv', hpb', hfl', hal', hfr', htl', hmcl', hext', hdw', harefs', hrr',
      hun', hgu23'⟩)
    hret huns hm'

/-! ## 4. Array Footprint Carve / Uncarve / Merge Helpers -/

public theorem viv_rel_merge_tags {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs vs' : ArrVals} (sub : List ArrayFieldTag) (hsub : sub ⊆ vivFullArrs) (hnd : sub.Nodup)
    (hun : ∀ a, a ∉ sub → vs' a = vs a) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (vivFullArrs.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs' ⋆ R) m := by
  have hrest : ArrSet h (vivFullArrs.filter (· ∉ sub)) vs =
      ArrSet h (vivFullArrs.filter (· ∉ sub)) vs' :=
    (ArrSet.congr_vals fun a ha => hun a (by
      simp only [List.mem_filter, decide_not, Bool.not_eq_true',
        decide_eq_false_iff_not] at ha
      exact ha.2)).symm
  rw [hrest] at hm
  exact viv_merge_x hsub vivFullArrs_nodup hnd (FullHdr.CfgEq.refl h) hun (by framecalc using hm)

private theorem viv_arrSet_1 (h : FullHdr) (t : ArrayFieldTag) (vs : ArrVals) :
    ArrSet h [t] vs = arrAtom h t vs := by
  simp only [ArrSet, List.map, ArrSet.sepL, sep_emp]

private theorem viv_arrSet_3 (h : FullHdr) (t1 t2 t3 : ArrayFieldTag) (vs : ArrVals) :
    ArrSet h [t1, t2, t3] vs = (arrAtom h t1 vs ⋆ (arrAtom h t2 vs ⋆ arrAtom h t3 vs)) := by
  simp only [ArrSet, List.map, ArrSet.sepL, sep_emp]

private theorem viv_arrSet_4 (h : FullHdr) (t1 t2 t3 t4 : ArrayFieldTag) (vs : ArrVals) :
    ArrSet h [t1, t2, t3, t4] vs =
      (arrAtom h t1 vs ⋆ (arrAtom h t2 vs ⋆ (arrAtom h t3 vs ⋆ arrAtom h t4 vs))) := by
  simp only [ArrSet, List.map, ArrSet.sepL, sep_emp]

public theorem viv_arena_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena] (by decide) (by decide), viv_arrSet_1] at hm
  exact hm

public theorem viv_arena_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena] (by decide) (by decide), viv_arrSet_1]
  exact hm

public theorem viv_arena_merge {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h vivFullArrs { vs with arena := ar' } ⋆ R) m := by
  refine viv_rel_merge_tags (vs := vs) [ArrayFieldTag.arena] (by decide) (by decide)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) R ?_
  rw [viv_arrSet_1]
  exact hm

public theorem viv_tmp_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits] (by decide) (by decide), viv_arrSet_1] at hm
  exact hm

public theorem viv_tmp_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits] (by decide) (by decide), viv_arrSet_1]
  exact hm

public theorem viv_filter_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.arena, .tmp_lits, .values, .level])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena, .tmp_lits, .values, .level]
    (by decide) (by decide), viv_arrSet_4] at hm
  dsimp only [arrAtom] at hm
  framecalc using hm

public theorem viv_filter_merge {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.arena, .tmp_lits, .values, .level])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h vivFullArrs { vs with tmp_lits := tmp' } ⋆ R) m := by
  refine viv_rel_merge_tags (vs := vs) [ArrayFieldTag.arena, .tmp_lits, .values, .level]
    (by decide) (by decide)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) R ?_
  rw [viv_arrSet_4]
  dsimp only [arrAtom]
  framecalc using hm

public theorem viv_unit_chk_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.arena, .values, .level, .reason])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena, .values, .level, .reason]
    (by decide) (by decide), viv_arrSet_4] at hm
  dsimp only [arrAtom] at hm
  framecalc using hm

public theorem viv_unit_chk_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.arena, .values, .level, .reason])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena, .values, .level, .reason]
    (by decide) (by decide), viv_arrSet_4]
  dsimp only [arrAtom]
  framecalc using hm

public theorem viv_loop_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.frame_dec vs.frame_dec ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.tmp_lits, .values, .frame_dec])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits, .values, .frame_dec]
    (by decide) (by decide), viv_arrSet_3] at hm
  dsimp only [arrAtom] at hm
  framecalc using hm

public theorem viv_loop_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.frame_dec vs.frame_dec ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.tmp_lits, .values, .frame_dec])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits, .values, .frame_dec]
    (by decide) (by decide), viv_arrSet_3]
  dsimp only [arrAtom]
  framecalc using hm

public theorem viv_mi_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.tmp_lits, .values, .trail_pos])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits, .values, .trail_pos]
    (by decide) (by decide), viv_arrSet_3] at hm
  dsimp only [arrAtom] at hm
  framecalc using hm

public theorem viv_mi_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter
          (· ∉ [ArrayFieldTag.tmp_lits, .values, .trail_pos])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits, .values, .trail_pos]
    (by decide) (by decide), viv_arrSet_3]
  dsimp only [arrAtom]
  framecalc using hm

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
