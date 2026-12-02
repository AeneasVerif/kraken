/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
public import LeanQbe.T.Examples.Kissat.Src.Parse
import LeanQbe.T.Examples.Kissat.Spec.Parse
import LeanQbe.T.Examples.Kissat.Proofs.Parse
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_activate_literal
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_clause
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_tumble_finish
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_dimacs_body_impl
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_dimacs_body
import LeanQbe.T.Examples.Kissat.Proof.Parse.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Parse.Tumble
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shim for `Parse` (`Proof.Parse.Shim`)

Bridges legacy `Proof.Parse.Spec.specs` / `Proof.Parse.Spec.deps` to the canonical FrameCalc WP
proofs under `Proofs.Parse.*` (`0` `public section`, `0` public `*_wp` names per R10b).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Parse.Shim

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Proofs.Parse
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Parse
open LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
open Kraken.Bedrock2.Test

/-! ## 1. Framed Callee Bridges (`parseExtra`) -/

private theorem assignAtLevel_bridge {Γ : Env} (c : FullCfg)
    (hAssign : Γ.Has "kissat_assign_at_level" Proof.Spec.fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith (parseExtra c parseClauseArrs)) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, _, _, hin, hout, hm_f⟩ :=
    reconstruct_parseMem_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseClauseArrs vs (toArrVals s_ex))).withHdr h
  have hva_eq : s0.core.vals = vs.values := hin .values (by decide)
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := Proof.Dense.Shim.hdr_cap_toNat_eqs c s0
  obtain ⟨hcv_s, _, _, hte_s, _, _, hmcl_s⟩ := Proof.Dense.Shim.hdr_cur_toNat_eqs c s0 hlen_s
  rw [hhdr] at hcv_s hte_s hmcl_s
  have hmv_eq : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  refine hAssign (c.hdr, lit, rsn, alvl, ()) m Q X ⟨c, s0, R, rfl, hlen_s, hm_f, ?_⟩
  by_cases hguard : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · have hguard' : s0.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s0.core.trail_end ∨
        s0.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8 := by
      rw [← hcv_s, ← hte_s, ← hmv_eq, hva_eq]; exact hguard
    rw [ite_eq_left_of_eq_true _ _ (eq_true hguard')]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hguard)] at hQ
    exact hQ
  · have hguard' : ¬ (s0.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s0.core.trail_end ∨
        s0.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
      intro hg; apply hguard; rw [← hcv_s, ← hte_s, ← hmv_eq, hva_eq] at hg; exact hg
    rw [ite_eq_right_of_eq_false _ _ (eq_false hguard')]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hguard)] at hQ
    dsimp only at *
    intro flags' unass' phases' m' hfl_len hph_len hm'
    have hte_inc : BitVec.ofNat 64 (s0.core.trail_end + 1) = h.trail_end + 1#64 := by
      have hte_bv : BitVec.ofNat 64 s0.core.trail_end = h.trail_end :=
        congrArg FullHdr.trail_end hhdr
      rw [← hte_bv]; exact BitVec.ofNat_add _ 1
    let unfl' := if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed
    let h' := ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed unfl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set (lit.toNat / 2) alvl
        reason := vs.reason.set (lit.toNat / 2) (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    let s' : FullState :=
      { core :=
          { s0.core with
            unassigned := unass'
            unflushed := if alvl = 0#32 then s0.core.unflushed + 1#64 else s0.core.unflushed
            trail_end := s0.core.trail_end + 1
            vals := (s0.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', lvl := s0.core.lvl.set (lit.toNat / 2) alvl
            rsns := s0.core.rsns.set (lit.toNat / 2) (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
            trl := s0.core.trl.set s0.core.trail_end lit
            trail_pos := s0.core.trail_pos.set (lit.toNat / 2)
              (BitVec.ofNat 32 s0.core.trail_end) }
        scratch := { s0.scratch with phases := phases' } }
    have hhdr' : toFullHdr c s' = h' :=
      toFullHdr_assignAtLevel_full s0 hhdr unass' alvl _ flags' _ _ _ _ phases' _ hte_inc
    have hin' : ∀ a ∈ parseClauseArrs, (toArrVals s') a = vs' a := fun a ha => by
      have hlv : s0.core.lvl = vs.level := hin .level (by decide)
      have hrs : s0.core.rsns = vs.reason := hin .reason (by decide)
      have htr : s0.core.trl = vs.trail := hin .trail (by decide)
      have htp : s0.core.trail_pos = vs.trail_pos := hin .trail_pos (by decide)
      dsimp only [toArrVals, ArrVals.get, s', vs']
      cases a with
      | values => rw [hva_eq]
      | flags => rfl
      | level => rw [hlv]
      | reason => rw [hrs]
      | trail => rw [htr, hte_s]
      | trail_pos => rw [htp, hte_s]
      | phases => rfl
      | _ => exact hin _ ha
    have hout' : ∀ a ∉ parseClauseArrs, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
      cases a <;> first | exact absurd (by decide) ha | exact hout _ ha
    have hcfg' : (toFullHdr c s_ex).CfgEq h' := hcfg
    have hmcl' : h'.min_clr_len.toNat ≤ c.max_vars := by
      have hmcl_eq : h'.min_clr_len = h.min_clr_len := rfl
      rw [hmcl_eq, hmcl_s]; exact hlen_s.core_ok.min_clr_len_le
    have hm_o := open_parseMem_with_ex (by decide) hlen_ex hcfg' hmcl' hhdr' hin' hout' hm'
    exact hQ flags' unass' phases' m' (hfl_len.trans hmv_eq.symm) (hph_len.trans hmv_eq.symm) hm_o

private theorem newClause_bridge {Γ : Env} (c : FullCfg)
    (hNew : Γ.Has "kissat_new_clause" Proof.Clause.Spec.fullAddClauseSpec) :
    Γ.Has "kissat_new_clause" (newClauseSpecWith (parseExtra c parseClauseArrs)) := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hwat, hcl0, hdm,
    hlen_le, hdisj, hm, hQ⟩
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, hcl_s, hel_s, hin, hout, hm_f⟩ :=
    reconstruct_parseMem_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseClauseArrs vs (toArrVals s_ex))).withHdr h
  obtain ⟨hmv_c, _, _, _, _, _, hec_c, _, _⟩ := Proof.Dense.Shim.hdr_cap_toNat_eqs c s0
  obtain ⟨hcv_s, hal_s, _, _, _, _, _⟩ := Proof.Dense.Shim.hdr_cur_toNat_eqs c s0 hlen_s
  rw [hhdr] at hcv_s hal_s
  have hmv_eq : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by rw [← hhdr]; exact hec_c
  have hcore0 : CoreWitnessInv F0 F_cur (toFullHdr c s0) (toArrVals s0) := by
    have h1 := Proof.Dense.Shim.coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide)) (hin .reason (by decide))
      (hin .trail (by decide)) (hin .trail_pos (by decide)) (hin .frame_trail (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide)) hw
    rwa [← hhdr] at h1
  have hwat0 : DenseWatchLargeOk (toFullHdr c s0) (toArrVals s0) := by
    have h1 := Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl
      (hin .arena (by decide)).symm (hin .watch_vec (by decide)).symm
      (hin .watch_stk (by decide)).symm
    rwa [← hhdr] at h1
  have hw0 := Proof.Dense.Shim.coreWitnessInv_to_legacy hlen_s
    (by rw [hhdr, hcl_s]) (Proof.Dense.Shim.frameDecOk_of_level0 (by rw [hhdr]; exact hcl0))
    hcore0 hwat0
  have hdm0 : s0.core.dense_mode = 0#64 := (congrArg FullHdr.dense_mode hhdr).trans hdm
  have htmp_eq : s0.core.tmp = vs.tmp_lits := hin .tmp_lits (by decide)
  have hdisj0 : 2 ≤ len.toNat →
      (∀ l, l ∈ List.map BitVec.toNat (List.take len.toNat s0.core.tmp) →
        l < 2 * s0.core.cur_vars) ∧
      (List.map (fun x => x.toNat / 2) (List.take len.toNat s0.core.tmp)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (List.map BitVec.toNat (List.take len.toNat s0.core.tmp))) := by
    intro h2; have h1 := hdisj h2; rw [← htmp_eq, hcv_s] at h1; exact h1
  refine hNew (c.hdr, len, glue, red, ()) m Q X
    ⟨c, F0, F_cur, s0, R, rfl, hlen_s, hw0, hdm0, hmv_eq ▸ hlen_le, hdisj0, hm_f, ?_⟩
  by_cases hlt : BitVec.toNat len < 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hQ
    exact hQ
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hQ
    by_cases heq2 : BitVec.toNat len = 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq2)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true heq2)] at hQ
      dsimp only at *
      intro r flags' wvec' wstk' wlen' wusable' nb' wsort' m' hres hlen' hw' hm'
      let wlen'_bv := BitVec.ofNat 64 wlen'
      have hwlen'_n : wlen'_bv.toNat = wlen' :=
        bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen'.core_ok.wlen_le c.hwcap)
      let h' := ((h.set_wlen wlen'_bv).set_wusable wusable').set_num_binary nb'
      let s' : FullState :=
        { core :=
            { s0.core with
              wlen := wlen', wusable := wusable', num_binary := nb'
              flags := flags', wvec := wvec', wstk := wstk' }
          scratch := { s0.scratch with wsort := wsort' } }
      have hhdr' : toFullHdr c s' = h' :=
        toFullHdr_newClause2 s0 hhdr wlen' wusable' nb' flags' wvec' wstk' wsort'
      let vs' : ArrVals :=
        { vs with flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      have hin' : ∀ a ∈ parseClauseArrs, (toArrVals s') a = vs' a := fun a ha => by
        cases a <;> first | rfl | exact hin _ ha
      have hext' : s'.scratch.extend_len ≤ c.extend_cap := by
        change s0.scratch.extend_len ≤ c.extend_cap
        rw [hel_s, ← hec_eq]; exact hb.extend_len_le
      have hcore' := Proof.Dense.Shim.coreWitnessInv_congr_vals
        (hin' .values (by decide)).symm (hin' .level (by decide)).symm
        (hin' .reason (by decide)).symm (hin' .trail (by decide)).symm
        (hin' .trail_pos (by decide)).symm (hin' .frame_trail (by decide)).symm
        (hin' .watch_vec (by decide)).symm (hin' .arena (by decide)).symm
        (hin' .watch_stk (by decide)).symm
        (hhdr' ▸ Proof.Dense.Shim.coreWitnessInv_of_legacy hlen' hw')
      have hwat' := Proofs.Dense.denseWatchLargeOk_congr
        (hhdr' ▸ Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
        rfl rfl rfl rfl (hin' .arena (by decide)) (hin' .watch_vec (by decide))
        (hin' .watch_stk (by decide))
      have hm_o := open_parseMem (as := parseClauseArrs) (by decide) hlen' hm'
      rw [hhdr', ArrSet.congr_vals hin'] at hm_o
      exact hQ r flags' wvec' wstk' wlen'_bv wusable' nb' wsort' m' hres
        (show ParseHdrBounds h' from hhdr' ▸ parseHdrBounds_of_legacy hlen' hext')
        (show ArrLensOk h' parseClauseArrs vs' from hhdr' ▸ fun a ha => by
          rw [← hin' a ha]
          exact Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseClauseArrs) (by decide) a ha)
        hcore' hwat' hm_o
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq2)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false heq2)] at hQ
      dsimp only at *
      intro r arena' alen' wvec' wstk' wlen' wusable' fred' ni' nr' wsort' m'
        hres hlen' hw' href_mon hnodup_imp hpos hm'
      let alen'_bv := BitVec.ofNat 64 alen'
      let wlen'_bv := BitVec.ofNat 64 wlen'
      have halen'_n : alen'_bv.toNat = alen' :=
        bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen'.core_ok.arena_len_le c.harena)
      have hwlen'_n : wlen'_bv.toNat = wlen' :=
        bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen'.core_ok.wlen_le c.hwcap)
      have hal_bv : BitVec.ofNat 64 s0.core.arena_len = h.arena_len :=
        congrArg FullHdr.arena_len hhdr
      let h' := (((((h.set_arena_len alen'_bv).set_wlen wlen'_bv).set_wusable
        wusable').set_first_reducible fred').set_num_irred ni').set_num_redundant nr'
      let s' : FullState :=
        { core :=
            { s0.core with
              arena_len := alen', wlen := wlen', wusable := wusable'
              first_reducible := fred', num_irred := ni', num_redundant := nr'
              arena := arena', wvec := wvec', wstk := wstk' }
          scratch := { s0.scratch with wsort := wsort' } }
      have hhdr' : toFullHdr c s' = h' :=
        toFullHdr_newClauseN s0 hhdr alen' wlen' wusable' fred' ni' nr' arena' wvec' wstk' wsort'
      let vs' : ArrVals :=
        { vs with arena := arena', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      have hin' : ∀ a ∈ parseClauseArrs, (toArrVals s') a = vs' a := fun a ha => by
        cases a <;> first | rfl | exact hin _ ha
      have hext' : s'.scratch.extend_len ≤ c.extend_cap := by
        change s0.scratch.extend_len ≤ c.extend_cap
        rw [hel_s, ← hec_eq]; exact hb.extend_len_le
      have hcore' := Proof.Dense.Shim.coreWitnessInv_congr_vals
        (hin' .values (by decide)).symm (hin' .level (by decide)).symm
        (hin' .reason (by decide)).symm (hin' .trail (by decide)).symm
        (hin' .trail_pos (by decide)).symm (hin' .frame_trail (by decide)).symm
        (hin' .watch_vec (by decide)).symm (hin' .arena (by decide)).symm
        (hin' .watch_stk (by decide)).symm
        (hhdr' ▸ Proof.Dense.Shim.coreWitnessInv_of_legacy hlen' hw')
      have har0 : s0.core.arena = vs.arena := hin .arena (by decide)
      have href_eq0 : arenaClauseRefs vs.arena h.arena_len.toNat = fullArenaClauseRefs s0 := by
        rw [← har0, hal_s]
        exact Proof.Dense.Shim.arenaClauseRefs_eq_legacy s0.core
      have href_eq' : arenaClauseRefs arena' alen'_bv.toNat = fullArenaClauseRefs s' := by
        rw [halen'_n]
        exact Proof.Dense.Shim.arenaClauseRefs_eq_legacy s'.core
      have hwat' := Proofs.Dense.denseWatchLargeOk_congr
        (hhdr' ▸ Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
        rfl rfl rfl rfl (hin' .arena (by decide)) (hin' .watch_vec (by decide))
        (hin' .watch_stk (by decide))
      have hm_o := open_parseMem (as := parseClauseArrs) (by decide) hlen' hm'
      rw [hhdr', ArrSet.congr_vals hin'] at hm_o
      exact hQ r arena' alen'_bv wvec' wstk' wlen'_bv wusable' fred' ni' nr' wsort' m'
        (hal_bv ▸ hres)
        (show ParseHdrBounds h' from hhdr' ▸ parseHdrBounds_of_legacy hlen' hext')
        (show ArrLensOk h' parseClauseArrs vs' from hhdr' ▸ fun a ha => by
          rw [← hin' a ha]
          exact Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseClauseArrs) (by decide) a ha)
        hcore' hwat'
        (fun ref href => by rw [href_eq']; exact href_mon ref (href_eq0 ▸ href))
        (fun hnd0 => by
          rw [halen'_n]
          exact Proof.Dense.Shim.arenaVarsNodup_of_legacy
            (hnodup_imp (Proof.Dense.Shim.arenaVarsNodup_to_legacy
              (by rw [har0, ← hal_s]; exact hnd0))))
        (fun hr => by
          have hr' : r = BitVec.ofNat 64 s0.core.arena_len := hal_bv.symm ▸ hr
          obtain ⟨h1, h2, h3, h4⟩ := hpos hr'
          refine ⟨by rw [halen'_n, hal_s]; exact h1,
            by rw [href_eq', hal_s]; exact h2,
            by rw [hal_s]; exact h3,
            by rw [hal_s, ← htmp_eq]; exact h4⟩)
        hm_o

private theorem searchPropagate_bridge {Γ : Env} (c : FullCfg)
    (hProp : Γ.Has "kissat_search_propagate" Proof.PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (searchPropagateParseSpecWith (parseExtra c parseArrs)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd_ar, hcl0, hdm, hpb,
    hm, hQ⟩
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, hcl_s, hel_s, hin, _, hm_f⟩ :=
    reconstruct_parseM6_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseArrs vs (toArrVals s_ex))).withHdr h
  obtain ⟨_, _, _, _, _, _, hec_c, _, _⟩ := Proof.Dense.Shim.hdr_cap_toNat_eqs c s0
  obtain ⟨_, hal_s, _, _, _, _, _⟩ := Proof.Dense.Shim.hdr_cur_toNat_eqs c s0 hlen_s
  rw [hhdr] at hal_s
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by rw [← hhdr]; exact hec_c
  obtain ⟨hcok, hm6_ok⟩ := (m6Geom_iff c ext).mp hm6
  have hcore0 : CoreWitnessInv F0 F_cur (toFullHdr c s0) (toArrVals s0) := by
    have h1 := Proof.Dense.Shim.coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide)) (hin .reason (by decide))
      (hin .trail (by decide)) (hin .trail_pos (by decide)) (hin .frame_trail (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide)) hw
    rwa [← hhdr] at h1
  have hwat0 : DenseWatchLargeOk (toFullHdr c s0) (toArrVals s0) := by
    have h1 := Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl
      (hin .arena (by decide)).symm (hin .watch_vec (by decide)).symm
      (hin .watch_stk (by decide)).symm
    rwa [← hhdr] at h1
  have hw0 := Proof.Dense.Shim.coreWitnessInv_to_legacy hlen_s
    (by rw [hhdr, hcl_s]) (Proof.Dense.Shim.frameDecOk_of_level0 (by rw [hhdr]; exact hcl0))
    hcore0 hwat0
  have hnd0 : FullArenaVarsNodup s0 := by
    have har0 : s0.core.arena = vs.arena := hin .arena (by decide)
    exact Proof.Dense.Shim.arenaVarsNodup_to_legacy (by rw [← hal_s, har0]; exact hnd_ar)
  have hdm0 : s0.core.dense_mode = 0#64 := (congrArg FullHdr.dense_mode hhdr).trans hdm
  have hpb0 : s0.core.probing = 0#64 := (congrArg FullHdr.probing hhdr).trans hpb
  refine hProp (c.hdr, ()) m Q X ⟨c, F0, F_cur, ext, s0, R, rfl, hcok, hm6_ok, hlen_s,
    hw0, hnd0, hdm0, hm_f, ?_⟩
  dsimp only
  intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk'
    wlen' wu' fuel' ctype' cref' c0' c1' oom' sc' m'
    hm6' _hw2a' hlen' hw' _hte_ext _htr_rsn hperm _hprobe _hred _hdlen hsc_pb _hdel0
    _hfuel hres hr0 hr1 hr2 _hdone hm'
  have hsc' := hsc_pb hpb0
  let s' : FullState :=
    { s0 with
      core :=
        { s0.core with
          vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
          trail_pos := tp', trail_end := te', propagated := prop', unassigned := unass',
          unflushed := unfl', wvec := wvec', arena := arena', wstk := wstk', wlen := wlen',
          wusable := wu', fuel := fuel', confl_type := ctype', confl_ref := cref',
          confl_lit0 := c0', confl_lit1 := c1', oom := oom' }
      scratch := sc' }
  let te_bv := BitVec.ofNat 64 te'
  let prop_bv := BitVec.ofNat 64 prop'
  let wlen_bv := BitVec.ofNat 64 wlen'
  have hte_n : te_bv.toNat = te' := bv64_ofNat_toNat_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_trans hlen'.core_ok.trail_end_le hlen'.core_ok.cur_vars_le)
      c.hmaxv)
  have hpr_n : prop_bv.toNat = prop' := bv64_ofNat_toNat_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_trans hlen'.core_ok.propagated_le
      (Nat.le_trans hlen'.core_ok.trail_end_le hlen'.core_ok.cur_vars_le)) c.hmaxv)
  have hwlen_n : wlen_bv.toNat = wlen' :=
    bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen'.core_ok.wlen_le c.hwcap)
  let h' := propSearchHdr h unass' unfl' wlen_bv wu' fuel' ctype' cref' c0' c1' oom'
    te_bv prop_bv sc'.search_ticks
  have hhdr' : toFullHdr c s' = h' := toFullHdr_propSearch s0 hhdr unass' unfl' wlen' wu'
    fuel' ctype' cref' c0' c1' oom' te' prop' vals' flags' lvl' rsns' trl' tp' wvec' arena' wstk'
    sc' hsc'
  let vs' : ArrVals :=
    { vs with
      values := vals', flags := flags', level := lvl', reason := rsns', trail := trl'
      trail_pos := tp', watch_vec := wvec', arena := arena', watch_stk := wstk'
      phases := sc'.phases, wsort := sc'.wsort, delayed := sc'.delayed }
  have hin' : ∀ a ∈ parseArrs, (toArrVals s') a = vs' a := fun a ha => by
    have hsc_e : sc' = { s0.scratch with
      search_ticks := sc'.search_ticks, phases := sc'.phases,
      wsort := sc'.wsort, delayed := sc'.delayed } := hsc'
    dsimp only [toArrVals, ArrVals.get, s', vs']
    cases a with
    | values | flags | level | reason | trail | trail_pos | watch_vec | arena | watch_stk
    | phases | wsort | delayed => rfl
    | heap | pos | q_prev | q_next | q_stamp | score | glue_used | last_learned
    | extend_stk => rw [hsc_e]; exact hin _ ha
    | lit_mark | mark | tmp_lits | frame_trail | frame_dec => exact hin _ ha
    | _ => exact absurd ha (by decide)
  have hext' : s'.scratch.extend_len ≤ c.extend_cap := by
    change sc'.extend_len ≤ c.extend_cap
    rw [hsc']; change s0.scratch.extend_len ≤ c.extend_cap
    rw [hel_s, ← hec_eq]; exact hb.extend_len_le
  have hcore' := Proof.Dense.Shim.coreWitnessInv_congr_vals
    (hin' .values (by decide)).symm (hin' .level (by decide)).symm
    (hin' .reason (by decide)).symm (hin' .trail (by decide)).symm
    (hin' .trail_pos (by decide)).symm (hin' .frame_trail (by decide)).symm
    (hin' .watch_vec (by decide)).symm (hin' .arena (by decide)).symm
    (hin' .watch_stk (by decide)).symm
    (hhdr' ▸ Proof.Dense.Shim.coreWitnessInv_of_legacy hlen' hw')
  have hwat' := Proofs.Dense.denseWatchLargeOk_congr
    (hhdr' ▸ Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    rfl rfl rfl rfl (hin' .arena (by decide)) (hin' .watch_vec (by decide))
    (hin' .watch_stk (by decide))
  have hperm' : ArenaPermEq h.arena_len.toNat vs.arena arena' := by
    have har0 : s0.core.arena = vs.arena := hin .arena (by decide)
    rw [hal_s, ← har0]
    exact Proof.Dense.Shim.arenaPermEq_of_legacy hperm
  have ho_eq : s0.core.oom = h.oom := rfl
  have hm_o := open_parseM6 (as := parseArrs) (by decide) hlen' hm'
  rw [hhdr', ArrSet.congr_vals hin'] at hm_o
  exact hQ r ext' unass' unfl' wlen_bv wu' fuel' ctype' cref' c0' c1' oom' te_bv prop_bv
    sc'.search_ticks vals' sc'.phases flags' lvl' rsns' trl' tp' wvec' arena' wstk' sc'.wsort
    sc'.delayed m'
    ((m6Geom_iff c ext').mpr ⟨hcok, hm6'⟩)
    (show ParseHdrBounds h' from hhdr' ▸ parseHdrBounds_of_legacy hlen' hext')
    (show ArrLensOk h' parseArrs vs' from hhdr' ▸ fun a ha => by
      rw [← hin' a ha]
      exact Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseArrs) (by decide) a ha)
    hcore' hwat' hperm' hres
    (fun hr => by
      have hr' := hr0 hr
      exact ⟨congrArg (BitVec.ofNat 64) hr'.1, fun ho => hr'.2.1 (ho_eq.symm ▸ ho)⟩)
    (fun hr => by
      have hr' := hr1 hr
      have hcl_s0 : s'.core.cur_level = 0 := by
        change s0.core.cur_level = 0; rw [hcl_s]; exact congrArg BitVec.toNat hcl0
      exact ⟨hr'.2.1, Proof.Spec.level0_unsat_of_conflict_okW hw' hcl_s0 hr'.2.2⟩)
    (fun hr => by
      have hr' := hr2 hr
      rcases hr' with ho | hf
      · exact Or.inl ho
      · exact Or.inr hf)
    hm_o

private theorem defragVectors_bridge {Γ : Env} (c : FullCfg)
    (hDefrag : Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec) :
    Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith (parseExtra c parseArrs)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hlen, hlay, hm, hQ⟩
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, _, hel_s, hin, _, hm_f⟩ :=
    reconstruct_parseM6_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseArrs vs (toArrVals s_ex))).withHdr h
  obtain ⟨hmv_c, _, hwc_c, _, _, _, hec_c, _, _⟩ := Proof.Dense.Shim.hdr_cap_toNat_eqs c s0
  obtain ⟨hcv_s, _, hwl_s, _, _, _, _⟩ := Proof.Dense.Shim.hdr_cur_toNat_eqs c s0 hlen_s
  rw [hhdr] at hcv_s hwl_s
  have hmv_eq : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hwc_eq : h.wcap.toNat = c.wcap := by rw [← hhdr]; exact hwc_c
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by rw [← hhdr]; exact hec_c
  have hwv0 : s0.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hws0 : s0.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  have hlay0 : Proof.Spec.WatchStackLayout s0.core :=
    Proof.Dense.Shim.watchStackLayout_to_legacy
      (by rw [← hcv_s, ← hwl_s, hwv0, hws0]; exact hlay)
  have hm_ff := Proof.Dense.Shim.fullM6_focus_fullMem hm_f
  refine hDefrag (c.hdr, ()) m Q X ⟨c, s0, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen_s, hlay0,
    hm_ff, ?_⟩
  dsimp only
  intro wvec' wstk' wlen' wsort' m' hlen' hlay' h1le hoth hm'
  let s' : FullState :=
    { core := { s0.core with wlen := wlen', wusable := 0#64, wvec := wvec', wstk := wstk' }
      scratch := { s0.scratch with wsort := wsort' } }
  let wlen'_bv := BitVec.ofNat 64 wlen'
  have hwlen'_n : wlen'_bv.toNat = wlen' :=
    bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen'.core_ok.wlen_le c.hwcap)
  let h' := (h.set_wlen wlen'_bv).set_wusable 0#64
  have hhdr' : toFullHdr c s' = h' := toFullHdr_defrag s0 hhdr wlen' wvec' wstk' wsort'
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hin' : ∀ a ∈ parseArrs, (toArrVals s') a = vs' a := fun a ha => by
    dsimp only [toArrVals, ArrVals.get, s', vs']
    cases a with
    | watch_vec | watch_stk | wsort => rfl
    | values | lit_mark | mark | flags | level | reason | trail | trail_pos | tmp_lits
    | frame_trail | frame_dec | arena | phases | heap | pos | q_prev | q_next | q_stamp
    | score | glue_used | last_learned | delayed | extend_stk => exact hin _ ha
    | _ => exact absurd ha (by decide)
  have hm_uf := Proof.Dense.Shim.fullM6_unfocus_fullMem hm'
  have hm_o := open_parseM6 (as := parseArrs) (by decide) hlen' hm_uf
  rw [hhdr', ArrSet.congr_vals hin'] at hm_o
  have hwlay' : Spec.Dense.WatchStackLayout h.cur_vars.toNat wlen'_bv.toNat wvec' wstk' := by
    rw [hcv_s, hwlen'_n]; exact Proof.Dense.Shim.watchStackLayout_of_legacy hlay'
  exact hQ wlen'_bv wvec' wstk' wsort' m'
    (by rw [hwlen'_n, hwc_eq]; exact hlen'.core_ok.wlen_le)
    (by rw [hmv_eq]; exact hlen'.core_ok.wvec_len)
    (by rw [hwc_eq]; exact hlen'.core_ok.wstk_len_arr)
    (by rw [hmv_eq]; exact hlen'.scratch_ok.wsort_len)
    hwlay'
    (fun h1 => by rw [hwlen'_n]; exact h1le (hwl_s ▸ h1))
    (fun l hl => by
      have h0 := hoth l (hcv_s ▸ hl)
      simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
        fullWatchOffCore, fullWatchSizeCore, hwv0, hws0] using h0)
    hm_o

private theorem activateCall_bridge {Γ : Env} (c : FullCfg)
    (hAct : Γ.Has "kissat_activate_literal" Proof.Parse.Spec.fullActivateLitFidSpec) :
    Γ.Has "kissat_activate_literal"
      (activateLiteralCallSpecWith (parseExtra c parseClauseArrs) false) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, _, _, hin, _, hm_f⟩ :=
    reconstruct_parseMem_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseClauseArrs vs (toArrVals s_ex))).withHdr h
  refine hAct (c.hdr, v, ()) m Q X ⟨c, s0, R, rfl, hlen_s, hm_f, ?_⟩
  dsimp only
  intro flags' unass' sc' m' hlen' hext' hm'
  let s' : FullState :=
    { core := { s0.core with flags := flags', unassigned := unass' }, scratch := sc' }
  let h' := toFullHdr c s'
  let vs' := toArrVals s'
  obtain ⟨_, hpres, hd, hcv, hal, hwl, hte, hel⟩ :=
    toFullHdr_activate_core s0 hhdr unass' flags' sc' hext'.2
  have hm_o := open_parseMem (as := parseClauseArrs) (by decide) hlen' hm'
  exact hQ h' vs' m' hpres (fun hf => absurd hf Bool.false_ne_true) hd hcv hal hwl hte hel
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseClauseArrs) (by decide))
    (fun a ha hna hnp hnw => by
      have ha1 : (toArrVals s') a = (toArrVals s0) a := by
        dsimp only [toArrVals, ArrVals.get, s']
        cases a with
        | flags | glue_used | q_prev | q_next | q_stamp | score | heap | pos =>
          exact absurd (by decide) hna
        | phases => exact absurd rfl hnp
        | wsort => exact absurd rfl hnw
        | last_learned => exact hext'.1
        | values | lit_mark | mark | level | reason | trail | trail_pos | tmp_lits
        | frame_trail | frame_dec | watch_vec | arena | watch_stk => rfl
        | _ => exact absurd ha (by decide)
      exact ha1.trans (hin a ha))
    hm_o

private theorem tumbleFinishBody_bridge {Γ : Env} (c : FullCfg)
    (hTf : Γ.Has "kissat_tumble_finish" Proof.Parse.Spec.fullTumbleFinishFidSpec) :
    Γ.Has "kissat_tumble_finish" (tumbleFinishBodySpecWith (parseExtra c parseArrs)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hb, hcl0, hlen, hm, hQ⟩
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, hcl_s, _, hin, _, hm_f⟩ :=
    reconstruct_parseM6_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseArrs vs (toArrVals s_ex))).withHdr h
  obtain ⟨_, _, _, _, _, _, hec_c, hmvd, _⟩ := Proof.Dense.Shim.hdr_cap_toNat_eqs c s0
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by rw [← hhdr]; exact hec_c
  have hmvd_h : h.d.mv.toNat = c.mv := by rw [← hhdr]; exact hmvd
  have hcl_s0 : s0.core.cur_level = 0 := by rw [hcl_s]; exact congrArg BitVec.toNat hcl0
  have hm_ff := Proof.Dense.Shim.fullM6_focus_fullMem hm_f
  refine hTf (c.hdr, ()) m Q X ⟨c, s0, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen_s, hcl_s0,
    hm_ff, ?_⟩
  dsimp only
  intro fdec' ext' elen' m' hlen' hlt hnlt hm'
  let s' : FullState :=
    { core := { s0.core with frame_dec := fdec' }
      scratch := { s0.scratch with extend_stk := ext', extend_len := elen' } }
  let elen'_bv := if h.d.mv.toNat < h.extend_cap.toNat then h.d.mv + 1#64 else h.extend_len
  have hhdr' : toFullHdr c s' = h.set_extend_len elen'_bv := by
    by_cases hmv : c.mv < c.extend_cap
    · have hmv_h : h.d.mv.toNat < h.extend_cap.toNat := by rw [hmvd_h, hec_eq]; exact hmv
      have helen' := hlt hmv
      have hbv : BitVec.ofNat 64 elen' = h.d.mv + 1#64 := by
        have hmvd_bv : BitVec.ofNat 64 c.mv = h.d.mv := congrArg (fun x => x.d.mv) hhdr
        rw [helen', ← hmvd_bv]; exact BitVec.ofNat_add _ 1
      dsimp only [elen'_bv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmv_h), ← hbv]
      exact toFullHdr_tumbleFinish s0 hhdr fdec' ext' elen'
    · have hmv_h : ¬ h.d.mv.toNat < h.extend_cap.toNat := by rw [hmvd_h, hec_eq]; exact hmv
      dsimp only [elen'_bv, s']
      rw [ite_eq_right_of_eq_false _ _ (eq_false hmv_h)]
      rw [hnlt hmv, hhdr]
      cases h; rfl
  let vs' : ArrVals := { vs with frame_dec := fdec', extend_stk := ext' }
  have hin' : ∀ a ∈ parseArrs, (toArrVals s') a = vs' a := fun a ha => by
    dsimp only [toArrVals, ArrVals.get, s', vs']
    cases a with
    | frame_dec | extend_stk => rfl
    | values | lit_mark | mark | flags | level | reason | trail | trail_pos | tmp_lits
    | frame_trail | watch_vec | arena | watch_stk | phases | heap | pos | q_prev | q_next
    | q_stamp | wsort | score | glue_used | last_learned | delayed => exact hin _ ha
    | _ => exact absurd ha (by decide)
  have hm_uf := Proof.Dense.Shim.fullM6_unfocus_fullMem hm'
  have hm_o := open_parseM6 (as := parseArrs) (by decide) hlen' hm_uf
  rw [hhdr', ArrSet.congr_vals hin'] at hm_o
  refine hQ elen'_bv vs' m'
    (show ArrLensOk (h.set_extend_len elen'_bv) parseArrs vs' from hhdr' ▸ fun a ha => by
      rw [← hin' a ha]
      exact Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseArrs) (by decide) a ha)
    (fun a _ hna => by
      cases a <;> first | exact absurd (by decide) hna | rfl)
    (fun hmv => by
      dsimp only [elen'_bv]
      exact ite_eq_left_of_eq_true _ _ (eq_true hmv))
    (fun hmv => by
      have hmv_c : ¬ c.mv < c.extend_cap := by rw [← hmvd_h, ← hec_eq]; exact hmv
      have hs' := hnlt hmv_c
      have hfd0 : fdec' = vs.frame_dec := by
        have : s'.core.frame_dec = s0.core.frame_dec := congrArg (fun x => x.core.frame_dec) hs'
        exact this.trans (hin .frame_dec (by decide))
      have he0 : ext' = vs.extend_stk := by
        have : s'.scratch.extend_stk = s0.scratch.extend_stk :=
          congrArg (fun x => x.scratch.extend_stk) hs'
        exact this.trans (hin .extend_stk (by decide))
      dsimp only [elen'_bv, vs']
      refine ⟨ite_eq_right_of_eq_false _ _ (eq_false hmv), ?_⟩
      rw [hfd0, he0])
    hm_o

private theorem parseClauseBody_bridge {Γ : Env} (c : FullCfg)
    (hCl : Γ.Has "kissat_parse_clause" Proof.Parse.Spec.fullIngestClTumSpec) :
    Γ.Has "kissat_parse_clause" (parseClauseBodySpecWith (parseExtra c parseArrs) false) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨accCnf, F_cur, h, ext, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hlen, hcend, hfit, hi0, hcv_h, hdcur_h, hcl0, hti, htc, hcvl, hsp, hent, hm, hQ⟩
  have hm_cast : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h parseArrs vs ⋆
      parseExtra c parseArrs hp h ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m :=
    sep_cast hm (by dsimp only [ParseM6Mem]; ac_rfl)
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen_s, hcl_s, hel_s, hin, _, hm_f⟩ :=
    reconstruct_parseM6_dense (by decide) (by decide) hlen hb.dense hb.tmp_len_le hm_cast
  let s0 := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseArrs vs (toArrVals s_ex))).withHdr h
  obtain ⟨_, _, _, _, _, _, hec_c, hmvd, _⟩ := Proof.Dense.Shim.hdr_cap_toNat_eqs c s0
  obtain ⟨hcv_s, _, _, hte_s, _, _, _⟩ := Proof.Dense.Shim.hdr_cur_toNat_eqs c s0 hlen_s
  rw [hhdr] at hcv_s hte_s
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by rw [← hhdr]; exact hec_c
  have hmvd_h : h.d.mv.toNat = c.mv := by rw [← hhdr]; exact hmvd
  have hcl_s0 : s0.core.cur_level = 0 := by rw [hcl_s]; exact congrArg BitVec.toNat hcl0
  have hcv_eq0 : s0.core.cur_vars =
      if c.mv < c.extend_cap then s0.scratch.extend_len else c.mv := by
    rw [← hcv_s, hcv_h, ← hmvd_h, ← hec_eq, hel_s]
  have hdcur0 : s0.core.d_cur = cnf_ptr + BitVec.ofNat 64 i0 :=
    (congrArg (fun x => x.d.cur) hhdr).trans hdcur_h
  have hfd0 : s0.core.frame_dec = vs.frame_dec := hin .frame_dec (by decide)
  have htum_eq : decide (c.mv < c.extend_cap) = decide (h.d.mv.toNat < h.extend_cap.toNat) := by
    rw [hmvd_h, hec_eq]
  have hm_ff : (bytes cnf_ptr cnfBytes ⋆ FullMem c s0 ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m := by
    have hm1 := Proof.Dense.Shim.fullM6_focus_fullMem (R := bytes cnf_ptr cnfBytes ⋆ R)
      (sep_cast hm_f (by ac_rfl))
    exact sep_cast hm1 (by ac_rfl)
  refine hCl (c.hdr, cend, ()) m Q X ⟨c, accCnf, F_cur, s0, cnf_ptr, cnfBytes, i0,
    array64 (c.hdr - 2304) ext ⋆ R, rfl, hcend, hfit, hi0, hcv_eq0, hdcur0, hcl_s0,
    by rw [htum_eq, ← hmvd_h, hfd0, hel_s]; exact hti,
    by rw [htum_eq, hfd0]; exact htc,
    by rw [← hmvd_h]; exact hcvl,
    by rw [htum_eq, hfd0]
       exact parseSparseInvW_to_legacy hhdr hlen_s (by rw [hcl_s]) hel_s hsp
         (fun a ha => hin a (List.mem_append_left _ ha)),
    by rw [htum_eq, hfd0]; exact hent,
    hm_ff, ?_⟩
  cases hpc : parseClause h.d.mv.toNat (List.drop i0 cnfBytes) with
  | none =>
    rw [hpc] at hQ; dsimp only at hQ
    have hpc' : parseClause c.mv (List.drop i0 cnfBytes) = none := by rw [← hmvd_h]; exact hpc
    rw [hpc']
    dsimp only
    intro s' m' hlen' hfuel hoom hprb hm'
    have hm_uf := Proof.Dense.Shim.fullM6_unfocus_fullMem (R := bytes cnf_ptr cnfBytes ⋆ R)
      (sep_cast hm' (by ac_rfl))
    have hm_o := open_parseM6 (as := parseArrs) (by decide) hlen' hm_uf
    let h' := toFullHdr c s'
    let vs' := toArrVals s'
    have hmin : ParseClauseMinPres false h h' :=
      { cfg := by rw [← hhdr]; cases s0; cases s'; rfl
        fuel := by rw [← hhdr]; exact hfuel
        probing := by rw [← hhdr]; exact hprb
        cur_level := fun hf => absurd hf Bool.false_ne_true
        oom := fun hf => absurd hf Bool.false_ne_true }
    exact hQ h' vs' m' hmin (fun hf => absurd hf Bool.false_ne_true)
      (parseHdrSoftBounds_of_legacy hlen')
      (Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseArrs) (by decide))
      (sep_cast hm_o (by dsimp only [ParseM6Mem]; ac_rfl))
  | some p =>
    rcases p with ⟨cl, rest⟩
    rw [hpc] at hQ; dsimp only at hQ
    have hpc' : parseClause c.mv (List.drop i0 cnfBytes) = some (cl, rest) := by
      rw [← hmvd_h]; exact hpc
    rw [hpc']
    dsimp only
    intro r s' j m' hlits hlt hle hrest hlen' hcv' hdcur' hcl' hfuel hoom hprb hti' htc' hcvl'
      hrc hr1 hr2 hun_assign hun_confl hm'
    have hm_uf := Proof.Dense.Shim.fullM6_unfocus_fullMem (R := bytes cnf_ptr cnfBytes ⋆ R)
      (sep_cast hm' (by ac_rfl))
    have hm_o := open_parseM6 (as := parseArrs) (by decide) hlen' hm_uf
    let h' := toFullHdr c s'
    let vs' := toArrVals s'
    obtain ⟨hcv_s', _, _, hte_s', _, _, _⟩ := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
    have hcl_hdr' : h'.cur_level = 0#64 := by
      change BitVec.ofNat 64 s'.core.cur_level = 0#64; rw [hcl']
    have hmin : ParseClauseMinPres true h h' :=
      { cfg := by rw [← hhdr]; cases s0; cases s'; rfl
        fuel := by rw [← hhdr]; exact hfuel
        probing := by rw [← hhdr]; exact hprb
        cur_level := fun _ => hcl_hdr'.trans hcl0.symm
        oom := fun _ => by rw [← hhdr]; exact hoom }
    have hb_soft : ParseHdrSoftBounds (decide (r = 1#64) || false) h' := by
      by_cases hr_eq : r = 1#64
      · simp only [hr_eq, decide_true, Bool.true_or]
        obtain ⟨_, hsp_w, _⟩ := hr1 hr_eq
        have hext' := hsp_w.2.2.2.2.1.2
        have hb' := parseHdrBounds_of_legacy hlen' hext'
        exact ⟨hb'.dense, hb'.mv_lt, hb'.mv_le_max, hb'.nc_lt, hb'.delayed_cap_lt,
          hb'.extend_cap_lt, hb'.tmp_len_le, fun _ => hb'.extend_len_le⟩
      · simp only [hr_eq, decide_false, Bool.false_or]
        exact parseHdrSoftBounds_of_legacy hlen'
    have hel_tum : decide (c.mv < c.extend_cap) = true →
        h'.extend_len.toNat = s'.scratch.extend_len := by
      intro htc_t
      have htm := hti' htc_t
      have hle_ext : s'.scratch.extend_len ≤ c.extend_cap := by
        have hlt_c : c.mv < c.extend_cap := of_decide_eq_true htc_t
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt htm.1 hlt_c)
      exact Proof.Dense.Shim.hdr_extend_len_toNat hle_ext
    have hcv_post : h'.cur_vars.toNat =
        if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat := by
      rw [hcv_s', hcv', hmvd_h, hec_eq]
      by_cases hmv : c.mv < c.extend_cap
      · simp [hmv, hel_tum (decide_eq_true hmv)]
      · simp [hmv]
    have hval0_eq : vs.values = s0.core.vals := (hin .values (by decide)).symm
    have hval'_eq : vs'.values = s'.core.vals := rfl
    have hfd'_eq : vs'.frame_dec = s'.core.frame_dec := rfl
    exact hQ r h' vs' j m' hlits hlt hle hrest hmin (fun hf => absurd hf Bool.false_ne_true)
      hb_soft (Proof.Dense.Shim.arrLensOk_of_legacy hlen' (as := parseArrs) (by decide)) hcv_post
        hdcur'
      (fun htc_t => by
        rw [← htum_eq] at htc_t
        rw [hmvd_h, hfd'_eq, hel_tum htc_t]; exact hti' htc_t)
      (fun htc_t => by
        rw [← htum_eq] at htc_t
        rw [hfd'_eq]; exact htc' htc_t)
      (by rw [hmvd_h]; exact hcvl')
      hrc
      (fun hr => by
        obtain ⟨F_cur', hw', hent'⟩ := hr1 hr
        refine ⟨F_cur', ?_, by rw [htum_eq] at hent'; rw [hfd'_eq]; exact hent'⟩
        have h1 := parseSparseInvW_of_legacy rfl hcl' hw' (fun a _ => rfl)
        rwa [← htum_eq])
      (fun hr => hr2 hr)
      (fun vext l hvl hl htv htu hcl_eq hv0 => by
        have h1 := hun_assign vext l (hmvd_h ▸ hvl) (hmvd_h ▸ hl)
          (by rw [htum_eq, ← hmvd_h, hfd0, ← hval0_eq]; exact htv)
          (by rw [htum_eq, ← hmvd_h, hel_s, ← hval0_eq]; exact htu)
          hcl_eq hv0
        refine ⟨h1.1, ?_, ?_, ?_⟩
        · have h2 := h1.2.1
          rw [hmvd_h, hec_eq, hfd'_eq, hval'_eq]; exact h2
        · intro htc_t
          have h2 := h1.2.2.1 (htum_eq.symm ▸ htc_t)
          rw [hmvd_h, hel_tum (htum_eq.symm ▸ htc_t), hval'_eq]
          exact h2
        · rw [hte_s', hte_s]; exact h1.2.2.2.1)
      (fun vext l hvl hl htv hcl_eq hvff =>
        hun_confl vext l (hmvd_h ▸ hvl) (hmvd_h ▸ hl)
          (by rw [htum_eq, ← hmvd_h, hfd0, ← hval0_eq]; exact htv) hcl_eq hvff)
      (sep_cast hm_o (by dsimp only [ParseM6Mem]; ac_rfl))

/-! ## 2. Legacy `Proof.Parse.Spec` Adapters & `SegCert` -/

private theorem adapt_activateLit {Γ : Env}
    (hF1 : Γ.Has "f64u_inv_u64" Float64.Spec.f64uPure1Spec)
    (hF2 : Γ.Has "f64u_sub" Float64.Spec.f64uPure2Spec)
    (hPush : Γ.Has "kissat_push_heap" Spec.Heap.pushHeapSpec) :
    ∀ a m Q X, fullActivateLitFidSpec a m Q X →
      Func.wp Γ Src.Parse.kissat_activate_literal_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  have hcap := Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hb : ActivateBounds (toFullHdr c s) :=
    ⟨by rw [hcap.1]; exact c.hmaxv, by rw [hcur.1, hcap.1]; exact hlen.core_ok.cur_vars_le⟩
  have hl := Proof.Dense.Shim.arrLensOk_of_legacy hlen (as := activateArrs) (by decide)
  rw [fullMem_carve_arrSet c s activateArrs (by decide)] at hm
  have hm_act : (ActivateMem c.hdr (toFullHdr c s) (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ activateArrs))
        (toArrVals s) ⋆ c.pad ⋆ R)) m := by
    dsimp only [ActivateMem]; exact sep_cast hm (by ac_rfl)
  refine kissat_activate_literal_wp Γ (f64_inv_bridge hF1) (f64_sub_bridge hF2) hPush
    (c.hdr, v, ()) m Q X ⟨toFullHdr c s, toArrVals s, _, hb, hl, hm_act, ?_⟩
  dsimp only
  intro unass' ql' qf' qcs' qsi' qss' hl' vs_act' m' hl_act' hm'
  let sc' : FullScratch :=
    { s.scratch with
      heap := vs_act'.heap, pos := vs_act'.pos, q_prev := vs_act'.q_prev,
      q_next := vs_act'.q_next, q_stamp := vs_act'.q_stamp, score := vs_act'.score,
      glue_used := vs_act'.glue_used, heap_len := hl'.toNat, q_last := ql',
      q_first := qf', q_cur_stamp := qcs', q_search_idx := qsi', q_search_stamp := qss' }
  let s' : FullState :=
    { core := { s.core with flags := vs_act'.flags, unassigned := unass' }, scratch := sc' }
  have hhdr' : toFullHdr c s' =
      activateHdr (toFullHdr c s) unass' ql' qf' qcs' qsi' qss' hl' :=
    toFullHdr_activate_state c s unass' ql' qf' qcs' qsi' qss' hl'
      vs_act'.flags vs_act'.heap vs_act'.pos vs_act'.q_prev vs_act'.q_next
      vs_act'.q_stamp vs_act'.glue_used vs_act'.score
  have hmx : (activateHdr (toFullHdr c s) unass' ql' qf' qcs' qsi' qss' hl').max_vars.toNat =
      c.max_vars := hcap.1
  have hlen' : s'.LengthsOk c :=
    { core_ok :=
        { hlen.core_ok with
          flags_len := by
            have h1 := hl_act' .flags (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1 }
      scratch_ok :=
        { hlen.scratch_ok with
          heap_len_arr := by
            have h1 := hl_act' .heap (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1
          pos_len := by
            have h1 := hl_act' .pos (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1
          q_prev_len := by
            have h1 := hl_act' .q_prev (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1
          q_next_len := by
            have h1 := hl_act' .q_next (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1
          q_stamp_len := by
            have h1 := hl_act' .q_stamp (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1
          score_len := by
            have h1 := hl_act' .score (by decide); dsimp [expectedArrLen] at h1
            rwa [hmx] at h1
          glue_used_len := hl_act' .glue_used (by decide) } }
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' activateArrs (by decide), hhdr']
    have ha1 : ArrSet (activateHdr (toFullHdr c s) unass' ql' qf' qcs' qsi' qss' hl')
        activateArrs vs_act' =
        ArrSet (activateHdr (toFullHdr c s) unass' ql' qf' qcs' qsi' qss' hl')
          activateArrs (toArrVals s') :=
      ArrSet.congr_vals fun a ha => by
        dsimp only [toArrVals, ArrVals.get, s', sc']
        cases a with
        | flags | glue_used | q_prev | q_next | q_stamp | score | heap | pos => rfl
        | _ => exact absurd ha (by decide)
    have ha2 : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ activateArrs))
        (toArrVals s) =
        ArrSet (activateHdr (toFullHdr c s) unass' ql' qf' qcs' qsi' qss' hl')
          (ArrayFieldTag.all.filter (· ∉ activateArrs)) (toArrVals s') := by
      rw [ArrSet.congr_hdr (rfl : (toFullHdr c s).CfgEq _)]
      refine ArrSet.congr_vals fun a ha => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      dsimp only [toArrVals, ArrVals.get, s', sc']
      cases a with
      | flags | glue_used | q_prev | q_next | q_stamp | score | heap | pos =>
        exact absurd (by decide) ha.2
      | _ => rfl
    exact sep_cast hm' (by dsimp only [ActivateMem]; rw [ha1, ha2]; ac_rfl)
  exact hQ vs_act'.flags unass' sc' m' hlen' ⟨rfl, rfl⟩ hm_out

private theorem adapt_parseClause {Γ : Env}
    (hNL : Γ.Has "kissat_next_lit" Dimacs.Spec.kissatNextLitSpec)
    (hAct : Γ.Has "kissat_activate_literal" fullActivateLitFidSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" Proof.Spec.fullAssignLvlSpec)
    (hNew : Γ.Has "kissat_new_clause" Clause.Spec.fullAddClauseSpec) :
    ∀ a m Q X, fullIngestClTumSpec a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_clause_body a m Q X := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨c, accCnf, F_cur, s, cnf_ptr, cnfBytes, i0, R,
    rfl, hcend, hfit, hi0, hcv_s, hdcur_s, hcl0_s, hti, htc, hcvl, hsp, hent, hm, hQ⟩
  let h := toFullHdr c s
  let vs := toArrVals s
  have hlen := hsp.1
  have hcap := Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hec_eq : h.extend_cap.toNat = c.extend_cap := hcap.2.2.2.2.2.2.1
  have hmvd : h.d.mv.toNat = c.mv := hcap.2.2.2.2.2.2.2.1
  have hel_s : h.extend_len.toNat = s.scratch.extend_len :=
    Proof.Dense.Shim.hdr_extend_len_toNat hsp.2.2.2.2.1.2
  have htum_eq : decide (h.d.mv.toNat < h.extend_cap.toNat) = decide (c.mv < c.extend_cap) := by
    rw [hmvd, hec_eq]
  have hb : ParseHdrBounds h := parseHdrBounds_of_legacy hlen hsp.2.2.2.2.1.2
  have hl : ArrLensOk h parseClauseArrs vs :=
    Proof.Dense.Shim.arrLensOk_of_legacy hlen (as := parseClauseArrs) (by decide)
  have hcl_h : h.cur_level = 0#64 := by
    change BitVec.ofNat 64 s.core.cur_level = 0#64; rw [hcl0_s]
  have hcv_h : h.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h.extend_len.toNat else h.d.mv.toNat := by
    rw [hcur.1, hmvd, hec_eq, hel_s]; exact hcv_s
  have hm_f : (FullMem c s ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm_o := open_parseMem (as := parseClauseArrs) (by decide) hlen hm_f
  have hm_cl : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem c.hdr h vs ⋆
      parseExtra c parseClauseArrs c.hdr h ⋆ R) m := by
    dsimp only [ParseClauseMem]; exact sep_cast hm_o (by ac_rfl)
  refine kissat_parse_clause_strict_framed (parseExtra_ok c parseClauseArrs) false Γ
    (nextLit_bridge hNL) (activateCall_bridge c hAct) (assignAtLevel_bridge c hAssign)
    (newClause_bridge c hNew) (c.hdr, cend, ()) m Q X
    ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, R, hb, hl, hcend, hfit, hi0,
      hcv_h, hdcur_s, hcl_h,
      by rw [htum_eq, hmvd, hel_s]; exact hti,
      by rw [htum_eq]; exact htc,
      by rw [hmvd]; exact hcvl,
      by rw [htum_eq]; exact parseSparseInvW_of_legacy rfl hcl0_s hsp (fun _ _ => rfl),
      by rw [htum_eq]; exact hent, hm_cl, ?_⟩
  cases hpc : parseClause c.mv (cnfBytes.drop i0) with
  | none =>
    rw [hpc] at hQ; dsimp only at hQ
    have hpc' : parseClause h.d.mv.toNat (cnfBytes.drop i0) = none := by rw [hmvd]; exact hpc
    rw [hpc']; dsimp only
    intro h' vs' m' ⟨hbh, _⟩ hb' hl' hm'
    have hm_cast : (Eq (h'.At c.hdr) ⋆ ArrSet h' parseClauseArrs vs' ⋆
        parseExtra c parseClauseArrs c.hdr h' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m' := by
      dsimp only [ParseClauseMem] at hm'; exact sep_cast hm' (by ac_rfl)
    obtain ⟨s_ex, _, _, _, hhdr', hlen', _, _, _, _, hm_out⟩ :=
      reconstruct_parseMem_dense (by decide) (by decide) hl' hb'.dense hb'.tmp_len_le hm_cast
    exact hQ _ m' hlen'
      ((congrArg FullHdr.fuel hhdr').symm.trans hbh.fuel)
      ((congrArg FullHdr.oom hhdr').symm.trans hbh.oom)
      ((congrArg FullHdr.probing hhdr').symm.trans hbh.probing)
      (sep_cast hm_out (by ac_rfl))
  | some p =>
    rcases p with ⟨cl, rest⟩
    rw [hpc] at hQ; dsimp only at hQ
    have hpc' : parseClause h.d.mv.toNat (cnfBytes.drop i0) = some (cl, rest) := by
      rw [hmvd]; exact hpc
    rw [hpc']; dsimp only
    intro r h' vs' j m' hlits hlt hle hdrop ⟨hbh, _⟩ hb' hl' hcv' hdcur' hti' htc' hcvl'
      hr hr1 hr2 hun0 hunff hm'
    have hm_cast : (Eq (h'.At c.hdr) ⋆ ArrSet h' parseClauseArrs vs' ⋆
        parseExtra c parseClauseArrs c.hdr h' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m' := by
      dsimp only [ParseClauseMem] at hm'; exact sep_cast hm' (by ac_rfl)
    obtain ⟨s_ex, _, _, _, hhdr', hlen', hcl', hel', hin', _, hm_out⟩ :=
      reconstruct_parseMem_dense (by decide) (by decide) hl' hb'.dense hb'.tmp_len_le hm_cast
    let s' := (withArrVals (zeroParseScalars s_ex)
      (mergeArrVals parseClauseArrs vs' (toArrVals s_ex))).withHdr h'
    have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
    have hcl0' : s'.core.cur_level = 0 := by
      have h1 : h'.cur_level = 0#64 := hbh.cur_level.trans hcl_h
      rw [hcl', h1]; rfl
    have hs'_cv : s'.core.cur_vars = h'.cur_vars.toNat := by
      rw [← hhdr']; exact hcur'.1.symm
    have hs'_te : s'.core.trail_end = h'.trail_end.toNat := by
      rw [← hhdr']; exact hcur'.2.2.2.1.symm
    have hs'_pr : s'.core.propagated = h'.propagated.toNat := by
      rw [← hhdr']; exact hcur'.2.2.2.2.1.symm
    have hs'_el : s'.scratch.extend_len = h'.extend_len.toNat := hel'
    have hcv_post : s'.core.cur_vars =
        if c.mv < c.extend_cap then s'.scratch.extend_len else c.mv := by
      rw [hs'_cv, hcv', hmvd, hec_eq, hs'_el]
    have hs'_fd : s'.core.frame_dec = vs'.frame_dec := hin' .frame_dec (by decide)
    have hs'_va : s'.core.vals = vs'.values := hin' .values (by decide)
    exact hQ r s' j m' hlits hlt hle hdrop hlen' hcv_post
      ((congrArg FullHdr.d hhdr' |> congrArg KissatDimacs.cur).trans hdcur') hcl0'
      ((congrArg FullHdr.fuel hhdr').symm.trans hbh.fuel)
      ((congrArg FullHdr.oom hhdr').symm.trans hbh.oom)
      ((congrArg FullHdr.probing hhdr').symm.trans hbh.probing)
      (by rw [← htum_eq, ← hmvd, hs'_el, hs'_fd]; exact hti')
      (by rw [← htum_eq, hs'_fd]; exact htc')
      (by rw [← hmvd]; exact hcvl')
      hr
      (fun hr1_eq => by
        obtain ⟨F_cur', hsp', hent'⟩ := hr1 hr1_eq
        refine ⟨F_cur', ?_, by rw [← htum_eq, hs'_fd]; exact hent'⟩
        have h1 := parseSparseInvW_to_legacy hhdr' hlen' hcl' hel' hsp' hin'
        rwa [← htum_eq, hs'_fd])
      hr2
      (fun vext l hvlen hl_lt hrel hunz hcl_eq hv0 => by
        have h1 := hun0 vext l (hmvd ▸ hvlen) (hmvd ▸ hl_lt)
          (by rw [htum_eq, hmvd]; exact hrel)
          (by rw [htum_eq, hmvd, hel_s]; exact hunz) hcl_eq hv0
        refine ⟨h1.1, by rw [← htum_eq, ← hmvd, hs'_fd, hs'_va]; exact h1.2.1,
          by rw [← htum_eq, ← hmvd, hs'_el, hs'_va]; exact h1.2.2.1,
          ?_, ?_⟩
        · exact hs'_te.trans (h1.2.2.2.trans (congrArg (· + 1) hcur.2.2.2.1))
        · exact hs'_pr.trans ((congrArg BitVec.toNat hbh.propagated).trans hcur.2.2.2.2.1))
      (fun vext l hvlen hl_lt hrel hcl_eq hvff =>
        hunff vext l (hmvd ▸ hvlen) (hmvd ▸ hl_lt)
          (by rw [htum_eq, hmvd]; exact hrel) hcl_eq hvff)
      (sep_cast hm_out (by ac_rfl))

private theorem adapt_tumbleFinish (Γ : Env) :
    ∀ a m Q X, fullTumbleFinishFidSpec a m Q X →
      Func.wp Γ Src.Parse.kissat_tumble_finish_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, _, hm, hQ⟩
  have hcap := Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have hmv_le : c.mv ≤ c.max_vars := by have := c.hbva; omega
  have hb : TumbleFinishBounds (toFullHdr c s) :=
    ⟨by rw [hcap.1]; exact c.hmaxv, by rw [hcap.2.2.2.2.2.2.2.1]; exact c.hmv,
     by rw [hcap.2.2.2.2.2.2.2.1, hcap.1]; exact hmv_le,
     by rw [hcap.2.2.2.2.2.2.1]; exact c.hext⟩
  have hl := Proof.Dense.Shim.arrLensOk_of_legacy hlen (as := tumbleFinishArrs) (by decide)
  rw [fullMem_carve_arrSet c s tumbleFinishArrs (by decide)] at hm
  have hm_tf : (TumbleFinishMem c.hdr (toFullHdr c s) (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ tumbleFinishArrs))
        (toArrVals s) ⋆ c.pad ⋆ R)) m := by
    dsimp only [TumbleFinishMem]; exact sep_cast hm (by ac_rfl)
  refine kissat_tumble_finish_wp Γ (c.hdr, ()) m Q X
    ⟨toFullHdr c s, toArrVals s, _, hb, hl, hm_tf, ?_⟩
  dsimp only
  intro elen' vs' m' hl' hlt hnlt hm'
  let elen_nat := if c.mv < c.extend_cap then c.mv + 1 else s.scratch.extend_len
  let s' : FullState :=
    { core := { s.core with frame_dec := vs'.frame_dec }
      scratch := { s.scratch with extend_stk := vs'.extend_stk, extend_len := elen_nat } }
  have hlt_eq : (toFullHdr c s).d.mv.toNat < (toFullHdr c s).extend_cap.toNat ↔
      c.mv < c.extend_cap := by
    rw [hcap.2.2.2.2.2.2.2.1, hcap.2.2.2.2.2.2.1]
  have helen_bv : BitVec.ofNat 64 elen_nat = elen' := by
    by_cases hmv : c.mv < c.extend_cap
    · have hel' := hlt (hlt_eq.mpr hmv)
      dsimp only [elen_nat]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmv), hel']
      exact BitVec.ofNat_add _ 1
    · have hel' := (hnlt (mt hlt_eq.mp hmv)).1
      dsimp only [elen_nat]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hmv), hel']; rfl
  have hhdr' : toFullHdr c s' = (toFullHdr c s).set_extend_len elen' := by
    rw [toFullHdr_tumbleFinish s rfl vs'.frame_dec vs'.extend_stk elen_nat, helen_bv]
  have hmvd' := hcap.1
  have hec' := hcap.2.2.2.2.2.2.1
  have hlen' : s'.LengthsOk c :=
    { core_ok :=
        { hlen.core_ok with
          frame_dec_len := by
            have h1 := hl' .frame_dec (by decide); dsimp [expectedArrLen] at h1
            rwa [show ((toFullHdr c s).set_extend_len elen').max_vars.toNat = c.max_vars from
              hmvd'] at h1 }
      scratch_ok :=
        { hlen.scratch_ok with
          extend_stk_len := by
            have h1 := hl' .extend_stk (by decide); dsimp [expectedArrLen] at h1
            rwa [show ((toFullHdr c s).set_extend_len elen').extend_cap.toNat =
              c.extend_cap from hec'] at h1 } }
  have hnop : ¬ c.mv < c.extend_cap → s' = s := by
    intro hno
    have ⟨_, hvs_eq⟩ := hnlt (mt hlt_eq.mp hno)
    have hfd0 : vs'.frame_dec = s.core.frame_dec := by rw [hvs_eq]; rfl
    have he0 : vs'.extend_stk = s.scratch.extend_stk := by rw [hvs_eq]; rfl
    have hel0 : elen_nat = s.scratch.extend_len := by
      dsimp [elen_nat]; exact ite_eq_right_of_eq_false _ _ (eq_false hno)
    cases s with | mk core0 scr0 =>
    dsimp only [s']; rw [hfd0, he0, hel0]
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' tumbleFinishArrs (by decide), hhdr']
    have ha1 : ArrSet ((toFullHdr c s).set_extend_len elen') tumbleFinishArrs vs' =
        ArrSet ((toFullHdr c s).set_extend_len elen') tumbleFinishArrs (toArrVals s') :=
      ArrSet.congr_vals fun a ha => by
        dsimp only [toArrVals, ArrVals.get, s']
        cases a with
        | frame_dec | extend_stk => rfl
        | _ => exact absurd ha (by decide)
    have ha2 : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ tumbleFinishArrs))
        (toArrVals s) =
        ArrSet ((toFullHdr c s).set_extend_len elen')
          (ArrayFieldTag.all.filter (· ∉ tumbleFinishArrs)) (toArrVals s') := by
      rw [ArrSet.congr_hdr (rfl : (toFullHdr c s).CfgEq _)]
      refine ArrSet.congr_vals fun a ha => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      dsimp only [toArrVals, ArrVals.get, s']
      cases a with
      | frame_dec | extend_stk => exact absurd (by decide) ha.2
      | _ => rfl
    exact sep_cast hm' (by dsimp only [TumbleFinishMem]; rw [ha1, ha2]; ac_rfl)
  exact hQ vs'.frame_dec vs'.extend_stk elen_nat m' hlen'
    (fun hmv => by dsimp only [elen_nat]; exact ite_eq_left_of_eq_true _ _ (eq_true hmv))
    hnop hm_out

private theorem unitUnsatTrace_of_legacy {mv : Nat} {vals : List (BitVec 8)}
    {bs : List UInt8} {k : Nat} (h : Proof.Spec.UnitUnsatTrace mv vals bs k) :
    LeanQbe.T.Examples.Kissat.Spec.UnitUnsatTrace mv vals bs k := by
  induction h with
  | conflict hl hpc hvf htail => exact .conflict hl hpc hvf htail
  | step hl hpc hv0 _ ih => exact .step hl hpc hv0 ih

private theorem adapt_parseDimacsBodyImpl {Γ : Env}
    (hSk : Γ.Has "kissat_skip_clause" Proof.Spec.fullSkipClSpec)
    (hSwc : Γ.Has "kissat_skip_ws_comments" Dimacs.Spec.kissatSkipWsCommentsSpec)
    (hCl : Γ.Has "kissat_parse_clause" fullIngestClTumSpec)
    (hTf : Γ.Has "kissat_tumble_finish" fullTumbleFinishFidSpec)
    (hProp : Γ.Has "kissat_search_propagate" Proof.PropSearch.Spec.propagateM6Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec) :
    ∀ a m Q X, fullParseBodyM6Spec a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_dimacs_body_impl_body a m Q X := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨c, ext, s, cnf_ptr, cnfBytes, i0, R,
    rfl, hcend, hfit, hi0, hhdr_ok, hcv0, hdcur0, hcl0, hte0, hpr0, hal0, hoom0, hprb0,
    hinc0, hvals0, hwvec0, hinv0, hm, hQ⟩
  have hcok := hinv0.cfgOk
  have hext_ok := hinv0.extOk
  have hsp0 := hinv0.sparse
  have hlen := hsp0.1.lengths
  let h := toFullHdr c s
  let vs := toArrVals s
  have hcap := Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hmvd : h.d.mv.toNat = c.mv := hcap.2.2.2.2.2.2.2.1
  have hnc_d : h.d.nc.toNat = c.nc := by
    change (BitVec.ofNat 64 c.nc).toNat = c.nc
    have := c.hnc; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold dimacsBound at this; omega)
  have hcv_d : h.cur_vars = h.d.mv :=
    BitVec.eq_of_toNat_eq (by rw [hcur.1, hcv0, ← hmvd])
  have hm_f : (FullM6HdrMem c ext s ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm_o := open_parseM6 (as := parseArrs) (by decide) hlen hm_f
  have hm_b : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem c.hdr h ext vs ⋆
      parseExtra c parseArrs c.hdr h ⋆ R) m := by
    dsimp only [ParseM6Mem]; exact sep_cast hm_o (by ac_rfl)
  have hpre : ParseBodyPre c.hdr cend cnf_ptr cnfBytes i0 h ext vs :=
    { m6 := (m6Geom_iff c ext).mpr ⟨hcok, hext_ok⟩
      bounds := parseHdrBounds_of_legacy hlen hsp0.2.2.2.1.2
      lens := Proof.Dense.Shim.arrLensOk_of_legacy hlen (as := parseArrs) (by decide)
      cend_eq := hcend
      cnf_fit := hfit
      i0_le := hi0
      header_ok := by rw [hmvd, hnc_d]; exact hhdr_ok
      cur_vars_eq := hcv_d
      d_cur_eq := hdcur0
      cur_level_zero := by change BitVec.ofNat 64 s.core.cur_level = 0#64; rw [hcl0]
      trail_end_zero := by change BitVec.ofNat 64 s.core.trail_end = 0#64; rw [hte0]
      propagated_zero := by change BitVec.ofNat 64 s.core.propagated = 0#64; rw [hpr0]
      arena_len_zero := by change BitVec.ofNat 64 s.core.arena_len = 0#64; rw [hal0]
      oom_zero := hoom0
      probing_zero := hprb0
      inconsistent_zero := hinc0
      values_zero := by rw [hcap.1]; exact hvals0
      wvec_zero := by rw [hcap.1]; exact hwvec0
      sparse := parseSparseInv_of_legacy rfl hcl0 hsp0 (fun _ _ => rfl) }
  refine kissat_parse_dimacs_body_impl_framed (parseExtra_ok c parseArrs) (strict := false)
    (skipClause_bridge hSk) (skipWsComments_bridge hSwc) (parseClauseBody_bridge c hCl)
    (tumbleFinishBody_bridge c hTf) (searchPropagate_bridge c hProp)
    (defragVectors_bridge c hDefrag) (c.hdr, cend, ()) m Q X ⟨cnf_ptr, cnfBytes, i0, h, ext,
      vs, R, hpre, hm_b, ?_⟩
  intro r h' ext' vs' m' hres hm'
  have hm_cast : (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' parseArrs vs' ⋆
      parseExtra c parseArrs c.hdr h' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m' := by
    dsimp only [ParseM6Mem] at hm'; exact sep_cast hm' (by ac_rfl)
  obtain ⟨s_ex, _, _, _, hhdr', hlen', hcl', hel', hin', _, hm_out⟩ :=
    reconstruct_parseM6_dense (by decide) (by decide) hres.lens hres.bounds.dense
      hres.bounds.tmp_len_le hm_cast
  let s' := (withArrVals (zeroParseScalars s_ex)
    (mergeArrVals parseArrs vs' (toArrVals s_ex))).withHdr h'
  have hext' := ((m6Geom_iff c ext').mp hres.m6).2
  exact hQ r ext' s' m' hlen' hext' hres.ret_cases
    ((congrArg FullHdr.fuel hhdr').symm.trans hres.fuel)
    (fun hne => (congrArg FullHdr.oom hhdr').symm.trans (hres.oom_ok hne))
    ((congrArg FullHdr.probing hhdr').symm.trans hres.probing)
    hres.r20_unsat
    (fun hr1 => by
      obtain ⟨cnf, hpd, hsp', hcl0'⟩ := hres.r1_inv hr1
      exact ⟨cnf, hpd, FullM6HdrInv.mk_inv hcok hext'
        (parseSparseInv_to_legacy hhdr' hlen' hcl' hel' hsp'
          (fun a ha => hin' a (parseClauseArrs_sub_parse ha))),
        by rw [hcl', hcl0']; rfl⟩)
    (fun hut => hres.unit_trace (by
      have hut' := unitUnsatTrace_of_legacy hut
      rw [hmvd, hnc_d]; exact hut'))
    (sep_cast hm_out (by ac_rfl))

private theorem adapt_parseDimacsBody {Γ : Env}
    (hImpl : Γ.Has "kissat_parse_dimacs_body_impl" fullParseBodyM6Spec) :
    ∀ a m Q X, fullParseBodyM6Spec a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_dimacs_body_body a m Q X :=
  Proofs.Parse.kissat_parse_dimacs_body_wrap hImpl

/-- Legacy `SegCert` bridge proving `Proof.Parse.Spec.specs` from `Proofs.Parse` FC proofs. -/
public theorem parse_cert : SegCert Proof.Parse.Spec.deps Src.Parse.fns Proof.Parse.Spec.specs := by
  intro Γ hdeps hrows
  have hBtS : Γ.Sat Backtrack.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hClS : Γ.Sat Clause.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hDmS : Γ.Sat Dimacs.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hF64S : Γ.Sat Float64.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hHpS : Γ.Sat Heap.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hPrS : Γ.Sat PropSearch.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hWaS : Γ.Sat Watch.Spec.specs := fun e he =>
    hdeps e (by simp [Proof.Parse.Spec.deps, he])
  have hInv : Γ.Has "f64u_inv_u64" Float64.Spec.f64uPure1Spec :=
    hF64S.has (e := ⟨"f64u_inv_u64", [i64], [i64], Float64.Spec.f64uPure1Spec, true⟩)
      (by simp [Float64.Spec.specs]) Float64.Spec.f64uPure1Spec_xfree
  have hSub : Γ.Has "f64u_sub" Float64.Spec.f64uPure2Spec :=
    hF64S.has (e := ⟨"f64u_sub", [i64, i64], [i64], Float64.Spec.f64uPure2Spec, true⟩)
      (by simp [Float64.Spec.specs]) Float64.Spec.f64uPure2Spec_xfree
  have hPush := Examples.Kissat.Spec.Heap.has_kissat_push_heap hHpS
  have hNextLit := Dimacs.Spec.has_kissat_next_lit hDmS
  have hAssign := Backtrack.Spec.has_kissat_assign_at_level hBtS
  have hAddCl := Clause.Spec.has_kissat_new_clause hClS
  have hSkip := Dimacs.Spec.has_kissat_skip_clause hDmS
  have hSwc := Dimacs.Spec.has_kissat_skip_ws_comments hDmS
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPrS
  have hDefrag := Watch.Spec.has_kissat_defrag_vectors hWaS
  have hAct := Proof.Parse.Spec.has_kissat_activate_literal hrows
  have hIngest := Proof.Parse.Spec.has_kissat_parse_clause hrows
  have hFinish := Proof.Parse.Spec.has_kissat_tumble_finish hrows
  have hBodyM6 := Proof.Parse.Spec.has_kissat_parse_dimacs_body_impl hrows
  refine ⟨⟨⟨rfl, rfl, rfl⟩, adapt_activateLit hInv hSub hPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, adapt_parseClause hNextLit hAct hAssign hAddCl⟩,
    ⟨⟨rfl, rfl, rfl⟩, adapt_tumbleFinish Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, adapt_parseDimacsBodyImpl hSkip hSwc hIngest hFinish hProp hDefrag⟩,
    ⟨⟨rfl, rfl, rfl⟩, adapt_parseDimacsBody hBodyM6⟩, trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Parse.Shim
