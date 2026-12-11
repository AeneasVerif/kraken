/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_mark_garbage
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reestablish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# `VivRel` Step Lemmas for `kissat_vivify_finish` (`Proofs.Vivify.FinishHelpers`)

Callee steps for `kissat_vivify_mark_garbage`, `kissat_vivify_reestablish`, and
`kissat_vivify_instantiate`, plus the arena-header and `flags` updates of the subsumption
promotion branch, and the `arena` / `arena + flags` memory views.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Small Relation Facts -/

/-- Clause references of the origin state stay live along the relation. -/
public theorem VivRel.refs_mem {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {x : Nat}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hx : x ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    x ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
  Eq.mpr (congrArg (x ∈ ·) r.refs) hx

/-- A `flags` update of the same length keeps the relation. -/
public theorem viv_rel_flags {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {fl : List (BitVec 32)}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hl : fl.length = vs.flags.length) :
    VivRel F0 F_cur hp h0 vs0 e0 h { vs with flags := fl } e := by
  have r1 : VivRel F0 F_cur hp h vs e h { vs with flags := fl } e :=
    ⟨FullHdr.CfgEq.refl h, r.m6, vivM6Rel_refl e, r.bounds, r.cap,
      fun a ha => by
        cases a <;> first | exact hl.trans (r.lens .flags ha) | exact r.lens _ ha,
      viv_core_congr r.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      r.fdec, r.nodup, r.lm, r.mrk, r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
      fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho) rfl rfl rfl
        (fun _ _ => ⟨rfl, rfl, rfl⟩),
      rfl, rfl, fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl, rfl⟩
  exact r.trans r1

/-- `kissat_mark_added_literal(h, lit)` preserves `VivRel` and `h` verbatim. -/
public theorem viv_rel_mark_added_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (larg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (fl' gu' : List (BitVec 32)) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h { vs with flags := fl', glue_used := gu' } e →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
        ArrSet h vivFullArrs { vs with flags := fl', glue_used := gu' } ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_mark_added_literal" [i64, i32] []
      (Arg.var hp, larg, ()) k .auto) m := by
  have hsub : ([.flags, .glue_used] : List ArrayFieldTag) ⊆ vivFullArrs := by decide
  have hm_c := viv_carve_x hsub vivFullArrs_nodup (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm_c
  have hdb := r.bounds
  have hmv := hdb.max_vars_lt; unfold dimacsBound at hmv
  have hfl_len : vs.flags.length = h.max_vars.toNat := r.lens .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := r.lens .glue_used (by decide)
  refine wp_call_of_spec _ _ (hMarkAdded (hp, larg.val, ()) m _ X
    ⟨h, vs.flags, vs.glue_used,
      array64 (hp - 2304#64) e ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R,
      by have := hdb.cur_vars_le; omega,
      by have := hdb.cur_vars_le; omega, hgu_len, by framecalc using hm_c, ?_⟩)
  split
  · exact hk vs.flags vs.glue_used m r hm
  · intro m'
    dsimp only
    intro hm'
    let v := larg.val.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (larg.val &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then
        Limits.extSet64List vs.glue_used 24 (Limits.extGet64Val vs.glue_used 24 + 1#64)
      else vs.glue_used
    have hfl' : fl'.length = vs.flags.length := List.length_set ..
    have hgu' : gu'.length = 64 := by
      dsimp only [gu']; split
      · simp only [Limits.extSet64List, List.length_set]; exact hgu_len
      · exact hgu_len
    have hgu23 : gu'[23]? = vs.glue_used[23]? := by
      dsimp only [gu']; split
      · simp only [Limits.extSet64List]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · rfl
    let vs' : ArrVals := { vs with flags := fl', glue_used := gu' }
    have hun : ∀ a, a ∉ ([.flags, .glue_used] : List ArrayFieldTag) → vs' a = vs a :=
      fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
    have r1 : VivRel F0 F_cur hp h vs e h vs' e :=
      ⟨FullHdr.CfgEq.refl h, r.m6, vivM6Rel_refl e, r.bounds, r.cap,
        fun a ha => by
          cases a <;> first
            | exact hfl'.trans (r.lens .flags ha)
            | exact hgu'
            | exact r.lens _ ha,
        viv_core_congr r.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        r.fdec, r.nodup, r.lm, r.mrk, r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
        fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho) rfl rfl rfl
          (fun _ _ => ⟨rfl, rfl, rfl⟩),
        rfl, rfl, fun a ha => hun a (fun hs => ha (hsub hs)), hgu23⟩
    have hm_m : (Eq (h.At hp) ⋆ ArrSet h [.flags, .glue_used] vs' ⋆
        (array64 (hp - 2304#64) e ⋆
          ArrSet h (vivFullArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R)) m' := by
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
      framecalc using hm'
    exact hk fl' gu' m' (r.trans r1)
      (viv_merge_x hsub vivFullArrs_nodup (by decide) rfl hun hm_m)

/-- A header-word update of a live clause keeping `PH_GARB` / `PH_SHRK` keeps the relation, and
preserves garbage bits, sizes, and literals of every live clause. -/
public theorem viv_rel_arena_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {sref : Nat} {v : BitVec 32}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (href : sref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (h19 : (v &&& 0x00080000#32) = (arenaHdr vs.arena sref &&& 0x00080000#32))
    (h23 : (v &&& 0x00800000#32) = (arenaHdr vs.arena sref &&& 0x00800000#32)) :
    VivRel F0 F_cur hp h0 vs0 e0 h { vs with arena := vs.arena.set sref v } e ∧
    (∀ q ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb (vs.arena.set sref v) q = arenaClauseGarb vs.arena q ∧
      arenaClauseSize (vs.arena.set sref v) q = arenaClauseSize vs.arena q ∧
      arenaClauseLits (vs.arena.set sref v) q = arenaClauseLits vs.arena q) := by
  have hdb : DenseHdrBounds h := r.bounds
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    have : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
    have := hdb.arena_len_le; omega
  have hal' : h.arena_len.toNat ≤ (vs.arena.set sref v).length := by
    rw [List.length_set]; exact hal
  have hu := arenaClausesInv_update_hdr_pres hal r.core.arena href h19 h23
  have hnd := arenaVarsNodup_update_hdr_pres hal r.core.arena r.nodup href h19 h23
  refine ⟨r.trans ?_, hu.2.2⟩
  exact ⟨FullHdr.CfgEq.refl h, r.m6, vivM6Rel_refl e, r.bounds, r.cap,
    fun a ha => by
      cases a <;> first
        | exact (List.length_set ..).trans (r.lens .arena ha) | exact r.lens _ ha,
    viv_coreWitnessInv_arenaKeep r.core hu.1 hu.2.1 hu.2.2
      (viv_arenaLargeSrchOk_of_pres r.core.srch_ok hu.2.1 fun q hq => by
        obtain ⟨hg, hs, _⟩ := hu.2.2 q hq
        have hne1 : sref ≠ q + 1 := by
          by_cases hqs : q = sref
          · omega
          · rcases Nat.lt_or_gt_of_ne hqs with hlt | hgt
            · have := Dense.arenaScanRefs_disjoint hq href hlt
              have := (Dense.arenaNextOff_bounds (ar := vs.arena)
                (r.core.arena.refs_wf q hq).1).1; omega
            · have := Dense.arenaScanRefs_disjoint href hq hgt
              have := (Dense.arenaNextOff_bounds (ar := vs.arena)
                (r.core.arena.refs_wf sref href).1).1; omega
        exact ⟨hg, hs, congrArg (·.getD 0#32) (List.getElem?_set_ne hne1)⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl,
    r.fdec, hnd, r.lm, r.mrk, r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
    fun hdw => viv_denseWatchLargeOk_of_vivArenaPres (F_cur := F_cur) hdw hal hal'
      r.core.arena hu.1 hu.2.1 hu.2.2 rfl rfl,
    hu.2.1, rfl, fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl, rfl⟩

/-! ## 2. `kissat_vivify_mark_garbage` -/

public theorem viv_rel_markgarb_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
      h'.cur_level.toNat ≤ h.cur_level.toNat →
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
      fun h' vs' m' hmp hdb' hlen' hd' hfd' hnd' hcl_le hrefs hgarb_c hother hun hm' => ?_⟩)
  have hcfg : h.CfgEq h' := hmp.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hun .red_refs (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hun .glue_used (by decide)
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
  exact hk h' vs' m' (r.trans r1) hcl_le
    (viv_merge_x hsub vivFullArrs_nodup vivMarkGarbArrs_nodup hcfg hun hm')

/-! ## 3. `kissat_vivify_reestablish` -/

private theorem viv_reest_post {F0 : CNF Nat} {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} (hdb : DenseHdrBounds h) (hw : CoreWitnessInv F0 F_cur h vs)
    (hte_len : h.trail_end.toNat ≤ vs.trail.length) (hmp : VivMetaPres h h')
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (hft : vs'.frame_trail = vs.frame_trail)
    (hcase : (h' = h ∧ vs' = vs) ∨
      ∃ target_lvl : BitVec 64,
        target_lvl.toNat < h.cur_level.toNat ∧
        BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
          vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl h'.heap_len
          h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
          vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
          vs'.trail_pos vs'.heap vs'.pos ∧
        h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
          h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
          target_lvl) :
    DenseHdrBounds h' ∧ CoreWitnessInv F0 F_cur h' vs' := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨tl, htl, hbt, hh'⟩
  · exact ⟨hdb, hw⟩
  · have hcl : h'.cur_level = tl := by rw [hh']; cases h; rfl
    have hcfg : h.CfgEq h' := hmp.cfg
    have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
    have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
    have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
    have ⟨_, _, _, _, _, _, _, _, _, hte_le, hpr_le, _⟩ := hbt
    have hdb' : DenseHdrBounds h' :=
      { max_vars_lt := by rw [hmv]; exact hdb.max_vars_lt
        arena_cap_lt := by rw [hac]; exact hdb.arena_cap_lt
        wcap_lt := by rw [hwc]; exact hdb.wcap_lt
        cur_vars_le := by rw [hmp.cur_vars, hmv]; exact hdb.cur_vars_le
        arena_len_le := by rw [hmp.arena_len, hac]; exact hdb.arena_len_le
        wlen_le := by rw [hmp.wlen, hwc]; exact hdb.wlen_le
        trail_end_le := by rw [hmp.cur_vars]; exact Nat.le_trans hte_le hdb.trail_end_le
        propagated_le := hpr_le }
    exact ⟨hdb', coreWitnessInv_of_backtrack hw hte_len htl hmp.cur_vars hmp.arena_len
      hmp.wlen hmp.dense_mode hmp.inconsistent hcl har hwv hws hft hbt⟩

public theorem viv_rel_reest_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hReest : Γ.Has "kissat_vivify_reestablish" vivReestablishSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (carg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hcr : carg.val.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_reestablish" [i64, i32] []
      (Arg.var hp, carg, ()) k .auto) m := by
  have hsub : vivReestablishArrs ⊆ vivFullArrs := by decide
  have hdb : DenseHdrBounds h := r.bounds
  have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
    have htl : vs.trail.length = h.max_vars.toNat := r.lens .trail (by decide)
    have := hdb.trail_end_le; have := hdb.cur_vars_le; omega
  refine wp_call_of_spec _ _ (hReest (hp, carg.val, ()) m _ X
    ⟨F_cur, h, vs, array64 (hp - 2304#64) e ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivReestablishArrs)) vs ⋆ R,
      hdb.max_vars_lt, hdb.arena_cap_lt, hdb.cur_vars_le, hdb.arena_len_le, hdb.trail_end_le,
      r.core.cur_level_le, viv_arrLensOk_subset hsub r.lens, r.core.arena,
      coreWitnessInv_toBacktrackTrailInv r.core hte_len, hcr,
      viv_carve_x hsub vivFullArrs_nodup vivReestablishArrs_nodup hm,
      fun h' vs' m' hmp hlen' har _ hft hun _ hcase hm' => ?_⟩)
  have hcfg : h.CfgEq h' := hmp.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hun .red_refs (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hun .glue_used (by decide)
  have hfd_eq : vs'.frame_dec = vs.frame_dec := hun .frame_dec (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := hun .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hun .watch_stk (by decide)
  obtain ⟨hdb', hw'⟩ := viv_reest_post hdb r.core hte_len hmp har hwv hws hft hcase
  have ⟨hfd', hcl_le⟩ : VivFrameDecOk h' vs' ∧ h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨tl, htl, hbt, hh'⟩
    · exact ⟨r.fdec, Nat.le_refl _⟩
    · have hcl : h'.cur_level = tl := by rw [hh']; cases h; rfl
      exact ⟨viv_frameDecOk_of_backtrack r.fdec hmp.cur_vars hcl htl hfd_eq
          (coreWitnessInv_toBacktrackTrailInv r.core hte_len) hbt,
        by rw [hcl]; omega⟩
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_merge hcfg r.lens hlen' hun, hw', hfd',
      by rw [hmp.arena_len, har]; exact r.nodup, by rw [hmv, hlm_eq]; exact r.lm,
      by rw [hmv, hmrk_eq]; exact r.mrk, hmp.dense_mode.trans r.dm, hmp.cur_vars, hmp.probing,
      by rw [hmp.fuel]; exact Nat.le_refl _, hmp.arena_len, hmp.first_reducible, hmp.tmp_len,
      hmp.min_clr_len,
      hmp.extend_len,
      fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep hdw0 hmp.dense_mode hmp.cur_vars hmp.arena_len
        (fun ho => hmp.oom.symm.trans ho) hwv hws (by rw [hmp.arena_len, har])
        (fun _ _ => by rw [har]; exact ⟨rfl, rfl, rfl⟩),
      by rw [hmp.arena_len, har], hrr, fun a ha => hun a (fun hs => ha (hsub hs)), by rw [hgu]⟩
  exact hk h' vs' m' (r.trans r1) hcl_le
    (viv_merge_x hsub vivFullArrs_nodup vivReestablishArrs_nodup hcfg hun hm')

/-! ## 4. `kissat_vivify_instantiate` -/

public theorem viv_rel_inst_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hInst : Γ.Has "kissat_vivify_instantiate" vivInstSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    (hdw0 : DenseWatchLargeOk h0 vs0)
    {R : Mem 64 → Prop} {m : Mem 64} (carg sarg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hoom : h.oom = 0#64)
    (hcr : carg.val.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena carg.val.toNat = false)
    (hsize : sarg.val.toNat ≤ arenaClauseSize vs.arena carg.val.toNat)
    (hsz : sarg.val.toNat ≤ h.max_vars.toNat)
    (hnd_tmp : ((vs.tmp_lits.take sarg.val.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub : ∀ l ∈ (vs.tmp_lits.take sarg.val.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vs.arena carg.val.toNat)
    (har_sub : ∀ l ∈ arenaClauseLits vs.arena carg.val.toNat,
      l ∈ (vs.tmp_lits.take sarg.val.toNat).map BitVec.toNat ∨
      (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0))
    (hdec : h.cur_level.toNat = sarg.val.toNat →
      ∀ i < h.trail_end.toNat,
        let p := (vs.trail[i]?.getD 0#32).toNat
        0 < (vs.level[p / 2]?.getD 0#32).toNat →
        (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
        vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
        p ^^^ 1 ∈ arenaClauseLits vs.arena carg.val.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (ir : BitVec 64) (e' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e' →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      (ir = 0#64 ∨ ir = 1#64 ∨ ir = 2#64 ∨ ir = 20#64) → (ir = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ir, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_instantiate" [i64, i32, i32] [i64]
      (Arg.var hp, carg, sarg, ()) k .auto) m := by
  refine wp_call_of_spec _ _ (hInst (hp, carg.val, sarg.val, ()) m _ X
    ⟨F0, F_cur, e, h, vs, R, r.m6, r.bounds, r.cap, r.lens, r.core, r.fdec, r.nodup, r.dw hdw0,
      r.lm, r.mrk, r.dm, hoom, hcr, hng, hsize, hsz, hnd_tmp, htmp_sub, har_sub, hdec, hm,
      fun ir e' h' vs' m' hcfg hm6 hrel hdb hlen hw hfd' hnd hlm hmrk hdm hcv hprob hfl hcl_le
        hal hfr htl hmcl hext _ hdw hrefs hrr hun hgu' hir h20 hm' => ?_⟩)
  exact hk ir e' h' vs' m'
    (r.trans ⟨hcfg, hm6, hrel, hdb, viv_capBounds_of_cfgEq hcfg r.cap, hlen, hw, hfd', hnd, hlm,
      hmrk, hdm, hcv, hprob, hfl, hal, hfr, htl, hmcl, hext, hdw, hrefs, hrr, hun, hgu'⟩)
    hcl_le hir h20 hm'

/-- Bounds for the promotion loop over the literals of a live clause. -/
public theorem viv_promo_lits {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {sref : Nat}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (href : sref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena sref = false) :
    sref + 3 + arenaClauseSize vs.arena sref ≤ vs.arena.length ∧
    ∀ k < arenaClauseSize vs.arena sref, sref + 3 + k < vs.arena.length ∧
      (vs.arena[sref + 3 + k]?.getD 0#32).toNat / 2 < vs.flags.length := by
  have hdb : DenseHdrBounds h := r.bounds
  have hal : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := r.lens .flags (by decide)
  have hwf := r.core.arena.refs_wf sref href
  have hbd : sref + 3 + arenaClauseSize vs.arena sref ≤ vs.arena.length := by
    have := hwf.2.2.1; have := hwf.2.2.2.1; have := hdb.arena_len_le; omega
  refine ⟨hbd, fun k hk => ⟨by omega, ?_⟩⟩
  have hl := r.core.arena.lits_lt sref href hng _
    ((Proofs.Dense.arenaClauseLits_mem_iff hbd).mpr ⟨k, hk, rfl⟩)
  have := hdb.cur_vars_le; omega

/-! ## 5. `arena` and `arena + flags` Memory Views -/

/-- Footprint rest outside `arena`. -/
public abbrev finRestA : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])

private theorem fin_subA (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.arena] vs = array (t := i32) h.arena vs.arena := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

public theorem fin_viewA {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestA vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena] (by decide) vivFullArrs_nodup (by decide),
    fin_subA] at hm
  framecalc using hm

/-- The `arena`-free rest ignores `arena` updates. -/
public theorem fin_rest_set (h : FullHdr) (vs : ArrVals) (ar : List (BitVec 32)) :
    ArrSet h finRestA { vs with arena := ar } = ArrSet h finRestA vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [finRestA, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
    cases a <;> first | rfl | exact absurd ha.2 (by simp)

public theorem fin_foldA {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {ar : List (BitVec 32)}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestA vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs { vs with arena := ar } ⋆ R) m := by
  rw [← fin_rest_set h vs ar] at hm
  rw [ArrSet.carve [ArrayFieldTag.arena] (by decide) vivFullArrs_nodup (by decide), fin_subA]
  framecalc using hm

/-- Footprint rest outside `arena`, `flags`. -/
public abbrev finRestAF : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.arena, .flags])

private theorem fin_subAF (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.arena, .flags] vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.flags vs.flags) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

public theorem fin_viewF {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {ar : List (BitVec 32)}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestA vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.flags vs.flags ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestAF vs ⋆ R)) m := by
  have hl : finRestA.filter (· ∉ [ArrayFieldTag.flags]) = finRestAF := by decide
  have hsub : ArrSet h [ArrayFieldTag.flags] vs = array (t := i32) h.flags vs.flags := by
    simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]
  rw [ArrSet.carve [ArrayFieldTag.flags] (by decide) (by decide) (by decide), hl, hsub] at hm
  framecalc using hm

public theorem fin_foldAF {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {fl : List (BitVec 32)}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.flags fl ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestAF vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs { vs with flags := fl } ⋆ R) m := by
  have hrest : ArrSet h finRestAF vs = ArrSet h finRestAF { vs with flags := fl } :=
    (ArrSet.congr_vals fun a ha => by
      simp only [finRestAF, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hrest] at hm
  rw [ArrSet.carve [ArrayFieldTag.arena, .flags] (by decide) vivFullArrs_nodup (by decide),
    fin_subAF]
  framecalc using hm

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
