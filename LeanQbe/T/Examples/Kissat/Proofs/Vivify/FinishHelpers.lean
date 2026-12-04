/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_mark_garbage
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reestablish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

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
      r.nodup, r.lm, r.mrk, r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl,
      fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho) rfl rfl rfl
        (fun _ _ => ⟨rfl, rfl, rfl⟩),
      rfl, rfl, fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl⟩
  exact r.trans r1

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
    hnd, r.lm, r.mrk, r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl,
    fun hdw => viv_denseWatchLargeOk_of_vivArenaPres (F_cur := F_cur) hdw hal hal'
      r.core.arena hu.1 hu.2.1 hu.2.2 rfl rfl,
    hu.2.1, rfl, fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl⟩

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
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_mark_garbage" [i64, i32] []
      (Arg.var hp, carg, ()) k) m := by
  have hsub : vivMarkGarbArrs ⊆ vivFullArrs := by decide
  refine wp_call_of_spec _ _ (hMark (hp, carg.val, ()) m _ X
    ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) e ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivMarkGarbArrs)) vs ⋆ R,
      r.bounds, viv_arrLensOk_subset hsub r.lens, r.core, r.nodup, hcr,
      viv_carve_x hsub vivFullArrs_nodup vivMarkGarbArrs_nodup hm,
      fun h' vs' m' hmp hdb' hlen' hw' hnd' _ hrefs hdw' hun hm' => ?_⟩)
  have hcfg : h.CfgEq h' := hmp.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hun .red_refs (by decide)
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_merge hcfg r.lens hlen' hun, hw', hnd', by rw [hmv, hlm_eq]; exact r.lm,
      by rw [hmv, hmrk_eq]; exact r.mrk, hmp.dense_mode.trans r.dm, hmp.cur_vars, hmp.probing,
      by rw [hmp.fuel]; exact Nat.le_refl _, hmp.arena_len, hmp.tmp_len, hmp.min_clr_len,
      hmp.extend_len, hdw', hrefs, hrr, fun a ha => hun a (fun hs => ha (hsub hs))⟩
  exact hk h' vs' m' (r.trans r1)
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
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_reestablish" [i64, i32] []
      (Arg.var hp, carg, ()) k) m := by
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
  have hwv : vs'.watch_vec = vs.watch_vec := hun .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hun .watch_stk (by decide)
  obtain ⟨hdb', hw'⟩ := viv_reest_post hdb r.core hte_len hmp har hwv hws hft hcase
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_merge hcfg r.lens hlen' hun, hw',
      by rw [hmp.arena_len, har]; exact r.nodup, by rw [hmv, hlm_eq]; exact r.lm,
      by rw [hmv, hmrk_eq]; exact r.mrk, hmp.dense_mode.trans r.dm, hmp.cur_vars, hmp.probing,
      by rw [hmp.fuel]; exact Nat.le_refl _, hmp.arena_len, hmp.tmp_len, hmp.min_clr_len,
      hmp.extend_len,
      fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep hdw0 hmp.dense_mode hmp.cur_vars hmp.arena_len
        (fun ho => hmp.oom.symm.trans ho) hwv hws (by rw [hmp.arena_len, har])
        (fun _ _ => by rw [har]; exact ⟨rfl, rfl, rfl⟩),
      by rw [hmp.arena_len, har], hrr, fun a ha => hun a (fun hs => ha (hsub hs))⟩
  exact hk h' vs' m' (r.trans r1)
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
    (hsize : arenaClauseSize vs.arena carg.val.toNat = sarg.val.toNat)
    (hsz : sarg.val.toNat ≤ h.max_vars.toNat)
    (hperm : ((vs.tmp_lits.take sarg.val.toNat).map BitVec.toNat).Perm
      (arenaClauseLits vs.arena carg.val.toNat))
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (ir : BitVec 64) (e' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e' →
      (ir = 0#64 ∨ ir = 1#64 ∨ ir = 2#64 ∨ ir = 20#64) → (ir = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ir, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_instantiate" [i64, i32, i32] [i64]
      (Arg.var hp, carg, sarg, ()) k) m := by
  refine wp_call_of_spec _ _ (hInst (hp, carg.val, sarg.val, ()) m _ X
    ⟨F0, F_cur, e, h, vs, R, r.m6, r.bounds, r.cap, r.lens, r.core, r.nodup, r.dw hdw0,
      r.lm, r.mrk, r.dm,
      hoom, hcr, hng, hsize, hsz, hperm, hm,
      fun ir e' h' vs' m' hcfg hm6 hrel hdb hlen hw hnd hlm hmrk hdm hcv hprob hfl hal htl
        hmcl hext _ hdw hrefs hrr hun hir h20 hm' => ?_⟩)
  exact hk ir e' h' vs' m'
    (r.trans ⟨hcfg, hm6, hrel, hdb, viv_capBounds_of_cfgEq hcfg r.cap, hlen, hw, hnd, hlm, hmrk,
      hdm, hcv, hprob, hfl, hal, htl, hmcl, hext, hdw, hrefs, hrr, hun⟩) hir h20 hm'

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
  simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, sep_emp]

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
  simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, sep_emp]

public theorem fin_viewF {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {ar : List (BitVec 32)}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestA vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.flags vs.flags ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h finRestAF vs ⋆ R)) m := by
  have hl : finRestA.filter (· ∉ [ArrayFieldTag.flags]) = finRestAF := by decide
  have hsub : ArrSet h [ArrayFieldTag.flags] vs = array (t := i32) h.flags vs.flags := by
    simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, sep_emp]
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
