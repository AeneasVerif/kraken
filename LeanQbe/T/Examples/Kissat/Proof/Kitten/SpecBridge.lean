/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Cert
public import LeanQbe.T.Examples.Kissat.Proof.Full
import LeanQbe.T.Examples.Kissat.Proof.Internal.Wp0
import LeanQbe.T.Examples.Kissat.Proof.Internal.SpecBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# Refinement Bridge: `Kissat.Proof.Kitten` -> `Kissat.Spec.Kitten`

Connects the pure `FullMem`-free contracts in `Kissat.Spec.Kitten` (`kittenMaxVarsSpec`,
`kittenInitSpec`, `kittenAddClauseSpec`, `kittenSolveSpec`, and `Spec.Kitten.specs`) to the
existing `K6` proof certificates in `Kissat.Proof.Kitten` and `Kissat.Proof.Full.fullEnv`:

1. `Spec.XFree` and table hygiene (`kittenSpecs_nodup`, `kittenSpecs_noExit`, `kittenSpecs_xfree`)
   for `Spec.Kitten.specs`.
2. Equivalence lemmas between `K6Layout` / `K6Sub` / `K6State` / `K6Inv` / `K6TrailSynced` /
   `K6HwmClean` and their `FullMem`-free `Spec.Kitten` counterparts.
3. `KittenHdrOk` -> `FullCfg` / `FullMem` / `FullArrs` bridge via bounded `peel_step_*`
   workspace decomposition (`<= 10` terms per `ac_rfl`).
4. Refinement theorems (`kittenMaxVarsSpec_le_m6`, `kittenInitSpec_le_step13`,
   `kittenAddClauseSpec_le_step13`, `kittenAddClauseSpec_le_hw`, `kittenSolveSpec_le_step13`)
   and `Proof.Full.fullEnv` capability projections (`fullEnv_sat_kittenSpecs`,
   `fullEnv_has_kitten_*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. `XFree` & Table Hygiene for `Spec.Kitten.specs` -/

theorem kittenMaxVarsSpec_xfree : Spec.Kitten.kittenMaxVarsSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨cap, ⟨⟩⟩; exact h

theorem kittenInitSpec_xfree : Spec.Kitten.kittenInitSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨hp, nv, ⟨⟩⟩; exact h

theorem kittenAddClauseSpec_xfree : Spec.Kitten.kittenAddClauseSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨hp, lp, sz, ⟨⟩⟩; exact h

theorem kittenSolveSpec_xfree : Spec.Kitten.kittenSolveSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨hp, tl, ⟨⟩⟩; exact h

theorem kittenSpecs_nodup : (Spec.Kitten.specs.map SpecEntry.name).Nodup := by
  decide

theorem kittenSpecs_noExit : ∀ e ∈ Spec.Kitten.specs, e.noExit = true := by
  intro e he
  simp only [Spec.Kitten.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

theorem kittenSpecs_xfree : ∀ e ∈ Spec.Kitten.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Kitten.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact kittenMaxVarsSpec_xfree
  · exact kittenInitSpec_xfree
  · exact kittenAddClauseSpec_xfree
  · exact kittenSolveSpec_xfree

/-! ## 2. `K6` ↔ `Spec.Kitten` State & Invariant Bridges -/

@[expose] public def toKittenLayout (L : K6Layout) : KittenLayout := ⟨L.maxV, L.acap⟩

private def toKittenSub (E : K6Sub) : KittenSub := ⟨toKittenLayout E.cap, E.effV⟩

@[expose] public def toKittenState (ks : K6State) : KittenState where
  nv := ks.nv
  nc := ks.nc
  lvl := ks.lvl
  prop := ks.prop
  trl_end := ks.trl_end
  unass := ks.unass
  incons := ks.incons
  qfirst := ks.qfirst
  qlast := ks.qlast
  qsearch := ks.qsearch
  qstamp := ks.qstamp
  ticks := ks.ticks
  tick_lim := ks.tick_lim
  alen := ks.alen
  acap := ks.acap
  nassump := ks.nassump
  nkl := ks.nkl
  nana := ks.nana
  status := ks.status
  phase := ks.phase
  openCnt := ks.openCnt
  max_v := ks.max_v
  max_orig := ks.max_orig
  max_cl := ks.max_cl
  neq := ks.neq
  hdrTail := ks.hdrTail
  lvlArr := ks.lvlArr
  rsn := ks.rsn
  qprev := ks.qprev
  qnext := ks.qnext
  qstampArr := ks.qstampArr
  trl := ks.trl
  flags := ks.flags
  ana := ks.ana
  kl := ks.kl
  assump := ks.assump
  vals := ks.vals
  whead := ks.whead
  wnext := ks.wnext
  wblit := ks.wblit
  clOff := ks.clOff
  clSz := ks.clSz
  arena := ks.arena

private theorem k6UnpackU8x4_eq : ∀ xs, k6UnpackU8x4 xs = kittenUnpackU8x4 xs
  | [] => rfl
  | _ :: ws => by
    unfold k6UnpackU8x4 kittenUnpackU8x4
    rw [k6UnpackU8x4_eq ws]
    rfl

private theorem k6DeinterleaveEven_eq : ∀ xs, k6DeinterleaveEven xs = kittenDeinterleaveEven xs
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    unfold k6DeinterleaveEven kittenDeinterleaveEven
    rw [k6DeinterleaveEven_eq rest]

private theorem k6DeinterleaveOdd_eq : ∀ xs, k6DeinterleaveOdd xs = kittenDeinterleaveOdd xs
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    unfold k6DeinterleaveOdd kittenDeinterleaveOdd
    rw [k6DeinterleaveOdd_eq rest]

private theorem k6SubOf_toKitten (L : K6Layout) (mv : Nat) :
    toKittenSub (k6SubOf L mv) = kittenSubOf (toKittenLayout L) mv := by
  unfold k6SubOf kittenSubOf toKittenSub toKittenLayout
  by_cases hc : 256 ≤ mv ∧ mv ≤ L.maxV ∧ mv % 2 = 0
  · rw [dite_eq_left hc, ite_eq_left hc]
  · rw [dite_eq_right hc, ite_eq_right hc]

private theorem toKittenSub_ofSlab (L : K6Layout) (xs : List (BitVec 32)) :
    toKittenSub (k6SubOfSlab L xs) = kittenSubOfSlab (toKittenLayout L) xs :=
  k6SubOf_toKitten L (xs[21]?.getD 0#32).toNat

private theorem toKittenState_ofSlabAt (E : K6Sub) (xs : List (BitVec 32)) :
    toKittenState (K6State.ofSlabAt E xs) = KittenState.ofSlabAt (toKittenSub E) xs := by
  unfold toKittenState K6State.ofSlabAt KittenState.ofSlabAt
  rw [k6UnpackU8x4_eq, k6DeinterleaveEven_eq, k6DeinterleaveOdd_eq]
  rfl

private theorem toKittenState_ofSlab (L : K6Layout) (xs : List (BitVec 32)) :
    toKittenState (K6State.ofSlab L xs) = KittenState.ofSlab (toKittenLayout L) xs := by
  unfold K6State.ofSlab KittenState.ofSlab
  rw [toKittenState_ofSlabAt, toKittenSub_ofSlab]

public theorem toKittenState_ofScratch (L : K6Layout) (scr : List (BitVec 32)) :
    toKittenState (k6StateOfScratch L scr) = kittenStateOfScratch (toKittenLayout L) scr :=
  toKittenState_ofSlab L (scr.drop L.k6Base)

private theorem k5WChain_iff_kittenWChain {wnext : List (BitVec 32)} {hd : BitVec 32}
    {ch : List Nat} : K5WChain wnext hd ch ↔ KittenWChain wnext hd ch := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons hw _ ih => exact .cons hw ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons hw _ ih => exact .cons hw ih

private theorem k6ShapesOk_iff {E : K6Sub} {ks : K6State} :
    ks.ShapesOk E ↔ (toKittenState ks).ShapesOk (toKittenSub E) := by
  constructor
  · intro h; exact ⟨h.hdrTail_len, h.lvlArr_len, h.rsn_len, h.qprev_len, h.qnext_len,
      h.qstampArr_len, h.trl_len, h.flags_len, h.ana_len, h.kl_len, h.assump_len, h.vals_len,
      h.whead_len, h.wnext_len, h.wblit_len, h.clOff_len, h.clSz_len, h.arena_len⟩
  · intro h; exact ⟨h.hdrTail_len, h.lvlArr_len, h.rsn_len, h.qprev_len, h.qnext_len,
      h.qstampArr_len, h.trl_len, h.flags_len, h.ana_len, h.kl_len, h.assump_len, h.vals_len,
      h.whead_len, h.wnext_len, h.wblit_len, h.clOff_len, h.clSz_len, h.arena_len⟩

private theorem k6ClausesOk_iff {E : K6Sub} {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6ClausesOk E P ks ↔ KittenClausesOk (toKittenSub E) P (toKittenState ks) := by
  constructor
  · intro h; exact ⟨h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq, h.nv_le, h.nc_le,
      h.alen_le, h.nassump_le, h.nkl_le, h.nana_le, h.cl_wf, h.cl_mono, h.incons_ok,
      h.assump_ok, h.flags_clean⟩
  · intro h; exact ⟨h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq, h.nv_le, h.nc_le,
      h.alen_le, h.nassump_le, h.nkl_le, h.nana_le, h.cl_wf, h.cl_mono, h.incons_ok,
      h.assump_ok, h.flags_clean⟩

private theorem k6WatchesOk_iff {ks : K6State} :
    K6WatchesOk ks ↔ KittenWatchesOk (toKittenState ks) := by
  constructor
  · rintro ⟨ch, hlen, hnd, hch, hmem⟩
    exact ⟨ch, hlen, hnd, fun l hl => (k5WChain_iff_kittenWChain).mp (hch l hl), hmem⟩
  · rintro ⟨ch, hlen, hnd, hch, hmem⟩
    exact ⟨ch, hlen, hnd, fun l hl => (k5WChain_iff_kittenWChain).mpr (hch l hl), hmem⟩

private theorem k6BaseAssignOk_iff {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6BaseAssignOk P ks ↔ KittenBaseAssignOk P (toKittenState ks) := by
  constructor
  · intro h; exact ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff,
      h.vals_nz_iff_trl, h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono,
      h.dec_earliest, h.lvl0_ok⟩
  · intro h; exact ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff,
      h.vals_nz_iff_trl, h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono,
      h.dec_earliest, h.lvl0_ok⟩

private theorem k6ReasonOk_iff {ks : K6State} :
    K6ReasonOk ks ↔ KittenReasonOk (toKittenState ks) := by
  rfl

public theorem k6Inv_iff {L : K6Layout} {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6Inv L P ks ↔ KittenInv (toKittenLayout L) P (toKittenState ks) := by
  constructor
  · intro h
    refine ⟨h.heff, ?_, ?_, k6WatchesOk_iff.mp h.watches,
      k6BaseAssignOk_iff.mp h.assign, k6ReasonOk_iff.mp h.reasons⟩
    · rw [← k6SubOf_toKitten]; exact k6ShapesOk_iff.mp h.shapes
    · rw [← k6SubOf_toKitten]; exact k6ClausesOk_iff.mp h.clauses
  · intro h
    refine ⟨h.heff, ?_, ?_, k6WatchesOk_iff.mpr h.watches,
      k6BaseAssignOk_iff.mpr h.assign, k6ReasonOk_iff.mpr h.reasons⟩
    · have := h.shapes; rw [← k6SubOf_toKitten] at this; exact k6ShapesOk_iff.mpr this
    · have := h.clauses; rw [← k6SubOf_toKitten] at this; exact k6ClausesOk_iff.mpr this

public theorem k6TrailSynced_iff {ks : K6State} :
    K6TrailSynced ks ↔ KittenTrailSynced (toKittenState ks) := by
  rfl

public theorem k6HwmClean_iff {L : K6Layout} {hw : BitVec 32} {ks : K6State} :
    K6HwmClean L hw ks ↔ KittenHwmClean (toKittenLayout L) hw (toKittenState ks) := by
  rfl

/-! ## 3. `KittenHdrOk` -> `FullCfg`, Base `FullState`, and `toFullHdr` -/

@[expose] public def cfgOfKittenHdr (h : FullHdr) (hp : BitVec 64) (avail maxV : Nat)
    (hk : KittenHdrOk h hp avail maxV) : FullCfg where
  hdr := hp
  avail := avail
  mv := h.d.mv.toNat
  max_vars := h.max_vars.toNat
  bva_cap := h.bva_cap.toNat
  nc := h.d.nc.toNat
  arena_cap := h.arena_cap.toNat
  wcap := h.wcap.toNat
  delayed_cap := h.delayed_cap.toNat
  red_cap := h.red_cap.toNat
  extend_cap := h.extend_cap.toNat
  scratch_cap := h.scratch_cap.toNat
  hbva := hk.max_vars_eq
  hmv := hk.mv_lt
  hmaxv := hk.max_vars_lt
  hnc := hk.nc_lt
  harena := hk.arena_cap_lt
  hwcap := hk.wcap_lt
  hdel := hk.delayed_cap_lt
  hred := hk.red_cap_lt
  hext := hk.extend_cap_lt
  hscr := hk.scratch_cap_lt
  havail_fit := hk.hp_fit
  hsize := hk.hsize

private def mkBaseCore (vals lit_mark mrk : List (BitVec 8))
    (flags lvl rsns trl trail_pos tmp min_clr frame_trail frame_dec
      wvec repr min_stk arena wstk : List (BitVec 32)) : FullCoreState where
  d_cur := 0#64
  d_val := 0#64
  cur_vars := 0
  unassigned := 0#64
  arena_len := 0
  wlen := 0
  wusable := 0#64
  arena_garbage := 0#64
  first_reducible := 0#64
  num_irred := 0#64
  num_redundant := 0#64
  num_binary := 0#64
  unflushed := 0#64
  probing := 0#64
  trail_end := 0
  propagated := 0
  cur_level := 0
  fuel := 0#64
  confl_ref := 0#64
  confl_type := 0#64
  confl_lit0 := 0#64
  confl_lit1 := 0#64
  tmp_cnt := 0
  tmp_len := 0
  min_clr_len := 0
  min_clr_full := 0#64
  oom := 0#64
  dense_mode := 0#64
  inconsistent := 0#64
  vals := vals
  lit_mark := lit_mark
  mrk := mrk
  flags := flags
  lvl := lvl
  rsns := rsns
  trl := trl
  trail_pos := trail_pos
  tmp := tmp
  min_clr := min_clr
  frame_trail := frame_trail
  frame_dec := frame_dec
  wvec := wvec
  repr := repr
  min_stk := min_stk
  arena := arena
  wstk := wstk

private def mkBaseScratch (walk_vals phases phases_target phases_best walk_best : List (BitVec 8))
    (heap pos shrink_stk q_prev q_next q_stamp wsort work_stk1 work_stk2
      tarjan_mark tarjan_reach : List (BitVec 32))
    (score sim_sig : List (BitVec 64))
    (glue_used last_learned delayed red_refs extend_stk scratch_buf : List (BitVec 32)) :
    FullScratch where
  heap_len := 0
  scinc := 0#64
  rel_period := 0#64
  rel_limit := 0#64
  rel_wait := 0#64
  rel_u := 0#64
  rel_v := 0#64
  rel_trigger := 0#64
  conflicts := 0#64
  learned_lits := 0#64
  min_removed := 0#64
  delayed_len := 0
  stable := 0#64
  switched := 0#64
  mode_count := 0#64
  mode_confl_lim := 0#64
  mode_tick_lim := 0#64
  mode_saved_ticks := 0#64
  search_ticks := 0#64
  q_first := 0#64
  q_last := 0#64
  q_search_idx := 0#64
  q_search_stamp := 0#64
  q_cur_stamp := 0#64
  target_assigned := 0#64
  best_assigned := 0#64
  rephase_limit := 0#64
  rephased := 0#64
  reduce_limit := 0#64
  reductions := 0#64
  tier1 := 0#64
  tier2 := 0#64
  restarts := 0#64
  restart_limit := 0#64
  ema_fast_biased := 0#64
  ema_fast_exp := 0#64
  ema_slow_biased := 0#64
  ema_slow_exp := 0#64
  extend_len := 0
  rng_state := 0#64
  chrono_levels := 0#64
  otfs_cnt := 0#64
  eager_sub_cnt := 0#64
  probe_limit := 0#64
  probings := 0#64
  elim_limit := 0#64
  eliminations := 0#64
  elim_bound := 0#64
  iterating := 0#64
  hbr_cnt := 0#64
  trans_cnt := 0#64
  viv_cnt := 0#64
  subst_cnt := 0#64
  cong_cnt := 0#64
  sweep_cnt := 0#64
  bve_cnt := 0#64
  bce_cnt := 0#64
  bva_cnt := 0#64
  walk_cnt_stat := 0#64
  fwd_sub_cnt := 0#64
  fwd_str_cnt := 0#64
  ant_sz := 0#64
  res_sz := 0#64
  walk_vals := walk_vals
  phases := phases
  phases_target := phases_target
  phases_best := phases_best
  walk_best := walk_best
  heap := heap
  pos := pos
  shrink_stk := shrink_stk
  q_prev := q_prev
  q_next := q_next
  q_stamp := q_stamp
  wsort := wsort
  work_stk1 := work_stk1
  work_stk2 := work_stk2
  tarjan_mark := tarjan_mark
  tarjan_reach := tarjan_reach
  score := score
  sim_sig := sim_sig
  glue_used := glue_used
  last_learned := last_learned
  delayed := delayed
  red_refs := red_refs
  extend_stk := extend_stk
  scratch_buf := scratch_buf

private theorem cfgOfKittenHdr_pArena {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pArena = h.arena :=
  congrArg FullHdr.arena hk.ptrs_eq

public theorem cfgOfKittenHdr_pGlueUsed {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pGlueUsed = h.glue_used :=
  congrArg FullHdr.glue_used hk.ptrs_eq

private theorem cfgOfKittenHdr_pLastLearned {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pLastLearned = h.last_learned :=
  congrArg FullHdr.last_learned hk.ptrs_eq

private theorem cfgOfKittenHdr_pWstk {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pWstk = h.watch_stk := by
  have ha := cfgOfKittenHdr_pArena hk
  unfold FullCfg.pWstk cfgOfKittenHdr at ha ⊢
  rw [ha, hk.watch_stk_eq]

private theorem cfgOfKittenHdr_pDelayed {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pDelayed = h.delayed := by
  have hw := cfgOfKittenHdr_pWstk hk
  unfold FullCfg.pDelayed cfgOfKittenHdr at hw ⊢
  rw [hw, hk.delayed_eq]

private theorem cfgOfKittenHdr_pRedRefs {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pRedRefs = h.red_refs := by
  have hd := cfgOfKittenHdr_pDelayed hk
  unfold FullCfg.pRedRefs cfgOfKittenHdr at hd ⊢
  rw [hd, hk.red_refs_eq]

private theorem cfgOfKittenHdr_pExtendStk {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pExtendStk = h.extend_stk := by
  have hr := cfgOfKittenHdr_pRedRefs hk
  unfold FullCfg.pExtendStk cfgOfKittenHdr at hr ⊢
  rw [hr, hk.extend_stk_eq]

public theorem cfgOfKittenHdr_pScratchBuf {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    (cfgOfKittenHdr h hp avail maxV hk).pScratchBuf = h.scratch_buf := by
  have he := cfgOfKittenHdr_pExtendStk hk
  unfold FullCfg.pScratchBuf cfgOfKittenHdr at he ⊢
  rw [he, hk.scratch_buf_eq]

private theorem cfgEq_ofKittenHdr {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) (s0 : FullState) :
    (toFullHdr (cfgOfKittenHdr h hp avail maxV hk) s0).CfgEq h := by
  let c := cfgOfKittenHdr h hp avail maxV hk
  let hd0 := Spec.Internal.initPtrsUpd h hp h.max_vars.toNat
  have hw : c.pWstk = hd0.watch_stk := (cfgOfKittenHdr_pWstk hk).trans
    (congrArg FullHdr.watch_stk hk.ptrs_eq).symm
  have hd : c.pDelayed = hd0.delayed := (cfgOfKittenHdr_pDelayed hk).trans
    (congrArg FullHdr.delayed hk.ptrs_eq).symm
  have hr : c.pRedRefs = hd0.red_refs := (cfgOfKittenHdr_pRedRefs hk).trans
    (congrArg FullHdr.red_refs hk.ptrs_eq).symm
  have he : c.pExtendStk = hd0.extend_stk := (cfgOfKittenHdr_pExtendStk hk).trans
    (congrArg FullHdr.extend_stk hk.ptrs_eq).symm
  have hs : c.pScratchBuf = hd0.scratch_buf := (cfgOfKittenHdr_pScratchBuf hk).trans
    (congrArg FullHdr.scratch_buf hk.ptrs_eq).symm
  have hcfg : (toFullHdr c s0).cfg = hd0.cfg := by
    change {
      mv := BitVec.ofNat 64 h.d.mv.toNat, nc := BitVec.ofNat 64 h.d.nc.toNat,
      arena_cap := BitVec.ofNat 64 h.arena_cap.toNat, wcap := BitVec.ofNat 64 h.wcap.toNat,
      values := c.pVals, mark := c.pMark, level := c.pLevel, reason := c.pReason,
      trail := c.pTrail, watch_vec := c.pWvec, arena := c.pArena, watch_stk := c.pWstk,
      delayed := c.pDelayed, tmp_lits := c.pTmp, heap := c.pHeap, pos := c.pPos,
      score := c.pScore, phases := c.pPhases, min_stk := c.pMinStk, min_clr := c.pMinClr,
      min_depth := BitVec.ofNat 64 c.minDepth, trail_pos := c.pTrailPos, q_prev := c.pQPrev,
      q_next := c.pQNext, q_stamp := c.pQStamp, phases_target := c.pPhasesTarget,
      phases_best := c.pPhasesBest, wsort := c.pWsort, shrink_stk := c.pShrinkStk,
      red_refs := c.pRedRefs, glue_used := c.pGlueUsed,
      red_cap := BitVec.ofNat 64 h.red_cap.toNat,
      delayed_cap := BitVec.ofNat 64 h.delayed_cap.toNat,
      max_vars := BitVec.ofNat 64 h.max_vars.toNat, bva_cap := BitVec.ofNat 64 h.bva_cap.toNat,
      flags := c.pFlags, lit_mark := c.pLitMark, repr := c.pRepr, sim_sig := c.pSimSig,
      frame_trail := c.pFrameTrail, frame_dec := c.pFrameDec, work_stk1 := c.pWorkStk1,
      work_stk2 := c.pWorkStk2, tarjan_mark := c.pTarjanMark, tarjan_reach := c.pTarjanReach,
      walk_vals := c.pWalkVals, walk_best := c.pWalkBest, extend_stk := c.pExtendStk,
      extend_cap := BitVec.ofNat 64 h.extend_cap.toNat, scratch_buf := c.pScratchBuf,
      scratch_cap := BitVec.ofNat 64 h.scratch_cap.toNat,
      last_learned := c.pLastLearned } = hd0.cfg
    rw [hw, hd, hr, he, hs]
    simp only [BitVec.ofNat_toNat]
    rfl
  exact (congrArg FullHdr.cfg hk.ptrs_eq).symm.trans hcfg.symm

private theorem withHdr_baseCore_lengthsOk {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV)
    {vals lit_mark mrk : List (BitVec 8)}
    {flags lvl rsns trl trail_pos tmp min_clr frame_trail frame_dec
      wvec repr min_stk arena wstk : List (BitVec 32)}
    {sc0 : FullScratch}
    (hv : vals.length = 2 * h.max_vars.toNat)
    (hlm : lit_mark.length = 2 * h.max_vars.toNat)
    (hmrk : mrk.length = h.max_vars.toNat)
    (hfl : flags.length = h.max_vars.toNat)
    (hlvl : lvl.length = h.max_vars.toNat)
    (hrsn : rsns.length = h.max_vars.toNat)
    (htrl : trl.length = h.max_vars.toNat)
    (htp : trail_pos.length = h.max_vars.toNat)
    (htmp : tmp.length = h.max_vars.toNat)
    (hmc : min_clr.length = h.max_vars.toNat)
    (hft : frame_trail.length = h.max_vars.toNat + 1)
    (hfd : frame_dec.length = h.max_vars.toNat + 1)
    (hwv : wvec.length = 4 * h.max_vars.toNat)
    (hrp : repr.length = 2 * h.max_vars.toNat)
    (hms : min_stk.length = 2 * (cfgOfKittenHdr h hp avail maxV hk).minDepth)
    (har : arena.length = h.arena_cap.toNat)
    (hws : wstk.length = h.wcap.toNat) :
    ((FullState.mk (mkBaseCore vals lit_mark mrk flags lvl rsns trl trail_pos tmp min_clr
      frame_trail frame_dec wvec repr min_stk arena wstk) sc0).withHdr h).core.LengthsOk
      (cfgOfKittenHdr h hp avail maxV hk) := by
  let c0 := mkBaseCore vals lit_mark mrk flags lvl rsns trl trail_pos tmp min_clr
    frame_trail frame_dec wvec repr min_stk arena wstk
  let s := (FullState.mk c0 sc0).withHdr h
  have hcv : s.core.cur_vars ≤ h.max_vars.toNat := by
    rw [withHdr_core_cur_vars]
    change (if 0#64 = h.cur_vars then 0 else h.cur_vars.toNat) ≤ h.max_vars.toNat
    split
    · exact Nat.zero_le _
    · exact hk.cur_vars_le
  have harl : s.core.arena_len ≤ h.arena_cap.toNat := by
    rw [withHdr_core_arena_len]
    change (if 0#64 = h.arena_len then 0 else h.arena_len.toNat) ≤ h.arena_cap.toNat
    split
    · exact Nat.zero_le _
    · exact hk.arena_len_le
  have hwl : s.core.wlen ≤ h.wcap.toNat := by
    rw [withHdr_core_wlen]
    change (if 0#64 = h.wlen then 0 else h.wlen.toNat) ≤ h.wcap.toNat
    split
    · exact Nat.zero_le _
    · exact hk.wlen_le
  have hte : s.core.trail_end ≤ s.core.cur_vars := by
    rw [withHdr_core_trail_end, withHdr_core_cur_vars]
    change (if 0#64 = h.trail_end then 0 else h.trail_end.toNat) ≤
      (if 0#64 = h.cur_vars then 0 else h.cur_vars.toNat)
    split
    · exact Nat.zero_le _
    · next hnt =>
      split
      · next hhc =>
        have hcz : h.cur_vars.toNat = 0 := by rw [← hhc]; rfl
        have htz : h.trail_end.toNat = 0 := by have := hk.trail_end_le; omega
        exact absurd (BitVec.eq_of_toNat_eq (by exact htz.symm)) hnt
      · exact hk.trail_end_le
  have hpr : s.core.propagated ≤ s.core.trail_end := by
    rw [withHdr_core_propagated, withHdr_core_trail_end]
    change (if 0#64 = h.propagated then 0 else h.propagated.toNat) ≤
      (if 0#64 = h.trail_end then 0 else h.trail_end.toNat)
    split
    · exact Nat.zero_le _
    · next hnp =>
      split
      · next hht =>
        have htz : h.trail_end.toNat = 0 := by rw [← hht]; rfl
        have hpz : h.propagated.toNat = 0 := by have := hk.propagated_le; omega
        exact absurd (BitVec.eq_of_toNat_eq (by exact hpz.symm)) hnp
      · exact hk.propagated_le
  have htl : s.core.tmp_len ≤ h.max_vars.toNat := by
    rw [withHdr_core_tmp_len]
    change (if 0#64 = h.tmp_len then 0 else h.tmp_len.toNat) ≤ h.max_vars.toNat
    split
    · exact Nat.zero_le _
    · exact hk.tmp_len_le
  have hmcl : s.core.min_clr_len ≤ h.max_vars.toNat := by
    rw [withHdr_core_min_clr_len]
    change (if 0#64 = h.min_clr_len then 0 else h.min_clr_len.toNat) ≤ h.max_vars.toNat
    split
    · exact Nat.zero_le _
    · exact hk.min_clr_len_le
  exact ⟨hv, hlm, hmrk, hfl, hlvl, hrsn, htrl, htp, htmp, hmc, hft, hfd, hwv, hrp, hms,
    har, hws, Nat.zero_le _, hcv, harl, hwl, hte, hpr, htl, hmcl⟩

/-! ## 4. Workspace Region Peeling (`kittenWorkMem` <-> `FullArrs`) -/

private theorem bv64_add_nat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem peel_i8_acc {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ Q ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl)
    (hn : n = n1 + n2 := by omega) (hk : k ≤ n1 := by omega)
    (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      ((A ⋆ array (t := i8) a xs) ⋆
        (Q ⋆ region (a + BitVec.ofNat 64 k) (n1 - k)) ⋆ region b n2) m := by
  obtain ⟨xs, hx, hm'⟩ := Proof.Internal.peel_step_i8 k n1 n2 n hm hb hn hk hle
  exact ⟨xs, hx, sep_cast hm' (by ac_rfl)⟩

private theorem peel_i32_acc {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ Q ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl)
    (hn : n = n1 + n2 := by omega) (hk : 4 * k ≤ n1 := by omega)
    (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      ((A ⋆ array (t := i32) a xs) ⋆
        (Q ⋆ region (a + BitVec.ofNat 64 (4 * k)) (n1 - 4 * k)) ⋆ region b n2) m := by
  obtain ⟨xs, hx, hm'⟩ := Proof.Internal.peel_step_i32 k n1 n2 n hm hb hn hk hle
  exact ⟨xs, hx, sep_cast hm' (by ac_rfl)⟩

private theorem zip_2_emp8_l {B1 B2 B3 B4 B5 B6 B7 B8 : Mem 64 → Prop} {m : Mem 64}
    (h : ((((((((emp ⋆ B1) ⋆ B2) ⋆ B3) ⋆ B4) ⋆ B5) ⋆ B6) ⋆ B7) ⋆ B8) m) :
    ((B1 ⋆ B3 ⋆ B4) ⋆ (B2 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8)) m := by
  simp only [emp_sep] at h; exact sep_cast h (by ac_rfl)

private theorem zip_2_emp8_r {C1 C2 C3 C4 C5 C6 C7 C8 : Mem 64 → Prop} {m : Mem 64}
    (h : ((((((((emp ⋆ C1) ⋆ C2) ⋆ C3) ⋆ C4) ⋆ C5) ⋆ C6) ⋆ C7) ⋆ C8) m) :
    (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8) m := by
  simp only [emp_sep] at h; exact sep_cast h (by ac_rfl)

private theorem zip_emp5_l {A1 A2 A3 A4 A5 : Mem 64 → Prop} {m : Mem 64}
    (h : (((((emp ⋆ A1) ⋆ A2) ⋆ A3) ⋆ A4) ⋆ A5) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) m := by
  simp only [emp_sep] at h; exact sep_cast h (by ac_rfl)

private theorem peel_bytes_blk (c : FullCfg) {m : Mem 64}
    (hm : region c.pVals (3 * Proof.Spec.valsBytes c.max_vars +
      5 * Proof.Spec.markBytes c.max_vars) m) :
    ∃ (vals wvals lmark mrk ph pht phb wkb : List (BitVec 8)),
      vals.length = 2 * c.max_vars ∧ wvals.length = 2 * c.max_vars ∧
      lmark.length = 2 * c.max_vars ∧ mrk.length = c.max_vars ∧
      ph.length = c.max_vars ∧ pht.length = c.max_vars ∧
      phb.length = c.max_vars ∧ wkb.length = c.max_vars ∧
      ((array (t := i8) c.pVals vals ⋆ array (t := i8) c.pLitMark lmark ⋆
        array (t := i8) c.pMark mrk) ⋆
       (array (t := i8) c.pWalkVals wvals ⋆ array (t := i8) c.pPhases ph ⋆
        array (t := i8) c.pPhasesTarget pht ⋆ array (t := i8) c.pPhasesBest phb ⋆
        array (t := i8) c.pWalkBest wkb) ⋆
       c.padBytes) m := by
  have hfit :
      3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars ≤ 2 ^ 64 := by
    have := c.hsize; have := c.havail_fit; unfold Proof.Spec.fullFixedBytes at *; omega
  have hvge : 2 * c.max_vars ≤ Proof.Spec.valsBytes c.max_vars := Proof.Spec.valsBytes_ge _
  have hmge : c.max_vars ≤ Proof.Spec.markBytes c.max_vars := Proof.Spec.markBytes_ge _
  have hm0 : (emp ⋆ emp ⋆ region c.pVals (3 * Proof.Spec.valsBytes c.max_vars +
      5 * Proof.Spec.markBytes c.max_vars)) m := sep_cast hm (by simp only [emp_sep])
  obtain ⟨vals, h1, hm1⟩ := peel_i8_acc (2 * c.max_vars) (Proof.Spec.valsBytes c.max_vars)
    (2 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars)
    (3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) hm0
    (hb := rfl) (hn := by omega) (hk := hvge) (hle := by omega)
  obtain ⟨wvals, h2, hm2⟩ := peel_i8_acc (2 * c.max_vars) (Proof.Spec.valsBytes c.max_vars)
    (Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars)
    (2 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) hm1
    (hb := rfl) (hn := by omega) (hk := hvge) (hle := by omega)
  obtain ⟨lmark, h3, hm3⟩ := peel_i8_acc (2 * c.max_vars) (Proof.Spec.valsBytes c.max_vars)
    (5 * Proof.Spec.markBytes c.max_vars)
    (Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) hm2
    (hb := rfl) (hn := by omega) (hk := hvge) (hle := by omega)
  obtain ⟨mrk, h4, hm4⟩ := peel_i8_acc c.max_vars (Proof.Spec.markBytes c.max_vars)
    (4 * Proof.Spec.markBytes c.max_vars) (5 * Proof.Spec.markBytes c.max_vars) hm3
    (hb := rfl) (hn := by omega) (hk := hmge) (hle := by omega)
  obtain ⟨ph, h5, hm5⟩ := peel_i8_acc c.max_vars (Proof.Spec.markBytes c.max_vars)
    (3 * Proof.Spec.markBytes c.max_vars) (4 * Proof.Spec.markBytes c.max_vars) hm4
    (hb := rfl) (hn := by omega) (hk := hmge) (hle := by omega)
  obtain ⟨pht, h6, hm6⟩ := peel_i8_acc c.max_vars (Proof.Spec.markBytes c.max_vars)
    (2 * Proof.Spec.markBytes c.max_vars) (3 * Proof.Spec.markBytes c.max_vars) hm5
    (hb := rfl) (hn := by omega) (hk := hmge) (hle := by omega)
  obtain ⟨phb, h7, hm7⟩ := peel_i8_acc c.max_vars (Proof.Spec.markBytes c.max_vars)
    (Proof.Spec.markBytes c.max_vars) (2 * Proof.Spec.markBytes c.max_vars) hm6
    (hb := rfl) (hn := by omega) (hk := hmge) (hle := by omega)
  obtain ⟨wkb, h8, hm8⟩ := peel_i8_acc c.max_vars (Proof.Spec.markBytes c.max_vars)
    0 (Proof.Spec.markBytes c.max_vars) hm7
    (hb := rfl) (hn := by omega) (hk := hmge) (hle := by omega)
  rw [region_zero] at hm8
  have hsplit : ∀ {A Y : Mem 64 → Prop} {x : Mem 64},
      ((A ⋆ Y) ⋆ emp) x → (A ⋆ Y) x := fun hx => sep_cast hx (by rw [sep_emp])
  have hm8' := hsplit hm8
  unfold FullCfg.padBytes
  have hm9 := sep_mono2 (fun _ hx => zip_2_emp8_l hx) (fun _ hx => zip_2_emp8_r hx) m hm8'
  have hre : ∀ {A B C : Mem 64 → Prop} {x : Mem 64}, ((A ⋆ B) ⋆ C) x → (A ⋆ B ⋆ C) x :=
    fun hx => sep_cast hx (by ac_rfl)
  exact ⟨vals, wvals, lmark, mrk, ph, pht, phb, wkb, h1, h2, h3, h4, h5, h6, h7, h8, hre hm9⟩

private theorem peel_u32_5_blk {p0 p1 p2 p3 p4 b : BitVec 64}
    (k0 k1 k2 k3 k4 ub : Nat)
    (hk0 : 4 * k0 ≤ ub) (hk1 : 4 * k1 ≤ ub) (hk2 : 4 * k2 ≤ ub)
    (hk3 : 4 * k3 ≤ ub) (hk4 : 4 * k4 ≤ ub) (hle : 5 * ub ≤ 2 ^ 64)
    (hp1 : p0 + BitVec.ofNat 64 ub = p1) (hp2 : p1 + BitVec.ofNat 64 ub = p2)
    (hp3 : p2 + BitVec.ofNat 64 ub = p3) (hp4 : p3 + BitVec.ofNat 64 ub = p4)
    (hb : p4 + BitVec.ofNat 64 ub = b) {m : Mem 64} (hm : region p0 (5 * ub) m) :
    ∃ x0 x1 x2 x3 x4 : List (BitVec 32),
      x0.length = k0 ∧ x1.length = k1 ∧ x2.length = k2 ∧ x3.length = k3 ∧ x4.length = k4 ∧
      ((array (t := i32) p0 x0 ⋆ array (t := i32) p1 x1 ⋆ array (t := i32) p2 x2 ⋆
        array (t := i32) p3 x3 ⋆ array (t := i32) p4 x4) ⋆
        (region (p0 + BitVec.ofNat 64 (4 * k0)) (ub - 4 * k0) ⋆
         region (p1 + BitVec.ofNat 64 (4 * k1)) (ub - 4 * k1) ⋆
         region (p2 + BitVec.ofNat 64 (4 * k2)) (ub - 4 * k2) ⋆
         region (p3 + BitVec.ofNat 64 (4 * k3)) (ub - 4 * k3) ⋆
         region (p4 + BitVec.ofNat 64 (4 * k4)) (ub - 4 * k4))) m := by
  have hm0 : (emp ⋆ emp ⋆ region p0 (5 * ub)) m := sep_cast hm (by simp only [emp_sep])
  obtain ⟨x0, l0, hm1⟩ := peel_i32_acc k0 ub (4 * ub) (5 * ub) hm0
    (hb := hp1) (hn := by omega) (hk := hk0) (hle := by omega)
  obtain ⟨x1, l1, hm2⟩ := peel_i32_acc k1 ub (3 * ub) (4 * ub) hm1
    (hb := hp2) (hn := by omega) (hk := hk1) (hle := by omega)
  obtain ⟨x2, l2, hm3⟩ := peel_i32_acc k2 ub (2 * ub) (3 * ub) hm2
    (hb := hp3) (hn := by omega) (hk := hk2) (hle := by omega)
  obtain ⟨x3, l3, hm4⟩ := peel_i32_acc k3 ub ub (2 * ub) hm3
    (hb := hp4) (hn := by omega) (hk := hk3) (hle := by omega)
  obtain ⟨x4, l4, hm5⟩ := peel_i32_acc k4 ub 0 ub hm4
    (hb := hb) (hn := by omega) (hk := hk4) (hle := by omega)
  rw [region_zero] at hm5
  have hsplit : ∀ {X Y : Mem 64 → Prop} {x : Mem 64},
      ((X ⋆ Y) ⋆ emp) x → (X ⋆ Y) x := fun hx => sep_cast hx (by rw [sep_emp])
  exact ⟨x0, x1, x2, x3, x4, l0, l1, l2, l3, l4,
    sep_mono2 (fun _ hx => zip_emp5_l hx) (fun _ hx => zip_emp5_l hx) m (hsplit hm5)⟩

private theorem cfg_pRepr_step (c : FullCfg) :
    c.pWvec + BitVec.ofNat 64 (4 * (4 * c.max_vars)) = c.pRepr := by
  unfold FullCfg.pRepr; congr 2; omega

private theorem cfg_pWsort_step (c : FullCfg) :
    c.pRepr + BitVec.ofNat 64 (4 * (2 * c.max_vars)) = c.pWsort := by
  unfold FullCfg.pWsort; congr 2; omega

private theorem cfg_pWorkStk1_step (c : FullCfg) :
    c.pWsort + BitVec.ofNat 64 (4 * (2 * c.max_vars)) = c.pWorkStk1 := by
  unfold FullCfg.pWorkStk1; congr 2; omega

private theorem cfg_pWorkStk2_step (c : FullCfg) :
    c.pWorkStk1 + BitVec.ofNat 64 (4 * (2 * c.max_vars)) = c.pWorkStk2 := by
  unfold FullCfg.pWorkStk2; congr 2; omega

private theorem cfg_pTarjanMark_step (c : FullCfg) :
    c.pWorkStk2 + BitVec.ofNat 64 (4 * (2 * c.max_vars)) = c.pTarjanMark := by
  unfold FullCfg.pTarjanMark; congr 2; omega

private theorem cfg_pTarjanReach_step (c : FullCfg) :
    c.pTarjanMark + BitVec.ofNat 64 (4 * (2 * c.max_vars)) = c.pTarjanReach := by
  unfold FullCfg.pTarjanReach; congr 2; omega

private theorem cfg_pScore_step (c : FullCfg) :
    c.pTarjanReach + BitVec.ofNat 64 (4 * (2 * c.max_vars)) = c.pScore := by
  unfold FullCfg.pScore; congr 2; omega

private theorem cfg_pSimSig_step (c : FullCfg) :
    c.pScore + BitVec.ofNat 64 (8 * c.max_vars) = c.pSimSig := rfl

private theorem cfg_pMinStk_step (c : FullCfg) :
    c.pSimSig + BitVec.ofNat 64 (8 * c.max_vars) = c.pMinStk := rfl

private theorem peel_wks_blk (c : FullCfg) {m : Mem 64}
    (hm : region c.pWvec (80 * c.max_vars + 8 * c.minDepth) m) :
    ∃ (wvec repr wsort ws1 ws2 tmk trc min_stk : List (BitVec 32))
      (score sig : List (BitVec 64)),
      wvec.length = 4 * c.max_vars ∧ repr.length = 2 * c.max_vars ∧
      wsort.length = 2 * c.max_vars ∧ ws1.length = 2 * c.max_vars ∧
      ws2.length = 2 * c.max_vars ∧ tmk.length = 2 * c.max_vars ∧
      trc.length = 2 * c.max_vars ∧ score.length = c.max_vars ∧
      sig.length = c.max_vars ∧ min_stk.length = 2 * c.minDepth ∧
      ((array (t := i32) c.pWvec wvec ⋆ array (t := i32) c.pRepr repr ⋆
        array (t := i32) c.pMinStk min_stk) ⋆
       (array (t := i32) c.pWsort wsort ⋆ array (t := i32) c.pWorkStk1 ws1 ⋆
        array (t := i32) c.pWorkStk2 ws2 ⋆ array (t := i32) c.pTarjanMark tmk ⋆
        array (t := i32) c.pTarjanReach trc) ⋆
       (array64 c.pScore score ⋆ array64 c.pSimSig sig)) m := by
  have hfit : 80 * c.max_vars + 8 * c.minDepth ≤ 2 ^ 64 := by
    have := c.hsize; have := c.havail_fit
    unfold Proof.Spec.fullFixedBytes FullCfg.minDepth at *; omega
  have hm0 : (emp ⋆ region c.pWvec (80 * c.max_vars + 8 * c.minDepth)) m :=
    sep_cast hm (by simp only [emp_sep])
  obtain ⟨wv, hwv, hm1⟩ := Proof.Internal.peel_step_exact_i32 (4 * c.max_vars)
    (64 * c.max_vars + 8 * c.minDepth) (80 * c.max_vars + 8 * c.minDepth) hm0
    (hb := cfg_pRepr_step c) (hn := by omega) (hle := by omega)
  obtain ⟨rp, hrp, hm2⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.max_vars)
    (56 * c.max_vars + 8 * c.minDepth) (64 * c.max_vars + 8 * c.minDepth) hm1
    (hb := cfg_pWsort_step c) (hn := by omega) (hle := by omega)
  obtain ⟨ws, hws, hm3⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.max_vars)
    (48 * c.max_vars + 8 * c.minDepth) (56 * c.max_vars + 8 * c.minDepth) hm2
    (hb := cfg_pWorkStk1_step c) (hn := by omega) (hle := by omega)
  obtain ⟨s1, hs1, hm4⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.max_vars)
    (40 * c.max_vars + 8 * c.minDepth) (48 * c.max_vars + 8 * c.minDepth) hm3
    (hb := cfg_pWorkStk2_step c) (hn := by omega) (hle := by omega)
  obtain ⟨s2, hs2, hm5⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.max_vars)
    (32 * c.max_vars + 8 * c.minDepth) (40 * c.max_vars + 8 * c.minDepth) hm4
    (hb := cfg_pTarjanMark_step c) (hn := by omega) (hle := by omega)
  obtain ⟨tk, htk, hm6⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.max_vars)
    (24 * c.max_vars + 8 * c.minDepth) (32 * c.max_vars + 8 * c.minDepth) hm5
    (hb := cfg_pTarjanReach_step c) (hn := by omega) (hle := by omega)
  obtain ⟨tr, htr, hm7⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.max_vars)
    (16 * c.max_vars + 8 * c.minDepth) (24 * c.max_vars + 8 * c.minDepth) hm6
    (hb := cfg_pScore_step c) (hn := by omega) (hle := by omega)
  obtain ⟨sc, hsc, hm8⟩ := Proof.Internal.peel_step_exact_i64 c.max_vars
    (8 * c.max_vars + 8 * c.minDepth) (16 * c.max_vars + 8 * c.minDepth) hm7
    (hb := cfg_pSimSig_step c) (hn := by omega) (hle := by omega)
  obtain ⟨sg, hsg, hm9⟩ := Proof.Internal.peel_step_exact_i64 c.max_vars (8 * c.minDepth)
    (8 * c.max_vars + 8 * c.minDepth) hm8 (hb := cfg_pMinStk_step c) (hn := by omega)
    (hle := by omega)
  obtain ⟨ms, hms, hm10⟩ := Proof.Internal.peel_step_exact_i32 (2 * c.minDepth) 0
    (8 * c.minDepth) hm9 (hb := rfl) (hn := by omega) (hle := by omega)
  rw [region_zero] at hm10
  have hre : ∀ {W R S1 S2 S3 T1 T2 C G M : Mem 64 → Prop} {x : Mem 64},
      ((((((((((emp ⋆ W) ⋆ R) ⋆ S1) ⋆ S2) ⋆ S3) ⋆ T1) ⋆ T2) ⋆ C) ⋆ G) ⋆ M ⋆ emp) x →
      ((W ⋆ R ⋆ M) ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ T1 ⋆ T2) ⋆ (C ⋆ G)) x := by
    intro W R S1 S2 S3 T1 T2 C G M x hx
    simp only [emp_sep, sep_emp] at hx
    exact sep_cast hx (by ac_rfl)
  exact ⟨wv, rp, ws, s1, s2, tk, tr, ms, sc, sg, hwv, hrp, hws, hs1, hs2, htk, htr, hsc, hsg, hms,
    hre hm10⟩

private theorem cfg_pArena_step (c : FullCfg) :
    c.pLastLearned + BitVec.ofNat 64 (4 * 16) = c.pArena := by
  unfold FullCfg.pArena; rfl

private theorem cfg_pWstk_step (c : FullCfg) :
    c.pArena + BitVec.ofNat 64 (4 * c.arena_cap) = c.pWstk := rfl

private theorem cfg_pDelayed_step (c : FullCfg) :
    c.pWstk + BitVec.ofNat 64 (4 * c.wcap) = c.pDelayed := rfl

private theorem cfg_pRedRefs_step (c : FullCfg) :
    c.pDelayed + BitVec.ofNat 64 (4 * (3 * c.delayed_cap)) = c.pRedRefs := by
  unfold FullCfg.pRedRefs; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega

private theorem cfg_pExtendStk_step (c : FullCfg) :
    c.pRedRefs + BitVec.ofNat 64 (4 * c.red_cap) = c.pExtendStk := rfl

private theorem peel_mid_blk (c : FullCfg) {m : Mem 64}
    (hm : region c.pLastLearned (64 + 4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap +
      4 * c.red_cap + 4 * c.extend_cap) m) :
    ∃ ll ar ws dl rr ex : List (BitVec 32),
      ll.length = 16 ∧ ar.length = c.arena_cap ∧ ws.length = c.wcap ∧
      dl.length = 3 * c.delayed_cap ∧ rr.length = c.red_cap ∧ ex.length = c.extend_cap ∧
      ((array (t := i32) c.pArena ar ⋆ array (t := i32) c.pWstk ws) ⋆
       array (t := i32) c.pLastLearned ll ⋆
       (array (t := i32) c.pDelayed dl ⋆ array (t := i32) c.pRedRefs rr ⋆
        array (t := i32) c.pExtendStk ex)) m := by
  have hfit : 64 + 4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap +
      4 * c.extend_cap ≤ 2 ^ 64 := by
    have := c.hsize; have := c.havail_fit; unfold Proof.Spec.fullFixedBytes at *; omega
  have hm0 : (emp ⋆ region c.pLastLearned (64 + 4 * c.arena_cap + 4 * c.wcap +
      12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap)) m :=
    sep_cast hm (by simp only [emp_sep])
  obtain ⟨ll, hll, hm1⟩ := Proof.Internal.peel_step_exact_i32 16
    (4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap)
    (64 + 4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap)
    hm0 (hb := cfg_pArena_step c) (hn := by omega) (hle := by omega)
  obtain ⟨ar, har, hm2⟩ := Proof.Internal.peel_step_exact_i32 c.arena_cap
    (4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap)
    (4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) hm1
    (hb := cfg_pWstk_step c) (hn := by omega) (hle := by omega)
  obtain ⟨ws, hws, hm3⟩ := Proof.Internal.peel_step_exact_i32 c.wcap
    (12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap)
    (4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) hm2
    (hb := cfg_pDelayed_step c) (hn := by omega) (hle := by omega)
  obtain ⟨dl, hdl, hm4⟩ := Proof.Internal.peel_step_exact_i32 (3 * c.delayed_cap)
    (4 * c.red_cap + 4 * c.extend_cap) (12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) hm3
    (hb := cfg_pRedRefs_step c) (hn := by omega) (hle := by omega)
  obtain ⟨rr, hrr, hm5⟩ := Proof.Internal.peel_step_exact_i32 c.red_cap (4 * c.extend_cap)
    (4 * c.red_cap + 4 * c.extend_cap) hm4 (hb := cfg_pExtendStk_step c) (hn := by omega)
    (hle := by omega)
  obtain ⟨ex, hex, hm6⟩ := Proof.Internal.peel_step_exact_i32 c.extend_cap 0 (4 * c.extend_cap) hm5
    (hb := rfl) (hn := by omega) (hle := by omega)
  rw [region_zero] at hm6
  have hre : ∀ {L A W D R E : Mem 64 → Prop} {x : Mem 64},
      ((((((emp ⋆ L) ⋆ A) ⋆ W) ⋆ D) ⋆ R) ⋆ E ⋆ emp) x → ((A ⋆ W) ⋆ L ⋆ (D ⋆ R ⋆ E)) x := by
    intro L A W D R E x hx
    simp only [emp_sep, sep_emp] at hx
    exact sep_cast hx (by ac_rfl)
  exact ⟨ll, ar, ws, dl, rr, ex, hll, har, hws, hdl, hrr, hex, hre hm6⟩

private theorem bv64_toNat_add (a : BitVec 64) {k : Nat} (hk : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem cfg_pFlags (c : FullCfg) :
    c.pVals + BitVec.ofNat 64
      (3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) = c.pFlags := by
  unfold FullCfg.pFlags FullCfg.pWalkBest FullCfg.pPhasesBest FullCfg.pPhasesTarget
    FullCfg.pPhases FullCfg.pMark FullCfg.pLitMark FullCfg.pWalkVals
  simp only [bv64_add_nat]
  congr 2; omega

private theorem cfg_pTmp (c : FullCfg) :
    c.pFlags + BitVec.ofNat 64 (5 * Proof.Spec.u32FullBytes c.max_vars) = c.pTmp := by
  unfold FullCfg.pTmp FullCfg.pTrailPos FullCfg.pTrail FullCfg.pReason FullCfg.pLevel
  simp only [bv64_add_nat]
  congr 2; omega

private theorem cfg_pQPrev (c : FullCfg) :
    c.pTmp + BitVec.ofNat 64 (5 * Proof.Spec.u32FullBytes c.max_vars) = c.pQPrev := by
  unfold FullCfg.pQPrev FullCfg.pShrinkStk FullCfg.pMinClr FullCfg.pPos FullCfg.pHeap
  simp only [bv64_add_nat]
  congr 2; omega

private theorem cfg_pWvec (c : FullCfg) :
    c.pQPrev + BitVec.ofNat 64 (5 * Proof.Spec.u32FullBytes c.max_vars) = c.pWvec := by
  unfold FullCfg.pWvec FullCfg.pFrameDec FullCfg.pFrameTrail FullCfg.pQStamp FullCfg.pQNext
  simp only [bv64_add_nat]
  congr 2; omega

private theorem cfg_pWvec_from_hdr (c : FullCfg) :
    c.pWvec = c.hdr + BitVec.ofNat 64 (1152 + 3 * Proof.Spec.valsBytes c.max_vars +
      5 * Proof.Spec.markBytes c.max_vars + 15 * Proof.Spec.u32FullBytes c.max_vars) := by
  rw [← cfg_pWvec c, ← cfg_pQPrev c, ← cfg_pTmp c, ← cfg_pFlags c]
  unfold FullCfg.pVals
  simp only [bv64_add_nat]
  apply congrArg (c.hdr + BitVec.ofNat 64 ·)
  omega

private theorem cfg_pGlueUsed (c : FullCfg) :
    c.pGlueUsed = c.hdr + BitVec.ofNat 64 (Proof.Spec.fullFixedBytes c.max_vars - 320) := by
  unfold FullCfg.pGlueUsed FullCfg.pMinStk FullCfg.pSimSig FullCfg.pScore FullCfg.pTarjanReach
    FullCfg.pTarjanMark FullCfg.pWorkStk2 FullCfg.pWorkStk1 FullCfg.pWsort FullCfg.pRepr
  rw [cfg_pWvec_from_hdr c]
  simp only [bv64_add_nat]
  apply congrArg (c.hdr + BitVec.ofNat 64 ·)
  unfold Proof.Spec.fullFixedBytes FullCfg.minDepth
  omega

private theorem cfg_pGlueUsed_sub_pVals (c : FullCfg) :
    c.pGlueUsed.toNat - c.pVals.toNat =
      (3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) +
      (5 * Proof.Spec.u32FullBytes c.max_vars +
        (5 * Proof.Spec.u32FullBytes c.max_vars +
          (5 * Proof.Spec.u32FullBytes c.max_vars + (80 * c.max_vars + 8 * c.minDepth)))) := by
  have hf := c.havail_fit; have hs := c.hsize
  have hv : c.pVals.toNat = c.hdr.toNat + 1152 := by
    unfold FullCfg.pVals
    exact bv64_toNat_add c.hdr (by unfold Proof.Spec.fullFixedBytes at *; omega)
  have hg : c.pGlueUsed.toNat = c.hdr.toNat + (Proof.Spec.fullFixedBytes c.max_vars - 320) := by
    rw [cfg_pGlueUsed]
    exact bv64_toNat_add c.hdr (by unfold Proof.Spec.fullFixedBytes at *; omega)
  unfold Proof.Spec.fullFixedBytes FullCfg.minDepth at *
  omega

private theorem split_preGlue {c : FullCfg} {m : Mem 64}
    (hm : region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) m) :
    (region c.pVals (3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) ⋆
     (region c.pFlags (5 * Proof.Spec.u32FullBytes c.max_vars) ⋆
      (region c.pTmp (5 * Proof.Spec.u32FullBytes c.max_vars) ⋆
       (region c.pQPrev (5 * Proof.Spec.u32FullBytes c.max_vars) ⋆
        region c.pWvec (80 * c.max_vars + 8 * c.minDepth))))) m := by
  have hfit : c.pGlueUsed.toNat - c.pVals.toNat ≤ 2 ^ 64 := by omega
  have hfit' : (3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) +
      (5 * Proof.Spec.u32FullBytes c.max_vars +
        (5 * Proof.Spec.u32FullBytes c.max_vars +
          (5 * Proof.Spec.u32FullBytes c.max_vars +
            (80 * c.max_vars + 8 * c.minDepth)))) ≤ 2 ^ 64 :=
    cfg_pGlueUsed_sub_pVals c ▸ hfit
  have h0 : region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) =
      region c.pVals (3 * Proof.Spec.valsBytes c.max_vars + 5 * Proof.Spec.markBytes c.max_vars) ⋆
      region c.pFlags (5 * Proof.Spec.u32FullBytes c.max_vars +
        (5 * Proof.Spec.u32FullBytes c.max_vars +
          (5 * Proof.Spec.u32FullBytes c.max_vars + (80 * c.max_vars + 8 * c.minDepth)))) := by
    rw [cfg_pGlueUsed_sub_pVals]
    rw [region_split hfit', cfg_pFlags]
  have h1 : region c.pFlags (5 * Proof.Spec.u32FullBytes c.max_vars +
        (5 * Proof.Spec.u32FullBytes c.max_vars +
          (5 * Proof.Spec.u32FullBytes c.max_vars + (80 * c.max_vars + 8 * c.minDepth)))) =
      region c.pFlags (5 * Proof.Spec.u32FullBytes c.max_vars) ⋆
      region c.pTmp (5 * Proof.Spec.u32FullBytes c.max_vars +
        (5 * Proof.Spec.u32FullBytes c.max_vars + (80 * c.max_vars + 8 * c.minDepth))) := by
    rw [region_split (by omega), cfg_pTmp]
  have h2 : region c.pTmp (5 * Proof.Spec.u32FullBytes c.max_vars +
        (5 * Proof.Spec.u32FullBytes c.max_vars + (80 * c.max_vars + 8 * c.minDepth))) =
      region c.pTmp (5 * Proof.Spec.u32FullBytes c.max_vars) ⋆
      region c.pQPrev (5 * Proof.Spec.u32FullBytes c.max_vars +
        (80 * c.max_vars + 8 * c.minDepth)) := by
    rw [region_split (by omega), cfg_pQPrev]
  have h3 : region c.pQPrev (5 * Proof.Spec.u32FullBytes c.max_vars +
        (80 * c.max_vars + 8 * c.minDepth)) =
      region c.pQPrev (5 * Proof.Spec.u32FullBytes c.max_vars) ⋆
      region c.pWvec (80 * c.max_vars + 8 * c.minDepth) := by
    rw [region_split (by omega), cfg_pWvec]
  rw [h0, h1, h2, h3] at hm
  exact hm

private theorem cfg_mid_size (c : FullCfg) :
    c.pScratchBuf.toNat - c.pLastLearned.toNat =
      64 + 4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap +
        4 * c.red_cap + 4 * c.extend_cap := by
  have hf := c.havail_fit; have hs := c.hsize
  have hfb_lt : 320 ≤ Proof.Spec.fullFixedBytes c.max_vars := by
    unfold Proof.Spec.fullFixedBytes; omega
  have hll : c.pLastLearned.toNat =
      c.hdr.toNat + (Proof.Spec.fullFixedBytes c.max_vars - 64) := by
    unfold FullCfg.pLastLearned
    rw [cfg_pGlueUsed, bv64_add_nat]
    rw [bv64_toNat_add c.hdr (by omega)]
    omega
  have hsb : c.pScratchBuf.toNat =
      c.hdr.toNat + (Proof.Spec.fullFixedBytes c.max_vars + 4 * c.arena_cap + 4 * c.wcap +
        12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) := by
    unfold FullCfg.pScratchBuf FullCfg.pExtendStk FullCfg.pRedRefs FullCfg.pDelayed FullCfg.pWstk
      FullCfg.pArena FullCfg.pLastLearned
    rw [cfg_pGlueUsed]
    simp only [bv64_add_nat]
    rw [bv64_toNat_add c.hdr (by omega)]
    omega
  omega

private theorem cfg_workMem_eq {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) (gu scr : List (BitVec 32)) :
    let c := cfgOfKittenHdr h hp avail maxV hk
    kittenWorkMem h hp avail gu scr =
      (region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) ⋆ array (t := i32) c.pGlueUsed gu ⋆
       region c.pLastLearned (c.pScratchBuf.toNat - c.pLastLearned.toNat) ⋆
       array (t := i32) c.pScratchBuf scr ⋆ region c.pSlack c.slack) := by
  intro c
  have hbd := Proofs.Kitten.kittenHdrOk_bounds hk
  have hp_fit := hk.hp_fit
  have hpre_eq : hp + 1152#64 = c.pVals := rfl
  have hg_eq : h.glue_used = c.pGlueUsed := (cfgOfKittenHdr_pGlueUsed hk).symm
  have hll_eq : h.glue_used + 256#64 = c.pLastLearned := by rw [hg_eq]; rfl
  have hsb_eq : h.scratch_buf = c.pScratchBuf := (cfgOfKittenHdr_pScratchBuf hk).symm
  have hsl_eq : h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat) = c.pSlack := by
    rw [hsb_eq]; rfl
  have hpre_sz : h.glue_used.toNat - (hp.toNat + 1152) = c.pGlueUsed.toNat - c.pVals.toNat := by
    rw [hg_eq]
    have hcv : c.pVals.toNat = hp.toNat + 1152 := by
      have hav := hk.avail_ge
      exact bv64_toNat_add hp (by change hp.toNat + 1152 < 2 ^ 64; omega)
    rw [hcv]
  have hmid_sz : h.scratch_buf.toNat - (h.glue_used.toNat + 256) =
      c.pScratchBuf.toNat - c.pLastLearned.toNat := by
    rw [hsb_eq]
    have hcll : c.pLastLearned.toNat = h.glue_used.toNat + 256 := by
      rw [← hll_eq]
      exact bv64_toNat_add h.glue_used (by have := hbd.2.2.2.2.1; have := hbd.2.2.2.2.2.1; omega)
    rw [hcll]
  have hsl_sz : hp.toNat + avail - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat) = c.slack := by
    have hs1 : h.scratch_buf.toNat = hp.toNat + (Proof.Spec.fullFixedBytes c.max_vars +
        4 * c.arena_cap + 4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) := by
      rw [hbd.2.2.1]
      have hsize := hk.hsize
      have hfix : Spec.Internal.fullFixedBytes h.max_vars.toNat =
          Proof.Spec.fullFixedBytes c.max_vars := rfl
      have hfit1 : hp.toNat + (Proof.Spec.fullFixedBytes c.max_vars + 4 * c.arena_cap +
          4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) < 2 ^ 64 := by
        rw [← hfix]; change hp.toNat + (Spec.Internal.fullFixedBytes h.max_vars.toNat +
          4 * h.arena_cap.toNat + 4 * h.wcap.toNat + 12 * h.delayed_cap.toNat +
          4 * h.red_cap.toNat + 4 * h.extend_cap.toNat) < 2 ^ 64
        omega
      exact bv64_toNat_add hp hfit1
    have hle_sub : hp.toNat + (Proof.Spec.fullFixedBytes c.max_vars + 4 * c.arena_cap +
        4 * c.wcap + 12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap) +
        4 * h.scratch_cap.toNat ≤ hp.toNat + avail := by
      rw [← hs1]; exact hbd.2.2.2.2.2.1
    rw [hs1]; unfold FullCfg.slack
    have hav_c : c.avail = avail := rfl
    have hsc_c : c.scratch_cap = h.scratch_cap.toNat := rfl
    rw [hav_c, hsc_c]; omega
  unfold kittenWorkMem
  rw [hpre_eq, hpre_sz, hll_eq, hmid_sz, hg_eq, hsl_eq, hsl_sz, hsb_eq]

private theorem zip_u32_ab {Fl Lv Rs Tr Tp Tm Hp Ps Mc Sh : Mem 64 → Prop} {m : Mem 64}
    (h : ((Fl ⋆ Lv ⋆ Rs ⋆ Tr ⋆ Tp) ⋆ (Tm ⋆ Hp ⋆ Ps ⋆ Mc ⋆ Sh)) m) :
    ((Fl ⋆ Lv ⋆ Rs ⋆ Tr ⋆ Tp ⋆ Tm ⋆ Mc) ⋆ (Hp ⋆ Ps ⋆ Sh)) m :=
  sep_cast h (by ac_rfl)

private theorem zip_u32_c_scr {Hps Q3 Ft Fd W R M : Mem 64 → Prop} {m : Mem 64}
    (h : (Hps ⋆ ((Q3 ⋆ Ft ⋆ Fd) ⋆ (W ⋆ R ⋆ M))) m) :
    ((Ft ⋆ Fd ⋆ W ⋆ R ⋆ M) ⋆ (Hps ⋆ Q3)) m :=
  sep_cast h (by ac_rfl)

private theorem zip_u32_c_scr_full {Hp Ps Sh Qp Qn Qs Ft Fd W R M : Mem 64 → Prop} {m : Mem 64}
    (h : ((Hp ⋆ Ps ⋆ Sh) ⋆ ((Qp ⋆ Qn ⋆ Qs ⋆ Ft ⋆ Fd) ⋆ (W ⋆ R ⋆ M))) m) :
    ((Ft ⋆ Fd ⋆ W ⋆ R ⋆ M) ⋆ (Hp ⋆ Ps ⋆ Sh ⋆ Qp ⋆ Qn ⋆ Qs)) m :=
  sep_mono_r (fun _ hx => sep_cast hx (by simp only [sep_assoc])) (zip_u32_c_scr h)

private theorem zip_meta_dyn {ScSg Gu ArWs Ll DRX Scr : Mem 64 → Prop} {m : Mem 64}
    (h : (ScSg ⋆ Gu ⋆ (ArWs ⋆ Ll ⋆ DRX) ⋆ Scr) m) :
    (ArWs ⋆ (ScSg ⋆ Gu ⋆ Ll) ⋆ (DRX ⋆ Scr)) m :=
  sep_cast h (by ac_rfl)

private theorem zip_all_to_fullArrs {CB SB PB PA1 PA2 PA3 CU1 CU2 SU SW CD SM SD PSk :
    Mem 64 → Prop} {m : Mem 64}
    (h : (((CB ⋆ SB ⋆ PB) ⋆ (CU1 ⋆ (CU2 ⋆ SU) ⋆ SW) ⋆ (PA1 ⋆ PA2 ⋆ PA3)) ⋆
      (CD ⋆ SM ⋆ SD) ⋆ PSk) m) :
    ((CB ⋆ CU1 ⋆ CU2 ⋆ CD) ⋆ (SB ⋆ SU ⋆ SW ⋆ SM ⋆ SD) ⋆ (PB ⋆ PA1 ⋆ PA2 ⋆ PA3 ⋆ PSk)) m := by
  have h1 : (((CB ⋆ CU1 ⋆ CU2) ⋆ (SB ⋆ SU ⋆ SW) ⋆ (PA1 ⋆ PA2 ⋆ PA3 ⋆ PB)) ⋆
      (CD ⋆ SM ⋆ SD) ⋆ PSk) m :=
    sep_mono (fun _ hx => sep_cast hx (by ac_rfl)) h
  exact sep_cast h1 (by ac_rfl)

private theorem zip_u32_blk_1 {U1 PA U2 PB U3 PC WksAll : Mem 64 → Prop} {m : Mem 64}
    (h : ((U1 ⋆ PA) ⋆ ((U2 ⋆ PB) ⋆ ((U3 ⋆ PC) ⋆ WksAll))) m) :
    (((U1 ⋆ U2) ⋆ (U3 ⋆ WksAll)) ⋆ (PA ⋆ PB ⋆ PC)) m :=
  sep_cast h (by ac_rfl)

private theorem zip_u32_blk_2 {U1U2 U3 WRM Wks ScSg P : Mem 64 → Prop} {m : Mem 64}
    (h : ((U1U2 ⋆ (U3 ⋆ (WRM ⋆ Wks ⋆ ScSg))) ⋆ P) m) :
    ((U1U2 ⋆ ((U3 ⋆ WRM) ⋆ Wks)) ⋆ P ⋆ ScSg) m :=
  sep_cast h (by ac_rfl)

private theorem zip_u32_blk_3 {CU1 Hps U3WRM Wks : Mem 64 → Prop} {m : Mem 64}
    (h : ((CU1 ⋆ Hps) ⋆ (U3WRM ⋆ Wks)) m) :
    ((CU1 ⋆ (Hps ⋆ U3WRM)) ⋆ Wks) m :=
  sep_cast h (by ac_rfl)

private theorem zip_u32_blocks
    {Fl Lv Rs Tr Tp Tm Hp Ps Mc Sh Qp Qn Qs Ft Fd W R M Wks ScSg PA PB PC : Mem 64 → Prop}
    {m_u1 m_u2 m_u3 m_wk m_u3r m_u2r m_u1r : Mem 64}
    (hi1 : m_u1.union m_u2r = m_u1r) (hu1 : m_u1.inter m_u2r = ∅)
    (hi2 : m_u2.union m_u3r = m_u2r) (hu2 : m_u2.inter m_u3r = ∅)
    (hi3 : m_u3.union m_wk = m_u3r) (hu3 : m_u3.inter m_wk = ∅)
    (h_u1 : ((Fl ⋆ Lv ⋆ Rs ⋆ Tr ⋆ Tp) ⋆ PA) m_u1)
    (h_u2 : ((Tm ⋆ Hp ⋆ Ps ⋆ Mc ⋆ Sh) ⋆ PB) m_u2)
    (h_u3 : ((Qp ⋆ Qn ⋆ Qs ⋆ Ft ⋆ Fd) ⋆ PC) m_u3)
    (h_wk : ((W ⋆ R ⋆ M) ⋆ Wks ⋆ ScSg) m_wk) :
    (((Fl ⋆ Lv ⋆ Rs ⋆ Tr ⋆ Tp ⋆ Tm ⋆ Mc) ⋆
        ((Ft ⋆ Fd ⋆ W ⋆ R ⋆ M) ⋆ (Hp ⋆ Ps ⋆ Sh ⋆ Qp ⋆ Qn ⋆ Qs)) ⋆ Wks) ⋆
      (PA ⋆ PB ⋆ PC) ⋆ ScSg) m_u1r := by
  have hm_raw : (((Fl ⋆ Lv ⋆ Rs ⋆ Tr ⋆ Tp) ⋆ PA) ⋆
      (((Tm ⋆ Hp ⋆ Ps ⋆ Mc ⋆ Sh) ⋆ PB) ⋆
        (((Qp ⋆ Qn ⋆ Qs ⋆ Ft ⋆ Fd) ⋆ PC) ⋆ ((W ⋆ R ⋆ M) ⋆ Wks ⋆ ScSg)))) m_u1r :=
    sep_iff.mpr ⟨m_u1, m_u2r, hi1, hu1, h_u1,
      sep_iff.mpr ⟨m_u2, m_u3r, hi2, hu2, h_u2,
        sep_iff.mpr ⟨m_u3, m_wk, hi3, hu3, h_u3, h_wk⟩⟩⟩
  have hm1 := zip_u32_blk_2 (zip_u32_blk_1 hm_raw)
  refine sep_mono (fun _ hx => sep_mono (fun _ hx0 => ?_) hx) hm1
  have hx1 := sep_mono (fun _ ha => zip_u32_ab ha) hx0
  exact sep_mono (fun _ hb => sep_mono_r (fun _ hc => zip_u32_c_scr_full hc) hb) (zip_u32_blk_3 hx1)

private theorem zip_ws_rot {X CU PA ScSg Gu Mid Scr PSk : Mem 64 → Prop} {m : Mem 64}
    (h : (((((X ⋆ ((CU ⋆ PA) ⋆ ScSg)) ⋆ Gu) ⋆ Mid) ⋆ Scr) ⋆ PSk) m) :
    (((X ⋆ CU ⋆ PA) ⋆ (ScSg ⋆ Gu ⋆ Mid ⋆ Scr)) ⋆ PSk) m :=
  sep_cast h (by ac_rfl)

private theorem zip_full_arrs
    {CB SB PB CU1 CU2 SU SW PA1 PA2 PA3 ScSg Gu CD Ll DRX Scr PSk : Mem 64 → Prop}
    {m_by m_u1r m_pre m_gu m_w1 m_mid m_w2 m_scr m_w3 m_slk m_ws : Mem 64}
    (hi_by : m_by.union m_u1r = m_pre) (hu_by : m_by.inter m_u1r = ∅)
    (hi2 : m_pre.union m_gu = m_w1) (hu2 : m_pre.inter m_gu = ∅)
    (hi3 : m_w1.union m_mid = m_w2) (hu3 : m_w1.inter m_mid = ∅)
    (hi4 : m_w2.union m_scr = m_w3) (hu4 : m_w2.inter m_scr = ∅)
    (hi5 : m_w3.union m_slk = m_ws) (hu5 : m_w3.inter m_slk = ∅)
    (h_by : (CB ⋆ SB ⋆ PB) m_by)
    (h_u : ((CU1 ⋆ (CU2 ⋆ SU) ⋆ SW) ⋆ (PA1 ⋆ PA2 ⋆ PA3) ⋆ ScSg) m_u1r)
    (h_gu : Gu m_gu) (h_mid : (CD ⋆ Ll ⋆ DRX) m_mid) (h_scr : Scr m_scr) (h_slk : PSk m_slk) :
    ((CB ⋆ CU1 ⋆ CU2 ⋆ CD) ⋆ (SB ⋆ SU ⋆ SW ⋆ (ScSg ⋆ Gu ⋆ Ll) ⋆ (DRX ⋆ Scr)) ⋆
      (PB ⋆ PA1 ⋆ PA2 ⋆ PA3 ⋆ PSk)) m_ws := by
  have h_raw : ((((((CB ⋆ SB ⋆ PB) ⋆
        ((CU1 ⋆ (CU2 ⋆ SU) ⋆ SW) ⋆ (PA1 ⋆ PA2 ⋆ PA3) ⋆ ScSg)) ⋆ Gu) ⋆
        (CD ⋆ Ll ⋆ DRX)) ⋆ Scr) ⋆ PSk) m_ws :=
    sep_iff.mpr ⟨m_w3, m_slk, hi5, hu5,
      sep_iff.mpr ⟨m_w2, m_scr, hi4, hu4,
        sep_iff.mpr ⟨m_w1, m_mid, hi3, hu3,
          sep_iff.mpr ⟨m_pre, m_gu, hi2, hu2,
            sep_iff.mpr ⟨m_by, m_u1r, hi_by, hu_by, h_by, h_u⟩,
            h_gu⟩, h_mid⟩, h_scr⟩, h_slk⟩
  exact zip_all_to_fullArrs
    (sep_mono (fun _ hy => sep_mono_r (fun _ hx => zip_meta_dyn hx) hy) (zip_ws_rot h_raw))

private theorem withHdr_scratch_lengthsOk {c : FullCfg} (s : FullState) (h : FullHdr)
    (hs : s.scratch.LengthsOk c) : (s.withHdr h).scratch.LengthsOk c :=
  ⟨hs.1, hs.2, hs.3, hs.4, hs.5, hs.6, hs.7, hs.8, hs.9, hs.10, hs.11, hs.12,
   hs.13, hs.14, hs.15, hs.16, hs.17, hs.18, hs.19, hs.20, hs.21, hs.22, hs.23, hs.24⟩

private theorem peel_all_to_fullArrs (c : FullCfg) {gu : List (BitVec 32)} (hgu : gu.length = 64)
    {scr : List (BitVec 32)} (hscr : scr.length = c.scratch_cap) {m_ws : Mem 64}
    (h_ws : (region c.pVals (c.pGlueUsed.toNat - c.pVals.toNat) ⋆ array (t := i32) c.pGlueUsed gu ⋆
      region c.pLastLearned (c.pScratchBuf.toNat - c.pLastLearned.toNat) ⋆
      array (t := i32) c.pScratchBuf scr ⋆ region c.pSlack c.slack) m_ws) :
    ∃ (vals lit_mark mrk : List (BitVec 8))
      (flags lvl rsns trl trail_pos tmp min_clr frame_trail frame_dec
        wvec repr min_stk arena wstk : List (BitVec 32))
      (sc0 : FullScratch),
      vals.length = 2 * c.max_vars ∧ lit_mark.length = 2 * c.max_vars ∧
      mrk.length = c.max_vars ∧ flags.length = c.max_vars ∧ lvl.length = c.max_vars ∧
      rsns.length = c.max_vars ∧ trl.length = c.max_vars ∧ trail_pos.length = c.max_vars ∧
      tmp.length = c.max_vars ∧ min_clr.length = c.max_vars ∧
      frame_trail.length = c.max_vars + 1 ∧ frame_dec.length = c.max_vars + 1 ∧
      wvec.length = 4 * c.max_vars ∧ repr.length = 2 * c.max_vars ∧
      min_stk.length = 2 * c.minDepth ∧ arena.length = c.arena_cap ∧ wstk.length = c.wcap ∧
      sc0.LengthsOk c ∧ sc0.glue_used = gu ∧ sc0.scratch_buf = scr ∧
      FullArrs c ⟨mkBaseCore vals lit_mark mrk flags lvl rsns trl trail_pos tmp min_clr
        frame_trail frame_dec wvec repr min_stk arena wstk, sc0⟩ m_ws := by
  obtain ⟨m_w3, m_slk, hi5, hu5, h_w3, h_slk⟩ := sep_iff.mp h_ws
  obtain ⟨m_w2, m_scr, hi4, hu4, h_w2, h_scr⟩ := sep_iff.mp h_w3
  obtain ⟨m_w1, m_mid, hi3, hu3, h_w1, h_mid⟩ := sep_iff.mp h_w2
  obtain ⟨m_pre, m_gu, hi2, hu2, h_pre, h_gu⟩ := sep_iff.mp h_w1
  have hpre5 := split_preGlue h_pre
  obtain ⟨m_by, m_u1r, hi_by, hu_by, h_by, h_u1r⟩ := sep_iff.mp hpre5
  obtain ⟨m_u1, m_u2r, hi_u1, hu_u1, h_u1, h_u2r⟩ := sep_iff.mp h_u1r
  obtain ⟨m_u2, m_u3r, hi_u2, hu_u2, h_u2, h_u3r⟩ := sep_iff.mp h_u2r
  obtain ⟨m_u3, m_wk, hi_u3, hu_u3, h_u3, h_wk⟩ := sep_iff.mp h_u3r
  obtain ⟨vals, wvals, lmark, mrk, ph, pht, phb, wkb,
    hvals, hwvals, hlmark, hmrk, hph, hpht, hphb, hwkb, h_by'⟩ := peel_bytes_blk c h_by
  have hub_ge : 4 * c.max_vars ≤ Proof.Spec.u32FullBytes c.max_vars := Proof.Spec.u32FullBytes_ge4 _
  have hub_ge1 : 4 * (c.max_vars + 1) ≤ Proof.Spec.u32FullBytes c.max_vars :=
    Proof.Spec.u32FullBytes_ge _
  have hub_fit : 5 * Proof.Spec.u32FullBytes c.max_vars ≤ 2 ^ 64 := by
    have := c.hsize; have := c.havail_fit; unfold Proof.Spec.fullFixedBytes at *; omega
  obtain ⟨fl, lv, rs, tr, tp, hfl, hlv, hrs, htr, htp, h_u1'⟩ :=
    peel_u32_5_blk (p1 := c.pLevel) (p2 := c.pReason) (p3 := c.pTrail) (p4 := c.pTrailPos)
      (b := c.pTmp) c.max_vars c.max_vars c.max_vars c.max_vars c.max_vars
      (Proof.Spec.u32FullBytes c.max_vars) hub_ge hub_ge hub_ge hub_ge hub_ge hub_fit
      rfl rfl rfl rfl rfl h_u1
  obtain ⟨tm, hp_arr, ps, mc, sh, htm, hhpa, hps, hmc, hsh, h_u2'⟩ :=
    peel_u32_5_blk (p1 := c.pHeap) (p2 := c.pPos) (p3 := c.pMinClr) (p4 := c.pShrinkStk)
      (b := c.pQPrev) c.max_vars c.max_vars c.max_vars c.max_vars c.max_vars
      (Proof.Spec.u32FullBytes c.max_vars) hub_ge hub_ge hub_ge hub_ge hub_ge hub_fit
      rfl rfl rfl rfl rfl h_u2
  obtain ⟨qp, qn, qs, ft, fd, hqp, hqn, hqs, hft, hfd, h_u3'⟩ :=
    peel_u32_5_blk (p1 := c.pQNext) (p2 := c.pQStamp) (p3 := c.pFrameTrail) (p4 := c.pFrameDec)
      (b := c.pWvec) c.max_vars c.max_vars c.max_vars (c.max_vars + 1) (c.max_vars + 1)
      (Proof.Spec.u32FullBytes c.max_vars) hub_ge hub_ge hub_ge hub_ge1 hub_ge1 hub_fit
      rfl rfl rfl rfl rfl h_u3
  obtain ⟨wvec, repr, wsort, ws1, ws2, tmk, trc, min_stk, score, sig,
    hwvec, hrepr, hwsort, hws1, hws2, htmk, htrc, hscore, hsig, hminstk, h_wk'⟩ :=
    peel_wks_blk c h_wk
  rw [cfg_mid_size c] at h_mid
  obtain ⟨ll, ar, ws, dl, rr, ex, hll, har, hws, hdl, hrr, hex, h_mid'⟩ := peel_mid_blk c h_mid
  have h_u123 := zip_u32_blocks hi_u1 hu_u1 hi_u2 hu_u2 hi_u3 hu_u3 h_u1' h_u2' h_u3' h_wk'
  have h_ws_arrs := zip_full_arrs hi_by hu_by hi2 hu2 hi3 hu3 hi4 hu4 hi5 hu5
    h_by' h_u123 h_gu h_mid' h_scr h_slk
  let sc0 := mkBaseScratch wvals ph pht phb wkb hp_arr ps sh qp qn qs wsort ws1 ws2 tmk trc
    score sig gu ll dl rr ex scr
  have hscr_ok : sc0.LengthsOk c :=
    ⟨hwvals, hph, hpht, hphb, hwkb, hhpa, hps, hsh, hqp, hqn, hqs,
     hwsort, hws1, hws2, htmk, htrc, hscore, hsig, hgu, hll, hdl, hrr, hex, hscr⟩
  refine ⟨vals, lmark, mrk, fl, lv, rs, tr, tp, tm, mc, ft, fd, wvec, repr, min_stk, ar, ws, sc0,
    hvals, hlmark, hmrk, hfl, hlv, hrs, htr, htp, htm, hmc, hft, hfd, hwvec, hrepr, hminstk,
    har, hws, hscr_ok, rfl, rfl, ?_⟩
  unfold FullArrs FullCfg.pad FullCfg.padU32A FullCfg.padU32B FullCfg.padU32C
  exact h_ws_arrs

public theorem kittenWorkMem_to_fullMem_parts {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    {gu scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : KittenHdrOk h hp avail maxV) (hgu : gu.length = 64)
    (hscr : scr.length = h.scratch_cap.toNat)
    (hm : (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆ R) m) :
    ∃ s0 : FullState,
      let c := cfgOfKittenHdr h hp avail maxV hk
      let s := s0.withHdr h
      s.LengthsOk c ∧ s.scratch.glue_used = gu ∧ s.scratch.scratch_buf = scr ∧
      toFullHdr c s = h ∧ (FullMem c s ⋆ R) m := by
  let c := cfgOfKittenHdr h hp avail maxV hk
  rw [cfg_workMem_eq hk gu scr] at hm
  obtain ⟨m_left, m_R, hi1, hu1, h_left, h_R⟩ := sep_iff.mp hm
  obtain ⟨m_hdr, m_ws, hi0, hu0, h_hdr, h_ws⟩ := sep_iff.mp h_left
  obtain ⟨vals, lmark, mrk, fl, lv, rs, tr, tp, tm, mc, ft, fd, wvec, repr, min_stk, ar, ws,
    sc0, hvals, hlmark, hmrk, hfl, hlv, hrs, htr, htp, htm, hmc, hft, hfd, hwvec, hrepr, hminstk,
    har, hws, hscr_ok, hsc_gu, hsc_scr, h_ws_arrs⟩ :=
    peel_all_to_fullArrs c hgu hscr h_ws
  let s0 : FullState := ⟨mkBaseCore vals lmark mrk fl lv rs tr tp tm mc ft fd
    wvec repr min_stk ar ws, sc0⟩
  let s := s0.withHdr h
  have hcore_ok : s.core.LengthsOk c :=
    withHdr_baseCore_lengthsOk hk hvals hlmark hmrk hfl hlv hrs htr htp htm hmc
      hft hfd hwvec hrepr hminstk har hws
  have hlok : s.LengthsOk c := ⟨hcore_ok, withHdr_scratch_lengthsOk s0 h hscr_ok⟩
  have htoh : toFullHdr c s = h := toFullHdr_withHdr (cfgEq_ofKittenHdr hk s0)
  have h_ws_s : FullArrs c s m_ws := by rwa [FullArrs_withHdr c s0 h]
  have hm_full : (FullMem c s ⋆ R) m := by
    rw [fullMem_eq_hdr c s, htoh]
    exact sep_iff.mpr ⟨m_left, m_R, hi1, hu1,
      sep_iff.mpr ⟨m_hdr, m_ws, hi0, hu0, h_hdr, h_ws_s⟩, h_R⟩
  exact ⟨s0, hlok, (withHdr_scratch_glue_used s0 h).trans hsc_gu,
    (withHdr_scratch_scratch_buf s0 h).trans hsc_scr, htoh, hm_full⟩

public theorem fullMem_to_kittenWorkMem {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : KittenHdrOk h hp avail maxV)
    (hlok : s.LengthsOk (cfgOfKittenHdr h hp avail maxV hk))
    (htoh : toFullHdr (cfgOfKittenHdr h hp avail maxV hk) s = h)
    (hm : (FullMem (cfgOfKittenHdr h hp avail maxV hk) s ⋆ R) m) :
    (Eq (h.At hp) ⋆ kittenWorkMem h hp avail s.scratch.glue_used s.scratch.scratch_buf ⋆ R) m := by
  let c := cfgOfKittenHdr h hp avail maxV hk
  rw [fullMem_eq_hdr c s, htoh] at hm
  have hc_hp : c.hdr = hp := rfl
  rw [hc_hp] at hm
  have hm1 : (Eq (h.At hp) ⋆ (FullArrs c s ⋆ R)) m := sep_cast hm (by rw [sep_assoc])
  unfold FullArrs at hm1
  have hm2 := sep_mono_r
    (fun _ hy => sep_mono (fun _ hx => Proof.Internal.fullArrs_to_preGlue_midScr hlok hx) hy) hm1
  rw [← cfg_workMem_eq hk s.scratch.glue_used s.scratch.scratch_buf] at hm2
  exact sep_cast hm2 (by rw [← sep_assoc])

/-! ## 5. Refinement Theorems (`Spec.Kitten` <- `Proof.Kitten.Spec`) & `Proof.Full.fullEnv` -/

private theorem k6MaxV_eq_kittenMaxVars (n : Nat) : k6MaxV n = kittenMaxVars n := by
  unfold k6MaxV kittenMaxVars k6MinScr kittenMinScr k6MaxVCap kittenMaxVCap
  rfl

public theorem toKittenLayout_k6LayoutOfCap {cap : Nat} (hge : k6MinScr ≤ cap)
    (hlt : cap < dimacsBound) :
    toKittenLayout (k6LayoutOfCap cap hge hlt) = kittenLayoutOfCap cap := by
  dsimp only [toKittenLayout, k6LayoutOfCap, kittenLayoutOfCap]
  rw [k6MaxV_eq_kittenMaxVars]

/-- Bridge from `Spec.Kitten.kittenMaxVarsSpec` to `Proof.Kitten.Spec.m6MaxVSpec`. -/
public theorem kittenMaxVarsSpec_le_m6 :
    Spec.Le Spec.Kitten.kittenMaxVarsSpec Spec.m6MaxVSpec := by
  rintro ⟨cap, ⟨⟩⟩ m Q _ h
  change Q (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ()) m at h
  change Q (BitVec.ofNat 64 (k6MaxV cap.toNat), ()) m
  rwa [k6MaxV_eq_kittenMaxVars]

/-- Bridge from `Spec.Kitten.kittenInitSpec` to `Proof.Kitten.Spec.step13K6InitSpec`. -/
public theorem kittenInitSpec_le_step13 :
    Spec.Le Spec.Kitten.kittenInitSpec Spec.step13K6InitSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q _ ⟨h, avail, maxV, gu, scr, R, hk, hnv, hgu, hscr, hhwm, hm, hQ⟩
  let c := cfgOfKittenHdr h hp avail maxV hk
  obtain ⟨s0, hlok, hs_gu, hs_scr, htoh, hm_full⟩ :=
    kittenWorkMem_to_fullMem_parts hk hgu hscr hm
  let s := s0.withHdr h
  refine ⟨c, s, R, rfl, hlok, hm_full, ?_, ?_⟩
  · intro hbad
    exfalso
    have hge : kittenMinScr ≤ h.scratch_cap.toNat := hk.scr_ge
    have hmveq : maxV = kittenMaxVars h.scratch_cap.toNat := hk.maxV_eq
    have hkv : k6MaxV c.scratch_cap = kittenMaxVars h.scratch_cap.toNat :=
      k6MaxV_eq_kittenMaxVars _
    have hc_scr : c.scratch_cap = h.scratch_cap.toNat := rfl
    change c.scratch_cap < kittenMinScr ∨ k6MaxV c.scratch_cap < nv.toNat at hbad
    omega
  · intro hscr_ge hnv_le
    let L := k6LayoutOfCap c.scratch_cap hscr_ge hk.scratch_cap_lt
    have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
      toKittenLayout_k6LayoutOfCap hscr_ge hk.scratch_cap_lt
    have hhwm' : K6HwmClean L (s.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s.scratch.scratch_buf) := by
      rw [k6HwmClean_iff, toKittenState_ofScratch, hL, hs_gu, hs_scr]
      exact hhwm
    refine ⟨L, k6LayoutOfCap_scrLen hscr_ge hk.scratch_cap_lt, rfl, hhwm', ?_⟩
    intro scr' gu' m'
    dsimp only
    intro hlok' _hpref _hgu_pres _hhw_eq _hhw_lt hhwm_st hinv_st hsync_st hnv_st _hnc hlvl_st
      _hprop _htrl _hunass _hinc hnass_st _hst _hop _hneq hm'
    have hlive : ∀ P : (Nat → Bool) → Prop, KittenLive P h hp avail maxV nv.toNat gu' scr' :=
      fun P =>
        { hdrOk := hk
          nv_le := hnv
          gu_len := hlok'.scratch_ok.glue_used_len
          scr_len := hlok'.scratch_ok.scratch_buf_len
          inv := by
            rw [← hL, ← toKittenState_ofScratch]
            exact k6Inv_iff.mp (hinv_st P)
          trailSynced := by
            rw [← hL, ← toKittenState_ofScratch]
            exact k6TrailSynced_iff.mp hsync_st
          lvl_zero := by
            rw [← hL, ← toKittenState_ofScratch]
            exact hlvl_st
          nv_eq := by
            rw [← hL, ← toKittenState_ofScratch]
            change (k6StateOfScratch L scr').nv = BitVec.ofNat 32 nv.toNat
            rw [hnv_st, BitVec.ofNat_toNat]
            rfl
          nassump_zero := by
            rw [← hL, ← toKittenState_ofScratch]
            exact hnass_st
          hwmClean := by
            rw [← hL, ← toKittenState_ofScratch]
            exact k6HwmClean_iff.mp hhwm_st }
    have htoh' : toFullHdr c
        { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } } = h :=
      htoh
    exact hQ gu' scr' m' hlive (fullMem_to_kittenWorkMem hk hlok' htoh' hm')

private def mkDummyAddCore (c : FullCfg) : FullCoreState :=
  mkBaseCore (List.replicate (2 * c.max_vars) 0#8) (List.replicate (2 * c.max_vars) 0#8)
    (List.replicate c.max_vars 0#8) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate (c.max_vars + 1) 0#32) (List.replicate (c.max_vars + 1) 0#32)
    (List.replicate (4 * c.max_vars) 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate (2 * c.minDepth) 0#32) (List.replicate c.arena_cap 0#32)
    (List.replicate c.wcap 0#32)

private def mkDummyAddScratch (c : FullCfg) (gu scr : List (BitVec 32)) : FullScratch :=
  mkBaseScratch (List.replicate (2 * c.max_vars) 0#8) (List.replicate c.max_vars 0#8)
    (List.replicate c.max_vars 0#8) (List.replicate c.max_vars 0#8)
    (List.replicate c.max_vars 0#8) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate (2 * c.max_vars) 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate (2 * c.max_vars) 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate c.max_vars 0#64) (List.replicate c.max_vars 0#64)
    gu (List.replicate 16 0#32) (List.replicate (3 * c.delayed_cap) 0#32)
    (List.replicate c.red_cap 0#32) (List.replicate c.extend_cap 0#32) scr

/-- Bridge from `Spec.Kitten.kittenAddClauseSpec` to `Proof.Kitten.Spec.step13K6AddClauseSpec`. -/
public theorem kittenAddClauseSpec_le_step13 :
    Spec.Le Spec.Kitten.kittenAddClauseSpec Spec.step13K6AddClauseSpec := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q _
    ⟨h, avail, maxV, nv, P, gu, scr, xs, R, hkLive, hsz_le, hsz_lt, hxs_bnd, hsem, hm, hQ⟩
  have hk := hkLive.hdrOk
  have hgu_len := hkLive.gu_len
  have hscr_len := hkLive.scr_len
  let c := cfgOfKittenHdr h hp avail maxV hk
  let s0 : FullState := ⟨mkDummyAddCore c, mkDummyAddScratch c gu scr⟩
  let s := s0.withHdr h
  have hcore_ok : s.core.LengthsOk c := by
    refine withHdr_baseCore_lengthsOk hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact List.length_replicate
  have hscr_ok : s.scratch.LengthsOk c := by
    refine ⟨List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, hgu_len,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      hscr_len⟩
  have hlok : s.LengthsOk c := ⟨hcore_ok, hscr_ok⟩
  have htoh : toFullHdr c s = h := toFullHdr_withHdr (cfgEq_ofKittenHdr hk s0)
  let L := k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt
  have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
    toKittenLayout_k6LayoutOfCap hk.scr_ge hk.scratch_cap_lt
  have hinv_st : K6Inv L P (k6StateOfScratch L scr) := by
    rw [k6Inv_iff, toKittenState_ofScratch, hL]; exact hkLive.inv
  have hsync_st : K6TrailSynced (k6StateOfScratch L scr) := by
    rw [k6TrailSynced_iff, toKittenState_ofScratch, hL]; exact hkLive.trailSynced
  have hlvl_st : (k6StateOfScratch L scr).lvl = 0#32 := by
    have h0 := hkLive.lvl_zero; rw [← hL, ← toKittenState_ofScratch] at h0; exact h0
  have hnv_eq_nat : (k6StateOfScratch L scr).nv.toNat = nv := by
    have hnv0 := hkLive.nv_eq; rw [← hL, ← toKittenState_ofScratch] at hnv0
    have hnv_eq_bv : (k6StateOfScratch L scr).nv = BitVec.ofNat 32 nv := hnv0
    have hnv_lt_cap : nv ≤ 8192 := by
      have hm1 := hkLive.nv_le
      have hm2 : maxV = k6MaxV h.scratch_cap.toNat := by
        rw [hk.maxV_eq, k6MaxV_eq_kittenMaxVars]
      have hm3 := (k6MaxV_bounds hk.scr_ge).2.1
      omega
    rw [hnv_eq_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hxs_bnd' :
      ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * (k6StateOfScratch L scr).nv.toNat :=
    fun i hi => by rw [hnv_eq_nat]; exact hxs_bnd i hi
  have hsem' : SemEntails P ((xs.take sz.toNat).map BitVec.toNat) := hsem
  have hhwm_st : K6HwmClean L (gu[33]?.getD 0#32) (k6StateOfScratch L scr) := by
    rw [k6HwmClean_iff, toKittenState_ofScratch, hL]; exact hkLive.hwmClean
  let R' := dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur
    s.core.d_val ⋆ R
  have hm_pre : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ array (t := i32) c.pScratchBuf scr ⋆
      array (t := i32) c.pGlueUsed gu ⋆ array (t := i32) lits_ptr xs ⋆ R') m := by
    have hp_eq : hp = c.hdr := rfl
    have hgu_eq : h.glue_used = c.pGlueUsed := (cfgOfKittenHdr_pGlueUsed hk).symm
    have hscr_eq : h.scratch_buf = c.pScratchBuf := (cfgOfKittenHdr_pScratchBuf hk).symm
    rw [hp_eq, hgu_eq, hscr_eq, ← htoh, ← fullHdr_bytes_sep c s] at hm
    dsimp only [R']
    exact sep_cast hm (by ac_rfl)
  refine ⟨c, s, P, L, scr, gu, xs, R', rfl, hlok, rfl, rfl,
    k6LayoutOfCap_scrLen hk.scr_ge hk.scratch_cap_lt, rfl, hinv_st, hsync_st, hlvl_st,
    hsz_le, hsz_lt, hxs_bnd', hsem', hhwm_st, hm_pre, ?_⟩
  intro ok scr' gu' m'
  dsimp only
  intro hlok' _hpref _hgu_pres hhwm' hinv' hsync' hlvl' hnv' hnass' _hass_eq hok_f _ _ hm'
  have hlive' : KittenLive P h hp avail maxV nv gu' scr' :=
    { hdrOk := hk
      nv_le := hkLive.nv_le
      gu_len := hlok'.scratch_ok.glue_used_len
      scr_len := hlok'.scratch_ok.scratch_buf_len
      inv := by rw [← hL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hinv'
      trailSynced := by rw [← hL, ← toKittenState_ofScratch]; exact k6TrailSynced_iff.mp hsync'
      lvl_zero := by rw [← hL, ← toKittenState_ofScratch]; exact hlvl'
      nv_eq := by
        rw [← hL, ← toKittenState_ofScratch]
        have hnv0 := hkLive.nv_eq; rw [← hL, ← toKittenState_ofScratch] at hnv0
        exact hnv'.trans hnv0
      nassump_zero := by
        rw [← hL, ← toKittenState_ofScratch]
        have hna0 := hkLive.nassump_zero; rw [← hL, ← toKittenState_ofScratch] at hna0
        exact hnass'.trans hna0
      hwmClean := by rw [← hL, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm' }
  have hne' : ok = false →
      kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
        kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr := fun hfalse => by
    rw [← hL, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
    exact congrArg toKittenState (hok_f hfalse)
  have hm_out : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    let s' : FullState :=
      { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }
    have hp_eq : c.hdr = hp := rfl
    have hgu_eq : c.pGlueUsed = h.glue_used := cfgOfKittenHdr_pGlueUsed hk
    have hscr_eq : c.pScratchBuf = h.scratch_buf := cfgOfKittenHdr_pScratchBuf hk
    have htoh' : toFullHdr c s' = h := htoh
    dsimp only [R'] at hm'
    have hm1 : ((dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s'.core.d_cur
          s'.core.d_val ⋆ array64 (c.hdr + 32) (hdrTailWords c s')) ⋆
        array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) c.pScratchBuf scr' ⋆
        array (t := i32) lits_ptr xs ⋆ R) m' := sep_cast hm' (by ac_rfl)
    rw [fullHdr_bytes_sep c s', htoh', hp_eq, hgu_eq, hscr_eq] at hm1
    exact hm1
  exact hQ ok gu' scr' m' hlive' hne' hm_out

/-- Bridge from `Spec.Kitten.kittenAddClauseSpec` to `Proof.Kitten.Spec.step13K6AddClauseHwSpec`. -/
public theorem kittenAddClauseSpec_le_hw :
    Spec.Le Spec.Kitten.kittenAddClauseSpec Spec.step13K6AddClauseHwSpec :=
  fun a m Q X h =>
    Spec.step13K6AddClauseSpec_le_hw a m Q X (kittenAddClauseSpec_le_step13 a m Q X h)

/-- Bridge from `Spec.Kitten.kittenSolveSpec` to `Proof.Kitten.Spec.step13K6SolveSpec`. -/
public theorem kittenSolveSpec_le_step13 :
    Spec.Le Spec.Kitten.kittenSolveSpec Spec.step13K6SolveSpec := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q _ ⟨h, avail, maxV, nv, P, gu, scr, R, hkLive, hm, hQ⟩
  have hk := hkLive.hdrOk
  let c := cfgOfKittenHdr h hp avail maxV hk
  obtain ⟨s0, hlok, hs_gu, hs_scr, htoh, hm_full⟩ :=
    kittenWorkMem_to_fullMem_parts hk hkLive.gu_len hkLive.scr_len hm
  let s := s0.withHdr h
  let L := k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt
  have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
    toKittenLayout_k6LayoutOfCap hk.scr_ge hk.scratch_cap_lt
  have hinv_st : K6Inv L P (k6StateOfScratch L s.scratch.scratch_buf) := by
    rw [k6Inv_iff, toKittenState_ofScratch, hL, hs_scr]; exact hkLive.inv
  refine ⟨c, s, P, L, R, rfl, hlok, k6LayoutOfCap_scrLen hk.scr_ge hk.scratch_cap_lt, rfl,
    hinv_st, hm_full, ?_⟩
  intro r fuel' scr' m'
  dsimp only
  intro hlok' hfuel _hpref _hinv' _hsync' _hnv' _htail hnass_eq _hass_eq _hneq hr hinc hunsat hm'
  let h' : FullHdr := { h with fuel := fuel' }
  have hk' : KittenHdrOk h' hp avail maxV := Proofs.Kitten.kittenHdrOk_with_fuel hk fuel'
  have hscr' : scr'.length = h.scratch_cap.toNat := hlok'.scratch_ok.scratch_buf_len
  have hfuel_le : fuel'.toNat ≤ h.fuel.toNat := by
    have hsf : s.core.fuel = h.fuel := by have := congrArg FullHdr.fuel htoh; exact this
    rwa [← hsf]
  have hinc' :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 →
        r = 20#64 := fun hne => by
    have hl0 : (k6StateOfScratch L s.scratch.scratch_buf).lvl = 0#32 := by
      have hk0 := hkLive.lvl_zero
      rwa [← hL, ← toKittenState_ofScratch, ← hs_scr] at hk0
    have hi0 : (k6StateOfScratch L s.scratch.scratch_buf).incons ≠ 0#32 := by
      rwa [← hL, ← toKittenState_ofScratch, ← hs_scr] at hne
    exact hinc ⟨hl0, hi0⟩
  have hunsat' : r = 20#64 → ∀ β, ¬ P β := fun hr20 β hβ => by
    have hn0 : (k6StateOfScratch L scr').nassump = 0#32 := by
      have hna0 := hkLive.nassump_zero
      rw [← hL, ← toKittenState_ofScratch, ← hs_scr] at hna0
      exact hnass_eq.trans hna0
    have hemp : k6AssumpLitsS L scr' = [] := by
      unfold k6AssumpLitsS k6AssumpLits
      rw [hn0]
      simp
    have hsat_nil : (unitsCnf (k6AssumpLitsS L scr')).Sat β := by
      rw [hemp]
      exact (sat_unitsCnf_iff β []).mpr (fun _ hmem => nomatch hmem)
    exact hunsat hr20 β hβ hsat_nil
  let s' : FullState :=
    { s with
      core := { s.core with fuel := fuel' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have htoh' : toFullHdr c s' = h' := by
    change { toFullHdr c s with fuel := fuel' } = h'
    rw [htoh]
  have hm_out := fullMem_to_kittenWorkMem hk' hlok' htoh' hm'
  change (Eq (h'.At hp) ⋆ kittenWorkMem h' hp avail s.scratch.glue_used scr' ⋆ R) m' at hm_out
  rw [hs_gu] at hm_out
  exact hQ r fuel' scr' m' hk' hscr' hfuel_le hr hunsat' hinc' hm_out

/-- Project `Γ.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_max_vars {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec :=
  (Spec.has_kitten_max_vars h).of_le kittenMaxVarsSpec_le_m6

/-- Project `Γ.Has "kitten_init" Spec.Kitten.kittenInitSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_init {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_init" Spec.Kitten.kittenInitSpec :=
  (Spec.has_kitten_init h).of_le kittenInitSpec_le_step13

/-- Project `Γ.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_add_clause {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec :=
  (Spec.has_kitten_add_clause_hw h).of_le kittenAddClauseSpec_le_hw

/-- Project `Γ.Has "kitten_solve" Spec.Kitten.kittenSolveSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_solve {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_solve" Spec.Kitten.kittenSolveSpec :=
  (Spec.has_kitten_solve h).of_le kittenSolveSpec_le_step13

/-- Derive `Γ.Sat Spec.Kitten.specs` directly from `Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem sat_kittenSpecs_of_sat_proof {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Sat Spec.Kitten.specs := by
  intro e he xs m Q X hs
  simp only [Spec.Kitten.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact has_kitten_max_vars h xs m Q X (kittenMaxVarsSpec_xfree xs m Q X _ hs)
  · exact has_kitten_init h xs m Q X (kittenInitSpec_xfree xs m Q X _ hs)
  · exact has_kitten_add_clause h xs m Q X (kittenAddClauseSpec_xfree xs m Q X _ hs)
  · exact has_kitten_solve h xs m Q X (kittenSolveSpec_xfree xs m Q X _ hs)

/-- `Proof.Full.fullEnv` satisfies the full `14`-function `Proof.Kitten.Spec.specs` table. -/
public theorem fullEnv_sat_proofKitten : Proof.Full.fullEnv.Sat Spec.specs := by
  refine Env.Sat.ofTable Proof.Full.fullSpecs_nodup (fun e he => ?_)
  unfold Proof.Full.fullSpecs
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ he

/-- `Proof.Full.fullEnv` satisfies the `4`-function `FullMem`-free `Spec.Kitten.specs` table. -/
public theorem fullEnv_sat_kittenSpecs : Proof.Full.fullEnv.Sat Spec.Kitten.specs :=
  sat_kittenSpecs_of_sat_proof fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenMaxVarsSpec`. -/
public theorem fullEnv_has_kitten_max_vars :
    Proof.Full.fullEnv.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec :=
  has_kitten_max_vars fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenInitSpec`. -/
public theorem fullEnv_has_kitten_init :
    Proof.Full.fullEnv.Has "kitten_init" Spec.Kitten.kittenInitSpec :=
  has_kitten_init fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenAddClauseSpec`. -/
public theorem fullEnv_has_kitten_add_clause :
    Proof.Full.fullEnv.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec :=
  has_kitten_add_clause fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenSolveSpec`. -/
public theorem fullEnv_has_kitten_solve :
    Proof.Full.fullEnv.Has "kitten_solve" Spec.Kitten.kittenSolveSpec :=
  has_kitten_solve fullEnv_sat_proofKitten

end LeanQbe.T.Examples.Kissat.Proof.Kitten
