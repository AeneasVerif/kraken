/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitMatrixHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. Watch Stack & `FactorWatchesInv` Adapters -/

public theorem factorWatchesInv_with_wlen {F_cur : List (List Nat)} {cv al wl1 wl2 : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al wl1 ar wvec wstk) (hle : wl1 ≤ wl2) :
    FactorWatchesInv F_cur cv al wl2 ar wvec wstk :=
  ⟨watchStackLayout_with_wlen hw.layout hle fun _ _ _ _ => rfl, hw.slices⟩

public theorem factorWatchesInv_push_bin {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk) (hwl : wl ≤ wstk.length)
    (hlay' : WatchStackLayout cv wl' wvec' wstk') {lit : Nat} (hlit : lit < 2 * cv)
    (hother : ∀ l < 2 * cv, l ≠ lit → watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz' : watchSize wvec' lit = watchSize wvec lit + 1) (hold : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    {w0 : BitVec 32} (hnew : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv) (hent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    FactorWatchesInv F_cur cv al wl' ar wvec' wstk' :=
  factorWatchesInv_of_push_bin (factorWatchesInv_with_wlen hw hwl) hlay' hlit hother hsz' hold
    hnew hbin hne hlt hent

public theorem factorWatchesInv_push_occ {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk) (hwl : wl ≤ wstk.length)
    (hlay' : WatchStackLayout cv wl' wvec' wstk') {lit : Nat} (hlit : lit < 2 * cv)
    (hother : ∀ l < 2 * cv, l ≠ lit → watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz' : watchSize wvec' lit = watchSize wvec lit + 1) (hold : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    {cr : BitVec 32} (hnew : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some cr)
    (hnb : (cr &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 2 ^ 31)
    (href : cr.toNat ∈ arenaClauseRefs ar al) : FactorWatchesInv F_cur cv al wl' ar wvec' wstk' :=
  factorWatchesInv_of_push_occ (factorWatchesInv_with_wlen hw hwl) hlay' hlit hother hsz' hold
    hnew hnb hlt href

/-! ## 2. Bundled `CommitState` Invariant and Transitions -/

/-- Full invariant bundle matching every postcondition of `factorCommitSpec`. -/
public structure CommitState (F0 : Std.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop where
  rel : CommitHdrRel h0 h
  bounds : FactorHdrBounds h
  lens : ArrLensOk h factorCommitArrs vs
  wit : FactorWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  mrk : MrkZero h vs
  dense : h.dense_mode ≠ 0#64
  cv_le : h0.cur_vars.toNat ≤ h.cur_vars.toNat
  al_le : h0.arena_len.toNat ≤ h.arena_len.toNat
  refs_mono : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
    r ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  te_le : h0.trail_end.toNat ≤ h.trail_end.toNat

public theorem commitState_init {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : FactorHdrBounds h) (hl : ArrLensOk h factorCommitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hm : MrkZero h vs) (hd : h.dense_mode ≠ 0#64) : CommitState F0 F_cur h vs h vs :=
  ⟨commitHdrRel_refl h, hb, hl, hw, hnd, hm, hd, Nat.le_refl _, Nat.le_refl _,
    fun _ hr => hr, Nat.le_refl _⟩

private theorem commitState_arr_pres {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (hl' : ArrLensOk h factorCommitArrs vs')
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (hv : vs'.values = vs.values)
    (htr : vs'.trail = vs.trail) (hlv : vs'.level = vs.level)
    (htp : vs'.trail_pos = vs.trail_pos) (hrs : vs'.reason = vs.reason)
    (hmrk : ∀ v < h.max_vars.toNat, vs'.mark[v]? = vs.mark[v]?) :
    CommitState F0 F_cur h0 vs0 h vs' := by
  have hwat' : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [har, hwv, hws]; exact st.wit.watches
  refine ⟨st.rel, st.bounds, hl',
    factorWitnessInv_update_watches st.wit st.wit.cur_level_zero rfl rfl rfl rfl
      har hv htr hlv htp hrs hwat',
    by rw [har]; exact st.nodup, mrkZero_of_rel (commitHdrRel_refl h) st.mrk hmrk,
    st.dense, st.cv_le, st.al_le, by rw [har]; exact st.refs_mono, st.te_le⟩

public theorem commitState_set_wsort {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.wsort.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .wsort xs) :=
  commitState_arr_pres st (arrLensOk_set_same_len st.lens hlen)
    rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_flags {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.flags.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .flags xs) :=
  commitState_arr_pres st (arrLensOk_set_same_len st.lens hlen)
    rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_repr {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.repr.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .repr xs) :=
  commitState_arr_pres st (arrLensOk_set_same_len st.lens hlen)
    rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_tmp_lits {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.tmp_lits.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .tmp_lits xs) :=
  commitState_arr_pres st (arrLensOk_set_same_len st.lens hlen)
    rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_scratch_buf {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.scratch_buf.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .scratch_buf xs) :=
  commitState_arr_pres st (arrLensOk_set_same_len st.lens hlen)
    rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl

private theorem commitState_hdr_simple {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (hr' : CommitHdrRel h h') (hb' : FactorHdrBounds h')
    (hcl : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hdm : h'.dense_mode = h.dense_mode) : CommitState F0 F_cur h0 vs0 h' vs :=
  ⟨commitHdrRel_trans st.rel hr', hb', arrLensOk_of_commitRel hr' st.lens fun _ _ => rfl,
    factorWitnessInv_hdr_update st.wit hcl hcv hinc hal hwl hte,
    by rw [hal]; exact st.nodup, mrkZero_hdr hr' st.mrk,
    by rw [hdm]; exact st.dense, by rw [hcv]; exact st.cv_le,
    by rw [hal]; exact st.al_le, by rw [hal]; exact st.refs_mono, by rw [hte]; exact st.te_le⟩

public theorem commitState_set_oom {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_oom v) vs :=
  commitState_hdr_simple st (commitHdrRel_set_oom (commitHdrRel_refl h) v)
    (factorHdrBounds_set_oom st.bounds v) st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl
public theorem commitState_set_num_binary {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_num_binary v) vs :=
  commitState_hdr_simple st (commitHdrRel_set_num_binary (commitHdrRel_refl h) v)
    (factorHdrBounds_set_num_binary st.bounds v) st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl
public theorem commitState_set_arena_garbage {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_arena_garbage v) vs :=
  commitState_hdr_simple st (commitHdrRel_set_arena_garbage (commitHdrRel_refl h) v)
    (factorHdrBounds_set_arena_garbage st.bounds v) st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl
public theorem commitState_set_num_irred {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_num_irred v) vs :=
  commitState_hdr_simple st (commitHdrRel_set_num_irred (commitHdrRel_refl h) v)
    (factorHdrBounds_set_num_irred st.bounds v) st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl
public theorem commitState_set_bva_cnt {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_bva_cnt v) vs :=
  commitState_hdr_simple st (commitHdrRel_set_bva_cnt (commitHdrRel_refl h) v)
    (factorHdrBounds_set_bva_cnt st.bounds v) st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl

public theorem commitState_set_inconsistent {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (huns : (Ref.cnfOfClauses F_cur).Unsat) :
    CommitState F0 F_cur h0 vs0 (h.set_inconsistent 1#64) vs :=
  have hr' := commitHdrRel_set_inconsistent (commitHdrRel_refl h) 1#64
  ⟨commitHdrRel_trans st.rel hr', factorHdrBounds_set_inconsistent st.bounds 1#64,
    arrLensOk_of_commitRel hr' st.lens fun _ _ => rfl,
    factorWitnessInv_set_inc st.wit huns, st.nodup, mrkZero_hdr hr' st.mrk,
    st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le⟩

public theorem commitState_defrag {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hw : WatchHdrBounds (defragHdr h wlen'))
    (hl : ArrLensOk (defragHdr h wlen') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (defragHdr h wlen').cur_vars.toNat
      (defragHdr h wlen').wlen.toNat wvec' wstk') (hpres : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    CommitState F0 F_cur h0 vs0 (defragHdr h wlen')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  have hr' := commitHdrRel_defragHdr (commitHdrRel_refl h) wlen'
  ⟨commitHdrRel_trans st.rel hr',
    factorHdrBounds_of_watch st.bounds hr' hw st.bounds.arena_len_le st.bounds.trail_end_le
      st.bounds.propagated_le,
    hl, factorWitnessInv_update_watches st.wit st.wit.cur_level_zero rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl (factorWatchesInv_of_defrag st.wit.watches hlay hpres),
    st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le⟩

private theorem getD0_of_getD1_8 {xs : List (BitVec 8)} {i : Nat}
    (h : xs[i]?.getD 1#8 = 0#8) : xs[i]?.getD 0#8 = 0#8 := by
  cases hx : xs[i]? <;> simp_all

private theorem getD0_of_getD1_32 {xs : List (BitVec 32)} {i : Nat}
    (h : xs[i]?.getD 1#32 = 0#32) : xs[i]?.getD 0#32 = 0#32 := by
  cases hx : xs[i]? <;> simp_all

private theorem dimacsBound_val : Ref.dimacsBound = 268435456 := rfl

public theorem commitState_init_fresh {F0 : Std.Sat.CNF Nat} {F_cur F_cur' : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (hcv_lt : h.cur_vars.toNat < h.max_vars.toNat) {unass' hl' qf' ql' : BitVec 64}
    (hlens' : ArrLensOk
      (((((h.set_cur_vars (h.cur_vars + 1#64)).set_unassigned unass').set_heap_len hl').set_q_first
        qf').set_q_last ql') factorCommitArrs vs')
    (hother : ∀ a ∈ factorCommitArrs, ¬ a ∈ factorInitFreshArrs → vs'.get a = vs.get a)
    (hv0 : vs'.values[2 * h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hv1 : vs'.values[2 * h.cur_vars.toNat + 1]?.getD 1#8 = 0#8)
    (hv_old : ∀ l < vs.values.length, l / 2 ≠ h.cur_vars.toNat → vs'.values[l]? = vs.values[l]?)
    (hm_new : vs'.mark[h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hm_old : ∀ v < vs.mark.length, v ≠ h.cur_vars.toNat → vs'.mark[v]? = vs.mark[v]?)
    (hlv_old : ∀ v < vs.level.length, v ≠ h.cur_vars.toNat → vs'.level[v]? = vs.level[v]?)
    (hrsn_old : ∀ v < vs.reason.length, v ≠ h.cur_vars.toNat → vs'.reason[v]? = vs.reason[v]?)
    (hwv_new : ∀ k < 4, vs'.watch_vec[4 * h.cur_vars.toNat + k]?.getD 1#32 = 0#32)
    (hwv_old : ∀ i < vs.watch_vec.length,
      i / 4 ≠ h.cur_vars.toNat → vs'.watch_vec[i]? = vs.watch_vec[i]?)
    (hext : Ref.ExtUnsatSound F0 (h.cur_vars.toNat + 1) F_cur')
    (hent : (Ref.cnfOfClauses F_cur').Entails (Ref.cnfOfClauses F_cur)) :
    CommitState F0 F_cur' h0 vs0
      (((((h.set_cur_vars (h.cur_vars + 1#64)).set_unassigned unass').set_heap_len
        hl').set_q_first qf').set_q_last ql') vs' := by
  let h1 := h.set_cur_vars (h.cur_vars + 1#64)
  let h' := (((h1.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql'
  have hmv_lt := st.bounds.max_vars_lt; rw [dimacsBound_val] at hmv_lt
  have hcv1 : h1.cur_vars.toNat = h.cur_vars.toNat + 1 := by
    simp only [h1, FullHdr.set_cur_vars, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by have : (1#64 : BitVec 64).toNat = 1 := rfl; omega)
  have hcv' : h'.cur_vars.toNat = h.cur_vars.toNat + 1 := hcv1
  have hr1 : CommitHdrRel h h1 := commitHdrRel_set_cur_vars (commitHdrRel_refl h) _
  have hr' : CommitHdrRel h h' := commitHdrRel_initFresh hr1 unass' hl' qf' ql'
  have hb' : FactorHdrBounds h' := factorHdrBounds_initFresh (factorHdrBounds_set_cur_vars_le
    st.bounds (by change h.cur_vars.toNat ≤ h1.cur_vars.toNat; rw [hcv1]; omega)
    (by change h1.cur_vars.toNat ≤ h.max_vars.toNat; rw [hcv1]; exact hcv_lt)) _ _ _ _
  have har : vs'.arena = vs.arena := hother .arena (by decide) (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hother .watch_stk (by decide) (by decide)
  have htr : vs'.trail = vs.trail := hother .trail (by decide) (by decide)
  have htp : vs'.trail_pos = vs.trail_pos := hother .trail_pos (by decide) (by decide)
  have ⟨hvlen, hmlen, hlvlen, hrsnlen, hwvlen⟩ : vs.values.length = 2 * h.max_vars.toNat ∧
      vs.mark.length = h.max_vars.toNat ∧ vs.level.length = h.max_vars.toNat ∧
      vs.reason.length = h.max_vars.toNat ∧ vs.watch_vec.length = 4 * h.max_vars.toNat :=
    ⟨st.lens .values (by decide), st.lens .mark (by decide), st.lens .level (by decide),
      st.lens .reason (by decide), st.lens .watch_vec (by decide)⟩
  have hwit_mid := factorWitnessInv_init_fresh_var (h' := h')
    (vs' := { vs' with level := vs.level, reason := vs.reason }) st.wit st.wit.cur_level_zero hcv'
    rfl rfl rfl rfl (by rw [hcv']; exact hext) hent har hws htr rfl htp rfl hv0 hv1
    (fun l hl => hv_old l (by omega) (by omega)) hwv_new
    (fun i hi => hwv_old i (by omega) (by omega))
  have hwit' : FactorWitnessInv F0 F_cur' h' vs' := ⟨hwit_mid.cur_level_zero, hwit_mid.ext_sound,
    hwit_mid.inconsistent_sound, hwit_mid.arena, hwit_mid.watches, hwit_mid.trail_lits_lt,
    hwit_mid.trail_vars_nodup, hwit_mid.vals_domain, hwit_mid.vals_true_iff,
    hwit_mid.vals_false_iff,
    fun i hi => by
      have htl := st.wit.trail_lits_lt i hi
      rw [htr, hlv_old _ (by omega) (by omega)]; exact st.wit.lvl_zero i hi,
    hwit_mid.level0_sound, hwit_mid.trail_pos_inv, fun i hi => by
      have htl := st.wit.trail_lits_lt i hi
      rw [htr, hrsn_old _ (by omega) (by omega)]; exact st.wit.level0_rsn_none i hi,
    hwit_mid.srch_ok⟩
  refine ⟨commitHdrRel_trans st.rel hr', hb', hlens', hwit', by rw [har]; exact st.nodup,
    fun v hv => by
      have hv0 : v < h.max_vars.toNat := by rwa [← commitHdrRel_max_vars hr']
      by_cases hveq : v = h.cur_vars.toNat
      · subst hveq; exact getD0_of_getD1_8 hm_new
      · rw [hm_old v (by omega) hveq]; exact st.mrk v hv0,
    st.dense, by have := st.cv_le; change h0.cur_vars.toNat ≤ h'.cur_vars.toNat; rw [hcv']; omega,
    st.al_le, by rw [har]; exact st.refs_mono, st.te_le⟩

public theorem commitState_assignLvl0 {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit : BitVec 32} (hb' : FactorHdrBounds (assignHdrSet h lit vs.flags 0#32))
    (hl' : ArrLensOk (assignHdrSet h lit vs.flags 0#32) factorCommitArrs vs')
    (hwit' : FactorWitnessInv F0 F_cur (assignHdrSet h lit vs.flags 0#32) vs')
    (hmrk' : MrkZero (assignHdrSet h lit vs.flags 0#32) vs')
    (hother : ∀ a ∈ factorCommitArrs, ¬ a ∈ factorAssignArrs → vs'.get a = vs.get a) :
    CommitState F0 F_cur h0 vs0 (assignHdrSet h lit vs.flags 0#32) vs' := by
  let h' := assignHdrSet h lit vs.flags 0#32
  have hr' : CommitHdrRel h h' := commitHdrRel_assignHdrSet (commitHdrRel_refl h) lit vs.flags 0#32
  have har : vs'.arena = vs.arena := hother .arena (by decide) (by decide)
  have hte_lt64 : h.trail_end.toNat + 1 < 2 ^ 64 := by
    have := st.bounds.trail_end_le; have hcv_le_mv := st.bounds.cur_vars_le
    have hmv_lt := st.bounds.max_vars_lt; rw [dimacsBound_val] at hmv_lt; omega
  have h1_64 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hte' : h'.trail_end.toNat = h.trail_end.toNat + 1 := by
    simp only [h', assignHdrSet, FullHdr.set_trail_end, FullHdr.set_unassigned,
      FullHdr.set_unflushed, BitVec.toNat_add, h1_64]
    exact Nat.mod_eq_of_lt hte_lt64
  have hte_ge : h0.trail_end.toNat ≤ h'.trail_end.toNat := by have := st.te_le; rw [hte']; omega
  refine ⟨commitHdrRel_trans st.rel hr', hb', hl', hwit', by rw [har]; exact st.nodup,
    hmrk', st.dense, st.cv_le, st.al_le, by rw [har]; exact st.refs_mono, hte_ge⟩

private theorem commitState_of_watches {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hwat' : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      vs.arena wvec' wstk') :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  let hr' := commitHdrRel_pushWatchHdr (commitHdrRel_refl h) wlen' wu'
  have hwt : FactorWitnessInv F0 F_cur (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
    factorWitnessInv_update_watches st.wit (by cases h; exact st.wit.cur_level_zero)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by cases h; exact hwat')
  ⟨commitHdrRel_trans st.rel hr', factorHdrBounds_of_watch st.bounds hr' hw
    (by cases h; exact st.bounds.arena_len_le) (by cases h; exact st.bounds.trail_end_le)
    (by cases h; exact st.bounds.propagated_le), hl, hwt, st.nodup, mrkZero_hdr hr' st.mrk,
    st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le⟩

public theorem commitState_push_bin {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit w0 : BitVec 32} {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (pushWatchHdr h wlen' wu').cur_vars.toNat
      (pushWatchHdr h wlen' wu').wlen.toNat wvec' wstk') (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsz' : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 1)
    (hold : ∀ k < watchSize vs.watch_vec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hnew : wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  commitState_of_watches st hw hl (factorWatchesInv_push_bin st.wit.watches (by
    have := st.bounds.wlen_le
    have hstk : vs.watch_stk.length = h.wcap.toNat := st.lens .watch_stk (by decide); omega)
    (by cases h; exact hlay) hlit hother hsz' hold hnew hbin hne hlt hent)

public theorem commitState_push_occ {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit cr : BitVec 32} {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (pushWatchHdr h wlen' wu').cur_vars.toNat
      (pushWatchHdr h wlen' wu').wlen.toNat wvec' wstk') (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsz' : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 1)
    (hold : ∀ k < watchSize vs.watch_vec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hnew : wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some cr)
    (hnb : (cr &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 2 ^ 31)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  commitState_of_watches st hw hl (factorWatchesInv_push_occ st.wit.watches (by
    have := st.bounds.wlen_le
    have hstk : vs.watch_stk.length = h.wcap.toNat := st.lens .watch_stk (by decide); omega)
    (by cases h; exact hlay) hlit hother hsz' hold hnew hnb hlt href)

public theorem commitState_push_fail {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit : BitVec 32} {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (pushWatchHdr h wlen' wu').cur_vars.toNat
      (pushWatchHdr h wlen' wu').wlen.toNat wvec' wstk')
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsame : lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
      ∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  commitState_of_watches st hw hl (factorWatchesInv_of_defrag st.wit.watches
    (by cases h; exact hlay) fun l hl_lt => by
      by_cases hle : l = lit.toNat
      · subst hle; exact hsame hl_lt
      · exact hother l hl_lt hle)

public theorem commitState_append_clause {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {len : Nat} (hlen3 : 3 ≤ len) {ar' : List (BitVec 32)} {al' : BitVec 64}
    (hal_le_cap : al'.toNat ≤ h.arena_cap.toNat)
    (hal_eq : al'.toNat = h.arena_len.toNat + 3 + len) (har_len : ar'.length = vs.arena.length)
    (htmp_len : len ≤ vs.tmp_lits.length)
    (hlits_lt : ∀ l ∈ List.map BitVec.toNat (List.take len vs.tmp_lits), l < 2 * h.cur_vars.toNat)
    (hnd : (List.map (fun x => x.toNat / 2) (List.take len vs.tmp_lits)).Nodup)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause (List.map BitVec.toNat (List.take len vs.tmp_lits))))
    (hpref : ∀ i < h.arena_len.toNat, ar'[i]? = vs.arena[i]?)
    (hnshrk : ar'[h.arena_len.toNat]?.getD 0#32 &&& 0x00800000#32 = 0#32)
    (hngarb : ar'[h.arena_len.toNat]?.getD 0#32 &&& 0x00080000#32 = 0#32)
    (hsrch_slot : (ar'[h.arena_len.toNat + 1]?.getD 0#32).toNat = 2)
    (hsz : (ar'[h.arena_len.toNat + 2]?.getD 0#32).toNat = len)
    (hlits_ar : ∀ i < len, ar'[h.arena_len.toNat + 3 + i]? = vs.tmp_lits[i]?) :
    CommitState F0 F_cur h0 vs0 (h.set_arena_len al') (vs.set .arena ar') ∧
      h.arena_len.toNat ∈ arenaClauseRefs ar' al'.toNat ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ∈ arenaClauseRefs ar' al'.toNat) := by
  have har_len_vs : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
  have har_vs : h.arena_len.toNat ≤ vs.arena.length := by have := st.bounds.arena_len_le; omega
  have ha := factorWitnessInv_append_clause st.wit har_vs hlen3 (by omega) htmp_len hlits_lt hnd
    hent hpref hnshrk hngarb hsrch_slot hsz hlits_ar hal_eq
  have hr' := commitHdrRel_set_arena_len (commitHdrRel_refl h) al'
  have hrefs_ext : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs ar' al'.toNat := fun r hr => by rw [ha.1]; exact List.mem_append_left _ hr
  refine ⟨⟨commitHdrRel_trans st.rel hr', factorHdrBounds_of_rel st.bounds hr'
      st.bounds.cur_vars_le hal_le_cap st.bounds.wlen_le st.bounds.trail_end_le
      st.bounds.propagated_le, arrLensOk_set_same_len st.lens har_len, ha.2.2.2.2.1,
      ha.2.2.2.2.2 st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le,
      by have := st.al_le; simp only [FullHdr.set_arena_len]; omega,
      arenaClauseRefs_mono_trans st.refs_mono hrefs_ext, st.te_le⟩,
    by rw [ha.1]; exact List.mem_append_right _ (List.mem_singleton_self _), hrefs_ext⟩

public theorem commitState_unwatch {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64}
    (hl : ArrLensOk (h.set_wusable wu') factorCommitArrs
      ((vs.set .watch_vec wvec').set .watch_stk wstk'))
    (hpres : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk →
      FactorWatchesInv F_cur (h.set_wusable wu').cur_vars.toNat h.arena_len.toNat
        (h.set_wusable wu').wlen.toNat vs.arena wvec' wstk') :
    CommitState F0 F_cur h0 vs0 (h.set_wusable wu')
      ((vs.set .watch_vec wvec').set .watch_stk wstk') :=
  have hr' := commitHdrRel_set_wusable (commitHdrRel_refl h) wu'
  have hb' := factorHdrBounds_of_rel st.bounds hr' st.bounds.cur_vars_le st.bounds.arena_len_le
    st.bounds.wlen_le st.bounds.trail_end_le st.bounds.propagated_le
  ⟨commitHdrRel_trans st.rel hr', hb', hl, factorWitnessInv_update_watches st.wit
    st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hpres st.wit.watches),
    st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le⟩

public theorem commitState_mark_garb {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {cref : Nat} (hcref : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 524288#32)
    CommitState F0 F_cur h0 vs0 (h.set_arena_garbage ag') (vs.set .arena ar') ∧
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat := by
  have har_len_vs : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
  have hm := factorWitnessInv_mark_garb (by have := st.bounds.arena_len_le; omega) st.wit hcref ag'
  have hr' := commitHdrRel_set_arena_garbage (commitHdrRel_refl h) ag'
  have hlens' : ArrLensOk (h.set_arena_garbage ag') factorCommitArrs
      (vs.set .arena (vs.arena.set cref (arenaHdr vs.arena cref ||| 524288#32))) :=
    arrLensOk_of_commitRel hr' (arrLensOk_set_same_len st.lens (List.length_set ..))
      (fun _ _ => rfl)
  refine ⟨⟨commitHdrRel_trans st.rel hr', factorHdrBounds_set_arena_garbage st.bounds ag',
    hlens', hm.2.1, hm.2.2 st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le, st.al_le,
    fun r hr => by
      simp only [FullHdr.set_arena_garbage, ArrVals.set]; rw [hm.1]; exact st.refs_mono r hr,
    st.te_le⟩, hm.1⟩

public theorem commitState_to_Q {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {best_k : BitVec 32}
    {m : Mem 64} {R : Mem 64 → Prop} {Q : (Bool × PUnit) → Mem 64 → Prop}
    (st : CommitState F0 F_cur h0 vs0 h vs) (ok : Bool) (hok : ok = true →
      h.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧ FactorBvaCommittedOk h vs best_k.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m) (hQ : ∀ (ok : Bool)
      (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' rsz' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' best_k.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) m := by
  have heq := st.rel; dsimp only [CommitHdrRel] at heq
  have h' := hQ ok h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end h.unassigned
    h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent h.oom
    h.bva_cnt h.res_sz vs m
  rw [← heq] at h'; exact h' st.bounds st.lens ⟨F_cur, st.wit⟩ st.nodup st.mrk st.dense st.cv_le
    st.al_le st.refs_mono st.te_le hok hm

public abbrev cwU {rs : List Ty} {t1 t2 : Ty} (op : OpCode [t1] [t2]) (a : Arg Val t1)
    (k : Val t2 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { code := op, args := (a, ()) } fun r => k r.1

public abbrev cwB {rs : List Ty} {t1 t2 t3 : Ty} (op : OpCode [t1, t2] [t3]) (a : Arg Val t1)
    (b : Arg Val t2) (k : Val t3 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { code := op, args := (a, b, ()) } fun r => k r.1

public abbrev cwFld {rs : List Ty} {t : Ty} (hp : Val i64) (off : BitVec 64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i64) (.var hp) (.imm off) fun p => .load t (.var p) k

public abbrev cwIdx32Ptr {rs : List Ty} (ptr idx : Val i64) (k : Val i64 → Expr Val Cont rs) :
    Expr Val Cont rs :=
  cwB (.mul i64) (.var idx) (.imm 4#64) fun m => cwB (.add i64) (.var ptr) (.var m) k

public abbrev cwZIdx32Ptr {rs : List Ty} (ptr : Val i64) (idx : Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var idx) fun z => cwIdx32Ptr ptr z k

public abbrev cwIdx32 {rs : List Ty} (ptr idx : Val i64) (k : Val i32 → Expr Val Cont rs) :
    Expr Val Cont rs :=
  cwIdx32Ptr ptr idx fun p => .load i32 (.var p) k

public abbrev cwSetFld {rs : List Ty} {t : Ty} (hp : Val i64) (off : BitVec 64) (v : Arg Val t)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i64) (.var hp) (.imm off) fun p => .store v (.var p) k

public abbrev cwZIdx32 {rs : List Ty} (ptr : Val i64) (idx : Val i32)
    (k : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwZIdx32Ptr ptr idx fun p => .load i32 (.var p) k

private theorem cw_shl1_add1_lt {l : BitVec 32} {n : Nat} (hl : 2 * l.toNat + 1 < n) :
    ((BitVec.setWidth 64 l <<< BitVec.signExtend 64 1#32) + 1#64).toNat < n := by
  have hs : (BitVec.signExtend 64 1#32 : BitVec 64) = 1#64 := by decide
  rw [hs, BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have := l.isLt; have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem cw_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add]; change (a.toNat + 1) % 2 ^ 32 = a.toNat + 1; omega

private theorem cw_add32_2 {a : BitVec 32} (h : a.toNat + 2 < 2 ^ 32) :
    (a + 2#32).toNat = a.toNat + 2 := by
  simp only [BitVec.toNat_add]; change (a.toNat + 2) % 2 ^ 32 = a.toNat + 2; omega

private theorem cw_sub32_1 {a : BitVec 32} (h : 0 < a.toNat) :
    (a - 1#32).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub]; change (2 ^ 32 - 1 + a.toNat) % 2 ^ 32 = a.toNat - 1; have := a.isLt; omega

private theorem cw_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem cw_mul32_c (c : Nat) {a : BitVec 32} (hc : c < 2 ^ 32) (h : c * a.toNat < 2 ^ 32) :
    (BitVec.ofNat 32 c * a).toNat = c * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

private theorem cw_ar_off (cref j : BitVec 32) :
    ((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat =
      cref.toNat + 3 + j.toNat := by
  have := cref.isLt; have := j.isLt; have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h3,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem take_one_set_zero {α : Type} (xs : List α) (v : α) (h : 0 < xs.length) :
    List.take 1 (xs.set 0 v) = [v] := by
  cases xs with | nil => simp at h | cons _ _ => simp

private theorem cw_u32_copy_addr (ar_p ncr : BitVec 64) (k : BitVec 32) :
    ar_p + (ncr + 3#64) * 4#64 + BitVec.setWidth 64 k * 4#64 =
      ar_p + BitVec.ofNat 64 (4 * (ncr.toNat + 3 + k.toNat)) := by
  have h := u64_copy_addr_eq ar_p (off := ncr.toNat) (k := k.toNat) k.isLt
  have h0 : BitVec.signExtend 64 0#32 * 8#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero, BitVec.ofNat_toNat, BitVec.ofNat_toNat] at h; exact h

public abbrev largeWatchWeightBranchExpr {rs : List Ty} (zc : Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64]]) (fun _ => .cons k .nil) fun Js =>
    cwB (.cmp .eq i64) (.var zc) (.imm 0#64) fun c0 => .jnz (.var c0) (.jump Js.1 (.imm 2#64, ()))
      (.group (sig := [[i64]]) (fun _ => .cons (fun r => .jump Js.1 (.var r.1, ())) .nil)
        fun J1 => cwB (.cmp .eq i64) (.var zc) (.imm 1#64) fun c1 =>
          .jnz (.var c1) (.jump J1.1 (.imm 3#64, ()))
            (cwU (.sext 32 64) (.imm 1#32) fun s2 =>
             cwB (.shl i64) (.var zc) (.var s2) fun sh2 => .jump J1.1 (.var sh2, ())))

public abbrev cwPrecheckSc {rs : List Ty} (wv : Val i64) (l : Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var l) fun z => cwU (.sext 32 64) (.imm 1#32) fun s =>
  cwB (.shl i64) (.var z) (.var s) fun a => cwB (.add i64) (.var a) (.imm 1#64) fun a2 =>
  cwIdx32 wv a2 fun c => cwU (.zext 32 64) (.var c) k

public abbrev largeWatchWeightExpr {rs : List Ty} (wv : Val i64) (l : Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwPrecheckSc wv l fun zc => largeWatchWeightBranchExpr zc (fun r => k r.1)

private theorem large_watch_weight_branch {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (zc : Val i64) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ w : Val i64, wp Γ Q X (k (w, ())) m) :
    wp Γ Q X (largeWatchWeightBranchExpr zc k) m := by
  have heta : k = fun r => (fun w => k (w, ())) r.1 := funext fun ⟨w, ⟨⟩⟩ => rfl
  unfold largeWatchWeightBranchExpr; rw [heta]
  refine wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
  · intro _ w m1 hm1; subst hm1; rw [Blocks.get_here]; exact hk w
  · intro Js hJs
    sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          refine wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
          · intro _ w m1 hm1; subst m1; rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => rfl
          · intro J1 hJ1; sym => fsteps_nogrp <;> (ftactic => rfl)

public abbrev largePrecheckExpr {rs : List Ty} (hp wv ar : Val i64)
    (fvLit0 cref len f_bk : Val i32) (defr_b : Val Ty.bool)
    (cont : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[Ty.bool]]) (fun _ => .cons (fun d => cont d.1) .nil) fun J9 =>
    .jnz (.var defr_b) (.jump J9.1 (.var defr_b, ()))
      (cwFld hp 56#64 fun wl => cwFld hp 464#64 fun wu => cwFld hp 40#64 fun wc =>
       cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun l1 => largeWatchWeightExpr wv l1 fun w0 =>
       .group (sig := [[i64, i32]]) (fun Jw => .cons (fun st =>
         cwB (.cmp .ult i32) (.var st.2.1) (.var len) fun clt => .jnz (.var clt)
           (cwU (.zext 32 64) (.var cref) fun zc => cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
            cwU (.zext 32 64) (.var st.2.1) fun zj => cwB (.add i64) (.var zc3) (.var zj) fun ai =>
            cwIdx32 ar ai fun lit => .group (sig := [[i64]]) (fun _ => .cons (fun nw =>
              cwB (.add i32) (.var st.2.1) (.imm 1#32) fun j1 =>
              .jump Jw.1 (.var nw.1, .var j1, ())) .nil) fun Jin =>
            cwB (.cmp .ne i32) (.var lit) (.var f_bk) fun cne =>
            .jnz (.var cne) (largeWatchWeightExpr wv lit fun sl =>
              cwB (.add i64) (.var st.1) (.var sl) fun nw => .jump Jin.1 (.var nw, ()))
              (.jump Jin.1 (.var st.1, ())))
           (.group (sig := [[Ty.bool]]) (fun _ => .cons (fun d => .jump J9.1 (.var d.1, ())) .nil)
             fun J12 => cwB (.cmp .eq i64) (.var wl) (.imm 0#64) fun cu0 =>
             .jnz (.var cu0) (.jump J12.1 (.imm true, ()))
               (cwB (.cmp .ult i64) (.var wc) (.var wl) fun clu =>
                .jnz (.var clu) (.jump J12.1 (.imm true, ()))
                  (cwB (.add i64) (.var wl) (.var st.1) fun us =>
                   cwB (.cmp .ugt i64) (.var us) (.var wc) fun cgt =>
                   .jnz (.var cgt) (.jump J12.1 (.imm true, ()))
                     (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                        cwB (.add i64) (.var wu) (.var st.1) fun ls =>
                        cwB (.mul i64) (.var ls) (.imm 4#64) fun ls4 =>
                        cwB (.mul i64) (.var wl) (.imm 3#64) fun wl3 =>
                        cwB (.cmp .uge i64) (.var ls4) (.var wl3) fun cm =>
                        .jnz (.var cm) (.jump J12.1 (.imm true, ()))
                          (.jump J12.1 (.var defr_b, ()))) .nil) fun Jchk =>
                        cwB (.add i64) (.var wl) (.var st.1) fun us2 =>
                        cwB (.cmp .ugt i64) (.var us2) (.imm 262144#64) fun cbig =>
                        .jnz (.var cbig) (.jump Jchk.1 ())
                          (cwB (.add i64) (.var wl) (.var st.1) fun us3 =>
                           cwB (.mul i64) (.var us3) (.imm 4#64) fun us4 =>
                           cwB (.mul i64) (.var wc) (.imm 3#64) fun wc3 =>
                           cwB (.cmp .uge i64) (.var us4) (.var wc3) fun cuge =>
                           .jnz (.var cuge) (.jump Jchk.1 ()) (.jump J12.1 (.var defr_b, ()))))))))
         .nil) fun Jw => .jump Jw.1 (.var w0, .imm 0#32, ()))

public theorem large_watch_precheck {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp : Val i64} {h : FullHdr} {wv ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {fvLit0 cref len f_bk : Val i32} {defr_b : Val Ty.bool}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wv ⋆ array (t := i32) h.arena ar ⋆ R) m)
    (hfv : (fvLit0 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwv_len : wv.length = 4 * h.max_vars.toNat)
    (hcr_bd : cref.toNat + 3 + len.toNat ≤ ar.length) (hlits : ∀ j : Nat, j < len.toNat →
      (ar[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    {cont : Val Ty.bool → Expr Val Cont rs} (hcont : ∀ d : Bool, wp Γ Q X (cont d) m) :
    wp Γ Q X (largePrecheckExpr hp h.watch_vec h.arena fvLit0 cref len f_bk defr_b cont) m := by
  unfold largePrecheckExpr
  refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
  · intro _ d m1 hm1; subst m1; rw [Blocks.get_here]; exact hcont d
  · intro J9 hJ9
    have hi0 := cw_shl1_add1_lt (l := fvLit0 ^^^ 1#32) (n := wv.length) (by rw [hwv_len]; omega)
    sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          refine large_watch_weight_branch _ fun w0 => ?_; dsimp only
          refine wp_while_state (fun st : BitVec 64 × BitVec 32 => (st.1, st.2, ()))
            (fun st => len.toNat - st.2.toNat) (fun (_, j) m1 => j.toNat ≤ len.toNat ∧ m1 = m)
            (fun Jw hJw => hJw (w0, 0#32) m ⟨Nat.zero_le _, rfl⟩) ?_
          intro L ⟨wadd, j⟩ m1 ⟨hj_le, hm1⟩ hL; subst m1; rw [Blocks.get_here]; dsimp only
          by_cases hj : j.toNat < len.toNat
          · have ha_eq := cw_ar_off cref j
            have ha_idx : ((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat <
                ar.length := by rw [ha_eq]; omega
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := cw_add32_1 (by have := len.isLt; omega)
            have hlit_lt := hlits j.toNat hj
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
                  · intro _ nw m1 hm1; subst m1; rw [Blocks.get_here]
                    sym => fsteps_nogrp; ftactic =>
                      exact hL (nw, j + 1#32) m (by dsimp only; rw [hj1]; omega)
                        ⟨by rw [hj1]; omega, rfl⟩
                  · intro Jin hJin
                    have hlit_nat : ar[((BitVec.setWidth 64 cref + 3#64) +
                        BitVec.setWidth 64 j).toNat].toNat < 2 * h.cur_vars.toNat := by
                      simpa [ha_eq, List.getElem?_eq_getElem (by omega :
                        cref.toNat + 3 + j.toNat < ar.length)] using hlit_lt
                    have hi1 := cw_shl1_add1_lt
                      (l := ar[((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat])
                      (n := wv.length) (by rw [hwv_len]; omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine large_watch_weight_branch _ fun sl => ?_
                          dsimp only; sym => fsteps_nogrp; ftactic => rfl
                      · ftactic => rfl
          · have hc : j.ult len = false := by simp [BitVec.ult]; omega
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
              · intro _ d m2 hm2; rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hm2
              · intro J12 hJ12; sym => fsteps_nogrp <;> ftactic => first | rfl |
                  refine wp_join0 (fun m1 => m1 = m)
                    (fun _ m1 hm1 => by subst m1; rw [Blocks.get_here]; sym =>
                      fsteps_nogrp <;> ftactic => first | rfl | exact hJ12 _ m rfl)
                    (fun _ _ => by
                      sym => fsteps_nogrp <;> ftactic => first | rfl | exact hJ12 _ m rfl)

public abbrev largeTmpCopyExpr {rs : List Ty} (ar tl_p : Val i64) (fvLit0 cref len f_bk : Val i32)
    (cont : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.sext 32 64) (.imm 0#32) fun z0 => cwB (.mul i64) (.var z0) (.imm 4#64) fun o0 =>
  cwB (.add i64) (.var tl_p) (.var o0) fun p0 => cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun l1 =>
  .store (.var l1) (.var p0) (.group (sig := [[i32, i32]]) (fun Jc => .cons (fun st =>
    cwB (.cmp .ult i32) (.var st.2.1) (.var len) fun clt => .jnz (.var clt)
      (cwU (.zext 32 64) (.var cref) fun zc => cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
       cwU (.zext 32 64) (.var st.2.1) fun zj =>
       cwB (.add i64) (.var zc3) (.var zj) fun aidx => cwIdx32 ar aidx fun lit =>
       .group (sig := [[i32]]) (fun _ => .cons (fun nl =>
         cwB (.add i32) (.var st.2.1) (.imm 1#32) fun j1 =>
         .jump Jc.1 (.var nl.1, .var j1, ())) .nil) fun Jin =>
       cwB (.cmp .ne i32) (.var lit) (.var f_bk) fun cne => .jnz (.var cne)
         (cwZIdx32Ptr tl_p st.1 fun dp => .store (.var lit) (.var dp)
           (cwB (.add i32) (.var st.1) (.imm 1#32) fun nl1 => .jump Jin.1 (.var nl1, ())))
         (.jump Jin.1 (.var st.1, ())))
      (cont st.1)) .nil) fun Jc => .jump Jc.1 (.imm 1#32, .imm 0#32, ()))

public theorem large_tmp_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ar_p tl_p : Val i64} {ar tl : List (BitVec 32)} {R : Mem 64 → Prop}
    {fvLit0 cref len f_bk : Val i32}
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl ⋆ R) m)
    (hcr_bd : cref.toNat + 3 + len.toNat ≤ ar.length) (htl_bd : len.toNat < tl.length)
    (htl_u32 : tl.length < 2 ^ 32) {cont : Val i32 → Expr Val Cont rs}
    (hcont : ∀ (new_len : Val i32) (tl' : List (BitVec 32)) (m' : Mem 64),
      tl'.length = tl.length →
      new_len.toNat = 1 + (tmpFilter ar cref.toNat f_bk len.toNat).length →
      new_len.toNat ≤ tl'.length →
      List.take new_len.toNat tl' = (fvLit0 ^^^ 1#32) :: tmpFilter ar cref.toNat f_bk len.toNat →
      (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl' ⋆ R) m' →
      wp Γ Q X (cont new_len) m') :
    wp Γ Q X (largeTmpCopyExpr ar_p tl_p fvLit0 cref len f_bk cont) m := by
  unfold largeTmpCopyExpr
  have ha0 : tl_p + BitVec.signExtend 64 0#32 * 4#64 = tl_p + 0#64 := by
    rw [show BitVec.signExtend 64 0#32 * 4#64 = 0#64 by decide]
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_state (fun st : BitVec 32 × BitVec 32 × List (BitVec 32) => (st.1, st.2.1, ()))
      (fun st => len.toNat - st.2.1.toNat) (fun (nl, j, tl1) m1 => j.toNat ≤ len.toNat ∧
        tl1.length = tl.length ∧ nl.toNat = 1 + (tmpFilter ar cref.toNat f_bk j.toNat).length ∧
        nl.toNat ≤ 1 + j.toNat ∧ List.take nl.toNat tl1 = (fvLit0 ^^^ 1#32) ::
          tmpFilter ar cref.toNat f_bk j.toNat ∧
        (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl1 ⋆ R) m1)
      (fun Jc hJc => hJc (1#32, 0#32, tl.set 0 (fvLit0 ^^^ 1#32)) _ ⟨Nat.zero_le _, by simp,
        by change 1 = 1 + (tmpFilter ar cref.toNat f_bk 0).length; simp [tmpFilter],
        by change 1 ≤ 1 + 0; omega, take_one_set_zero tl (fvLit0 ^^^ 1#32) (by omega),
        by framecalc⟩) ?_
    intro L ⟨nl, j, tl1⟩ m1 ⟨hj_le, htl1_len, hnl_eq, hnl_le, htake, hm1⟩ hL
    rw [Blocks.get_here]; dsimp only
    by_cases hj : j.toNat < len.toNat
    · have ha_eq := cw_ar_off cref j
      have ha_idx : ((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat < ar.length :=
        by rw [ha_eq]; omega
      have hj1 : (j + 1#32).toNat = j.toNat + 1 := cw_add32_1 (by have := len.isLt; omega)
      have hnl_lt : nl.toNat < tl1.length := by omega
      have hnl1 : (nl + 1#32).toNat = nl.toNat + 1 := cw_add32_1 (by have := htl_u32; omega)
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
          (fun (nl', tl2) m2 => tl2.length = tl.length ∧
            nl'.toNat = 1 + (tmpFilter ar cref.toNat f_bk (j.toNat + 1)).length ∧
            nl'.toNat ≤ 1 + (j.toNat + 1) ∧ List.take nl'.toNat tl2 =
              (fvLit0 ^^^ 1#32) :: tmpFilter ar cref.toNat f_bk (j.toNat + 1) ∧
            (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl2 ⋆ R) m2)
          (fun _ ⟨nl', tl2⟩ m2 ⟨hl2, hnl'eq, hnl'le, htk2, hm2⟩ => by
            rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic =>
              refine hL (nl', j + 1#32, tl2) m2 (by dsimp only; rw [hj1]; omega)
                ⟨by rw [hj1]; omega, hl2, by rw [hj1]; exact hnl'eq,
                  by rw [hj1]; exact hnl'le, by rw [hj1]; exact htk2, hm2⟩)
          fun Jin hJin => by
            have hget : ar[((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat] =
                ar[cref.toNat + 3 + j.toNat]?.getD 0#32 := by
              simp only [ha_eq, List.getElem?_eq_getElem (by omega :
                cref.toNat + 3 + j.toNat < ar.length), Option.getD_some]
            by_cases hfeq : ar[cref.toNat + 3 + j.toNat]?.getD 0#32 = f_bk
            · have htf := tmpFilter_succ_eq hfeq; sym => fsteps_nogrp; ftactic =>
                exact hJin (nl, tl1) m1 ⟨htl1_len, by rw [htf]; exact hnl_eq, by omega,
                  by rw [htf]; exact htake, hm1⟩
            · have htf := tmpFilter_succ_ne hfeq
              have htk' : List.take (nl + 1#32).toNat (tl1.set nl.toNat
                  ar[((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat]) =
                  (fvLit0 ^^^ 1#32) :: tmpFilter ar cref.toNat f_bk (j.toNat + 1) := by
                rw [hnl1, list_take_set_append hnl_lt, htake, htf, hget, List.cons_append]
              sym => fsteps_nogrp; ftactic =>
                exact hJin (nl + 1#32, tl1.set nl.toNat _) _ ⟨by simp [htl1_len], by
                  rw [hnl1, htf, List.length_append, List.length_singleton]; omega,
                  by rw [hnl1]; omega, htk', by framecalc⟩
    · have hc : j.ult len = false := by simp [BitVec.ult]; omega
      have hje : j = len := BitVec.eq_of_toNat_eq (by omega); subst hje
      sym => fsteps_nogrp; ftactic => exact hcont nl tl1 m1 htl1_len hnl_eq (by omega) htake hm1

public abbrev largeArenaCopyExpr {rs : List Ty} (ar_p tl_p ncr : Val i64) (new_len : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i64) (.var ncr) (.imm 3#64) fun n3 => cwB (.mul i64) (.var n3) (.imm 4#64) fun off =>
  cwB (.add i64) (.var ar_p) (.var off) fun dst =>
  .group (sig := [[i32]]) (fun _ => .cons (fun _ => cont) .nil) fun Jc =>
    cwB (.and i64) (.var ncr) (.imm 1#64) fun par =>
    cwB (.cmp .ne i64) (.var par) (.imm 0#64) fun is_odd => .jnz (.var is_odd)
      (.group (sig := [[i32]]) (fun J2 => .cons (fun k =>
         cwB (.add i32) (.var k.1) (.imm 2#32) fun k2 =>
         cwB (.cmp .ule i32) (.var k2) (.var new_len) fun c2 => .jnz (.var c2)
           (cwZIdx32Ptr dst k.1 fun dk => cwZIdx32Ptr tl_p k.1 fun tk =>
            cwU (.sext 32 64) (.imm 0#32) fun z0 => cwB (.mul i64) (.var z0) (.imm 8#64) fun m0 =>
            cwB (.add i64) (.var dk) (.var m0) fun dk0 =>
            cwU (.sext 32 64) (.imm 0#32) fun z1 => cwB (.mul i64) (.var z1) (.imm 8#64) fun m1 =>
            cwB (.add i64) (.var tk) (.var m1) fun tk0 =>
            .load i64 (.var tk0) fun v64 => .store (.var v64) (.var dk0)
              (cwB (.add i32) (.var k.1) (.imm 2#32) fun kn => .jump J2.1 (.var kn, ())))
           (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jc.1 (.var k.1, ())) .nil)
              fun Jt =>
              cwB (.cmp .ult i32) (.var k.1) (.var new_len) fun clt => .jnz (.var clt)
                (cwZIdx32Ptr dst k.1 fun dk => cwZIdx32 tl_p k.1 fun lv =>
                 .store (.var lv) (.var dk) (.jump Jt.1 ()))
                (.jump Jt.1 ()))) .nil) fun J2 => .jump J2.1 (.imm 0#32, ()))
      (.group (sig := [[i32]]) (fun J1 => .cons (fun k =>
         cwB (.cmp .ult i32) (.var k.1) (.var new_len) fun clt => .jnz (.var clt)
           (cwZIdx32Ptr dst k.1 fun dk => cwZIdx32 tl_p k.1 fun lv => .store (.var lv) (.var dk)
              (cwB (.add i32) (.var k.1) (.imm 1#32) fun kn => .jump J1.1 (.var kn, ())))
           (.jump Jc.1 (.var k.1, ()))) .nil) fun J1 => .jump J1.1 (.imm 0#32, ()))

private theorem cw_get_eq (xs : List (BitVec 32)) {i : Nat} (hi : i < xs.length) :
    xs[i] = xs[i]?.getD 0#32 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem cw_arenaCopy_step1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {ar_p tl_p ncr p : Val i64} {ar' ar1 tl : List (BitVec 32)} {R : Mem 64 → Prop}
    {k new_len : Val i32} {tail : Expr Val Cont rs}
    (hm : (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m)
    (hp : p = ar_p + (ncr + 3#64) * 4#64 + BitVec.setWidth 64 k * 4#64)
    (hl : ar'.length = ar1.length) (hk : k.toNat < new_len.toNat)
    (htl_bd : new_len.toNat ≤ tl.length) (hbd : ncr.toNat + 3 + new_len.toNat ≤ ar'.length)
    (_hu32 : ncr.toNat + 3 + new_len.toNat < 2 ^ 32)
    (hpfx : ∀ i, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?)
    (hcp : ∀ i, i < k.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?)
    (htail : ∀ (ar'' : List (BitVec 32)) (m2 : Mem 64), ar''.length = ar1.length →
      (∀ i, i < ncr.toNat + 3 → ar''[i]? = ar1[i]?) →
      (∀ i, i < k.toNat + 1 → ar''[ncr.toNat + 3 + i]? = tl[i]?) →
      (array (t := i32) ar_p ar'' ⋆ array (t := i32) tl_p tl ⋆ R) m2 →
      wp Γ Q X tail m2) :
    wp Γ Q X (.store (.var (t := i32) tl[k.toNat]) (.var p) tail) m := by
  have hstep := arenaCopy_set1 hl hbd hk htl_bd hpfx hcp
  have hk_tl := cw_get_eq tl (by omega : k.toNat < tl.length)
  rw [← hk_tl] at hstep
  refine wp_store_array (t := i32) (xs := ar') (by decide) (hp.trans (cw_u32_copy_addr ar_p ncr k))
    (by omega) (by framecalc) fun m2 hm2 => ?_
  dsimp only [Arg.val] at hm2
  exact htail _ m2 hstep.1 hstep.2.1 hstep.2.2 (by framecalc using hm2)

public theorem large_arena_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ar_p tl_p ncr : Val i64} {ar ar1 tl : List (BitVec 32)} {R : Mem 64 → Prop}
    {new_len : Val i32} (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl ⋆ R) m)
    (hlen_eq : ar.length = ar1.length) (hbd : ncr.toNat + 3 + new_len.toNat ≤ ar.length)
    (har_u32 : ncr.toNat + 3 + new_len.toNat < 2 ^ 32) (htl_bd : new_len.toNat ≤ tl.length)
    (hpfx : ∀ i : Nat, i < ncr.toNat + 3 → ar[i]? = ar1[i]?) {cont : Expr Val Cont rs}
    (hcont : ∀ (ar' : List (BitVec 32)) (m' : Mem 64), ar'.length = ar1.length →
      (∀ i : Nat, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?) →
      (∀ i : Nat, i < new_len.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?) →
      (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (largeArenaCopyExpr ar_p tl_p ncr new_len cont) m := by
  unfold largeArenaCopyExpr
  let inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (k, ar') m' =>
    k.toNat ≤ new_len.toNat ∧ ar'.length = ar1.length ∧
    (∀ i, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?) ∧
    (∀ i, i < k.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?) ∧
    (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m'
  refine wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
    (fun (_, ar') m' => ar'.length = ar1.length ∧ (∀ i, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?) ∧
      (∀ i, i < new_len.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?) ∧
      (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m')
    (fun _ ⟨_, ar'⟩ m' ⟨hl', hpfx', hcp', hm'⟩ => by
      rw [Blocks.get_here]; exact hcont ar' m' hl' hpfx' hcp' hm')
    fun Jc hJc => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
              (fun st => new_len.toNat - st.1.toNat) inv
              (fun J2 hJ2 => hJ2 (0#32, ar) m ⟨Nat.zero_le _, hlen_eq, hpfx,
                fun _ h => absurd h (Nat.not_lt_zero _), hm⟩) ?_
            intro L ⟨k, ar'⟩ m' ⟨hk_le, hl', hpfx', hcp', hm'⟩ hL; rw [Blocks.get_here]; dsimp only
            have had_ar : ar'.length = ar.length := hl'.trans hlen_eq.symm
            have hku : (k + 2#32).toNat = k.toNat + 2 := cw_add32_2 (by omega)
            by_cases hk2 : k.toNat + 2 ≤ new_len.toNat
            · have hk1 : k.toNat + 1 < new_len.toNat := by omega
              have hpair_ar : (ncr.toNat + 3 + k.toNat) + 1 < ar'.length := by omega
              have hpair_tl : k.toNat + 1 < tl.length := by omega
              have ha_ar := u64_copy_addr_eq ar_p (off := ncr.toNat) (k := k.toNat) k.isLt
              have ha_tl := u64_tmp_addr_eq tl_p (k := k.toNat) k.isLt
              rw [BitVec.ofNat_toNat (x := ncr), BitVec.ofNat_toNat (x := k)] at ha_ar
              rw [BitVec.ofNat_toNat (x := k)] at ha_tl; have hfm := hm'
              rw [Watch.array32_focus_pair ar_p ar' hpair_ar,
                Watch.array32_focus_pair tl_p tl hpair_tl, ← ha_tl] at hfm
              have ha_ar' : ar_p + (ncr + 3#64) * 4#64 + BitVec.setWidth 64 k * 4#64 +
                  BitVec.ofNat 64 0 * 8#64 = ar_p + BitVec.ofNat 64 (4 * (ncr.toNat + 3 +
                  k.toNat)) := by
                have hse : BitVec.signExtend 64 0#32 = BitVec.ofNat 64 0 := rfl
                rw [← hse]; simpa only [BitVec.setWidth_eq] using ha_ar
              sym => fsteps_nogrp; ftactic =>
                apply wp_store_cell64 (hm := by
                  dsimp only [Arg.val, lift2, lift1]; erw [ha_ar']; framecalc using hfm)
                intro m2 hm2; dsimp only [Arg.val, lift2, lift1] at hm2; erw [ha_ar'] at hm2
                have hset_eq : (array (t := i32) ar_p ((ar'.set (ncr.toNat + 3 + k.toNat)
                    tl[k.toNat]).set (ncr.toNat + 3 + k.toNat + 1) tl[k.toNat + 1]) ⋆
                    array (t := i32) tl_p tl ⋆ R) m2 := by
                  rw [Watch.array32_set_pair ar_p ar' hpair_ar, Watch.array32_focus_pair tl_p tl
                    hpair_tl, ← ha_tl]; framecalc using hm2
                have hstep := arenaCopy_set2 hl' (by omega) hk1 htl_bd hpfx' hcp'
                rw [← cw_get_eq tl (by omega), ← cw_get_eq tl hpair_tl] at hstep
                sym => fsteps_nogrp; ftactic =>
                  exact hL (k + 2#32, _) m2 (by dsimp only; rw [hku]; omega) ⟨by rw [hku]; omega,
                    hstep.1, hstep.2.1, by simpa [hku] using hstep.2.2, hset_eq⟩
            · have hc2 : (k + 2#32).ule new_len = false := by simp [BitVec.ule, hku]; omega
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := List (BitVec 32)) (fun ar2 m2 => ar2.length =
                  ar1.length ∧ (∀ i, i < ncr.toNat + 3 → ar2[i]? = ar1[i]?) ∧
                  (∀ i, i < new_len.toNat → ar2[ncr.toNat + 3 + i]? = tl[i]?) ∧
                  (array (t := i32) ar_p ar2 ⋆ array (t := i32) tl_p tl ⋆ R) m2)
                  (fun _ ar2 m2 h2 => by
                    rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hJc (k, ar2) m2 h2)
                  fun Jt hJt => by
                    by_cases hk1 : k.toNat < new_len.toNat
                    · have hk_eq : k.toNat + 1 = new_len.toNat := by omega
                      sym => fsteps_nogrp; ftactic =>
                        refine cw_arenaCopy_step1 hm'
                          (by dsimp only [Arg.val, lift2, lift1]; try rfl)
                          hl' hk1 htl_bd (by omega) (by omega) hpfx' hcp'
                          fun ar'' m2 hl'' hp'' hcp'' hm2 => by
                            sym => fsteps_nogrp; ftactic =>
                              exact hJt ar'' m2 ⟨hl'', hp'', fun i hi => hcp'' i (by omega), hm2⟩
                    · have hcf : k.ult new_len = false := by simp [BitVec.ult]; omega
                      have hke : k = new_len := BitVec.eq_of_toNat_eq (by omega); subst hke
                      sym => fsteps_nogrp; ftactic => exact hJt ar' m' ⟨hl', hpfx', hcp', hm'⟩
        · ftactic =>
            refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
              (fun st => new_len.toNat - st.1.toNat) inv (fun J1 hJ1 => hJ1 (0#32, ar) m
                ⟨Nat.zero_le _, hlen_eq, hpfx, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩) ?_
            intro L ⟨k, ar'⟩ m' ⟨hk_le, hl', hpfx', hcp', hm'⟩ hL; rw [Blocks.get_here]; dsimp only
            have had_ar : ar'.length = ar.length := hl'.trans hlen_eq.symm
            by_cases hk : k.toNat < new_len.toNat
            · have hk1 : (k + 1#32).toNat = k.toNat + 1 := cw_add32_1 (by omega)
              sym => fsteps_nogrp; ftactic =>
                refine cw_arenaCopy_step1 hm' (by dsimp only [Arg.val, lift2, lift1]; try rfl)
                  hl' hk htl_bd (by omega) (by omega) hpfx' hcp'
                  fun ar'' m2 hl'' hp'' hcp'' hm2 => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine hL (k + 1#32, ar'') m2 (by dsimp only; rw [hk1]; omega)
                    ⟨by rw [hk1]; omega, hl'', hp'', by rw [hk1]; exact hcp'', hm2⟩
            · have hcf : k.ult new_len = false := by simp [BitVec.ult]; omega
              have hke : k = new_len := BitVec.eq_of_toNat_eq (by omega); subst hke
              sym => fsteps_nogrp; ftactic => exact hJc (k, ar') m' ⟨hl', hpfx', hcp', hm'⟩

public abbrev phase3Expr {rs : List Ty} (sb_p : Val i64) (sc bk mn : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun J7 => .cons (fun cur =>
    cwB (.cmp .ugt i32) (.var cur.1) (.imm 0#32) fun c0 => .jnz (.var c0)
      (cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1 =>
       cwB (.add i32) (.var sc) (.var k1) fun roi => cwZIdx32 sb_p roi fun ro_prev =>
       cwB (.mul i32) (.imm 3#32) (.var sc) fun sc3 =>
       cwB (.add i32) (.var sc3) (.var cur.1) fun poi => cwZIdx32 sb_p poi fun po_cur =>
       .group (sig := [[i32]]) (fun _ => .cons (fun po_prev =>
         .group (sig := [[i32]]) (fun Jj => .cons (fun j =>
           cwB (.cmp .ult i32) (.var j.1) (.var mn) fun cj => .jnz (.var cj)
             (cwB (.add i32) (.var po_cur) (.var j.1) fun pij => cwZIdx32 sb_p pij fun sel =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                cwB (.add i32) (.var ro_prev) (.var j.1) fun rd_i =>
                cwZIdx32Ptr sb_p rd_i fun rd_p =>
                cwB (.add i32) (.var ro_prev) (.var sel) fun rs_i => cwZIdx32 sb_p rs_i fun rv =>
                .store (.var rv) (.var rd_p) (cwB (.add i32) (.var j.1) (.imm 1#32) fun j1 =>
                  .jump Jj.1 (.var j1, ()))) .nil) fun Jm =>
                cwB (.cmp .ugt i32) (.var cur.1) (.imm 1#32) fun cg1 => .jnz (.var cg1)
                  (cwB (.add i32) (.var po_prev.1) (.var j.1) fun pd_i =>
                   cwZIdx32Ptr sb_p pd_i fun pd_p =>
                   cwB (.add i32) (.var po_prev.1) (.var sel) fun ps_i =>
                   cwZIdx32 sb_p ps_i fun pv =>
                   .store (.var pv) (.var pd_p) (.jump Jm.1 ())) (.jump Jm.1 ()))
             (cwB (.mul i32) (.imm 2#32) (.var sc) fun sc2 =>
              cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1' =>
              cwB (.add i32) (.var sc2) (.var k1') fun qi => cwZIdx32Ptr sb_p qi fun qp =>
              .store (.var mn) (.var qp) (cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1'' =>
                .jump J7.1 (.var k1'', ())))) .nil) fun Jj => .jump Jj.1 (.imm 0#32, ())) .nil)
         fun Jp => cwB (.cmp .ugt i32) (.var cur.1) (.imm 1#32) fun cg1 => .jnz (.var cg1)
             (cwB (.mul i32) (.imm 3#32) (.var sc) fun sc3' =>
              cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1' =>
              cwB (.add i32) (.var sc3') (.var k1') fun pi => cwZIdx32 sb_p pi fun pv =>
              .jump Jp.1 (.var pv, ())) (.jump Jp.1 (.imm 0#32, ())))
      cont) .nil) fun J7 => .jump J7.1 (.var bk, ())

private theorem cw_arr_rw {p : Val i64} {a b : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) p a ⋆ R) m) (heq : a = b) : (array (t := i32) p b ⋆ R) m :=
  heq ▸ hm

set_option framecalc.foldPk false in
public theorem phase3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sb_p : Val i64} {sb ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {cv mv al scap : Nat} {sc bk mn : Val i32} (hm : (array (t := i32) sb_p sb ⋆ R) m)
    (hinv : Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat bk.toNat ar sb)
    (hscap_u32 : scap < 2 ^ 32) {cont : Expr Val Cont rs}
    (hcont : ∀ (sb' : List (BitVec 32)) (m' : Mem 64),
      Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat 0 ar sb' →
      (array (t := i32) sb_p sb' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (phase3Expr sb_p sc bk mn cont) m := by
  unfold phase3Expr
  refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
    (fun st => st.1.toNat) (fun (cur, sb1) m1 =>
      Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat cur.toNat ar sb1 ∧
      (array (t := i32) sb_p sb1 ⋆ R) m1) (fun J7 hJ7 => hJ7 (bk, sb) m ⟨hinv, hm⟩) ?_
  intro L ⟨cur, sb1⟩ m1 ⟨hinv1, hm1⟩ hL; rw [Blocks.get_here]; dsimp only
  by_cases hcur0 : 0 < cur.toNat
  · have hbk_lt := hinv1.bk_lt; have hcur_le := hinv1.cur_le; have hsc_lt := hinv1.sc_pos
    have h4sc := hinv1.sc4_le; have hsb_len := hinv1.sb_len; have hcur1 := cw_sub32_1 hcur0
    have hrow_c := hinv1.row_ok cur.toNat hcur_le
    have hrow_p := hinv1.row_ok (cur.toNat - 1) (by omega); have hpo_c := hrow_c.2.2.2.2.2.2 hcur0
    have h3 : (3#32 * sc).toNat = 3 * sc.toNat := cw_mul32_c 3 (a := sc) (by decide) (by omega)
    have hpo_c_lt : (3#32 * sc + cur).toNat = 3 * sc.toNat + cur.toNat := by
      rw [cw_add32 (by rw [h3]; omega), h3]
    have hro_p_lt : (sc + (cur - 1#32)).toNat = sc.toNat + (cur.toNat - 1) := by
      rw [cw_add32 (by rw [hcur1]; omega), hcur1]
    have hpo_p_lt : (3#32 * sc + (cur - 1#32)).toNat = 3 * sc.toNat + (cur.toNat - 1) := by
      rw [cw_add32 (by rw [h3, hcur1]; omega), h3, hcur1]
    have hro_p_eq := cw_get_eq sb1 (by omega : sc.toNat + (cur.toNat - 1) < sb1.length)
    have hpo_c_eq := cw_get_eq sb1 (by omega : 3 * sc.toNat + cur.toNat < sb1.length)
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i32) (fun x => x) (fun po_prev m2 =>
        (1 < cur.toNat → po_prev = sb1[3 * sc.toNat + (cur.toNat - 1)]?.getD 0#32) ∧ m2 = m1) ?_ ?_
      · intro _ po_prev m2 ⟨hpo_eq, hm2⟩; subst m2; rw [Blocks.get_here]; dsimp only
        rw [hro_p_eq, hpo_c_eq]
        refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
          (fun st => mn.toNat - st.1.toNat) (fun (j, sb2) m2 => j.toNat ≤ mn.toNat ∧
            Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat cur.toNat ar sb2 ∧
            (∀ q < 4 * sc.toNat, sb2[q]? = sb1[q]?) ∧ (array (t := i32) sb_p sb2 ⋆ R) m2)
          (fun Jj hJj => hJj (0#32, sb1) m1 ⟨Nat.zero_le _, hinv1, fun _ _ => rfl, hm1⟩) ?_
        intro Lj ⟨j, sb2⟩ m2 ⟨hj_le, hinv2, hhdr, hm2⟩ hLj; rw [Blocks.get_here]; dsimp only
        have hbk2 := hinv2.bk_lt; have hcur2 := hinv2.cur_le; have h4sc2 := hinv2.sc4_le
        have hsb2_len := hinv2.sb_len; have hrc2 := hinv2.row_ok cur.toNat hcur2
        have hrp2 := hinv2.row_ok (cur.toNat - 1) (by omega)
        have hpo_c2 : sb2[3 * sc.toNat + cur.toNat]?.getD 0#32 =
            sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 := by rw [hhdr _ (by omega)]
        have hro_p2 : sb2[sc.toNat + (cur.toNat - 1)]?.getD 0#32 =
            sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32 := by rw [hhdr _ (by omega)]
        have hqn_p2 : sb2[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32 =
            sb1[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32 := by rw [hhdr _ (by omega)]
        by_cases hj : j.toNat < mn.toNat
        · have hsel_lt := hinv2.po_ok cur.toNat hcur0 (Nat.le_refl _) j.toNat (by omega)
          have hj1 : (j + 1#32).toNat = j.toNat + 1 := cw_add32_1 (by have := mn.isLt; omega)
          have hpo_c_idx : (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 + j).toNat =
              (sb2[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat := by
            rw [hpo_c2]; exact cw_add32 (by omega)
          have hidx1 : (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat <
              sb2.length := by rw [← hpo_c2, ← hpo_c_idx]; omega
          have he1 : sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat] =
              sb2[(sb2[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat]?.getD 0#32 := by
            rw [cw_get_eq sb2 hidx1, hpo_c2]
          have hsel_get : sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 + j).toNat] =
              sb2[(sb2[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat]?.getD 0#32 := by
            simpa only [hpo_c_idx] using cw_get_eq sb2 (by omega)
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := []) (fun _ => ()) (fun sb3 m3 =>
              Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat cur.toNat ar sb3 ∧
              (∀ q < 4 * sc.toNat, sb3[q]? = sb1[q]?) ∧ (array (t := i32) sb_p sb3 ⋆ R) m3) ?_ ?_
            · intro _ sb3 m3 ⟨hinv3, hhdr3, hm3⟩; rw [Blocks.get_here]
              have hro_p3 := hinv3.row_ok (cur.toNat - 1) (by omega)
              have hsb3_len := hinv3.sb_len; have hro_qn3 := hro_p3.2.2.2.1
              have hro_nat : sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32 =
                  sb3[sc.toNat + (cur.toNat - 1)]?.getD 0#32 := by rw [hhdr3 _ (by omega)]
              have hqn_nat : sb3[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32 =
                  sb2[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32 := by
                rw [hhdr3 _ (by omega), hhdr _ (by omega)]
              have hro_j : (sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32 + j).toNat =
                  (sb3[sc.toNat + (cur.toNat - 1)]?.getD 0#32).toNat + j.toNat := by
                rw [hro_nat]; exact cw_add32 (by omega)
              have hsel_lt3 : (sb2[(sb2[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat +
                  j.toNat]?.getD 0#32).toNat <
                  (sb3[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32).toNat := by
                rw [hqn_nat]; exact hsel_lt
              have hro_s : (sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32 +
                  sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 + j).toNat]).toNat =
                  (sb3[sc.toNat + (cur.toNat - 1)]?.getD 0#32).toNat + (sb2[(sb2[3 * sc.toNat +
                    cur.toNat]?.getD 0#32).toNat + j.toNat]?.getD 0#32).toNat := by
                rw [hro_nat, hsel_get]; exact cw_add32 (by omega)
              sym => fsteps_nogrp; ftactic =>
                have hset_ro := phase3Inv_set_ro hinv3 (p := cur.toNat - 1) (by omega)
                  (m := j.toNat) (sel := (sb2[(sb2[3 * sc.toNat + cur.toNat]?.getD
                    0#32).toNat + j.toNat]?.getD 0#32).toNat)
                  (by have := hro_p3.2.2.1; omega) hsel_lt3
                have hs3 := cw_get_eq sb3 (by rw [hro_nat, he1]; omega :
                  (sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32).toNat +
                    sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat].toNat <
                    sb3.length)
                dsimp only at hset_ro; rw [← hro_nat, ← he1, ← hs3] at hset_ro
                refine hLj (j + 1#32, _) _ (by dsimp only; rw [hj1]; omega) ⟨by rw [hj1]; omega,
                  hset_ro, fun q hq => by rw [List.getElem?_set_ne (by omega), hhdr3 q hq],
                  cw_arr_rw (R := R) (by assumption) (by assumption)⟩
            · intro Jm hJm
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hg1 : 1 < cur.toNat := by simp_all
                    have hpp_bnd := (hrp2.2.2.2.2.2.2 (by omega)).2.2
                    have hpp_nat : po_prev.toNat =
                        (sb2[3 * sc.toNat + (cur.toNat - 1)]?.getD 0#32).toNat := by
                      rw [hpo_eq hg1, hhdr _ (by omega)]
                    have hset_po := phase3Inv_set_po hinv2 (p := cur.toNat - 1) (by omega)
                      (by omega) (m := j.toNat) (sel := (sb2[(sb2[3 * sc.toNat +
                        cur.toNat]?.getD 0#32).toNat + j.toNat]?.getD 0#32).toNat)
                      (by have := hrp2.2.2.1; omega) hsel_lt
                    have hs2 := cw_get_eq sb2 (by rw [he1]; omega : po_prev.toNat +
                        sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat].toNat <
                        sb2.length)
                    dsimp only at hset_po; rw [← hpp_nat, he1.symm, ← hs2] at hset_po
                    refine hJm _ _ ⟨hset_po, fun q hq => by
                      rw [List.getElem?_set_ne (by omega), hhdr q hq],
                      cw_arr_rw (R := R) (by assumption) (by assumption)⟩
                · ftactic => exact hJm sb2 m2 ⟨hinv2, hhdr, hm2⟩
        · have hcj : j.ult mn = false := by simp [BitVec.ult]; omega
          have hfin := phase3Inv_finish_row hinv2 hcur0
          have h2 : (2#32 * sc).toNat = 2 * sc.toNat :=
            cw_mul32_c 2 (a := sc) (by decide) (by omega)
          have hq_idx : (2#32 * sc + (cur - 1#32)).toNat = 2 * sc.toNat + (cur.toNat - 1) := by
            rw [cw_add32 (by rw [h2, hcur1]; omega), h2, hcur1]
          sym => fsteps_nogrp; ftactic =>
            have hfin' : Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat (cur - 1#32).toNat ar
                (sb2.set (2 * sc.toNat + (cur.toNat - 1)) mn) := by
              rw [hcur1]; simpa [BitVec.ofNat_toNat] using hfin
            refine hL (cur - 1#32, _) _ (by dsimp only; rw [hcur1]; omega)
              ⟨hfin', cw_arr_rw (R := R) (by assumption) (by assumption)⟩
      · intro Jp hJp
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨fun _ => cw_get_eq sb1 (i := 3 * sc.toNat + (cur.toNat - 1))
              (by omega), rfl⟩
          · ftactic => exact ⟨fun h => by omega, rfl⟩
  · have hcz : cur = 0#32 := BitVec.eq_of_toNat_eq (by change cur.toNat = 0; omega); subst hcz
    sym => fsteps_nogrp; ftactic => exact hcont sb1 m1 hinv1 hm1

public abbrev phase4UnwatchExpr {rs : List Ty} (hp fl_p ar_p : Val i64) (cref len : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun Ju => .cons (fun j =>
    cwB (.cmp .ult i32) (.var j.1) (.var len) fun cj => .jnz (.var cj)
      (cwU (.zext 32 64) (.var cref) fun zc => cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
       cwU (.zext 32 64) (.var j.1) fun zj => cwB (.add i64) (.var zc3) (.var zj) fun ai =>
       cwIdx32 ar_p ai fun lit => cwB (.lshr i32) (.var lit) (.imm 1#32) fun v1 =>
       cwZIdx32Ptr fl_p v1 fun fp1 => cwB (.lshr i32) (.var lit) (.imm 1#32) fun v2 =>
       cwZIdx32 fl_p v2 fun fl0 => cwB (.or i32) (.var fl0) (.imm 16#32) fun fl1 =>
       .store (.var fl1) (.var fp1) (.call (as := [i64, i32, i32]) (bs := [])
         "kissat_factor_unwatch_large" (Arg.var hp, Arg.var lit, Arg.var cref, ()) fun _ =>
         cwB (.add i32) (.var j.1) (.imm 1#32) fun j1 => .jump Ju.1 (.var j1, ())))
      cont) .nil) fun Ju => .jump Ju.1 (.imm 0#32, ())

private theorem cw_watchHdrBounds_of_factor {h : FullHdr} (hb : FactorHdrBounds h) :
    WatchHdrBounds h :=
  ⟨hb.toDenseHdrBounds.max_vars_lt, hb.toDenseHdrBounds.wcap_lt,
    hb.toDenseHdrBounds.cur_vars_le, hb.toDenseHdrBounds.wlen_le⟩

private theorem cw_lshr1_lt {x : BitVec 32} {cv mv : Nat}
    (hx : x.toNat < 2 * cv) (hcv : cv ≤ mv) : (x >>> 1#32).toNat < mv := by
  have hsh : x >>> 1#32 = x >>> (1 : Nat) := rfl
  rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

private theorem cw_unwatch_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {wu_cur : BitVec 64} {lit cref : BitVec 32}
    {fl' : List (BitVec 32)} {k : Expr Val Cont rs}
    (st1 : CommitState F0 F_cur h0 vs0 (h.set_wusable wu_cur) vs1)
    (hu : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (hm_f : (Eq ((h.set_wusable wu_cur).At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena vs1.arena) ⋆ (ArrSet (h.set_wusable wu_cur)
        (factorCommitArrs.filter fun x => decide ¬x ∈ [.flags, .arena]) vs1 ⋆ R)) m)
    (hfl_len : fl'.length = vs1.flags.length)
    (hk : ∀ (wu' : BitVec 64) (vs2 : ArrVals) (m2 : Mem 64),
      CommitState F0 F_cur h0 vs0 (h.set_wusable wu') vs2 → vs2.arena = vs1.arena →
      vs2.repr = vs1.repr → vs2.scratch_buf = vs1.scratch_buf →
      (Eq ((h.set_wusable wu').At hp) ⋆ ArrSet (h.set_wusable wu') factorCommitArrs vs2 ⋆ R) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
      (Arg.var hp, Arg.var lit, Arg.var cref, ()) fun _ => k) m := by
  let vs1' := vs1.set .flags fl'
  have hm_u : (Eq ((h.set_wusable wu_cur).At hp) ⋆ ArrSet (h.set_wusable wu_cur)
      factorCommitArrs vs1' ⋆ R) m := by
    refine arrSet_uncarve_sep (by decide : [.flags, .arena] ⊆ factorCommitArrs) (by decide)
      (by decide : ([.flags, .arena] : List ArrayFieldTag).Nodup)
      (FullHdr.CfgEq.refl (h.set_wusable wu_cur)) (fun a _ hno => by
        rcases a <;> first | rfl | exact absurd (by decide : _ ∈ [.flags, .arena]) hno) ?_
    have hfa_eq' : ArrSet (h.set_wusable wu_cur) [.flags, .arena] vs1' = (array (t := i32) h.flags
        fl' ⋆ array (t := i32) h.arena vs1.arena) := by
      cases h; simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]; rfl
    rw [hfa_eq']; exact hm_f
  refine C0HeadStep.head_wp_call (vs := (hp, lit, cref, ())) rfl (hu _ _ _ _ ?_)
  refine ⟨h.set_wusable wu_cur, vs1', R, by decide, by decide,
    cw_watchHdrBounds_of_factor st1.bounds, arrLensOk_set_same_len st1.lens hfl_len,
    st1.wit.watches.layout, hm_u, ?_⟩
  intro wvec' wstk' wu' m2 h_u vs_u hlen2 _ _ _ hfw2 hm2
  have st2 := commitState_unwatch (commitState_set_flags st1 hfl_len) hlen2
    fun hwat => hfw2 F_cur h.arena_len.toNat vs1.arena hwat
  have heq : (h.set_wusable wu_cur).set_wusable wu' = h.set_wusable wu' := (by cases h; rfl)
  dsimp only [h_u, vs_u, vs1'] at hm2; rw [heq] at st2 hm2; exact hk wu' _ m2 st2 rfl rfl rfl hm2

public theorem phase4_unwatch_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {cref len : Val i32}
    (st : CommitState F0 F_cur h0 vs0 h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hcr_bd : cref.toNat + 3 + len.toNat ≤ vs.arena.length) (hlits : ∀ j : Nat, j < len.toNat →
      (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    {cont : Expr Val Cont rs} (hcont : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' → (∃ wu', h' = h.set_wusable wu') →
      vs'.arena = vs.arena → vs'.repr = vs.repr → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (phase4UnwatchExpr hp h.flags h.arena cref len cont) m := by
  have hu := factorUnwatchLargeArr_of_spec factorCommitArrs hUnwatch; unfold phase4UnwatchExpr
  refine wp_while_state (fun st : BitVec 32 × FullHdr × ArrVals => (st.1, ()))
    (fun st => len.toNat - st.1.toNat) (fun (j, h1, vs1) m1 => j.toNat ≤ len.toNat ∧
      CommitState F0 F_cur h0 vs0 h1 vs1 ∧ (∃ wu', h1 = h.set_wusable wu') ∧
      vs1.arena = vs.arena ∧ vs1.repr = vs.repr ∧ vs1.scratch_buf = vs.scratch_buf ∧
      (Eq (h1.At hp) ⋆ ArrSet h1 factorCommitArrs vs1 ⋆ R) m1) (fun Ju hJu => hJu (0#32, h, vs) m
        ⟨Nat.zero_le _, st, ⟨h.wusable, by cases h; rfl⟩, rfl, rfl, rfl, hm⟩)
    fun L ⟨j, h1, vs1⟩ m1 ⟨hj_le, st1, hwu, har1, hrep1, hsb1, hm1⟩ hL => ?_
  rw [Blocks.get_here]; dsimp only
  by_cases hj : j.toNat < len.toNat
  · rcases hwu with ⟨wu_cur, rfl⟩
    have hfl_len : vs1.flags.length = h.max_vars.toNat := st1.lens .flags (by decide)
    have ha_eq := cw_ar_off cref j
    have har_j : cref.toNat + 3 + j.toNat < vs1.arena.length := by rw [har1]; omega
    have hlit_lt : vs1.arena[((BitVec.setWidth 64 cref + 3#64) +
        BitVec.setWidth 64 j).toNat].toNat < 2 * h.cur_vars.toNat := by
      simp only [ha_eq, har1]; rw [cw_get_eq vs.arena (i := cref.toNat + 3 + j.toNat) (by omega)]
      exact hlits j.toNat hj
    have ha_idx : ((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat <
        vs1.arena.length := by rw [ha_eq]; exact har_j
    have hv_lt : (vs1.arena[((BitVec.setWidth 64 cref + 3#64) +
        BitVec.setWidth 64 j).toNat] >>> 1#32).toNat < vs1.flags.length :=
      cw_lshr1_lt hlit_lt (by rw [hfl_len]; exact st1.bounds.cur_vars_le)
    have hj1 : (j + 1#32).toNat = j.toNat + 1 := cw_add32_1 (by have := len.isLt; omega)
    have hm_c := arrSet_carve_sep (by decide : [.flags, .arena] ⊆ factorCommitArrs)
      (by decide) (by decide) hm1
    simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, (by cases h; rfl :
      (h.set_wusable wu_cur).flags = h.flags), (by cases h; rfl :
      (h.set_wusable wu_cur).arena = h.arena)] at hm_c; clear hm1
    sym => fsteps_nogrp; ftactic =>
      refine cw_unwatch_call st1 hu (by framecalc) (by assumption)
        fun wu' vs2 m2 st2 h2a h2r h2s hm2 => ?_
      sym => fsteps_nogrp; ftactic =>
        exact hL (j + 1#32, h.set_wusable wu', vs2) m2 (by dsimp only; rw [hj1]; omega)
          ⟨by rw [hj1]; omega, st2, ⟨wu', rfl⟩, har1 ▸ h2a, hrep1 ▸ h2r, hsb1 ▸ h2s, hm2⟩
  · have hc : j.ult len = false := by simp [BitVec.ult]; omega
    have hje : j = len := BitVec.eq_of_toNat_eq (by omega); subst hje
    sym => fsteps_nogrp; ftactic => exact hcont h1 vs1 m1 st1 hwu har1 hrep1 hsb1 hm1

public theorem wp_ult32_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : BitVec 32) (tbr fbr : Expr Val Cont rs) (ht : a.toNat < b.toNat → wp Γ Q X tbr m)
    (hf : ¬(a.toNat < b.toNat) → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ult i32) (.var a) (.var b) fun c => .jnz (.var c) tbr fbr) m := by
  rw [wp_let]; simp only [Op.wp, vals, Arg.val, OpCode.wp, Ty.hasFloat, liftCmp,
    CmpOp.evalBits, Bool.false_eq_true, ↓reduceIte, wp_jnz, BitVec.ult]
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => hf (of_decide_eq_false h)⟩

public theorem wp_add32_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} (a b : BitVec 32) (j : Cont ts)
    (k : Val i32 → Tup (Arg Val) ts) (hk : j (vals (k (a + b))) m) :
    wp Γ Q X (cwB (.add i32) (.var a) (.imm b) fun x => .jump j (k x)) m := by
  rw [wp_let]; simpa [Op.wp, vals, Arg.val, OpCode.wp, Ty.hasFloat, lift2] using hk

public theorem wp_hi_bit_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x : BitVec 32) (tbr fbr : Expr Val Cont rs)
    (ht : x &&& 0x80000000#32 ≠ 0#32 → wp Γ Q X tbr m)
    (hf : x &&& 0x80000000#32 = 0#32 → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.and i32) (.var x) (.imm 0x80000000#32) fun msk =>
      cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun is_bin => .jnz (.var is_bin) tbr fbr) m := by
  simp only [wp_let, Op.wp, vals, Arg.val, OpCode.wp, Ty.hasFloat, lift2, liftCmp,
    CmpOp.evalBits, Bool.false_eq_true, ↓reduceIte, wp_jnz]
  exact ⟨fun h => ht (of_decide_eq_true h),
    fun h => hf (Classical.byContradiction fun hne => of_decide_eq_false h hne)⟩

public theorem phase2b_bin_prefix {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x fvLit0 : Val i32) (k : Val i32 → Val i32 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (x &&& 0x7fffffff#32) (fvLit0 ^^^ 1#32)) m) :
    wp Γ Q X (cwB (.and i32) (.var x) (.imm 0x7fffffff#32) fun lit2 =>
      cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun fv1 => k lit2 fv1) m := by
  simp only [wp_let, Op.wp, vals, Arg.val, OpCode.wp, lift2]; exact hk

public theorem phase2b_oom_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ncr : Val i64) (tbr fbr : Expr Val Cont rs)
    (ht : ncr = 0xffffffff#64 → wp Γ Q X tbr m)
    (hf : ncr ≠ 0xffffffff#64 → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .eq i64) (.var ncr) (.imm 0xffffffff#64) fun coom =>
      .jnz (.var coom) tbr fbr) m := by
  rw [wp_let]; simp only [Op.wp, vals, Arg.val, OpCode.wp, Ty.hasFloat, liftCmp,
    CmpOp.evalBits, Bool.false_eq_true, ↓reduceIte, wp_jnz]
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => hf (of_decide_eq_false h)⟩

public abbrev cwWvecBounds {rs : List Ty} (wv_p : Val i64) (l : Val i32)
    (k : Val i64 → Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var l) fun v1 => cwU (.sext 32 64) (.imm 1#32) fun v2 =>
  cwB (.shl i64) (.var v1) (.var v2) fun v3 => cwIdx32 wv_p v3 fun off32 =>
  cwU (.zext 32 64) (.var off32) fun off =>
  cwU (.zext 32 64) (.var l) fun u1 => cwU (.sext 32 64) (.imm 1#32) fun u2 =>
  cwB (.shl i64) (.var u1) (.var u2) fun u3 => cwB (.add i64) (.var u3) (.imm 1#64) fun u4 =>
  cwIdx32 wv_p u4 fun len32 => cwU (.zext 32 64) (.var len32) fun len =>
  cwB (.add i64) (.var off) (.var len) fun end_idx => k off end_idx

public abbrev cwPrecheckWt {rs : List Ty} (sc : Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64]]) (fun _ => .cons k .nil) fun J =>
    cwB (.cmp .eq i64) (.var sc) (.imm 0#64) fun cz =>
    .jnz (.var cz) (.jump J.1 (.imm 2#64, ()))
      (cwU (.sext 32 64) (.imm 1#32) fun sh =>
       cwB (.shl i64) (.var sc) (.var sh) fun sv => .jump J.1 (.var sv, ()))

public abbrev binPrecheckExpr {rs : List Ty} (hp wv : Val i64) (l1 l2 : Val i32)
    (defr0 : Val Ty.bool) (cont : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  .jnz (.var defr0) (cont defr0)
    (cwFld hp 0x38#64 fun wl => cwFld hp 0x1d0#64 fun wu => cwFld hp 0x28#64 fun wc =>
     cwPrecheckSc wv l1 fun sc1 => cwPrecheckSc wv l2 fun sc2 =>
     cwPrecheckWt sc1 fun b131 => cwPrecheckWt sc2 fun b132 =>
     .group (sig := [[Ty.bool]]) (fun _J10 => .cons (fun b133 => cont b133.1) .nil) fun J10 =>
       cwB (.cmp .eq i64) (.var wl) (.imm 0#64) fun cw0 =>
       .jnz (.var cw0) (.jump J10.1 (.imm true, ()))
         (cwB (.cmp .eq i32) (.var l1) (.var l2) fun ceq =>
          .jnz (.var ceq) (.jump J10.1 (.imm true, ()))
            (cwB (.cmp .ult i64) (.var wc) (.var wl) fun cul =>
             .jnz (.var cul) (.jump J10.1 (.imm true, ()))
               (cwB (.add i64) (.var wl) (.var b131.1) fun ws1 =>
                cwB (.add i64) (.var ws1) (.var b132.1) fun ws2 =>
                cwB (.cmp .ugt i64) (.var ws2) (.var wc) fun cgt =>
                .jnz (.var cgt) (.jump J10.1 (.imm true, ()))
                  (.group (sig := [[]]) (fun _J11 => .cons (fun _ =>
                      cwB (.add i64) (.var wu) (.var b131.1) fun wus =>
                      cwB (.mul i64) (.var wus) (.imm 4#64) fun wu4 =>
                      cwB (.mul i64) (.var wl) (.imm 3#64) fun wl3 =>
                      cwB (.cmp .uge i64) (.var wu4) (.var wl3) fun cu =>
                      .jnz (.var cu) (.jump J10.1 (.imm true, ()))
                        (.jump J10.1 (.var defr0, ()))) .nil) fun J11 =>
                    cwB (.add i64) (.var wl) (.var b131.1) fun ws =>
                    cwB (.cmp .ugt i64) (.var ws) (.imm 0x40000#64) fun ch =>
                    .jnz (.var ch) (.jump J11.1 ())
                      (cwB (.add i64) (.var wl) (.var b131.1) fun ws2 =>
                       cwB (.mul i64) (.var ws2) (.imm 4#64) fun ws4 =>
                       cwB (.mul i64) (.var wc) (.imm 3#64) fun wc3 =>
                       cwB (.cmp .uge i64) (.var ws4) (.var wc3) fun cu2 =>
                       .jnz (.var cu2) (.jump J11.1 ())
                         (.jump J10.1 (.var defr0, ()))))))))

public theorem bin_watch_precheck {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp wv_p : Val i64} {h : FullHdr} {wv : List (BitVec 32)}
    {l1 l2 : Val i32} {defr0 : Val Ty.bool} {R : Mem 64 → Prop}
    (cont : Val Ty.bool → Expr Val Cont rs)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) wv_p wv ⋆ R) m)
    (hl1 : 2 * l1.toNat + 1 < wv.length) (hl2 : 2 * l2.toNat + 1 < wv.length)
    (hcont : ∀ defr' : Val Ty.bool, wp Γ Q X (cont defr') m) :
    wp Γ Q X (binPrecheckExpr hp wv_p l1 l2 defr0 cont) m := by
  unfold binPrecheckExpr
  sym =>
    fsteps_nogrp
    · ftactic => exact hcont defr0
    · ftactic =>
        have hi1 := cw_shl1_add1_lt hl1; have hi2 := cw_shl1_add1_lt hl2
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
          · intro _ n1 m1 hm1; subst m1; rw [Blocks.get_here]; dsimp only
            refine wp_join_state1 (t := i64) (fun x => x) (fun _ m2 => m2 = m) ?_ ?_
            · intro _ n2 m2 hm2; subst m2; rw [Blocks.get_here]; dsimp only
              refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m3 => m3 = m) ?_ ?_
              · intro _ dr m3 hm3; subst m3; rw [Blocks.get_here]; exact hcont dr
              · intro J3 hJ3; sym => fsteps_nogrp <;> ftactic => first | rfl |
                  exact wp_join0 (fun m3 => m3 = m)
                    (fun _ m3 hm3 => by
                      subst m3; rw [Blocks.get_here]; sym => fsteps_nogrp <;> ftactic => rfl)
                    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)
            · intro J2 hJ2; sym => fsteps_nogrp <;> ftactic => rfl
          · intro J1 hJ1; sym => fsteps_nogrp <;> ftactic => rfl

public theorem bin_watch_dup_scan {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {wstk_p : Val i64} {wstk : List (BitVec 32)} {R : Mem 64 → Prop}
    {off end_idx : Val i64} {target : Val i32} (cont : Val i64 → Val Ty.bool → Expr Val Cont rs)
    (hm : (array (t := i32) wstk_p wstk ⋆ R) m)
    (hle : off.toNat ≤ end_idx.toNat) (hend : end_idx.toNat ≤ wstk.length)
    (hcont : ∀ (idx' : Val i64) (found : Val Ty.bool), wp Γ Q X (cont idx' found) m) : wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun idx =>
        cwB (.cmp .ult i64) (.var idx.1) (.var end_idx) fun p1 => .jnz (.var p1)
          (cwIdx32 wstk_p idx.1 fun w => .group (sig := [[]]) (fun _J2 => .cons (fun _ =>
             cwB (.add i64) (.var idx.1) (.imm 1#64) fun p4 => .jump Js.1 (.var p4, ())) .nil)
             fun J2 => cwB (.and i32) (.var w) (.imm 0x80000000#32) fun p5 =>
             cwB (.cmp .ne i32) (.var p5) (.imm 0#32) fun p6 => .jnz (.var p6)
               (cwB (.and i32) (.var w) (.imm 0x7FFFFFFF#32) fun p7 =>
                cwB (.cmp .eq i32) (.var p7) (.var target) fun p8 =>
                .jnz (.var p8) (cont idx.1 true) (.jump J2.1 ())) (.jump J2.1 ()))
          (cont idx.1 false)) .nil) (fun Js => .jump Js.1 (.var off, ()))) m := by
  refine wp_while_state1 (t := i64) (fun i : Nat => BitVec.ofNat 64 i)
    (fun i => end_idx.toNat - i) (fun i m1 => off.toNat ≤ i ∧ i ≤ end_idx.toNat ∧ m1 = m) ?_ ?_
  · intro J hJ; sym => fsteps_nogrp; ftactic => simpa using hJ off.toNat m ⟨Nat.le_refl _, hle, rfl⟩
  · intro J i m1 ⟨hle_i, hi_le, hm1⟩ ih; rw [Blocks.get_here]; dsimp only
    have himn : (BitVec.ofNat 64 i).toNat = i := by
      have : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi_le end_idx.isLt; simp [Nat.mod_eq_of_lt this]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < end_idx.toNat := by simp only [BitVec.toNat_ofNat] at himn; omega
          have hw_lt : (BitVec.ofNat 64 i).toNat < wstk.length := by omega
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state0 (α := Unit) (fun _ m2 => m2 = m) (fun _ _ m2 hm2 => by
              rw [Blocks.get_here]; try dsimp only
              sym =>
                fsteps_nogrp
                · ftactic => have h1 : (1#64).toNat = 1 := rfl; rw [himn, h1]; omega
                · ftactic => have ho : (1#64).toNat = 1 := rfl
                             rw [himn, ho]; exact ⟨by omega, by omega, hm2⟩)
              fun J2 hJ2 => by
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hm1]; exact hcont (BitVec.ofNat 64 i) true
                  · ftactic => exact hJ2 () m1 hm1
                  · ftactic => exact hJ2 () m1 hm1
      · ftactic => rw [hm1]; exact hcont (BitVec.ofNat 64 i) false

public abbrev binPushFlagsOkExpr {rs : List Ty} (hp fl_ptr : Val i64)
    (fl_lit1 l2 : Val i32) (fbitArg : Arg Val i32) (j18 : Cont [i64]) : Expr Val Cont rs :=
  cwB (.or i32) (.imm 0x200#32) (.imm 0x80#32) fun f1 =>
  cwB (.or i32) (.var f1) (.imm 0x100#32) fun f2 =>
  cwB (.or i32) (.var f2) (.imm 0x8#32) fun f3 => cwB (.or i32) (.var f3) (.imm 0x10#32) fun f4 =>
  cwB (.lshr i32) (.var fl_lit1) (.imm 1#32) fun v1 => cwZIdx32Ptr fl_ptr v1 fun ad1 =>
  cwB (.lshr i32) (.var fl_lit1) (.imm 1#32) fun v1b => cwZIdx32 fl_ptr v1b fun fl1 =>
  cwB (.or i32) (.var fl1) (.var f4) fun fl1b => cwB (.or i32) (.var fl1b) fbitArg fun fl1c =>
  .store (.var fl1c) (.var ad1)
  (cwB (.lshr i32) (.var l2) (.imm 1#32) fun v2 => cwZIdx32Ptr fl_ptr v2 fun ad2 =>
   cwB (.lshr i32) (.var l2) (.imm 1#32) fun v2b => cwZIdx32 fl_ptr v2b fun fl2 =>
   cwB (.or i32) (.var fl2) (.var f4) fun fl2b => .group (sig := [[i32]]) (fun _J20 => .cons
     (fun fb => cwB (.or i32) (.var fl2b) (.var fb.1) fun fl2c => .store (.var fl2c) (.var ad2)
      (cwFld hp 0x1f8#64 fun nbv => cwB (.add i64) (.var nbv) (.imm 1#64) fun nbv2 =>
       cwSetFld hp 0x1f8#64 (.var nbv2) (.jump j18 (.imm 1#64, ()))) ) .nil)
     (fun J20 => cwB (.and i32) (.var l2) (.imm 1#32) fun b2 => cwB (.cmp .ne i32) (.var b2)
       (.imm 0#32) fun b2n => .jnz (.var b2n) (.jump J20.1 (.imm 0x40#32, ()))
       (.jump J20.1 (.imm 0x20#32, ()))))

public theorem bin_push_flags_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {hp : Val i64} {fl_lit1 l1 l2 : Val i32}
    {fbitArg : Arg Val i32} {R_fl : Mem 64 → Prop} (J18 : Cont [i64])
    (hc2 : CommitState F0 F_cur h0 vs0 h2 vs2)
    (hm2 : (Eq (h2.At hp) ⋆ array (t := i32) h2.flags vs2.flags ⋆ R_fl) m)
    (hl1 : l1.toNat < 2 * h2.cur_vars.toNat) (hl2 : l2.toNat < 2 * h2.cur_vars.toNat)
    (hfl1_eq : (fl_lit1 >>> 1#32) = (l1 >>> 1#32))
    (hJ18 : ∀ (fl' : List (BitVec 32)) (nb' : BitVec 64) (m3 : Mem 64),
      fl'.length = vs2.flags.length →
      (Eq ((h2.set_num_binary nb').At hp) ⋆ array (t := i32) h2.flags fl' ⋆ R_fl) m3 →
      J18 (1#64, ()) m3) :
    wp Γ Q X (binPushFlagsOkExpr hp h2.flags fl_lit1 l2 fbitArg J18) m := by
  unfold binPushFlagsOkExpr
  have hfl_len : vs2.flags.length = h2.max_vars.toNat := hc2.lens .flags (by decide)
  have hcv_le := hc2.bounds.toDenseHdrBounds.cur_vars_le
  have hv1_lt : (fl_lit1 >>> 1#32).toNat < vs2.flags.length := by
    rw [hfl1_eq, bv32_var_toNat]; omega
  have hv2_lt : (l2 >>> 1#32).toNat < vs2.flags.length := by rw [bv32_var_toNat]; omega
  cases fbitArg <;> (
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i32) (fun st : BitVec 32 × List (BitVec 32) => st.1)
        (fun (_, fl) m3 => fl.length = vs2.flags.length ∧
          (Eq (h2.At hp) ⋆ array (t := i32) h2.flags fl ⋆ R_fl) m3)
        (fun _ ⟨fb, fl⟩ m3 ⟨hfl_len2, hm3⟩ => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic => refine hJ18 _ (h2.num_binary + 1#64) _ ?_ (by framecalc); omega)
        fun J20 hJ20 => by
          sym => fsteps_nogrp <;> ftactic => refine hJ20 (_, _) _ ⟨?_, by framecalc⟩; omega)

end LeanQbe.T.Examples.Kissat.Proofs.Factor
