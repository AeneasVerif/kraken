/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_remove_duplicated_binaries`
(`Proofs.Forward.kissat_remove_duplicated_binaries`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private def dedupDirectArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .lit_mark, .flags, .values]

private def dedupRestArrs : List ArrayFieldTag :=
  dedupBinsArrs.filter (· ∉ dedupDirectArrs)

private def dedupAssignRest : List ArrayFieldTag :=
  dedupBinsArrs.filter (· ∉ assignUnitArrs)

private theorem dedupDirectArrs_sub : dedupDirectArrs ⊆ dedupBinsArrs := by decide
private theorem dedupDirectArrs_nodup : dedupDirectArrs.Nodup := by decide

private theorem dedup_carve_direct (h : FullHdr) (vs : ArrVals) :
    ArrSet h dedupBinsArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i8) h.lit_mark vs.lit_mark ⋆
       array (t := i32) h.flags vs.flags ⋆
       array (t := i8) h.values vs.values ⋆
       ArrSet h dedupRestArrs vs) := by
  have hc := ArrSet.carve (h := h) (as := dedupBinsArrs) (vs := vs)
    dedupDirectArrs dedupDirectArrs_sub dedupBinsArrs_nodup dedupDirectArrs_nodup
  rw [hc]
  simp only [dedupDirectArrs, dedupRestArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    sep_assoc]

private theorem dedup_carve_assign (h : FullHdr) (vs : ArrVals) :
    ArrSet h dedupBinsArrs vs = (ArrSet h assignUnitArrs vs ⋆ ArrSet h dedupAssignRest vs) :=
  ArrSet.carve (h := h) (as := dedupBinsArrs) (vs := vs)
    assignUnitArrs assignUnitArrs_sub_dedupBins dedupBinsArrs_nodup assignUnitArrs_nodup

private theorem dedup_sep_to_assign {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ P2) ⋆ P3 ⋆ P4) m ↔ (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) m :=
  ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem dedup_perm_dup_in {Ws Lm Fl Va Hdr Wv Rest Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ws ⋆ Lm ⋆ Fl ⋆ (Va ⋆ (Hdr ⋆ Wv ⋆ Rest ⋆ Fh ⋆ R))) m) :
    (Hdr ⋆ Fl ⋆ Va ⋆ (Ws ⋆ Lm ⋆ Wv ⋆ Rest ⋆ Fh ⋆ R)) m := by framecalc using h

private theorem dedup_perm_dup_out {Hdr Fl Va Ws Lm Wv Rest Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (Hdr ⋆ Fl ⋆ Va ⋆ (Ws ⋆ Lm ⋆ Wv ⋆ Rest ⋆ Fh ⋆ R)) m) :
    (Ws ⋆ Lm ⋆ Fl ⋆ (Va ⋆ (Hdr ⋆ Wv ⋆ Rest ⋆ Fh ⋆ R))) m := by framecalc using h

private theorem dedup_perm_outer_p {Hdr Wv Ws Lm Fl Va Rest Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (Hdr ⋆ Wv ⋆ Ws ⋆ Lm ⋆ Fl ⋆ Va ⋆ Rest ⋆ Fh ⋆ R) m) :
    (Ws ⋆ Lm ⋆ Fl ⋆ (Va ⋆ (Hdr ⋆ Wv ⋆ Rest ⋆ Fh ⋆ R))) m := by framecalc using h

private theorem dedup_perm_outer_l {Hdr Wv Ws Lm Fl Va Rest Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (Hdr ⋆ Wv ⋆ Ws ⋆ Lm ⋆ Fl ⋆ Va ⋆ Rest ⋆ Fh ⋆ R) m) :
    (Wv ⋆ Fl ⋆ (Hdr ⋆ Ws ⋆ Lm ⋆ Va ⋆ Rest ⋆ Fh ⋆ R)) m := by framecalc using h

private theorem dedup_perm_outer_l_un {Wv Fl Hdr Ws Lm Va Rest Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (Wv ⋆ Fl ⋆ (Hdr ⋆ Ws ⋆ Lm ⋆ Va ⋆ Rest ⋆ Fh ⋆ R)) m) :
    (Hdr ⋆ Wv ⋆ Ws ⋆ Lm ⋆ Fl ⋆ Va ⋆ Rest ⋆ Fh ⋆ R) m := by framecalc using h

private theorem dedup_rest_congr_set {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hrest : ∀ a, a ∉ dedupDirectArrs → vs' a = vs a) :
    ArrSet h dedupRestArrs vs = ArrSet h' dedupRestArrs vs' := by
  rw [ArrSet.congr_hdr hcfg]
  refine ArrSet.congr_vals fun a ha => ?_
  have hnot : a ∉ dedupDirectArrs := by
    simpa [dedupRestArrs, List.mem_filter] using (List.mem_filter.mp ha).2
  exact (hrest a hnot).symm

private theorem dedup_assign_rest_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hrest : ∀ a, a ∉ assignUnitArrs → vs' a = vs a) :
    ArrSet h dedupAssignRest vs = ArrSet h' dedupAssignRest vs' := by
  rw [ArrSet.congr_hdr hcfg]
  refine ArrSet.congr_vals fun a ha => ?_
  have hnot : a ∉ assignUnitArrs := by
    simpa [dedupAssignRest, List.mem_filter] using (List.mem_filter.mp ha).2
  exact (hrest a hnot).symm

private theorem denseWatchSliceOk_word_bin_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ k < rem, ∀ w : BitVec 32, wstk[p + k]? = some w →
      (w &&& 0x80000000#32) ≠ 0#32 → (w &&& 0x7FFFFFFF#32).toNat < 2 * cv := by
  induction h with
  | empty => intro k hk; omega
  | @bin p rem w0 hw0 hbin _ hlt _ _ ih =>
    intro k hk w hw hwb
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hw
      have := Option.some.inj (hw.symm.trans hw0); subst this; exact hlt
    | succ k' =>
      have hidx : p + (k' + 1) = (p + 1) + k' := by omega
      rw [hidx] at hw; exact ih k' (by omega) w hw hwb
  | @occ p rem w0 cr hw0 hw1 hnb _ hcr_lt _ _ ih =>
    intro k hk w hw hwb
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hw
      have := Option.some.inj (hw.symm.trans hw0); subst this
      exact absurd hnb hwb
    | succ k' =>
      cases k' with
      | zero =>
        have := Option.some.inj (hw.symm.trans hw1); subst this
        have hbit : (w &&& 0x80000000#32) = 0#32 := by
          have := fwd_bv32_mask_7fffffff_eq hcr_lt; grind [BitVec.and_assoc]
        exact absurd hbit hwb
      | succ k'' =>
        have hidx : p + (k'' + 1 + 1) = (p + 2) + k'' := by omega
        rw [hidx] at hw; exact ih k'' (by omega) w hw hwb

private def DedupLmInv (F_cur : List (List Nat)) (mv cv l off q : Nat)
    (wstkP : List (BitVec 32)) (lmP : List (BitVec 8)) : Prop :=
  ∀ x < 2 * mv, lmP[x]?.getD 0#8 ≠ 0#8 →
    x < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l, x]) ∧
    ∃ k, off ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
      wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x

private theorem dedupLmInv_init {F_cur : List (List Nat)} {mv cv l off : Nat}
    {wstk0 : List (BitVec 32)} {lm0 : List (BitVec 8)}
    (hlm : LitMarksClear mv lm0) : DedupLmInv F_cur mv cv l off off wstk0 lm0 :=
  fun x hx hnz => absurd (hlm x hx) hnz

private theorem dedupLmInv_pres_write {F_cur : List (List Nat)} {mv cv l off q q' : Nat}
    {wstkP wstkP' : List (BitVec 32)} {lmP : List (BitVec 8)}
    (hinv : DedupLmInv F_cur mv cv l off q wstkP lmP)
    (hq : q ≤ q') (hpre : ∀ k, off ≤ k → k < q → wstkP'[k]? = wstkP[k]?) :
    DedupLmInv F_cur mv cv l off q' wstkP' lmP := by
  intro x hx hnz
  obtain ⟨hxcv, hent, k, hk1, hk2, w, hwk, hbin, hot⟩ := hinv x hx hnz
  exact ⟨hxcv, hent, k, hk1, by omega, w, by rw [hpre k hk1 hk2]; exact hwk, hbin, hot⟩

private theorem dedupLmInv_step_bin {F_cur : List (List Nat)} {mv cv l off q : Nat}
    {wstkP : List (BitVec 32)} {lmP : List (BitVec 8)} {w0 : BitVec 32}
    (hinv : DedupLmInv F_cur mv cv l off q wstkP lmP) (hws_lt : q < wstkP.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hoff_le : off ≤ q) :
    DedupLmInv F_cur mv cv l off (q + 1) (wstkP.set q w0)
      (lmP.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) := by
  intro x hx hnz
  by_cases hxe : x = (w0 &&& 0x7FFFFFFF#32).toNat
  · subst hxe
    refine ⟨hot_lt, hent, q, hoff_le, by omega, w0, ?_, hbin, rfl⟩
    rw [List.getElem?_set_self hws_lt]
  · rw [List.getElem?_set_ne (Ne.symm hxe)] at hnz
    obtain ⟨hxcv, hentx, k, hk1, hk2, w, hwk, hbinw, hotw⟩ := hinv x hx hnz
    refine ⟨hxcv, hentx, k, hk1, by omega, w, ?_, hbinw, hotw⟩
    rw [List.getElem?_set_ne (by omega)]; exact hwk

private theorem dedup_denseWatchesInv_shrink {F_cur : List (List Nat)} {cv al wlen l q : Nat}
    {ar wvec wstk0 wstkC : List (BitVec 32)}
    (hw : DenseWatchesInv F_cur cv al wlen ar wvec wstk0)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hoff_le : watchOff wvec l ≤ q) (hq_le : q ≤ watchOff wvec l + watchSize wvec l)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstkC[idx]? = wstk0[idx]?)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstkC l (watchOff wvec l) (q - watchOff wvec l)) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - watchOff wvec l))
    WatchStackLayout cv wlen wvec' wstkC ∧
    DenseWatchesInv F_cur cv al wlen ar wvec' wstkC := by
  intro wvec'
  have hq32 : q - watchOff wvec l < 2 ^ 32 := by
    have : watchSize wvec l < 2 ^ 32 := (wvec[2 * l + 1]?.getD 0#32).isLt
    omega
  have hlay' : WatchStackLayout cv wlen wvec' wstkC :=
    watchStackLayout_shrink_slice hw.layout hl h2l1 (by omega) hq32 hout
      (fun k hk => denseWatchSliceOk_ne_sentinel hslice k hk)
  refine ⟨hlay', ⟨hlay', fun j hj => ?_⟩⟩
  by_cases hjl : j = l
  · subst hjl
    have hoff' : watchOff wvec' j = watchOff wvec j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    have hsz' : watchSize wvec' j = q - watchOff wvec j := by
      unfold watchSize; dsimp only [wvec']
      rw [List.getElem?_set_self h2l1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq32]
    rw [hoff', hsz']; exact hslice
  · have hoff' : watchOff wvec' j = watchOff wvec j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    have hsz' : watchSize wvec' j = watchSize wvec j := by
      unfold watchSize; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    rw [hoff', hsz']
    refine denseWatchSliceOk_relocate (fun k hk => ?_) (hw.slices j hj)
    by_cases hszl : watchSize wvec l = 0
    · exact hout (watchOff wvec j + k) (by omega)
    · have hdisj := hw.layout.disjoint j l hj hl hjl (by omega) (by omega)
      exact hout (watchOff wvec j + k) (by omega)

private theorem dedup_after_shrink_state {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l : Nat} (q_nat : Nat)
    {nbP wu' : BitVec 64} {flP wvec' wstkC : List (BitVec 32)} {lmC : List (BitVec 8)}
    (hfr : ForwardDenseFrame h0 hL) (hwl_eq : hL.wlen = h0.wlen)
    (har_eq : vsL.arena = vs0.arena)
    (hb : DenseHdrBounds hL) (hlen : ArrLensOk hL dedupBinsArrs vsL)
    (hw : CoreWitnessInv F0 F_cur hL vsL) (hdm0 : h0.dense_mode ≠ 0#64)
    (hl : l < 2 * hL.cur_vars.toNat) (h2l1 : 2 * l + 1 < vsL.watch_vec.length)
    (hq_eq : wvec' = vsL.watch_vec.set (2 * l + 1)
      (BitVec.ofNat 32 (q_nat - watchOff vsL.watch_vec l)))
    (hoff_q : watchOff vsL.watch_vec l ≤ q_nat)
    (hq_end : q_nat ≤ watchOff vsL.watch_vec l + watchSize vsL.watch_vec l)
    (hfl_len : flP.length = hL.max_vars.toNat) (hlm_len : lmC.length = 2 * hL.max_vars.toNat)
    (hws_len : wstkC.length = hL.wcap.toNat)
    (hout : ∀ idx, idx < watchOff vsL.watch_vec l ∨
      watchOff vsL.watch_vec l + watchSize vsL.watch_vec l ≤ idx →
      wstkC[idx]? = vsL.watch_stk[idx]?)
    (hslice : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkC l
      (watchOff vsL.watch_vec l) (q_nat - watchOff vsL.watch_vec l)) :
    let hU := (hL.set_num_binary nbP).set_wusable wu'
    let vsU := { vsL with watch_vec := wvec', watch_stk := wstkC, lit_mark := lmC, flags := flP }
    ForwardDenseFrame h0 hU ∧ hU.wlen = h0.wlen ∧ vsU.arena = vs0.arena ∧
    DenseHdrBounds hU ∧ ArrLensOk hU dedupBinsArrs vsU ∧
    CoreWitnessInv F0 F_cur hU vsU := by
  intro hU vsU
  have hdmL : hL.dense_mode ≠ 0#64 := by rw [hfr.dense_mode]; exact hdm0
  have hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk := by
    have hmw := hw.watches; simp only [ModeWatchesInv, hdmL, ↓reduceIte] at hmw; exact hmw
  have hdwU : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena wvec' wstkC := by
    rw [hq_eq]
    exact (dedup_denseWatchesInv_shrink hdwL hl h2l1 hoff_q hq_end hout hslice).2
  have hmwU : ModeWatchesInv F_cur hU.cur_vars.toNat hU.arena_len.toNat hU.wlen.toNat
      hU.dense_mode vsU.arena vsU.watch_vec vsU.watch_stk := by
    have hdmU : hU.dense_mode ≠ 0#64 := hdmL
    simp only [ModeWatchesInv, hdmU, ↓reduceIte]; exact hdwU
  have hfrU : ForwardDenseFrame h0 hU :=
    hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hfr.cur_level_zero⟩
  have hbU : DenseHdrBounds hU :=
    denseHdrBounds_set_wusable (denseHdrBounds_set_num_binary hb nbP) wu'
  have hlenU : ArrLensOk hU dedupBinsArrs vsU := by
    intro a ha
    cases a with
    | watch_vec =>
      have hwv := hlen .watch_vec (by decide)
      simp only [arrset_simp] at hwv ⊢
      change wvec'.length = 4 * hL.max_vars.toNat
      rw [hq_eq, List.length_set]; exact hwv
    | watch_stk => simp only [arrset_simp, hU, vsU]; exact hws_len
    | lit_mark => simp only [arrset_simp, hU, vsU]; exact hlm_len
    | flags => simp only [arrset_simp, hU, vsU]; exact hfl_len
    | _ => exact hlen _ ha
  have hwU : CoreWitnessInv F0 F_cur hU vsU :=
    coreWitnessInv_update_arena_watches_lvl0 hw hfr.cur_level_zero rfl hfr.cur_level_zero rfl
      hw.inconsistent_sound rfl rfl rfl rfl rfl rfl hw.arena hmwU
  exact ⟨hfrU, hwl_eq, har_eq, hbU, hlenU, hwU⟩

private theorem dedup_after_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hU : FullHdr} {vs0 vsU vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hfrU : ForwardDenseFrame h0 hU) (hwlU : hU.wlen = h0.wlen)
    (harU : vsU.arena = vs0.arena) (hbU : DenseHdrBounds hU)
    (hlenU : ArrLensOk hU dedupBinsArrs vsU) (hwU : CoreWitnessInv F0 F_cur hU vsU)
    (hlmU : LitMarksClear hU.max_vars.toNat vsU.lit_mark)
    (hpost : AssignUnitPost F0 F_cur hU
      (assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vsU vs' lit ok) :
    let h' := assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
    ForwardDenseFrame h0 h' ∧ h'.wlen = h0.wlen ∧ vs'.arena = vs0.arena ∧
    DenseHdrBounds h' ∧ ArrLensOk h' dedupBinsArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ LitMarksClear h'.max_vars.toNat vs'.lit_mark := by
  intro h'
  have hfrStep : ForwardDenseFrame hU h' :=
    forwardDenseFrame_of_assignUnitHdr _ _ _ _ _ _ _ _ _ _ _ _ _ hpost.cur_level_zero
  have hfr' : ForwardDenseFrame h0 h' := hfrU.trans hfrStep
  have hcv' : h'.cur_vars = hU.cur_vars := hfrStep.hdr.cur_vars
  have hal' : h'.arena_len = hU.arena_len := hfrStep.arena_len
  have hwl' : h'.wlen = hU.wlen := rfl
  have hdm' : h'.dense_mode = hU.dense_mode := hfrStep.dense_mode
  have hmv' : h'.max_vars = hU.max_vars := congrArg FullHdrCfg.max_vars hfrStep.hdr.cfg
  have har' : vs'.arena = vsU.arena := hpost.unowned_eq .arena (by decide)
  have hwv' : vs'.watch_vec = vsU.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws' : vs'.watch_stk = vsU.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hlm' : vs'.lit_mark = vsU.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hb' : DenseHdrBounds h' :=
    ⟨hbU.max_vars_lt, hbU.arena_cap_lt, hbU.wcap_lt, hbU.cur_vars_le, hbU.arena_len_le,
     hbU.wlen_le, hpost.ok_post.trail_end_le, hpost.ok_post.propagated_le⟩
  have hlen' : ArrLensOk h' dedupBinsArrs vs' := by
    intro a ha
    by_cases hmem : a ∈ assignUnitArrs
    · exact hpost.ok_post.arr_lens a hmem
    · have heq := hpost.unowned_eq a hmem
      have h0a := hlenU a ha
      have hexp : expectedArrLen h' a = expectedArrLen hU a := by cases a <;> rfl
      rw [hexp, ← h0a]
      cases a <;> simpa [arrset_simp] using congrArg List.length heq
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok_post.trail_ok hpost.cur_level_zero
      (by rw [hcv', hal', har']; exact hwU.arena)
      (by rw [hcv', hal', hwl', hdm', har', hwv', hws']; exact hwU.watches)
      (by rw [hal', har']; exact hwU.srch_ok)
  exact ⟨hfr', hwl'.trans hwlU, har'.trans harU, hb', hlen', hw',
    by rw [hmv', hlm']; exact hlmU⟩

private theorem dedup_xor1_lt {x n : Nat} (hx : x < 2 * n) : (x ^^^ 1) < 2 * n := by
  have hdiv : (x ^^^ 1) / 2 = x / 2 := litVar_litNeg x
  omega

private theorem dedup_clear_step {mv q c : Nat}
    {wstkP : List (BitVec 32)} {lmC : List (BitVec 8)}
    (hc_lt : c < q) (hws_lt : c < wstkP.length)
    (hrem : ∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x)
    (hbin : (wstkP[c] &&& 0x80000000#32) ≠ 0#32)
    (hot_lt : (wstkP[c] &&& 0x7FFFFFFF#32).toNat < lmC.length) :
    ∀ x < 2 * mv, (lmC.set (wstkP[c] &&& 0x7FFFFFFF#32).toNat 0#8)[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c + 1 ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x := by
  intro x hx hnz
  by_cases hxe : x = (wstkP[c] &&& 0x7FFFFFFF#32).toNat
  · subst hxe; rw [List.getElem?_set_self hot_lt, Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxe)] at hnz
    obtain ⟨k, hk1, hk2, w, hwk, hbinw, hotw⟩ := hrem x hx hnz
    have hne : k ≠ c := by
      intro hkc; subst hkc
      rw [List.getElem?_eq_getElem hws_lt] at hwk
      have := Option.some.inj hwk; subst this
      exact hxe hotw.symm
    exact ⟨k, by omega, hk2, w, hwk, hbinw, hotw⟩

private theorem dedup_clear_skip {mv q c : Nat}
    {wstkP : List (BitVec 32)} {lmC : List (BitVec 8)} (hws_lt : c < wstkP.length)
    (hrem : ∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x)
    (hnb : (wstkP[c] &&& 0x80000000#32) = 0#32) :
    ∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c + 1 ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x := by
  intro x hx hnz
  obtain ⟨k, hk1, hk2, w, hwk, hbinw, hotw⟩ := hrem x hx hnz
  have hne : k ≠ c := by
    intro hkc; subst hkc
    rw [List.getElem?_eq_getElem hws_lt] at hwk
    have := Option.some.inj hwk; subst this
    exact hbinw hnb
  exact ⟨k, by omega, hk2, w, hwk, hbinw, hotw⟩

private theorem dedup_set2_occ {F_cur : List (List Nat)} {cv al off q : Nat}
    {ar wstkP : List (BitVec 32)} {l : Nat} {w0 w1 : BitVec 32}
    (hpre : DenseWatchSliceOk F_cur cv al ar wstkP l off (q - off))
    (hoff_le : off ≤ q) (hq1_lt : q + 1 < wstkP.length)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hsz3 : 3 ≤ w0.toNat)
    (hcr_lt : w1.toNat < 0x80000000) (href : w1.toNat ∈ arenaClauseRefs ar al) :
    DenseWatchSliceOk F_cur cv al ar ((wstkP.set q w0).set (q + 1) w1) l off (q + 2 - off) := by
  have hcpy : ∀ k < q - off,
      ((wstkP.set q w0).set (q + 1) w1)[off + k]? = wstkP[off + k]? := by
    intro k hk; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hw0 : ((wstkP.set q w0).set (q + 1) w1)[off + (q - off)]? = some w0 := by
    rw [show off + (q - off) = q by omega, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  have hw1 : ((wstkP.set q w0).set (q + 1) w1)[off + (q - off) + 1]? = some w1 := by
    rw [show off + (q - off) + 1 = q + 1 by omega, List.getElem?_set_self (by
      rw [List.length_set]; omega)]
  rw [show q + 2 - off = (q - off) + 2 by omega]
  exact denseWatchSliceOk_append_occ hcpy hpre hw0 hw1 hnb hsz3 hcr_lt href

private theorem dedup_set1_bin {F_cur : List (List Nat)} {cv al off q : Nat}
    {ar wstkP : List (BitVec 32)} {l : Nat} {w0 : BitVec 32}
    (hpre : DenseWatchSliceOk F_cur cv al ar wstkP l off (q - off))
    (hoff_le : off ≤ q) (hq_lt : q < wstkP.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    DenseWatchSliceOk F_cur cv al ar (wstkP.set q w0) l off (q + 1 - off) := by
  have hcpy : ∀ k < q - off, (wstkP.set q w0)[off + k]? = wstkP[off + k]? := by
    intro k hk; rw [List.getElem?_set_ne (by omega)]
  have hw0 : (wstkP.set q w0)[off + (q - off)]? = some w0 := by
    rw [show off + (q - off) = q by omega, List.getElem?_set_self hq_lt]
  rw [show q + 1 - off = (q - off) + 1 by omega]
  exact denseWatchSliceOk_append_bin hcpy hpre hw0 hbin hne hot_lt hent

private theorem dedup_step_pack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp nbP wu' : BitVec 64} {flP wvec' wstkC : List (BitVec 32)} {lmC : List (BitVec 8)}
    {F : FwdExtraFrame} (hF : FwdFrameOk F) (hcfgL : h0.CfgEq hL)
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hm : (Eq (((hL.set_num_binary nbP).set_wusable wu').At hp) ⋆
      array (t := i32) h0.watch_vec wvec' ⋆ array (t := i32) h0.watch_stk wstkC ⋆
      array (t := i8) h0.lit_mark lmC ⋆ array (t := i32) h0.flags flP ⋆
      array (t := i8) h0.values vsL.values ⋆ ArrSet hL dedupRestArrs vsL ⋆
      F hp (hL.set_num_binary nbP) ⋆ R) m') :
    let hU := (hL.set_num_binary nbP).set_wusable wu'
    let vsU := { vsL with watch_vec := wvec', watch_stk := wstkC, lit_mark := lmC, flags := flP }
    (Eq (hU.At hp) ⋆ ArrSet hU dedupBinsArrs vsU ⋆ F hp hU ⋆ R) m' := by
  intro hU vsU
  have hFeq : F hp (hL.set_num_binary nbP) = F hp hU :=
    hF hp _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrest : ArrSet hL dedupRestArrs vsL = ArrSet hU dedupRestArrs vsU :=
    dedup_rest_congr_set rfl (fun a ha => by
      cases a <;> first | rfl | exact absurd (by decide) ha)
  have hptrs : hU.watch_vec = h0.watch_vec ∧ hU.watch_stk = h0.watch_stk ∧
      hU.lit_mark = h0.lit_mark ∧ hU.flags = h0.flags ∧ hU.values = h0.values :=
    ⟨congrArg FullHdrCfg.watch_vec hcfgL, congrArg FullHdrCfg.watch_stk hcfgL,
     congrArg FullHdrCfg.lit_mark hcfgL, congrArg FullHdrCfg.flags hcfgL,
     congrArg FullHdrCfg.values hcfgL⟩
  rw [dedup_carve_direct hU vsU, hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2,
    ← hrest, ← hFeq]
  simpa only [vsU, sep_assoc] using hm

private theorem dedup_pack_exit_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : FwdExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfgL : h0.CfgEq hL)
    (hmL : (Eq (hL.At hp) ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i8) h0.lit_mark vsL.lit_mark ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i8) h0.values vsL.values ⋆
      ArrSet hL dedupRestArrs vsL ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ ArrSet hL dedupBinsArrs vsL ⋆ F hp hL ⋆ R) mL := by
  rw [dedup_carve_direct hL vsL]
  have hptrs : hL.watch_vec = h0.watch_vec ∧ hL.watch_stk = h0.watch_stk ∧
      hL.lit_mark = h0.lit_mark ∧ hL.flags = h0.flags ∧ hL.values = h0.values :=
    ⟨congrArg FullHdrCfg.watch_vec hcfgL, congrArg FullHdrCfg.watch_stk hcfgL,
     congrArg FullHdrCfg.lit_mark hcfgL, congrArg FullHdrCfg.flags hcfgL,
     congrArg FullHdrCfg.values hcfgL⟩
  rw [hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2]
  simpa only [sep_assoc] using hmL

private theorem dedup_unpack_mem {h0 h' : FullHdr} {vs' : ArrVals}
    {hp : BitVec 64} {F : FwdExtraFrame} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcfg' : h0.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ F hp h' ⋆ R) m') :
    (Eq (h'.At hp) ⋆ array (t := i32) h0.watch_vec vs'.watch_vec ⋆
      array (t := i32) h0.watch_stk vs'.watch_stk ⋆ array (t := i8) h0.lit_mark vs'.lit_mark ⋆
      array (t := i32) h0.flags vs'.flags ⋆ array (t := i8) h0.values vs'.values ⋆
      ArrSet h' dedupRestArrs vs' ⋆ F hp h' ⋆ R) m' := by
  rw [dedup_carve_direct h' vs'] at hm
  have hptrs : h'.watch_vec = h0.watch_vec ∧ h'.watch_stk = h0.watch_stk ∧
      h'.lit_mark = h0.lit_mark ∧ h'.flags = h0.flags ∧ h'.values = h0.values :=
    ⟨congrArg FullHdrCfg.watch_vec hcfg', congrArg FullHdrCfg.watch_stk hcfg',
     congrArg FullHdrCfg.lit_mark hcfg', congrArg FullHdrCfg.flags hcfg',
     congrArg FullHdrCfg.values hcfg'⟩
  rw [← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.1, ← hptrs.2.2.2.1, ← hptrs.2.2.2.2]
  simpa only [sep_assoc] using hm

private def DedupHdrRestBox (F : FwdExtraFrame) (hp : BitVec 64) (h0 hL : FullHdr)
    (vsL : ArrVals) (R : Mem 64 → Prop) (nb : BitVec 64) : Mem 64 → Prop :=
  Eq ((hL.set_num_binary nb).At hp) ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
    ArrSet hL dedupRestArrs vsL ⋆ F hp (hL.set_num_binary nb) ⋆ R

private def DedupPValsHdrBox (F : FwdExtraFrame) (hp : BitVec 64) (h0 hL : FullHdr)
    (vsL : ArrVals) (R : Mem 64 → Prop) (nb : BitVec 64) : Mem 64 → Prop :=
  array (t := i8) h0.values vsL.values ⋆ DedupHdrRestBox F hp h0 hL vsL R nb

private abbrev DedupHeap (F : FwdExtraFrame) (hp : BitVec 64) (h0 hL : FullHdr)
    (vsL : ArrVals) (R : Mem 64 → Prop) (nb : BitVec 64) (wstk : List (BitVec 32))
    (lm : List (BitVec 8)) (fl : List (BitVec 32)) (m : Mem 64) : Prop :=
  (array (t := i32) h0.watch_stk wstk ⋆ array (t := i8) h0.lit_mark lm ⋆
    array (t := i32) h0.flags fl ⋆ DedupPValsHdrBox F hp h0 hL vsL R nb) m

private abbrev DedupOuterSt := BitVec 64 × FullHdr × ArrVals

private def DedupOuterInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    DedupOuterSt → Mem 64 → Prop := fun (l, hL, vsL) mL =>
  l.toNat ≤ 2 * h0.cur_vars.toNat ∧
  ForwardDenseFrame h0 hL ∧ hL.wlen = h0.wlen ∧ vsL.arena = vs0.arena ∧
  DenseHdrBounds hL ∧ ArrLensOk hL dedupBinsArrs vsL ∧
  CoreWitnessInv F0 F_cur hL vsL ∧ LitMarksClear hL.max_vars.toNat vsL.lit_mark ∧
  (Eq (hL.At hp) ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
    array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i8) h0.lit_mark vsL.lit_mark ⋆
    array (t := i32) h0.flags vsL.flags ⋆ array (t := i8) h0.values vsL.values ⋆
    ArrSet hL dedupRestArrs vsL ⋆ F hp hL ⋆ R) mL

private abbrev DedupPSt :=
  BitVec 64 × BitVec 64 × Bool × BitVec 64 ×
    List (BitVec 32) × List (BitVec 8) × List (BitVec 32)

private def DedupPInv (F : FwdExtraFrame) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 hL : FullHdr) (vsL : ArrVals) (R : Mem 64 → Prop)
    (l offv endv : BitVec 64) : DedupPSt → Mem 64 → Prop :=
  fun (p, q, ul, nbP, wstkP, lmP, flP) mP =>
    offv.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ endv.toNat ∧
    wstkP.length = h0.wcap.toNat ∧ lmP.length = 2 * h0.max_vars.toNat ∧
    flP.length = h0.max_vars.toNat ∧
    (∀ idx, idx < offv.toNat ∨ q.toNat ≤ idx → wstkP[idx]? = vsL.watch_stk[idx]?) ∧
    DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      wstkP l.toNat offv.toNat (q.toNat - offv.toNat) ∧
    DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat p.toNat (endv.toNat - p.toNat) ∧
    DedupLmInv F_cur h0.max_vars.toNat hL.cur_vars.toNat l.toNat offv.toNat
      q.toNat wstkP lmP ∧
    (ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat])) ∧
    DedupHeap F hp h0 hL vsL R nbP wstkP lmP flP mP

private theorem dedup_occ_step_inv {F : FwdExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop}
    {l offv endv p q nbP : BitVec 64} {ul : Bool}
    {wstkP pk1 pk2 flP : List (BitVec 32)} {lmP : List (BitVec 8)} {mP2 : Mem 64}
    {w1 : BitVec 32} (hp_ws : p.toNat < wstkP.length)
    (hoff_q : offv.toNat ≤ q.toNat) (hq_p : q.toNat ≤ p.toNat)
    (hwsP : wstkP.length = h0.wcap.toNat) (hlmP : lmP.length = 2 * h0.max_vars.toNat)
    (hflP : flP.length = h0.max_vars.toNat)
    (houtP : ∀ idx, idx < offv.toNat ∨ q.toNat ≤ idx → wstkP[idx]? = vsL.watch_stk[idx]?)
    (hprefP : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      wstkP l.toNat offv.toNat (q.toNat - offv.toNat))
    (hlmInvP : DedupLmInv F_cur h0.max_vars.toNat hL.cur_vars.toNat l.toNat offv.toNat
      q.toNat wstkP lmP)
    (hulP : ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))
    (hnb0 : (wstkP[p.toNat] &&& 0x80000000#32) = 0#32)
    (hrem2 : 2 ≤ endv.toNat - p.toNat) (hw1_some : vsL.watch_stk[p.toNat + 1]? = some w1)
    (hsz3 : 3 ≤ wstkP[p.toNat].toNat) (hcr_lt : w1.toNat < 0x80000000)
    (href1 : w1.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hrem_next : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat (p.toNat + 2) (endv.toNat - p.toNat - 2))
    (hp2_n : (p + 1 + 1).toNat = p.toNat + 2) (hq1_n : (q + 1).toNat = q.toNat + 1)
    (hq2_n : (q + 2).toNat = q.toNat + 2) (hq1_ws : q.toNat + 1 < wstkP.length)
    (hp1_ws : p.toNat + 1 < wstkP.length)
    (hpk1 : pk1 = wstkP.set q.toNat wstkP[p.toNat])
    (hpk2 : pk2 = pk1.set (q + 1).toNat
      (pk1[p.toNat + 1]'(by rw [hpk1, List.length_set]; omega)))
    (hmP2 : DedupHeap F hp h0 hL vsL R nbP pk2 lmP flP mP2) :
    DedupPInv F F_cur hp h0 hL vsL R l offv endv
      (p + 1 + 1, q + 2, ul, nbP, pk2, lmP, flP) mP2 := by
  have hpk1_p1 : pk1[p.toNat + 1]'(by rw [hpk1, List.length_set]; omega) = w1 := by
    have h1 : pk1[p.toNat + 1]? = some w1 := by
      rw [hpk1, List.getElem?_set_ne (by omega), houtP (p.toNat + 1) (by omega), hw1_some]
    rw [List.getElem?_eq_getElem (by rw [hpk1, List.length_set]; omega)] at h1
    exact Option.some.inj h1
  have hpk2_eq : pk2 = (wstkP.set q.toNat wstkP[p.toNat]).set (q.toNat + 1) w1 := by
    rw [hpk2, hpk1_p1, hpk1, hq1_n]
  refine ⟨by rw [hq2_n]; omega, by rw [hq2_n, hp2_n]; omega, by rw [hp2_n]; omega,
    by rw [hpk2_eq, List.length_set, List.length_set]; exact hwsP, hlmP, hflP, ?_, ?_, ?_, ?_,
    hulP, hmP2⟩
  · intro idx hidx
    rw [hpk2_eq, List.getElem?_set_ne (by rw [hq2_n] at hidx; omega),
      List.getElem?_set_ne (by rw [hq2_n] at hidx; omega)]
    exact houtP idx (by rw [hq2_n] at hidx; omega)
  · rw [hpk2_eq, hq2_n]
    exact dedup_set2_occ hprefP hoff_q hq1_ws hnb0 hsz3 hcr_lt href1
  · rw [hp2_n]
    simpa only [show endv.toNat - (p.toNat + 2) = endv.toNat - p.toNat - 2 by omega] using hrem_next
  · rw [hpk2_eq, hq2_n]
    exact dedupLmInv_pres_write hlmInvP (by omega) fun k hk1 hk2 => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem dedup_bin_keep_inv {F : FwdExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop}
    {l offv endv p q nbP : BitVec 64} {ul' : Bool}
    {wstkP wstk' flP : List (BitVec 32)} {lmP lm' : List (BitVec 8)} {m2 : Mem 64}
    {w0 : BitVec 32} (hoff_q : offv.toNat ≤ q.toNat) (hq_p : q.toNat ≤ p.toNat)
    (hp_lt : p.toNat < endv.toNat) (hq_ws : q.toNat < wstkP.length)
    (hwsP : wstkP.length = h0.wcap.toNat) (hlmP : lmP.length = 2 * h0.max_vars.toNat)
    (hflP : flP.length = h0.max_vars.toNat)
    (houtP : ∀ idx, idx < offv.toNat ∨ q.toNat ≤ idx → wstkP[idx]? = vsL.watch_stk[idx]?)
    (hprefP : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      wstkP l.toNat offv.toNat (q.toNat - offv.toNat))
    (hrem_p1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat (p + 1).toNat (endv.toNat - (p + 1).toNat))
    (hlmInvP : DedupLmInv F_cur h0.max_vars.toNat hL.cur_vars.toNat l.toNat offv.toNat
      q.toNat wstkP lmP)
    (hul' : ul' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))
    (hbin0 : (w0 &&& 0x80000000#32) ≠ 0#32) (hne0 : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * hL.cur_vars.toNat)
    (hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hp1_n : (p + 1).toNat = p.toNat + 1) (hq1_n : (q + 1).toNat = q.toNat + 1)
    (hwstk' : wstk' = wstkP.set q.toNat w0)
    (hlm' : lm' = lmP.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8)
    (hm2 : DedupHeap F hp h0 hL vsL R nbP wstk' lm' flP m2) :
    DedupPInv F F_cur hp h0 hL vsL R l offv endv
      (p + 1, q + 1, ul', nbP, wstk', lm', flP) m2 := by
  refine ⟨by rw [hq1_n]; omega, by rw [hq1_n, hp1_n]; omega, by rw [hp1_n]; omega,
    by rw [hwstk', List.length_set]; exact hwsP, by rw [hlm', List.length_set]; exact hlmP, hflP,
    ?_, ?_, hrem_p1, ?_, hul', hm2⟩
  · intro idx hidx
    rw [hwstk', List.getElem?_set_ne (by rw [hq1_n] at hidx; omega)]
    exact houtP idx (by rw [hq1_n] at hidx; omega)
  · rw [hwstk', hq1_n]; exact dedup_set1_bin hprefP hoff_q hq_ws hbin0 hne0 hot_lt hent0
  · rw [hwstk', hlm', hq1_n]; exact dedupLmInv_step_bin hlmInvP hq_ws hbin0 hot_lt hent0 hoff_q

private theorem dedup_mk_assign_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hU : FullHdr} {vsU : ArrVals}
    (hb : DenseHdrBounds hU) (hlen : ArrLensOk hU dedupBinsArrs vsU)
    (hw : CoreWitnessInv F0 F_cur hU vsU) : AssignUnitOk F0 F_cur hU vsU :=
  ⟨hb.max_vars_lt, hb.cur_vars_le, hb.trail_end_le, hb.propagated_le, hU.cur_level.isLt,
   fun a ha => hlen a (assignUnitArrs_sub_dedupBins ha), coreWitnessInv_to_clauseTrailOk hw⟩

private theorem dedup_pack_assign_post {hU : FullHdr} {vsU vs' : ArrVals}
    {hp te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {F : FwdExtraFrame} {R : Mem 64 → Prop} {m' : Mem 64}
    (hun : ∀ a, a ∉ assignUnitArrs → vs' a = vsU a)
    (hm' : (Eq ((assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
        qf' ql').At hp) ⋆
      ArrSet (assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
        assignUnitArrs vs' ⋆
      F hp (assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql') ⋆
      (ArrSet hU dedupAssignRest vsU ⋆ R)) m') :
    let h' := assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
    (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ F hp h' ⋆ R) m' := by
  intro h'
  rw [dedup_carve_assign h' vs', ← dedup_assign_rest_congr (h := hU) (h' := h') rfl hun]
  exact dedup_sep_to_assign.mpr hm'

private theorem dedup_qsub32 {offv q : BitVec 64} (hoff_q : offv.toNat ≤ q.toNat) :
    (q - offv).setWidth 32 = BitVec.ofNat 32 (q.toNat - offv.toNat) := by grind

private noncomputable def dedupClearLmAst (wstkPtr lmPtr offv q : BitVec 64)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
              args := (Arg.var p.fst, Arg.var q, PUnit.unit) }
            fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.group (sig := [[]])
                (fun Js2 =>
                  Blocks.cons
                    (fun _ =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                        fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
                    Blocks.nil)
                fun Js2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                  fun p_2 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var wstkPtr, Arg.var p_2.fst, PUnit.unit) }
                    fun p_3 =>
                    Expr.load i32 (Arg.var p_3.fst) fun ld =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.and i32,
                          args := (Arg.var ld, Arg.imm 2147483648, PUnit.unit) }
                        fun p_4 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                            args := (Arg.var p_4.fst, Arg.imm 0, PUnit.unit) }
                          fun p_5 =>
                          Expr.jnz (Arg.var p_5.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                              fun p =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var wstkPtr, Arg.var p.fst, PUnit.unit) }
                                fun p =>
                                Expr.load i32 (Arg.var p.fst) fun ld =>
                                  Expr.let_
                                    { sig := [i32, i32], code := OpCode.and i32,
                                      args := (Arg.var ld, Arg.imm 2147483647, PUnit.unit) }
                                    fun p =>
                                    Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var p.fst, PUnit.unit) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var lmPtr, Arg.var p.fst, PUnit.unit) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i32], code := OpCode.trunc 32 8,
                                            args := (Arg.imm 0, PUnit.unit) }
                                          fun p_6 =>
                                          Expr.store (Arg.var p_6.fst) (Arg.var p.fst)
                                            (Expr.jump Js2.fst PUnit.unit))
                            (Expr.jump Js2.fst PUnit.unit))
              cont)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var offv, PUnit.unit)

private theorem dedup_clear_lm_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (F_cur : List (List Nat)) (mv cv al l : Nat) (ar wstkP : List (BitVec 32))
    (lmP : List (BitVec 8)) (wstkPtr lmPtr offv q : BitVec 64)
    (R_sub : Mem 64 → Prop) (cont : Expr Val Cont [.bool]) (mP : Mem 64)
    (hcv_le : cv ≤ mv) (hoff_q : offv.toNat ≤ q.toNat)
    (hq_ws : q.toNat ≤ wstkP.length) (hws_lt : wstkP.length < 2 * 2 ^ 28)
    (hlmP : lmP.length = 2 * mv)
    (hprefP : DenseWatchSliceOk F_cur cv al ar wstkP l offv.toNat (q.toNat - offv.toNat))
    (hrem0 : ∀ x < 2 * mv, lmP[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, offv.toNat ≤ k ∧ k < q.toNat ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x)
    (hmP : (array (t := i32) wstkPtr wstkP ⋆ array (t := i8) lmPtr lmP ⋆ R_sub) mP)
    (hCont : ∀ (lmC : List (BitVec 8)) (mC : Mem 64),
      lmC.length = 2 * mv → LitMarksClear mv lmC →
      (array (t := i32) wstkPtr wstkP ⋆ array (t := i8) lmPtr lmC ⋆ R_sub) mC →
      wp Γ Q X cont mC) :
    wp Γ Q X (dedupClearLmAst wstkPtr lmPtr offv q cont) mP := by
  unfold dedupClearLmAst
  let Inv : (BitVec 64 × List (BitVec 8)) → Mem 64 → Prop := fun (c, lmC) mC =>
    offv.toNat ≤ c.toNat ∧ c.toNat ≤ q.toNat ∧ lmC.length = 2 * mv ∧
    (∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c.toNat ≤ k ∧ k < q.toNat ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x) ∧
    (array (t := i32) wstkPtr wstkP ⋆ array (t := i8) lmPtr lmC ⋆ R_sub) mC
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 8)) (fun s => s.1)
    (fun s => q.toNat - s.1.toNat) Inv ?_ ?_
  · intro _ hC1
    sym =>
      fsteps_nogrp
      ftactic => exact hC1 (offv, lmP) mP ⟨Nat.le_refl _, hoff_q, hlmP, hrem0, hmP⟩
  · rintro _ ⟨c, lmC⟩ mC ⟨hoff_c, hc_le, hlmC, hremC, hmC⟩ hC1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc_lt : c.toNat < q.toNat := by assumption
          have hc1_n : (c + 1).toNat = c.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have hc_ws : c.toNat < wstkP.length := by omega
          refine wp_join_state0 (α := List (BitVec 8))
            (fun lm' m' => lm'.length = 2 * mv ∧
              (∀ x < 2 * mv, lm'[x]?.getD 0#8 ≠ 0#8 →
                ∃ k, c.toNat + 1 ≤ k ∧ k < q.toNat ∧ ∃ w : BitVec 32,
                  wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
                  (w &&& 0x7FFFFFFF#32).toNat = x) ∧
              (array (t := i32) wstkPtr wstkP ⋆ array (t := i8) lmPtr lm' ⋆ R_sub) m') ?_ ?_
          · intro _ lm' m' ⟨hlm', hrem', hm'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hC1 (c + 1, lm') m' (by dsimp only; rw [hc1_n]; omega)
                  ⟨by rw [hc1_n]; omega, by rw [hc1_n]; omega, hlm',
                   by simpa only [hc1_n] using hrem', hm'⟩
          · intro _ hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbin_c : (wstkP[c.toNat] &&& 0x80000000#32) ≠ 0#32 := by
                    intro heq
                    exact (by assumption : ¬(wstkP[c.toNat] &&& 2147483648) = 0)
                      (by simpa using heq)
                  have hot_c : (wstkP[c.toNat] &&& 0x7FFFFFFF#32).toNat < lmC.length := by
                    have h1 := denseWatchSliceOk_word_bin_lt hprefP
                      (c.toNat - offv.toNat) (by omega) wstkP[c.toNat]
                      (by rw [show offv.toNat + (c.toNat - offv.toNat) = c.toNat by omega,
                        List.getElem?_eq_getElem hc_ws])
                      hbin_c
                    omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m' lm' lm'_h _ hm'
                      refine hJ lm' m'
                        ⟨by rw [lm'_h, List.length_set]; exact hlmC, ?_,
                         by simpa only [sep_assoc] using hm'⟩
                      rw [lm'_h, ← bv32_and_7fffffff_toNat]
                      exact dedup_clear_step hc_lt hc_ws hremC hbin_c hot_c
              · ftactic =>
                  have hnb_c : (wstkP[c.toNat] &&& 0x80000000#32) = 0#32 := by
                    simpa using (by assumption : (wstkP[c.toNat] &&& 2147483648) = 0)
                  exact hJ lmC mC ⟨hlmC, dedup_clear_skip hc_ws hremC hnb_c, hmC⟩
      · ftactic =>
          have hc_eq : c.toNat = q.toNat := by omega
          have hlm_clear : LitMarksClear mv lmC := by
            intro x hx
            by_cases hnz : lmC[x]?.getD 0#8 = 0#8
            · exact hnz
            · exfalso; obtain ⟨k, hk1, hk2, _⟩ := hremC x hx hnz; omega
          exact hCont lmC mC hlmC hlm_clear hmC

private noncomputable def dedupFillSentAst (wstkPtr q endv : BitVec 64)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
              args := (Arg.var p.fst, Arg.var endv, PUnit.unit) }
            fun p_2 =>
            Expr.jnz (Arg.var p_2.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                fun p_3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var wstkPtr, Arg.var p_3.fst, PUnit.unit) }
                  fun p_4 =>
                  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_4.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                      fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
              cont)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var q, PUnit.unit)

private theorem dedup_fill_sent_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (wstk0 wstkP : List (BitVec 32)) (wstkPtr offv q endv : BitVec 64)
    (R_sub : Mem 64 → Prop) (cont : Expr Val Cont [.bool]) (mC : Mem 64)
    (hoff_q : offv.toNat ≤ q.toNat) (hq_end : q.toNat ≤ endv.toNat)
    (hend_ws : endv.toNat ≤ wstkP.length)
    (hout0 : ∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wstkP[idx]? = wstk0[idx]?)
    (hmC : (array (t := i32) wstkPtr wstkP ⋆ R_sub) mC)
    (hCont : ∀ (wstkC : List (BitVec 32)) (mC2 : Mem 64),
      wstkC.length = wstkP.length →
      (∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wstkC[idx]? = wstk0[idx]?) →
      (∀ idx, offv.toNat ≤ idx → idx < q.toNat → wstkC[idx]? = wstkP[idx]?) →
      (array (t := i32) wstkPtr wstkC ⋆ R_sub) mC2 →
      wp Γ Q X cont mC2) :
    wp Γ Q X (dedupFillSentAst wstkPtr q endv cont) mC := by
  unfold dedupFillSentAst
  let Inv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (c2, wstkC) mC2 =>
    q.toNat ≤ c2.toNat ∧ c2.toNat ≤ endv.toNat ∧ wstkC.length = wstkP.length ∧
    (∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wstkC[idx]? = wstk0[idx]?) ∧
    (∀ idx, offv.toNat ≤ idx → idx < q.toNat → wstkC[idx]? = wstkP[idx]?) ∧
    (array (t := i32) wstkPtr wstkC ⋆ R_sub) mC2
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => endv.toNat - s.1.toNat) Inv ?_ ?_
  · intro _ hC2
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hC2 (q, wstkP) mC ⟨Nat.le_refl _, hq_end, rfl, hout0, fun _ _ _ => rfl, hmC⟩
  · rintro _ ⟨c2, wstkC⟩ mC2 ⟨hq_c2, hc2_le, hwsC, houtC, hprefC, hmC2⟩ hC2
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc2_lt : c2.toNat < endv.toNat := by assumption
          have hc2_1 : (c2 + 1).toNat = c2.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mC2' wstkC' wstkC'_h _ hmC2'
              refine hC2 (c2 + 1, wstkC') mC2' (by dsimp only; rw [hc2_1]; omega)
                ⟨by rw [hc2_1]; omega, by rw [hc2_1]; omega,
                 by rw [wstkC'_h, List.length_set]; exact hwsC,
                 fun idx hidx => by
                   rw [wstkC'_h, List.getElem?_set_ne (by omega)]; exact houtC idx hidx,
                 fun idx h1 h2 => by
                   rw [wstkC'_h, List.getElem?_set_ne (by omega)]; exact hprefC idx h1 h2,
                 by simpa only [sep_assoc] using hmC2'⟩
      · ftactic => exact hCont wstkC mC2 hwsC houtC hprefC hmC2

private theorem dedup_assign_step_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (F : FwdExtraFrame) (hAssign : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hU : FullHdr}
    {vs0 vsU : ArrVals} {R : Mem 64 → Prop} {l : BitVec 64} {mU : Mem 64} {ul : Bool}
    (J : Cont [])
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hl1_n : (l + 1).toNat = l.toNat + 1)
    (hl_ltU : l.toNat < 2 * hU.cur_vars.toNat)
    (hstU : ForwardDenseFrame h0 hU ∧ hU.wlen = h0.wlen ∧ vsU.arena = vs0.arena ∧
      DenseHdrBounds hU ∧ ArrLensOk hU dedupBinsArrs vsU ∧ CoreWitnessInv F0 F_cur hU vsU)
    (hlmU : LitMarksClear hU.max_vars.toNat vsU.lit_mark)
    (hulP : ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))
    (hmU_pack : (Eq (hU.toBytes.At hp) ⋆ ArrSet hU dedupBinsArrs vsU ⋆ F hp hU ⋆ R) mU)
    (hJA : ∀ (st : FullHdr × ArrVals) (m' : Mem 64),
      DedupOuterInv F F0 F_cur hp h0 vs0 R (l + 1, st.1, st.2) m' → J PUnit.unit m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ForwardDenseFrame h0 h' → h'.wlen = h0.wlen → vs'.arena = vs0.arena →
      DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (ok = false → F0.Unsat) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (ok, PUnit.unit) m') :
    wp Γ Q X
      (Expr.jnz (Arg.var ul)
        (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var l, PUnit.unit) }
          fun p =>
            Expr.call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
              (Arg.var hp, Arg.var p.1, PUnit.unit) fun q =>
              Expr.jnz (Arg.var q.1) (Expr.jump (ts := []) J ())
                (Expr.ret (Arg.imm false, PUnit.unit)))
        (Expr.jump (ts := []) J ())) mU := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hul_t : ul = true := by assumption
        have hlit_n : (l.setWidth 32).toNat = l.toNat := by
          have hmvU := hstU.2.2.2.1.max_vars_lt
          have hcvU := hstU.2.2.2.1.cur_vars_le
          unfold dimacsBound at hmvU
          rw [BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (by omega)
        have hmU_carve := hmU_pack
        rw [dedup_carve_assign hU vsU] at hmU_carve
        refine wp_call_of_spec _ _ (hAssign _ mU _ X ?_)
        dsimp only [assignUnitSpecWith, vals, Arg.val]
        refine ⟨F0, F_cur, hU, vsU, ArrSet hU dedupAssignRest vsU ⋆ R,
          dedup_mk_assign_ok hstU.2.2.2.1 hstU.2.2.2.2.1 hstU.2.2.2.2.2,
          fun _ => by simpa [hlit_n] using hulP hul_t,
          dedup_sep_to_assign.mp hmU_carve, ?_⟩
        intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' hpost hm'
        have hst' := dedup_after_assignUnit hstU.1 hstU.2.1 hstU.2.2.1 hstU.2.2.2.1
          hstU.2.2.2.2.1 hstU.2.2.2.2.2 hlmU hpost
        let h' := assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        have hm'_pack := dedup_pack_assign_post hpost.unowned_eq hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJA (h', vs') m'
                ⟨by rw [hl1_n]; omega, hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1,
                 hst'.2.2.2.2.1, hst'.2.2.2.2.2.1, hst'.2.2.2.2.2.2,
                 dedup_unpack_mem hst'.1.hdr.cfg hm'_pack⟩
          · ftactic =>
              have hok_f : ok = false := by assumption
              exact hQ false h' vs' m' hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1 hst'.2.2.2.2.1
                hst'.2.2.2.2.2.1 hst'.2.2.2.2.2.2
                (fun _ => (hpost.on_false_lt (by rw [hlit_n]; exact hl_ltU) hok_f).1) hm'_pack
    · ftactic =>
        exact hJA (hU, vsU) mU
          ⟨by rw [hl1_n]; omega, hstU.1, hstU.2.1, hstU.2.2.1, hstU.2.2.2.1,
           hstU.2.2.2.2.1, hstU.2.2.2.2.2, hlmU, dedup_unpack_mem hstU.1.hdr.cfg hmU_pack⟩

private noncomputable def dedupKeepBinAst (lmPtr wstkPtr q : BitVec 64) (w0 ot : BitVec 32)
    (ul : Bool) (J : Cont [i64, .bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[.bool]])
    (fun _ =>
      Blocks.cons
        (fun p_7 =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ot, PUnit.unit) }
            fun p_8 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var lmPtr, Arg.var p_8.fst, PUnit.unit) }
              fun p_9 =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, PUnit.unit) }
                fun p_10 =>
                Expr.store (t := i8) (Arg.var p_10.fst) (Arg.var p_9.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var q, Arg.imm 4, PUnit.unit) }
                    fun p_11 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var wstkPtr, Arg.var p_11.fst, PUnit.unit) }
                      fun p_12 =>
                      Expr.store (t := i32) (Arg.var w0) (Arg.var p_12.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var q, Arg.imm 1, PUnit.unit) }
                          fun p => Expr.jump J (Arg.var p.fst, Arg.var p_7.fst, PUnit.unit))))
        Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var ot, Arg.imm 1, PUnit.unit) }
      fun p =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, PUnit.unit) }
        fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var lmPtr, Arg.var p.fst, PUnit.unit) }
          fun p =>
          Expr.load i8 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, PUnit.unit) }
                fun p_7 =>
                Expr.let_
                  { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, PUnit.unit) }
                  fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                      args := (Arg.var p_7.fst, Arg.var p.fst, PUnit.unit) }
                    fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                      (Expr.jump Js.fst (Arg.var ul, PUnit.unit))

private theorem dedup_keep_bin_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (F : FwdExtraFrame) {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vsL : ArrVals} {R : Mem 64 → Prop} {l offv endv p q nbP : BitVec 64} {ul : Bool}
    {wstkP flP : List (BitVec 32)} {lmP : List (BitVec 8)} {mP : Mem 64}
    {w0 ot : BitVec 32} (J : Cont [i64, .bool])
    (hot_eq : ot = w0 &&& 0x7FFFFFFF#32)
    (hoff_q : offv.toNat ≤ q.toNat) (hq_p : q.toNat ≤ p.toNat)
    (hp_lt : p.toNat < endv.toNat) (hq_ws : q.toNat < wstkP.length)
    (hwsP : wstkP.length = h0.wcap.toNat) (hlmP : lmP.length = 2 * h0.max_vars.toNat)
    (hflP : flP.length = h0.max_vars.toNat)
    (houtP : ∀ idx, idx < offv.toNat ∨ q.toNat ≤ idx → wstkP[idx]? = vsL.watch_stk[idx]?)
    (hprefP : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      wstkP l.toNat offv.toNat (q.toNat - offv.toNat))
    (hrem_p1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat (p + 1).toNat (endv.toNat - (p + 1).toNat))
    (hlmInvP : DedupLmInv F_cur h0.max_vars.toNat hL.cur_vars.toNat l.toNat offv.toNat
      q.toNat wstkP lmP)
    (hulP : ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))
    (hbin0 : (w0 &&& 0x80000000#32) ≠ 0#32) (hne0 : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : ot.toNat < 2 * hL.cur_vars.toNat)
    (hot_lt0 : ot.toNat < 2 * h0.max_vars.toNat)
    (hotx_lt : (ot ^^^ 1#32).toNat < 2 * h0.max_vars.toNat)
    (hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, ot.toNat]))
    (hp1_n : (p + 1).toNat = p.toNat + 1) (hq1_n : (q + 1).toNat = q.toNat + 1)
    (hmP : DedupHeap F hp h0 hL vsL R nbP wstkP lmP flP mP)
    (hB : ∀ (st : BitVec 64 × Bool × BitVec 64 × List (BitVec 32) × List (BitVec 8) ×
        List (BitVec 32)) (m' : Mem 64),
      DedupPInv F F_cur hp h0 hL vsL R l offv endv
        (p + 1, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2) m' →
      J (st.1, st.2.1, ()) m') :
    wp Γ Q X (dedupKeepBinAst h0.lit_mark h0.watch_stk q w0 ot ul J) mP := by
  unfold dedupKeepBinAst
  refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b)
    (fun b m1 => m1 = mP ∧
      (b = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))) ?_ ?_
  · intro _ ul' m1 ⟨hm1, hul'⟩
    subst m1; rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i _ lm' lm'_h _ _ m2 wstk' wstk'_h _ hm2
        exact hB (q + 1, ul', nbP, wstk', lm', flP) m2
          (dedup_bin_keep_inv hoff_q hq_p hp_lt hq_ws hwsP hlmP hflP houtP hprefP hrem_p1 hlmInvP
            hul' hbin0 hne0 (hot_eq ▸ hot_lt) (hot_eq ▸ hent0) hp1_n hq1_n wstk'_h
            (by rw [lm'_h, hot_eq, bv32_and_7fffffff_toNat])
            (by unfold DedupHeap; framecalc using hm2))
  · intro _ hU1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hotx_lm : (ot ^^^ 1#32).toNat < lmP.length := by omega
          have hnz_x : lmP[(ot ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8 := by
            rw [List.getElem?_eq_getElem hotx_lm, Option.getD_some]
            intro heq
            have hne_c : ¬BitVec.setWidth 32 lmP[(ot ^^^ 1#32).toNat] = BitVec.ofNat 32 0 := by
              assumption
            rw [heq] at hne_c; exact hne_c rfl
          have hx_ent := (hlmInvP (ot ^^^ 1#32).toNat hotx_lt hnz_x).2.1
          rw [BitVec.toNat_xor] at hx_ent
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [h1] at hx_ent
          exact ⟨rfl, fun _ => fwd_resolve_bin_same_lit hent0 hx_ent⟩
      · ftactic => exact ⟨rfl, hulP⟩

private theorem dedup_shr1_lt {w n : Nat} (x : BitVec w) [NeZero w] (h1 : 1 < 2 ^ w)
    (hx : x.toNat < 2 * n) : (x >>> 1#w).toNat < n := by
  simp only [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1n : (1#w : BitVec w).toNat = 1 := Nat.mod_eq_of_lt h1
  rw [h1n]; omega

private theorem dedup_shr1_shl1_lt {w n : Nat} (x : BitVec w) [NeZero w] (h1 : 1 < 2 ^ w)
    (hx : x.toNat < n) : ((x >>> 1#w) <<< 1#w).toNat < n := by
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1n : (1#w : BitVec w).toNat = 1 := Nat.mod_eq_of_lt h1
  rw [h1n, Nat.shiftLeft_eq]
  have hmod : (x.toNat / 2 ^ 1 * 2 ^ 1) % 2 ^ w ≤ x.toNat :=
    Nat.le_trans (Nat.mod_le _ _) (by omega)
  omega

private c0_subexpr_slice! dedupBodySlice from kissat_remove_duplicated_binaries_body at []
  cut [outerLoopSub at [to_group]]

private c0_subexpr_slice! dedupOuterLoopSlice from kissat_remove_duplicated_binaries_body
  at [to_group]
  cut [pLoopSub at [body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private c0_subexpr_slice! dedupPLoopSlice from kissat_remove_duplicated_binaries_body
  at [to_group, body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]
  cut [
    occBranchSub at [body, to_jnz, jnzT, to_jnz, jnzT, group],
    binBranchSub at [body, to_jnz, jnzT, to_jnz, jnzF],
    postPSub at [body, to_jnz, jnzF]
  ]

private c0_subexpr dedupOccBranchAst from kissat_remove_duplicated_binaries_body
  at [to_group, body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group,
      body, to_jnz, jnzT, to_jnz, jnzT, group]

private c0_subexpr_slice! dedupBinBranchSlice from kissat_remove_duplicated_binaries_body
  at [to_group, body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group,
      body, to_jnz, jnzT, to_jnz, jnzF]
  cut [
    dupFlagsSub at [to_group, entry, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, group, entry,
      to_jnz, jnzT, group],
    keepBinSub at [to_group, entry, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, group, entry,
      to_jnz, jnzF, group]
  ]

private c0_subexpr_slice! dedupDupFlagsSlice from kissat_remove_duplicated_binaries_body
  at [to_group, body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group,
      body, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_group, entry,
      to_jnz, jnzT, to_jnz, jnzT, group, entry, to_jnz, jnzT, group]
  cut [twoFlagsSub at [entry, to_jnz, jnzT, group, body]]

private c0_subexpr dedupTwoFlagsAst from kissat_remove_duplicated_binaries_body
  at [to_group, body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group,
      body, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_group, entry,
      to_jnz, jnzT, to_jnz, jnzT, group, entry, to_jnz, jnzT, group,
      entry, to_jnz, jnzT, group, body]

private c0_subexpr dedupPostPAst from kissat_remove_duplicated_binaries_body
  at [to_group, body, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group,
      body, to_jnz, jnzF]

private def DedupTwoFlagsPost (flPtr valsPtr : BitVec 64)
    (flP : List (BitVec 32)) (vals : List (BitVec 8)) (R_cf : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ fl' : List (BitVec 32), fl'.length = flP.length ∧
    (array (t := i32) flPtr fl' ⋆ array (t := i8) valsPtr vals ⋆ R_cf) m

private theorem dedup_two_flags_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {flPtr valsPtr l : BitVec 64} {ot : BitVec 32}
    {fl1 : List (BitVec 32)} {vals : List (BitVec 8)}
    {R_cf : Mem 64 → Prop} {m1 : Mem 64} {J0 : Cont []}
    (hfl_lt : fl1.length < 2 * 2 ^ 28) (hvals_lt : vals.length < 4 * 2 ^ 28)
    (hl_fl : (l >>> 1#64).toNat < fl1.length) (hot_fl : (ot >>> 1#32).toNat < fl1.length)
    (hl_val : ((l >>> 1#64) <<< 1#64).toNat < vals.length)
    (hot_val : ((ot >>> 1#32) <<< 1#32).toNat < vals.length)
    (hm1 : (array (t := i32) flPtr fl1 ⋆ array (t := i8) valsPtr vals ⋆ R_cf) m1)
    (hJ0 : ∀ (fl' : List (BitVec 32)) (mD : Mem 64),
      fl'.length = fl1.length →
      (array (t := i32) flPtr fl' ⋆ array (t := i8) valsPtr vals ⋆ R_cf) mD →
      J0 () mD) :
    wp Γ Q X (dedupTwoFlagsAst flPtr valsPtr l ot (J0, ())) m1 := by
  have _ := hfl_lt; have _ := hvals_lt
  unfold dedupTwoFlagsAst
  sym =>
    fjoin0 (DedupTwoFlagsPost flPtr valsPtr fl1 vals R_cf)
    · ftactic =>
        rename_i m2 hpost2
        rcases hpost2 with ⟨fl2, hlen2, hm2⟩
        clear hm1
        have hot_fl2 : (ot >>> 1#32).toNat < fl2.length := by rw [hlen2]; exact hot_fl
        have hfl2_lt : fl2.length < 2 * 2 ^ 28 := by rw [hlen2]; exact hfl_lt
      fjoin0 (DedupTwoFlagsPost flPtr valsPtr fl1 vals R_cf)
      · ftactic =>
          rename_i m3 hpost3
          rcases hpost3 with ⟨fl3, hlen3, hm3⟩
          rw [wp_jump]; exact hJ0 fl3 m3 hlen3 hm3
      · fsteps_nogrp
        · ftactic =>
            rename_i m3 fl3 fl3_h _ hm3
            exact ⟨fl3, by rw [fl3_h, List.length_set]; exact hlen2, by framecalc using hm3⟩
        · ftactic => exact ⟨fl2, hlen2, hm2⟩
    · fsteps_nogrp
      · ftactic =>
          rename_i m2 fl2 fl2_h _ hm2
          exact ⟨fl2, by rw [fl2_h, List.length_set], by framecalc using hm2⟩
      · ftactic => exact ⟨fl1, rfl, hm1⟩

private theorem dedup_dup_flags_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp l q : BitVec 64} {ul : Bool} {ot : BitVec 32}
    {hD : FullHdr} {R_nb : Mem 64 → Prop} {mP : Mem 64} {Js_b : Tup Cont [[i64, .bool]]}
    {twoFlagsSub : Tup Cont [[]] → Expr Val Cont [.bool]}
    (hmP : (Eq (hD.At hp) ⋆ R_nb) mP)
    (hTwo : ∀ (nb1 : BitVec 64) (m1 : Mem 64) (J0 : Cont []),
      (Eq ((hD.set_num_binary nb1).At hp) ⋆ R_nb) m1 →
      (∀ (mD : Mem 64), Js_b.1 (q, ul, ()) mD → J0 () mD) →
      wp Γ Q X (twoFlagsSub (J0, ())) m1)
    (hSkip : (Eq ((hD.set_num_binary hD.num_binary).At hp) ⋆ R_nb) mP → Js_b.1 (q, ul, ()) mP) :
    wp Γ Q X (dedupDupFlagsSlice hp l q ul ot Js_b twoFlagsSub) mP := by
  unfold dedupDupFlagsSlice
  sym =>
    fjoin0 (fun m0 => Js_b.1 (q, ul, ()) m0)
    · ftactic =>
        rename_i m0 h0
        rw [wp_jump]; exact h0
    · ftactic => rename_i J0 hJ0
      fsteps_nogrp
      · fjoin0 (fun m1 => ∃ nb1, (Eq ((hD.set_num_binary nb1).At hp) ⋆ R_nb) m1)
        · ftactic =>
            rename_i m1 nb1 hm1
            exact hTwo nb1 m1 J0 hm1 fun mD hd => hJ0 mD hd
        · fsteps_nogrp
          · ftactic => exact ⟨hD.num_binary - 1#64, by framecalc⟩
          · ftactic => exact ⟨hD.num_binary, hmP⟩
      · ftactic => exact hSkip hmP

private theorem dedup_shrink_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp wvecPtr l offv endv q : BitVec 64} {h_nb : FullHdr} {wvec : List (BitVec 32)}
    {R_shrk : Mem 64 → Prop} {mC2 : Mem 64} {cont : Expr Val Cont [.bool]}
    (h2l1_n : (l <<< 1#64 + 1#64).toNat = 2 * l.toNat + 1)
    (h2l1_lt : 2 * l.toNat + 1 < wvec.length) (hwv_lt : wvec.length < 8 * 2 ^ 28)
    (hmC2 : (Eq (h_nb.At hp) ⋆ array (t := i32) wvecPtr wvec ⋆ R_shrk) mC2)
    (hCont : ∀ mU,
      (Eq ((h_nb.set_wusable (h_nb.wusable + (endv - q))).At hp) ⋆
        array (t := i32) wvecPtr (wvec.set (2 * l.toNat + 1) ((q - offv).setWidth 32)) ⋆
        R_shrk) mU → wp Γ Q X cont mU) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p =>
        Expr.let_ (Op.mk (.shl i64) (Arg.var l, Arg.var p.1, ())) fun p =>
        Expr.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var p.1, Arg.imm 4, ())) fun p =>
        Expr.let_ (Op.mk (.add i64) (Arg.var wvecPtr, Arg.var p.1, ())) fun p =>
        Expr.let_ (Op.mk (.sub i64) (Arg.var q, Arg.var offv, ())) fun p3 =>
        Expr.let_ (Op.mk (.trunc 64 32) (Arg.var p3.1, ())) fun p4 =>
        Expr.store (Arg.var p4.1) (Arg.var p.1)
          (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p =>
            Expr.load i64 (Arg.var p.1) fun ld =>
            Expr.let_ (Op.mk (.sub i64) (Arg.var endv, Arg.var q, ())) fun p =>
            Expr.let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.1, ())) fun p =>
            Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p5 =>
            Expr.store (Arg.var p.1) (Arg.var p5.1) cont)) mC2 := by
  have _ : (l <<< 1#64 + 1#64).toNat < wvec.length := by rw [h2l1_n]; exact h2l1_lt
  have _ := hwv_lt
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pk pk_h _ _ mU hmU
      subst pk_h
      exact hCont mU (by framecalc using hmU)

private theorem dedup_post_p_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hAssign : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {l offv endv q nbP : BitVec 64} {ul : Bool}
    {wstkP flP : List (BitVec 32)} {lmP : List (BitVec 8)} {mP : Mem 64}
    {Js_outer : Tup Cont [[i64]]}
    (hdm0 : h0.dense_mode ≠ 0#64) (hfrL : ForwardDenseFrame h0 hL)
    (hwlL : hL.wlen = h0.wlen) (harL : vsL.arena = vs0.arena)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL dedupBinsArrs vsL)
    (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hl1_n : (l + 1).toNat = l.toNat + 1)
    (h2l1_lt : 2 * l.toNat + 1 < vsL.watch_vec.length)
    (h2l1_n : (l <<< 1#64 + 1#64).toNat = 2 * l.toNat + 1)
    (hoff_n : offv.toNat = watchOff vsL.watch_vec l.toNat)
    (hend_eq : endv.toNat = watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat)
    (hoff_q : offv.toNat ≤ q.toNat) (hq_end : q.toNat ≤ endv.toNat)
    (hend_ws : endv.toNat ≤ wstkP.length)
    (hwsP : wstkP.length = h0.wcap.toNat) (hlmP : lmP.length = 2 * h0.max_vars.toNat)
    (hflP : flP.length = h0.max_vars.toNat)
    (houtP : ∀ idx, idx < offv.toNat ∨ q.toNat ≤ idx → wstkP[idx]? = vsL.watch_stk[idx]?)
    (hprefP : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      wstkP l.toNat offv.toNat (q.toNat - offv.toNat))
    (hlmInvP : DedupLmInv F_cur h0.max_vars.toNat hL.cur_vars.toNat l.toNat offv.toNat
      q.toNat wstkP lmP)
    (hulP : ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))
    (hmP : DedupHeap F hp h0 hL vsL R nbP wstkP lmP flP mP)
    (hNextL : ∀ (hA : FullHdr) (vsA : ArrVals) (mA : Mem 64),
      DedupOuterInv F F0 F_cur hp h0 vs0 R (l + 1, hA, vsA) mA → Js_outer.1 (l + 1, ()) mA)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ForwardDenseFrame h0 h' → h'.wlen = h0.wlen → vs'.arena = vs0.arena →
      DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dedupPostPAst hp h0.watch_vec h0.watch_stk h0.lit_mark Js_outer l offv endv q ul)
      mP := by
  have hcfgL : h0.CfgEq hL := hfrL.hdr.cfg
  have hcvL : hL.cur_vars = h0.cur_vars := hfrL.hdr.cur_vars
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have hwcL : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hcfgL
  have hmv_lt := hbL.max_vars_lt; have hwc_lt := hbL.wcap_lt
  rw [hmvL] at hmv_lt; rw [hwcL] at hwc_lt; unfold dimacsBound at hmv_lt hwc_lt
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hl_lt
  have hwv_len : vsL.watch_vec.length = 4 * h0.max_vars.toNat := by
    rw [← hmvL]; exact hlenL .watch_vec (by decide)
  unfold dedupPostPAst
  refine dedup_clear_lm_wp Γ Q X F_cur h0.max_vars.toNat
    hL.cur_vars.toNat hL.arena_len.toNat l.toNat vsL.arena wstkP lmP
    h0.watch_stk h0.lit_mark offv q
    (array (t := i32) h0.flags flP ⋆ DedupPValsHdrBox F hp h0 hL vsL R nbP)
    _ mP (by rw [← hmvL]; exact hbL.cur_vars_le) hoff_q (by omega) (by omega) hlmP hprefP
    (fun x hx hnz => (hlmInvP x hx hnz).2.2)
    (by unfold DedupHeap at hmP; simpa only [sep_assoc] using hmP) ?_
  intro lmC mC hlmC hlm_clear hmC
  refine dedup_fill_sent_wp Γ Q X vsL.watch_stk wstkP h0.watch_stk offv q endv
    (array (t := i8) h0.lit_mark lmC ⋆ array (t := i32) h0.flags flP ⋆
      DedupPValsHdrBox F hp h0 hL vsL R nbP)
    _ mC hoff_q hq_end hend_ws (fun idx hidx => houtP idx (by omega))
    (by simpa only [sep_assoc] using hmC) ?_
  intro wstkC mC2 hwsC' houtC hprefC hmC2
  have hwsC : wstkC.length = h0.wcap.toNat := hwsC'.trans hwsP
  unfold DedupPValsHdrBox DedupHdrRestBox at hmC2
  let R_shrk : Mem 64 → Prop :=
    array (t := i32) h0.watch_stk wstkC ⋆ array (t := i8) h0.lit_mark lmC ⋆
      array (t := i32) h0.flags flP ⋆ array (t := i8) h0.values vsL.values ⋆
      ArrSet hL dedupRestArrs vsL ⋆ F hp (hL.set_num_binary nbP) ⋆ R
  have hmC2_shrk :
      (Eq ((hL.set_num_binary nbP).At hp) ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
        R_shrk) mC2 := by
    dsimp only [R_shrk]; framecalc using hmC2
  refine dedup_shrink_hdr_wp h2l1_n h2l1_lt (by omega) hmC2_shrk fun mU hmU => ?_
  have hsliceC := denseWatchSliceOk_relocate
    (fun k hk => hprefC (offv.toNat + k) (by omega) (by omega)) hprefP
  let wu' := hL.wusable + (endv - q)
  let wvec' := vsL.watch_vec.set (2 * l.toNat + 1) ((q - offv).setWidth 32)
  let hU := (hL.set_num_binary nbP).set_wusable wu'
  let vsU := { vsL with watch_vec := wvec', watch_stk := wstkC, lit_mark := lmC, flags := flP }
  have hstU := dedup_after_shrink_state q.toNat (nbP := nbP) (wu' := wu') (wvec' := wvec')
    hfrL hwlL harL hbL hlenL hwL hdm0 hl_ltL h2l1_lt
    (by dsimp only [wvec']; rw [dedup_qsub32 hoff_q, hoff_n])
    (by omega) (by omega) (by rw [hmvL]; exact hflP) (by rw [hmvL]; exact hlmC)
    (by rw [hwcL]; exact hwsC)
    (fun idx hidx => houtC idx (by rw [hoff_n, hend_eq]; exact hidx))
    (by simpa [hoff_n] using hsliceC)
  have hmU_pack : (Eq (hU.At hp) ⋆ ArrSet hU dedupBinsArrs vsU ⋆ F hp hU ⋆ R) mU :=
    dedup_step_pack_mem hF hcfgL (by
      have hwu_eq : (hL.set_num_binary nbP).wusable = hL.wusable := rfl
      rw [hwu_eq] at hmU
      dsimp only [R_shrk, wu', wvec'] at hmU ⊢
      framecalc using hmU)
  have hlmU : LitMarksClear hU.max_vars.toNat vsU.lit_mark := by
    change LitMarksClear hL.max_vars.toNat lmC; rw [hmvL]; exact hlm_clear
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (fun s mA => DedupOuterInv F F0 F_cur hp h0 vs0 R (l + 1, s.1, s.2) mA)
    (fun _ ⟨hA, vsA⟩ mA hinvA => by
      rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hNextL hA vsA mA hinvA)
    (fun _ hJA =>
      dedup_assign_step_wp Γ Q X F hAssign _ hl_lt hl1_n
        (by change l.toNat < 2 * hL.cur_vars.toNat; exact hl_ltL)
        hstU hlmU hulP hmU_pack hJA hQ)

private theorem dedup_occ_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {wstkPtr endv q p1 : BitVec 64} {ul : Bool} {w0 : BitVec 32}
    {wstkP : List (BitVec 32)} {R_occ : Mem 64 → Prop} {mP : Mem 64}
    {Jp : Cont [i64, i64, .bool]}
    (hp1_lt : p1.toNat < endv.toNat) (hp1_ws : p1.toNat < wstkP.length)
    (hq1_ws : q.toNat + 1 < wstkP.length) (hq1_n : (q + 1).toNat = q.toNat + 1)
    (hws_lt : wstkP.length < 2 * 2 ^ 28)
    (hmP : (array (t := i32) wstkPtr wstkP ⋆ R_occ) mP)
    (hDone : ∀ (pk1 pk2 : List (BitVec 32)) (mP2 : Mem 64)
        (hbd : p1.toNat < pk1.length),
      pk1 = wstkP.set q.toNat w0 →
      pk2 = pk1.set (q.toNat + 1) (pk1[p1.toNat]'hbd) →
      (array (t := i32) wstkPtr pk2 ⋆ R_occ) mP2 →
      Jp (p1 + 1, q + 2, ul, ()) mP2) :
    wp Γ Q X (dedupOccBranchAst wstkPtr endv (Jp, ()) q ul w0 p1) mP := by
  have _ := hq1_n; have _ := hws_lt
  unfold dedupOccBranchAst
  sym =>
    fjoin (fun (pO, qO, ()) mO => Jp (pO, qO, ul, ()) mO)
    · ftactic =>
        rename_i mO hO
        rw [wp_jump]; exact hO
    · fsteps_nogrp
      ftactic =>
        rename_i _ pk1 pk1_h hpk1 _ mP2 pk2 pk2_h _ hmP2
        exact hDone pk1 pk2 mP2 (by rw [hpk1]; exact hp1_ws) pk1_h pk2_h (by framecalc using hmP2)

private theorem dedup_bin_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {nlits wstkPtr lmPtr flPtr q p1 : BitVec 64} {ul : Bool} {w0 : BitVec 32}
    {wstkP flP : List (BitVec 32)} {lmP : List (BitVec 8)}
    {R_bin : Mem 64 → Prop} {mP : Mem 64} {Jp : Cont [i64, i64, .bool]}
    {dupFlagsSub : Val i32 → Tup Cont [[i64, .bool]] → Expr Val Cont [.bool]}
    {keepBinSub : Val i32 → Tup Cont [[i64, .bool]] → Expr Val Cont [.bool]}
    (hq_ws : q.toNat < wstkP.length) (hws_lt : wstkP.length < 2 * 2 ^ 28)
    (hot_lt_nl : (w0 &&& 0x7FFFFFFF#32).toNat < nlits.toNat)
    (hot_fl : ((w0 &&& 0x7FFFFFFF#32) >>> 1#32).toNat < flP.length)
    (hfl_lt : flP.length < 2 * 2 ^ 28)
    (hot_lm : (w0 &&& 0x7FFFFFFF#32).toNat < lmP.length)
    (hlm_lt : lmP.length < 4 * 2 ^ 28)
    (hmP : (array (t := i32) wstkPtr wstkP ⋆ array (t := i8) lmPtr lmP ⋆
      array (t := i32) flPtr flP ⋆ R_bin) mP)
    (hPush : ∀ m2,
      (array (t := i32) wstkPtr (wstkP.set q.toNat w0) ⋆ array (t := i8) lmPtr lmP ⋆
        array (t := i32) flPtr flP ⋆ R_bin) m2 → Jp (p1, q + 1, ul, ()) m2)
    (hDup : ∀ Jb : Cont [i64, .bool],
      (∀ qB ulB mB, Jp (p1, qB, ulB, ()) mB → Jb (qB, ulB, ()) mB) →
      wp Γ Q X (dupFlagsSub (w0 &&& 0x7FFFFFFF#32) (Jb, ())) mP)
    (hKeep : ∀ Jb : Cont [i64, .bool],
      (∀ qB ulB mB, Jp (p1, qB, ulB, ()) mB → Jb (qB, ulB, ()) mB) →
      wp Γ Q X (keepBinSub (w0 &&& 0x7FFFFFFF#32) (Jb, ())) mP) :
    wp Γ Q X
      (dedupBinBranchSlice nlits wstkPtr lmPtr flPtr (Jp, ()) q ul w0 p1
        dupFlagsSub keepBinSub) mP := by
  have hot_z : (BitVec.setWidth 64 (w0 &&& 0x7FFFFFFF#32)).toNat < nlits.toNat := by
    rwa [Common.bv32_setWidth64_toNat]
  have _ := hws_lt; have _ := hfl_lt; have _ := hlm_lt
  unfold dedupBinBranchSlice
  sym =>
    fsteps_nogrp
    fjoin (fun (qB, ulB, ()) mB => Jp (p1, qB, ulB, ()) mB)
    · ftactic =>
        rename_i mB hB
        rw [wp_jump]; exact hB
    · fjoin0 (fun mK => mK = mP)
      · ftactic =>
          rename_i mK hmK; subst hmK
        fsteps_nogrp
        ftactic =>
          rename_i m2 wstk' wstk'_h _ hm2
          subst wstk'_h; framecalc using hm2
      · fsteps_nogrp
        · fjoin (fun (qB, ulB, ()) mB => Jp (p1, qB, ulB, ()) mB)
          · ftactic =>
              rename_i mB2 hB2
            fsteps_nogrp
            ftactic => exact hB2
          · ftactic =>
              rename_i Jb2 hJb2
            fsteps_nogrp
            · ftactic => exact hDup Jb2 fun qB ulB mB h => hJb2 (qB, ulB, ()) mB h
            · ftactic => exact hKeep Jb2 fun qB ulB mB h => hJb2 (qB, ulB, ()) mB h
        · ftactic => exact rfl

private theorem dedup_p_loop_slice_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (F : FwdExtraFrame) {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vsL : ArrVals} {R : Mem 64 → Prop} {l offv endv : BitVec 64} {mL : Mem 64}
    {occBranchSub : Tup Cont [[i64, i64, .bool]] → Val i64 → Val .bool → Val i32 → Val i64 →
      Expr Val Cont [.bool]}
    {binBranchSub : Tup Cont [[i64, i64, .bool]] → Val i64 → Val .bool → Val i32 → Val i64 →
      Expr Val Cont [.bool]}
    {postPSub : Val i64 → Val .bool → Expr Val Cont [.bool]}
    (hwc_lt : h0.wcap.toNat < 2 * 2 ^ 28) (hmvL : hL.max_vars = h0.max_vars)
    (hws_len : vsL.watch_stk.length = h0.wcap.toNat)
    (hlm_len : vsL.lit_mark.length = 2 * h0.max_vars.toNat)
    (hfl_len : vsL.flags.length = h0.max_vars.toNat)
    (hoff_le_end : offv.toNat ≤ endv.toNat) (hend_le_wc : endv.toNat ≤ h0.wcap.toNat)
    (hslice0 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat offv.toNat (endv.toNat - offv.toNat))
    (hlm0 : LitMarksClear hL.max_vars.toNat vsL.lit_mark)
    (hmL : DedupHeap F hp h0 hL vsL R hL.num_binary vsL.watch_stk vsL.lit_mark vsL.flags mL)
    (hOccBr : ∀ (Jp : Cont [i64, i64, .bool]) (p q nbP : BitVec 64) (ul : Bool)
        (w0 : BitVec 32) (wstkP flP : List (BitVec 32)) (lmP : List (BitVec 8)) (mP : Mem 64),
      DedupPInv F F_cur hp h0 hL vsL R l offv endv (p, q, ul, nbP, wstkP, lmP, flP) mP →
      p.toNat < endv.toNat → (p + 1).toNat = p.toNat + 1 →
      (∃ hp_ws : p.toNat < wstkP.length, w0 = wstkP[p.toNat]'hp_ws) →
      (w0 &&& 0x80000000#32) = 0#32 →
      (∀ (pO qO : BitVec 64) (wstkO : List (BitVec 32)) (mO : Mem 64),
        endv.toNat - pO.toNat < endv.toNat - p.toNat →
        DedupPInv F F_cur hp h0 hL vsL R l offv endv (pO, qO, ul, nbP, wstkO, lmP, flP) mO →
        Jp (pO, qO, ul, ()) mO) →
      wp Γ Q X (occBranchSub (Jp, ()) q ul w0 (p + 1)) mP)
    (hBinBr : ∀ (Jp : Cont [i64, i64, .bool]) (p q nbP : BitVec 64) (ul : Bool)
        (w0 : BitVec 32) (wstkP flP : List (BitVec 32)) (lmP : List (BitVec 8)) (mP : Mem 64),
      DedupPInv F F_cur hp h0 hL vsL R l offv endv (p, q, ul, nbP, wstkP, lmP, flP) mP →
      p.toNat < endv.toNat → (p + 1).toNat = p.toNat + 1 →
      (∃ hp_ws : p.toNat < wstkP.length, w0 = wstkP[p.toNat]'hp_ws) →
      (w0 &&& 0x80000000#32) ≠ 0#32 →
      (∀ (qB : BitVec 64) (ulB : Bool) (nbB : BitVec 64)
          (wstkB : List (BitVec 32)) (lmB : List (BitVec 8)) (flB : List (BitVec 32))
          (mB : Mem 64),
        DedupPInv F F_cur hp h0 hL vsL R l offv endv
          (p + 1, qB, ulB, nbB, wstkB, lmB, flB) mB →
        Jp (p + 1, qB, ulB, ()) mB) →
      wp Γ Q X (binBranchSub (Jp, ()) q ul w0 (p + 1)) mP)
    (hPost : ∀ (p q nbP : BitVec 64) (ul : Bool)
        (wstkP flP : List (BitVec 32)) (lmP : List (BitVec 8)) (mP : Mem 64),
      DedupPInv F F_cur hp h0 hL vsL R l offv endv (p, q, ul, nbP, wstkP, lmP, flP) mP →
      p.toNat = endv.toNat →
      wp Γ Q X (postPSub q ul) mP) :
    wp Γ Q X
      (dedupPLoopSlice h0.watch_stk offv endv occBranchSub binBranchSub postPSub) mL := by
  have _ := hwc_lt; have _ := hend_le_wc
  unfold dedupPLoopSlice
  refine wp_while_state (α := DedupPSt)
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => endv.toNat - s.1.toNat)
    (DedupPInv F F_cur hp h0 hL vsL R l offv endv) ?_ ?_
  · intro _ hP
    rw [wp_jump]
    exact hP (offv, offv, false, hL.num_binary, vsL.watch_stk, vsL.lit_mark, vsL.flags) mL
      ⟨Nat.le_refl _, Nat.le_refl _, hoff_le_end, hws_len, hlm_len, hfl_len,
       fun _ _ => rfl, by simpa using DenseWatchSliceOk.empty, hslice0,
       dedupLmInv_init (by rwa [← hmvL]), fun hf => Bool.noConfusion hf, hmL⟩
  · rintro Jp ⟨p, q, ul, nbP, wstkP, lmP, flP⟩ mP hinvP hP
    obtain ⟨hoff_q, hq_p, hp_end, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩ :=
      hinvP
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < endv.toNat := by assumption
          have hp_ws : p.toNat < wstkP.length := by omega
          have hp1_n : (p + 1).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have hnb0 : (wstkP[p.toNat] &&& 0x80000000#32) = 0#32 := by
            simpa using (by assumption : (wstkP[p.toNat] &&& 2147483648) = 0)
          exact hOccBr Jp p q nbP ul wstkP[p.toNat] wstkP flP lmP mP
            ⟨hoff_q, hq_p, hp_end, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩
            hp_lt hp1_n ⟨hp_ws, rfl⟩ hnb0 fun pO qO wstkO mO hdec hinvO =>
              hP (pO, qO, ul, nbP, wstkO, lmP, flP) mO hdec hinvO
      · ftactic =>
          have hp_lt : p.toNat < endv.toNat := by assumption
          have hp_ws : p.toNat < wstkP.length := by omega
          have hp1_n : (p + 1).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have hbin0 : (wstkP[p.toNat] &&& 0x80000000#32) ≠ 0#32 := by
            intro heq
            exact (by assumption : ¬(wstkP[p.toNat] &&& 2147483648) = 0) (by simpa using heq)
          exact hBinBr Jp p q nbP ul wstkP[p.toNat] wstkP flP lmP mP
            ⟨hoff_q, hq_p, hp_end, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩
            hp_lt hp1_n ⟨hp_ws, rfl⟩ hbin0 fun qB ulB nbB wstkB lmB flB mB hinvB =>
              hP (p + 1, qB, ulB, nbB, wstkB, lmB, flB) mB
                (by dsimp only; rw [hp1_n]; omega) hinvB
      · ftactic =>
          have hp_ge : ¬ p.toNat < endv.toNat := by assumption
          exact hPost p q nbP ul wstkP flP lmP mP
            ⟨hoff_q, hq_p, hp_end, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩
            (by omega)

private theorem dedup_outer_loop_slice_wp (Γ : Env) (F : FwdExtraFrame)
    {hp : BitVec 64} {m0 : Mem 64} {Q : Post [.bool]} {X : XPost}
    {h0 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {vs0 : ArrVals} {R : Mem 64 → Prop}
    {pLoopSub : Tup Cont [[i64]] → Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hb0 : DenseHdrBounds h0) (hlen0 : ArrLensOk h0 dedupBinsArrs vs0)
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hlm0 : LitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hl00 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode ≠ 0#64)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 dedupBinsArrs vs0 ⋆ F hp h0 ⋆ R) m0)
    (hPLoop : ∀ (Jloop : Cont [i64]) (l : BitVec 64) (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64)
        (offv endv : BitVec 64),
      DedupOuterInv F F0 F_cur hp h0 vs0 R (l, hL, vsL) mL →
      l.toNat < 2 * h0.cur_vars.toNat →
      (l + 1).toNat = l.toNat + 1 →
      2 * l.toNat + 1 < vsL.watch_vec.length →
      (l <<< 1#64 + 1#64).toNat = 2 * l.toNat + 1 →
      (l >>> 1#64).toNat < vsL.flags.length →
      ((l >>> 1#64) <<< 1#64).toNat < vsL.values.length →
      offv.toNat = watchOff vsL.watch_vec l.toNat →
      endv.toNat = watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat →
      offv.toNat ≤ endv.toNat → endv.toNat ≤ h0.wcap.toNat →
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
        vsL.watch_stk l.toNat offv.toNat (endv.toNat - offv.toNat) →
      (∀ hA vsA mA, DedupOuterInv F F0 F_cur hp h0 vs0 R (l + 1, hA, vsA) mA →
        Jloop (l + 1, ()) mA) →
      wp Γ Q X (pLoopSub (Jloop, ()) l offv endv) mL)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ForwardDenseFrame h0 h' → h'.wlen = h0.wlen → vs'.arena = vs0.arena →
      DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dedupOuterLoopSlice (h0.cur_vars <<< 1#64) h0.watch_vec h0.flags pLoopSub) m0 := by
  have hmv_lt := hb0.max_vars_lt; have hwc_lt := hb0.wcap_lt
  unfold dimacsBound at hmv_lt hwc_lt
  have hcv_le := hb0.cur_vars_le
  have hnlits : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  unfold dedupOuterLoopSlice
  refine wp_while_state1 (t := i64) (α := DedupOuterSt) (fun st => st.1)
    (fun st => 2 * h0.cur_vars.toNat - st.1.toNat)
    (DedupOuterInv F F0 F_cur hp h0 vs0 R) ?_ ?_
  · intro _ hLoop
    rw [wp_jump]
    exact hLoop (0#64, h0, vs0) m0
      ⟨Nat.zero_le _, ForwardDenseFrame.refl hl00, rfl, rfl, hb0, hlen0, hw0, hlm0,
        dedup_unpack_mem rfl hm0⟩
  · rintro Jloop ⟨l, hL, vsL⟩ mL hinvL hLoop
    obtain ⟨hl_le, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL, hmL⟩ := hinvL
    rw [Blocks.get_here]; dsimp only
    have hcfgL : h0.CfgEq hL := hfrL.hdr.cfg
    have hcvL : hL.cur_vars = h0.cur_vars := hfrL.hdr.cur_vars
    have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
    have hwcL : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hcfgL
    have hdmL : hL.dense_mode ≠ 0#64 := by rw [hfrL.dense_mode]; exact hdm0
    have hmL_box := dedup_perm_outer_l hmL
    clear hmL
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := by
            have hcmp : l.toNat < (h0.cur_vars <<< 1#64).toNat := by assumption
            rwa [hnlits] at hcmp
          have hl1_n : (l + 1).toNat = l.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have h2l_bv : (l <<< 1#64).toNat = 2 * l.toNat := bv64_shl1_bv_toNat (by omega)
          have hwv_len : vsL.watch_vec.length = 4 * h0.max_vars.toNat := by
            rw [← hmvL]; exact hlenL .watch_vec (by decide)
          have hfl_len : vsL.flags.length = h0.max_vars.toNat := by
            rw [← hmvL]; exact hlenL .flags (by decide)
          have hva_len : vsL.values.length = 2 * h0.max_vars.toNat := by
            rw [← hmvL]; exact hlenL .values (by decide)
          have h2l_lt : 2 * l.toNat < vsL.watch_vec.length := by omega
          have h2l1_lt : 2 * l.toNat + 1 < vsL.watch_vec.length := by omega
          have h2l1_n : (l <<< 1#64 + 1#64).toNat = 2 * l.toNat + 1 := by
            rw [BitVec.toNat_add, h2l_bv]; simp; omega
          have hl_fl_lt : (l >>> 1#64).toNat < vsL.flags.length :=
            dedup_shr1_lt l (by decide) (by omega)
          have hl_val_lt : ((l >>> 1#64) <<< 1#64).toNat < vsL.values.length :=
            dedup_shr1_shl1_lt l (by decide) (by omega)
          have hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat
              hL.wlen.toNat vsL.arena vsL.watch_vec vsL.watch_stk := by
            have hmw := hwL.watches; simp only [ModeWatchesInv, hdmL, ↓reduceIte] at hmw
            exact hmw
          have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hl_lt
          have hbdL := hdwL.layout.bounds l.toNat hl_ltL
          have hwl_leL : hL.wlen.toNat ≤ h0.wcap.toNat := by rw [← hwcL]; exact hbL.wlen_le
        fsteps_nogrp
        · ftactic =>
            exact hLoop (l + 1, hL, vsL) mL (by dsimp only; rw [hl1_n]; omega)
              ⟨by rw [hl1_n]; omega, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL,
                dedup_perm_outer_l_un hmL_box⟩
        · ftactic =>
            exact hLoop (l + 1, hL, vsL) mL (by dsimp only; rw [hl1_n]; omega)
              ⟨by rw [hl1_n]; omega, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL,
                dedup_perm_outer_l_un hmL_box⟩
        · ftactic =>
            let offv : BitVec 64 := BitVec.setWidth 64 (vsL.watch_vec[2 * l.toNat]'h2l_lt)
            let szv : BitVec 64 := BitVec.setWidth 64 (vsL.watch_vec[2 * l.toNat + 1]'h2l1_lt)
            have hoff_n : offv.toNat = watchOff vsL.watch_vec l.toNat := by
              dsimp only [offv]; rw [Common.bv32_setWidth64_toNat]
              unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
            have hsz_n : szv.toNat = watchSize vsL.watch_vec l.toNat := by
              dsimp only [szv]; rw [Common.bv32_setWidth64_toNat]
              unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
            have hend_n : (offv + szv).toNat = offv.toNat + szv.toNat := by
              rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by rw [hoff_n, hsz_n]; omega)
            exact hPLoop Jloop l hL vsL mL offv (offv + szv)
              ⟨hl_le, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL,
                dedup_perm_outer_l_un hmL_box⟩
              hl_lt hl1_n h2l1_lt h2l1_n hl_fl_lt hl_val_lt hoff_n
              (by rw [hend_n, hoff_n, hsz_n]) (by rw [hend_n]; omega)
              (by rw [hend_n, hoff_n, hsz_n]; omega)
              (by rw [hend_n, Nat.add_sub_cancel_left, hoff_n, hsz_n]
                  exact hdwL.slices l.toNat hl_ltL)
              (fun hA vsA mA hinvA =>
                hLoop (l + 1, hA, vsA) mA (by dsimp only; rw [hl1_n]; omega) hinvA)
      · ftactic =>
          exact hQ true hL vsL mL hfrL hwlL harL hbL hlenL hwL hlmL
            (fun hf => Bool.noConfusion hf)
            (dedup_pack_exit_mem hcfgL (dedup_perm_outer_l_un hmL_box))

private theorem dedup_body_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr0 : Mem 64 → Prop} {m0 : Mem 64}
    {outerLoopSub : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [.bool]}
    (hm0 : (Eq (h0.At hp) ⋆ R_hdr0) m0)
    (hCont : wp Γ Q X
      (outerLoopSub (h0.cur_vars <<< 1#64) h0.watch_vec h0.watch_stk h0.lit_mark
        h0.flags h0.values) m0) :
    wp Γ Q X (dedupBodySlice hp outerLoopSub) m0 := by
  unfold dedupBodySlice
  sym =>
    fsteps_nogrp
    ftactic => exact hCont

/-- Framed FrameCalc WP soundness proof for `kissat_remove_duplicated_binaries`. -/
private theorem kissat_remove_duplicated_binaries_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hAssign : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F)) :
    ∀ a m Q X, removeDuplicatedBinariesSpecWith F a m Q X →
      Func.wp Γ kissat_remove_duplicated_binaries_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h0, F0, F_cur, vs0, R, hb0, hlen0, hw0, hlm0, hl00, hdm0, hm0, hQ⟩
  have hmv_lt := hb0.max_vars_lt; have hwc_lt := hb0.wcap_lt
  unfold dimacsBound at hmv_lt hwc_lt
  have hcv_le := hb0.cur_vars_le
  have hnlits : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  unfold Func.wp
  rw [dedupBodySlice_eq hp]
  refine dedup_body_slice_wp (by simpa only [sep_assoc] using hm0) ?_
  have hout_res := dedup_outer_loop_slice_wp Γ F (Q := Q) (X := X)
    (pLoopSub := fun Js_outer l offv endv =>
      dedupPLoopSlice h0.watch_stk offv endv
        (fun Js_p q ul w0 p1 =>
          dedupOccBranchAst h0.watch_stk endv Js_p q ul w0 p1)
        (fun Js_p q ul w0 p1 =>
          dedupBinBranchSlice (h0.cur_vars <<< 1#64) h0.watch_stk h0.lit_mark h0.flags
            Js_p q ul w0 p1
            (fun ot Js_b =>
              dedupDupFlagsSlice hp l q ul ot Js_b fun Js_0 =>
                dedupTwoFlagsAst h0.flags h0.values l ot Js_0)
            (fun ot Js_b =>
              dedupKeepBinAst h0.lit_mark h0.watch_stk q w0 ot ul Js_b.1))
        (fun q ul =>
          dedupPostPAst hp h0.watch_vec h0.watch_stk h0.lit_mark Js_outer l offv endv q ul))
    hb0 hlen0 hw0 hlm0 hl00 hdm0 hm0
    (fun Jloop l hL vsL mL offv endv hinvL hl_lt hl1_n h2l1_lt h2l1_n hl_fl_lt hl_val_lt
        hoff_n hend_eq hoff_le_end hend_le_wc hslice0 hNextL => ?_) hQ
  · exact Eq.mp (congrFun (congrArg (wp Γ Q X) (by rfl)) m0) hout_res
  · obtain ⟨_, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL, hmL⟩ := hinvL
    have hcvL := hfrL.hdr.cur_vars
    have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfrL.hdr.cfg
    have hwcL : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfrL.hdr.cfg
    have hws_len : vsL.watch_stk.length = h0.wcap.toNat := by
      rw [← hwcL]; exact hlenL .watch_stk (by decide)
    have hlm_len : vsL.lit_mark.length = 2 * h0.max_vars.toNat := by
      rw [← hmvL]; exact hlenL .lit_mark (by decide)
    have hfl_len : vsL.flags.length = h0.max_vars.toNat := by
      rw [← hmvL]; exact hlenL .flags (by decide)
    have hva_len : vsL.values.length = 2 * h0.max_vars.toNat := by
      rw [← hmvL]; exact hlenL .values (by decide)
    refine dedup_p_loop_slice_wp Γ Q X F hwc_lt hmvL hws_len hlm_len hfl_len
      hoff_le_end hend_le_wc hslice0 hlmL
      (by
        unfold DedupHeap DedupPValsHdrBox DedupHdrRestBox
        exact dedup_perm_outer_p hmL)
      (fun Jp p q nbP ul w0 wstkP flP lmP mP hinvP hp_lt hp1_n ⟨hp_ws, hw0_eq⟩ hnb0 hNextP => by
        subst hw0_eq
        obtain ⟨hoff_q, hq_p, _, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩ :=
          hinvP
        have hwp_some : vsL.watch_stk[p.toNat]? = some wstkP[p.toNat] := by
          have h1 := houtP p.toNat (by omega)
          rw [List.getElem?_eq_getElem hp_ws] at h1; exact h1.symm
        obtain ⟨w1, hrem2, hw1_some, hsz3, hcr_lt, href1, hrem_next⟩ :=
          denseSlice_step_occ hremP (by omega) hwp_some hnb0
        have hp2_n : (p + 1 + 1).toNat = p.toNat + 2 := by
          rw [BitVec.toNat_add, hp1_n]; simp; omega
        have hq1_n : (q + 1).toNat = q.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have hq2_n : (q + 2).toNat = q.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
        exact dedup_occ_branch_wp (Jp := Jp)
          (by rw [hp1_n]; omega) (by rw [hp1_n, hwsP]; omega) (by rw [hwsP]; omega) hq1_n
          (by rw [hwsP]; exact hwc_lt)
          (by unfold DedupHeap at hmP; simpa only [sep_assoc] using hmP)
          fun pk1 pk2 mP2 hbd hpk1 hpk2 hmP2 =>
            hNextP (p + 1 + 1) (q + 2) pk2 mP2 (by rw [hp2_n]; omega)
              (dedup_occ_step_inv hp_ws hoff_q hq_p hwsP hlmP hflP houtP
                hprefP hlmInvP hulP hnb0 hrem2 hw1_some hsz3 hcr_lt href1
                hrem_next hp2_n hq1_n hq2_n (by rw [hwsP]; omega) (by rw [hwsP]; omega) hpk1
                (by rw [hq1_n]; simp only [hp1_n] at hbd hpk2; exact hpk2)
                (by unfold DedupHeap; simpa only [sep_assoc] using hmP2)))
      (fun Jp p q nbP ul w0 wstkP flP lmP mP hinvP hp_lt hp1_n ⟨hp_ws, hw0_eq⟩ hbin0 hNextP => by
        subst hw0_eq
        obtain ⟨hoff_q, hq_p, _, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩ :=
          hinvP
        have hwp_some : vsL.watch_stk[p.toNat]? = some wstkP[p.toNat] := by
          have h1 := houtP p.toNat (by omega)
          rw [List.getElem?_eq_getElem hp_ws] at h1; exact h1.symm
        have hne0 : wstkP[p.toNat] ≠ 0xFFFFFFFF#32 := fun heq =>
          denseWatchSliceOk_ne_sentinel hremP 0 (by omega) (by simpa [heq] using hwp_some)
        obtain ⟨_, hot_lt, hent0, hrem_next⟩ :=
          denseSlice_step_bin hremP (by omega) hwp_some hbin0
        have hot_lt0 : (wstkP[p.toNat] &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat := by
          rw [← hcvL]; exact hot_lt
        have hot_fl_lt : ((wstkP[p.toNat] &&& 0x7FFFFFFF#32) >>> 1#32).toNat < flP.length :=
          dedup_shr1_lt _ (by decide) (by omega)
        have hotx_lt : ((wstkP[p.toNat] &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat <
            2 * h0.max_vars.toNat := by
          change (wstkP[p.toNat] &&& 0x7FFFFFFF#32).toNat ^^^ 1 < 2 * h0.max_vars.toNat
          have := dedup_xor1_lt hot_lt0; omega
        have hq1_n : (q + 1).toNat = q.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have hrem_p1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
            vsL.watch_stk l.toNat (p + 1).toNat (endv.toNat - (p + 1).toNat) := by
          rw [hp1_n]
          simpa only [show endv.toNat - (p.toNat + 1) = endv.toNat - p.toNat - 1 by omega]
            using hrem_next
        exact dedup_bin_branch_wp (Jp := Jp)
          (by rw [hwsP]; omega) (by rw [hwsP]; exact hwc_lt) (by rw [hnlits]; exact hot_lt0)
          hot_fl_lt (by rw [hflP]; exact hmv_lt) (by rw [hlmP]; omega) (by rw [hlmP]; omega)
          (by unfold DedupHeap at hmP; simpa only [sep_assoc] using hmP)
          (fun m2 hm2 =>
            hNextP (q + 1) ul nbP (wstkP.set q.toNat wstkP[p.toNat]) lmP flP m2
              ⟨by rw [hq1_n]; omega, by rw [hq1_n, hp1_n]; omega, by rw [hp1_n]; omega,
               by rw [List.length_set]; exact hwsP, hlmP, hflP,
               fun idx hidx => by
                 rw [List.getElem?_set_ne (by rw [hq1_n] at hidx; omega)]
                 exact houtP idx (by rw [hq1_n] at hidx; omega),
               by rw [hq1_n]
                  exact dedup_set1_bin hprefP hoff_q (by rw [hwsP]; omega) hbin0 hne0 hot_lt hent0,
               hrem_p1,
               by rw [hq1_n]
                  exact dedupLmInv_pres_write hlmInvP (by omega) fun k _ _ => by
                    rw [List.getElem?_set_ne (by omega)],
               hulP, by unfold DedupHeap; simpa only [sep_assoc] using hm2⟩)
          (fun Jb hJb => by
            have hot_val :
                (((wstkP[p.toNat] &&& 0x7FFFFFFF#32) >>> 1#32) <<< 1#32).toNat <
                  vsL.values.length :=
              dedup_shr1_shl1_lt _ (by decide) (by rw [hva_len]; omega)
            refine dedup_dup_flags_slice_wp (hD := hL.set_num_binary nbP)
              (by
                unfold DedupHeap DedupPValsHdrBox DedupHdrRestBox at hmP
                simpa only [sep_assoc] using (dedup_perm_dup_in hmP))
              (fun nb1 m1 J0 hm1 hJ0 => by
                have hFnb : F hp (hL.set_num_binary nbP) = F hp (hL.set_num_binary nb1) :=
                  hF hp _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                refine dedup_two_flags_wp
                  (by rw [hflP]; exact hmv_lt) (by rw [hva_len]; omega)
                  (by rw [hflP, ← hfl_len]; exact hl_fl_lt) hot_fl_lt hl_val_lt hot_val
                  (by framecalc using hm1)
                  fun fl' mD hfl' hmD => by
                    rw [hFnb] at hmD
                    exact hJ0 mD (hJb q ul mD
                      (hNextP q ul nb1 wstkP lmP fl' mD
                        ⟨hoff_q, by rw [hp1_n]; omega, by rw [hp1_n]; omega,
                         hwsP, hlmP, hfl'.trans hflP, houtP, hprefP, hrem_p1, hlmInvP, hulP,
                         by
                           unfold DedupHeap DedupPValsHdrBox DedupHdrRestBox
                           exact dedup_perm_dup_out (by framecalc using hmD)⟩)))
              (fun _ =>
                hJb q ul mP
                  (hNextP q ul nbP wstkP lmP flP mP
                    ⟨hoff_q, by rw [hp1_n]; omega, by rw [hp1_n]; omega,
                     hwsP, hlmP, hflP, houtP, hprefP, hrem_p1, hlmInvP, hulP, hmP⟩)))
          (fun Jb hJb =>
            dedup_keep_bin_wp Γ Q X F Jb rfl hoff_q hq_p hp_lt (by rw [hwsP]; omega)
              hwsP hlmP hflP houtP hprefP hrem_p1 hlmInvP hulP hbin0 hne0 hot_lt (by omega)
              hotx_lt hent0 hp1_n hq1_n hmP fun st m' hinv' =>
                hJb st.1 st.2.1 m'
                  (hNextP st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 m' hinv')))
      (fun _p q nbP ul wstkP flP lmP mP hinvP _hp_eq => by
        obtain ⟨hoff_q, _, _, hwsP, hlmP, hflP, houtP, hprefP, _, hlmInvP, hulP, hmP⟩ := hinvP
        exact dedup_post_p_wp Γ Q X F hF hAssign hdm0 hfrL hwlL harL hbL hlenL hwL
          hl_lt hl1_n h2l1_lt h2l1_n hoff_n hend_eq hoff_q (by omega)
          (by rw [hwsP]; exact hend_le_wc) hwsP hlmP hflP houtP hprefP hlmInvP hulP hmP
          hNextL hQ)

/-- Canonical FrameCalc WP soundness proof for `kissat_remove_duplicated_binaries`. -/
public theorem kissat_remove_duplicated_binaries_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec) :
    ∀ a m Q X, removeDuplicatedBinariesSpec a m Q X →
      Func.wp Γ kissat_remove_duplicated_binaries_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hlm, hl0, hdm, hm, hQ⟩
  exact kissat_remove_duplicated_binaries_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (assignUnitSpecWith_emp_of_spec hAssign) (hp, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hlm, hl0, hdm,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hwl har hb' hlen' hw' hlm' huns hm' =>
        hQ ok h' vs' m' hfr hwl har hb' hlen' hw' hlm' huns
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
