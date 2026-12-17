/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_bve_collect_occurrences`
(`Proofs.Eliminate.kissat_bve_collect_occurrences`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T.Examples.Kissat.Proofs.Lib

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Header, Heap, `BveFlagsRel`, and `ColScrOk` Helpers -/

private noncomputable abbrev collectHdr (h : FullHdr) (wu nb : BitVec 64) : FullHdr :=
  (h.set_wusable wu).set_num_binary nb

private theorem collectHdr_self (h : FullHdr) : collectHdr h h.wusable h.num_binary = h := by
  cases h; simp [collectHdr, FullHdr.set_wusable, FullHdr.set_num_binary]

private theorem collectHdr_set_wu (h : FullHdr) (wu wu' nb : BitVec 64) :
    (collectHdr h wu nb).set_wusable wu' = collectHdr h wu' nb := by
  cases h; simp [collectHdr, FullHdr.set_wusable, FullHdr.set_num_binary]

private theorem collectHdr_set_nb (h : FullHdr) (wu nb nb' : BitVec 64) :
    (collectHdr h wu nb).set_num_binary nb' = collectHdr h wu nb' := by
  cases h; simp [collectHdr, FullHdr.set_wusable, FullHdr.set_num_binary]

private theorem col_arrSet_unpack (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveCollectArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
       array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array64 h.sim_sig vs.sim_sig ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [bveCollectArrs, bveElimClauseArrs, List.cons_append, List.nil_append,
    ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm

private noncomputable def ColHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wu nb : BitVec 64) (fl wvec wstk ws1 ws2 : List (BitVec 32))
    (ss : List (BitVec 64)) (scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq ((collectHdr h wu nb).At hp) ⋆ array (t := i8) h.values vs.values ⋆
   array (t := i32) h.flags fl ⋆ array (t := i32) h.arena vs.arena ⋆
   array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
   array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
   array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
   array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R

private noncomputable def colFinVs (vs : ArrVals)
    (fl wvec wstk ws1 ws2 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) : ArrVals :=
  { vs with flags := fl, watch_vec := wvec, watch_stk := wstk, work_stk1 := ws1,
            work_stk2 := ws2, sim_sig := ss, scratch_buf := scr }

private theorem col_arrLensOk_upd {h : FullHdr} {vs : ArrVals} {wu nb : BitVec 64}
    {fl wvec wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)}
    (hl : ArrLensOk h bveCollectArrs vs)
    (hfl : fl.length = h.max_vars.toNat) (hwv : wvec.length = 4 * h.max_vars.toNat)
    (hws : wstk.length = h.wcap.toNat) (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hws2 : ws2.length = 2 * h.max_vars.toNat)
    (hss : ss.length = h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat) :
    ArrLensOk (collectHdr h wu nb) bveCollectArrs (colFinVs vs fl wvec wstk ws1 ws2 ss scr) := by
  have heq :
      colFinVs vs fl wvec wstk ws1 ws2 ss scr =
      ((((((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .work_stk1 ws1).set
        .work_stk2 ws2).set .sim_sig ss).set .scratch_buf scr := by cases vs; rfl
  rw [heq]
  exact arrLensOk_congr_hdr (rfl : h.CfgEq (collectHdr h wu nb))
    (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set
      (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set hl .flags fl hfl)
        .watch_vec wvec hwv) .watch_stk wstk hws) .work_stk1 ws1 hws1)
        .work_stk2 ws2 hws2) .sim_sig ss hss) .scratch_buf scr hscr)

private theorem col_watchBase_arrSet (h : FullHdr) (vs : ArrVals)
    (wvec wstk : List (BitVec 32)) :
    ArrSet h watchBaseArrs ((vs.set .watch_vec wvec).set .watch_stk wstk) =
      (array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk) := by
  simp only [watchBaseArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private theorem col_watchBase_lens {h : FullHdr} {vs : ArrVals} {wu nb : BitVec 64}
    {wvec wstk : List (BitVec 32)} (hwv : wvec.length = 4 * h.max_vars.toNat)
    (hws : wstk.length = h.wcap.toNat) :
    ArrLensOk (collectHdr h wu nb) watchBaseArrs
      ((vs.set .watch_vec wvec).set .watch_stk wstk) := by
  intro a ha
  simp only [watchBaseArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hwv
  · exact hws

private theorem col_heap_push_arrs {h : FullHdr} {wu nb : BitVec 64}
    {wvec wstk qs ws1 : List (BitVec 32)} {sc ss : List (BitVec 64)} (hb : DenseHdrBounds h)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hws : wstk.length = h.wcap.toNat)
    (hqs : qs.length = h.max_vars.toNat) (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hsc : sc.length = h.max_vars.toNat) (hss : ss.length = h.max_vars.toNat) :
    BveHeapPushOk (collectHdr h wu nb) wvec wstk qs ws1 sc ss :=
  ⟨⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le, hwv, hws, hqs, hsc⟩,
   ⟨hb.max_vars_lt, hb.cur_vars_le, hws1, hss⟩⟩

private theorem col_bveFlagsRel_refl (vals : List (BitVec 8)) (fl : List (BitVec 32)) :
    BveFlagsRel vals fl fl := ⟨rfl, fun _ _ => Or.inl rfl⟩

private theorem col_bveFlagsRel_set {vals : List (BitVec 8)} {fl0 fl : List (BitVec 32)} {v : Nat}
    (hrel : BveFlagsRel vals fl0 fl) (hv : v < fl.length)
    (hval0 : vals[2 * v]?.getD 0#8 = 0#8) :
    BveFlagsRel vals fl0 (fl.set v ((fl[v]'hv) ||| 16#32)) := by
  refine ⟨by rw [List.length_set]; exact hrel.1, fun i hi => ?_⟩
  by_cases hiv : i = v
  · subst hiv
    rw [List.getElem?_set_self hv]; refine Or.inr ⟨hval0, ?_⟩
    rcases hrel.2 i hi with heq | ⟨_, heq⟩
    · rw [List.getElem?_eq_getElem hv] at heq
      have h0 : fl0[i]?.getD 0#32 = fl[i] := by rw [← heq, Option.getD_some]
      rw [h0]
    · rw [List.getElem?_eq_getElem hv] at heq
      have h0 : fl[i] = (fl0[i]?.getD 0#32) ||| 16#32 := Option.some.inj heq
      rw [h0, BitVec.or_assoc]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hiv)]; exact hrel.2 i hi

private theorem col_bveEntryOk_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BveEntryOk F_cur cv al ar lit w0 := by
  unfold BveEntryOk; rw [ite_eq_left hbin]; exact ⟨hlt, hent⟩

private theorem col_bveEntryOk_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {cr : BitVec 32}
    (hlt : cr.toNat < 2 ^ 31) (href : cr.toNat ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr.toNat = false) :
    BveEntryOk F_cur cv al ar lit cr := by
  unfold BveEntryOk
  have h0 : (cr &&& 0x80000000#32) = 0#32 := elim_bv32_and_msb_zero_of_lt hlt
  simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]; exact ⟨href, hng⟩

private theorem col_bveHeapIdx_lt {h : FullHdr} (h2048 : 2048 ≤ h.scratch_cap.toNat) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx
  by_cases hc : 16384 ≤ h.scratch_cap.toNat
  · rw [ite_eq_left hc]; exact Nat.lt_of_lt_of_le (by decide) hc
  · rw [ite_eq_right hc]; exact Nat.lt_of_lt_of_le (by decide) h2048

private theorem col_cur_vars_lt32 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.cur_vars.toNat < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hb.cur_vars_le hb.max_vars_lt) (by decide)

private theorem col_ne_of_outside {lo hi q i : Nat} (hlo : lo ≤ q) (hhi : q < hi)
    (hor : i < lo ∨ hi ≤ i) : q ≠ i := by
  rcases hor with hlt | hge
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hlo)
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi hge)

private theorem col_off_add_lt {off q k : Nat} (hlo : off ≤ q) (hk : k < q - off) :
    off + k < q :=
  Nat.add_sub_of_le hlo ▸ Nat.add_lt_add_left hk off

private theorem col_two_mul_add1_ne (l j : Nat) : 2 * l + 1 ≠ 2 * j := fun h => by
  have hm := congrArg (· % 2) h
  rw [Nat.mul_add_mod, Nat.mul_mod_right] at hm; cases hm

private theorem col_two_mul_add1_ne_add1 {l j : Nat} (h : j ≠ l) : 2 * l + 1 ≠ 2 * j + 1 :=
  fun heq => h (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel heq)).symm

private theorem col_bv32_two_mul_add1_lt33 (x : BitVec 32) : 2 * x.toNat + 1 < 2 ^ 33 :=
  Nat.lt_of_succ_le (by
    show 2 * x.toNat + 2 ≤ 2 * 2 ^ 32
    rw [← Nat.mul_add 2 x.toNat 1]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt x.isLt))

private theorem col_bv32_inc_of_lt {cnt cap : BitVec 32} (h : cnt.toNat < cap.toNat) :
    (cnt + 1#32).toNat = cnt.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) cap.isLt)

private theorem col_bv64_add1 {x : BitVec 64} {ub : Nat} (hx : x.toNat < ub)
    (hub : ub < 2 ^ 32) : (x + 1#64).toNat = x.toNat + 1 :=
  Common.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 1)
    (Nat.lt_trans (Nat.add_lt_add_right hub 1) (by decide)))

private theorem col_bv64_add2 {x : BitVec 64} {ub : Nat} (hx : x.toNat + 1 < ub)
    (hub : ub < 2 ^ 32) :
    (x + 2#64).toNat = x.toNat + 2 ∧ (x + 1#64 + 1#64).toNat = x.toNat + 2 := by
  have h1 := col_bv64_add1 (Nat.lt_of_succ_lt hx) hub
  exact ⟨Common.bv64_add2_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 1)
      (Nat.lt_trans (Nat.add_lt_add_right hub 1) (by decide))),
    by rw [col_bv64_add1 (h1.symm ▸ hx) hub, h1]⟩

private theorem col_wvec_lit_bounds {h : FullHdr} {wvec : List (BitVec 32)} {lit : Nat}
    (hb : DenseHdrBounds h) (hlit : lit < 2 * h.cur_vars.toNat)
    (hwv : wvec.length = 4 * h.max_vars.toNat) :
    2 * lit < wvec.length ∧ 2 * lit + 1 < wvec.length := by
  have h1 : lit < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have h2 : 2 * lit + 1 < 4 * h.max_vars.toNat := by
    rw [show 4 * h.max_vars.toNat = 2 * (2 * h.max_vars.toNat) from Nat.mul_assoc 2 2 _]
    exact Nat.lt_of_succ_le (by
      show 2 * lit + 2 ≤ 2 * (2 * h.max_vars.toNat)
      rw [← Nat.mul_add 2 lit 1]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h1))
  rw [hwv]; exact ⟨Nat.lt_of_succ_lt h2, h2⟩

private theorem col_end_le_wstk {h : FullHdr} {wvec wstk : List (BitVec 32)}
    {lit off sz endn : Nat} (hb : DenseHdrBounds h) (hws : wstk.length = h.wcap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (hlit : lit < 2 * h.cur_vars.toNat)
    (hoff : watchOff wvec lit = off) (hsz : watchSize wvec lit = sz) (hend : endn = off + sz) :
    endn ≤ wstk.length ∧ wstk.length < 2 ^ 32 :=
  ⟨by rw [hend, ← hoff, ← hsz, hws]; exact Nat.le_trans (hlay.bounds lit hlit) hb.wlen_le,
   Nat.lt_trans (hws ▸ hb.wcap_lt) (by decide)⟩

private theorem col_lay_outside_range {cv wl l1 l2 idx : Nat} {wvec wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cv wl wvec wstk) (h1 : l1 < 2 * cv) (h2 : l2 < 2 * cv)
    (hne : l1 ≠ l2) (hlo : watchOff wvec l1 ≤ idx)
    (hhi : idx < watchOff wvec l1 + watchSize wvec l1) :
    idx < watchOff wvec l2 ∨ watchOff wvec l2 + watchSize wvec l2 ≤ idx := by
  by_cases h0 : 0 < watchSize wvec l2
  · have hp1 : 0 < watchSize wvec l1 :=
      Nat.pos_of_ne_zero fun hz =>
        Nat.not_lt_of_ge hlo (by rw [hz, Nat.add_zero] at hhi; exact hhi)
    exact (hlay.disjoint l1 l2 h1 h2 hne hp1 h0).imp (Nat.lt_of_lt_of_le hhi)
      (fun hd => Nat.le_trans hd hlo)
  · rw [Nat.eq_zero_of_not_pos h0, Nat.add_zero]; exact Nat.lt_or_ge _ _

private theorem col_lay_outside {cv wl l1 l2 k : Nat} {wvec wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cv wl wvec wstk) (h1 : l1 < 2 * cv) (h2 : l2 < 2 * cv)
    (hne : l1 ≠ l2) (hk : k < watchSize wvec l1) :
    watchOff wvec l1 + k < watchOff wvec l2 ∨
      watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l1 + k :=
  col_lay_outside_range hlay h1 h2 hne (Nat.le_add_right _ _) (Nat.add_lt_add_left hk _)

private def ColScrOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (lit out_off cap cnt : Nat) (scr : List (BitVec 32)) : Prop :=
  cnt ≤ cap ∧ scr.length = h.scratch_cap.toNat ∧
  (∀ i < h.scratch_cap.toNat, (i < out_off ∨ out_off + cap ≤ i) →
    (2048 ≤ h.scratch_cap.toNat → i ≠ bveHeapIdx h) → scr[i]? = vs.scratch_buf[i]?) ∧
  (2048 ≤ h.scratch_cap.toNat → (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
  ∀ i < cnt,
    BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena lit
      (scr[out_off + i]?.getD 0#32)

private theorem colScrOk_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit out_off cap : Nat} (hlen : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hhi : 2048 ≤ h.scratch_cap.toNat →
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) :
    ColScrOk F_cur h vs lit out_off cap 0 vs.scratch_buf :=
  ⟨Nat.zero_le _, hlen, fun _ _ _ _ => rfl, hhi, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem colScrOk_set_out {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit out_off cap cnt : Nat} {scr : List (BitVec 32)} {val : BitVec 32}
    (hok : ColScrOk F_cur h vs lit out_off cap cnt scr)
    (hcap_bd : out_off + cap ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap ≤ bveHeapIdx h)
    (hcnt_lt : cnt < cap)
    (hval : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena lit val) :
    ColScrOk F_cur h vs lit out_off cap (cnt + 1) (scr.set (out_off + cnt) val) := by
  obtain ⟨_, hlen, hfr, hhb, hent⟩ := hok
  have hlo : out_off ≤ out_off + cnt := Nat.le_add_right _ _
  have hhi : out_off + cnt < out_off + cap := Nat.add_lt_add_left hcnt_lt _
  refine ⟨Nat.succ_le_of_lt hcnt_lt, by rw [List.length_set]; exact hlen,
    fun i hi hor hnh => ?_, fun h2 => ?_, fun i hi => ?_⟩
  · rw [List.getElem?_set_ne (col_ne_of_outside hlo hhi hor)]; exact hfr i hi hor hnh
  · rw [List.getElem?_set_ne (col_ne_of_outside hlo hhi (Or.inr (hdisj h2)))]; exact hhb h2
  · by_cases heq : i = cnt
    · subst heq
      rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hhi (hlen.symm ▸ hcap_bd)), Option.getD_some]
      exact hval
    · rw [List.getElem?_set_ne (fun h => heq (Nat.add_left_cancel h).symm)]
      exact hent i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)

private theorem colScrOk_set_heap {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit out_off cap cnt : Nat} {scr : List (BitVec 32)} {hlen' : BitVec 64}
    (hok : ColScrOk F_cur h vs lit out_off cap cnt scr)
    (h2048 : 2048 ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap ≤ bveHeapIdx h)
    (hcv : h.cur_vars.toNat < 2 ^ 32) (hbd : hlen'.toNat ≤ h.cur_vars.toNat) :
    ColScrOk F_cur h vs lit out_off cap cnt (scr.set (bveHeapIdx h) (hlen'.setWidth 32)) := by
  obtain ⟨hcnt_le, hlen, hfr, _, hent⟩ := hok
  have hlt_hi := hdisj h2048
  refine ⟨hcnt_le, by rw [List.length_set]; exact hlen,
    fun i hi hor hnh => ?_, fun _ => ?_, fun i hi => ?_⟩
  · rw [List.getElem?_set_ne (Ne.symm (hnh h2048))]; exact hfr i hi hor hnh
  · rw [List.getElem?_set_self (hlen.symm ▸ col_bveHeapIdx_lt h2048), Option.getD_some,
      Common.bv64_setWidth32_toNat (Nat.lt_of_le_of_lt hbd hcv)]
    exact hbd
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi hcnt_le) out_off) hlt_hi))]
    exact hent i hi

/-! ## 2. Mode-Indexed Watch-Slice & Compaction Helpers -/

private def ColModeSliceOk (dense : Bool) (F_cur : List (List Nat)) (cv al : Nat)
    (ar wstk : List (BitVec 32)) (lit p rem : Nat) : Prop :=
  if dense then DenseWatchSliceOk F_cur cv al ar wstk lit p rem
  else WatchSliceOk F_cur cv al ar wstk lit p rem

private theorem col_modeWatchesInv_slice {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) {l : Nat} (hl : l < 2 * cv) :
    ColModeSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk l (watchOff wvec l)
      (watchSize wvec l) := by
  by_cases hc : dm = 0#64 <;>
    simp only [ModeWatchesInv, ColModeSliceOk, hc, ne_eq, not_true_eq_false, decide_false,
      not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h.slices l hl
  · exact h.slices l hl

private theorem col_modeWatchesInv_of_slices {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cv wl wvec wstk)
    (hs : ∀ l < 2 * cv, ColModeSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk l
      (watchOff wvec l) (watchSize wvec l)) :
    ModeWatchesInv F_cur cv al wl dm ar wvec wstk := by
  by_cases hc : dm = 0#64 <;>
    simp only [ModeWatchesInv, ColModeSliceOk, hc, ne_eq, not_true_eq_false, decide_false,
      not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  · exact ⟨hlay, hs⟩
  · exact ⟨hlay, hs⟩

private theorem col_modeSliceOk_empty {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p : Nat} :
    ColModeSliceOk dense F_cur cv al ar wstk lit p 0 := by
  cases dense <;> simp only [ColModeSliceOk, Bool.false_eq_true, ↓reduceIte]
  · exact .empty
  · exact .empty

private theorem col_modeSliceOk_step {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : ColModeSliceOk dense F_cur cv al ar wstk lit p rem)
    (hpos : 0 < rem) (hw0 : wstk[p]? = some w0) :
    ((w0 &&& 0x80000000#32) ≠ 0#32 →
      w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      ColModeSliceOk dense F_cur cv al ar wstk lit (p + 1) (rem - 1)) ∧
    ((w0 &&& 0x80000000#32) = 0#32 →
      2 ≤ rem ∧ ∃ cr, wstk[p + 1]? = some cr ∧ (dense = true → 3 ≤ w0.toNat) ∧
        cr.toNat < 0x80000000 ∧ cr.toNat ∈ arenaClauseRefs ar al ∧
        ColModeSliceOk dense F_cur cv al ar wstk lit (p + 2) (rem - 2)) := by
  cases dense <;> simp only [ColModeSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · cases h with
    | empty => cases hpos
    | bin hp hf hne hlt hent hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun _ => ⟨hne, hlt, hent, by simpa using hrest⟩, fun h0 => absurd h0 hf⟩
    | large hp hp1 hf hlt href hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun hne => absurd hf hne,
        fun _ => ⟨Nat.le_add_left 2 _, _, hp1, fun hc => False.elim hc, hlt, href,
          by simpa using hrest⟩⟩
  · cases h with
    | empty => cases hpos
    | bin hp hf hne hlt hent hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun _ => ⟨hne, hlt, hent, by simpa using hrest⟩, fun h0 => absurd h0 hf⟩
    | occ hp hp1 hf hsz hlt href hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun hne => absurd hf hne,
        fun _ => ⟨Nat.le_add_left 2 _, _, hp1, fun _ => hsz, hlt, href,
          by simpa using hrest⟩⟩

private theorem col_modeSliceOk_relocate {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : ColModeSliceOk dense F_cur cv al ar wstk lit p rem) :
    ColModeSliceOk dense F_cur cv al ar wstk' lit p' rem := by
  cases dense <;> simp only [ColModeSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact watchSliceOk_relocate hw h
  · exact denseWatchSliceOk_relocate hw h

private theorem col_modeSliceOk_concat {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n1 n2 : Nat}
    (h1 : ColModeSliceOk dense F_cur cv al ar wstk lit p n1)
    (h2 : ColModeSliceOk dense F_cur cv al ar wstk lit (p + n1) n2) :
    ColModeSliceOk dense F_cur cv al ar wstk lit p (n1 + n2) := by
  cases dense <;> simp only [ColModeSliceOk, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · induction h1 with
    | empty => simpa using h2
    | @bin q r w0 hq hf hne hlt hent _ ih =>
      rw [Nat.add_right_comm r 1 n2]
      exact WatchSliceOk.bin hq hf hne hlt hent
        (ih (by rw [Nat.add_assoc q 1 r, Nat.add_comm 1 r]; exact h2))
    | @large q r w0 cr hq hq1 hf hlt href _ ih =>
      rw [Nat.add_right_comm r 2 n2]
      exact WatchSliceOk.large hq hq1 hf hlt href
        (ih (by rw [Nat.add_assoc q 2 r, Nat.add_comm 2 r]; exact h2))
  · induction h1 with
    | empty => simpa using h2
    | @bin q r w0 hq hf hne hlt hent _ ih =>
      rw [Nat.add_right_comm r 1 n2]
      exact DenseWatchSliceOk.bin hq hf hne hlt hent
        (ih (by rw [Nat.add_assoc q 1 r, Nat.add_comm 1 r]; exact h2))
    | @occ q r w0 cr hq hq1 hf hsz hlt href _ ih =>
      rw [Nat.add_right_comm r 2 n2]
      exact DenseWatchSliceOk.occ hq hq1 hf hsz hlt href
        (ih (by rw [Nat.add_assoc q 2 r, Nat.add_comm 2 r]; exact h2))

private theorem col_modeSliceOk_append_bin {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 : BitVec 32}
    (h : ColModeSliceOk dense F_cur cv al ar wstk lit p n)
    (hp : wstk[p + n]? = some w0) (hf : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    ColModeSliceOk dense F_cur cv al ar wstk lit p (n + 1) := by
  refine col_modeSliceOk_concat h ?_
  cases dense <;> simp only [ColModeSliceOk, Bool.false_eq_true, ↓reduceIte]
  · exact .bin hp hf hne hlt hent .empty
  · exact .bin hp hf hne hlt hent .empty

private theorem col_modeSliceOk_append_large {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 cr : BitVec 32}
    (h : ColModeSliceOk dense F_cur cv al ar wstk lit p n)
    (hp0 : wstk[p + n]? = some w0) (hp1 : wstk[p + n + 1]? = some cr)
    (hf : (w0 &&& 0x80000000#32) = 0#32) (hsz : dense = true → 3 ≤ w0.toNat)
    (hlt : cr.toNat < 0x80000000) (href : cr.toNat ∈ arenaClauseRefs ar al) :
    ColModeSliceOk dense F_cur cv al ar wstk lit p (n + 2) := by
  refine col_modeSliceOk_concat h ?_
  cases dense <;> simp only [ColModeSliceOk, Bool.false_eq_true, ↓reduceIte]
  · exact .large hp0 hp1 hf hlt href .empty
  · exact .occ hp0 hp1 hf (hsz rfl) hlt href .empty

private theorem col_watchStackLayout_set_ne {cv wlen idx : Nat}
    {wvec wstk : List (BitVec 32)} {w : BitVec 32}
    (hlay : WatchStackLayout cv wlen wvec wstk) (hne : w ≠ 0xFFFFFFFF#32) :
    WatchStackLayout cv wlen wvec (wstk.set idx w) := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, fun j hj k hk => ?_⟩
  by_cases heq : watchOff wvec j + k = idx
  · rw [heq]
    by_cases hlt : idx < wstk.length
    · rw [List.getElem?_set_self hlt]; simpa using hne
    · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.not_lt.mp hlt)]; simp
  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hlay.no_sentinel j hj k hk

private def ColWatchInv (F_cur : List (List Nat)) (h : FullHdr) (ar : List (BitVec 32))
    (lit off sz q p : Nat) (wvec wstk : List (BitVec 32)) : Prop :=
  wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
  WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
  watchOff wvec lit = off ∧ watchSize wvec lit = sz ∧
  (∀ l < 2 * h.cur_vars.toNat, l ≠ lit →
    ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat h.arena_len.toNat
      ar wstk l (watchOff wvec l) (watchSize wvec l)) ∧
  ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat h.arena_len.toNat
    ar wstk lit off (q - off) ∧
  ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat h.arena_len.toNat
    ar wstk lit p (off + sz - p)

private theorem colWatchInv_init {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} {lit : Nat}
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hws : wstk.length = h.wcap.toNat)
    (hlit : lit < 2 * h.cur_vars.toNat)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar wvec wstk) :
    ColWatchInv F_cur h ar lit (watchOff wvec lit) (watchSize wvec lit)
      (watchOff wvec lit) (watchOff wvec lit) wvec wstk :=
  ⟨hwv, hws, modeWatchesInv_layout hmw, rfl, rfl,
   fun l hl _ => col_modeWatchesInv_slice hmw hl,
   by rw [Nat.sub_self]; exact col_modeSliceOk_empty,
   by rw [Nat.add_sub_cancel_left]; exact col_modeWatchesInv_slice hmw hlit⟩

private theorem colWatchInv_rembin {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit ot off sz q p : Nat}
    (hw : ColWatchInv F_cur h ar lit off sz q p wvec wstk)
    (hlit : lit < 2 * h.cur_vars.toNat) (hot : ot < 2 * h.cur_vars.toNat) (hne : ot ≠ lit)
    (hq_lo : off ≤ q) (_hq_le : q ≤ p) (_hp_lt : p < off + sz)
    (hwl : h.wlen.toNat ≤ h.wcap.toNat)
    (hwv' : wvec'.length = 4 * h.max_vars.toNat) (hws' : wstk'.length = h.wcap.toNat)
    (hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk')
    (hother_wv : ∀ l < 2 * h.cur_vars.toNat, l ≠ ot →
      watchOff wvec' l = watchOff wvec l ∧ watchSize wvec' l = watchSize wvec l)
    (hout_ws : ∀ idx < h.wcap.toNat,
      (ot < 2 * h.cur_vars.toNat → idx < watchOff wvec ot ∨
        watchOff wvec ot + watchSize wvec ot ≤ idx) → wstk'[idx]? = wstk[idx]?)
    (hot_slice : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
      h.arena_len.toNat ar wstk' ot (watchOff wvec' ot) (watchSize wvec' ot))
    (hsuf1 : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
      h.arena_len.toNat ar wstk lit (p + 1) (off + sz - (p + 1))) :
    ColWatchInv F_cur h ar lit off sz q (p + 1) wvec' wstk' := by
  obtain ⟨_, _, hlay, hoff, hsz, hoth, hpref, _⟩ := hw
  have hlit_wv := hother_wv lit hlit (Ne.symm hne)
  have hlit_bd : off + sz ≤ h.wcap.toNat :=
    Nat.le_trans (hoff ▸ hsz ▸ hlay.bounds lit hlit) hwl
  have hlit_ws : ∀ idx, off ≤ idx → idx < off + sz → wstk'[idx]? = wstk[idx]? :=
    fun idx h1 h2 => hout_ws idx (Nat.lt_of_lt_of_le h2 hlit_bd) fun _ =>
      col_lay_outside_range hlay hlit hot (Ne.symm hne) (hoff.symm ▸ h1) (hoff ▸ hsz ▸ h2)
  refine ⟨hwv', hws', hlay', hlit_wv.1.trans hoff, hlit_wv.2.trans hsz,
    fun l hl hll => ?_,
    col_modeSliceOk_relocate (fun k hk => hlit_ws (off + k) (Nat.le_add_right _ _)
      (Nat.lt_of_lt_of_le (col_off_add_lt hq_lo hk) (Nat.le_trans _hq_le (Nat.le_of_lt _hp_lt))))
      hpref,
    col_modeSliceOk_relocate (fun k hk => hlit_ws (p + 1 + k)
      (Nat.le_trans hq_lo (Nat.le_trans _hq_le
        (Nat.le_trans (Nat.le_add_right p 1) (Nat.le_add_right _ k))))
      (Nat.add_lt_of_lt_sub' hk)) hsuf1⟩
  by_cases hlo : l = ot
  · subst hlo; exact hot_slice
  · have hlwv := hother_wv l hl hlo
    rw [hlwv.1, hlwv.2]
    refine col_modeSliceOk_relocate (fun k hk => ?_) (hoth l hl hll)
    exact hout_ws (watchOff wvec l + k)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (hlay.bounds l hl) hwl))
      fun _ => col_lay_outside hlay hl hot hlo hk

private theorem colWatchInv_keep_bin {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} {lit off sz q p : Nat} {w0 : BitVec 32}
    (hw : ColWatchInv F_cur h ar lit off sz q p wvec wstk) (hlit : lit < 2 * h.cur_vars.toNat)
    (hq_lo : off ≤ q) (hq_le : q ≤ p) (hp_lt : p < off + sz) (hq_lt : q < wstk.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hsuf1 : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
      h.arena_len.toNat ar wstk lit (p + 1) (off + sz - (p + 1))) :
    ColWatchInv F_cur h ar lit off sz (q + 1) (p + 1) wvec (wstk.set q w0) := by
  obtain ⟨hwv, hws, hlay, hoff, hsz, hoth, hpref, _⟩ := hw
  have hpref1 := col_modeSliceOk_relocate (wstk' := wstk.set q w0)
    (fun k hk => List.getElem?_set_ne (Nat.ne_of_gt (col_off_add_lt hq_lo hk))) hpref
  have hpref2 := col_modeSliceOk_append_bin hpref1
    (by rw [Nat.add_sub_of_le hq_lo]; exact List.getElem?_set_self hq_lt)
    hbin hne hot_lt hent
  refine ⟨hwv, by rw [List.length_set]; exact hws,
    col_watchStackLayout_set_ne hlay hne, hoff, hsz, fun l hl hll => ?_,
    by simpa only [Nat.sub_add_comm hq_lo] using hpref2,
    col_modeSliceOk_relocate (fun k _ => List.getElem?_set_ne
      (Nat.ne_of_lt (Nat.lt_of_le_of_lt hq_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_add_right _ k))))) hsuf1⟩
  refine col_modeSliceOk_relocate (fun k hk => List.getElem?_set_ne ?_) (hoth l hl hll)
  exact col_ne_of_outside hq_lo (Nat.lt_of_le_of_lt hq_le hp_lt)
    (hoff ▸ hsz ▸ col_lay_outside hlay hl hlit hll hk)

private theorem colWatchInv_keep_large {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} {lit off sz q p : Nat} {w0 cr : BitVec 32}
    (hw : ColWatchInv F_cur h ar lit off sz q p wvec wstk) (hlit : lit < 2 * h.cur_vars.toNat)
    (hq_lo : off ≤ q) (hq_le : q ≤ p) (hp2_le : p + 2 ≤ off + sz) (hq1_lt : q + 1 < wstk.length)
    (hnb : (w0 &&& 0x80000000#32) = 0#32)
    (hsz3 : decide (h.dense_mode ≠ 0#64) = true → 3 ≤ w0.toNat)
    (hcr_lt : cr.toNat < 0x80000000) (href : cr.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hsuf2 : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
      h.arena_len.toNat ar wstk lit (p + 2) (off + sz - (p + 2))) :
    ColWatchInv F_cur h ar lit off sz (q + 2) (p + 2) wvec ((wstk.set q w0).set (q + 1) cr) := by
  obtain ⟨hwv, hws, hlay, hoff, hsz, hoth, hpref, _⟩ := hw
  let ws1 := wstk.set q w0
  let ws2 := ws1.set (q + 1) cr
  have hne0 : w0 ≠ 0xFFFFFFFF#32 := fun heq => by rw [heq] at hnb; revert hnb; decide
  have hne1 : cr ≠ 0xFFFFFFFF#32 := fun heq => by rw [heq] at hcr_lt; revert hcr_lt; decide
  have hws2_ne : ∀ idx, idx ≠ q → idx ≠ q + 1 → ws2[idx]? = wstk[idx]? := fun idx h1 h2 => by
    dsimp only [ws2, ws1]; rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
  have hpref1 := col_modeSliceOk_relocate (wstk' := ws2)
    (fun k hk =>
      have hlt := col_off_add_lt hq_lo hk
      hws2_ne (off + k) (Nat.ne_of_lt hlt) (Nat.ne_of_lt (Nat.lt_succ_of_lt hlt))) hpref
  have hpref2 := col_modeSliceOk_append_large hpref1
    (by rw [Nat.add_sub_of_le hq_lo]; dsimp only [ws2, ws1]
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self q)),
          List.getElem?_set_self (Nat.lt_of_succ_lt hq1_lt)])
    (by rw [Nat.add_sub_of_le hq_lo]; dsimp only [ws2, ws1]
        rw [List.getElem?_set_self (by rw [List.length_set]; exact hq1_lt)])
    hnb hsz3 hcr_lt href
  refine ⟨hwv, by rw [List.length_set, List.length_set]; exact hws,
    col_watchStackLayout_set_ne (col_watchStackLayout_set_ne hlay hne0) hne1,
    hoff, hsz, fun l hl hll => ?_,
    by simpa only [Nat.sub_add_comm hq_lo] using hpref2,
    col_modeSliceOk_relocate (fun k _ =>
      have hq1_lt_p2 : q + 1 < p + 2 + k :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hq_le (by decide : 1 < 2))
          (Nat.le_add_right _ k)
      hws2_ne (p + 2 + k) (Nat.ne_of_gt (Nat.lt_of_succ_lt hq1_lt_p2))
        (Nat.ne_of_gt hq1_lt_p2)) hsuf2⟩
  refine col_modeSliceOk_relocate (fun k hk => ?_) (hoth l hl hll)
  have hor := hoff ▸ hsz ▸ col_lay_outside hlay hl hlit hll hk
  have hq1_hi : q + 1 < off + sz :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hq_le (by decide : 1 < 2)) hp2_le
  exact hws2_ne _ (col_ne_of_outside hq_lo (Nat.lt_of_succ_lt hq1_hi) hor).symm
    (col_ne_of_outside (Nat.le_succ_of_le hq_lo) hq1_hi hor).symm

private theorem col_modeWatchesInv_shrink_slice {F_cur : List (List Nat)} {cv al wl l nsz : Nat}
    {dm : BitVec 64} {ar wvec wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wl wvec wstk)
    (hothers : ∀ j < 2 * cv, j ≠ l →
      ColModeSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk j
        (watchOff wvec j) (watchSize wvec j))
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l + nsz ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hslice : ColModeSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk l (watchOff wvec l) nsz) :
    ModeWatchesInv F_cur cv al wl dm ar (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    unfold watchOff wvec'; rw [List.getElem?_set_ne (col_two_mul_add1_ne l j)]
  have hsz_self : watchSize wvec' l = nsz := by
    unfold watchSize wvec'
    rw [List.getElem?_set_self h2l1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnsz32]
  have hsz_ne : ∀ j, j ≠ l → watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchSize wvec'; rw [List.getElem?_set_ne (col_two_mul_add1_ne_add1 hj)]
  have hout_other : ∀ j, j < 2 * cv → j ≠ l → ∀ idx < watchSize wvec j,
      wstk'[watchOff wvec j + idx]? = wstk[watchOff wvec j + idx]? :=
    fun j hj hjl idx hidx => hout _ ((col_lay_outside hlay hj hl hjl hidx).imp_left
      (fun h0 => Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _)))
  have hlay' : WatchStackLayout cv wl wvec' wstk' := by
    refine ⟨fun j hj => ?_, fun j hj hpos => ?_, fun j1 j2 hj1 hj2 hne hp1 hp2 => ?_,
      fun j hj idx hidx => ?_⟩
    · rw [hoff_eq j]; by_cases hjl : j = l
      · subst hjl; rw [hsz_self]
        exact Nat.le_trans (Nat.add_le_add_left hnsz _) (hlay.bounds j hj)
      · rw [hsz_ne j hjl]; exact hlay.bounds j hj
    · rw [hoff_eq j]; by_cases hjl : j = l
      · subst hjl; rw [hsz_self] at hpos; exact hlay.pos_off j hj (Nat.lt_of_lt_of_le hpos hnsz)
      · rw [hsz_ne j hjl] at hpos; exact hlay.pos_off j hj hpos
    · rw [hoff_eq j1, hoff_eq j2]; by_cases h1 : j1 = l
      · subst h1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne j2 (Ne.symm hne)] at hp2 ⊢
        exact (hlay.disjoint j1 j2 hj1 hj2 hne (Nat.lt_of_lt_of_le hp1 hnsz) hp2).imp_left
          (Nat.le_trans (Nat.add_le_add_left hnsz _))
      · by_cases h2 : j2 = l
        · subst h2; rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_self] at hp2 ⊢
          exact (hlay.disjoint j1 j2 hj1 hj2 hne hp1 (Nat.lt_of_lt_of_le hp2 hnsz)).imp_right
            (Nat.le_trans (Nat.add_le_add_left hnsz _))
        · rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_ne j2 h2] at hp2 ⊢
          exact hlay.disjoint j1 j2 hj1 hj2 hne hp1 hp2
    · rw [hoff_eq j]; by_cases hjl : j = l
      · subst hjl; rw [hsz_self] at hidx
        rw [hout _ (Or.inl (Nat.add_lt_add_left hidx _))]
        exact hlay.no_sentinel j hj idx (Nat.lt_of_lt_of_le hidx hnsz)
      · rw [hsz_ne j hjl] at hidx
        rw [hout_other j hj hjl idx hidx]; exact hlay.no_sentinel j hj idx hidx
  refine col_modeWatchesInv_of_slices hlay' fun j hj => ?_
  rw [hoff_eq j]; by_cases hjl : j = l
  · subst hjl; rw [hsz_self]
    exact col_modeSliceOk_relocate (fun k hk => hout _ (Or.inl (Nat.add_lt_add_left hk _))) hslice
  · rw [hsz_ne j hjl]
    exact col_modeSliceOk_relocate (hout_other j hj hjl) (hothers j hj hjl)

private def ColBinSatUSt : Type :=
  List (BitVec 32) × List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def ColBinSatOccInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wu1 nb : BitVec 64) (fl wvec1 wstk1 ws1 : List (BitVec 32))
    (ss : List (BitVec 64)) (scr : List (BitVec 32)) : List (BitVec 32) → Mem 64 → Prop :=
  fun ws2_1 m1o => ws2_1.length = 2 * h.max_vars.toNat ∧
    ColHeap hp h vs R wu1 nb fl wvec1 wstk1 ws1 ws2_1 ss scr m1o

private noncomputable def ColBinSatNbInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wu1 : BitVec 64) (fl wvec1 wstk1 ws1 ws2_1 : List (BitVec 32))
    (ss : List (BitVec 64)) (scr : List (BitVec 32)) : BitVec 64 → Mem 64 → Prop :=
  fun nb1 => ColHeap hp h vs R wu1 nb1 fl wvec1 wstk1 ws1 ws2_1 ss scr

private noncomputable def ColBinSatUInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (out_off : Nat) (cap lit cnt : BitVec 32)
    (wu1 nb1 : BitVec 64) (wvec1 wstk1 ws2_1 : List (BitVec 32)) :
    ColBinSatUSt → Mem 64 → Prop :=
  fun (flU, ws1U, ssU, scrU) mU =>
    flU.length = h.max_vars.toNat ∧ ws1U.length = 2 * h.max_vars.toNat ∧
    ssU.length = h.max_vars.toNat ∧ BveFlagsRel vs.values vs.flags flU ∧
    ColScrOk F_cur h vs lit.toNat out_off cap.toNat cnt.toNat scrU ∧
    ColHeap hp h vs R wu1 nb1 flU wvec1 wstk1 ws1U ws2_1 ssU scrU mU

private noncomputable def collectBinCandInner {τ : List Ty}
    (fl_p vals_p cv : BitVec 64) (uv bv : BitVec 32)
    (Js : Cont []) (kPush : Cont [] → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var uv, ())⟩ fun p =>
  .let_ ⟨.cmp .ult i64 .bool (by decide), (.var p.fst, .var cv, ())⟩ fun p =>
  .jnz (.var p.fst)
    (.let_ ⟨.cmp .ne i32 .bool (by decide), (.var uv, .var bv, ())⟩ fun p => .jnz (.var p.fst)
      (.let_ ⟨.zext 32 64, (.var uv, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
        fun p => .let_ ⟨.add i64, (.var fl_p, .var p.fst, ())⟩ fun p => .load i32 (.var p.fst)
        fun ld => .let_ ⟨.and i32, (.var ld, .imm 1, ())⟩ fun p =>
        .let_ ⟨.cmp .ne i32 .bool (by decide), (.var p.fst, .imm 0, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.zext 32 64, (.var uv, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
            fun p => .let_ ⟨.add i64, (.var fl_p, .var p.fst, ())⟩ fun p => .load i32 (.var p.fst)
            fun ld => .let_ ⟨.and i32, (.var ld, .imm 2, ())⟩ fun p =>
            .let_ ⟨.cmp .eq i32 .bool (by decide), (.var p.fst, .imm 0, ())⟩ fun p =>
            .jnz (.var p.fst)
              (.let_ ⟨.zext 32 64, (.var uv, ())⟩ fun p => .let_ ⟨.sext 32 64, (.imm 1, ())⟩
                fun p_4 => .let_ ⟨.shl i64, (.var p.fst, .var p_4.fst, ())⟩ fun p =>
                .let_ ⟨.add i64, (.var vals_p, .var p.fst, ())⟩ fun p => .load i8 (.var p.fst)
                fun ld => .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p =>
                .let_ ⟨.sext 8 32, (.var ld, ())⟩ fun p_5 =>
                .let_ ⟨.sext 8 32, (.var p.fst, ())⟩ fun p_6 =>
                .let_ ⟨.cmp .eq i32 .bool (by decide), (.var p_5.fst, .var p_6.fst, ())⟩ fun p =>
                .jnz (.var p.fst)
                  (.let_ ⟨.zext 32 64, (.var uv, ())⟩ fun p =>
                    .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩ fun p =>
                    .let_ ⟨.add i64, (.var fl_p, .var p.fst, ())⟩ fun p_7 =>
                    .let_ ⟨.zext 32 64, (.var uv, ())⟩ fun p =>
                    .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩ fun p =>
                    .let_ ⟨.add i64, (.var fl_p, .var p.fst, ())⟩ fun p =>
                    .load i32 (.var p.fst) fun ld => .let_ ⟨.or i32, (.var ld, .imm 16, ())⟩
                    fun p => .store (.var p.fst) (.var p_7.fst)
                      (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js ()) .nil)
                        fun JsP => kPush JsP.fst))
                  (.jump Js ())) (.jump Js ())) (.jump Js ())) (.jump Js ())) (.jump Js ())

private noncomputable def collectBinOccInner {τ : List Ty}
    (hp wvec_p occ_p : BitVec 64) (ot old_ot : BitVec 32) (Jocc : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.add i64, (.var hp, .imm 1136, ())⟩ fun p => .load i64 (.var p.fst) fun ld =>
  .let_ ⟨.cmp .eq i64 .bool (by decide), (.var ld, .imm 1, ())⟩ fun p => .jnz (.var p.fst)
    (.let_ ⟨.zext 32 64, (.var ot, ())⟩ fun p => .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p1a =>
     .let_ ⟨.shl i64, (.var p.fst, .var p1a.fst, ())⟩ fun p =>
     .let_ ⟨.add i64, (.var p.fst, .imm 1, ())⟩ fun p =>
     .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩ fun p =>
     .let_ ⟨.add i64, (.var wvec_p, .var p.fst, ())⟩ fun p => .load i32 (.var p.fst) fun ld =>
     .let_ ⟨.cmp .ult i32 .bool (by decide), (.var ld, .var old_ot, ())⟩ fun p => .jnz (.var p.fst)
       (.let_ ⟨.zext 32 64, (.var ot, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
        fun p => .let_ ⟨.add i64, (.var occ_p, .var p.fst, ())⟩ fun p => .load i32 (.var p.fst)
        fun ld => .let_ ⟨.cmp .ugt i32 .bool (by decide), (.var ld, .imm 0, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.zext 32 64, (.var ot, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
           fun p => .let_ ⟨.add i64, (.var occ_p, .var p.fst, ())⟩ fun p_dst =>
           .let_ ⟨.zext 32 64, (.var ot, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
           fun p => .let_ ⟨.add i64, (.var occ_p, .var p.fst, ())⟩ fun p =>
           .load i32 (.var p.fst) fun ld => .let_ ⟨.sub i32, (.var ld, .imm 1, ())⟩ fun p =>
           .store (.var p.fst) (.var p_dst.fst) (.jump Jocc ()))
          (.jump Jocc ())) (.jump Jocc ())) (.jump Jocc ())

private noncomputable def collectBinSatExpr {τ : List Ty}
    (hp wvec_p fl_p vals_p scr_p occ_p cv p1 q : BitVec 64)
    (lit ot bv hidx cnt rem_cnt old_ot : BitVec 32) (JL : Cont [i64, i64, i32, i32]) :
    Expr Val Cont τ :=
  .call (as := [i64, i32, i32]) (bs := []) "kissat_remove_binary_watch"
    (.var hp, .var ot, .var lit, ()) fun _ =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ ⟨.add i32, (.var rem_cnt, .imm 1, ())⟩ fun p_rem =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .let_ ⟨.lshr i32, (.var ot, .imm 1, ())⟩ fun p_3 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .jump JL (.var p1, .var q, .var cnt, .var p_rem.fst, ())) .nil) fun Js =>
      collectBinCandInner fl_p vals_p cv p_3.fst bv Js.fst fun JsP =>
        .let_ ⟨.add i64, (.var hp, .imm 928, ())⟩ fun p => .load i64 (.var p.fst) fun ld =>
        .let_ ⟨.cmp .uge i64 .bool (by decide), (.var ld, .imm 2048, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.zext 32 64, (.var hidx, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
           fun p => .let_ ⟨.add i64, (.var scr_p, .var p.fst, ())⟩ fun p_8 =>
           .let_ ⟨.zext 32 64, (.var hidx, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
           fun p => .let_ ⟨.add i64, (.var scr_p, .var p.fst, ())⟩ fun p =>
           .load i32 (.var p.fst) fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p =>
           .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
             (.var hp, .var p.fst, .var p_3.fst, ()) fun p =>
           .let_ ⟨.trunc 64 32, (.var p.fst, ())⟩ fun p =>
           .store (.var p.fst) (.var p_8.fst) (.jump JsP ()))
          (.jump JsP ())) .nil) fun Js =>
    .let_ ⟨.add i64, (.var hp, .imm 504, ())⟩ fun p => .load i64 (.var p.fst) fun ld =>
    .let_ ⟨.cmp .ugt i64 .bool (by decide), (.var ld, .imm 0, ())⟩ fun p => .jnz (.var p.fst)
      (.let_ ⟨.add i64, (.var hp, .imm 504, ())⟩ fun p => .load i64 (.var p.fst) fun ld =>
       .let_ ⟨.sub i64, (.var ld, .imm 1, ())⟩ fun p =>
       .let_ ⟨.add i64, (.var hp, .imm 504, ())⟩ fun p_2 =>
       .store (.var p.fst) (.var p_2.fst) (.jump Js.fst ()))
      (.jump Js.fst ())) .nil) fun Jocc =>
  collectBinOccInner hp wvec_p occ_p ot old_ot Jocc.fst

private theorem collect_bin_cand_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R_fv SInv : Mem 64 → Prop}
    {uv bv : BitVec 32} {fl : List (BitVec 32)} {m2 : Mem 64}
    {Js : Cont []} {kPush : Cont [] → Expr Val Cont τ}
    (hb : DenseHdrBounds h) (hva_len : vs.values.length = 2 * h.max_vars.toNat)
    (hfl_len : fl.length = h.max_vars.toNat) (hfrel : BveFlagsRel vs.values vs.flags fl)
    (hm_fv : (array (t := i32) h.flags fl ⋆ array (t := i8) h.values vs.values ⋆ R_fv) m2)
    (hS0 : SInv m2) (hJs : ∀ m', SInv m' → Js () m')
    (hPush : ∀ (fl3 : List (BitVec 32)) (m3 : Mem 64) (JsP : Cont []),
      fl3.length = h.max_vars.toNat → BveFlagsRel vs.values vs.flags fl3 →
      (array (t := i32) h.flags fl3 ⋆ array (t := i8) h.values vs.values ⋆ R_fv) m3 →
      (∀ m', SInv m' → JsP () m') → wp Γ Q X (kPush JsP) m3) :
    wp Γ Q X (collectBinCandInner h.flags h.values h.cur_vars uv bv Js kPush) m2 := by
  have hmx := hb.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  unfold collectBinCandInner
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m3 fl3 hfl3 _ hm3
        have huv_mv : uv.toNat < h.max_vars.toNat :=
          Nat.lt_of_lt_of_le (by assumption) hcv
        have hval0 : vs.values[2 * uv.toNat]?.getD 0#8 = 0#8 := by
          have h2_lt : 2 * uv.toNat < vs.values.length :=
            hva_len ▸ Nat.mul_lt_mul_of_pos_left huv_mv Nat.zero_lt_two
          rw [List.getElem?_eq_getElem h2_lt, Option.getD_some]
          exact Common.bv8_sext32_eq0_of_eq0 (by assumption)
        have hfrel3 : BveFlagsRel vs.values vs.flags fl3 := by
          rw [hfl3]; exact col_bveFlagsRel_set hfrel (hfl_len ▸ huv_mv) hval0
        have hfl3_l : fl3.length = h.max_vars.toNat := by
          rw [hfl3, List.length_set]; exact hfl_len
        refine wp_join_group (ts := []) (fun _ m' => SInv m')
          (by intro _ _ m' hs'; rw [Blocks.get_here, wp_jump]; exact hJs m' hs')
          fun JsP hJp => hPush fl3 m3 JsP hfl3_l hfrel3
            (by fperm hm3) (fun m' hs' => hJp () m' hs')

private theorem collect_bin_occ_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {hp wvec_p occ_p : BitVec 64} {h_cur : FullHdr} {R_occ : Mem 64 → Prop}
    {ot old_ot : BitVec 32} {wvec1 ws2 : List (BitVec 32)} {m1 : Mem 64} {Jocc : Cont []}
    (hcv : h_cur.cur_vars.toNat ≤ h_cur.max_vars.toNat)
    (hot : ot.toNat < 2 * h_cur.cur_vars.toNat)
    (hwv1 : wvec1.length = 4 * h_cur.max_vars.toNat)
    (hws2 : ws2.length = 2 * h_cur.max_vars.toNat)
    (hm1 : (Eq (h_cur.At hp) ⋆ array (t := i32) wvec_p wvec1 ⋆
      array (t := i32) occ_p ws2 ⋆ R_occ) m1)
    (hJocc : ∀ ws2' m1o, ws2'.length = 2 * h_cur.max_vars.toNat →
      (Eq (h_cur.At hp) ⋆ array (t := i32) wvec_p wvec1 ⋆
        array (t := i32) occ_p ws2' ⋆ R_occ) m1o → Jocc () m1o) :
    wp Γ Q X (collectBinOccInner hp wvec_p occ_p ot old_ot Jocc) m1 := by
  unfold collectBinOccInner
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1o ws2_1 hws2_1 _ hm1o
        exact hJocc ws2_1 m1o (by rw [hws2_1, List.length_set]; exact hws2) (by fperm hm1o)
    · ftactic => exact hJocc ws2 m1 hws2 hm1
    · ftactic => exact hJocc ws2 m1 hws2 hm1
    · ftactic => exact hJocc ws2 m1 hws2 hm1

private theorem collect_bin_sat_wp {τ : List Ty} (Γ : Env)
    (hRemBin : Γ.Has "kissat_remove_binary_watch" Spec.Watch.removeBinaryWatchSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (Q : Post τ) (X : XPost) (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (vs : ArrVals) (R : Mem 64 → Prop) (out_off : Nat)
    (cap lit ot hidx cnt rem_cnt old_ot : BitVec 32)
    (offv szv p q wu nb : BitVec 64) (fl wvec wstk ws1 ws2 : List (BitVec 32))
    (ss : List (BitVec 64)) (scr : List (BitVec 32)) (mC : Mem 64)
    (JL : Cont [i64, i64, i32, i32])
    (hb : DenseHdrBounds h) (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hot_ne : ot.toNat ≠ lit.toNat)
    (hq_lo : offv.toNat ≤ q.toNat) (hq_le : q.toNat ≤ p.toNat)
    (hp_lt : p.toNat < offv.toNat + szv.toNat)
    (hva_len : vs.values.length = 2 * h.max_vars.toNat)
    (hfl_len : fl.length = h.max_vars.toNat) (hqs_len : vs.q_stamp.length = h.max_vars.toNat)
    (hsc_len : vs.score.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hws2_len : ws2.length = 2 * h.max_vars.toNat) (hss_len : ss.length = h.max_vars.toNat)
    (hfrel : BveFlagsRel vs.values vs.flags fl)
    (hw : ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat p.toNat wvec wstk)
    (hsuf1 : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat h.arena_len.toNat
      vs.arena wstk lit.toNat (p.toNat + 1) (offv.toNat + szv.toNat - (p.toNat + 1)))
    (hscr : ColScrOk F_cur h vs lit.toNat out_off cap.toNat cnt.toNat scr)
    (hmC : ColHeap hp h vs R wu nb fl wvec wstk ws1 ws2 ss scr mC)
    (hCont : ∀ (wu' nb' : BitVec 64) (fl' wvec' wstk' ws1' ws2' : List (BitVec 32))
      (ss' : List (BitVec 64)) (scr' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = h.max_vars.toNat → ws1'.length = 2 * h.max_vars.toNat →
      ws2'.length = 2 * h.max_vars.toNat →
      ss'.length = h.max_vars.toNat → BveFlagsRel vs.values vs.flags fl' →
      ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat (p.toNat + 1)
        wvec' wstk' →
      ColScrOk F_cur h vs lit.toNat out_off cap.toNat cnt.toNat scr' →
      ColHeap hp h vs R wu' nb' fl' wvec' wstk' ws1' ws2' ss' scr' m' →
      JL (p + 1#64, q, cnt, rem_cnt + 1#32, ()) m') :
    wp Γ Q X (collectBinSatExpr hp h.watch_vec h.flags h.values h.scratch_buf h.work_stk2 h.cur_vars
      (p + 1#64) q lit ot (lit >>> 1) hidx cnt rem_cnt old_ot JL) mC := by
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; have hsc_lt' := hsc_lt
  unfold dimacsBound at hmx hwc hsc_lt'
  have hcv := hb.cur_vars_le; have hwl := hb.wlen_le
  unfold collectBinSatExpr
  refine wp_call_of_spec _ _ (hRemBin _ _ _ X ?_)
  dsimp only [Spec.Watch.removeBinaryWatchSpec, vals, Arg.val]
  refine ⟨collectHdr h wu nb, (vs.set .watch_vec wvec).set .watch_stk wstk,
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
    array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
    array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R,
    ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩,
    col_watchBase_lens hw.1 hw.2.1,
    fun _ => hw.2.2.1.bounds ot.toNat hot, ?_,
    fun wvec1 wstk1 wu1 m1 hl1 _ hother1 hout1 hws_ot hds_ot hlay1 _ _ hm1 => ?_⟩
  · rw [col_watchBase_arrSet]; fperm [ColHeap] hmC
  · have hwv1 : wvec1.length = 4 * h.max_vars.toNat := hl1 .watch_vec (by decide)
    have hws1 : wstk1.length = h.wcap.toNat := hl1 .watch_stk (by decide)
    have hlay1' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec1 wstk1 := hlay1 hw.2.2.1
    have hot_slice1 : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
        h.arena_len.toNat vs.arena wstk1 ot.toNat (watchOff wvec1 ot.toNat)
        (watchSize wvec1 ot.toNat) := by
      have h0 := hw.2.2.2.2.2.1 ot.toNat hot hot_ne
      by_cases hdm : h.dense_mode = 0#64 <;>
        simp only [ColModeSliceOk, hdm, ne_eq, not_true_eq_false, decide_false,
          not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      · exact hws_ot F_cur h.arena_len.toNat vs.arena h0
      · exact hds_ot F_cur h.arena_len.toNat vs.arena h0
    have hw1 : ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat (p.toNat + 1)
        wvec1 wstk1 :=
      colWatchInv_rembin hw hlit hot hot_ne hq_lo hq_le hp_lt hwl hwv1 hws1 hlay1' hother1 hout1
        hot_slice1 hsuf1
    have hm1_u : ColHeap hp h vs R wu1 nb fl wvec1 wstk1 ws1 ws2 ss scr m1 := by
      rw [col_watchBase_arrSet, collectHdr_set_wu] at hm1
      fperm [ColHeap] hm1
    clear hmC hm1
    refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
      (ColBinSatOccInv hp h vs R wu1 nb fl wvec1 wstk1 ws1 ss scr) ?_ ?_
    · rintro _ ws2_1 m1o ⟨hws2_1, hm1o⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state (ts := []) (α := BitVec 64) (fun _ => ())
            (ColBinSatNbInv hp h vs R wu1 fl wvec1 wstk1 ws1 ws2_1 ss scr) ?_ ?_
          · rintro _ nb1 m2 hm2
            rw [Blocks.get_here]
            have hU0 : ColBinSatUInv hp F_cur h vs R out_off cap lit cnt wu1 nb1 wvec1 wstk1 ws2_1
                (fl, ws1, ss, scr) m2 := ⟨hfl_len, hws1_len, hss_len, hfrel, hscr, hm2⟩
            have hscr_l := hscr.2.1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state (ts := []) (α := ColBinSatUSt) (fun _ => ())
                  (ColBinSatUInv hp F_cur h vs R out_off cap lit cnt wu1 nb1 wvec1 wstk1 ws2_1)
                  ?_ ?_
                · rintro _ ⟨flU, ws1U, ssU, scrU⟩ mU ⟨h1', h2', h3', h4', h5', h6'⟩
                  rw [Blocks.get_here, wp_jump]
                  exact hCont wu1 nb1 flU wvec1 wstk1 ws1U ws2_1 ssU scrU mU h1' h2' hws2_1 h3'
                    h4' hw1 h5' h6'
                · intro Ju hJu
                  refine collect_bin_cand_wp
                    (R_fv := Eq ((collectHdr h wu1 nb1).At hp) ⋆
                      array (t := i32) h.scratch_buf scr ⋆
                      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_vec wvec1 ⋆
                      array (t := i32) h.watch_stk wstk1 ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
                      array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 ws1 ⋆
                      array64 h.sim_sig ss ⋆ array (t := i32) h.work_stk2 ws2_1 ⋆ R)
                    (SInv := fun m' => ∃ st,
                      ColBinSatUInv hp F_cur h vs R out_off cap lit cnt wu1 nb1 wvec1 wstk1 ws2_1
                        st m')
                    hb hva_len hfl_len hfrel (by fperm [ColBinSatNbInv, ColHeap] hm2)
                    ⟨(fl, ws1, ss, scr), hU0⟩
                    (fun m' ⟨st, hst'⟩ => hJu st m' hst')
                    fun fl3 m3 JsP hfl3_l hfrel3 hm3 _hJp => ?_
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h2048 : 2048 ≤ h.scratch_cap.toNat := by assumption
                        have hidx_lt : hidx.toNat < scr.length := by
                          rw [hscr_l, hhidx]; exact col_bveHeapIdx_lt h2048
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hHPush _ _ _ X ?_)
                            dsimp only [elimHeapPushSpec, vals, Arg.val]
                            refine ⟨collectHdr h wu1 nb1, wvec1, wstk1, vs.q_stamp, ws1,
                              vs.score, ss, some ws2_1,
                              array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl3 ⋆
                              array (t := i32) h.arena vs.arena ⋆
                              array (t := i32) h.scratch_buf scr ⋆ R,
                              col_heap_push_arrs hb hwv1 hws1 hqs_len hws1_len hsc_len hss_len,
                              hws2_1, hlay1', by dsimp only [bveOccFrame]; fperm hm3,
                              fun hlen' ws1' ss' m4 hws1' hss' hbd hm4 => ?_⟩
                            have hbd' : hlen'.toNat ≤ h.cur_vars.toNat := by
                              apply hbd; rw [Common.bv32_setWidth64_toNat]
                              have hok0 := hscr.2.2.2.1 h2048
                              rwa [← hhidx, List.getElem?_eq_getElem hidx_lt,
                                Option.getD_some] at hok0
                            dsimp only [bveOccFrame] at hm4; clear hm2 hm3
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i m5 scr' hscr' _ hm5
                                refine ⟨(fl3, ws1', ss', scr'), hfl3_l, hws1', hss',
                                  hfrel3, ?_, by fperm [ColHeap] hm5⟩
                                rw [hscr', hhidx]
                                exact colScrOk_set_heap hscr h2048 hdisj
                                  (col_cur_vars_lt32 hb) hbd'
                    · ftactic =>
                        exact ⟨(fl3, ws1, ss, scr), hfl3_l, hws1_len, hss_len, hfrel3,
                          hscr, by fperm [ColHeap] hm3⟩
          · intro _ hJnb
            have hm1o_u := hm1o; unfold ColHeap at hm1o_u
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m2 hm2
                  refine hJnb (nb - 1#64) m2 ?_
                  rw [collectHdr_set_nb] at hm2; fperm [ColBinSatNbInv, ColHeap] hm2
              · ftactic => exact hJnb nb m1o hm1o
    · intro Jocc hJocc
      exact collect_bin_occ_wp (h_cur := collectHdr h wu1 nb)
        (R_occ := array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk wstk1 ⋆
          array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
          array (t := i32) h.scratch_buf scr ⋆ R)
        hcv hot hwv1 hws2_len
        (by fperm [ColHeap] hm1_u) fun ws2_1 m1o hws2_1 hm1o =>
          hJocc ws2_1 m1o ⟨hws2_1, by fperm [ColHeap] hm1o⟩

private noncomputable def collectTailTLoop (wstk_p endv pB qB : BitVec 64)
    (kAfter : Val i64 → Val i64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64, i64]]) (fun Js => .cons (fun p_1 =>
    .let_ ⟨.cmp .ult i64 .bool (by decide), (.var p_1.fst, .var endv, ())⟩ fun p_2 =>
    .jnz (.var p_2.fst)
      (.let_ ⟨.mul i64, (.var p_1.snd.fst, .imm 4, ())⟩ fun p =>
       .let_ ⟨.add i64, (.var wstk_p, .var p.fst, ())⟩ fun p =>
       .let_ ⟨.mul i64, (.var p_1.fst, .imm 4, ())⟩ fun p_3 =>
       .let_ ⟨.add i64, (.var wstk_p, .var p_3.fst, ())⟩ fun p_4 => .load i32 (.var p_4.fst)
       fun ld => .store (.var ld) (.var p.fst)
         (.let_ ⟨.add i64, (.var p_1.snd.fst, .imm 1, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var p_1.fst, .imm 1, ())⟩ fun p_5 =>
          .jump Js.fst (.var p_5.fst, .var p.fst, ())))
      (kAfter p_1.fst p_1.snd.fst)) .nil) fun Js => .jump Js.fst (.var pB, .var qB, ())

private noncomputable def collectTailZLoop
    (wstk_p endv qT : BitVec 64) (kDone : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64]]) (fun Js_1 => .cons (fun p =>
    .let_ ⟨.cmp .ult i64 .bool (by decide), (.var p.fst, .var endv, ())⟩ fun p_3 =>
    .jnz (.var p_3.fst)
      (.let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩ fun p_4 =>
       .let_ ⟨.add i64, (.var wstk_p, .var p_4.fst, ())⟩ fun p_5 =>
       .store (t := i32) (.imm 4294967295) (.var p_5.fst)
         (.let_ ⟨.add i64, (.var p.fst, .imm 1, ())⟩ fun p => .jump Js_1.fst (.var p.fst, ())))
      kDone) .nil) fun Js_1 => .jump Js_1.fst (.var qT, ())

private noncomputable def collectTailOccInner
    (hp occ_p : BitVec 64) (lit rem_cntB : BitVec 32) (Jo : Cont []) : Expr Val Cont [i32] :=
  .let_ ⟨.add i64, (.var hp, .imm 1136, ())⟩ fun p => .load i64 (.var p.fst) fun ld =>
  .let_ ⟨.cmp .eq i64 .bool (by decide), (.var ld, .imm 1, ())⟩ fun p => .jnz (.var p.fst)
    (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
     fun p => .let_ ⟨.add i64, (.var occ_p, .var p.fst, ())⟩ fun p_dst =>
     .group (sig := [[i32]]) (fun _ => .cons (fun pv =>
       .store (.var pv.fst) (.var p_dst.fst) (.jump Jo ())) .nil) fun Jt =>
     .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
     fun p => .let_ ⟨.add i64, (.var occ_p, .var p.fst, ())⟩ fun p => .load i32 (.var p.fst)
     fun ld => .let_ ⟨.cmp .ugt i32 .bool (by decide), (.var ld, .var rem_cntB, ())⟩ fun p =>
     .jnz (.var p.fst)
       (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p => .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩
        fun p => .let_ ⟨.add i64, (.var occ_p, .var p.fst, ())⟩ fun p => .load i32 (.var p.fst)
        fun ld => .let_ ⟨.sub i32, (.var ld, .var rem_cntB, ())⟩ fun p =>
        .jump Jt.fst (.var p.fst, ()))
       (.jump Jt.fst (.imm 0, ()))) (.jump Jo ())

private noncomputable def collectTailExpr (hp wvec_p wstk_p occ_p offv endv pB qB : BitVec 64)
    (lit cntB rem_cntB : BitVec 32) (failedB : Bool) : Expr Val Cont [i32] :=
  collectTailTLoop wstk_p endv pB qB fun _ qT =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
       .jnz (.var failedB) (.ret (.imm 4294967295, ())) (.ret (.var cntB, ()))) .nil) fun Js =>
    .let_ ⟨.cmp .ne i64 .bool (by decide), (.var qT, .var endv, ())⟩ fun p => .jnz (.var p.fst)
      (collectTailZLoop wstk_p endv qT
        (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p => .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_4 =>
         .let_ ⟨.shl i64, (.var p.fst, .var p_4.fst, ())⟩ fun p =>
         .let_ ⟨.add i64, (.var p.fst, .imm 1, ())⟩ fun p =>
         .let_ ⟨.mul i64, (.var p.fst, .imm 4, ())⟩ fun p =>
         .let_ ⟨.add i64, (.var wvec_p, .var p.fst, ())⟩ fun p =>
         .let_ ⟨.sub i64, (.var qT, .var offv, ())⟩ fun p_5 =>
         .let_ ⟨.trunc 64 32, (.var p_5.fst, ())⟩ fun p_6 => .store (.var p_6.fst) (.var p.fst)
           (.let_ ⟨.add i64, (.var hp, .imm 464, ())⟩ fun p => .load i64 (.var p.fst) fun ld =>
            .let_ ⟨.sub i64, (.var endv, .var qT, ())⟩ fun p =>
            .let_ ⟨.add i64, (.var ld, .var p.fst, ())⟩ fun p =>
            .let_ ⟨.add i64, (.var hp, .imm 464, ())⟩ fun p_7 => .store (.var p.fst) (.var p_7.fst)
              (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.fst ()) .nil) fun Jo =>
               collectTailOccInner hp occ_p lit rem_cntB Jo.fst))))
      (.jump Js.fst ())

private def ColTailTSt : Type := BitVec 64 × BitVec 64 × List (BitVec 32)
private def ColTailFSt : Type := BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
private def ColTailZSt : Type := BitVec 64 × List (BitVec 32)

private noncomputable def ColTailHeap (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64)
    (wvec wstk ws2 : List (BitVec 32)) (R_tl : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((collectHdr h wu nb).At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R_tl

private noncomputable def ColTailTInv (h : FullHdr)
    (R_ws : Mem 64 → Prop) (offv endv pB qB : BitVec 64)
    (wvecB wstkB : List (BitVec 32)) : ColTailTSt → Mem 64 → Prop :=
  fun (pT, qT, wsT) mT =>
    pB.toNat ≤ pT.toNat ∧ pT.toNat ≤ endv.toNat ∧
    qT.toNat = qB.toNat + (pT.toNat - pB.toNat) ∧ wsT.length = h.wcap.toNat ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvecB wsT ∧
    (∀ idx < qB.toNat, wsT[idx]? = wstkB[idx]?) ∧
    (∀ idx, pT.toNat ≤ idx → wsT[idx]? = wstkB[idx]?) ∧
    (∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wsT[idx]? = wstkB[idx]?) ∧
    (∀ k < pT.toNat - pB.toNat, wsT[qB.toNat + k]? = wstkB[pB.toNat + k]?) ∧
    (array (t := i32) h.watch_stk wsT ⋆ R_ws) mT

private noncomputable def ColTailFInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h : FullHdr) (ar : List (BitVec 32)) (R_tl : Mem 64 → Prop) (nbB : BitVec 64) :
    ColTailFSt → Mem 64 → Prop :=
  fun (wuF, wvecF, wsF, ws2F) mF =>
    wvecF.length = 4 * h.max_vars.toNat ∧ wsF.length = h.wcap.toNat ∧
    ws2F.length = 2 * h.max_vars.toNat ∧
    ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar wvecF wsF ∧
    ColTailHeap hp h wuF nbB wvecF wsF ws2F R_tl mF

private noncomputable def ColTailZInv (wstk_p : BitVec 64) (wcap : Nat)
    (R_ws : Mem 64 → Prop) (qT endv : BitVec 64)
    (wsT : List (BitVec 32)) : ColTailZSt → Mem 64 → Prop :=
  fun (z, wsZ) mZ =>
    qT.toNat ≤ z.toNat ∧ z.toNat ≤ endv.toNat ∧ wsZ.length = wcap ∧
    (∀ idx, idx < qT.toNat ∨ endv.toNat ≤ idx → wsZ[idx]? = wsT[idx]?) ∧
    (array (t := i32) wstk_p wsZ ⋆ R_ws) mZ

private noncomputable def ColTailOccInv (hp : BitVec 64) (h : FullHdr)
    (R_tl : Mem 64 → Prop) (wuF nbB : BitVec 64)
    (wvec1 wsZ : List (BitVec 32)) : List (BitVec 32) → Mem 64 → Prop :=
  fun ws2F mF => ws2F.length = 2 * h.max_vars.toNat ∧
    ColTailHeap hp h wuF nbB wvec1 wsZ ws2F R_tl mF

private theorem collect_tail_t_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {ar wvecB wstkB : List (BitVec 32)}
    {R_ws : Mem 64 → Prop} {offv szv endv pB qB : BitVec 64} {lit : BitVec 32} {mB : Mem 64}
    {kAfter : Val i64 → Val i64 → Expr Val Cont [i32]}
    (hb : DenseHdrBounds h) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hqB_lo : offv.toNat ≤ qB.toNat) (hqB_le : qB.toNat ≤ pB.toNat)
    (hpB_le : pB.toNat ≤ endv.toNat)
    (hwB : ColWatchInv F_cur h ar lit.toNat offv.toNat szv.toNat qB.toNat pB.toNat wvecB wstkB)
    (hm_ws : (array (t := i32) h.watch_stk wstkB ⋆ R_ws) mB)
    (hk : ∀ (pT qT : BitVec 64) (wsT : List (BitVec 32)) (mT : Mem 64),
      pT.toNat = endv.toNat → qT.toNat = qB.toNat + (endv.toNat - pB.toNat) →
      wsT.length = h.wcap.toNat →
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvecB wsT →
      ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
        h.arena_len.toNat ar wsT lit.toNat offv.toNat (qT.toNat - offv.toNat) →
      (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
        ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
          h.arena_len.toNat ar wsT l (watchOff wvecB l) (watchSize wvecB l)) →
      (array (t := i32) h.watch_stk wsT ⋆ R_ws) mT →
      wp Γ Q X (kAfter pT qT) mT) :
    wp Γ Q X (collectTailTLoop h.watch_stk endv pB qB kAfter) mB := by
  obtain ⟨_, hwsB, hlayB, hoffB, hszB, hothB, hprefB, hsufB⟩ := hwB
  have hwc := hb.wcap_lt; unfold dimacsBound at hwc
  have hwl := hb.wlen_le
  have hbd_lit := hlayB.bounds lit.toNat hlit
  rw [hoffB, hszB] at hbd_lit
  obtain ⟨hend_ws0, hws32⟩ := col_end_le_wstk hb hwsB hlayB hlit hoffB hszB hend_n
  have hend_wc : endv.toNat ≤ h.wcap.toNat := hwsB ▸ hend_ws0
  have hwcap32 : h.wcap.toNat < 2 ^ 32 := hwsB ▸ hws32
  unfold collectTailTLoop
  refine wp_while_state (ts := [i64, i64]) (α := ColTailTSt) (fun s => (s.1, s.2.1, ()))
    (fun s => endv.toNat - s.1.toNat)
    (ColTailTInv h R_ws offv endv pB qB wvecB wstkB) ?_ ?_
  · intro _ hT; rw [wp_jump]
    refine hT (pB, qB, wstkB) mB
      ⟨Nat.le_refl _, hpB_le, by rw [Nat.sub_self, Nat.add_zero], hwsB, hlayB,
       fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, hm_ws⟩
    intro _ hk; rw [Nat.sub_self] at hk; cases hk
  · rintro _ ⟨pT, qT, wsT⟩ mT
      ⟨hpT_lo, hpT_le, hqT_eq, hwsT, hlayT, hpreT, hsufT, houtT, hcpyT, hmT⟩ hT
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i m1 ws1T hws1T _ hm1T
          have hpT_lt : pT.toNat < endv.toNat := by assumption
          have hqT_le_pT : qT.toNat ≤ pT.toNat := by
            rw [hqT_eq]
            exact Nat.le_trans (Nat.add_le_add_right hqB_le _)
              (Nat.le_of_eq (Nat.add_sub_of_le hpT_lo))
          have hpT_wc : pT.toNat < h.wcap.toNat := Nat.lt_of_lt_of_le hpT_lt hend_wc
          have hpT_ws : pT.toNat < wsT.length := hwsT.symm ▸ hpT_wc
          have hqT_ws : qT.toNat < wsT.length := Nat.lt_of_le_of_lt hqT_le_pT hpT_ws
          have hp1_n : (pT + 1#64).toNat = pT.toNat + 1 := col_bv64_add1 hpT_wc hwcap32
          have hq1_n : (qT + 1#64).toNat = qT.toNat + 1 :=
            col_bv64_add1 (Nat.lt_of_le_of_lt hqT_le_pT hpT_wc) hwcap32
          have hoff_le_pT : offv.toNat ≤ pT.toNat :=
            Nat.le_trans hqB_lo (Nat.le_trans hqB_le hpT_lo)
          have hne_s : wsT[pT.toNat] ≠ 0xFFFFFFFF#32 := by
            have hns := hlayT.no_sentinel lit.toNat hlit (pT.toNat - offv.toNat)
              (by rw [hszB]; exact Nat.sub_lt_left_of_lt_add hoff_le_pT (hend_n ▸ hpT_lt))
            rw [hoffB, Nat.add_sub_of_le hoff_le_pT, List.getElem?_eq_getElem hpT_ws] at hns
            intro heq; exact hns (congrArg some heq)
          refine hT (pT + 1#64, qT + 1#64, ws1T) m1
            (by dsimp only; rw [hp1_n]
                exact KissatBvKit.nat_sub_lt_sub_of_lt (Nat.lt_succ_self _)
                  (Nat.succ_le_of_lt hpT_lt))
            ⟨by rw [hp1_n]; exact Nat.le_succ_of_le hpT_lo,
             by rw [hp1_n]; exact Nat.succ_le_of_lt hpT_lt,
             by rw [hq1_n, hp1_n, hqT_eq, Nat.succ_sub hpT_lo, Nat.add_assoc],
             by rw [hws1T, List.length_set]; exact hwsT,
             by rw [hws1T]; exact col_watchStackLayout_set_ne hlayT hne_s,
             fun idx hi => by
               rw [hws1T, List.getElem?_set_ne
                 (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (hqT_eq ▸ Nat.le_add_right _ _)))]
               exact hpreT idx hi,
             fun idx hi => by
               rw [hp1_n] at hi
               rw [hws1T, List.getElem?_set_ne
                 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hqT_le_pT (Nat.lt_of_succ_le hi)))]
               exact hsufT idx (Nat.le_of_succ_le hi),
             fun idx hi => by
               rw [hws1T, List.getElem?_set_ne
                 (col_ne_of_outside (Nat.le_trans hqB_lo (hqT_eq ▸ Nat.le_add_right _ _))
                   (Nat.lt_of_le_of_lt hqT_le_pT hpT_lt) hi)]
               exact houtT idx hi,
             fun k hk' => ?_, by fperm hm1T⟩
          rw [hp1_n, Nat.succ_sub hpT_lo] at hk'
          by_cases hke : k = pT.toNat - pB.toNat
          · subst hke
            rw [hws1T, ← hqT_eq, List.getElem?_set_self hqT_ws, ← List.getElem?_eq_getElem hpT_ws,
              hsufT pT.toNat (Nat.le_refl _), Nat.add_sub_of_le hpT_lo]
          · have hk_lt : k < pT.toNat - pB.toNat :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk') hke
            rw [hws1T, List.getElem?_set_ne (Nat.ne_of_gt (hqT_eq ▸ Nat.add_lt_add_left hk_lt _))]
            exact hcpyT k hk_lt
      · ftactic =>
          have hpT_eq : pT.toNat = endv.toNat :=
            Nat.le_antisymm hpT_le (Nat.not_lt.mp (by assumption))
          have hqT_end : qT.toNat = qB.toNat + (endv.toNat - pB.toNat) := hpT_eq ▸ hqT_eq
          have hsliceT : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
              h.arena_len.toNat ar wsT lit.toNat offv.toNat (qT.toNat - offv.toNat) := by
            have h1 := col_modeSliceOk_relocate (wstk' := wsT)
              (fun k hk' => hpreT (offv.toNat + k) (col_off_add_lt hqB_lo hk')) hprefB
            have h2 := col_modeSliceOk_relocate (wstk' := wsT) (p' := qB.toNat)
              (fun k hk' => hcpyT k (by rwa [hpT_eq, hend_n])) hsufB
            have hc := col_modeSliceOk_concat h1
              (by rw [Nat.add_sub_of_le hqB_lo]; exact h2)
            rwa [← hend_n, ← Nat.sub_add_comm hqB_lo, ← hqT_end] at hc
          have hothT : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
              ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
                h.arena_len.toNat ar wsT l (watchOff wvecB l) (watchSize wvecB l) :=
            fun l hl hll => col_modeSliceOk_relocate
              (fun k hk' => houtT _ (by
                rw [hend_n, ← hoffB, ← hszB]; exact col_lay_outside hlayB hl hlit hll hk'))
              (hothB l hl hll)
          exact hk pT qT wsT mT hpT_eq hqT_end hwsT hlayT hsliceT hothT hmT

private theorem collect_tail_z_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {wstk_p endv qT : BitVec 64} {wcap : Nat} {wsT : List (BitVec 32)}
    {R_ws : Mem 64 → Prop} {mT : Mem 64} {kDone : Expr Val Cont [i32]}
    (hwsT : wsT.length = wcap) (hwcap32 : wcap < 2 ^ 32)
    (hqT_le : qT.toNat ≤ endv.toNat) (hend_le : endv.toNat ≤ wcap)
    (hmT : (array (t := i32) wstk_p wsT ⋆ R_ws) mT)
    (hk : ∀ (wsZ : List (BitVec 32)) (mZ : Mem 64),
      wsZ.length = wcap →
      (∀ idx, idx < qT.toNat ∨ endv.toNat ≤ idx → wsZ[idx]? = wsT[idx]?) →
      (array (t := i32) wstk_p wsZ ⋆ R_ws) mZ →
      wp Γ Q X kDone mZ) :
    wp Γ Q X (collectTailZLoop wstk_p endv qT kDone) mT := by
  unfold collectTailZLoop
  refine wp_while_state1 (t := i64) (α := ColTailZSt) (fun s => s.1)
    (fun s => endv.toNat - s.1.toNat)
    (ColTailZInv wstk_p wcap R_ws qT endv wsT) ?_ ?_
  · intro _ hZ; rw [wp_jump]
    exact hZ (qT, wsT) mT ⟨Nat.le_refl _, hqT_le, hwsT, fun _ _ => rfl, hmT⟩
  · rintro _ ⟨z, wsZ⟩ mZ ⟨hz_lo, _hz_le, hwsZ, hpresZ, hmZ⟩ hZ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i m1 ws1Z hws1Z _ hm1Z
          have hz_lt : z.toNat < endv.toNat := by assumption
          have hz1_n : (z + 1#64).toNat = z.toNat + 1 :=
            col_bv64_add1 (Nat.lt_of_lt_of_le hz_lt hend_le) hwcap32
          refine hZ (z + 1#64, ws1Z) m1
            (by dsimp only; rw [hz1_n]
                exact KissatBvKit.nat_sub_lt_sub_of_lt (Nat.lt_succ_self _)
                  (Nat.succ_le_of_lt hz_lt))
            ⟨by rw [hz1_n]; exact Nat.le_succ_of_le hz_lo,
             by rw [hz1_n]; exact Nat.succ_le_of_lt hz_lt,
             by rw [hws1Z, List.length_set]; exact hwsZ,
             fun idx hi => by
               rw [hws1Z, List.getElem?_set_ne (col_ne_of_outside hz_lo hz_lt hi)]
               exact hpresZ idx hi,
             by fperm hm1Z⟩
      · ftactic => exact hk wsZ mZ hwsZ hpresZ hmZ

private theorem collect_tail_occ_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp occ_p : BitVec 64} {h_cur : FullHdr} {R_occ : Mem 64 → Prop}
    {lit rem_cntB : BitVec 32} {ws2B : List (BitVec 32)} {m2 : Mem 64} {Jo : Cont []}
    (hcv : h_cur.cur_vars.toNat ≤ h_cur.max_vars.toNat)
    (hlit : lit.toNat < 2 * h_cur.cur_vars.toNat) (hws2B : ws2B.length = 2 * h_cur.max_vars.toNat)
    (hm2 : (Eq (h_cur.At hp) ⋆ array (t := i32) occ_p ws2B ⋆ R_occ) m2)
    (hJo : ∀ ws2F mF, ws2F.length = 2 * h_cur.max_vars.toNat →
      (Eq (h_cur.At hp) ⋆ array (t := i32) occ_p ws2F ⋆ R_occ) mF → Jo () mF) :
    wp Γ Q X (collectTailOccInner hp occ_p lit rem_cntB Jo) m2 := by
  unfold collectTailOccInner
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := [i32]) (fun _ m' => m' = m2) ?_ ?_
        · rintro _ ⟨nv, ⟨⟩⟩ m' hm'; subst m'
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m3 ws2F hws2F _ hm3
              exact hJo ws2F m3 (by rw [hws2F, List.length_set]; exact hws2B) (by fperm hm3)
        · intro _ _hJt; sym => fsteps_nogrp <;> ftactic => exact rfl
    · ftactic => exact hJo ws2B m2 hws2B hm2

private theorem collect_tail_core_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp offv szv endv pB qB wuB nbB : BitVec 64}
    {F_cur : List (List Nat)} {h : FullHdr} {ar wvecB wstkB ws2B : List (BitVec 32)}
    {R_tl : Mem 64 → Prop} {lit cntB rem_cntB : BitVec 32} {failedB : Bool} {mB : Mem 64}
    (hb : DenseHdrBounds h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hqB_lo : offv.toNat ≤ qB.toNat) (hqB_le : qB.toNat ≤ pB.toNat)
    (hpB_le : pB.toNat ≤ endv.toNat)
    (hws2B : ws2B.length = 2 * h.max_vars.toNat)
    (hwB : ColWatchInv F_cur h ar lit.toNat offv.toNat szv.toNat qB.toNat pB.toNat wvecB wstkB)
    (hmB : ColTailHeap hp h wuB nbB wvecB wstkB ws2B R_tl mB)
    (hFin : ∀ (r : BitVec 32) (wuF : BitVec 64) (wvecF wsF ws2F : List (BitVec 32))
        (mF : Mem 64),
      (r = 0xFFFFFFFF#32 ∨ r = cntB) →
      wvecF.length = 4 * h.max_vars.toNat → wsF.length = h.wcap.toNat →
      ws2F.length = 2 * h.max_vars.toNat →
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar wvecF wsF →
      ColTailHeap hp h wuF nbB wvecF wsF ws2F R_tl mF → Q (r, ()) mF) :
    wp Γ Q X (collectTailExpr hp h.watch_vec h.watch_stk h.work_stk2 offv endv pB qB lit cntB
      rem_cntB failedB) mB := by
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwl := hb.wlen_le
  have hwvB := hwB.1; have hwsB := hwB.2.1; have hoffB := hwB.2.2.2.1; have hszB := hwB.2.2.2.2.1
  have hbd_lit := hwB.2.2.1.bounds lit.toNat hlit
  rw [hoffB, hszB] at hbd_lit
  obtain ⟨hend_ws0, hws32⟩ := col_end_le_wstk hb hwsB hwB.2.2.1 hlit hoffB hszB hend_n
  have hend_wc : endv.toNat ≤ h.wcap.toNat := hwsB ▸ hend_ws0
  have hwcap32 : h.wcap.toNat < 2 ^ 32 := hwsB ▸ hws32
  have h2l1_lt : 2 * lit.toNat + 1 < wvecB.length := (col_wvec_lit_bounds hb hlit hwvB).2
  unfold collectTailExpr
  unfold ColTailHeap at hmB
  have hmB_ws : (array (t := i32) h.watch_stk wstkB ⋆
      (Eq ((collectHdr h wuB nbB).At hp) ⋆ array (t := i32) h.watch_vec wvecB ⋆
        array (t := i32) h.work_stk2 ws2B ⋆ R_tl)) mB := by fperm hmB
  refine collect_tail_t_loop_wp hb hlit hend_n hqB_lo hqB_le hpB_le hwB hmB_ws
    fun _pT qT wsT mT _hpT_eq hqT_eq hwsT hlayT hsliceT hothT hmT_ws => ?_
  clear hmB hmB_ws
  have hqT_lo : offv.toNat ≤ qT.toNat := Nat.le_trans hqB_lo (hqT_eq ▸ Nat.le_add_right _ _)
  have hqT_le : qT.toNat ≤ endv.toNat := by
    rw [hqT_eq]
    exact Nat.le_trans (Nat.add_le_add_right hqB_le _) (Nat.le_of_eq (Nat.add_sub_of_le hpB_le))
  refine wp_join_state (ts := []) (α := ColTailFSt) (fun _ => ())
    (ColTailFInv hp F_cur h ar R_tl nbB) ?_ ?_
  · rintro _ ⟨wuF, wvecF, wsF, ws2F⟩ mF ⟨hwvF, hwsF, hws2F, hmwF, hmF⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFin 0xFFFFFFFF#32 wuF wvecF wsF ws2F mF (Or.inl rfl) hwvF hwsF hws2F hmwF hmF
      · ftactic =>
          exact hFin cntB wuF wvecF wsF ws2F mF (Or.inr rfl) hwvF hwsF hws2F hmwF hmF
  · intro _ hJf
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine collect_tail_z_loop_wp hwsT hwcap32 hqT_le hend_wc hmT_ws
            fun wsZ mZ hwsZ hpresZ hmZ_ws => ?_
          clear hmT_ws
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ wvec1 hwvec1 _ _ m2 hm2
              have hnsz_le : qT.toNat - offv.toNat ≤ szv.toNat :=
                Nat.sub_le_of_le_add (by rw [Nat.add_comm, ← hend_n]; exact hqT_le)
              have hnsz32 : qT.toNat - offv.toNat < 2 ^ 32 :=
                Nat.lt_of_le_of_lt (Nat.le_trans hnsz_le
                  (Nat.le_trans (Nat.le_add_left _ offv.toNat) (hend_n ▸ hend_wc))) hwcap32
              have hsub_n : (qT - offv).toNat = qT.toNat - offv.toNat :=
                Common.bv64_sub_toNat hqT_lo
              have hnsz_eq : (qT - offv).setWidth 32 = BitVec.ofNat 32 (qT.toNat - offv.toNat) :=
                hsub_n ▸ Common.bv64_trunc32_eq_ofNat (hsub_n.symm ▸ hnsz32)
              have hmwZ : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
                  h.wlen.toNat h.dense_mode ar wvec1 wsZ := by
                rw [hwvec1, hnsz_eq]
                exact col_modeWatchesInv_shrink_slice hlayT hothT hlit h2l1_lt
                  (hszB.symm ▸ hnsz_le) hnsz32
                  (fun idx hi => hpresZ idx
                    (by rwa [hoffB, hszB, Nat.add_sub_of_le hqT_lo, ← hend_n] at hi))
                  (hoffB.symm ▸ hsliceT)
              rw [collectHdr_set_wu] at hm2
              refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                (ColTailOccInv hp h R_tl (wuB + (endv - qT)) nbB wvec1 wsZ) ?_ ?_
              · rintro _ ws2F mF ⟨hws2F, hmF⟩
                rw [Blocks.get_here, wp_jump]
                exact hJf (wuB + (endv - qT), wvec1, wsZ, ws2F) mF
                  ⟨by rw [hwvec1, List.length_set]; exact hwvB, hwsZ, hws2F, hmwZ, hmF⟩
              · intro Jo hJo
                have hm2_occ : (Eq ((collectHdr h (wuB + (endv - qT)) nbB).At hp) ⋆
                    array (t := i32) h.work_stk2 ws2B ⋆
                    (array (t := i32) h.watch_vec wvec1 ⋆
                      array (t := i32) h.watch_stk wsZ ⋆ R_tl)) m2 := by fperm hm2
                exact collect_tail_occ_wp
                  (h_cur := collectHdr h (wuB + (endv - qT)) nbB) hcv hlit hws2B hm2_occ
                  fun ws2F mF hws2F hmF_occ =>
                    hJo ws2F mF ⟨hws2F, by unfold ColTailHeap; fperm hmF_occ⟩
      · ftactic =>
          have hqT_eq' : qT.toNat = endv.toNat := congrArg BitVec.toNat (by assumption)
          have hmwT : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
              h.wlen.toNat h.dense_mode ar wvecB wsT := by
            refine col_modeWatchesInv_of_slices hlayT fun l hl => ?_
            by_cases hll : l = lit.toNat
            · subst hll; rw [hoffB, hszB]
              simpa only [hqT_eq', hend_n, Nat.add_sub_cancel_left] using hsliceT
            · exact hothT l hl hll
          exact hJf (wuB, wvecB, wsT, ws2B) mT
            ⟨hwvB, hwsT, hws2B, hmwT, by unfold ColTailHeap; fperm hmT_ws⟩

/-! ## 4. Main WP Proof for `kissat_bve_collect_occurrences` -/

private c0_subexpr_slice! collectEntrySlice from kissat_bve_collect_occurrences_body at
  []
  cut [kLoop at [to_group, body 0, to_group]]

private c0_subexpr! collectMainIterSub from kissat_bve_collect_occurrences_body at
  [to_group, body 0, to_group, entry, body 0]

private c0_subexpr_slice! collectMainIterSlice from collectMainIterSub at
  []
  cut [kBin at [to_jnz, jnzT, to_jnz, jnzT], kLarge at [to_jnz, jnzT, to_jnz, jnzF]]

private c0_subexpr! collectMainBinSub from collectMainIterSub at
  [to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr_slice! collectMainBinSlice from collectMainBinSub at
  []
  cut [kSat at [to_jnz, jnzT, to_call]]

private c0_subexpr! collectMainLargeSub from collectMainIterSub at
  [to_jnz, jnzT, to_jnz, jnzF]

private theorem collectMainIterSub_def (hp out_ptr wvec_p wstk_p ar_p vals_p fl_p scr_p occ_p cv
    endv p q : BitVec 64) (lit cap bv hidx cnt rem : BitVec 32)
    (JB : Tup Cont [[i64, i64, i32, i32, .bool]]) (JL : Tup Cont [[i64, i64, i32, i32]]) :
    collectMainIterSub hp lit out_ptr cap wvec_p wstk_p ar_p vals_p fl_p scr_p occ_p cv bv hidx
      endv JB JL p q cnt rem =
    collectMainIterSlice wstk_p endv JB p q cnt rem
      (fun w0 p1 => collectMainBinSub hp lit out_ptr cap wvec_p wstk_p vals_p fl_p scr_p occ_p cv
        bv hidx JB JL q cnt rem w0 p1)
      (fun w0 p1 => collectMainLargeSub out_ptr cap wstk_p ar_p endv JB JL q cnt rem w0 p1) := rfl

private theorem collectMainBinSub_def (hp out_ptr wvec_p wstk_p vals_p fl_p scr_p occ_p cv q
    p1 : BitVec 64) (lit cap bv hidx cnt rem w0 : BitVec 32)
    (JB : Tup Cont [[i64, i64, i32, i32, .bool]]) (JL : Tup Cont [[i64, i64, i32, i32]]) :
    collectMainBinSub hp lit out_ptr cap wvec_p wstk_p vals_p fl_p scr_p occ_p cv bv hidx JB JL q
      cnt rem w0 p1 =
    collectMainBinSlice out_ptr cap wvec_p wstk_p vals_p JB JL q cnt rem w0 p1
      (fun ot old_ot => collectBinSatExpr hp wvec_p fl_p vals_p scr_p occ_p cv p1 q lit ot bv
        hidx cnt rem old_ot JL.fst) := rfl

private def ColLpSt : Type :=
  BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private def ColBrkSt : Type :=
  BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 × Bool × BitVec 64 ×
    BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def ColCoreInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (out_off : Nat) (cap lit : BitVec 32)
    (offv szv endv : BitVec 64) (p q : BitVec 64) (cnt : BitVec 32) (wu nb : BitVec 64)
    (fl wvec wstk ws1 ws2 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) (mC : Mem 64) : Prop :=
  offv.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ endv.toNat ∧
  fl.length = h.max_vars.toNat ∧ ws1.length = 2 * h.max_vars.toNat ∧
  ws2.length = 2 * h.max_vars.toNat ∧
  ss.length = h.max_vars.toNat ∧ BveFlagsRel vs.values vs.flags fl ∧
  ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat p.toNat wvec wstk ∧
  ColScrOk F_cur h vs lit.toNat out_off cap.toNat cnt.toNat scr ∧
  ColHeap hp h vs R wu nb fl wvec wstk ws1 ws2 ss scr mC

private noncomputable def ColLpInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (out_off : Nat) (cap lit : BitVec 32)
    (offv szv endv : BitVec 64) : ColLpSt → Mem 64 → Prop :=
  fun (p, q, cnt, _rem, wu, nb, fl, wvec, wstk, ws1, ws2, ss, scr) mC =>
    ColCoreInv hp F_cur h vs R out_off cap lit offv szv endv p q cnt wu nb fl wvec wstk ws1 ws2
      ss scr mC

private noncomputable def ColBrkPost (hp : BitVec 64) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (out_off : Nat) (cap lit : BitVec 32)
    (offv szv endv : BitVec 64) : ColBrkSt → Mem 64 → Prop :=
  fun (p, q, cnt, _rem, _failed, wu, nb, fl, wvec, wstk, ws1, ws2, ss, scr) mC =>
    ColCoreInv hp F_cur h vs R out_off cap lit offv szv endv p q cnt wu nb fl wvec wstk ws1 ws2
      ss scr mC

private theorem collect_entry_slice_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {lit : BitVec 32} {h : FullHdr} {wvec : List (BitVec 32)}
    {R_ent : Mem 64 → Prop} {m : Mem 64}
    {kLoop : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 →
      BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (h2lit_lt : 2 * lit.toNat < wvec.length) (h2lit1_lt : 2 * lit.toNat + 1 < wvec.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆ R_ent) m)
    (hk : ∀ hidx : BitVec 32, hidx.toNat = bveHeapIdx h →
      wp Γ Q X (kLoop h.watch_vec h.watch_stk h.arena h.values h.flags h.scratch_buf
        h.work_stk2 h.cur_vars (lit >>> (1 : BitVec 32)) hidx
        (BitVec.setWidth 64 (wvec[2 * lit.toNat]'h2lit_lt))
        (BitVec.setWidth 64 (wvec[2 * lit.toNat]'h2lit_lt) +
          BitVec.setWidth 64 (wvec[2 * lit.toNat + 1]'h2lit1_lt))) m) :
    wp Γ Q X (collectEntrySlice hp lit kLoop) m := by
  have h2_lt : 2 * lit.toNat + 1 < 2 ^ 33 := col_bv32_two_mul_add1_lt33 lit
  unfold collectEntrySlice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun s => s)
        (fun hidx m' => hidx.toNat = bveHeapIdx h ∧ m = m') ?_ ?_
      · rintro _ hidx _ ⟨hhidx, rfl⟩
        rw [Blocks.get_here]; dsimp only
        sym => fsteps_nogrp; ftactic => exact hk hidx hhidx
      · intro _ _hJh
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hge : 16384 ≤ h.scratch_cap.toNat := by assumption
              exact ⟨by unfold bveHeapIdx; simp [hge], rfl⟩
          · ftactic =>
              have hlt : ¬(16384 ≤ h.scratch_cap.toNat) := by assumption
              exact ⟨by unfold bveHeapIdx; simp [hlt], rfl⟩

private theorem collect_main_bin_core_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {offv szv endv p q : BitVec 64}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R_bin : Mem 64 → Prop}
    {out_off : Nat} {cap lit cnt rem : BitVec 32}
    {wvec wstk scr : List (BitVec 32)} {mC : Mem 64}
    {JB : Cont [i64, i64, i32, i32, .bool]} {JL : Cont [i64, i64, i32, i32]}
    {kSat : BitVec 32 → BitVec 32 → Expr Val Cont [i32]}
    (hb : DenseHdrBounds h) (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hcap_bd : out_off + cap.toNat ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hval_lit : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hva_len : vs.values.length = 2 * h.max_vars.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hp_lt : p.toNat < endv.toNat) {hp_ws0 : p.toNat < wstk.length}
    (hbin_raw : (wstk[p.toNat]'hp_ws0 &&& 2147483648#32) ≠ 0#32)
    (hq_lo : offv.toNat ≤ q.toNat) (hq_le : q.toNat ≤ p.toNat)
    (hwC : ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat p.toNat wvec wstk)
    (hscrC : ColScrOk F_cur h vs lit.toNat out_off cap.toNat cnt.toNat scr)
    (hm_bin : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.scratch_buf scr ⋆ R_bin) mC)
    (hSat : (p + 1#64).toNat = p.toNat + 1 →
      (wstk[p.toNat]'hp_ws0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat →
      (wstk[p.toNat]'hp_ws0 &&& 0x7FFFFFFF#32).toNat ≠ lit.toNat →
      ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat h.arena_len.toNat
        vs.arena wstk lit.toNat (p.toNat + 1) (offv.toNat + szv.toNat - (p.toNat + 1)) →
      ∀ old_ot, wp Γ Q X (kSat (wstk[p.toNat]'hp_ws0 &&& 0x7FFFFFFF#32) old_ot) mC)
    (hFail : ∀ (ws1_b : List (BitVec 32)) (m1 : Mem 64),
      (q + 1#64).toNat = q.toNat + 1 → (p + 1#64).toNat = p.toNat + 1 →
      ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat (q + 1#64).toNat
        (p + 1#64).toNat wvec ws1_b →
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk ws1_b ⋆ array (t := i32) h.scratch_buf scr ⋆ R_bin) m1 →
      JB (p + 1#64, q + 1#64, cnt, rem, true, ()) m1)
    (hPush : ∀ (ws1_b scr2 : List (BitVec 32)) (m2 : Mem 64),
      (q + 1#64).toNat = q.toNat + 1 → (p + 1#64).toNat = p.toNat + 1 →
      ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat (q + 1#64).toNat
        (p + 1#64).toNat wvec ws1_b →
      ColScrOk F_cur h vs lit.toNat out_off cap.toNat (cnt + 1#32).toNat scr2 →
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk ws1_b ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R_bin) m2 →
      JL (p + 1#64, q + 1#64, cnt + 1#32, rem, ()) m2) :
    wp Γ Q X (collectMainBinSlice (h.scratch_buf + BitVec.ofNat 64 (4 * out_off)) cap
      h.watch_vec h.watch_stk h.values (JB, ()) (JL, ()) q cnt rem
      (wstk[p.toNat]'hp_ws0) (p + 1#64) kSat) mC := by
  unfold collectMainBinSlice
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; have hsc_lt' := hsc_lt
  unfold dimacsBound at hmx hwc hsc_lt'
  have hcv := hb.cur_vars_le; have hwl := hb.wlen_le
  have hwvC := hwC.1; have hwsC := hwC.2.1; have hscr_lC := hscrC.2.1; have hcnt_le := hscrC.1
  have hp_lt_sum : p.toNat < offv.toNat + szv.toNat := hend_n ▸ hp_lt
  obtain ⟨hend_ws, hws32⟩ := col_end_le_wstk hb hwsC hwC.2.2.1 hlit hwC.2.2.2.1 hwC.2.2.2.2.1 hend_n
  have hp_ws : p.toNat < wstk.length := hp_ws0
  have hq_ws : q.toNat < wstk.length := Nat.lt_of_le_of_lt hq_le hp_ws
  have hp1_n : (p + 1#64).toNat = p.toNat + 1 := col_bv64_add1 hp_ws hws32
  have hq1_n : (q + 1#64).toNat = q.toNat + 1 := col_bv64_add1 hq_ws hws32
  have hbin0 : (wstk[p.toNat] &&& 0x80000000#32) ≠ 0#32 := hbin_raw
  obtain ⟨hne0, hot_lt, hent0, hsuf1⟩ :=
    (col_modeSliceOk_step hwC.2.2.2.2.2.2.2 (Nat.sub_pos_of_lt hp_lt_sum)
      (List.getElem?_eq_getElem hp_ws)).1 hbin0
  have hot_va : (wstk[p.toNat] &&& 0x7FFFFFFF#32).toNat < vs.values.length :=
    hva_len ▸ Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hcv)
  have hsuf1' : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
      h.arena_len.toNat vs.arena wstk lit.toNat (p.toNat + 1)
      (offv.toNat + szv.toNat - (p.toNat + 1)) := by
    rwa [Nat.sub_sub] at hsuf1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hot_mod := elim_bv32_and_litMask_toNat (wstk[p.toNat]'hp_ws)
        have hot_va_mod : wstk[p.toNat].toNat % 2 ^ 31 < vs.values.length := hot_mod ▸ hot_va
        have hgt0 : (0#32 : BitVec 32).slt
            ((vs.values[wstk[p.toNat].toNat % 2 ^ 31]'hot_va_mod).signExtend 32) =
            true := by assumption
        have hot_ne : (wstk[p.toNat] &&& 0x7FFFFFFF#32).toNat ≠ lit.toNat := by
          intro heq; have hv0 := hval_lit
          rw [← heq, hot_mod, List.getElem?_eq_getElem hot_va_mod, Option.getD_some] at hv0
          rw [hv0] at hgt0; exact absurd hgt0 (by decide)
        exact hSat hp1_n hot_lt hot_ne hsuf1' _
    · ftactic =>
        rename_i m1 ws1_b hws1_b _ hm1_b
        have hw1 := colWatchInv_keep_bin hwC hlit hq_lo hq_le hp_lt_sum hq_ws
          hbin0 hne0 hot_lt hent0 hsuf1'
        exact hFail ws1_b m1 hq1_n hp1_n (by rw [hq1_n, hp1_n, hws1_b]; exact hw1) (by fperm hm1_b)
    · ftactic =>
        rename_i ws1_b hws1_b _ _ m2 scr2 hscr2 _ hm2
        have hcnt_lt : cnt.toNat < cap.toNat := Nat.lt_of_not_le (by assumption)
        have hcnt1_n : (cnt + 1#32).toNat = cnt.toNat + 1 := col_bv32_inc_of_lt hcnt_lt
        have hw1 := colWatchInv_keep_bin hwC hlit hq_lo hq_le hp_lt_sum hq_ws
          hbin0 hne0 hot_lt hent0 hsuf1'
        have hval : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
            lit.toNat wstk[p.toNat] := col_bveEntryOk_bin hbin0 hot_lt hent0
        exact hPush ws1_b scr2 m2 hq1_n hp1_n (by rw [hq1_n, hp1_n, hws1_b]; exact hw1)
          (by rw [hcnt1_n, hscr2]; exact colScrOk_set_out hscrC hcap_bd hdisj hcnt_lt hval)
          (by fperm hm2)

private theorem collect_main_large_core_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {offv szv endv p q : BitVec 64}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R_lg : Mem 64 → Prop}
    {out_off : Nat} {cap lit cnt rem : BitVec 32}
    {wvec wstk scr : List (BitVec 32)} {mC : Mem 64}
    {JB : Cont [i64, i64, i32, i32, .bool]} {JL : Cont [i64, i64, i32, i32]}
    (hb : DenseHdrBounds h) (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hcap_bd : out_off + cap.toNat ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hp_lt : p.toNat < endv.toNat) {hp_ws0 : p.toNat < wstk.length}
    (hnb_raw : (wstk[p.toNat]'hp_ws0 &&& 2147483648#32) = 0#32)
    (hq_lo : offv.toNat ≤ q.toNat) (hq_le : q.toNat ≤ p.toNat)
    (hwC : ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat p.toNat wvec wstk)
    (hscrC : ColScrOk F_cur h vs lit.toNat out_off cap.toNat cnt.toNat scr)
    (hm_lg : (array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.scratch_buf scr ⋆ R_lg) mC)
    (hSkip : (p + 1#64 + 1#64).toNat = p.toNat + 2 → p.toNat + 2 ≤ endv.toNat →
      ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat q.toNat
        (p + 1#64 + 1#64).toNat wvec wstk →
      JL (p + 1#64 + 1#64, q, cnt, rem + 1#32, ()) mC)
    (hFail : ∀ (ws2_l : List (BitVec 32)) (m2 : Mem 64),
      (q + 2#64).toNat = q.toNat + 2 → (p + 1#64 + 1#64).toNat = p.toNat + 2 →
      p.toNat + 2 ≤ endv.toNat →
      ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat (q + 2#64).toNat
        (p + 1#64 + 1#64).toNat wvec ws2_l →
      (array (t := i32) h.watch_stk ws2_l ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.scratch_buf scr ⋆ R_lg) m2 →
      JB (p + 1#64 + 1#64, q + 2#64, cnt, rem, true, ()) m2)
    (hPush : ∀ (ws2_l scr3 : List (BitVec 32)) (m3 : Mem 64),
      (q + 2#64).toNat = q.toNat + 2 → (p + 1#64 + 1#64).toNat = p.toNat + 2 →
      p.toNat + 2 ≤ endv.toNat →
      ColWatchInv F_cur h vs.arena lit.toNat offv.toNat szv.toNat (q + 2#64).toNat
        (p + 1#64 + 1#64).toNat wvec ws2_l →
      ColScrOk F_cur h vs lit.toNat out_off cap.toNat (cnt + 1#32).toNat scr3 →
      (array (t := i32) h.watch_stk ws2_l ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.scratch_buf scr3 ⋆ R_lg) m3 →
      JL (p + 1#64 + 1#64, q + 2#64, cnt + 1#32, rem, ()) m3) :
    wp Γ Q X (collectMainLargeSub (h.scratch_buf + BitVec.ofNat 64 (4 * out_off)) cap
      h.watch_stk h.arena endv (JB, ()) (JL, ()) q cnt rem
      (wstk[p.toNat]'hp_ws0) (p + 1#64)) mC := by
  unfold collectMainLargeSub
  have hac := hb.arena_cap_lt; have hwc := hb.wcap_lt; have hsc_lt' := hsc_lt
  unfold dimacsBound at hac hwc hsc_lt'
  have hal := hb.arena_len_le; have hwl := hb.wlen_le
  have hwsC := hwC.2.1; have hscr_lC := hscrC.2.1; have hcnt_le := hscrC.1
  have hp_lt_sum : p.toNat < offv.toNat + szv.toNat := hend_n ▸ hp_lt
  obtain ⟨hend_ws, hws32⟩ := col_end_le_wstk hb hwsC hwC.2.2.1 hlit hwC.2.2.2.1 hwC.2.2.2.2.1 hend_n
  have hp_ws : p.toNat < wstk.length := hp_ws0
  have hnb0 : (wstk[p.toNat] &&& 0x80000000#32) = 0#32 := hnb_raw
  have hp1_n : (p + 1#64).toNat = p.toNat + 1 := col_bv64_add1 hp_ws hws32
  obtain ⟨hp2_rem, cr, hp1, hsz3, hcr_lt, href, hsuf2⟩ :=
    (col_modeSliceOk_step hwC.2.2.2.2.2.2.2 (Nat.sub_pos_of_lt hp_lt_sum)
      (List.getElem?_eq_getElem hp_ws)).2 hnb0
  have hp2_sum : p.toNat + 2 ≤ offv.toNat + szv.toNat :=
    Nat.add_sub_of_le (Nat.le_of_lt hp_lt_sum) ▸ Nat.add_le_add_left hp2_rem p.toNat
  have hp2_le : p.toNat + 2 ≤ endv.toNat := hend_n.symm ▸ hp2_sum
  have hp1_ws : p.toNat + 1 < wstk.length := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hp2_le) hend_ws
  have hq1_ws : q.toNat + 1 < wstk.length := Nat.lt_of_le_of_lt (Nat.succ_le_succ hq_le) hp1_ws
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcr_eq : wstk[p.toNat + 1] = cr := by
          rw [List.getElem?_eq_getElem hp1_ws] at hp1; exact Option.some.inj hp1
        have hcr3_ar : cr.toNat + 3 ≤ vs.arena.length :=
          har_len ▸ Nat.le_trans (ha.refs_wf cr.toNat href).1 hal
        have hcr2_ar : cr.toNat + 2 < vs.arena.length := Nat.lt_of_succ_le hcr3_ar
        have hcr_ar : cr.toNat < vs.arena.length :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hcr2_ar
        have hcr_ar' : wstk[p.toNat + 1].toNat < vs.arena.length := hcr_eq.symm ▸ hcr_ar
        have hcr2_ar' : wstk[p.toNat + 1].toNat + 2 < vs.arena.length := hcr_eq.symm ▸ hcr2_ar
        have hp2_n : (p + 1#64 + 1#64).toNat = p.toNat + 2 := (col_bv64_add2 hp1_ws hws32).2
        have hq2_n : (q + 2#64).toNat = q.toNat + 2 := (col_bv64_add2 hq1_ws hws32).1
        have hsuf2' : ColModeSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur
            h.cur_vars.toNat h.arena_len.toNat vs.arena wstk lit.toNat
            (p.toNat + 2) (offv.toNat + szv.toNat - (p.toNat + 2)) := by
          rwa [Nat.sub_sub] at hsuf2
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hSkip hp2_n hp2_le ⟨hwC.1, hwC.2.1, hwC.2.2.1, hwC.2.2.2.1, hwC.2.2.2.2.1,
                hwC.2.2.2.2.2.1, hwC.2.2.2.2.2.2.1, by rw [hp2_n]; exact hsuf2'⟩
          · ftactic =>
              rename_i ws1_l hws1_l _ _ m2 ws2_l hws2_l _ hm2
              have hw2 := colWatchInv_keep_large hwC hlit hq_lo hq_le hp2_sum hq1_ws
                hnb0 hsz3 hcr_lt href hsuf2'
              exact hFail ws2_l m2 hq2_n hp2_n hp2_le
                (by rw [hq2_n, hp2_n, hws2_l, hws1_l, hcr_eq]; exact hw2) (by fperm hm2)
          · ftactic =>
              rename_i ws1_l hws1_l _ _ m2 ws2_l hws2_l _ hm2 _
              have hw2 := colWatchInv_keep_large hwC hlit hq_lo hq_le hp2_sum hq1_ws
                hnb0 hsz3 hcr_lt href hsuf2'
              exact hFail ws2_l m2 hq2_n hp2_n hp2_le
                (by rw [hq2_n, hp2_n, hws2_l, hws1_l, hcr_eq]; exact hw2) (by fperm hm2)
          · ftactic =>
              rename_i ws1_l hws1_l _ _ _ ws2_l hws2_l _ _ _ m3 scr3 hscr3 _ hm3
              have hcnt_lt : cnt.toNat < cap.toNat := Nat.lt_of_not_le (by assumption)
              have hcnt1_n : (cnt + 1#32).toNat = cnt.toNat + 1 := col_bv32_inc_of_lt hcnt_lt
              have hw2 := colWatchInv_keep_large hwC hlit hq_lo hq_le hp2_sum hq1_ws
                hnb0 hsz3 hcr_lt href hsuf2'
              have hgarb_f : arenaClauseGarb vs.arena cr.toNat = false := by
                unfold arenaClauseGarb arenaHdr
                rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
                have hm0' : (vs.arena[wstk[p.toNat + 1].toNat] &&&
                  (524288#32 ||| 4194304#32)) = 0#32 := by assumption
                have h0 := Lib.KissatBvKit.bv32_garb_zero_of_and_480000
                  (by simpa [hcr_eq] using hm0')
                rw [h0]; decide
              exact hPush ws2_l scr3 m3 hq2_n hp2_n hp2_le
                (by rw [hq2_n, hp2_n, hws2_l, hws1_l, hcr_eq]; exact hw2)
                (by rw [hcnt1_n, hscr3, hcr_eq]
                    exact colScrOk_set_out hscrC hcap_bd hdisj hcnt_lt
                      (col_bveEntryOk_large hcr_lt href hgarb_f))
                (by fperm hm3)

private theorem collect_main_iter_slice_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {wstk_p endv p q : BitVec 64} {cnt rem : BitVec 32}
    {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop} {mC : Mem 64}
    {JB : Cont [i64, i64, i32, i32, .bool]}
    {kBin kLarge : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hend_ws : endv.toNat ≤ wstk.length)
    (hmC : (array (t := i32) wstk_p wstk ⋆ R_ws) mC)
    (hEnd : ¬p.toNat < endv.toNat → JB (p, q, cnt, rem, false, ()) mC)
    (hBin : ∀ (_hp_lt : p.toNat < endv.toNat) (hp_ws : p.toNat < wstk.length),
      (wstk[p.toNat]'hp_ws &&& 2147483648#32) ≠ 0#32 →
      wp Γ Q X (kBin (wstk[p.toNat]'hp_ws) (p + 1#64)) mC)
    (hLarge : ∀ (_hp_lt : p.toNat < endv.toNat) (hp_ws : p.toNat < wstk.length),
      (wstk[p.toNat]'hp_ws &&& 2147483648#32) = 0#32 →
      wp Γ Q X (kLarge (wstk[p.toNat]'hp_ws) (p + 1#64)) mC) :
    wp Γ Q X (collectMainIterSlice wstk_p endv (JB, ()) p q cnt rem kBin kLarge) mC := by
  unfold collectMainIterSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hp_lt : p.toNat < endv.toNat := by assumption
        exact hBin hp_lt (Nat.lt_of_lt_of_le hp_lt hend_ws) (by assumption)
    · ftactic =>
        have hp_lt : p.toNat < endv.toNat := by assumption
        exact hLarge hp_lt (Nat.lt_of_lt_of_le hp_lt hend_ws) (by assumption)
    · ftactic => assumption

private theorem collect_main_bin_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRemBin : Γ.Has "kissat_remove_binary_watch" Spec.Watch.removeBinaryWatchSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    {hp offv szv endv p q wu nb : BitVec 64}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {out_off : Nat} {cap lit hidx cnt rem : BitVec 32}
    {fl wvec wstk ws1 ws2 : List (BitVec 32)} {ss : List (BitVec 64)}
    {scr : List (BitVec 32)} {mC : Mem 64}
    {JB : Cont [i64, i64, i32, i32, .bool]} {JL : Cont [i64, i64, i32, i32]}
    (hb : DenseHdrBounds h) (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hcap_bd : out_off + cap.toNat ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hval_lit : vs.values[lit.toNat]?.getD 0#8 = 0#8) (hhidx : hidx.toNat = bveHeapIdx h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hva_len : vs.values.length = 2 * h.max_vars.toNat)
    (hqs_len : vs.q_stamp.length = h.max_vars.toNat) (hsc_len : vs.score.length = h.max_vars.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hp_lt : p.toNat < endv.toNat) {hp_ws0 : p.toNat < wstk.length}
    (hbin_raw : (wstk[p.toNat]'hp_ws0 &&& 2147483648#32) ≠ 0#32)
    (hinvC : ColCoreInv hp F_cur h vs R out_off cap lit offv szv endv p q cnt wu nb fl wvec wstk
      ws1 ws2 ss scr mC)
    (hB : ∀ s mB, ColBrkPost hp F_cur h vs R out_off cap lit offv szv endv s mB →
      JB (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()) mB)
    (hL : ∀ s m', endv.toNat - s.1.toNat < endv.toNat - p.toNat →
      ColLpInv hp F_cur h vs R out_off cap lit offv szv endv s m' →
      JL (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m') :
    wp Γ Q X (collectMainBinSub hp lit (h.scratch_buf + BitVec.ofNat 64 (4 * out_off)) cap
      h.watch_vec h.watch_stk h.values h.flags h.scratch_buf h.work_stk2 h.cur_vars
      (lit >>> (1 : BitVec 32)) hidx (JB, ()) (JL, ()) q cnt rem
      (wstk[p.toNat]'hp_ws0) (p + 1#64)) mC := by
  rcases hinvC with ⟨hq_lo, hq_le, _, hflC, hws1C, hws2C, hssC, hfrelC, hwC, hscrC, hmC⟩
  have hp1_le : p.toNat + 1 ≤ endv.toNat := Nat.succ_le_of_lt hp_lt
  rw [collectMainBinSub_def]
  exact collect_main_bin_core_wp
    (R_bin := array (t := i32) h.arena vs.arena ⋆ Eq ((collectHdr h wu nb).At hp) ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
      array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
      array (t := i32) h.work_stk2 ws2 ⋆ R)
    hb hsc_lt hcap_bd hdisj hval_lit hlit hva_len hend_n
    hp_lt (hp_ws0 := hp_ws0) hbin_raw hq_lo hq_le hwC hscrC (by fperm [ColHeap] hmC)
    (fun hp1_n hot_lt hot_ne hsuf1' old_ot =>
      collect_bin_sat_wp (τ := [i32]) Γ hRemBin hHPush Q X hp F_cur h vs R out_off cap lit
        (wstk[p.toNat]'hp_ws0 &&& 0x7FFFFFFF#32) hidx cnt rem old_ot offv szv p q wu nb fl wvec
        wstk ws1 ws2 ss scr mC JL hb hsc_lt hdisj hhidx hlit hot_lt hot_ne hq_lo hq_le
        (hend_n ▸ hp_lt) hva_len hflC hqs_len hsc_len hws1C hws2C hssC hfrelC hwC hsuf1' hscrC hmC
        fun wu' nb' fl' wvec' wstk' ws1' ws2' ss' scr' m' h1' h2' h2b' h3' h4' h5' h6' h7' =>
          hL (p + 1#64, q, cnt, rem + 1#32, wu', nb', fl', wvec', wstk', ws1', ws2', ss', scr') m'
            (by dsimp only; rw [hp1_n]
                exact KissatBvKit.nat_sub_lt_sub_of_lt (Nat.lt_succ_self _) hp1_le)
            ⟨hq_lo, by rw [hp1_n]; exact Nat.le_succ_of_le hq_le, by rw [hp1_n]; exact hp1_le,
             h1', h2', h2b', h3', h4', by rw [hp1_n]; exact h5', h6', h7'⟩)
    (fun ws1_b m1 hq1_n hp1_n hw1 hm1_b =>
      hB (p + 1#64, q + 1#64, cnt, rem, true, wu, nb, fl, wvec, ws1_b, ws1, ws2, ss, scr) m1
        ⟨by rw [hq1_n]; exact Nat.le_succ_of_le hq_lo,
         by rw [hq1_n, hp1_n]; exact Nat.succ_le_succ hq_le,
         by rw [hp1_n]; exact hp1_le, hflC, hws1C, hws2C, hssC, hfrelC, hw1, hscrC,
         by fperm [ColHeap] hm1_b⟩)
    (fun ws1_b scr2 m2 hq1_n hp1_n hw1 hscr2 hm2 =>
      hL (p + 1#64, q + 1#64, cnt + 1#32, rem, wu, nb, fl, wvec, ws1_b, ws1, ws2, ss, scr2) m2
        (by dsimp only; rw [hp1_n]
            exact KissatBvKit.nat_sub_lt_sub_of_lt (Nat.lt_succ_self _) hp1_le)
        ⟨by rw [hq1_n]; exact Nat.le_succ_of_le hq_lo,
         by rw [hq1_n, hp1_n]; exact Nat.succ_le_succ hq_le,
         by rw [hp1_n]; exact hp1_le, hflC, hws1C, hws2C, hssC, hfrelC, hw1, hscr2,
         by fperm [ColHeap] hm2⟩)

private theorem collect_main_large_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp offv szv endv p q wu nb : BitVec 64}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {out_off : Nat} {cap lit cnt rem : BitVec 32}
    {fl wvec wstk ws1 ws2 : List (BitVec 32)} {ss : List (BitVec 64)}
    {scr : List (BitVec 32)} {mC : Mem 64}
    {JB : Cont [i64, i64, i32, i32, .bool]} {JL : Cont [i64, i64, i32, i32]}
    (hb : DenseHdrBounds h) (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hcap_bd : out_off + cap.toNat ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hp_lt : p.toNat < endv.toNat) {hp_ws0 : p.toNat < wstk.length}
    (hnb_raw : (wstk[p.toNat]'hp_ws0 &&& 2147483648#32) = 0#32)
    (hinvC : ColCoreInv hp F_cur h vs R out_off cap lit offv szv endv p q cnt wu nb fl wvec wstk
      ws1 ws2 ss scr mC)
    (hB : ∀ s mB, ColBrkPost hp F_cur h vs R out_off cap lit offv szv endv s mB →
      JB (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()) mB)
    (hL : ∀ s m', endv.toNat - s.1.toNat < endv.toNat - p.toNat →
      ColLpInv hp F_cur h vs R out_off cap lit offv szv endv s m' →
      JL (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m') :
    wp Γ Q X (collectMainLargeSub (h.scratch_buf + BitVec.ofNat 64 (4 * out_off)) cap
      h.watch_stk h.arena endv (JB, ()) (JL, ()) q cnt rem
      (wstk[p.toNat]'hp_ws0) (p + 1#64)) mC := by
  rcases hinvC with ⟨hq_lo, hq_le, _, hflC, hws1C, hws2C, hssC, hfrelC, hwC, hscrC, hmC⟩
  exact collect_main_large_core_wp
    (R_lg := array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wvec ⋆
      Eq ((collectHdr h wu nb).At hp) ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
      array (t := i32) h.work_stk2 ws2 ⋆ R)
    hb hsc_lt ha har_len hcap_bd hdisj hlit hend_n hp_lt
    (hp_ws0 := hp_ws0) hnb_raw hq_lo hq_le hwC hscrC (by fperm [ColHeap] hmC)
    (fun hp2_n hp2_le hw' =>
      hL (p + 1#64 + 1#64, q, cnt, rem + 1#32, wu, nb, fl, wvec, wstk, ws1, ws2, ss, scr) mC
        (by dsimp only; rw [hp2_n]
            exact KissatBvKit.nat_sub_lt_sub_of_lt
              (Nat.lt_add_of_pos_right Nat.zero_lt_two) hp2_le)
        ⟨hq_lo, by rw [hp2_n]; exact Nat.le_trans hq_le (Nat.le_add_right _ 2),
         by rw [hp2_n]; exact hp2_le, hflC, hws1C, hws2C, hssC, hfrelC, hw', hscrC, hmC⟩)
    (fun ws2_l m2 hq2_n hp2_n hp2_le hw2 hm2 =>
      hB (p + 1#64 + 1#64, q + 2#64, cnt, rem, true, wu, nb, fl, wvec, ws2_l, ws1, ws2, ss, scr) m2
        ⟨by rw [hq2_n]; exact Nat.le_trans hq_lo (Nat.le_add_right _ 2),
         by rw [hq2_n, hp2_n]; exact Nat.add_le_add_right hq_le 2,
         by rw [hp2_n]; exact hp2_le, hflC, hws1C, hws2C, hssC, hfrelC,
         hw2, hscrC, by fperm [ColHeap] hm2⟩)
    (fun ws2_l scr3 m3 hq2_n hp2_n hp2_le hw2 hscr3 hm3 =>
      hL (p + 1#64 + 1#64, q + 2#64, cnt + 1#32, rem, wu, nb, fl, wvec, ws2_l, ws1, ws2, ss, scr3)
        m3 (by dsimp only; rw [hp2_n]
               exact KissatBvKit.nat_sub_lt_sub_of_lt
                 (Nat.lt_add_of_pos_right Nat.zero_lt_two) hp2_le)
        ⟨by rw [hq2_n]; exact Nat.le_trans hq_lo (Nat.le_add_right _ 2),
         by rw [hq2_n, hp2_n]; exact Nat.add_le_add_right hq_le 2,
         by rw [hp2_n]; exact hp2_le, hflC, hws1C, hws2C, hssC, hfrelC,
         hw2, hscr3, by fperm [ColHeap] hm3⟩)

private theorem collect_main_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRemBin : Γ.Has "kissat_remove_binary_watch" Spec.Watch.removeBinaryWatchSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    {hp offv szv endv p q wu nb : BitVec 64}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {out_off : Nat} {cap lit hidx cnt rem : BitVec 32}
    {fl wvec wstk ws1 ws2 : List (BitVec 32)} {ss : List (BitVec 64)}
    {scr : List (BitVec 32)} {mC : Mem 64}
    {JB : Cont [i64, i64, i32, i32, .bool]} {JL : Cont [i64, i64, i32, i32]}
    (hb : DenseHdrBounds h) (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hcap_bd : out_off + cap.toNat ≤ h.scratch_cap.toNat)
    (hdisj : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hval_lit : vs.values[lit.toNat]?.getD 0#8 = 0#8) (hhidx : hidx.toNat = bveHeapIdx h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hva_len : vs.values.length = 2 * h.max_vars.toNat)
    (hqs_len : vs.q_stamp.length = h.max_vars.toNat) (hsc_len : vs.score.length = h.max_vars.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hinvC : ColLpInv hp F_cur h vs R out_off cap lit offv szv endv
      (p, q, cnt, rem, wu, nb, fl, wvec, wstk, ws1, ws2, ss, scr) mC)
    (hB : ∀ s mB, ColBrkPost hp F_cur h vs R out_off cap lit offv szv endv s mB →
      JB (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()) mB)
    (hL : ∀ s m', endv.toNat - s.1.toNat < endv.toNat - p.toNat →
      ColLpInv hp F_cur h vs R out_off cap lit offv szv endv s m' →
      JL (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m') :
    wp Γ Q X (collectMainIterSub hp lit (h.scratch_buf + BitVec.ofNat 64 (4 * out_off)) cap
      h.watch_vec h.watch_stk h.arena h.values h.flags h.scratch_buf h.work_stk2 h.cur_vars
      (lit >>> (1 : BitVec 32)) hidx endv (JB, ()) (JL, ()) p q cnt rem) mC := by
  have hwC := hinvC.2.2.2.2.2.2.2.2.1; have hmC := hinvC.2.2.2.2.2.2.2.2.2.2
  have hend_ws := (col_end_le_wstk hb hwC.2.1 hwC.2.2.1 hlit hwC.2.2.2.1 hwC.2.2.2.2.1 hend_n).1
  have hmC_ws : (array (t := i32) h.watch_stk wstk ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.scratch_buf scr ⋆
        (Eq ((collectHdr h wu nb).At hp) ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
          array (t := i32) h.work_stk2 ws2 ⋆ R))) mC := by fperm [ColHeap] hmC
  rw [collectMainIterSub_def]
  exact collect_main_iter_slice_wp hend_ws hmC_ws
    (fun _ => hB (p, q, cnt, rem, false, wu, nb, fl, wvec, wstk, ws1, ws2, ss, scr) mC hinvC)
    (fun hp_lt hp_ws0 hbin_raw =>
      collect_main_bin_wp hRemBin hHPush hb hsc_lt hcap_bd hdisj hval_lit hhidx hlit hva_len
        hqs_len hsc_len hend_n hp_lt (hp_ws0 := hp_ws0) hbin_raw hinvC hB hL)
    (fun hp_lt hp_ws0 hnb_raw =>
      collect_main_large_wp hb hsc_lt ha har_len hcap_bd hdisj hlit hend_n hp_lt
        (hp_ws0 := hp_ws0) hnb_raw hinvC hB hL)

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_collect_occurrences`. -/
public theorem kissat_bve_collect_occurrences_wp (Γ : Env)
    (hRemBin : Γ.Has "kissat_remove_binary_watch" Spec.Watch.removeBinaryWatchSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveCollectOccurrencesSpec a m Q X →
      Func.wp Γ kissat_bve_collect_occurrences_body a m Q X := by
  rintro ⟨hp, lit, _, cap, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, out_off, R, hb, hsc_lt, hl_arr, ha, _, _, hmw, hlit, rfl,
     hcap_bd, hdisj, hval_lit, hhi0, hm, hQ⟩
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hl_arr .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hl_arr .watch_stk (by decide)
  obtain ⟨h2lit_lt, h2lit1_lt⟩ := col_wvec_lit_bounds hb hlit hwv_len
  have hm0 : ColHeap hp h vs R h.wusable h.num_binary vs.flags vs.watch_vec vs.watch_stk
      vs.work_stk1 vs.work_stk2 vs.sim_sig vs.scratch_buf m := by
    unfold ColHeap; rw [collectHdr_self]; rw [col_arrSet_unpack] at hm; fperm hm
  clear hm
  have hm_ent : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array64 h.sim_sig vs.sim_sig ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R)) m := by
    have h0 := hm0; unfold ColHeap at h0; rw [collectHdr_self] at h0; fperm h0
  have hoff_n : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt)).toNat =
      watchOff vs.watch_vec lit.toNat := by
    unfold watchOff
    rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2lit_lt, Option.getD_some]
  have hsz_n : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt)).toNat =
      watchSize vs.watch_vec lit.toNat := by
    unfold watchSize
    rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2lit1_lt, Option.getD_some]
  have hend_n : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt) +
      BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt)).toNat =
      (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt)).toNat +
      (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt)).toNat := by
    rw [KissatBvKit.bv32_set64_sum_toNat_uncond, Common.bv32_setWidth64_toNat,
      Common.bv32_setWidth64_toNat]
  fsplit_wp (collect_entry_slice_wp h2lit_lt h2lit1_lt hm_ent fun hidx hhidx => by
    clear hm_ent
    refine wp_while_break_state (β := ColBrkSt) (α := ColLpSt)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
      (ColBrkPost hp F_cur h vs R out_off cap lit
        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt))
        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt))
        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt) +
          BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt)))
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
      (fun s => (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt) +
        BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt)).toNat - s.1.toNat)
      (ColLpInv hp F_cur h vs R out_off cap lit
        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt))
        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt))
        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2lit_lt) +
          BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2lit1_lt))) ?_ ?_ ?_
    · rintro _ ⟨pB, qB, cntB, remB, failedB, wuB, nbB, flB, wvecB, wstkB, ws1B, ws2B, ssB, scrB⟩ mB
        ⟨hqB_lo, hqB_le, hpB_le, hflB, hws1B, hws2B, hssB, hfrelB, hwB, hscrB, hmB⟩
      rw [Blocks.get_here]; dsimp only
      have hmB_tl : ColTailHeap hp h wuB nbB wvecB wstkB ws2B
          (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags flB ⋆
            array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
            array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 ws1B ⋆
            array64 h.sim_sig ssB ⋆ array (t := i32) h.scratch_buf scrB ⋆ R) mB := by
        fperm [ColHeap, ColTailHeap] hmB
      refine collect_tail_core_wp hb hlit hend_n hqB_lo hqB_le hpB_le hws2B hwB hmB_tl
        fun r wuF wvecF wsF ws2F mF hr hwvF hwsF hws2F hmwF hmF_tl => ?_
      have hmFin : (Eq ((collectHdr h wuF nbB).At hp) ⋆ ArrSet (collectHdr h wuF nbB)
          bveCollectArrs (colFinVs vs flB wvecF wsF ws1B ws2F ssB scrB) ⋆ R) mF := by
        rw [← ArrSet.congr_hdr (h := h) (h' := collectHdr h wuF nbB) rfl, col_arrSet_unpack]
        fperm [ColTailHeap, colFinVs] hmF_tl
      have hlFin := col_arrLensOk_upd (wu := wuF) (nb := nbB) hl_arr hflB hwvF hwsF hws1B
        hws2F hssB hscrB.2.1
      rcases hr with rfl | rfl
      · exact hQ 0xFFFFFFFF#32 wuF nbB (colFinVs vs flB wvecF wsF ws1B ws2F ssB scrB)
          mF hlFin rfl rfl rfl rfl hfrelB hmwF hscrB.2.2.1 hscrB.2.2.2.1 (Or.inl rfl) hmFin
      · exact hQ r wuF nbB (colFinVs vs flB wvecF wsF ws1B ws2F ssB scrB) mF hlFin
          rfl rfl rfl rfl hfrelB hmwF hscrB.2.2.1 hscrB.2.2.2.1 (Or.inr ⟨hscrB.1, hscrB.2.2.2.2⟩)
          hmFin
    · rintro _ _ ⟨p, q, cnt, rem, wu, nb, fl, wvec, wstk, ws1, ws2, ss, scr⟩ mC hB hL hinvC
      rw [Blocks.get_here]; dsimp only
      exact collect_main_iter_wp hRemBin hHPush hb hsc_lt ha (hl_arr .arena (by decide)) hcap_bd
        hdisj hval_lit hhidx hlit (hl_arr .values (by decide)) (hl_arr .q_stamp (by decide))
        (hl_arr .score (by decide)) hend_n hinvC hB hL
    · intro _ _ _ hL; rw [wp_jump]
      exact hL (_, _, 0#32, 0#32, h.wusable, h.num_binary, vs.flags, vs.watch_vec,
        vs.watch_stk, vs.work_stk1, vs.work_stk2, vs.sim_sig, vs.scratch_buf) m
        ⟨Nat.le_refl _, Nat.le_refl _, by rw [hend_n]; exact Nat.le_add_right _ _,
         hl_arr .flags (by decide), hl_arr .work_stk1 (by decide), hl_arr .work_stk2 (by decide),
         hl_arr .sim_sig (by decide), col_bveFlagsRel_refl _ _,
         by have hi := colWatchInv_init hwv_len hws_len hlit hmw
            rw [← hoff_n, ← hsz_n] at hi; exact hi,
         colScrOk_init (hl_arr .scratch_buf (by decide)) hhi0, hm0⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
