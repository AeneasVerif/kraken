/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_bve_flush_units_while_connected`
(`Proofs.Eliminate.kissat_bve_flush_units_while_connected`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Header, Array-Length, and Scratch-Buffer Helpers -/

private noncomputable abbrev flushHdr (h : FullHdr) (ni nr ag wu : BitVec 64) : FullHdr :=
  (((h.set_num_irred ni).set_num_redundant nr).set_arena_garbage ag).set_wusable wu

private theorem flushHdr_self (h : FullHdr) :
    flushHdr h h.num_irred h.num_redundant h.arena_garbage h.wusable = h := by
  cases h; simp [flushHdr, FullHdr.set_num_irred, FullHdr.set_num_redundant,
    FullHdr.set_arena_garbage, FullHdr.set_wusable]

private theorem flushHdr_set_ag (h : FullHdr) (ni nr ag ag' wu : BitVec 64) :
    (flushHdr h ni nr ag wu).set_arena_garbage ag' = flushHdr h ni nr ag' wu := by
  cases h; simp [flushHdr, FullHdr.set_num_irred, FullHdr.set_num_redundant,
    FullHdr.set_arena_garbage, FullHdr.set_wusable]

private theorem flushHdr_set_wu (h : FullHdr) (ni nr ag wu wu' : BitVec 64) :
    (flushHdr h ni nr ag wu).set_wusable wu' = flushHdr h ni nr ag wu' := by
  cases h; simp [flushHdr, FullHdr.set_num_irred, FullHdr.set_num_redundant,
    FullHdr.set_arena_garbage, FullHdr.set_wusable]

private theorem flushHdr_decClauseCount (h : FullHdr) (ni nr ag wu : BitVec 64) (hdr : BitVec 32) :
    ∃ ni' nr', decClauseCountHdr (flushHdr h ni nr ag wu) hdr = flushHdr h ni' nr' ag wu := by
  unfold decClauseCountHdr
  split
  · exact ⟨ni, nr, rfl⟩
  · split <;> split
    · exact ⟨ni, nr - 1#64, by cases h; simp [flushHdr, FullHdr.set_num_irred,
        FullHdr.set_num_redundant, FullHdr.set_arena_garbage, FullHdr.set_wusable]⟩
    · exact ⟨ni, nr, rfl⟩
    · exact ⟨ni - 1#64, nr, by cases h; simp [flushHdr, FullHdr.set_num_irred,
        FullHdr.set_num_redundant, FullHdr.set_arena_garbage, FullHdr.set_wusable]⟩
    · exact ⟨ni, nr, rfl⟩

private theorem flushHdr_frame {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    (hfr : DensePropFrame h0 h1 vs0 vs1)
    (hl0 : h1.cur_level = 0#64) (ni nr ag wu : BitVec 64) :
    BveFlushFrame h0 (flushHdr h1 ni nr ag wu) :=
  ⟨hfr.hdr.cfg, hfr.hdr.cur_vars, hfr.arena_len, hfr.hdr.min_clr_len, hfr.hdr.delayed_len,
   hfr.hdr.extend_len, hfr.hdr.tmp_len, hfr.hdr.d_cur, hfr.hdr.d_val, hfr.fuel,
   hfr.dense_mode, hl0, hfr.first_reducible⟩

private theorem flushHdr_bounds {h1 : FullHdr} (hb : DenseHdrBounds h1)
    (ni nr ag wu : BitVec 64) : DenseHdrBounds (flushHdr h1 ni nr ag wu) :=
  { hb with max_vars_lt := hb.max_vars_lt }

private abbrev flushExtraArrs : List ArrayFieldTag :=
  [.work_stk1, .work_stk2, .sim_sig, .scratch_buf]

private theorem bveFlushArrs_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveFlushArrs vs = (ArrSet h densePropArrs vs ⋆ ArrSet h flushExtraArrs vs) := by
  unfold bveFlushArrs flushExtraArrs
  exact ArrSet.append h densePropArrs [.work_stk1, .work_stk2, .sim_sig, .scratch_buf] vs

private theorem flush_arrSet_unpack (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveFlushArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.trail vs.trail ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array64 h.sim_sig vs.sim_sig ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       array (t := i32) h.work_stk2 vs.work_stk2 ⋆
       (array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail_pos vs.trail_pos ⋆ array (t := i8) h.phases vs.phases ⋆
        array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos)) := by
  simp only [bveFlushArrs, densePropArrs, List.cons_append, List.nil_append,
    ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  ac_rfl

private def FlushScrOk (has_heap : Bool) (h : FullHdr) (scr0 scr : List (BitVec 32)) : Prop :=
  scr.length = h.scratch_cap.toNat ∧
  (has_heap = false → scr = scr0) ∧
  (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
    ScrFrame scr0 scr (bveHeapIdx h) (bveHeapIdx h + 1) ∧
    (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)

private theorem flushScrOk_init {has_heap : Bool} {h : FullHdr} {scr : List (BitVec 32)}
    (hlen : scr.length = h.scratch_cap.toNat)
    (hhi : has_heap = true → 2048 ≤ h.scratch_cap.toNat →
      (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) :
    FlushScrOk has_heap h scr scr :=
  ⟨hlen, fun _ => rfl, fun hh h2 => ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi hh h2⟩⟩

private theorem flushScrOk_set_heap {has_heap : Bool} {h : FullHdr}
    {scr0 scr : List (BitVec 32)} {hlen' : BitVec 64}
    (hok : FlushScrOk has_heap h scr0 scr) (hh : has_heap = true)
    (h2048 : 2048 ≤ h.scratch_cap.toNat) (hcv : h.cur_vars.toNat < 2 ^ 32)
    (hbd : hlen'.toNat ≤ h.cur_vars.toNat) :
    FlushScrOk has_heap h scr0 (scr.set (bveHeapIdx h) (hlen'.setWidth 32)) := by
  have hidx_lt : bveHeapIdx h < h.scratch_cap.toNat := by
    unfold bveHeapIdx; split <;> omega
  have hscr_len : scr.length = h.scratch_cap.toNat := hok.1
  have hfr0 := (hok.2.2 hh h2048).1
  refine ⟨by rw [List.length_set]; exact hscr_len, (fun hf => by rw [hh] at hf; cases hf),
    fun _ _ => ⟨⟨by rw [List.length_set]; exact hfr0.1, fun i hi hor => ?_⟩, ?_⟩⟩
  · rw [List.getElem?_set_ne (by omega)]
    exact hfr0.2 i hi hor
  · rw [List.getElem?_set_self (by omega), Option.getD_some,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact hbd

private noncomputable def flushDpVs1 (vs1_dp vs0 : ArrVals) : ArrVals :=
  { vs1_dp with
    work_stk1 := vs0.work_stk1, work_stk2 := vs0.work_stk2, sim_sig := vs0.sim_sig,
    scratch_buf := vs0.scratch_buf, frame_trail := vs0.frame_trail }

private noncomputable def flushFinVs (vs1 : ArrVals)
    (fl wvec ar wstk ws1 ws2 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) : ArrVals :=
  { vs1 with
    flags := fl, watch_vec := wvec, arena := ar, watch_stk := wstk,
    work_stk1 := ws1, work_stk2 := ws2, sim_sig := ss, scratch_buf := scr }

private noncomputable def flushFixFrame (h1 : FullHdr) (vs1 : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (array (t := i32) h1.level vs1.level ⋆ array (t := i32) h1.reason vs1.reason ⋆
   array (t := i32) h1.trail_pos vs1.trail_pos ⋆ array (t := i8) h1.phases vs1.phases ⋆
   array (t := i32) h1.q_prev vs1.q_prev ⋆ array (t := i32) h1.q_next vs1.q_next ⋆
   array (t := i32) h1.heap vs1.heap ⋆ array (t := i32) h1.pos vs1.pos) ⋆ R

private noncomputable def FlushHeap (hp : BitVec 64) (h1 : FullHdr) (vs1 : ArrVals)
    (R_fix : Mem 64 → Prop) (ni nr ag wu : BitVec 64)
    (fl wvec ar wstk ws1 ws2 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) (mC : Mem 64) : Prop :=
  (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
   array (t := i32) h1.flags fl ⋆ array (t := i32) h1.watch_vec wvec ⋆
   array (t := i32) h1.arena ar ⋆ array (t := i32) h1.watch_stk wstk ⋆
   array (t := i32) h1.trail vs1.trail ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
   array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1 ⋆
   array64 h1.sim_sig ss ⋆ array (t := i32) h1.scratch_buf scr ⋆
   array (t := i32) h1.work_stk2 ws2 ⋆ R_fix) mC

private theorem flush_sep_hpush_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P0 ⋆ P3 ⋆ P5 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P12 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P6 ⋆ P11 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P0 ⋆ P3 ⋆ P5 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P12 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P6 ⋆ P11 ⋆ P13)) by ac_rfl]

private theorem flush_sep_z_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P0 ⋆ P3 ⋆ P5 ⋆ P12 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P0 ⋆ P3 ⋆ P5 ⋆ P12 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P13)) by ac_rfl]

private theorem flush_sep_scr_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P11 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P12 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P11 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P12 ⋆ P13)) by ac_rfl]

private theorem flush_sep_bin_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ (P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P0 ⋆ P1 ⋆ P2 ⋆ (P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) by ac_rfl]

private theorem flush_sep_k_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) by ac_rfl]

private theorem flush_sep_ha_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P0 ⋆ P4 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P0 ⋆ P4 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) by ac_rfl]

private theorem flush_sep_main_raw {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) m ↔
    (P0 ⋆ P3 ⋆ P5 ⋆ P6 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13) =
    (P0 ⋆ P3 ⋆ P5 ⋆ P6 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13)) by ac_rfl]

section
variable {hp : BitVec 64} {h1 : FullHdr} {vs1 : ArrVals} {R_fix : Mem 64 → Prop}
  {ni nr ag wu : BitVec 64} {fl wvec ar wstk ws1 ws2 : List (BitVec 32)} {ss : List (BitVec 64)}
  {scr : List (BitVec 32)} {m : Mem 64}
private theorem flush_sep_hpush :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i32) h1.watch_vec wvec ⋆
     array (t := i32) h1.watch_stk wstk ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
     array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1 ⋆ array64 h1.sim_sig ss ⋆
     array (t := i32) h1.work_stk2 ws2 ⋆
     (array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
      array (t := i32) h1.arena ar ⋆ array (t := i32) h1.trail vs1.trail ⋆
      array (t := i32) h1.scratch_buf scr ⋆ R_fix)) m := by
  unfold FlushHeap; exact flush_sep_hpush_raw
private theorem flush_sep_z :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i32) h1.watch_vec wvec ⋆
     array (t := i32) h1.watch_stk wstk ⋆ array (t := i32) h1.work_stk2 ws2 ⋆
     (array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
      array (t := i32) h1.arena ar ⋆ array (t := i32) h1.trail vs1.trail ⋆
      array (t := i32) h1.q_stamp vs1.q_stamp ⋆ array64 h1.score vs1.score ⋆
      array (t := i32) h1.work_stk1 ws1 ⋆ array64 h1.sim_sig ss ⋆
      array (t := i32) h1.scratch_buf scr ⋆ R_fix)) m := by
  unfold FlushHeap; exact flush_sep_z_raw
private theorem flush_sep_scr :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (array (t := i32) h1.scratch_buf scr ⋆
     (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
      array (t := i32) h1.flags fl ⋆ array (t := i32) h1.watch_vec wvec ⋆
      array (t := i32) h1.arena ar ⋆ array (t := i32) h1.watch_stk wstk ⋆
      array (t := i32) h1.trail vs1.trail ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
      array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1 ⋆
      array64 h1.sim_sig ss ⋆ array (t := i32) h1.work_stk2 ws2 ⋆ R_fix)) m := by
  unfold FlushHeap; exact flush_sep_scr_raw
private theorem flush_sep_bin :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
     array (t := i32) h1.flags fl ⋆
     (array (t := i32) h1.watch_vec wvec ⋆ array (t := i32) h1.arena ar ⋆
      array (t := i32) h1.watch_stk wstk ⋆ array (t := i32) h1.trail vs1.trail ⋆
      array (t := i32) h1.q_stamp vs1.q_stamp ⋆ array64 h1.score vs1.score ⋆
      array (t := i32) h1.work_stk1 ws1 ⋆ array64 h1.sim_sig ss ⋆
      array (t := i32) h1.scratch_buf scr ⋆ array (t := i32) h1.work_stk2 ws2 ⋆
      R_fix)) m := by
  unfold FlushHeap; exact flush_sep_bin_raw
private theorem flush_sep_k :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
     array (t := i32) h1.flags fl ⋆ array (t := i32) h1.arena ar ⋆
     (array (t := i32) h1.watch_vec wvec ⋆ array (t := i32) h1.watch_stk wstk ⋆
      array (t := i32) h1.trail vs1.trail ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
      array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1 ⋆
      array64 h1.sim_sig ss ⋆ array (t := i32) h1.scratch_buf scr ⋆
      array (t := i32) h1.work_stk2 ws2 ⋆ R_fix)) m := by
  unfold FlushHeap; exact flush_sep_k_raw
private theorem flush_sep_ha :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i32) h1.arena ar ⋆
     (array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
      array (t := i32) h1.watch_vec wvec ⋆ array (t := i32) h1.watch_stk wstk ⋆
      array (t := i32) h1.trail vs1.trail ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
      array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1 ⋆
      array64 h1.sim_sig ss ⋆ array (t := i32) h1.scratch_buf scr ⋆
      array (t := i32) h1.work_stk2 ws2 ⋆ R_fix)) m := by
  unfold FlushHeap; exact flush_sep_ha_raw
private theorem flush_sep_main :
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr m ↔
    (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i32) h1.watch_vec wvec ⋆
     array (t := i32) h1.watch_stk wstk ⋆ array (t := i32) h1.trail vs1.trail ⋆
     (array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
      array (t := i32) h1.arena ar ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
      array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1 ⋆
      array64 h1.sim_sig ss ⋆ array (t := i32) h1.scratch_buf scr ⋆
      array (t := i32) h1.work_stk2 ws2 ⋆ R_fix)) m := by
  unfold FlushHeap; exact flush_sep_main_raw
end

private theorem flush_heap_push_arrs {h : FullHdr} {ni nr ag wu : BitVec 64}
    {wvec wstk qs ws1 : List (BitVec 32)} {sc ss : List (BitVec 64)} (hb : DenseHdrBounds h)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hws : wstk.length = h.wcap.toNat)
    (hqs : qs.length = h.max_vars.toNat) (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hsc : sc.length = h.max_vars.toNat) (hss : ss.length = h.max_vars.toNat) :
    BveHeapPushOk (flushHdr h ni nr ag wu) wvec wstk qs ws1 sc ss :=
  ⟨⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le, hwv, hws, hqs, hsc⟩,
   ⟨hb.max_vars_lt, hb.cur_vars_le, hws1, hss⟩⟩

private def FlushCoreOk (has_heap : Bool) (F_cur : List (List Nat)) (h1 : FullHdr)
    (vs1 : ArrVals) (fl ar ws1 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) : Prop :=
  fl.length = h1.max_vars.toNat ∧
  ar.length = h1.arena_cap.toNat ∧
  ws1.length = 2 * h1.max_vars.toNat ∧
  ss.length = h1.max_vars.toNat ∧
  ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar ∧
  ArenaVarsNodup h1.arena_len.toNat ar ∧
  Arena.arenaLargeSrchOk (arenaClauseRefs ar h1.arena_len.toNat) ar ∧
  arenaClauseRefs ar h1.arena_len.toNat = arenaClauseRefs vs1.arena h1.arena_len.toNat ∧
  FlushScrOk has_heap h1 vs1.scratch_buf scr

/-! ## 2. Watch-Slice Compaction, Layout, & Witness Helpers -/

private theorem flush_denseWatchSliceOk_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 : BitVec 32}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p n)
    (hp : wstk[p + n]? = some w0) (hf : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p (n + 1) := by
  induction h with
  | empty => exact .bin (by simpa using hp) hf hne hlt hent .empty
  | @bin q r w1 hq hf1 hne1 hlt1 hent1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using
      DenseWatchSliceOk.bin hq hf1 hne1 hlt1 hent1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hp))
  | @occ q r w1 cr hq hq1 hf1 hge1 hlt1 href1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 2 r] using
      DenseWatchSliceOk.occ hq hq1 hf1 hge1 hlt1 href1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 2 r] using hp))

private theorem flush_denseWatchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hk; omega
  | @bin p rem w0 hp _ hne _ _ _ ih =>
    intro idx hk; cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | @occ p rem w0 cr hp hp1 hnb _ hlt _ _ ih =>
    intro idx hk; match idx with
    | 0 => simpa [hp] using fun heq => by rw [heq] at hnb; revert hnb; decide
    | 1 =>
      simpa [hp1] using fun (heq : cr = 0xFFFFFFFF#32) => by rw [heq] at hlt; revert hlt; decide
    | k + 2 =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem flush_denseWatchesInv_shrink_slice {F_cur : List (List Nat)} {cv al wl l nsz : Nat}
    {ar ar' wvec wstk wstk' : List (BitVec 32)}
    (hw : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hslice : DenseWatchSliceOk F_cur cv al ar' wstk' l (watchOff wvec l) nsz) :
    DenseWatchesInv F_cur cv al wl ar'
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
  have hns := flush_denseWatchSliceOk_ne_sentinel hslice
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    unfold watchOff wvec'; rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' l = nsz := by
    unfold watchSize wvec'
    rw [List.getElem?_set_self h2l1, Option.getD_some, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnsz32]
  have hsz_ne : ∀ j, j ≠ l → watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchSize wvec'; rw [List.getElem?_set_ne (by omega)]
  have hout_other : ∀ j, j < 2 * cv → j ≠ l → ∀ idx < watchSize wvec j,
      wstk'[watchOff wvec j + idx]? = wstk[watchOff wvec j + idx]? := fun j hj hjl idx hidx => by
    by_cases hszl : watchSize wvec l = 0
    · exact hout _ (by omega)
    · have := hw.layout.disjoint j l hj hl hjl (by omega) (by omega)
      exact hout _ (by omega)
  have hlay' : WatchStackLayout cv wl wvec' wstk' := by
    refine ⟨fun j hj => ?_, fun j hj hpos => ?_, fun j1 j2 hj1 hj2 hne hp1 hp2 => ?_,
      fun j hj idx hidx => ?_⟩
    · rw [hoff_eq j]; by_cases hjl : j = l
      · subst hjl; rw [hsz_self]; have := hw.layout.bounds j hj; omega
      · rw [hsz_ne j hjl]; exact hw.layout.bounds j hj
    · rw [hoff_eq j]; by_cases hjl : j = l
      · subst hjl; rw [hsz_self] at hpos; exact hw.layout.pos_off j hj (by omega)
      · rw [hsz_ne j hjl] at hpos; exact hw.layout.pos_off j hj hpos
    · rw [hoff_eq j1, hoff_eq j2]; by_cases h1 : j1 = l
      · subst h1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne j2 (Ne.symm hne)] at hp2 ⊢
        rcases hw.layout.disjoint j1 j2 hj1 hj2 hne (by omega) hp2 with hd | hd
        · exact Or.inl (by omega)
        · exact Or.inr hd
      · by_cases h2 : j2 = l
        · subst h2; rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_self] at hp2 ⊢
          rcases hw.layout.disjoint j1 j2 hj1 hj2 hne hp1 (by omega) with hd | hd
          · exact Or.inl hd
          · exact Or.inr (by omega)
        · rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_ne j2 h2] at hp2 ⊢
          exact hw.layout.disjoint j1 j2 hj1 hj2 hne hp1 hp2
    · rw [hoff_eq j]; by_cases hjl : j = l
      · subst hjl; rw [hsz_self] at hidx; exact hns idx hidx
      · rw [hsz_ne j hjl] at hidx
        rw [hout_other j hj hjl idx hidx]; exact hw.layout.no_sentinel j hj idx hidx
  have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  refine ⟨hlay', fun j hj => ?_⟩
  rw [hoff_eq j]; by_cases hjl : j = l
  · subst hjl; rw [hsz_self]; exact hslice
  · rw [hsz_ne j hjl]
    exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun _ hr => hrefs.symm ▸ hr)
      (hout_other j hj hjl) (hw.slices j hj)

private theorem flush_watchStackLayout_set_in_slice {cv wlen idx : Nat}
    {wvec wstk : List (BitVec 32)} {w : BitVec 32}
    (hlay : WatchStackLayout cv wlen wvec wstk) (hne : w ≠ 0xFFFFFFFF#32) :
    WatchStackLayout cv wlen wvec (wstk.set idx w) := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, fun j hj k hk => ?_⟩
  by_cases heq : watchOff wvec j + k = idx
  · rw [heq]
    by_cases hlt : idx < wstk.length
    · rw [List.getElem?_set_self hlt]; simpa using hne
    · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)]; simp
  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hlay.no_sentinel j hj k hk

private theorem flush_arrLens_upd {h1 : FullHdr} {vs1 : ArrVals}
    {ni nr ag wu : BitVec 64}
    {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)}
    (hl : ArrLensOk h1 bveFlushArrs vs1)
    (hfl : fl.length = h1.max_vars.toNat) (hwv : wvec.length = 4 * h1.max_vars.toNat)
    (har : ar.length = h1.arena_cap.toNat) (hws : wstk.length = h1.wcap.toNat)
    (hws1 : ws1.length = 2 * h1.max_vars.toNat) (hws2 : ws2.length = 2 * h1.max_vars.toNat)
    (hss : ss.length = h1.max_vars.toNat)
    (hscr : scr.length = h1.scratch_cap.toNat) :
    ArrLensOk (flushHdr h1 ni nr ag wu) bveFlushArrs
      (flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr) := by
  have heq :
      flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr =
      (((((((vs1.set .flags fl).set .watch_vec wvec).set .arena ar).set .watch_stk wstk).set
        .work_stk1 ws1).set .work_stk2 ws2).set .sim_sig ss).set .scratch_buf scr := by
    cases vs1; rfl
  rw [heq]
  exact arrLensOk_congr_hdr (rfl : h1.CfgEq (flushHdr h1 ni nr ag wu))
    (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set
      (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set
        (elim_arrLensOk_set hl .flags fl hfl) .watch_vec wvec hwv) .arena ar har)
        .watch_stk wstk hws) .work_stk1 ws1 hws1) .work_stk2 ws2 hws2)
        .sim_sig ss hss) .scratch_buf scr hscr)

private theorem flush_coreWitness_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 : FullHdr} {vs1 : ArrVals} {ni nr ag wu : BitVec 64}
    {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)}
    (hw : CoreWitnessInv F0 F_cur h1 vs1) (hl0 : h1.cur_level = 0#64) (hdm : h1.dense_mode ≠ 0#64)
    (ha : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar h1.arena_len.toNat) ar)
    (hdw : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk) :
    CoreWitnessInv F0 F_cur (flushHdr h1 ni nr ag wu)
      (flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr) := by
  unfold flushFinVs
  have hcl0 : h1.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hnone : ∀ idx < h1.trail_end.toNat,
      vs1.reason[(vs1.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => hw.level0_rsn_none idx hi (Nat.le_zero.mp (hcl0 ▸ hw.lvl_le idx hi))
  refine
    { hw with
      arena := ha
      watches := by
        change ModeWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
          h1.dense_mode ar wvec wstk
        unfold ModeWatchesInv; simp only [hdm, ↓reduceIte]; exact hdw
      reason_inv := fun idx hi hne => absurd (hnone idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone idx hi) hne
      srch_ok := hsrch }

private theorem flush_after_dprop {F0 : CNF Nat} {F_cur : List (List Nat)} {has_heap : Bool}
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1_dp : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hfr1 : DensePropFrame h0 h1 vs0 vs1_dp) (hl0_arr : ArrLensOk h0 bveFlushArrs vs0)
    (_hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (hhi0 : has_heap = true → 2048 ≤ h0.scratch_cap.toNat →
      (vs0.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hdp_len1 : ArrLensOk h1 densePropArrs vs1_dp) (hlw1 : Level0WitnessInv F0 F_cur h1 vs1_dp)
    (_hte1 : h0.trail_end.toNat ≤ h1.trail_end.toNat)
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 densePropArrs vs1_dp ⋆
      (ArrSet h0 flushExtraArrs vs0 ⋆ R)) m1) :
    ArrLensOk h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ∧
    CoreWitnessInv F0 F_cur h1 (flushDpVs1 vs1_dp vs0) ∧
    h1.dense_mode ≠ 0#64 ∧ h1.scratch_cap = h0.scratch_cap ∧ bveHeapIdx h1 = bveHeapIdx h0 ∧
    (has_heap = true → 2048 ≤ h1.scratch_cap.toNat →
      ((flushDpVs1 vs1_dp vs0).scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤ h1.cur_vars.toNat) ∧
    (Eq (h1.At hp) ⋆ ArrSet h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ⋆ R) m1 := by
  have hdp_set1 : ArrSet h1 densePropArrs vs1_dp =
      ArrSet h1 densePropArrs (flushDpVs1 vs1_dp vs0) :=
    (ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)).symm
  have hex_set1 : ArrSet h0 flushExtraArrs vs0 = ArrSet h1 flushExtraArrs (flushDpVs1 vs1_dp vs0) :=
    by
      rw [ArrSet.congr_hdr hfr1.hdr.cfg]
      exact (ArrSet.congr_vals fun a ha => by
        cases a <;> first | rfl | exact absurd ha (by decide)).symm
  have hm1_full : (Eq (h1.At hp) ⋆ ArrSet h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ⋆ R) m1 := by
    rw [bveFlushArrs_split, ← hdp_set1, ← hex_set1]; simpa only [sep_assoc] using hm1
  have hl1_arr : ArrLensOk h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) := fun a ha => by
    by_cases hd : a ∈ densePropArrs
    · have heq : (flushDpVs1 vs1_dp vs0) a = vs1_dp a := by
        cases a <;> first | rfl | exact absurd hd (by decide)
      rw [heq]; exact hdp_len1 a hd
    · have hex : a ∈ flushExtraArrs := (List.mem_append.mp ha).resolve_left hd
      have heq : (flushDpVs1 vs1_dp vs0) a = vs0 a := by
        cases a <;> first | rfl | exact absurd hex (by decide)
      rw [heq, expectedArrLen_congr_hdr hfr1.hdr.cfg a]; exact hl0_arr a ha
  have hlw1' : Level0WitnessInv F0 F_cur h1 (flushDpVs1 vs1_dp vs0) := by
    unfold flushDpVs1; exact { hlw1 with cur_level_zero := hlw1.cur_level_zero }
  have hsc1_eq : h1.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.hdr.cfg
  have hbhi_eq : bveHeapIdx h1 = bveHeapIdx h0 := by unfold bveHeapIdx; rw [hsc1_eq]
  refine ⟨hl1_arr, hlw1'.toCore0, by rw [hfr1.dense_mode]; exact hdm0, hsc1_eq, hbhi_eq,
    fun hh h2 => ?_, hm1_full⟩
  change (vs0.scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤ h1.cur_vars.toNat
  rw [hbhi_eq, hfr1.hdr.cur_vars]
  exact hhi0 hh (by rw [← hsc1_eq]; exact h2)

private theorem flush_ent_refl (F_cur : List (List Nat)) :
    (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
  rw [CNF.entails_def]; exact fun _ h => h

private theorem flush_mark_garb_inv {F_cur : List (List Nat)} {cv al cr : Nat}
    {ar ar0 wstk : List (BitVec 32)} {unit p1 p2 rem1 rem2 : Nat}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hnd : ArenaVarsNodup al ar) (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hrefs : arenaClauseRefs ar al = arenaClauseRefs ar0 al)
    (hcr : cr ∈ arenaClauseRefs ar al)
    (hs1 : DenseWatchSliceOk F_cur cv al ar wstk unit p1 rem1)
    (hs2 : DenseWatchSliceOk F_cur cv al ar wstk unit p2 rem2) :
    let ar' := ar.set cr (ar[cr]?.getD 0#32 ||| 0x00080000#32)
    ar'.length = ar.length ∧ ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar0 al ∧
    DenseWatchSliceOk F_cur cv al ar' wstk unit p1 rem1 ∧
    DenseWatchSliceOk F_cur cv al ar' wstk unit p2 rem2 := by
  intro ar'
  obtain ⟨hrefs', ha', hnd', _, _⟩ := arenaClausesInv_markGarb hal ha hcr
  exact ⟨List.length_set, ha', hnd' hnd, arenaLargeSrchOk_markGarb hal ha hcr hsrch,
    hrefs'.trans hrefs,
    denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => hrefs'.symm ▸ h)
      (fun _ _ => rfl) hs1,
    denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => hrefs'.symm ▸ h)
      (fun _ _ => rfl) hs2⟩

private theorem flush_same_post {F_cur : List (List Nat)} {cv al wl unit off sz : Nat}
    {ar ar0 arB wvec wstk wsB : List (BitVec 32)}
    (hdwC : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hrefsC : arenaClauseRefs ar al = arenaClauseRefs ar0 al)
    (hrefsB : arenaClauseRefs arB al = arenaClauseRefs ar0 al)
    (hunit_lt : unit < 2 * cv) (hoff : off = watchOff wvec unit) (hsz : sz = watchSize wvec unit)
    (hsz_pos : 0 < sz) (hlayB : WatchStackLayout cv wl wvec wsB)
    (houtB : ∀ idx, idx < off ∨ off + sz ≤ idx → wsB[idx]? = wstk[idx]?)
    (hprefB : DenseWatchSliceOk F_cur cv al arB wsB unit off sz) :
    DenseWatchesInv F_cur cv al wl arB wvec wsB := by
  refine ⟨hlayB, fun l hl => ?_⟩
  by_cases hlu : l = unit
  · subst hlu; rw [← hoff, ← hsz]; exact hprefB
  · refine denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _)
      (fun _ h => (hrefsB.trans hrefsC.symm).symm ▸ h) (fun j hj => ?_) (hdwC.slices l hl)
    have := hdwC.layout.disjoint l unit hl hunit_lt hlu (by omega) (by omega)
    exact houtB _ (by omega)

private theorem flush_shrink_post {F_cur : List (List Nat)} {cv al wl unit : Nat}
    {offv qB endv : BitVec 64} {ar ar0 arB wvec wstk wsB wsZ : List (BitVec 32)}
    (hdwC : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hrefsC : arenaClauseRefs ar al = arenaClauseRefs ar0 al)
    (hrefsB : arenaClauseRefs arB al = arenaClauseRefs ar0 al)
    (hunit_lt : unit < 2 * cv) (h2u1_lt : 2 * unit + 1 < wvec.length)
    (hoff_n : offv.toNat = watchOff wvec unit)
    (hend_n : endv.toNat = offv.toNat + watchSize wvec unit)
    (hq_lo : offv.toNat ≤ qB.toNat) (hq_end : qB.toNat ≤ endv.toNat) (hwc : endv.toNat < 2 ^ 32)
    (houtB : ∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wsB[idx]? = wstk[idx]?)
    (hpresZ : ∀ idx, idx < qB.toNat ∨ endv.toNat ≤ idx → wsZ[idx]? = wsB[idx]?)
    (hprefB : DenseWatchSliceOk F_cur cv al arB wsB unit offv.toNat (qB.toNat - offv.toNat)) :
    DenseWatchesInv F_cur cv al wl arB
      (wvec.set (2 * unit + 1) ((qB - offv).setWidth 32)) wsZ := by
  have hnsz_eq : (qB - offv).setWidth 32 = BitVec.ofNat 32 (qB.toNat - offv.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (2 ^ 64 - offv.toNat + qB.toNat) % 2 ^ 64 = qB.toNat - offv.toNat by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hprefZ : DenseWatchSliceOk F_cur cv al arB wsZ unit (watchOff wvec unit)
      (qB.toNat - offv.toNat) := by
    rw [← hoff_n]
    exact denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => h)
      (fun j hj => hpresZ _ (Or.inl (by omega))) hprefB
  rw [hnsz_eq]
  exact flush_denseWatchesInv_shrink_slice hdwC (hrefsB.trans hrefsC.symm) hunit_lt h2u1_lt
    (by omega) (by omega) (fun idx hi => by rw [hpresZ idx (by omega), houtB idx (by omega)])
    hprefZ

private theorem flush_bin_step_slices {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wsM : List (BitVec 32)} {unit off q p endN : Nat} {w0 : BitVec 32}
    (hq_lo : off ≤ q) (hq_le : q ≤ p) (hq_lt : q < wsM.length)
    (houtM : ∀ idx, idx < off ∨ p ≤ idx → wsM[idx]? = wstk[idx]?)
    (hprefM : DenseWatchSliceOk F_cur cv al ar wsM unit off (q - off))
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [unit, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrest : DenseWatchSliceOk F_cur cv al ar wsM unit (p + 1) (endN - (p + 1))) :
    let ws1 := wsM.set q w0
    (∀ idx, idx < off ∨ p + 1 ≤ idx → ws1[idx]? = wstk[idx]?) ∧
    DenseWatchSliceOk F_cur cv al ar ws1 unit off (q + 1 - off) ∧
    DenseWatchSliceOk F_cur cv al ar ws1 unit (p + 1) (endN - (p + 1)) := by
  intro ws1
  have hpref1 : DenseWatchSliceOk F_cur cv al ar ws1 unit off (q - off) :=
    denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => h)
      (fun j hj => List.getElem?_set_ne (by omega)) hprefM
  have hpref2 : DenseWatchSliceOk F_cur cv al ar ws1 unit off (q - off + 1) :=
    flush_denseWatchSliceOk_append_bin hpref1
      (by rw [show off + (q - off) = q by omega]; exact List.getElem?_set_self hq_lt)
      hbin hne hot_lt hent0
  exact ⟨fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact houtM idx (by omega),
    by simpa only [show q - off + 1 = q + 1 - off by omega] using hpref2,
    denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => h)
      (fun j _ => List.getElem?_set_ne (by omega)) hrest⟩

private theorem flush_finish_post {F0 : CNF Nat} {F_cur : List (List Nat)} {has_heap : Bool}
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1_dp vs1 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {ni nr ag wu : BitVec 64}
    {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)} {mC : Mem 64}
    (hfr1 : DensePropFrame h0 h1 vs0 vs1_dp) (hb1 : DenseHdrBounds h1)
    (hl1_arr : ArrLensOk h1 bveFlushArrs vs1) (hcw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hcl1 : h1.cur_level = 0#64) (hdm1 : h1.dense_mode ≠ 0#64)
    (hsc1_eq : h1.scratch_cap = h0.scratch_cap) (hbhi_eq : bveHeapIdx h1 = bveHeapIdx h0)
    (hscr0 : vs1.scratch_buf = vs0.scratch_buf) (har1 : vs1.arena = vs1_dp.arena)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hws_l : wstk.length = h1.wcap.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat)
    (hft0 : vs1.frame_trail = vs0.frame_trail)
    (hcoreC : FlushCoreOk has_heap F_cur h1 vs1 fl ar ws1 ss scr)
    (hdwC : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk)
    (hmC : FlushHeap hp h1 vs1 (flushFixFrame h1 vs1 R)
      ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr mC)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BveFlushFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' bveFlushArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.frame_trail = vs0.frame_trail →
      (has_heap = false → vs'.scratch_buf = vs0.scratch_buf) →
      (has_heap = true → 2048 ≤ h0.scratch_cap.toNat →
        ScrFrame vs0.scratch_buf vs'.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) ∧
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' bveFlushArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (h1.inconsistent == 0#64, ()) mC := by
  obtain ⟨hfl_l, har_l, hws1_l, hss_l, haC, hndC, hsrchC, hrefsC, hscrC⟩ := hcoreC
  have hmFin : (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆
      ArrSet (flushHdr h1 ni nr ag wu) bveFlushArrs
        (flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr) ⋆ R) mC := by
    rw [← ArrSet.congr_hdr (h := h1) (h' := flushHdr h1 ni nr ag wu) rfl, flush_arrSet_unpack]
    unfold FlushHeap flushFixFrame at hmC
    dsimp only [flushFinVs]
    simpa only [sep_assoc] using hmC
  refine hQ (h1.inconsistent == 0#64) (flushHdr h1 ni nr ag wu)
    (flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr) mC
    (flushHdr_frame hfr1 hcl1 ni nr ag wu) (flushHdr_bounds hb1 ni nr ag wu)
    (flush_arrLens_upd hl1_arr hfl_l hwv_l har_l hws_l hws1_l hws2_l hss_l hscrC.1)
    (flush_coreWitness_upd hcw1 hcl1 hdm1 haC hsrchC hdwC)
    hndC ((hrefsC.trans (by rw [har1])).trans hfr1.arena_refs) hft0
    (fun hf => (hscrC.2.1 hf).trans hscr0)
    (fun hh h2 => by
      have hokS := hscrC.2.2 hh (by rw [hsc1_eq]; exact h2)
      exact ⟨by rw [← hbhi_eq, ← hscr0]; exact hokS.1,
        by change (scr[bveHeapIdx h1]?.getD 0#32).toNat ≤ h1.cur_vars.toNat; exact hokS.2⟩)
    (fun hf => coreWitnessInv_inconsistent_unsat hcw1 fun heq => by rw [heq] at hf; simp at hf)
    hmFin

/-! ## 3. Modular Sub-Loop WP Helpers (`z`-Sentinel, Binary Push, & `k`-Mark Loops) -/

private noncomputable def flushZLoopExpr {τ : List Ty} (hp wvec_p wstk_p offv endv qB : BitVec 64)
    (unit : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide), (Arg.var p.fst, Arg.var endv, ())⟩
      fun p1 => Expr.jnz (Arg.var p1.fst)
      (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p2 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var wstk_p, Arg.var p2.fst, ())⟩ fun p3 =>
       Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p3.fst)
         (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p4 =>
          Expr.jump Js.fst (Arg.var p4.fst, ())))
      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var unit, ())⟩ fun p2 =>
       Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p3 =>
       Expr.let_ ⟨OpCode.shl i64, (Arg.var p2.fst, Arg.var p3.fst, ())⟩ fun p4 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p4.fst, Arg.imm 1, ())⟩ fun p5 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p5.fst, Arg.imm 4, ())⟩ fun p6 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var wvec_p, Arg.var p6.fst, ())⟩ fun p7 =>
       Expr.let_ ⟨OpCode.sub i64, (Arg.var qB, Arg.var offv, ())⟩ fun p8 =>
       Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p8.fst, ())⟩ fun p9 =>
       Expr.store (Arg.var p9.fst) (Arg.var p7.fst)
         (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 464, ())⟩ fun p10 =>
          Expr.load i64 (Arg.var p10.fst) fun ld =>
          Expr.let_ ⟨OpCode.sub i64, (Arg.var endv, Arg.var qB, ())⟩ fun p11 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.var p11.fst, ())⟩ fun p12 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 464, ())⟩ fun p13 =>
          Expr.store (Arg.var p12.fst) (Arg.var p13.fst)
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
              fun Js2 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1136, ())⟩ fun p14 =>
              Expr.load i64 (Arg.var p14.fst) fun ld2 =>
              Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
                (Arg.var ld2, Arg.imm 1, ())⟩ fun p15 =>
              Expr.jnz (Arg.var p15.fst)
                (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 856, ())⟩ fun p16 =>
                 Expr.load i64 (Arg.var p16.fst) fun ld3 =>
                 Expr.let_ ⟨OpCode.zext 32 64, (Arg.var unit, ())⟩ fun p17 =>
                 Expr.let_ ⟨OpCode.mul i64, (Arg.var p17.fst, Arg.imm 4, ())⟩ fun p18 =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var ld3, Arg.var p18.fst, ())⟩ fun p19 =>
                 Expr.let_ ⟨OpCode.sub i64, (Arg.var qB, Arg.var offv, ())⟩ fun p20 =>
                 Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p20.fst, ())⟩ fun p21 =>
                 Expr.store (Arg.var p21.fst) (Arg.var p19.fst) (Expr.jump Js2.fst ()))
                (Expr.jump Js2.fst ())))))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var qB, ())

private noncomputable def flushMidBreakExpr {τ : List Ty}
    (hp wvec_p wstk_p offv endv qB ui1 : BitVec 64)
    (unit : BitVec 32) (JO : Cont [i64]) : Expr Val Cont τ :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.jump JO (Arg.var ui1, ())) Blocks.nil) fun J =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 .bool (by decide), (Arg.var qB, Arg.var endv, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst) (flushZLoopExpr hp wvec_p wstk_p offv endv qB unit J.fst)
    (Expr.jump J.fst ())

private def FlushZBreakSt : Type :=
  BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

private noncomputable def FlushZBreakJoinInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop) (niB nrB agB : BitVec 64)
    (flB arB ws1B : List (BitVec 32)) (ssB : List (BitVec 64)) (scrB : List (BitVec 32)) :
    FlushZBreakSt → Mem 64 → Prop :=
  fun (wuF, wvecF, wsF, ws2F) mF =>
    wvecF.length = 4 * h1.max_vars.toNat ∧ wsF.length = h1.wcap.toNat ∧
    ws2F.length = 2 * h1.max_vars.toNat ∧
    DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat arB wvecF wsF ∧
    FlushHeap hp h1 vs1 R_fix niB nrB agB wuF flB wvecF arB wsF ws1B ws2F ssB scrB mF

private noncomputable def FlushZLoopInv (hp : BitVec 64) (h1 : FullHdr) (vs1 : ArrVals)
    (R_fix : Mem 64 → Prop) (niB nrB agB wu qB endv : BitVec 64)
    (flB wvec arB wsB ws1B ws2 : List (BitVec 32)) (ssB : List (BitVec 64))
    (scrB : List (BitVec 32)) : BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
  fun (z, wsZ) mZ =>
    qB.toNat ≤ z.toNat ∧ z.toNat ≤ endv.toNat ∧ wsZ.length = h1.wcap.toNat ∧
    (∀ idx, idx < qB.toNat ∨ endv.toNat ≤ idx → wsZ[idx]? = wsB[idx]?) ∧
    FlushHeap hp h1 vs1 R_fix niB nrB agB wu flB wvec arB wsZ ws1B ws2 ssB scrB mZ

private noncomputable def FlushZOccJoinInv (hp : BitVec 64) (h1 : FullHdr) (vs1 : ArrVals)
    (R_fix : Mem 64 → Prop) (niB nrB agB wuF : BitVec 64)
    (flB wvec1 arB wsZ ws1B : List (BitVec 32)) (ssB : List (BitVec 64))
    (scrB : List (BitVec 32)) : List (BitVec 32) → Mem 64 → Prop :=
  fun ws2F mF => ws2F.length = 2 * h1.max_vars.toNat ∧
    FlushHeap hp h1 vs1 R_fix niB nrB agB wuF flB wvec1 arB wsZ ws1B ws2F ssB scrB mF

private theorem flush_mid_break_wp {τ : List Ty} (Γ : Env) (Q : Post τ) (X : XPost)
    (hp : BitVec 64) (F_cur : List (List Nat)) (h1 : FullHdr) (vs1 : ArrVals)
    (R_fix : Mem 64 → Prop) (niB nrB agB wu offv szv endv qB ui1 : BitVec 64) (unit : BitVec 32)
    (flB wvec ar arB wstk wsB ws1B ws2 : List (BitVec 32)) (ssB : List (BitVec 64))
    (scrB : List (BitVec 32)) (mB : Mem 64) (JO : Cont [i64])
    (hwc1 : h1.wcap.toNat < 2 * 2 ^ 28) (_hmx1 : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hcv1 : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hwl1 : h1.wlen.toNat ≤ h1.wcap.toNat) (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hwsB : wsB.length = h1.wcap.toNat) (hws2_l : ws2.length = 2 * h1.max_vars.toNat)
    (hunit_lt : unit.toNat < 2 * h1.cur_vars.toNat)
    (hoff_n : offv.toNat = watchOff wvec unit.toNat) (hsz_n : szv.toNat = watchSize wvec unit.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat) (hsz_pos : 0 < szv.toNat)
    (hqB_lo : offv.toNat ≤ qB.toNat) (hqB_end : qB.toNat ≤ endv.toNat)
    (hend_wl : endv.toNat ≤ h1.wlen.toNat)
    (hdwC : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk)
    (hrefsC : arenaClauseRefs ar h1.arena_len.toNat = arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hrefsB : arenaClauseRefs arB h1.arena_len.toNat = arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hlayB : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsB)
    (houtB : ∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wsB[idx]? = wstk[idx]?)
    (hprefB : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arB wsB unit.toNat
      offv.toNat (qB.toNat - offv.toNat))
    (hmB : FlushHeap hp h1 vs1 R_fix niB nrB agB wu flB wvec arB wsB ws1B ws2 ssB scrB mB)
    (hCont : ∀ (wuF : BitVec 64) (wvecF wsF ws2F : List (BitVec 32)) (mF : Mem 64),
      wvecF.length = 4 * h1.max_vars.toNat → wsF.length = h1.wcap.toNat →
      ws2F.length = 2 * h1.max_vars.toNat →
      DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat arB wvecF wsF →
      FlushHeap hp h1 vs1 R_fix niB nrB agB wuF flB wvecF arB wsF ws1B ws2F ssB scrB mF →
      JO (ui1, ()) mF) :
    wp Γ Q X (flushMidBreakExpr hp h1.watch_vec h1.watch_stk offv endv qB ui1 unit JO) mB := by
  have h2u1_lt : 2 * unit.toNat + 1 < wvec.length := by omega
  unfold flushMidBreakExpr flushZLoopExpr
  refine wp_join_state (ts := []) (α := FlushZBreakSt) (fun _ => ())
    (FlushZBreakJoinInv hp F_cur h1 vs1 R_fix niB nrB agB flB arB ws1B ssB scrB) ?_ ?_
  · rintro _ ⟨wuF, wvecF, wsF, ws2F⟩ mF ⟨hwvF, hwsF, hws2F, hdwF, hmF⟩
    rw [Blocks.get_here, wp_jump]; exact hCont wuF wvecF wsF ws2F mF hwvF hwsF hws2F hdwF hmF
  · intro _ hJq
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
            (fun s => endv.toNat - s.1.toNat)
            (FlushZLoopInv hp h1 vs1 R_fix niB nrB agB wu qB endv flB wvec arB wsB ws1B ws2
              ssB scrB) ?_ ?_
          · intro _ hZ; rw [wp_jump]
            exact hZ (qB, wsB) mB ⟨Nat.le_refl _, hqB_end, hwsB, fun _ _ => rfl, hmB⟩
          · rintro _ ⟨z, wsZ⟩ mZ ⟨hz_lo, hz_le, hwsZ, hpresZ, hmZ⟩ hZ
            rw [Blocks.get_here]; dsimp only; have hmZ_z := flush_sep_z.mp hmZ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m1 ws1Z hws1Z _ hm1Z
                  have hz_lt : z.toNat < endv.toNat := by assumption
                  have hz1_n : (z + 1#64).toNat = z.toNat + 1 := by
                    rw [BitVec.toNat_add]; simp; omega
                  refine hZ (z + 1#64, ws1Z) m1 (by dsimp only; rw [hz1_n]; omega)
                    ⟨by rw [hz1_n]; omega, by rw [hz1_n]; omega,
                     by rw [hws1Z, List.length_set]; exact hwsZ,
                     fun idx hi => by
                       rw [hws1Z, List.getElem?_set_ne (by omega)]; exact hpresZ idx hi,
                     flush_sep_z.mpr (by simpa only [sep_assoc] using hm1Z)⟩
              · ftactic =>
                  rename_i _ wvec1 hwvec1 _ _ m2 hm2
                  have hw_eq := flushHdr_set_wu h1 niB nrB agB wu (wu + (endv - qB))
                  have hdwF := flush_shrink_post hdwC hrefsC hrefsB hunit_lt h2u1_lt hoff_n
                    (by rw [hend_n, hsz_n]) hqB_lo hqB_end (by omega) houtB hpresZ hprefB
                  refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                    (FlushZOccJoinInv hp h1 vs1 R_fix niB nrB agB (wu + (endv - qB)) flB
                      (wvec.set (2 * unit.toNat + 1) ((qB - offv).setWidth 32)) arB wsZ ws1B
                      ssB scrB) ?_ ?_
                  · rintro _ ws2F mF ⟨hws2F, hmF⟩
                    rw [Blocks.get_here, wp_jump]
                    exact hJq (wu + (endv - qB),
                      wvec.set (2 * unit.toNat + 1) ((qB - offv).setWidth 32), wsZ, ws2F) mF
                      ⟨by rw [List.length_set]; exact hwv_l, hwsZ, hws2F, hdwF, hmF⟩
                  · intro _ hJocc
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m3 ws2F hws2F _ hm3
                          refine hJocc ws2F m3 ⟨by rw [hws2F, List.length_set]; exact hws2_l, ?_⟩
                          rw [hw_eq, hwvec1] at hm3
                          exact flush_sep_z.mpr (by simpa only [sep_assoc] using hm3)
                      · ftactic =>
                          refine hJocc ws2 m2 ⟨hws2_l, ?_⟩
                          rw [hw_eq, hwvec1] at hm2
                          exact flush_sep_z.mpr (by simpa only [sep_assoc] using hm2)
      · ftactic =>
          have hqB_eq : qB.toNat = endv.toNat := congrArg BitVec.toNat (by assumption)
          exact hJq (wu, wvec, wsB, ws2) mB ⟨hwv_l, hwsB, hws2_l,
            flush_same_post hdwC hrefsC hrefsB hunit_lt hoff_n hsz_n hsz_pos hlayB
              (by simpa [hend_n] using houtB)
              (by simpa only [hqB_eq, hend_n, Nat.add_sub_cancel_left] using hprefB), hmB⟩

private noncomputable def flushHeapPushCallExpr {τ : List Ty} (hp scr_p : BitVec 64)
    (hidx v : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var hidx, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p0.fst, Arg.imm 4, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var scr_p, Arg.var p1.fst, ())⟩ fun p2 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var hidx, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var scr_p, Arg.var p.fst, ())⟩ fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
  Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
    (Arg.var hp, Arg.var p.fst, Arg.var v, ()) fun p =>
  Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p =>
  Expr.store (Arg.var p.fst) (Arg.var p2.fst) (Expr.jump J ())

private theorem flush_heap_push_call_wp {τ : List Ty} (Γ : Env)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (Q : Post τ) (X : XPost) (hp : BitVec 64) (has_heap : Bool)
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (ni nr ag wu : BitVec 64) (hidx v : BitVec 32)
    (fl wvec ar ws ws1 ws2 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) (m0 : Mem 64) (J : Cont [])
    (hb1 : DenseHdrBounds h1) (hsc1 : h1.scratch_cap.toNat < dimacsBound)
    (hhh : has_heap = true) (h2048 : 2048 ≤ h1.scratch_cap.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h1) (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hws : ws.length = h1.wcap.toNat) (hqs_l : vs1.q_stamp.length = h1.max_vars.toNat)
    (hsc_l : vs1.score.length = h1.max_vars.toNat)
    (hws1 : ws1.length = 2 * h1.max_vars.toNat)
    (hws2 : ws2.length = 2 * h1.max_vars.toNat)
    (hss : ss.length = h1.max_vars.toNat)
    (hlay : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec ws)
    (hscr : FlushScrOk has_heap h1 vs1.scratch_buf scr)
    (hm0 : FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar ws ws1 ws2 ss scr m0)
    (hCont : ∀ (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (scr' : List (BitVec 32))
      (m' : Mem 64),
      ws1'.length = 2 * h1.max_vars.toNat → ss'.length = h1.max_vars.toNat →
      FlushScrOk has_heap h1 vs1.scratch_buf scr' →
      FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar ws ws1' ws2 ss' scr' m' → J () m') :
    wp Γ Q X (flushHeapPushCallExpr hp h1.scratch_buf hidx v J) m0 := by
  have hmx1 := hb1.max_vars_lt; have hcv1 := hb1.cur_vars_le
  unfold dimacsBound at hmx1 hsc1
  have hidx_lt : hidx.toNat < scr.length := by
    rw [hscr.1, hhidx]; unfold bveHeapIdx; split <;> omega
  have hm0_s := flush_sep_scr.mp hm0; unfold flushHeapPushCallExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm0_s
      refine wp_call_of_spec _ _ (hHPush _ _ _ X ?_)
      dsimp only [elimHeapPushSpec, vals, Arg.val]
      refine ⟨flushHdr h1 ni nr ag wu, wvec, ws, vs1.q_stamp, ws1, vs1.score, ss,
        some ws2,
        array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
        array (t := i32) h1.arena ar ⋆ array (t := i32) h1.trail vs1.trail ⋆
        array (t := i32) h1.scratch_buf scr ⋆ R_fix,
        flush_heap_push_arrs hb1 hwv_l hws hqs_l hws1 hsc_l hss, hws2, hlay,
        by dsimp only [bveOccFrame]; exact flush_sep_hpush.mp hm0,
        fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 => ?_⟩
      have hbd' : hlen'.toNat ≤ h1.cur_vars.toNat := by
        apply hbd; rw [Common.bv32_setWidth64_toNat]
        have hok0 := (hscr.2.2 hhh h2048).2
        rw [← hhidx, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hok0; exact hok0
      dsimp only [bveOccFrame, flushHdr, FullHdr.set_num_irred, FullHdr.set_num_redundant,
        FullHdr.set_arena_garbage, FullHdr.set_wusable] at hm2
      have hm2_f : FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar ws ws1' ws2 ss' scr m2 := by
        unfold FlushHeap; exact flush_sep_hpush_raw.mpr hm2
      have hm2_s := flush_sep_scr.mp hm2_f; clear hm0 hm2 hm2_f
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m3 scr' hscr' _ hm3
          refine hCont ws1' ss' scr' m3 hws1' hss' ?_
            (flush_sep_scr.mpr (by simpa only [sep_assoc] using hm3))
          rw [hscr', hhidx]; exact flushScrOk_set_heap hscr hhh h2048 (by omega) hbd'

private noncomputable def flushCheckActiveExpr {τ : List Ty}
    (fl_p vals_p cv : BitVec 64) (v : BitVec 32)
    (kTrue : Cont [] → Expr Val Cont τ) (J : Cont []) : Expr Val Cont τ :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide), (Arg.var p0.fst, Arg.var cv, ())⟩ fun p1 =>
  Expr.jnz (Arg.var p1.fst)
    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p2 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p2.fst, Arg.imm 4, ())⟩ fun p3 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p3.fst, ())⟩ fun p4 =>
     Expr.load i32 (Arg.var p4.fst) fun ld =>
     Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p5 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide), (Arg.var p5.fst, Arg.imm 0, ())⟩
       fun p6 => Expr.jnz (Arg.var p6.fst)
       (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p7 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p7.fst, Arg.imm 4, ())⟩ fun p8 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p8.fst, ())⟩ fun p9 =>
        Expr.load i32 (Arg.var p9.fst) fun ld =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2, ())⟩ fun p10 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide), (Arg.var p10.fst, Arg.imm 0, ())⟩
          fun p11 => Expr.jnz (Arg.var p11.fst)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p12 =>
           Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p13 =>
           Expr.let_ ⟨OpCode.shl i64, (Arg.var p12.fst, Arg.var p13.fst, ())⟩ fun p14 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var vals_p, Arg.var p14.fst, ())⟩ fun p15 =>
           Expr.load i8 (Arg.var p15.fst) fun ld =>
           Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p16 =>
           Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p17 =>
           Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p16.fst, ())⟩ fun p18 =>
           Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
             (Arg.var p17.fst, Arg.var p18.fst, ())⟩ fun p19 =>
           Expr.jnz (Arg.var p19.fst) (kTrue Js.fst) (Expr.jump Js.fst ()))
          (Expr.jump Js.fst ()))
       (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private noncomputable def flushBinPushExpr {τ : List Ty}
    (hp fl_p vals_p scr_p cv : BitVec 64)
    (has_heap : Bool) (hidx w0 : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.jnz (Arg.var has_heap)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 928, ())⟩ fun p36 =>
     Expr.load i64 (Arg.var p36.fst) fun ld =>
     Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 .bool (by decide), (Arg.var ld, Arg.imm 2048, ())⟩
       fun p37 => Expr.jnz (Arg.var p37.fst)
       (Expr.let_ ⟨OpCode.and i32, (Arg.var w0, Arg.imm 2147483647, ())⟩ fun p38 =>
        Expr.let_ ⟨OpCode.lshr i32, (Arg.var p38.fst, Arg.imm 1, ())⟩ fun p39 =>
        flushCheckActiveExpr fl_p vals_p cv p39.fst
          (flushHeapPushCallExpr hp scr_p hidx p39.fst) J)
       (Expr.jump J ()))
    (Expr.jump J ())

private def FlushBinSt : Type :=
  List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def FlushBinJoinInv (hp : BitVec 64) (has_heap : Bool)
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop) (niM nrM agM wu : BitVec 64)
    (flM wvec arM wsB ws2 : List (BitVec 32)) : FlushBinSt → Mem 64 → Prop :=
  fun (ws1J, ssJ, scrJ) mJ =>
    ws1J.length = 2 * h1.max_vars.toNat ∧ ssJ.length = h1.max_vars.toNat ∧
    FlushScrOk has_heap h1 vs1.scratch_buf scrJ ∧
    FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM wsB ws1J ws2 ssJ scrJ mJ

private theorem flush_bin_push_wp {τ : List Ty} (Γ : Env)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (Q : Post τ) (X : XPost) (hp : BitVec 64) (has_heap : Bool)
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (niM nrM agM wu : BitVec 64) (hidx w0 : BitVec 32)
    (flM wvec arM wsB ws1M ws2 : List (BitVec 32)) (ssM : List (BitVec 64))
    (scrM : List (BitVec 32)) (m1 : Mem 64) (J : Cont [])
    (hb1 : DenseHdrBounds h1) (hsc1 : h1.scratch_cap.toNat < dimacsBound)
    (hhidx : hidx.toNat = bveHeapIdx h1)
    (hva_l : vs1.values.length = 2 * h1.max_vars.toNat)
    (hflM : flM.length = h1.max_vars.toNat) (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hwsB : wsB.length = h1.wcap.toNat) (hqs_l : vs1.q_stamp.length = h1.max_vars.toNat)
    (hsc_l : vs1.score.length = h1.max_vars.toNat)
    (hws1M : ws1M.length = 2 * h1.max_vars.toNat)
    (hws2M : ws2.length = 2 * h1.max_vars.toNat) (hssM : ssM.length = h1.max_vars.toNat)
    (hlayB : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsB)
    (hscrM : FlushScrOk has_heap h1 vs1.scratch_buf scrM)
    (hm1 : FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM wsB ws1M ws2 ssM scrM m1)
    (hCont : ∀ (ws1J : List (BitVec 32)) (ssJ : List (BitVec 64)) (scrJ : List (BitVec 32))
      (mJ : Mem 64),
      ws1J.length = 2 * h1.max_vars.toNat → ssJ.length = h1.max_vars.toNat →
      FlushScrOk has_heap h1 vs1.scratch_buf scrJ →
      FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM wsB ws1J ws2 ssJ scrJ mJ → J () mJ) :
    wp Γ Q X (flushBinPushExpr hp h1.flags h1.values h1.scratch_buf h1.cur_vars
      has_heap hidx w0 J) m1 := by
  have hmx1 := hb1.max_vars_lt; have hwc1 := hb1.wcap_lt
  unfold dimacsBound at hmx1 hwc1 hsc1
  have hcv1 := hb1.cur_vars_le
  have hm1_bin := flush_sep_bin.mp hm1
  unfold flushBinPushExpr flushCheckActiveExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hhh : has_heap = true := by assumption
        have h2048 : 2048 ≤ h1.scratch_cap.toNat := by assumption
        refine wp_join_state (ts := []) (α := FlushBinSt) (fun _ => ())
          (FlushBinJoinInv hp has_heap h1 vs1 R_fix niM nrM agM wu flM wvec arM wsB ws2) ?_ ?_
        · rintro _ ⟨ws1J, ssJ, scrJ⟩ mJ ⟨h1', h2', h3', h4'⟩
          rw [Blocks.get_here, wp_jump]; exact hCont ws1J ssJ scrJ mJ h1' h2' h3' h4'
        · intro _ hJb
          sym =>
            fsteps_nogrp
            · ftactic =>
                clear hm1_bin
                exact flush_heap_push_call_wp Γ hHPush Q X hp has_heap h1 vs1 R_fix niM nrM agM wu
                  hidx _ flM wvec arM wsB ws1M ws2 ssM scrM m1 _ hb1 hsc1 hhh h2048 hhidx hwv_l hwsB
                  hqs_l hsc_l hws1M hws2M hssM hlayB hscrM hm1
                  fun ws1' ss' scr' m3 h1' h2' h3' h4' =>
                    hJb (ws1', ss', scr') m3 ⟨h1', h2', h3', h4'⟩
            · ftactic => exact hJb (ws1M, ssM, scrM) m1 ⟨hws1M, hssM, hscrM, hm1⟩
            · ftactic => exact hJb (ws1M, ssM, scrM) m1 ⟨hws1M, hssM, hscrM, hm1⟩
            · ftactic => exact hJb (ws1M, ssM, scrM) m1 ⟨hws1M, hssM, hscrM, hm1⟩
            · ftactic => exact hJb (ws1M, ssM, scrM) m1 ⟨hws1M, hssM, hscrM, hm1⟩
    · ftactic => exact hCont ws1M ssM scrM m1 hws1M hssM hscrM hm1
    · ftactic => exact hCont ws1M ssM scrM m1 hws1M hssM hscrM hm1

private noncomputable def flushKLoopExpr {τ : List Ty}
    (hp ar_p fl_p vals_p scr_p cv : BitVec 64)
    (has_heap : Bool) (hidx cr sz unit hdr : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.group (sig := [[i32]]) (fun Js_2 => Blocks.cons (fun p56 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide), (Arg.var p56.fst, Arg.var sz, ())⟩
      fun p57 => Expr.jnz (Arg.var p57.fst)
      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cr, ())⟩ fun p58 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p58.fst, Arg.imm 3, ())⟩ fun p59 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p56.fst, ())⟩ fun p60 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p59.fst, Arg.var p60.fst, ())⟩ fun p61 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p61.fst, Arg.imm 4, ())⟩ fun p62 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var ar_p, Arg.var p62.fst, ())⟩ fun p63 =>
       Expr.load i32 (Arg.var p63.fst) fun ld18 =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         Expr.let_ ⟨OpCode.add i32, (Arg.var p56.fst, Arg.imm 1, ())⟩ fun p =>
         Expr.jump Js_2.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide), (Arg.var ld18, Arg.var unit, ())⟩
         fun p64 => Expr.jnz (Arg.var p64.fst)
         (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld18, Arg.imm 1, ())⟩ fun p65 =>
          flushCheckActiveExpr fl_p vals_p cv p65.fst (fun JsA =>
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump JsA ()) Blocks.nil)
                fun JsP => Expr.jnz (Arg.var has_heap)
                  (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 928, ())⟩ fun p87 =>
                   Expr.load i64 (Arg.var p87.fst) fun ld =>
                   Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 .bool (by decide),
                     (Arg.var ld, Arg.imm 2048, ())⟩ fun p88 =>
                   Expr.jnz (Arg.var p88.fst)
                     (flushHeapPushCallExpr hp scr_p hidx p65.fst JsP.fst) (Expr.jump JsP.fst ()))
                  (Expr.jump JsP.fst ())) Blocks.nil) fun JsF =>
            Expr.let_ ⟨OpCode.and i32, (Arg.var hdr, Arg.imm 4194304, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide), (Arg.var p.fst, Arg.imm 0, ())⟩
              fun p => Expr.jnz (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p65.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p65.fst, ())⟩ fun p86 =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p86.fst, Arg.imm 4, ())⟩ fun p87 =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p87.fst, ())⟩ fun p88 =>
               Expr.load i32 (Arg.var p88.fst) fun ld =>
               Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.imm 16, ())⟩ fun p89 =>
               Expr.store (Arg.var p89.fst) (Arg.var p.fst) (Expr.jump JsF.fst ()))
              (Expr.jump JsF.fst ())) Js.fst)
         (Expr.jump Js.fst ()))
      (Expr.jump J ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private def FlushKSt : Type :=
  BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private def FlushKSSt : Type :=
  List (BitVec 32) × List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def FlushKStepInv (hp : BitVec 64) (has_heap : Bool)
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop) (ni1 nr1 ag1 wu : BitVec 64)
    (wvec ar1 wsM ws2 : List (BitVec 32)) : FlushKSSt → Mem 64 → Prop :=
  fun (flS, ws1S, ssS, scrS) mS =>
    flS.length = h1.max_vars.toNat ∧ ws1S.length = 2 * h1.max_vars.toNat ∧
    ssS.length = h1.max_vars.toNat ∧ FlushScrOk has_heap h1 vs1.scratch_buf scrS ∧
    FlushHeap hp h1 vs1 R_fix ni1 nr1 ag1 wu flS wvec ar1 wsM ws1S ws2 ssS scrS mS

private noncomputable def FlushKLoopInv (hp : BitVec 64) (has_heap : Bool)
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop) (ni1 nr1 ag1 wu : BitVec 64)
    (sz : BitVec 32) (wvec ar1 wsM ws2 : List (BitVec 32)) : FlushKSt → Mem 64 → Prop :=
  fun (k, flK, ws1K, ssK, scrK) mK =>
    k.toNat ≤ sz.toNat ∧
    FlushKStepInv hp has_heap h1 vs1 R_fix ni1 nr1 ag1 wu wvec ar1 wsM ws2
      (flK, ws1K, ssK, scrK) mK

private noncomputable def FlushKFlagInv (hp : BitVec 64) (h1 : FullHdr) (vs1 : ArrVals)
    (R_fix : Mem 64 → Prop) (ni1 nr1 ag1 wu : BitVec 64)
    (wvec ar1 wsM ws1K ws2 : List (BitVec 32)) (ssK : List (BitVec 64))
    (scrK : List (BitVec 32)) : List (BitVec 32) → Mem 64 → Prop :=
  fun flF mF => flF.length = h1.max_vars.toNat ∧
    FlushHeap hp h1 vs1 R_fix ni1 nr1 ag1 wu flF wvec ar1 wsM ws1K ws2 ssK scrK mF

private theorem flush_k_loop_wp {τ : List Ty} (Γ : Env)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (Q : Post τ) (X : XPost) (hp : BitVec 64) (has_heap : Bool)
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (ni1 nr1 ag1 wu : BitVec 64) (hidx cr sz unit hdr : BitVec 32)
    (flM wvec ar1 wsM ws1M ws2 : List (BitVec 32)) (ssM : List (BitVec 64))
    (scrM : List (BitVec 32)) (m2 : Mem 64) (J : Cont [])
    (hb1 : DenseHdrBounds h1) (hsc1 : h1.scratch_cap.toNat < dimacsBound)
    (hhidx : hidx.toNat = bveHeapIdx h1)
    (hva_l : vs1.values.length = 2 * h1.max_vars.toNat)
    (hflM : flM.length = h1.max_vars.toNat) (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (har1_l : ar1.length = h1.arena_cap.toNat) (hwsM : wsM.length = h1.wcap.toNat)
    (hqs_l : vs1.q_stamp.length = h1.max_vars.toNat)
    (hsc_l : vs1.score.length = h1.max_vars.toNat)
    (hws1M : ws1M.length = 2 * h1.max_vars.toNat)
    (hws2M : ws2.length = 2 * h1.max_vars.toNat) (hssM : ssM.length = h1.max_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz.toNat ≤ ar1.length)
    (hlayM : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)
    (hscrM : FlushScrOk has_heap h1 vs1.scratch_buf scrM)
    (hm2 : FlushHeap hp h1 vs1 R_fix ni1 nr1 ag1 wu flM wvec ar1 wsM ws1M ws2 ssM scrM m2)
    (hCont : ∀ (flK ws1K : List (BitVec 32)) (ssK : List (BitVec 64)) (scrK : List (BitVec 32))
      (mK : Mem 64),
      flK.length = h1.max_vars.toNat → ws1K.length = 2 * h1.max_vars.toNat →
      ssK.length = h1.max_vars.toNat → FlushScrOk has_heap h1 vs1.scratch_buf scrK →
      FlushHeap hp h1 vs1 R_fix ni1 nr1 ag1 wu flK wvec ar1 wsM ws1K ws2 ssK scrK mK → J () mK) :
    wp Γ Q X (flushKLoopExpr hp h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars
      has_heap hidx cr sz unit hdr J) m2 := by
  have hmx1 := hb1.max_vars_lt; have hac1 := hb1.arena_cap_lt; have hwc1 := hb1.wcap_lt
  unfold dimacsBound at hmx1 hac1 hwc1 hsc1
  have hcv1 := hb1.cur_vars_le
  unfold flushKLoopExpr flushCheckActiveExpr
  refine wp_while_state1 (t := i32) (α := FlushKSt) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat)
    (FlushKLoopInv hp has_heap h1 vs1 R_fix ni1 nr1 ag1 wu sz wvec ar1 wsM ws2) ?_ ?_
  · intro _ hK
    sym =>
      fsteps_nogrp
      ftactic => exact hK (0#32, flM, ws1M, ssM, scrM) m2 ⟨by simp, hflM, hws1M, hssM, hscrM, hm2⟩
  · rintro _ ⟨k, flK, ws1K, ssK, scrK⟩ mK ⟨hk_le, hflK, hws1K, hssK, hscrK, hmK⟩ hK
    rw [Blocks.get_here]; dsimp only; have hmK_k := flush_sep_k.mp hmK
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have hS0 : FlushKStepInv hp has_heap h1 vs1 R_fix ni1 nr1 ag1 wu wvec ar1 wsM ws2
              (flK, ws1K, ssK, scrK) mK := ⟨hflK, hws1K, hssK, hscrK, hmK⟩
          refine wp_join_state (ts := []) (α := FlushKSSt) (fun _ => ())
            (FlushKStepInv hp has_heap h1 vs1 R_fix ni1 nr1 ag1 wu wvec ar1 wsM ws2) ?_ ?_
          · rintro _ ⟨flS, ws1S, ssS, scrS⟩ mS ⟨h1', h2', h3', h4', h5'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hK (k + 1#32, flS, ws1S, ssS, scrS) mS (by dsimp only; rw [hk1_n]; omega)
                  ⟨by rw [hk1_n]; omega, h1', h2', h3', h4', h5'⟩
          · intro _ hJs
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state (ts := []) (α := FlushKSSt) (fun _ => ())
                    (FlushKStepInv hp has_heap h1 vs1 R_fix ni1 nr1 ag1 wu wvec ar1 wsM ws2) ?_ ?_
                  · rintro _ st mS hinv
                    rw [Blocks.get_here, wp_jump]; exact hJs st mS hinv
                  · intro _ hJu
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                            (FlushKFlagInv hp h1 vs1 R_fix ni1 nr1 ag1 wu wvec ar1 wsM ws1K ws2
                              ssK scrK) ?_ ?_
                          · rintro _ flF mF ⟨hflF, hmF⟩
                            rw [Blocks.get_here]; dsimp only; have hmF_k := flush_sep_k.mp hmF
                            refine wp_join_state (ts := []) (α := FlushKSSt) (fun _ => ())
                              (FlushKStepInv hp has_heap h1 vs1 R_fix ni1 nr1 ag1 wu wvec ar1
                                wsM ws2) ?_ ?_
                            · rintro _ st mS hinv
                              rw [Blocks.get_here, wp_jump]; exact hJu st mS hinv
                            · intro _ hJp
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hhh : has_heap = true := by assumption
                                    have h2048 : 2048 ≤ h1.scratch_cap.toNat := by assumption
                                    clear hmF_k
                                    exact flush_heap_push_call_wp Γ hHPush Q X hp has_heap h1 vs1
                                      R_fix ni1 nr1 ag1 wu hidx _ flF wvec ar1 wsM ws1K ws2 ssK
                                      scrK mF _ hb1 hsc1 hhh h2048 hhidx hwv_l hwsM hqs_l hsc_l
                                      hws1K hws2M hssK hlayM hscrK hmF
                                      fun ws1' ss' scr' m4 h1' h2' h3' h4' =>
                                        hJp (flF, ws1', ss', scr') m4 ⟨hflF, h1', h2', h3', h4'⟩
                                · ftactic =>
                                    exact hJp (flF, ws1K, ssK, scrK) mF
                                      ⟨hflF, hws1K, hssK, hscrK, hmF⟩
                                · ftactic =>
                                    exact hJp (flF, ws1K, ssK, scrK) mF
                                      ⟨hflF, hws1K, hssK, hscrK, hmF⟩
                          · intro _ hJf
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i mF flF hflF _ hmF
                                  exact hJf flF mF ⟨by rw [hflF, List.length_set]; exact hflK,
                                    flush_sep_k.mpr (by simpa only [sep_assoc] using hmF)⟩
                              · ftactic => exact hJf flK mK ⟨hflK, hmK⟩
                      · ftactic => exact hJu (flK, ws1K, ssK, scrK) mK hS0
                      · ftactic => exact hJu (flK, ws1K, ssK, scrK) mK hS0
                      · ftactic => exact hJu (flK, ws1K, ssK, scrK) mK hS0
                      · ftactic => exact hJu (flK, ws1K, ssK, scrK) mK hS0
              · ftactic => exact hJs (flK, ws1K, ssK, scrK) mK hS0
      · ftactic => exact hCont flK ws1K ssK scrK mK hflK hws1K hssK hscrK hmK

private noncomputable def flushLargeGarbExpr {τ : List Ty}
    (hp ar_p fl_p vals_p scr_p cv p1 q : BitVec 64)
    (has_heap : Bool) (hidx cr unit : BitVec 32) (JM : Cont [i64, i64]) : Expr Val Cont τ :=
  Expr.load i32 (Arg.var (ar_p + BitVec.setWidth 64 cr * 4#64)) fun ld_15 =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.jump JM (Arg.var (p1 + 1#64), Arg.var q, ())) Blocks.nil) fun J =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_15, Arg.imm 524288, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide), (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
       (Arg.var hp, Arg.var ld_15, ()) fun _ =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cr, ())⟩ fun p_43 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var p_43.fst, Arg.imm 2, ())⟩ fun p_44 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p_44.fst, Arg.imm 4, ())⟩ fun p_45 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var ar_p, Arg.var p_45.fst, ())⟩ fun p_46 =>
     Expr.load i32 (Arg.var p_46.fst) fun ld_16 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cr, ())⟩ fun p_47 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p_47.fst, Arg.imm 4, ())⟩ fun p_48 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var ar_p, Arg.var p_48.fst, ())⟩ fun p_49 =>
     Expr.let_ ⟨OpCode.or i32, (Arg.var ld_15, Arg.imm 524288, ())⟩ fun p_50 =>
     Expr.store (Arg.var p_50.fst) (Arg.var p_49.fst)
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_51 =>
        Expr.load i64 (Arg.var p_51.fst) fun ld_17 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var ld_17, Arg.imm 3, ())⟩ fun p_52 =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_16, ())⟩ fun p_53 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var p_52.fst, Arg.var p_53.fst, ())⟩ fun p_54 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_55 =>
        Expr.store (Arg.var p_54.fst) (Arg.var p_55.fst)
          (flushKLoopExpr hp ar_p fl_p vals_p scr_p cv has_heap hidx cr ld_16 unit ld_15 J.fst)))
    (Expr.jump J.fst ())

private def FlushLSt : Type :=
  BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def FlushLargeJoinInv (hp : BitVec 64) (has_heap : Bool)
    (F_cur : List (List Nat)) (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (wu : BitVec 64) (unit : BitVec 32) (wvec wsM ws2 : List (BitVec 32))
    (off1 p2 rem1 rem2 : Nat) : FlushLSt → Mem 64 → Prop :=
  fun (niL, nrL, agL, flL, arL, ws1L, ssL, scrL) mL =>
    FlushCoreOk has_heap F_cur h1 vs1 flL arL ws1L ssL scrL ∧
    DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arL wsM unit.toNat off1 rem1 ∧
    DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arL wsM unit.toNat p2 rem2 ∧
    FlushHeap hp h1 vs1 R_fix niL nrL agL wu flL wvec arL wsM ws1L ws2 ssL scrL mL

private theorem flush_large_garb_wp {τ : List Ty} (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (Q : Post τ) (X : XPost) (hp : BitVec 64) (has_heap : Bool)
    (F_cur : List (List Nat)) (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (niM nrM agM wu p1 q : BitVec 64) (hidx cr unit : BitVec 32)
    (flM wvec arM wsM ws1M ws2 : List (BitVec 32)) (ssM : List (BitVec 64))
    (scrM : List (BitVec 32)) (mM : Mem 64) (JM : Cont [i64, i64]) (off1 p2 rem1 rem2 : Nat)
    (hb1 : DenseHdrBounds h1) (hsc1 : h1.scratch_cap.toNat < dimacsBound)
    (hhidx : hidx.toNat = bveHeapIdx h1)
    (hva_l : vs1.values.length = 2 * h1.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hwsM : wsM.length = h1.wcap.toNat)
    (hqs_l : vs1.q_stamp.length = h1.max_vars.toNat) (hsc_l : vs1.score.length = h1.max_vars.toNat)
    (hws2M : ws2.length = 2 * h1.max_vars.toNat)
    (hcoreM : FlushCoreOk has_heap F_cur h1 vs1 flM arM ws1M ssM scrM)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs arM h1.arena_len.toNat)
    (hlayM : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)
    (hprefM : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arM wsM unit.toNat
      off1 rem1)
    (hsufM : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arM wsM unit.toNat
      p2 rem2)
    (hmM : FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM wsM ws1M ws2 ssM scrM mM)
    (hCont : ∀ (niL nrL agL : BitVec 64) (flL arL ws1L : List (BitVec 32))
      (ssL : List (BitVec 64)) (scrL : List (BitVec 32)) (mL : Mem 64),
      FlushCoreOk has_heap F_cur h1 vs1 flL arL ws1L ssL scrL →
      DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arL wsM unit.toNat off1 rem1 →
      DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arL wsM unit.toNat p2 rem2 →
      FlushHeap hp h1 vs1 R_fix niL nrL agL wu flL wvec arL wsM ws1L ws2 ssL scrL mL →
      JM (p1 + 1#64, q, ()) mL) :
    wp Γ Q X (flushLargeGarbExpr hp h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars p1 q
      has_heap hidx cr unit JM) mM := by
  obtain ⟨hflM, harM, hws1M, hssM, haM, hndM, hsrchM, hrefsM, hscrM⟩ := hcoreM
  have hac1 := hb1.arena_cap_lt; have hal1 := hb1.arena_len_le
  unfold dimacsBound at hac1
  have hwf := haM.refs_wf cr.toNat hcr_ref
  have hcr_ar : cr.toNat < arM.length := by omega
  have hcr2_ar : cr.toNat + 2 < arM.length := by omega
  have hsz_bd : cr.toNat + 3 + (arM[cr.toNat + 2]).toNat ≤ arM.length := by
    have hsz0 : arenaClauseSize arM cr.toNat = (arM[cr.toNat + 2]).toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
    omega
  have hmM_ha := flush_sep_ha.mp hmM; unfold flushLargeGarbExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := []) (α := FlushLSt) (fun _ => ())
        (FlushLargeJoinInv hp has_heap F_cur h1 vs1 R_fix wu unit wvec wsM ws2
          off1 p2 rem1 rem2) ?_ ?_
      · rintro _ ⟨niL, nrL, agL, flL, arL, ws1L, ssL, scrL⟩ mL ⟨h1', h2', h3', h4'⟩
        rw [Blocks.get_here, wp_jump]
        exact hCont niL nrL agL flL arL ws1L ssL scrL mL h1' h2' h3' h4'
      · intro _ hJl
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hmM_ha
              refine wp_call_of_spec _ _ (hDec _ _ _ X ?_)
              dsimp only [decClauseCountSpec, vals, Arg.val]
              refine ⟨flushHdr h1 niM nrM agM wu, _,
                by unfold FlushHeap at hmM; simpa only [sep_assoc] using hmM,
                fun m1 hm1 => ?_⟩
              obtain ⟨ni1, nr1, hdec_eq⟩ :=
                flushHdr_decClauseCount h1 niM nrM agM wu (arM[cr.toNat])
              rw [hdec_eq] at hm1
              have hm1_f : FlushHeap hp h1 vs1 R_fix ni1 nr1 agM wu flM wvec arM wsM ws1M ws2 ssM
                  scrM m1 := by
                unfold FlushHeap; simpa only [sep_assoc] using hm1
              have hm1_ha := flush_sep_ha.mp hm1_f
              clear hmM hm1 hm1_f
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ ar1 har1 _ _ m2 hm2
                  have har1_eq : ar1 =
                      arM.set cr.toNat (arM[cr.toNat]?.getD 0#32 ||| 0x00080000#32) := by
                    rw [har1, List.getElem?_eq_getElem hcr_ar, Option.getD_some]
                  obtain ⟨har1_l, ha1, hnd1, hsrch1, hrefs1, hpref1, hsuf1⟩ :=
                    flush_mark_garb_inv (by omega) haM hndM hsrchM hrefsM hcr_ref hprefM hsufM
                  rw [← har1_eq] at har1_l ha1 hnd1 hsrch1 hrefs1 hpref1 hsuf1
                  have hm2' : FlushHeap hp h1 vs1 R_fix ni1 nr1
                      (agM + 3#64 + (arM[cr.toNat + 2]).setWidth 64) wu flM wvec ar1 wsM ws1M ws2
                      ssM scrM m2 := by
                    rw [flushHdr_set_ag] at hm2
                    exact flush_sep_ha.mpr (by simpa only [sep_assoc] using hm2)
                  clear hm1_ha hm2
                  exact flush_k_loop_wp Γ hHPush Q X hp has_heap h1 vs1 R_fix ni1 nr1
                    (agM + 3#64 + (arM[cr.toNat + 2]).setWidth 64) wu hidx cr
                    (arM[cr.toNat + 2]) unit (arM[cr.toNat]) flM wvec ar1 wsM ws1M ws2 ssM scrM
                    m2 _ hb1 hsc1 hhidx hva_l hflM hwv_l (by rw [har1_l]; exact harM) hwsM hqs_l
                    hsc_l hws1M hws2M hssM (by rw [har1_l]; exact hsz_bd) hlayM hscrM hm2'
                    fun flK ws1K ssK scrK mK h1' h2' h3' h4' h5' =>
                      hJl (ni1, nr1, agM + 3#64 + (arM[cr.toNat + 2]).setWidth 64,
                        flK, ar1, ws1K, ssK, scrK) mK
                        ⟨⟨h1', by rw [har1_l]; exact harM, h2', h3', ha1, hnd1, hsrch1, hrefs1,
                          h4'⟩, hpref1, hsuf1, h5'⟩
          · ftactic =>
              exact hJl (niM, nrM, agM, flM, arM, ws1M, ssM, scrM) mM
                ⟨⟨hflM, harM, hws1M, hssM, haM, hndM, hsrchM, hrefsM, hscrM⟩, hprefM, hsufM, hmM⟩

private theorem flush_mid_p_lt {wvec : List (BitVec 32)} {unit : Nat} {offv szv endv p : BitVec 64}
    (h2u : 2 * unit < wvec.length) (h2u1 : 2 * unit + 1 < wvec.length)
    (hoff : offv.toNat = watchOff wvec unit) (hsz : szv.toNat = watchSize wvec unit)
    (hend : endv.toNat = offv.toNat + szv.toNat)
    (hc : p.toNat < wvec[2 * unit].toNat + wvec[2 * unit + 1].toNat) : p.toNat < endv.toNat := by
  rw [hend, hoff, hsz]; unfold watchOff watchSize
  rw [List.getElem?_eq_getElem h2u, List.getElem?_eq_getElem h2u1]; simpa using hc

private theorem flush_mid_occ_inv {F_cur : List (List Nat)} {cv al unit p endN : Nat}
    {ar ws : List (BitVec 32)}
    (hp_lt : p < endN) (hp_ws : p < ws.length)
    (hnb0 : (ws[p] &&& 0x80000000#32) = 0#32)
    (hsuf : DenseWatchSliceOk F_cur cv al ar ws unit p (endN - p)) :
    ∃ cr, p + 2 ≤ endN ∧ ws[p + 1]? = some cr ∧ cr.toNat ∈ arenaClauseRefs ar al ∧
      DenseWatchSliceOk F_cur cv al ar ws unit (p + 2) (endN - (p + 2)) := by
  generalize hrem_eq : endN - p = rem at hsuf
  cases hsuf with
  | empty => omega
  | @bin _ _ _ hp0 hbin _ _ _ _ =>
    rw [List.getElem?_eq_getElem hp_ws] at hp0
    have := Option.some.inj hp0; subst this; exact absurd hnb0 hbin
  | @occ _ rem2 _ cr _ hp1 _ _ _ href hrest =>
    exact ⟨cr, by omega, hp1, href, by simpa only [show endN - (p + 2) = rem2 by omega] using hrest⟩

/-! ## 4. Main WP Proof for `kissat_bve_flush_units_while_connected` -/

private c0_subexpr_slice! flushEntrySlice from kissat_bve_flush_units_while_connected_body at
  []
  cut [kAfter at [to_jnz, jnzF]]

private c0_subexpr! flushAfterDpropSub from kissat_bve_flush_units_while_connected_body at
  [to_jnz, jnzF, to_jnz]

private c0_subexpr_slice! flushHdrLoadsSlice from flushAfterDpropSub at
  []
  cut [kAfter at [jnzT, to_group]]

private c0_subexpr! flushQendSub from flushAfterDpropSub at
  [jnzT, to_group, body 0]

private c0_subexpr_slice! flushQendLoadSlice from flushQendSub at
  []
  cut [kLoop at [to_group]]

private c0_subexpr! flushOuterLoopSub from flushQendSub at
  [to_group]

private c0_subexpr! flushOuterIterSub from flushOuterLoopSub at
  [body 0]

private c0_subexpr_slice! flushOuterIterSlice from flushOuterIterSub at
  []
  cut [kMid at [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private c0_subexpr! flushMidLoopSub from flushOuterIterSub at
  [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]

private c0_subexpr! flushMidIterSub from flushMidLoopSub at [entry, body 0]

private c0_subexpr_slice! flushMidIterSlice from flushMidIterSub at
  []
  cut [kBinPush at [to_jnz, jnzT, to_jnz, jnzT, to_group],
       kLarge at [to_jnz, jnzT, to_jnz, jnzF]]

private c0_subexpr! flushMidLargeSub from flushMidIterSub at
  [to_jnz, jnzT, to_jnz, jnzF]

private def FlushMSt : Type :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def FlushMidLoopInv (hp : BitVec 64) (has_heap : Bool)
    (F_cur : List (List Nat)) (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (wu offv endv : BitVec 64) (unit : BitVec 32) (wvec wstk ws2 : List (BitVec 32)) :
    FlushMSt → Mem 64 → Prop :=
  fun (p, q, niM, nrM, agM, flM, arM, wsM, ws1M, ssM, scrM) mM =>
    offv.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧
    p.toNat ≤ endv.toNat ∧ wsM.length = h1.wcap.toNat ∧
    FlushCoreOk has_heap F_cur h1 vs1 flM arM ws1M ssM scrM ∧
    WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM ∧
    (∀ idx, idx < offv.toNat ∨ p.toNat ≤ idx → wsM[idx]? = wstk[idx]?) ∧
    DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
      arM wsM unit.toNat offv.toNat (q.toNat - offv.toNat) ∧
    DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
      arM wsM unit.toNat p.toNat (endv.toNat - p.toNat) ∧
    FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM wsM ws1M ws2 ssM scrM mM

private noncomputable def FlushMidBrkInv (hp : BitVec 64) (has_heap : Bool)
    (F_cur : List (List Nat)) (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (wu offv endv : BitVec 64) (unit : BitVec 32) (wvec wstk ws2 : List (BitVec 32)) :
    FlushMSt → Mem 64 → Prop :=
  fun s mB =>
    s.1.toNat = endv.toNat ∧
    FlushMidLoopInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2 s mB

private def FlushOSt : Type :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 64) × List (BitVec 32)

private noncomputable def FlushOuterLoopInv (hp : BitVec 64) (has_heap : Bool)
    (F_cur : List (List Nat)) (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop) :
    FlushOSt → Mem 64 → Prop :=
  fun (ui, ni, nr, ag, wu, fl, wvec, ar, wstk, ws1, ws2, ss, scr) mC =>
    ui.toNat ≤ h1.trail_end.toNat ∧ wvec.length = 4 * h1.max_vars.toNat ∧
    wstk.length = h1.wcap.toNat ∧ ws2.length = 2 * h1.max_vars.toNat ∧
    FlushCoreOk has_heap F_cur h1 vs1 fl ar ws1 ss scr ∧
    DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk ∧
    FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr mC

private theorem flush_entry_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kAfter : BitVec 64 → Expr Val Cont [.bool]}
    (hm0 : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hge : h0.trail_end.toNat ≤ h0.propagated.toNat → Q (h0.inconsistent == 0#64, ()) m)
    (hlt : h0.propagated.toNat < h0.trail_end.toNat → wp Γ Q X (kAfter h0.propagated) m) :
    wp Γ Q X (flushEntrySlice hp kAfter) m := by
  unfold flushEntrySlice
  sym =>
    fsteps_nogrp
    · ftactic => assumption
    · ftactic =>
        have hn : ¬h0.trail_end.toNat ≤ h0.propagated.toNat := by assumption
        exact hlt (by omega)

private theorem flush_hdr_loads_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {ok1 : Bool} {h1 : FullHdr} {R_hdr : Mem 64 → Prop} {m1 : Mem 64}
    {kAfter : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hm1 : (Eq (h1.At hp) ⋆ R_hdr) m1)
    (hf : ok1 = false → Q (false, ()) m1)
    (hk : ok1 = true → wp Γ Q X (kAfter h1.trail h1.watch_vec h1.watch_stk h1.arena h1.flags
      h1.values h1.scratch_buf h1.cur_vars) m1) :
    wp Γ Q X (flushHdrLoadsSlice hp ok1 kAfter) m1 := by
  unfold flushHdrLoadsSlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hk (by assumption)
    · ftactic => assumption

private theorem flush_qend_load_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h1 : FullHdr} {R_hdr : Mem 64 → Prop} {m1 : Mem 64}
    {kLoop : BitVec 64 → Expr Val Cont [.bool]}
    (hm1 : (Eq (h1.At hp) ⋆ R_hdr) m1)
    (hk : wp Γ Q X (kLoop h1.trail_end) m1) :
    wp Γ Q X (flushQendLoadSlice hp kLoop) m1 := by
  unfold flushQendLoadSlice
  sym => fsteps_nogrp; ftactic => exact hk

private theorem flush_outer_iter_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp ui : BitVec 64} {h1 : FullHdr} {ni nr ag wu : BitVec 64}
    {trl wvec : List (BitVec 32)} {R_oi : Mem 64 → Prop} {mC : Mem 64}
    {JO : Cont [i64]}
    {kMid : BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hb1 : DenseHdrBounds h1)
    (htr_l : trl.length = h1.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hui_le : ui.toNat ≤ h1.trail_end.toNat)
    (_hlay : ∀ u < 2 * h1.cur_vars.toNat, watchOff wvec u + watchSize wvec u ≤ h1.wlen.toNat)
    (hmC : (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆ array (t := i32) h1.watch_vec wvec ⋆
      array (t := i32) h1.trail trl ⋆ R_oi) mC)
    (hskip : ui.toNat < h1.trail_end.toNat → JO (ui + 1#64, ()) mC)
    (hdone : ui.toNat = h1.trail_end.toNat → Q (h1.inconsistent == 0#64, ()) mC)
    (hmid : ∀ (_hui_lt : ui.toNat < h1.trail_end.toNat) (hui_tr : ui.toNat < trl.length),
      (trl[ui.toNat]'hui_tr).toNat < 2 * h1.cur_vars.toNat →
      ∀ (h2u : 2 * (trl[ui.toNat]'hui_tr).toNat < wvec.length)
        (h2u1 : 2 * (trl[ui.toNat]'hui_tr).toNat + 1 < wvec.length),
        ¬BitVec.setWidth 64 (wvec[2 * (trl[ui.toNat]'hui_tr).toNat]'h2u) =
          BitVec.setWidth 64 (wvec[2 * (trl[ui.toNat]'hui_tr).toNat]'h2u) +
            BitVec.setWidth 64 (wvec[2 * (trl[ui.toNat]'hui_tr).toNat + 1]'h2u1) →
        wp Γ Q X (kMid (trl[ui.toNat]'hui_tr) (ui + 1#64)
          (BitVec.setWidth 64 (wvec[2 * (trl[ui.toNat]'hui_tr).toNat]'h2u))
          (BitVec.setWidth 64 (wvec[2 * (trl[ui.toNat]'hui_tr).toNat]'h2u) +
            BitVec.setWidth 64 (wvec[2 * (trl[ui.toNat]'hui_tr).toNat + 1]'h2u1))) mC) :
    wp Γ Q X (flushOuterIterSlice hp h1.trail h1.watch_vec h1.cur_vars h1.trail_end (JO, ()) ui
      kMid) mC := by
  unfold flushOuterIterSlice
  have hmx1 := hb1.max_vars_lt; have hwc1 := hb1.wcap_lt
  unfold dimacsBound at hmx1 hwc1
  have hcv1 := hb1.cur_vars_le; have hwl1 := hb1.wlen_le; have hte1_le := hb1.trail_end_le
  sym =>
    fsteps_nogrp
    · ftactic => assumption
    · ftactic => assumption
    · ftactic =>
        have hui_lt : ui.toNat < h1.trail_end.toNat := by assumption
        have hui_tr : ui.toNat < trl.length := by omega
        have hunit_lt : (trl[ui.toNat]'hui_tr).toNat < 2 * h1.cur_vars.toNat := by assumption
        have h2u_lt : 2 * (trl[ui.toNat]'hui_tr).toNat < wvec.length := by omega
        have h2u1_lt : 2 * (trl[ui.toNat]'hui_tr).toNat + 1 < wvec.length := by omega
        exact hmid hui_lt hui_tr hunit_lt h2u_lt h2u1_lt (by assumption)
    · ftactic =>
        have hge : ¬ui.toNat < h1.trail_end.toNat := by assumption
        omega

private theorem flush_mid_iter_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {wstk_p endv p q : BitVec 64} {wsM : List (BitVec 32)}
    {R_ws : Mem 64 → Prop} {mM : Mem 64} {JB : Cont [i64, i64]}
    {kBinPush : BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    {kLarge : BitVec 64 → Expr Val Cont [.bool]}
    (hq_le : q.toNat ≤ p.toNat) (hend_ws : endv.toNat ≤ wsM.length)
    (_hws_ub : wsM.length < 2 ^ 30)
    (hm_ws : (array (t := i32) wstk_p wsM ⋆ R_ws) mM)
    (hEnd : ¬p.toNat < endv.toNat → JB (p, q, ()) mM)
    (hBin : p.toNat < endv.toNat → ∀ (hp_ws : p.toNat < wsM.length),
      q.toNat < wsM.length → ∀ (ws1_b : List (BitVec 32)) (m1 : Mem 64),
        ws1_b = wsM.set q.toNat (wsM[p.toNat]'hp_ws) →
        (wsM[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 →
        (array (t := i32) wstk_p ws1_b ⋆ R_ws) m1 →
        wp Γ Q X (kBinPush (wsM[p.toNat]'hp_ws) (p + 1#64) (q + 1#64)) m1)
    (hLarge : p.toNat < endv.toNat → ∀ (hp_ws : p.toNat < wsM.length),
      (wsM[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 →
      wp Γ Q X (kLarge (p + 1#64)) mM) :
    wp Γ Q X (flushMidIterSlice wstk_p endv (JB, ()) p q kBinPush kLarge) mM := by
  unfold flushMidIterSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 ws1_b hws1_b _ hm1_b
        have hp_lt : p.toNat < endv.toNat := by assumption
        have hp_ws : p.toNat < wsM.length := by omega
        have hq_ws : q.toNat < wsM.length := by omega
        have hbin0 : (wsM[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 :=
          fun heq => (by assumption :
            ¬(wsM[p.toNat] &&& 2147483648) = 0) (by simpa using heq)
        exact hBin hp_lt hp_ws hq_ws ws1_b m1 hws1_b hbin0 hm1_b
    · ftactic =>
        have hp_lt : p.toNat < endv.toNat := by assumption
        have hp_ws : p.toNat < wsM.length := by omega
        have hnb0 : (wsM[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by
          simpa using (by assumption : (wsM[p.toNat] &&& 2147483648) = 0)
        exact hLarge hp_lt hp_ws hnb0
    · ftactic => assumption

private theorem flush_mid_large_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    {hp : BitVec 64} {has_heap : Bool} {F_cur : List (List Nat)}
    {h1 : FullHdr} {vs1 : ArrVals} {R_fix : Mem 64 → Prop}
    {wu offv endv p q niM nrM agM : BitVec 64} {hidx unit : BitVec 32}
    {flM wvec arM wstk wsM ws1M ws2 : List (BitVec 32)} {ssM : List (BitVec 64)}
    {scrM : List (BitVec 32)} {mM : Mem 64} {JB JM : Cont [i64, i64]}
    (hb1 : DenseHdrBounds h1) (hsc1 : h1.scratch_cap.toNat < dimacsBound)
    (hhidx : hidx.toNat = bveHeapIdx h1)
    (hva_l : vs1.values.length = 2 * h1.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hqs_l1 : vs1.q_stamp.length = h1.max_vars.toNat)
    (hsc_l1 : vs1.score.length = h1.max_vars.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat)
    (hend_wl : endv.toNat ≤ h1.wlen.toNat)
    (hp_lt : p.toNat < endv.toNat) (hp_ws : p.toNat < wsM.length)
    (hnb0 : (wsM[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32)
    (hq_lo : offv.toNat ≤ q.toNat) (hq_le : q.toNat ≤ p.toNat)
    (hwsM : wsM.length = h1.wcap.toNat)
    (hcoreM : FlushCoreOk has_heap F_cur h1 vs1 flM arM ws1M ssM scrM)
    (hlayM : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)
    (houtM : ∀ idx, idx < offv.toNat ∨ p.toNat ≤ idx → wsM[idx]? = wstk[idx]?)
    (hprefM : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
      arM wsM unit.toNat offv.toNat (q.toNat - offv.toNat))
    (hsufM : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
      arM wsM unit.toNat p.toNat (endv.toNat - p.toNat))
    (hmM : FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM wsM ws1M ws2 ssM scrM mM)
    (hM : ∀ (s : FlushMSt) (m' : Mem 64),
      endv.toNat - s.1.toNat < endv.toNat - p.toNat →
      FlushMidLoopInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2 s m' →
      JM (s.1, s.2.1, ()) m') :
    wp Γ Q X (flushMidLargeSub hp has_heap h1.watch_stk h1.arena h1.flags h1.values
      h1.scratch_buf h1.cur_vars hidx unit endv (JB, ()) (JM, ()) q (p + 1#64)) mM := by
  unfold flushMidLargeSub
  have hwc1 := hb1.wcap_lt; unfold dimacsBound at hwc1
  have hwl1 := hb1.wlen_le
  have hm_ws : (array (t := i32) h1.watch_stk wsM ⋆
      (Eq ((flushHdr h1 niM nrM agM wu).At hp) ⋆ array (t := i32) h1.watch_vec wvec ⋆
        array (t := i32) h1.trail vs1.trail ⋆
        (array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags flM ⋆
          array (t := i32) h1.arena arM ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
          array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1M ⋆
          array64 h1.sim_sig ssM ⋆ array (t := i32) h1.scratch_buf scrM ⋆
          array (t := i32) h1.work_stk2 ws2 ⋆ R_fix))) mM :=
    sep_cast (flush_sep_main.mp hmM) (by ac_rfl)
  obtain ⟨cr, hp2_le, hp1, href, hrest2'⟩ := flush_mid_occ_inv hp_lt hp_ws hnb0 hsufM
  have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hp1_ws : p.toNat + 1 < wsM.length := by omega
  have hp1_ws' : (p + 1#64).toNat < wsM.length := by rw [hp1_n]; exact hp1_ws
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hm_ws
        have hcr_eq : wsM[p.toNat + 1] = cr := by
          rw [List.getElem?_eq_getElem hp1_ws] at hp1; exact Option.some.inj hp1
        have hp2_n : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
        have hrest2 : DenseWatchSliceOk F_cur h1.cur_vars.toNat
            h1.arena_len.toNat arM wsM unit.toNat (p + 1#64 + 1#64).toNat
            (endv.toNat - (p + 1#64 + 1#64).toNat) := by
          rw [hp2_n]; exact hrest2'
        exact flush_large_garb_wp (τ := [.bool]) Γ hDec hHPush Q X
          hp has_heap F_cur h1 vs1 R_fix niM nrM agM wu (p + 1#64) q hidx wsM[p.toNat + 1] unit
          flM wvec arM wsM ws1M ws2 ssM scrM mM _ offv.toNat (p + 1#64 + 1#64).toNat
          (q.toNat - offv.toNat) (endv.toNat - (p + 1#64 + 1#64).toNat) hb1 hsc1 hhidx hva_l hwv_l
          hwsM hqs_l1 hsc_l1 hws2_l hcoreM (by rw [hcr_eq]; exact href) hlayM hprefM hrest2 hmM
          fun niL nrL agL flL arL ws1L ssL scrL mL hcoreL hprefL hsufL hmL =>
            hM (p + 1#64 + 1#64, q, niL, nrL, agL, flL, arL, wsM, ws1L, ssL, scrL) mL
              (by dsimp only; rw [hp2_n]; omega)
              ⟨hq_lo, by rw [hp2_n]; omega, by rw [hp2_n]; omega, hwsM, hcoreL, hlayM,
               fun idx hi => houtM idx (by rw [hp2_n] at hi; omega), hprefL, hsufL, hmL⟩

private theorem flush_mid_iter_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    {hp : BitVec 64} {has_heap : Bool} {F_cur : List (List Nat)}
    {h1 : FullHdr} {vs1 : ArrVals} {R_fix : Mem 64 → Prop}
    {wu offv szv endv p q niM nrM agM : BitVec 64} {hidx unit : BitVec 32}
    {flM wvec arM wstk wsM ws1M ws2 : List (BitVec 32)} {ssM : List (BitVec 64)}
    {scrM : List (BitVec 32)} {mM : Mem 64} {JB JM : Cont [i64, i64]}
    (hb1 : DenseHdrBounds h1) (hsc1 : h1.scratch_cap.toNat < dimacsBound)
    (hhidx : hidx.toNat = bveHeapIdx h1)
    (hva_l : vs1.values.length = 2 * h1.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hqs_l1 : vs1.q_stamp.length = h1.max_vars.toNat)
    (hsc_l1 : vs1.score.length = h1.max_vars.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat)
    (_h2u_lt : 2 * unit.toNat < wvec.length) (_h2u1_lt : 2 * unit.toNat + 1 < wvec.length)
    (_hoff_n : offv.toNat = watchOff wvec unit.toNat)
    (_hsz_n : szv.toNat = watchSize wvec unit.toNat)
    (_hend_n : endv.toNat = offv.toNat + szv.toNat)
    (hend_wl : endv.toNat ≤ h1.wlen.toNat)
    (hinvM : FlushMidLoopInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2
      (p, q, niM, nrM, agM, flM, arM, wsM, ws1M, ssM, scrM) mM)
    (hB : ∀ (s : FlushMSt) (mB : Mem 64),
      s.1.toNat = endv.toNat ∧
        FlushMidLoopInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2 s mB →
      JB (s.1, s.2.1, ()) mB)
    (hM : ∀ (s : FlushMSt) (m' : Mem 64),
      endv.toNat - s.1.toNat < endv.toNat - p.toNat →
      FlushMidLoopInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2 s m' →
      JM (s.1, s.2.1, ()) m') :
    wp Γ Q X (flushMidIterSub hp has_heap h1.watch_stk h1.arena h1.flags h1.values
      h1.scratch_buf h1.cur_vars hidx unit endv (JB, ()) (JM, ()) p q) mM := by
  have hwc1 := hb1.wcap_lt; unfold dimacsBound at hwc1
  have hwl1 := hb1.wlen_le
  rcases hinvM with ⟨hq_lo, hq_le, hp_le, hwsM, hcoreM, hlayM, houtM, hprefM, hsufM, hmM⟩
  have hend_ws : endv.toNat ≤ wsM.length := by rw [hwsM]; omega
  have hws_ub : wsM.length < 2 ^ 30 := by rw [hwsM]; omega
  have hm_ws : (array (t := i32) h1.watch_stk wsM ⋆
      (Eq ((flushHdr h1 niM nrM agM wu).At hp) ⋆ array (t := i32) h1.watch_vec wvec ⋆
        array (t := i32) h1.trail vs1.trail ⋆
        (array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags flM ⋆
          array (t := i32) h1.arena arM ⋆ array (t := i32) h1.q_stamp vs1.q_stamp ⋆
          array64 h1.score vs1.score ⋆ array (t := i32) h1.work_stk1 ws1M ⋆
          array64 h1.sim_sig ssM ⋆ array (t := i32) h1.scratch_buf scrM ⋆
          array (t := i32) h1.work_stk2 ws2 ⋆ R_fix))) mM :=
    sep_cast (flush_sep_main.mp hmM) (by ac_rfl)
  fsplit_wp (flush_mid_iter_slice_wp hq_le hend_ws hws_ub hm_ws ?_ ?_ ?_)
  · intro hp_ge
    exact hB (p, q, niM, nrM, agM, flM, arM, wsM, ws1M, ssM, scrM) mM
      ⟨by dsimp only at hp_ge ⊢; omega, hq_lo, hq_le, hp_le, hwsM, hcoreM, hlayM, houtM, hprefM,
        hsufM, hmM⟩
  · intro hp_lt hp_ws hq_ws ws1_b m1 hws1_b hbin0 hm1_ws
    clear hm_ws
    have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    have hq1_n : (q + 1#64).toNat = q.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    generalize hrem_eq : endv.toNat - p.toNat = rem at hsufM
    cases hsufM with
    | empty => omega
    | @occ _ _ _ _ hp0 _ hnb _ _ _ _ =>
      rw [List.getElem?_eq_getElem hp_ws] at hp0
      have := Option.some.inj hp0; subst this
      exact absurd hnb hbin0
    | @bin _ rem1 w0 hp0 _ hne0 hot_lt hent0 hrest =>
      rw [List.getElem?_eq_getElem hp_ws] at hp0
      have hw0_eq := Option.some.inj hp0; subst hw0_eq
      have hrest1 : DenseWatchSliceOk F_cur h1.cur_vars.toNat
          h1.arena_len.toNat arM wsM unit.toNat (p.toNat + 1)
          (endv.toNat - (p.toNat + 1)) := by
        simpa only [show endv.toNat - (p.toNat + 1) = rem1 by omega] using hrest
      obtain ⟨hout1, hpref1, hsuf1⟩ := flush_bin_step_slices
        hq_lo hq_le hq_ws houtM hprefM hbin0 hne0 hot_lt hent0 hrest1
      have hws1_l' : ws1_b.length = h1.wcap.toNat := by
        rw [hws1_b, List.length_set]; exact hwsM
      have hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec ws1_b := by
        rw [hws1_b]; exact flush_watchStackLayout_set_in_slice hlayM hne0
      refine wp_join_state (ts := []) (α := FlushBinSt) (fun _ => ())
        (FlushBinJoinInv hp has_heap h1 vs1 R_fix niM nrM agM wu flM wvec arM ws1_b ws2) ?_ ?_
      · rintro _ ⟨ws1J, ssJ, scrJ⟩ mJ ⟨h1', h2', h3', h4'⟩
        rw [Blocks.get_here, wp_jump]
        obtain ⟨hflM, harM, _, _, haM, hndM, hsrchM, hrefsM, _⟩ := hcoreM
        exact hM (p + 1#64, q + 1#64, niM, nrM, agM, flM, arM,
          ws1_b, ws1J, ssJ, scrJ) mJ (by dsimp only; rw [hp1_n]; omega)
          ⟨by rw [hq1_n]; omega, by rw [hq1_n, hp1_n]; omega,
           by rw [hp1_n]; omega, hws1_l',
           ⟨hflM, harM, h1', h2', haM, hndM, hsrchM, hrefsM, h3'⟩,
           hlay1, by rw [hp1_n, hws1_b]; exact hout1,
           by rw [hq1_n, hws1_b]; exact hpref1,
           by rw [hp1_n, hws1_b]; exact hsuf1, h4'⟩
      · intro _ hJb
        have hm1_fh : FlushHeap hp h1 vs1 R_fix niM nrM agM wu flM wvec arM ws1_b ws1M ws2
            ssM scrM m1 :=
          flush_sep_main.mpr (sep_cast hm1_ws (by ac_rfl))
        clear hm1_ws
        exact flush_bin_push_wp (τ := [.bool]) Γ hHPush Q X hp
          has_heap h1 vs1 R_fix niM nrM agM wu hidx wsM[p.toNat] flM wvec arM ws1_b ws1M ws2
          ssM scrM m1 _ hb1 hsc1 hhidx hva_l hcoreM.1 hwv_l hws1_l' hqs_l1 hsc_l1
          hcoreM.2.2.1 hws2_l hcoreM.2.2.2.1 hlay1 hcoreM.2.2.2.2.2.2.2.2 hm1_fh
          fun ws1J ssJ scrJ mJ h1' h2' h3' h4' =>
            hJb (ws1J, ssJ, scrJ) mJ ⟨h1', h2', h3', h4'⟩
  · intro hp_lt hp_ws hnb0
    clear hm_ws
    exact flush_mid_large_wp hDec hHPush hb1 hsc1 hhidx hva_l hwv_l hqs_l1 hsc_l1 hws2_l
      hend_wl hp_lt hp_ws hnb0 hq_lo hq_le hwsM hcoreM hlayM houtM hprefM hsufM hmM hM

private theorem flush_outer_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    {hp ui : BitVec 64} {has_heap : Bool} {F_cur : List (List Nat)}
    {h1 : FullHdr} {vs1 : ArrVals} {R_fix : Mem 64 → Prop} {hidx : BitVec 32}
    {ni nr ag wu : BitVec 64} {fl wvec ar wstk ws1 ws2 : List (BitVec 32)}
    {ss : List (BitVec 64)} {scr : List (BitVec 32)} {mC : Mem 64}
    {JO : Cont [i64]}
    (hb1 : DenseHdrBounds h1) (hsc1_lt : h1.scratch_cap.toNat < dimacsBound)
    (hhidx : hidx.toNat = bveHeapIdx h1)
    (hva_l : vs1.values.length = 2 * h1.max_vars.toNat)
    (htr_l1 : vs1.trail.length = h1.max_vars.toNat)
    (hqs_l1 : vs1.q_stamp.length = h1.max_vars.toNat)
    (hsc_l1 : vs1.score.length = h1.max_vars.toNat)
    (hinvO : FlushOuterLoopInv hp has_heap F_cur h1 vs1 R_fix
      (ui, ni, nr, ag, wu, fl, wvec, ar, wstk, ws1, ws2, ss, scr) mC)
    (hO : ∀ (s : FlushOSt) (m' : Mem 64),
      h1.trail_end.toNat - s.1.toNat < h1.trail_end.toNat - ui.toNat →
      FlushOuterLoopInv hp has_heap F_cur h1 vs1 R_fix s m' →
      JO (s.1, ()) m')
    (hDone : ui.toNat = h1.trail_end.toNat →
      wvec.length = 4 * h1.max_vars.toNat → wstk.length = h1.wcap.toNat →
      ws2.length = 2 * h1.max_vars.toNat →
      FlushCoreOk has_heap F_cur h1 vs1 fl ar ws1 ss scr →
      DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk →
      FlushHeap hp h1 vs1 R_fix ni nr ag wu fl wvec ar wstk ws1 ws2 ss scr mC →
      Q (h1.inconsistent == 0#64, ()) mC) :
    wp Γ Q X (flushOuterIterSub hp has_heap h1.trail h1.watch_vec h1.watch_stk
      h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars hidx h1.trail_end (JO, ()) ui) mC := by
  have hmx1 := hb1.max_vars_lt; have hwc1 := hb1.wcap_lt; unfold dimacsBound at hmx1 hwc1
  have hcv1 := hb1.cur_vars_le; have hwl1 := hb1.wlen_le
  rcases hinvO with ⟨hui_le, hwv_l, hws_l, hws2_l, hcoreC, hdwC, hmC⟩
  have hmC_oi := flush_sep_main.mp hmC
  have hmC_oi' : (Eq ((flushHdr h1 ni nr ag wu).At hp) ⋆
      array (t := i32) h1.watch_vec wvec ⋆
      array (t := i32) h1.trail vs1.trail ⋆
      (array (t := i32) h1.watch_stk wstk ⋆
        (array (t := i8) h1.values vs1.values ⋆
          array (t := i32) h1.flags fl ⋆ array (t := i32) h1.arena ar ⋆
          array (t := i32) h1.q_stamp vs1.q_stamp ⋆
          array64 h1.score vs1.score ⋆
          array (t := i32) h1.work_stk1 ws1 ⋆ array64 h1.sim_sig ss ⋆
          array (t := i32) h1.scratch_buf scr ⋆
          array (t := i32) h1.work_stk2 ws2 ⋆ R_fix))) mC :=
    sep_cast hmC_oi (by ac_rfl)
  clear hmC_oi
  fsplit_wp (flush_outer_iter_wp hb1 htr_l1 hwv_l hui_le hdwC.layout.bounds hmC_oi'
    (fun _hui_lt => by
      have hui1_n : (ui + 1#64).toNat = ui.toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      exact hO (ui + 1#64, ni, nr, ag, wu, fl, wvec, ar, wstk, ws1, ws2, ss, scr) mC
        (by dsimp only; rw [hui1_n]; omega)
        ⟨by rw [hui1_n]; omega, hwv_l, hws_l, hws2_l, hcoreC, hdwC, hmC⟩)
    (fun hd => hDone hd hwv_l hws_l hws2_l hcoreC hdwC hmC))
  intro _hui_lt hui_tr hunit_lt h2u_lt h2u1_lt hne_oe
  clear hmC_oi'
  have hui1_n : (ui + 1#64).toNat = ui.toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  let unit := vs1.trail[ui.toNat]'hui_tr
  let offv := BitVec.setWidth 64 (wvec[2 * unit.toNat]'h2u_lt)
  let szv := BitVec.setWidth 64 (wvec[2 * unit.toNat + 1]'h2u1_lt)
  let endv := offv + szv
  have hoff_n : offv.toNat = watchOff wvec unit.toNat := by
    unfold watchOff
    rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2u_lt, Option.getD_some]
  have hsz_n : szv.toNat = watchSize wvec unit.toNat := by
    unfold watchSize
    rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2u1_lt, Option.getD_some]
  have hlay_bd : watchOff wvec unit.toNat + watchSize wvec unit.toNat ≤ h1.wlen.toNat :=
    hdwC.layout.bounds unit.toNat hunit_lt
  have hend_n : endv.toNat = offv.toNat + szv.toNat := by
    dsimp only [endv]; rw [BitVec.toNat_add, hoff_n, hsz_n, Nat.mod_eq_of_lt (by omega)]
  refine wp_while_break_state (β := FlushMSt) (α := FlushMSt)
    (fun s => (s.1, s.2.1, ()))
    (FlushMidBrkInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2)
    (fun s => (s.1, s.2.1, ()))
    (fun s => endv.toNat - s.1.toNat)
    (FlushMidLoopInv hp has_heap F_cur h1 vs1 R_fix wu offv endv unit wvec wstk ws2) ?_ ?_ ?_
  · rintro _ ⟨pB, qB, niB, nrB, agB, flB, arB, wsB, ws1B, ssB, scrB⟩
      mB ⟨hpB_eq, hqB_lo, _hqB_le, _hpB_le, hwsB, hcoreB, hlayB, houtB, hprefB, _, hmB⟩
    rw [Blocks.get_here]; dsimp only
    have hsz_pos : 0 < szv.toNat :=
      Classical.byContradiction fun hsz_np => by
        have hsz0_n : szv.toNat = 0 := Nat.eq_zero_of_not_pos hsz_np
        have hsz0 : szv = 0#64 := BitVec.eq_of_toNat_eq hsz0_n
        have hne' : ¬offv = offv + szv := hne_oe
        exact hne' (by simp [hsz0])
    exact flush_mid_break_wp (τ := [.bool]) Γ Q X hp F_cur h1 vs1 R_fix niB nrB agB wu
      offv szv endv qB (ui + 1#64) unit flB wvec ar arB wstk wsB ws1B ws2 ssB scrB mB _
      hwc1 hmx1 hcv1 hwl1 hwv_l hwsB hws2_l hunit_lt hoff_n hsz_n hend_n hsz_pos hqB_lo
      (by omega) (by omega) hdwC hcoreC.2.2.2.2.2.2.2.1 hcoreB.2.2.2.2.2.2.2.1 hlayB
      (by simpa [hpB_eq] using houtB) hprefB hmB
      fun wuF wvecF wsF ws2F mF hwvF hwsF hws2F hdwF hmF =>
        hO (ui + 1#64, niB, nrB, agB, wuF, flB, wvecF, arB, wsF, ws1B, ws2F, ssB, scrB) mF
          (by dsimp only; rw [hui1_n]; omega)
          ⟨by rw [hui1_n]; omega, hwvF, hwsF, hws2F, hcoreB, hdwF, hmF⟩
  · rintro _ _ ⟨p, q, niM, nrM, agM, flM, arM, wsM, ws1M, ssM, scrM⟩ mM hB hM hinvM
    rw [Blocks.get_here]; dsimp only
    exact flush_mid_iter_wp hDec hHPush hb1 hsc1_lt hhidx hva_l hwv_l
      hqs_l1 hsc_l1 hws2_l h2u_lt h2u1_lt hoff_n hsz_n hend_n
      (by rw [hend_n, hoff_n, hsz_n]; exact hlay_bd) hinvM hB hM
  · intro _ _ _ hM
    rw [wp_jump]
    refine hM (offv, offv, ni, nr, ag, fl, ar, wstk, ws1, ss, scr)
      mC ⟨Nat.le_refl _, Nat.le_refl _,
        by rw [hend_n]; exact Nat.le_add_right _ _, hws_l, hcoreC,
        hdwC.layout, fun _ _ => rfl, ?_, ?_, hmC⟩
    · rw [Nat.sub_self]; exact .empty
    · rw [hend_n, Nat.add_sub_cancel_left, hoff_n, hsz_n]
      exact hdwC.slices _ hunit_lt

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_flush_units_while_connected`. -/
public theorem kissat_bve_flush_units_while_connected_wp (Γ : Env)
    (hDProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveFlushUnitsWhileConnectedSpec a m Q X →
      Func.wp Γ kissat_bve_flush_units_while_connected_body a m Q X := by
  rintro ⟨hp, has_heap, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hsc0, hl0_arr, hw0, hnd0, hcl0, hdm0, hhi0, hm0, hQ⟩
  unfold Func.wp
  have hm0_hdr : (Eq (h0.At hp) ⋆ (ArrSet h0 bveFlushArrs vs0 ⋆ R)) m := by
    simpa only [sep_assoc] using hm0
  fsplit_wp (flush_entry_wp hm0_hdr
    (fun _ => hQ (h0.inconsistent == 0#64) h0 vs0 m
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl0, rfl⟩
      hb0 hl0_arr hw0 hnd0 rfl rfl (fun _ => rfl)
      (fun hh h2 => ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi0 hh h2⟩)
      (fun hf => coreWitnessInv_inconsistent_unsat hw0 fun heq => by rw [heq] at hf; simp at hf)
      hm0))
  clear hm0_hdr
  intro _hprop_lt
  rw [bveFlushArrs_split] at hm0
  refine wp_call_of_spec _ _ (hDProp _ _ _ X ?_)
  dsimp only [densePropagateSpec, vals, Arg.val]
  have hdp_len : ArrLensOk h0 densePropArrs vs0 := fun a ha =>
    hl0_arr a (by unfold bveFlushArrs; exact List.mem_append_left _ ha)
  refine ⟨h0, F0, F_cur, vs0, ArrSet h0 flushExtraArrs vs0 ⋆ R,
    hb0, hdp_len, hw0.toLevel0 hcl0, hnd0, hdm0, by simpa only [sep_assoc] using hm0,
    fun ok1 h1 vs1_dp m1 hfr1 hb1 hdp_len1 hlw1 hnd1 hte1 _ huns1 hm1 => ?_⟩
  obtain ⟨hl1_arr, hcw1, hdm1, hsc1_eq, hbhi_eq, hhi1, hm1_full⟩ :=
    flush_after_dprop hfr1 hl0_arr hw0 hdm0 hhi0 hdp_len1 hlw1 hte1 hm1
  have hm1_hdr : (Eq (h1.At hp) ⋆ (ArrSet h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ⋆ R)) m1 := by
    simpa only [sep_assoc] using hm1_full
  change wp Γ Q X (flushAfterDpropSub hp has_heap h0.propagated ok1) m1
  fsplit_wp (flush_hdr_loads_wp hm1_hdr
    (fun hokf => hQ false h1 (flushDpVs1 vs1_dp vs0) m1
      ⟨hfr1.hdr.cfg, hfr1.hdr.cur_vars, hfr1.arena_len, hfr1.hdr.min_clr_len,
       hfr1.hdr.delayed_len, hfr1.hdr.extend_len, hfr1.hdr.tmp_len, hfr1.hdr.d_cur,
       hfr1.hdr.d_val, hfr1.fuel, hfr1.dense_mode, hlw1.cur_level_zero,
       hfr1.first_reducible⟩
      hb1 hl1_arr hcw1 hnd1 hfr1.arena_refs rfl (fun _ => rfl)
      (fun hh h2 => ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi1 hh (by rw [hsc1_eq]; exact h2)⟩)
      (fun _ => (huns1 hokf).1) hm1_full))
  intro _hokt
  have hsc1_lt : h1.scratch_cap.toNat < dimacsBound := by rw [hsc1_eq]; exact hsc0
  have hmx1 := hb1.max_vars_lt; have hac1 := hb1.arena_cap_lt; have hwc1 := hb1.wcap_lt
  unfold dimacsBound at hmx1 hac1 hwc1
  have hcv1 := hb1.cur_vars_le; have hwl1 := hb1.wlen_le
  have hprop0_le : h0.propagated.toNat ≤ h1.trail_end.toNat := by
    have := hb0.propagated_le; omega
  have hva_l : (flushDpVs1 vs1_dp vs0).values.length = 2 * h1.max_vars.toNat :=
    hl1_arr .values (by decide)
  have hfl_l1 : (flushDpVs1 vs1_dp vs0).flags.length = h1.max_vars.toNat :=
    hl1_arr .flags (by decide)
  have hwv_l1 : (flushDpVs1 vs1_dp vs0).watch_vec.length = 4 * h1.max_vars.toNat :=
    hl1_arr .watch_vec (by decide)
  have har_l1 : (flushDpVs1 vs1_dp vs0).arena.length = h1.arena_cap.toNat :=
    hl1_arr .arena (by decide)
  have hws_l1 : (flushDpVs1 vs1_dp vs0).watch_stk.length = h1.wcap.toNat :=
    hl1_arr .watch_stk (by decide)
  have htr_l1 : (flushDpVs1 vs1_dp vs0).trail.length = h1.max_vars.toNat :=
    hl1_arr .trail (by decide)
  have hqs_l1 : (flushDpVs1 vs1_dp vs0).q_stamp.length = h1.max_vars.toNat :=
    hl1_arr .q_stamp (by decide)
  have hsc_l1 : (flushDpVs1 vs1_dp vs0).score.length = h1.max_vars.toNat :=
    hl1_arr .score (by decide)
  have hws1_l1 : (flushDpVs1 vs1_dp vs0).work_stk1.length = 2 * h1.max_vars.toNat :=
    hl1_arr .work_stk1 (by decide)
  have hws2_l1 : (flushDpVs1 vs1_dp vs0).work_stk2.length = 2 * h1.max_vars.toNat :=
    hl1_arr .work_stk2 (by decide)
  have hss_l1 : (flushDpVs1 vs1_dp vs0).sim_sig.length = h1.max_vars.toNat :=
    hl1_arr .sim_sig (by decide)
  have hscr_l1 : (flushDpVs1 vs1_dp vs0).scratch_buf.length = h1.scratch_cap.toNat :=
    hl1_arr .scratch_buf (by decide)
  have hdw1 : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat
      h1.wlen.toNat (flushDpVs1 vs1_dp vs0).arena (flushDpVs1 vs1_dp vs0).watch_vec
      (flushDpVs1 vs1_dp vs0).watch_stk := by
    have hmw := hcw1.watches; unfold ModeWatchesInv at hmw; simpa [hdm1] using hmw
  have hm1_u : FlushHeap hp h1 (flushDpVs1 vs1_dp vs0)
      (flushFixFrame h1 (flushDpVs1 vs1_dp vs0) R)
      h1.num_irred h1.num_redundant h1.arena_garbage h1.wusable
      (flushDpVs1 vs1_dp vs0).flags (flushDpVs1 vs1_dp vs0).watch_vec
      (flushDpVs1 vs1_dp vs0).arena (flushDpVs1 vs1_dp vs0).watch_stk
      (flushDpVs1 vs1_dp vs0).work_stk1 (flushDpVs1 vs1_dp vs0).work_stk2
      (flushDpVs1 vs1_dp vs0).sim_sig (flushDpVs1 vs1_dp vs0).scratch_buf m1 := by
    unfold FlushHeap flushFixFrame; rw [flushHdr_self]
    rw [flush_arrSet_unpack] at hm1_full
    simpa only [sep_assoc] using hm1_full
  clear hm1 hm1_full
  refine wp_join_state1 (t := i32) (α := BitVec 32) (fun s => s)
    (fun hidx m' => hidx.toNat = bveHeapIdx h1 ∧ m1 = m') ?_ ?_
  · rintro _ hidx m' ⟨hhidx, rfl⟩
    rw [Blocks.get_here]; dsimp only
    change wp Γ Q X (flushQendSub hp has_heap h0.propagated h1.trail h1.watch_vec h1.watch_stk
      h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars hidx) m1
    fsplit_wp (flush_qend_load_wp hm1_hdr)
    clear hm1_hdr
    refine wp_while_state1 (t := i64) (α := FlushOSt) (fun s => s.1)
      (fun s => h1.trail_end.toNat - s.1.toNat)
      (FlushOuterLoopInv hp has_heap F_cur h1 (flushDpVs1 vs1_dp vs0)
        (flushFixFrame h1 (flushDpVs1 vs1_dp vs0) R)) ?_ ?_
    · intro _ hO
      rw [wp_jump]
      exact hO (h0.propagated, h1.num_irred, h1.num_redundant,
        h1.arena_garbage, h1.wusable, (flushDpVs1 vs1_dp vs0).flags,
        (flushDpVs1 vs1_dp vs0).watch_vec, (flushDpVs1 vs1_dp vs0).arena,
        (flushDpVs1 vs1_dp vs0).watch_stk, (flushDpVs1 vs1_dp vs0).work_stk1,
        (flushDpVs1 vs1_dp vs0).work_stk2, (flushDpVs1 vs1_dp vs0).sim_sig,
        (flushDpVs1 vs1_dp vs0).scratch_buf) m1
        ⟨hprop0_le, hwv_l1, hws_l1, hws2_l1,
         ⟨hfl_l1, har_l1, hws1_l1, hss_l1, hcw1.arena, hnd1, hcw1.srch_ok,
          rfl, flushScrOk_init hscr_l1 hhi1⟩, hdw1, hm1_u⟩
    · rintro JO ⟨ui, ni, nr, ag, wu, fl, wvec, ar, wstk, ws1, ws2, ss, scr⟩ mC hinvO hO
      rw [Blocks.get_here]
      exact flush_outer_body_wp hDec hHPush hb1 hsc1_lt hhidx hva_l htr_l1 hqs_l1 hsc_l1
        hinvO hO (fun _ hwv_l hws_l hws2_l hcoreC hdwC hmC =>
          flush_finish_post hfr1 hb1 hl1_arr hcw1 hlw1.cur_level_zero hdm1 hsc1_eq hbhi_eq
            rfl rfl hwv_l hws_l hws2_l rfl hcoreC hdwC hmC hQ)
  · intro _ hJh
    clear hm1_u
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hge : 16384 ≤ h1.scratch_cap.toNat := by assumption
          exact ⟨by unfold bveHeapIdx; simp [hge], rfl⟩
      · ftactic =>
          have hlt : ¬(16384 ≤ h1.scratch_cap.toNat) := by assumption
          exact ⟨by unfold bveHeapIdx; simp [hlt], rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
