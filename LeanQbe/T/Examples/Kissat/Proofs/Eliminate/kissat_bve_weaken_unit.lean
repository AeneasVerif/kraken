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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_bve_weaken_unit`
(`Proofs.Eliminate.kissat_bve_weaken_unit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

private theorem wunit_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveWeakenUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆
       array64 h.score vs.score ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h.work_stk2 vs.work_stk2 ⋆
       array64 h.sim_sig vs.sim_sig ⋆
       array (t := i32) h.extend_stk vs.extend_stk ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [bveWeakenUnitArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem wunit_sep_delBin
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) m ↔
    (P0 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P13 ⋆ (P1 ⋆ P3 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P14)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) =
      (P0 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P13 ⋆ (P1 ⋆ P3 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P14)) := by ac_rfl
  rw [heq]

private theorem wunit_sep_dec
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) m ↔
    (P0 ⋆ P13 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P14)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) =
      (P0 ⋆ P13 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P14)) := by ac_rfl
  rw [heq]

private theorem wunit_sep_push
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) m ↔
    (P0 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P10 ⋆ P9 ⋆ P13 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P11 ⋆ P12 ⋆ P14)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) =
      (P0 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P10 ⋆ P9 ⋆ P13 ⋆
        (P1 ⋆ P2 ⋆ P3 ⋆ P11 ⋆ P12 ⋆ P14)) := by ac_rfl
  rw [heq]

private theorem wunit_unpack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenUnitArrs vsL ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
      array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL := by
  rw [wunit_arrSet_eq hL vsL] at hm
  have hp1 : hL.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hp2 : hL.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hp3 : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have hp4 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hp5 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hp6 : hL.q_stamp = h0.q_stamp := congrArg FullHdrCfg.q_stamp hcfg
  have hp7 : hL.score = h0.score := congrArg FullHdrCfg.score hcfg
  have hp8 : hL.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have hp8b : hL.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg
  have hp9 : hL.sim_sig = h0.sim_sig := congrArg FullHdrCfg.sim_sig hcfg
  have hp10 : hL.extend_stk = h0.extend_stk := congrArg FullHdrCfg.extend_stk hcfg
  have hp11 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [← hp1, ← hp2, ← hp3, ← hp4, ← hp5, ← hp6, ← hp7, ← hp8, ← hp8b, ← hp9, ← hp10, ← hp11]
  simpa only [sep_assoc] using hm

private theorem wunit_pack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
      array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenUnitArrs vsL ⋆ F hp hL ⋆ R) mL := by
  rw [wunit_arrSet_eq hL vsL]
  have hp1 : hL.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hp2 : hL.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hp3 : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have hp4 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hp5 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hp6 : hL.q_stamp = h0.q_stamp := congrArg FullHdrCfg.q_stamp hcfg
  have hp7 : hL.score = h0.score := congrArg FullHdrCfg.score hcfg
  have hp8 : hL.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have hp8b : hL.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg
  have hp9 : hL.sim_sig = h0.sim_sig := congrArg FullHdrCfg.sim_sig hcfg
  have hp10 : hL.extend_stk = h0.extend_stk := congrArg FullHdrCfg.extend_stk hcfg
  have hp11 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp8b, hp9, hp10, hp11]
  simpa only [sep_assoc] using hm

private theorem wunit_scrFrame_refl (s : List (BitVec 32)) (k : Nat) :
    ScrFrame s s k (k + 1) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem wunit_scrFrame_set {s0 s1 : List (BitVec 32)} {k : Nat} {v : BitVec 32}
    (hf : ScrFrame s0 s1 k (k + 1)) :
    ScrFrame s0 (s1.set k v) k (k + 1) := by
  refine ⟨by rw [List.length_set, hf.1], fun i hi hne => ?_⟩
  have hne' : k ≠ i := by omega
  rw [List.getElem?_set_ne hne']; exact hf.2 i hi hne

private theorem wunit_arrLens_delBin {h : FullHdr} {vs : ArrVals}
    {wu' nb' : BitVec 64} {fl' wvec' wstk' : List (BitVec 32)}
    (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (hfl : fl'.length = h.max_vars.toNat) (hwv : wvec'.length = 4 * h.max_vars.toNat)
    (hws : wstk'.length = h.wcap.toNat) :
    ArrLensOk ((h.set_wusable wu').set_num_binary nb') bveWeakenUnitArrs
      { vs with flags := fl', watch_vec := wvec', watch_stk := wstk' } := by
  have heq : { vs with flags := fl', watch_vec := wvec', watch_stk := wstk' } =
      ((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk' := by cases vs; rfl
  rw [heq]
  exact arrLensOk_congr_hdr (rfl : h.CfgEq _)
    (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set hl .flags fl' hfl)
      .watch_vec wvec' hwv) .watch_stk wstk' hws)

private theorem wunit_arrLens_dec {h : FullHdr} {vs : ArrVals} {hdr : BitVec 32}
    (hl : ArrLensOk h bveWeakenUnitArrs vs) :
    ArrLensOk (decClauseCountHdr h hdr) bveWeakenUnitArrs vs := by
  have hcfg : h.CfgEq (decClauseCountHdr h hdr) := by
    unfold decClauseCountHdr; split <;> try rfl
    split <;> (split <;> rfl)
  exact arrLensOk_congr_hdr hcfg hl

private theorem wunit_arrLens_garb {h : FullHdr} {vs : ArrVals} {ag' : BitVec 64}
    {ar' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (har : ar'.length = vs.arena.length) :
    ArrLensOk (h.set_arena_garbage ag') bveWeakenUnitArrs { vs with arena := ar' } := by
  have heq : { vs with arena := ar' } = vs.set .arena ar' := by cases vs; rfl
  rw [heq]
  exact arrLensOk_congr_hdr (rfl : h.CfgEq _)
    (elim_arrLensOk_set hl .arena ar' (har.trans (hl .arena (by decide))))

private theorem wunit_arrLens_ext {h : FullHdr} {vs : ArrVals} {el' : BitVec 64}
    {ext' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (hext : ext'.length = vs.extend_stk.length) :
    ArrLensOk (h.set_extend_len el') bveWeakenUnitArrs { vs with extend_stk := ext' } := by
  have heq : { vs with extend_stk := ext' } = vs.set .extend_stk ext' := by cases vs; rfl
  rw [heq]
  exact arrLensOk_congr_hdr (rfl : h.CfgEq _)
    (elim_arrLensOk_set hl .extend_stk ext' (hext.trans (hl .extend_stk (by decide))))

private theorem wunit_arrLens_ws2 {h : FullHdr} {vs : ArrVals}
    {ws2' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (hws2 : ws2'.length = vs.work_stk2.length) :
    ArrLensOk h bveWeakenUnitArrs { vs with work_stk2 := ws2' } := by
  have heq : { vs with work_stk2 := ws2' } = vs.set .work_stk2 ws2' := by cases vs; rfl
  rw [heq]
  exact elim_arrLensOk_set hl .work_stk2 ws2' (hws2.trans (hl .work_stk2 (by decide)))

private theorem wunit_arrLens_push {h : FullHdr} {vs : ArrVals}
    {fl' ws1' scr' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (hfl : fl'.length = vs.flags.length)
    (hws1 : ws1'.length = 2 * h.max_vars.toNat)
    (hss : ss'.length = h.max_vars.toNat)
    (hscr : scr'.length = vs.scratch_buf.length) :
    ArrLensOk h bveWeakenUnitArrs
      { vs with flags := fl', work_stk1 := ws1', sim_sig := ss', scratch_buf := scr' } := by
  have heq : { vs with flags := fl', work_stk1 := ws1', sim_sig := ss', scratch_buf := scr' } =
      (((vs.set .flags fl').set .work_stk1 ws1').set .sim_sig ss').set .scratch_buf scr' := by
    cases vs; rfl
  rw [heq]
  exact elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set
    (elim_arrLensOk_set hl .flags fl' (hfl.trans (hl .flags (by decide))))
    .work_stk1 ws1' hws1) .sim_sig ss' hss)
    .scratch_buf scr' (hscr.trans (hl .scratch_buf (by decide)))

private theorem wunit_frame_delBin {h0 hL : FullHdr} {wu' nb' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 ((hL.set_wusable wu').set_num_binary nb') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfr.extend_len_le, rfl⟩

private theorem wunit_frame_dec {h0 hL : FullHdr} {hdr : BitVec 32}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 (decClauseCountHdr hL hdr) := by
  have hstep : BveWeakenFrame hL (decClauseCountHdr hL hdr) := by
    unfold decClauseCountHdr
    split
    · exact BveWeakenFrame.refl hfr.extend_len_le
    · split
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hfr.extend_len_le, rfl⟩
        · exact BveWeakenFrame.refl hfr.extend_len_le
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hfr.extend_len_le, rfl⟩
        · exact BveWeakenFrame.refl hfr.extend_len_le
  exact hfr.trans hstep

private theorem wunit_frame_garb {h0 hL : FullHdr} {ag' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 (hL.set_arena_garbage ag') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfr.extend_len_le, rfl⟩

private theorem wunit_frame_ext {h0 hL : FullHdr} {el' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) (hel : el'.toNat ≤ hL.extend_cap.toNat) :
    BveWeakenFrame h0 (hL.set_extend_len el') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hel,
    rfl⟩

private theorem wunit_dec_extend_len (hL : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr hL hdr).extend_len = hL.extend_len := by
  unfold decClauseCountHdr; split <;> try rfl
  split <;> (split <;> rfl)

private theorem wunit_bveHeapIdx_eq {h0 hL : FullHdr} (hcfg : h0.CfgEq hL) :
    bveHeapIdx hL = bveHeapIdx h0 := by
  have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  unfold bveHeapIdx; rw [hsc]

private theorem wunit_bveHeapIdx_lt {h : FullHdr} (hb : BveWeakenBounds h) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  have h1 := hb.scr_min; unfold bveHeapIdx; split <;> omega

private theorem wunit_bveHeapIdx_of_ge {h : FullHdr} (hge : 16384 ≤ h.scratch_cap.toNat) :
    (4133#32).toNat = bveHeapIdx h := by
  unfold bveHeapIdx; simp only [hge, ↓reduceIte]; rfl

private theorem wunit_bveHeapIdx_of_lt {h : FullHdr} (hlt : ¬ 16384 ≤ h.scratch_cap.toNat) :
    (1059#32).toNat = bveHeapIdx h := by
  unfold bveHeapIdx; simp only [hlt, ↓reduceIte]; rfl

/-- Bundled loop invariant for `kissat_bve_weaken_unit`. -/
private structure WunitInv (F : ElimExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64) : Prop where
  fr : BveWeakenFrame h0 hL
  ext_len : hL.extend_len = h0.extend_len
  lens : ArrLensOk hL bveWeakenUnitArrs vsL
  vals : vsL.values = vs0.values
  qs : vsL.q_stamp = vs0.q_stamp
  sc : vsL.score = vs0.score
  scr : ScrFrame vs0.scratch_buf vsL.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1)
  hhi : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat
  ar : ArenaClausesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
  srch : Arena.arenaLargeSrchOk (arenaClauseRefs vsL.arena hL.arena_len.toNat) vsL.arena
  nd : ArenaVarsNodup hL.arena_len.toNat vsL.arena
  wat : ModeWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat hL.dense_mode
    vsL.arena vsL.watch_vec vsL.watch_stk
  refs : arenaClauseRefs vsL.arena hL.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  mem : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
    array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.arena vsL.arena ⋆
    array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
    array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
    array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
    array64 h0.sim_sig vsL.sim_sig ⋆
    array (t := i32) h0.extend_stk vsL.extend_stk ⋆
    array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL

private theorem wunit_heap_push_ok {h0 hL : FullHdr} {vsL : ArrVals}
    (hb : BveWeakenBounds h0) (hfr : BveWeakenFrame h0 hL)
    (hlens : ArrLensOk hL bveWeakenUnitArrs vsL) :
    ElimHeapPushOk hL vsL.watch_vec vsL.watch_stk vsL.q_stamp vsL.work_stk1
      vsL.score vsL.sim_sig := by
  have hmv : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwc : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfr.cfg
  exact
    ⟨⟨by rw [hmv]; exact hb.max_vars_lt, by rw [hwc]; exact hb.wcap_lt,
      by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le,
      by rw [hfr.wlen, hwc]; exact hb.wlen_le,
      hlens .watch_vec (by decide), hlens .watch_stk (by decide),
      hlens .q_stamp (by decide), hlens .score (by decide)⟩,
     ⟨by rw [hmv]; exact hb.max_vars_lt, by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le,
      hlens .work_stk1 (by decide), hlens .sim_sig (by decide)⟩⟩

private theorem wunit_push_call {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL : Mem 64} {hidx ov : BitVec 32} {rs : List Ty}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hb : BveWeakenBounds h0)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv : WunitInv F F_cur hp h0 vs0 R hL vsL mL)
    (hhidx : hidx.toNat = bveHeapIdx h0)
    {fl1 : List (BitVec 32)} {m1 : Mem 64}
    (hm1 : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags fl1 ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
      array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) m1)
    (hK : ∀ hlen' ws1' ss' m2,
      hlen'.toNat ≤ hL.cur_vars.toNat →
      ws1'.length = 2 * hL.max_vars.toNat → ss'.length = hL.max_vars.toNat →
      (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
        array (t := i32) h0.flags fl1 ⋆ array (t := i32) h0.arena vsL.arena ⋆
        array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
        array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
        array (t := i32) h0.work_stk1 ws1' ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
        array64 h0.sim_sig ss' ⋆
        array (t := i32) h0.extend_stk vsL.extend_stk ⋆
        array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) m2 →
      wp Γ Q X (k (hlen', ())) m2) :
    let hsc_lt : hidx.toNat < vsL.scratch_buf.length := by
      have hhl : vsL.scratch_buf.length = hL.scratch_cap.toNat := hinv.lens .scratch_buf (by decide)
      have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hinv.fr.cfg
      rw [hhl, hsc, hhidx]; exact wunit_bveHeapIdx_lt hb
    wp Γ Q X (.call (as := [i64, i64, i32]) "kissat_elim_heap_push"
      (Arg.var hp, Arg.var (vsL.scratch_buf[hidx.toNat].setWidth 64), Arg.var ov, PUnit.unit) k)
      m1 := by
  intro hsc_lt
  refine wp_call_of_spec _ _ (hPush _ m1 _ X ?_)
  dsimp only [elimHeapPushSpecWith, vals, Arg.val]
  have hp_wv : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hinv.fr.cfg
  have hp_ws : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hinv.fr.cfg
  have hp_qs : hL.q_stamp = h0.q_stamp := congrArg FullHdrCfg.q_stamp hinv.fr.cfg
  have hp_sc : hL.score = h0.score := congrArg FullHdrCfg.score hinv.fr.cfg
  have hp_w1 : hL.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hinv.fr.cfg
  have hp_w2 : hL.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hinv.fr.cfg
  have hp_ss : hL.sim_sig = h0.sim_sig := congrArg FullHdrCfg.sim_sig hinv.fr.cfg
  have hcur_le : ((vsL.scratch_buf[hidx.toNat]'hsc_lt).setWidth 64).toNat ≤ hL.cur_vars.toNat := by
    have hhi := hinv.hhi
    rw [wunit_bveHeapIdx_eq hinv.fr.cfg, ← hhidx,
      List.getElem?_eq_getElem hsc_lt, Option.getD_some] at hhi
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := (vsL.scratch_buf[hidx.toNat]'hsc_lt).isLt; omega)]
    exact hhi
  refine ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.work_stk2,
    vsL.score, vsL.sim_sig,
    array (t := i8) h0.values vsL.values ⋆ array (t := i32) h0.flags fl1 ⋆
      array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ R,
    wunit_heap_push_ok hb hinv.fr hinv.lens,
    hinv.lens .work_stk2 (by decide),
    modeWatchesInv_layout hinv.wat,
    by rw [hp_wv, hp_ws, hp_qs, hp_sc, hp_w1, hp_w2, hp_ss]; exact wunit_sep_push.mp hm1,
    fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 => ?_⟩
  rw [hp_wv, hp_ws, hp_qs, hp_sc, hp_w1, hp_w2, hp_ss] at hm2
  exact hK hlen' ws1' ss' m2 (hbd hcur_le) hws1' hss' (wunit_sep_push.mpr hm2)

private theorem wunit_inv_after_push {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL m2 : Mem 64} {hidx : BitVec 32} {hlen' : BitVec 64}
    {fl1 ws1' scr1 : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hb : BveWeakenBounds h0) (hinv : WunitInv F F_cur hp h0 vs0 R hL vsL mL)
    (hhidx : hidx.toNat = bveHeapIdx h0)
    (hfl1_len : fl1.length = vsL.flags.length)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat)
    (hbd : hlen'.toNat ≤ hL.cur_vars.toNat)
    (hscr1_eq : scr1 = vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))
    (hm2 : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags fl1 ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
      array (t := i32) h0.work_stk1 ws1' ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig ss' ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf scr1 ⋆ F hp hL ⋆ R) m2) :
    WunitInv F F_cur hp h0 vs0 R hL
      { vsL with flags := fl1, work_stk1 := ws1', sim_sig := ss', scratch_buf := scr1 } m2 := by
  have hscr_len : vsL.scratch_buf.length = h0.scratch_cap.toNat := by
    have hhl : vsL.scratch_buf.length = hL.scratch_cap.toNat := hinv.lens .scratch_buf (by decide)
    have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hinv.fr.cfg
    rw [hhl, hsc]
  have hlt : bveHeapIdx h0 < vsL.scratch_buf.length := by
    rw [hscr_len]; exact wunit_bveHeapIdx_lt hb
  have hmx : h0.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb.cur_vars_le
  have hcvL_n : hL.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hinv.fr.cur_vars
  have hhi' : (scr1[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat := by
    rw [wunit_bveHeapIdx_eq hinv.fr.cfg, hscr1_eq, hhidx, List.getElem?_set_self hlt,
      Option.getD_some, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact hbd
  exact
    ⟨hinv.fr, hinv.ext_len,
     wunit_arrLens_push hinv.lens hfl1_len hws1' hss' (by rw [hscr1_eq, List.length_set]),
     hinv.vals, hinv.qs, hinv.sc,
     by rw [hscr1_eq, hhidx]; exact wunit_scrFrame_set hinv.scr,
     hhi', hinv.ar, hinv.srch, hinv.nd, hinv.wat, hinv.refs, hm2⟩

private theorem wunit_after_mark_garb {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL m3 : Mem 64} {ar1 : List (BitVec 32)} {cr : Nat}
    (hF : ElimFrameOk F) (hinvL : WunitInv F F_cur hp h0 vs0 R hL vsL mL)
    (hrefL : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hw_ar : cr < vsL.arena.length) (hw2_ar : cr + 2 < vsL.arena.length)
    (har_bd : hL.arena_len.toNat ≤ vsL.arena.length)
    (har1_eq : ar1 = vsL.arena.set cr (arenaHdr vsL.arena cr ||| 0x00080000#32))
    {hdrW sz : BitVec 32} (hhdr : hdrW = vsL.arena[cr]'hw_ar)
    (hsz : sz = vsL.arena[cr + 2]'hw2_ar)
    {h2 h3 : FullHdr} (hh2 : h2 = decClauseCountHdr hL hdrW)
    (hh3 : h3 = h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64))
    (hm3 : (Eq (h3.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.arena ar1 ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
      array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp h2 ⋆ R) m3) :
    WunitInv F F_cur hp h0 vs0 R h3 { vsL with arena := ar1 } m3 := by
  subst hhdr hsz hh2 hh3
  have hfr2 := wunit_frame_dec (hdr := vsL.arena[cr]'hw_ar) hinvL.fr
  have hl2 := wunit_arrLens_dec (hdr := vsL.arena[cr]'hw_ar) hinvL.lens
  let h2 := decClauseCountHdr hL (vsL.arena[cr]'hw_ar)
  let h3 := h2.set_arena_garbage (h2.arena_garbage + 3#64 + (vsL.arena[cr + 2]'hw2_ar).setWidth 64)
  have hfr3 : BveWeakenFrame h0 h3 := wunit_frame_garb hfr2
  have hmg := arenaClausesInv_markGarb har_bd hinvL.ar hrefL
  have hFeq : F hp h2 = F hp h3 := hF hp h2 h3 rfl
  have hm3' : (Eq (h3.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.arena ar1 ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.q_stamp vsL.q_stamp ⋆ array64 h0.score vsL.score ⋆
      array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp h3 ⋆ R) m3 := by
    rw [← hFeq]; exact hm3
  have hcv3 : h3.cur_vars = hL.cur_vars := hfr3.cur_vars.trans hinvL.fr.cur_vars.symm
  have hal3 : h3.arena_len = hL.arena_len := hfr3.arena_len.trans hinvL.fr.arena_len.symm
  have hwl3 : h3.wlen = hL.wlen := hfr3.wlen.trans hinvL.fr.wlen.symm
  have hdm3 : h3.dense_mode = hL.dense_mode := hfr3.dense_mode.trans hinvL.fr.dense_mode.symm
  have hel3 : h3.extend_len = h0.extend_len :=
    (wunit_dec_extend_len hL (vsL.arena[cr]'hw_ar)).trans hinvL.ext_len
  refine ⟨hfr3, hel3, wunit_arrLens_garb hl2 (by rw [har1_eq, List.length_set]),
    hinvL.vals, hinvL.qs, hinvL.sc, hinvL.scr, ?_, ?_, ?_, ?_, ?_, ?_, hm3'⟩
  · rw [wunit_bveHeapIdx_eq hfr3.cfg, ← wunit_bveHeapIdx_eq hinvL.fr.cfg, hcv3]; exact hinvL.hhi
  · rw [hcv3, hal3]; exact har1_eq ▸ hmg.2.1
  · rw [hal3]; exact har1_eq ▸ arenaLargeSrchOk_markGarb har_bd hinvL.ar hrefL hinvL.srch
  · rw [hal3]; exact har1_eq ▸ hmg.2.2.1 hinvL.nd
  · rw [hcv3, hal3, hwl3, hdm3]
    exact modeWatchesInv_with_refs hinvL.wat (fun r hr => by rw [har1_eq, hmg.1]; exact hr)
  · rw [hal3, har1_eq, hmg.1, hinvL.refs]

private theorem wunit_inv_lens {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    (hinv : WunitInv F F_cur hp h vs R hL vsL mL) :
    vsL.values.length = 2 * h.max_vars.toNat ∧
    vsL.flags.length = h.max_vars.toNat ∧
    vsL.watch_vec.length = 4 * h.max_vars.toNat ∧
    vsL.arena.length = h.arena_cap.toNat ∧
    vsL.watch_stk.length = h.wcap.toNat ∧
    vsL.extend_stk.length = h.extend_cap.toNat ∧
    vsL.scratch_buf.length = h.scratch_cap.toNat := by
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv.fr.cfg
  have hac : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hinv.fr.cfg
  have hwc : hL.wcap = h.wcap := congrArg FullHdrCfg.wcap hinv.fr.cfg
  have hsc : hL.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hinv.fr.cfg
  have hec : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hinv.fr.cfg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmv]; exact hinv.lens .values (by decide)
  · rw [← hmv]; exact hinv.lens .flags (by decide)
  · rw [← hmv]; exact hinv.lens .watch_vec (by decide)
  · rw [← hac]; exact hinv.lens .arena (by decide)
  · rw [← hwc]; exact hinv.lens .watch_stk (by decide)
  · rw [← hec]; exact hinv.lens .extend_stk (by decide)
  · rw [← hsc]; exact hinv.lens .scratch_buf (by decide)

private theorem wunit_delBin_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit ot : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {mL : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hb : BveWeakenBounds h) (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hinv : WunitInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ h2 vs2 m2, WunitInv F F_cur hp h vs R h2 vs2 m2 →
      vs2.values = vsL.values → vs2.scratch_buf = vsL.scratch_buf →
      wp Γ Q X (k ()) m2) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
      (Arg.var hp, Arg.var blk_lit, Arg.var ot, PUnit.unit) k) mL := by
  obtain ⟨_, hfl, hwv, _, hws, _, _⟩ := wunit_inv_lens hinv
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv.fr.cfg
  have hwc : hL.wcap = h.wcap := congrArg FullHdrCfg.wcap hinv.fr.cfg
  have hcv : hL.cur_vars = h.cur_vars := hinv.fr.cur_vars
  have hwl : hL.wlen = h.wlen := hinv.fr.wlen
  have hpf : hL.flags = h.flags := congrArg FullHdrCfg.flags hinv.fr.cfg
  have hpwv : hL.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hinv.fr.cfg
  have hpws : hL.watch_stk = h.watch_stk := congrArg FullHdrCfg.watch_stk hinv.fr.cfg
  refine wp_call_of_spec _ _ (hDb _ mL _ X ?_)
  dsimp only [deleteBinarySpecWith, vals, Arg.val]
  refine ⟨hL, vsL.flags, vsL.watch_vec, vsL.watch_stk,
    array (t := i8) h.values vsL.values ⋆ array (t := i32) h.arena vsL.arena ⋆
      array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
      array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
      array64 h.sim_sig vsL.sim_sig ⋆
      array (t := i32) h.extend_stk vsL.extend_stk ⋆
      array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ R,
    by rw [hmv]; exact hb.max_vars_lt, by rw [hwc]; exact hb.wcap_lt,
    by rw [hcv, hmv]; exact hb.cur_vars_le, by rw [hwl, hwc]; exact hb.wlen_le,
    by rw [hmv]; exact hfl, by rw [hmv]; exact hwv, by rw [hwc]; exact hws,
    modeWatchesInv_layout hinv.wat,
    by rw [hmv]; have := hb.cur_vars_le; omega,
    by rw [hmv]; have := hb.cur_vars_le; omega,
    by rw [hpf, hpwv, hpws]; exact wunit_sep_delBin.mp hinv.mem,
    fun wu' nb' fl' wvec' wstk' m2 hfl' hwv' hws' _ hmw_pres hm2 => ?_⟩
  rw [hpf, hpwv, hpws] at hm2
  exact hk ((hL.set_wusable wu').set_num_binary nb')
    { vsL with flags := fl', watch_vec := wvec', watch_stk := wstk' } m2
    ⟨wunit_frame_delBin hinv.fr, hinv.ext_len, wunit_arrLens_delBin hinv.lens hfl' hwv' hws',
     hinv.vals, hinv.qs, hinv.sc, hinv.scr, hinv.hhi, hinv.ar, hinv.srch, hinv.nd,
     hmw_pres F_cur hL.arena_len.toNat vsL.arena hinv.wat, hinv.refs,
     wunit_sep_delBin.mpr hm2⟩ rfl rfl

private noncomputable def wunitOccDecSubExpr {τ : List Ty} (occ_p : BitVec 64)
    (lit old_l new_l : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide), (Arg.var new_l, Arg.var old_l, ())⟩
    fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ ⟨OpCode.sub i32, (Arg.var old_l, Arg.var new_l, ())⟩ fun pd =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lit, ())⟩ fun p1 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p1.fst, Arg.imm 4, ())⟩ fun p2 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var occ_p, Arg.var p2.fst, ())⟩ fun p3 =>
     Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pv =>
       Expr.store (Arg.var pv.fst) (Arg.var p3.fst) (Expr.jump J ())) Blocks.nil) fun Js =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lit, ())⟩ fun p4 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p4.fst, Arg.imm 4, ())⟩ fun p5 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var occ_p, Arg.var p5.fst, ())⟩ fun p6 =>
     Expr.load i32 (Arg.var p6.fst) fun ld0 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 .bool (by decide), (Arg.var ld0, Arg.var pd.fst, ())⟩
       fun p7 =>
     Expr.jnz (Arg.var p7.fst)
       (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lit, ())⟩ fun p8 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p8.fst, Arg.imm 4, ())⟩ fun p9 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var occ_p, Arg.var p9.fst, ())⟩ fun p10 =>
        Expr.load i32 (Arg.var p10.fst) fun ld1 =>
        Expr.let_ ⟨OpCode.sub i32, (Arg.var ld1, Arg.var pd.fst, ())⟩ fun p11 =>
        Expr.jump Js.fst (Arg.var p11.fst, ()))
       (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump J ())

private noncomputable def wunitOccDecBinExpr {τ : List Ty} (hp wvec_p : BitVec 64)
    (blk_lit ot old_b old_o : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1136, ())⟩ fun p0 =>
  Expr.load i64 (Arg.var p0.fst) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide), (Arg.var ld, Arg.imm 1, ())⟩ fun p1 =>
  Expr.jnz (Arg.var p1.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 856, ())⟩ fun p2 =>
     Expr.load i64 (Arg.var p2.fst) fun occ_p =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var blk_lit, ())⟩ fun p3 =>
     Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p4 =>
     Expr.let_ ⟨OpCode.shl i64, (Arg.var p3.fst, Arg.var p4.fst, ())⟩ fun p5 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var p5.fst, Arg.imm 1, ())⟩ fun p6 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p6.fst, Arg.imm 4, ())⟩ fun p7 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var wvec_p, Arg.var p7.fst, ())⟩ fun p8 =>
     Expr.load i32 (Arg.var p8.fst) fun new_b =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
         fun Jo =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide), (Arg.var ot, Arg.var blk_lit, ())⟩
         fun p9 =>
       Expr.jnz (Arg.var p9.fst)
         (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ot, ())⟩ fun p10 =>
          Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p11 =>
          Expr.let_ ⟨OpCode.shl i64, (Arg.var p10.fst, Arg.var p11.fst, ())⟩ fun p12 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p12.fst, Arg.imm 1, ())⟩ fun p13 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p13.fst, Arg.imm 4, ())⟩ fun p14 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var wvec_p, Arg.var p14.fst, ())⟩ fun p15 =>
          Expr.load i32 (Arg.var p15.fst) fun new_o =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jo.fst ()) Blocks.nil)
            fun Jo2 => wunitOccDecSubExpr occ_p ot old_o new_o Jo2.fst)
         (Expr.jump Jo.fst ())) Blocks.nil) fun Jb =>
     wunitOccDecSubExpr occ_p blk_lit old_b new_b Jb.fst)
    (Expr.jump J ())

private theorem wunit_occ_dec_sub_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {occ_p : BitVec 64} {lit old_l new_l : BitVec 32} {ws2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hlit : lit.toNat < ws2.length) (_hbd : ws2.length < 2 ^ 30)
    (hm : (array (t := i32) occ_p ws2 ⋆ R) m)
    (hJ : ∀ ws2' m', ws2'.length = ws2.length →
      (array (t := i32) occ_p ws2' ⋆ R) m' → J () m') :
    wp Γ Q X (wunitOccDecSubExpr occ_p lit old_l new_l J) m := by
  unfold wunitOccDecSubExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := [i32]) (fun _ m' => m' = m) ?_ ?_
        · rintro _ ⟨nv, ⟨⟩⟩ m' hm'; subst m'; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m1 ws2' hws2' _ hm1
              exact hJ ws2' m1 (by rw [hws2', List.length_set]) hm1
        · intro _ hJt; sym => fsteps_nogrp <;> ftactic => exact rfl
    · ftactic => exact hJ ws2 m rfl hm

private noncomputable def WunitOccAInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h h2 : FullHdr) (vs2 : ArrVals) (R : Mem 64 → Prop) :
    List (BitVec 32) → Mem 64 → Prop :=
  fun ws2a mA =>
    ws2a.length = vs2.work_stk2.length ∧
    (array (t := i32) h.work_stk2 ws2a ⋆
      (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆
        array (t := i32) h.flags vs2.flags ⋆ array (t := i32) h.arena vs2.arena ⋆
        array (t := i32) h.watch_vec vs2.watch_vec ⋆
        array (t := i32) h.watch_stk vs2.watch_stk ⋆
        array (t := i32) h.q_stamp vs2.q_stamp ⋆
        array64 h.score vs2.score ⋆ array (t := i32) h.work_stk1 vs2.work_stk1 ⋆
        array64 h.sim_sig vs2.sim_sig ⋆ array (t := i32) h.extend_stk vs2.extend_stk ⋆
        array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) mA

private noncomputable def WunitOccBInv (F : ElimExtraFrame) (F_cur : List (List Nat))
    (hp : BitVec 64) (h h2 : FullHdr) (vs vs2 : ArrVals) (R : Mem 64 → Prop) :
    List (BitVec 32) → Mem 64 → Prop :=
  fun ws2b mB => WunitInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2b } mB

private theorem wunit_occ_dec_bin_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {blk_lit ot old_b old_o : BitVec 32}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hinv2 : WunitInv F F_cur hp h vs R h2 vs2 m2)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hJ : ∀ ws2' m', WunitInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2' } m' → J () m') :
    wp Γ Q X (wunitOccDecBinExpr hp h.watch_vec blk_lit ot old_b old_o J) m2 := by
  have hmx := hb.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hwv2_l : vs2.watch_vec.length = 4 * h.max_vars.toNat := (wunit_inv_lens hinv2).2.2.1
  have hmv2 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv2.fr.cfg
  have hpw2 : h2.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hinv2.fr.cfg
  have hws2_l : vs2.work_stk2.length = 2 * h.max_vars.toNat := by
    rw [← hmv2]; exact hinv2.lens .work_stk2 (by decide)
  have hmem := hinv2.mem
  have hsep : ∀ ws2' m',
      (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
        array (t := i32) h.arena vs2.arena ⋆
        array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
        array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
        array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array (t := i32) h.work_stk2 ws2' ⋆
        array64 h.sim_sig vs2.sim_sig ⋆ array (t := i32) h.extend_stk vs2.extend_stk ⋆
        array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R) m' ↔
      (array (t := i32) h.work_stk2 ws2' ⋆
        (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
          array (t := i32) h.arena vs2.arena ⋆
          array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
          array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
          array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array64 h.sim_sig vs2.sim_sig ⋆
          array (t := i32) h.extend_stk vs2.extend_stk ⋆
          array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) m' := fun ws2' m' => by
    rw [show (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆
      array (t := i32) h.flags vs2.flags ⋆ array (t := i32) h.arena vs2.arena ⋆
      array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
      array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
      array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array (t := i32) h.work_stk2 ws2' ⋆
      array64 h.sim_sig vs2.sim_sig ⋆ array (t := i32) h.extend_stk vs2.extend_stk ⋆
      array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R) =
      (array (t := i32) h.work_stk2 ws2' ⋆
        (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
          array (t := i32) h.arena vs2.arena ⋆
          array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
          array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
          array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array64 h.sim_sig vs2.sim_sig ⋆
          array (t := i32) h.extend_stk vs2.extend_stk ⋆
          array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) by ac_rfl]
  have hupd : ∀ ws2' m', ws2'.length = vs2.work_stk2.length →
      (array (t := i32) h.work_stk2 ws2' ⋆
        (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
          array (t := i32) h.arena vs2.arena ⋆
          array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
          array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
          array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array64 h.sim_sig vs2.sim_sig ⋆
          array (t := i32) h.extend_stk vs2.extend_stk ⋆
          array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) m' →
      WunitInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2' } m' := fun ws2' m' hl hm' =>
    ⟨hinv2.fr, hinv2.ext_len, wunit_arrLens_ws2 hinv2.lens hl, hinv2.vals, hinv2.qs, hinv2.sc,
     hinv2.scr, hinv2.hhi, hinv2.ar, hinv2.srch, hinv2.nd, hinv2.wat, hinv2.refs,
     (hsep ws2' m').mpr hm'⟩
  unfold wunitOccDecBinExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (α := List (BitVec 32))
          (WunitOccAInv F hp h h2 vs2 R) ?_ ?_
        · rintro _ ws2a mA ⟨hws2a, hmA⟩
          rw [Blocks.get_here]
          have hmA' := (hsep ws2a mA).mpr hmA
          clear hmA
          refine wp_join_state0 (α := List (BitVec 32))
            (WunitOccBInv F F_cur hp h h2 vs vs2 R)
            (fun _ ws2b mB hinvB => by rw [Blocks.get_here]; exact hJ ws2b mB hinvB) ?_
          intro _ hJo
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_state0 (α := List (BitVec 32))
                  (WunitOccBInv F F_cur hp h h2 vs vs2 R)
                  (fun _ ws2b mB hinvB => by rw [Blocks.get_here]; exact hJo ws2b mB hinvB) ?_
                intro _ hJo2
                rw [hpw2]
                exact wunit_occ_dec_sub_wp (by omega) (by omega) ((hsep ws2a mA).mp hmA')
                  fun ws2b mB hlenB hmB => hJo2 ws2b mB (hupd ws2b mB (hlenB.trans hws2a) hmB)
            · ftactic => exact hJo ws2a mA (hupd ws2a mA hws2a ((hsep ws2a mA).mp hmA'))
        · intro _ hJb
          rw [hpw2]
          exact wunit_occ_dec_sub_wp (by omega) (by omega) ((hsep vs2.work_stk2 m2).mp hmem)
            fun ws2a mA hlenA hmA => hJb ws2a mA ⟨hlenA, hmA⟩
    · ftactic => exact hJ vs2.work_stk2 m2 hinv2

private theorem wunit_hidx_branch_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64} {J : Cont [i32]}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hJ : ∀ (xs : Tup Val [i32]) (m1 : Mem 64),
      xs.1.toNat = bveHeapIdx h ∧ m = m1 → J xs m1) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 928, ())⟩ fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun ld =>
       Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 .bool (by decide),
         (Arg.var ld, Arg.imm 16384, ())⟩ fun p1 =>
       Expr.jnz (Arg.var p1.fst) (Expr.jump J (Arg.imm 4133, ()))
         (Expr.jump J (Arg.imm 1059, ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine ⟨wunit_bveHeapIdx_of_ge ?_, rfl⟩
        have hge : (16384 : BitVec 64).toNat ≤ h.scratch_cap.toNat := by assumption
        rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hge; exact hge
    · ftactic =>
        refine ⟨wunit_bveHeapIdx_of_lt ?_, rfl⟩
        have hlt : ¬ (16384 : BitVec 64).toNat ≤ h.scratch_cap.toNat := by assumption
        rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hlt; exact hlt

private noncomputable def wunitPushCandExpr {τ : List Ty}
    (hp fl_p vals_p scr_p cv : BitVec 64) (v bv hidx : BitVec 32)
    (J : Cont []) : Expr Val Cont τ :=
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
    (Arg.var p0.fst, Arg.var cv, ())⟩ fun p1 =>
  Expr.jnz (Arg.var p1.fst)
    (Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide), (Arg.var v, Arg.var bv, ())⟩ fun p2 =>
     Expr.jnz (Arg.var p2.fst)
       (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p3 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p3.fst, Arg.imm 4, ())⟩ fun p4 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p4.fst, ())⟩ fun p5 =>
        Expr.load i32 (Arg.var p5.fst) fun ld0 =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var ld0, Arg.imm 1, ())⟩ fun p6 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
          (Arg.var p6.fst, Arg.imm 0, ())⟩ fun p7 =>
        Expr.jnz (Arg.var p7.fst)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p8 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p8.fst, Arg.imm 4, ())⟩ fun p9 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p9.fst, ())⟩ fun p10 =>
           Expr.load i32 (Arg.var p10.fst) fun ld1 =>
           Expr.let_ ⟨OpCode.and i32, (Arg.var ld1, Arg.imm 2, ())⟩ fun p11 =>
           Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
             (Arg.var p11.fst, Arg.imm 0, ())⟩ fun p12 =>
           Expr.jnz (Arg.var p12.fst)
             (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p13 =>
              Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p14 =>
              Expr.let_ ⟨OpCode.shl i64, (Arg.var p13.fst, Arg.var p14.fst, ())⟩ fun p15 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var vals_p, Arg.var p15.fst, ())⟩ fun p16 =>
              Expr.load i8 (Arg.var p16.fst) fun ld2 =>
              Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p17 =>
              Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld2, ())⟩ fun p18 =>
              Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p17.fst, ())⟩ fun p19 =>
              Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
                (Arg.var p18.fst, Arg.var p19.fst, ())⟩ fun p20 =>
              Expr.jnz (Arg.var p20.fst)
                (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p21 =>
                 Expr.let_ ⟨OpCode.mul i64, (Arg.var p21.fst, Arg.imm 4, ())⟩ fun p22 =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p22.fst, ())⟩ fun p23 =>
                 Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, ())⟩ fun p24 =>
                 Expr.let_ ⟨OpCode.mul i64, (Arg.var p24.fst, Arg.imm 4, ())⟩ fun p25 =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var fl_p, Arg.var p25.fst, ())⟩ fun p26 =>
                 Expr.load i32 (Arg.var p26.fst) fun ld3 =>
                 Expr.let_ ⟨OpCode.or i32, (Arg.var ld3, Arg.imm 16, ())⟩ fun p27 =>
                 Expr.store (Arg.var p27.fst) (Arg.var p23.fst)
                   (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var hidx, ())⟩ fun p28 =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p28.fst, Arg.imm 4, ())⟩ fun p29 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var scr_p, Arg.var p29.fst, ())⟩ fun p30 =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var hidx, ())⟩ fun p31 =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p31.fst, Arg.imm 4, ())⟩ fun p32 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var scr_p, Arg.var p32.fst, ())⟩ fun p33 =>
                    Expr.load i32 (Arg.var p33.fst) fun ld4 =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld4, ())⟩ fun p34 =>
                    Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
                      (Arg.var hp, Arg.var p34.fst, Arg.var v, ()) fun p35 =>
                    Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p35.fst, ())⟩ fun p36 =>
                    Expr.store (Arg.var p36.fst) (Arg.var p30.fst) (Expr.jump J ())))
                (Expr.jump J ()))
             (Expr.jump J ()))
          (Expr.jump J ()))
       (Expr.jump J ()))
    (Expr.jump J ())

private theorem wunit_push_cand_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {v bv hidx : BitVec 32}
    {h hC : FullHdr} {vs vsC : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv : WunitInv F F_cur hp h vs R hC vsC mC)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ vsC' mC', vsC'.arena = vsC.arena →
      WunitInv F F_cur hp h vs R hC vsC' mC' → J () mC') :
    wp Γ Q X (wunitPushCandExpr hp h.flags h.values h.scratch_buf h.cur_vars v bv hidx J) mC := by
  have hmx := hb.max_vars_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hsc
  have hcv := hb.cur_vars_le
  obtain ⟨hvaC_len, hflC_len, _, _, _, _, hscrC_len⟩ := wunit_inv_lens hinv
  have _hvaC_bd : vsC.values.length < 2 ^ 32 := by omega
  have _hflC_bd : vsC.flags.length < 2 ^ 30 := by omega
  have _hscrC_bd : vsC.scratch_buf.length < 2 ^ 30 := by omega
  have hhidx_lt : hidx.toNat < vsC.scratch_buf.length := by
    rw [hscrC_len, hhidx]; exact wunit_bveHeapIdx_lt hb
  have hmC := hinv.mem
  unfold wunitPushCandExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 fl1 hfl1_eq hfl1_len hm1
        refine wunit_push_call hb hPush hinv hhidx (by simpa only [sep_assoc] using hm1)
          (fun hlen' ws1' ss' m2 hbd hws1' hss' hm2 => ?_)
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m3 scr1 hscr1_eq _ hm3
            let vsC' :=
              { vsC with flags := fl1, work_stk1 := ws1', sim_sig := ss', scratch_buf := scr1 }
            exact hJ vsC' m3 rfl
              (wunit_inv_after_push hb hinv hhidx hfl1_len hws1' hss' hbd hscr1_eq
                (by simpa only [sep_assoc] using hm3))
    all_goals (ftactic => exact hJ vsC mC rfl hinv)

private noncomputable def wunitBinBranchExpr {τ : List Ty}
    (hp wvec_p fl_p vals_p scr_p cv : BitVec 64)
    (blk_lit ot old_b old_o bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
    (Arg.var hp, Arg.var blk_lit, Arg.var ot, ()) fun _ =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var ot, Arg.imm 1, ())⟩ fun p =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
      fun Js => wunitPushCandExpr hp fl_p vals_p scr_p cv p.fst bv hidx Js.fst) Blocks.nil)
    fun Jb => wunitOccDecBinExpr hp wvec_p blk_lit ot old_b old_o Jb.fst

private theorem wunit_bin_branch_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {blk_lit ot old_b old_o bv hidx : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinvL : WunitInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ hK vsK mK, WunitInv F F_cur hp h vs R hK vsK mK → J () mK) :
    wp Γ Q X (wunitBinBranchExpr hp hL.watch_vec h.flags h.values h.scratch_buf h.cur_vars
      blk_lit ot old_b old_o bv hidx J) mL := by
  have hpwvL : hL.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hinvL.fr.cfg
  unfold wunitBinBranchExpr
  refine wunit_delBin_call hb hDb hinvL hblk hot_lt
    (fun h2 vs2 m2 hinv2 _ _ => ?_)
  refine wp_join_state0 (α := List (BitVec 32))
    (fun ws2' m' => WunitInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2' } m')
    (fun _ ws2' m2' hinv2' => ?_)
    (fun _ hJocc => by rw [hpwvL]; exact wunit_occ_dec_bin_wp hb hinv2 hblk hot_lt hJocc)
  rw [Blocks.get_here]
  let vs2' := { vs2 with work_stk2 := ws2' }
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (α := FullHdr × ArrVals)
        (fun (hK, vsK) mK => WunitInv F F_cur hp h vs R hK vsK mK)
        (fun _ ⟨hK, vsK⟩ mK hinvK => by rw [Blocks.get_here]; exact hJ hK vsK mK hinvK)
        (fun _ hK => ?_)
      exact wunit_push_cand_wp hb hPush hinv2' hhidx
        fun vsK mK _ hinvK => hK (h2, vsK) mK hinvK

private noncomputable def wunitLargeLoopExpr {τ : List Ty}
    (hp ar_p fl_p vals_p scr_p cv : BitVec 64)
    (crW sz bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun j =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide),
      (Arg.var j.fst, Arg.var sz, ())⟩ fun p0 =>
    Expr.jnz (Arg.var p0.fst)
      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var crW, ())⟩ fun p1 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p1.fst, Arg.imm 3, ())⟩ fun p2 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var j.fst, ())⟩ fun p3 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p2.fst, Arg.var p3.fst, ())⟩ fun p4 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p4.fst, Arg.imm 4, ())⟩ fun p5 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var ar_p, Arg.var p5.fst, ())⟩ fun p6 =>
       Expr.load i32 (Arg.var p6.fst) fun ld =>
       Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p7 =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         Expr.let_ ⟨OpCode.add i32, (Arg.var j.fst, Arg.imm 1, ())⟩ fun p8 =>
         Expr.jump Js.fst (Arg.var p8.fst, ())) Blocks.nil) fun Js2 =>
       wunitPushCandExpr hp fl_p vals_p scr_p cv p7.fst bv hidx Js2.fst)
      (Expr.jump J ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private noncomputable def WunitJInv (F : ElimExtraFrame) (F_cur : List (List Nat))
    (hp : BitVec 64) (sz : BitVec 32) (h h3 : FullHdr) (vs vs3 : ArrVals)
    (R : Mem 64 → Prop) : (BitVec 32 × ArrVals) → Mem 64 → Prop :=
  fun (j, vsJ) mJ =>
    j.toNat ≤ sz.toNat ∧ vsJ.arena = vs3.arena ∧ WunitInv F F_cur hp h vs R h3 vsJ mJ

private noncomputable def WunitJStepInv (F : ElimExtraFrame) (F_cur : List (List Nat))
    (hp : BitVec 64) (h h3 : FullHdr) (vs vs3 : ArrVals) (R : Mem 64 → Prop) :
    ArrVals → Mem 64 → Prop :=
  fun vsN mN => vsN.arena = vs3.arena ∧ WunitInv F F_cur hp h vs R h3 vsN mN

private theorem wunit_large_loop_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {crW sz bv hidx : BitVec 32}
    {h h3 : FullHdr} {vs vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv3 : WunitInv F F_cur hp h vs R h3 vs3 m3)
    (hcr_sz : crW.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hK : ∀ vsJ mJ, WunitInv F F_cur hp h vs R h3 vsJ mJ → J () mJ) :
    wp Γ Q X (wunitLargeLoopExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      crW sz bv hidx J) m3 := by
  have hac := hb.arena_cap_lt; unfold dimacsBound at hac
  unfold wunitLargeLoopExpr
  refine wp_while_state1 (t := i32) (α := BitVec 32 × ArrVals) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat) (WunitJInv F F_cur hp sz h h3 vs vs3 R) ?_ ?_
  · intro _ hJLoop
    sym =>
      fsteps_nogrp
      ftactic => exact hJLoop (0#32, vs3) m3 ⟨Nat.zero_le _, rfl, hinv3⟩
  · rintro _ ⟨j, vsJ⟩ mJ ⟨hj_le, harJ, hinvJ⟩ hJLoop
    rw [Blocks.get_here]; dsimp only
    have hmJ := hinvJ.mem
    obtain ⟨_, _, _, harJ_len, _, _, _⟩ := wunit_inv_lens hinvJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < sz.toNat := by assumption
          have hj1_n : (j + 1#32).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hcrj_lt : crW.toNat + 3 + j.toNat < vsJ.arena.length := by omega
          have _harJ_bd : vsJ.arena.length < 2 ^ 30 := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state0 (α := ArrVals)
                (WunitJStepInv F F_cur hp h h3 vs vs3 R)
                (fun _ vsN mN ⟨harN, hinvN⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hJLoop (j + 1#32, vsN) mN (by dsimp only; rw [hj1_n]; omega)
                        ⟨by rw [hj1_n]; omega, harN, hinvN⟩)
                (fun _ hN => ?_)
              exact wunit_push_cand_wp hb hPush hinvJ hhidx
                fun vsN mN harEq hinvN => hN vsN mN ⟨harEq.trans harJ, hinvN⟩
      · ftactic => exact hK vsJ mJ hinvJ

private noncomputable def wunitLargeBranchExpr {τ : List Ty}
    (hp ar_p fl_p vals_p scr_p cv : BitVec 64)
    (crW hdrW bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
    (Arg.var hp, Arg.var hdrW, ()) fun _ =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var crW, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p0.fst, Arg.imm 2, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p1.fst, Arg.imm 4, ())⟩ fun p2 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ar_p, Arg.var p2.fst, ())⟩ fun p3 =>
  Expr.load i32 (Arg.var p3.fst) fun sz =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var crW, ())⟩ fun p4 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p4.fst, Arg.imm 4, ())⟩ fun p5 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ar_p, Arg.var p5.fst, ())⟩ fun p6 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var hdrW, Arg.imm 524288, ())⟩ fun p7 =>
  Expr.store (Arg.var p7.fst) (Arg.var p6.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p8 =>
     Expr.load i64 (Arg.var p8.fst) fun ld0 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var ld0, Arg.imm 3, ())⟩ fun p9 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var sz, ())⟩ fun p10 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var p9.fst, Arg.var p10.fst, ())⟩ fun p11 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p12 =>
     Expr.store (Arg.var p11.fst) (Arg.var p12.fst)
       (wunitLargeLoopExpr hp ar_p fl_p vals_p scr_p cv crW sz bv hidx J))

private theorem wunit_large_branch_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {crW hdrW bv hidx : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinvL : WunitInv F F_cur hp h vs R hL vsL mL)
    (hrefL : crW.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hw_ar : crW.toNat < vsL.arena.length) (hw2_ar : crW.toNat + 2 < vsL.arena.length)
    (hhdrW : hdrW = vsL.arena[crW.toNat]'hw_ar)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hK : ∀ hK vsK mK, WunitInv F F_cur hp h vs R hK vsK mK → J () mK) :
    wp Γ Q X (wunitLargeBranchExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      crW hdrW bv hidx J) mL := by
  have hac := hb.arena_cap_lt; unfold dimacsBound at hac
  have hal := hb.arena_len_le
  have har_lenL := (wunit_inv_lens hinvL).2.2.2.1
  have halL_n : hL.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hinvL.fr.arena_len
  have hwf := hinvL.ar.refs_wf _ hrefL
  have _har_bd : vsL.arena.length < 2 ^ 30 := by omega
  unfold wunitLargeBranchExpr
  refine wp_call_of_spec _ _ (hDec _ mL _ X ?_)
  dsimp only [decClauseCountSpecWith, vals, Arg.val]
  refine ⟨hL,
    array (t := i8) h.values vsL.values ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.watch_vec vsL.watch_vec ⋆
      array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.q_stamp vsL.q_stamp ⋆
      array64 h.score vsL.score ⋆ array (t := i32) h.work_stk1 vsL.work_stk1 ⋆
      array (t := i32) h.work_stk2 vsL.work_stk2 ⋆ array64 h.sim_sig vsL.sim_sig ⋆
      array (t := i32) h.extend_stk vsL.extend_stk ⋆
      array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ R,
    wunit_sep_dec.mp hinvL.mem, fun m2 hm2 => ?_⟩
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = decClauseCountHdr hL hdrW := ⟨_, rfl⟩
  have hm2' : (Eq (h2.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.flags vsL.flags ⋆ array (t := i32) h.arena vsL.arena ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
      array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
      array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.extend_stk vsL.extend_stk ⋆
      array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ F hp h2 ⋆ R) m2 := by
    rw [hh2]; exact wunit_sep_dec.mpr hm2
  clear hm2
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ar1 har1 _ _ m3 hm3
      have har1_eq : ar1 =
          vsL.arena.set crW.toNat (arenaHdr vsL.arena crW.toNat ||| 0x00080000#32) := by
        rw [har1]; unfold arenaHdr
        rw [List.getElem?_eq_getElem hw_ar, Option.getD_some, ← hhdrW]
      let sz := vsL.arena[crW.toNat + 2]'hw2_ar
      obtain ⟨h3, hh3⟩ : ∃ h3, h3 =
          h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64) := ⟨_, rfl⟩
      have hm3_g : (Eq (h3.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
          array (t := i32) h.flags vsL.flags ⋆ array (t := i32) h.arena ar1 ⋆
          array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
          array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
          array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
          array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.extend_stk vsL.extend_stk ⋆
          array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ F hp h2 ⋆ R) m3 := by
        rw [hh3]; simpa only [sep_assoc] using hm3
      have hinv3 := wunit_after_mark_garb hF hinvL hrefL hw_ar hw2_ar (by omega)
        har1_eq hhdrW rfl hh2 hh3 hm3_g
      have hsz_eq : sz.toNat = arenaClauseSize vsL.arena crW.toNat := by
        unfold arenaClauseSize; simp only [sz]
        rw [List.getElem?_eq_getElem hw2_ar, Option.getD_some]
      have hcr_sz : crW.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat := by
        have hwf2 := hwf.2.2; rw [← hsz_eq] at hwf2; have hwf1 := hwf.1; omega
      exact wunit_large_loop_wp hb hPush hinv3 hcr_sz hhidx fun vsJ mJ hinvJ =>
        hK h3 vsJ mJ hinvJ

private c0_subexpr_slice! wunitEntrySlice from kissat_bve_weaken_unit_body at
  []
  cut [kLoop at [to_jnz 2, jnzF, to_group, body 0, to_group]]

private c0_subexpr! wunitIterSub from kissat_bve_weaken_unit_body at
  [to_jnz 2, jnzF, to_group, body 0, to_group, body 0]

private c0_subexpr_slice! wunitIterSlice from wunitIterSub at
  []
  cut [kBin at [to_jnz, jnzT, to_group, entry, to_jnz, jnzT],
       kLarge at [to_jnz, jnzT, to_group, entry, to_jnz, jnzF],
       kExit at [to_jnz, jnzF]]

private c0_subexpr! wunitIterBinSub from wunitIterSub at
  [to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr_slice! wunitIterBinSlice from wunitIterBinSub at
  []
  cut [kBinCall at [to_call]]

private c0_subexpr! wunitIterLargeSub from wunitIterSub at
  [to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private c0_subexpr! wunitExitSub from wunitIterSub at
  [to_jnz, jnzF]

private noncomputable def WunitLpInv (F : ElimExtraFrame) (F_cur : List (List Nat))
    (hp : BitVec 64) (cnt : BitVec 32) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 32 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (i, hL, vsL) mL => i.toNat ≤ cnt.toNat ∧ WunitInv F F_cur hp h vs R hL vsL mL

private noncomputable def WunitPairInv (F : ElimExtraFrame) (F_cur : List (List Nat))
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hJ, vsJ) mJ => WunitInv F F_cur hp h vs R hJ vsJ mJ

private theorem wunit_entry_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {blk_lit cnt : BitVec 32} {h : FullHdr}
    {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kLoop : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hZero : Q (true, ()) m)
    (hFull : Q (false, ()) m)
    (hGo : h.extend_len.toNat < h.extend_cap.toNat → ∀ (hidx : BitVec 32),
      hidx.toNat = bveHeapIdx h →
      wp Γ Q X (kLoop h.scratch_buf h.arena h.flags h.values h.cur_vars hidx
        (blk_lit >>> 1#32)) m) :
    wp Γ Q X (wunitEntrySlice hp blk_lit cnt kLoop) m := by
  unfold wunitEntrySlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hZero
    · ftactic => exact hFull
    · ftactic =>
        have hel_lt : h.extend_len.toNat < h.extend_cap.toNat := by omega
        refine wp_join_group (ts := [i32])
          (fun (hidx, ()) mJ => hidx.toNat = bveHeapIdx h ∧ m = mJ) ?_ ?_
        · rintro _ ⟨hidx, ⟨⟩⟩ mJ ⟨hhidx, rfl⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic => exact hGo hel_lt hidx hhidx
        · intro _ hJ
          dsimp only
          exact wunit_hidx_branch_wp (h := h) hm fun ⟨hidx, _⟩ m1 hres => hJ (hidx, ()) m1 hres

private theorem wunit_iter_slice_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost}
    {hp scr_p : BitVec 64} {off cnt i : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {scrL : List (BitVec 32)} {R R_sb : Mem 64 → Prop} {mL : Mem 64}
    {J_lp : Cont [i32]}
    {kBin kLarge : BitVec 32 → Tup Cont [[]] → Expr Val Cont [.bool]}
    {kExit : Expr Val Cont [.bool]}
    (hscr_lt64 : off.toNat + cnt.toNat ≤ scrL.length)
    (hscr_ub : scrL.length < 2 ^ 30)
    (hm_sb : (array (t := i32) scr_p scrL ⋆ R_sb) mL)
    (hLoop : ∀ (s : BitVec 32 × FullHdr × ArrVals) (m' : Mem 64),
      cnt.toNat - s.1.toNat < cnt.toNat - i.toNat →
      WunitLpInv F F_cur hp cnt h vs R s m' → J_lp (s.1, ()) m')
    (hBin : i.toNat < cnt.toNat → ∀ (hidx_lt : off.toNat + i.toNat < scrL.length)
      (J_nxt : Cont []),
      (∀ hJ vsJ mJ, WunitInv F F_cur hp h vs R hJ vsJ mJ → J_nxt () mJ) →
      (scrL[off.toNat + i.toNat]'hidx_lt &&& 2147483648#32) ≠ 0#32 →
      wp Γ Q X (kBin (scrL[off.toNat + i.toNat]'hidx_lt) (J_nxt, ())) mL)
    (hLarge : i.toNat < cnt.toNat → ∀ (hidx_lt : off.toNat + i.toNat < scrL.length)
      (J_nxt : Cont []),
      (∀ hJ vsJ mJ, WunitInv F F_cur hp h vs R hJ vsJ mJ → J_nxt () mJ) →
      (scrL[off.toNat + i.toNat]'hidx_lt &&& 2147483648#32) = 0#32 →
      wp Γ Q X (kLarge (scrL[off.toNat + i.toNat]'hidx_lt) (J_nxt, ())) mL)
    (hExit : wp Γ Q X kExit mL) :
    wp Γ Q X (wunitIterSlice off cnt scr_p (J_lp, ()) i kBin kLarge kExit) mL := by
  unfold wunitIterSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi_lt : i.toNat < cnt.toNat := by assumption
        have hidx_lt : off.toNat + i.toNat < scrL.length := by omega
        have hoffi_n : (off + i).toNat = off.toNat + i.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hoffi_lt : (off + i).toNat < scrL.length := by rw [hoffi_n]; exact hidx_lt
        have hi1_n : (i + 1#32).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state0 (α := FullHdr × ArrVals)
              (WunitPairInv F F_cur hp h vs R) ?_ ?_
            · rintro _ ⟨hJ, vsJ⟩ mJ hinvJ
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hLoop (i + 1#32, hJ, vsJ) mJ
                    (by dsimp only; rw [hi1_n]; omega)
                    ⟨by rw [hi1_n]; omega, hinvJ⟩
            · intro J_nxt hJ_nxt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hBin hi_lt hidx_lt J_nxt (fun hK vsK mK hk => hJ_nxt (hK, vsK) mK hk)
                      (by assumption)
                · ftactic =>
                    exact hLarge hi_lt hidx_lt J_nxt (fun hK vsK mK hk => hJ_nxt (hK, vsK) mK hk)
                      (by assumption)
    · ftactic => exact hExit

private theorem wunit_iter_bin_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {blk_lit w : BitVec 32} {h hL : FullHdr} {wvecL : List (BitVec 32)}
    {R_wv : Mem 64 → Prop} {mL : Mem 64}
    {kBinCall : BitVec 32 → BitVec 64 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hb : BveWeakenBounds h) (hwv_l : wvecL.length = 4 * h.max_vars.toNat)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hm_wv : (Eq (hL.At hp) ⋆ array (t := i32) hL.watch_vec wvecL ⋆ R_wv) mL)
    (hk : ∀ (old_b old_o : BitVec 32),
      wp Γ Q X (kBinCall (w &&& 0x7FFFFFFF#32) hL.watch_vec old_b old_o) mL) :
    wp Γ Q X (wunitIterBinSlice hp blk_lit w kBinCall) mL := by
  unfold wunitIterBinSlice
  have hmx := hb.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  sym =>
    fsteps_nogrp
    ftactic => exact hk _ _

private theorem wunit_iter_bin_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {blk_lit hidx bv w : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {J_nxt : Cont []}
    (hb : BveWeakenBounds h)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinvL : WunitInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ hK vsK mK, WunitInv F F_cur hp h vs R hK vsK mK → J_nxt () mK) :
    wp Γ Q X (wunitIterBinSub hp blk_lit h.scratch_buf h.flags h.values h.cur_vars hidx bv w
      (J_nxt, ())) mL := by
  have hwv_l := (wunit_inv_lens hinvL).2.2.1
  have hpwvL : hL.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hinvL.fr.cfg
  have hm_wv : (Eq (hL.At hp) ⋆ array (t := i32) hL.watch_vec vsL.watch_vec ⋆
      (array (t := i8) h.values vsL.values ⋆ array (t := i32) h.flags vsL.flags ⋆
        array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
        array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
        array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
        array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.extend_stk vsL.extend_stk ⋆
        array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R)) mL := by
    rw [hpwvL]; exact sep_cast hinvL.mem (by ac_rfl)
  fsplit_wp (wunit_iter_bin_slice_wp hb hwv_l hblk hot_lt hm_wv (fun _ _ => by
    clear hm_wv
    exact wunit_bin_branch_wp hb hDb hPush hinvL hblk hot_lt hhidx hJ))

private theorem wunit_iter_large_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {hidx bv w : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {J_nxt : Cont []}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinvL : WunitInv F F_cur hp h vs R hL vsL mL)
    (hrefL : w.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ hK vsK mK, WunitInv F F_cur hp h vs R hK vsK mK → J_nxt () mK) :
    wp Γ Q X (wunitIterLargeSub hp h.scratch_buf h.arena h.flags h.values h.cur_vars hidx bv w
      (J_nxt, ())) mL := by
  unfold wunitIterLargeSub
  have hac := hb.arena_cap_lt; unfold dimacsBound at hac
  have hal := hb.arena_len_le
  have har_lenL := (wunit_inv_lens hinvL).2.2.2.1
  have halL_n : hL.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hinvL.fr.arena_len
  have hwf := hinvL.ar.refs_wf _ hrefL
  have hw_ar : w.toNat < vsL.arena.length := by omega
  have hw2_ar : w.toNat + 2 < vsL.arena.length := by omega
  have _har_bd : vsL.arena.length < 2 ^ 30 := by omega
  have hm_ar : (array (t := i32) h.arena vsL.arena ⋆
      (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
        array (t := i32) h.flags vsL.flags ⋆ array (t := i32) h.watch_vec vsL.watch_vec ⋆
        array (t := i32) h.watch_stk vsL.watch_stk ⋆
        array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
        array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
        array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.extend_stk vsL.extend_stk ⋆
        array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R)) mL :=
    sep_cast hinvL.mem (by ac_rfl)
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm_ar
      refine wp_join_state0 (α := FullHdr × ArrVals)
        (WunitPairInv F F_cur hp h vs R)
        (fun _ ⟨hK, vsK⟩ mK hinvK => by rw [Blocks.get_here]; exact hJ hK vsK mK hinvK)
        (fun _ hK => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact wunit_large_branch_wp hb hF hDec hPush hinvL hrefL hw_ar hw2_ar rfl hhidx
              fun hN vsN mN hinvN => hK (hN, vsN) mN hinvN
        · ftactic => exact hK (hL, vsL) mL hinvL

private theorem wunit_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {blk_lit : BitVec 32} {hL : FullHdr} {extL : List (BitVec 32)}
    {R_ext : Mem 64 → Prop} {mL : Mem 64}
    (hel_lt : hL.extend_len.toNat < extL.length)
    (_hext_ub : extL.length < 2 ^ 30)
    (hm_ext : (Eq (hL.At hp) ⋆ array (t := i32) hL.extend_stk extL ⋆ R_ext) mL)
    (hk : ∀ (ext1 : List (BitVec 32)) (m1 : Mem 64),
      ext1.length = extL.length →
      (Eq ((hL.set_extend_len (hL.extend_len + 1#64)).At hp) ⋆
        array (t := i32) hL.extend_stk ext1 ⋆ R_ext) m1 →
      Q (true, ()) m1) :
    wp Γ Q X (wunitExitSub hp blk_lit) mL := by
  unfold wunitExitSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ext1 hext1 _ _ m1 hm1
      exact hk ext1 m1 (by rw [hext1, List.length_set]) (by simpa only [sep_assoc] using hm1)

private theorem wunit_iter_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {blk_lit off cnt hidx i : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {J_lp : Cont [i32]}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hel_lt : h.extend_len.toNat < h.extend_cap.toNat)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hcap_bd : off.toNat + cnt.toNat ≤ h.scratch_cap.toNat)
    (hdisj : off.toNat + cnt.toNat ≤ bveHeapIdx h)
    (hit : ∀ k < cnt.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[off.toNat + k]?.getD 0#32))
    (hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hinvL : WunitInv F F_cur hp h vs R hL vsL mL)
    (hLoop : ∀ (s : BitVec 32 × FullHdr × ArrVals) (m' : Mem 64),
      cnt.toNat - s.1.toNat < cnt.toNat - i.toNat →
      WunitLpInv F F_cur hp cnt h vs R s m' → J_lp (s.1, ()) m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BveWeakenFrame h h' → ArrLensOk h' bveWeakenUnitArrs vs' →
      vs'.values = vs.values → vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
      ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
      Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs'.arena vs'.watch_vec vs'.watch_stk →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (wunitIterSub hp blk_lit off cnt h.scratch_buf h.arena h.flags h.values
      h.cur_vars hidx (blk_lit >>> 1#32) (J_lp, ()) i) mL := by
  have hsc := hb.scratch_cap_lt; have hec := hb.extend_cap_lt
  unfold dimacsBound at hsc hec
  obtain ⟨_, _, _, _, _, hext_lenL, hscr_lenL⟩ := wunit_inv_lens hinvL
  have hm_sb : (array (t := i32) h.scratch_buf vsL.scratch_buf ⋆
      (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
        array (t := i32) h.flags vsL.flags ⋆ array (t := i32) h.arena vsL.arena ⋆
        array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
        array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
        array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
        array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.extend_stk vsL.extend_stk ⋆
        F hp hL ⋆ R)) mL :=
    sep_cast hinvL.mem (by ac_rfl)
  fsplit_wp (wunit_iter_slice_wp (F := F) (F_cur := F_cur) (hp := hp) (h := h) (vs := vs)
    (R := R) (by rw [hscr_lenL]; exact hcap_bd) (by rw [hscr_lenL]; omega) hm_sb hLoop
    (fun hi_lt hidx_lt J_nxt hJ_nxt hbin => by
      clear hm_sb
      have hscr_i := hinvL.scr.2 (off.toNat + i.toNat) (by rw [hscr_len0]; omega)
        (Or.inl (by omega))
      have hw_eq : vs.scratch_buf[off.toNat + i.toNat]?.getD 0#32 =
          vsL.scratch_buf[off.toNat + i.toNat]'hidx_lt := by
        rw [← hscr_i, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      have hitem := hit i.toNat hi_lt; rw [hw_eq] at hitem
      unfold BveWeakItemOk at hitem; rw [ite_eq_left hbin] at hitem
      exact wunit_iter_bin_wp hb hDb hPush hinvL hblk hitem hhidx hJ_nxt)
    (fun hi_lt hidx_lt J_nxt hJ_nxt hnb => by
      clear hm_sb
      have hscr_i := hinvL.scr.2 (off.toNat + i.toNat) (by rw [hscr_len0]; omega)
        (Or.inl (by omega))
      have hw_eq : vs.scratch_buf[off.toNat + i.toNat]?.getD 0#32 =
          vsL.scratch_buf[off.toNat + i.toNat]'hidx_lt := by
        rw [← hscr_i, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      have hitem := hit i.toNat hi_lt; rw [hw_eq] at hitem
      unfold BveWeakItemOk at hitem; rw [ite_eq_right (fun hne => hne hnb)] at hitem
      have hrefL : (vsL.scratch_buf[off.toNat + i.toNat]'hidx_lt).toNat ∈
          arenaClauseRefs vsL.arena hL.arena_len.toNat := by
        rw [hinvL.refs]; exact hitem
      exact wunit_iter_large_wp hb hF hDec hPush hinvL hrefL hhidx hJ_nxt)
    (by
      clear hm_sb
      have hel_ltL : hL.extend_len.toNat < vsL.extend_stk.length := by
        rw [hinvL.ext_len, hext_lenL]; exact hel_lt
      have hptrs_ext : hL.extend_stk = h.extend_stk :=
        congrArg FullHdrCfg.extend_stk hinvL.fr.cfg
      have hm_ext : (Eq (hL.At hp) ⋆ array (t := i32) hL.extend_stk vsL.extend_stk ⋆
          (array (t := i8) h.values vsL.values ⋆ array (t := i32) h.flags vsL.flags ⋆
            array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.watch_vec vsL.watch_vec ⋆
            array (t := i32) h.watch_stk vsL.watch_stk ⋆
            array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
            array (t := i32) h.work_stk1 vsL.work_stk1 ⋆
            array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
            array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.scratch_buf vsL.scratch_buf ⋆
            F hp hL ⋆ R)) mL := by
        rw [hptrs_ext]; exact sep_cast hinvL.mem (by ac_rfl)
      exact wunit_exit_wp hel_ltL (by rw [hext_lenL]; omega) hm_ext fun ext1 m1 hext1_l hm1 => by
        have hel1_n : (hL.extend_len + 1#64).toNat = hL.extend_len.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        let hFin := hL.set_extend_len (hL.extend_len + 1#64)
        let vsFin := { vsL with extend_stk := ext1 }
        have hFeq : F hp hL = F hp hFin := hF hp hL hFin rfl
        have hecL : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hinvL.fr.cfg
        refine hQ true hFin vsFin m1
          (wunit_frame_ext hinvL.fr (by rw [hel1_n, hecL, hinvL.ext_len]; omega))
          (wunit_arrLens_ext hinvL.lens hext1_l)
          hinvL.vals hinvL.qs hinvL.sc hinvL.scr hinvL.hhi hinvL.ar hinvL.srch
          hinvL.nd hinvL.wat hinvL.refs ?_
        refine wunit_pack_mem (h0 := h) (hL := hFin) (vsL := vsFin) hinvL.fr.cfg ?_
        rw [← hFeq]; rw [hptrs_ext] at hm1
        exact sep_cast hm1 (by ac_rfl)))

/-- Framed FrameCalc WP soundness proof for `kissat_bve_weaken_unit`. -/
private theorem kissat_bve_weaken_unit_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F)) :
    ∀ a m Q X, bveWeakenUnitSpecWith F a m Q X →
      Func.wp Γ kissat_bve_weaken_unit_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hdisj, hhi, hit, hm, hQ⟩
  have hel : h.extend_len.toNat ≤ h.extend_cap.toNat := hb.extend_len_le
  have hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hm0 := wunit_unpack_mem rfl hm
  have hm_hdr : (Eq (h.At hp) ⋆
      (ArrSet h bveWeakenUnitArrs vs ⋆ F hp h ⋆ R)) m := by
    simpa only [sep_assoc] using hm
  unfold Func.wp
  fsplit_wp (wunit_entry_slice_wp hm_hdr
    (hQ true h vs m (BveWeakenFrame.refl hel) hlens rfl rfl rfl
      (wunit_scrFrame_refl vs.scratch_buf (bveHeapIdx h)) hhi ha hsrch hnd hw rfl hm)
    (hQ false h vs m (BveWeakenFrame.refl hel) hlens rfl rfl rfl
      (wunit_scrFrame_refl vs.scratch_buf (bveHeapIdx h)) hhi ha hsrch hnd hw rfl hm)
    (fun hel_lt hidx hhidx => by
      clear hm_hdr hm
      refine wp_while_state1 (t := i32) (α := BitVec 32 × FullHdr × ArrVals) (fun s => s.1)
        (fun s => cnt.toNat - s.1.toNat) (WunitLpInv F F_cur hp cnt h vs R) ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hLoop (0#32, h, vs) m
              ⟨Nat.zero_le _, BveWeakenFrame.refl hel, rfl, hlens, rfl, rfl, rfl,
               wunit_scrFrame_refl vs.scratch_buf (bveHeapIdx h), hhi, ha, hsrch, hnd, hw,
               rfl, hm0⟩
      · rintro _ ⟨i, hL, vsL⟩ mL ⟨_hi_le, hinvL⟩ hLoop
        rw [Blocks.get_here]
        exact wunit_iter_wp hb hF hDb hDec hPush hel_lt hblk hcap_bd hdisj hit
          hscr_len0 hhidx hinvL hLoop hQ))

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_weaken_unit`. -/
public theorem kissat_bve_weaken_unit_wp (Γ : Env)
    (hDb : Γ.Has "kissat_delete_binary" deleteBinarySpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveWeakenUnitSpec a m Q X →
      Func.wp Γ kissat_bve_weaken_unit_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hdisj, hhi, hit, hm, hQ⟩
  exact kissat_bve_weaken_unit_wp_framed Γ elimEmpFrame elimEmpFrame_ok hDb
    (decClauseCountSpecWith_emp_of_spec hDec)
    (elimHeapPushSpecWith_emp_of_spec hPush)
    (hp, blk_lit, off, cnt, ()) m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hdisj, hhi, hit,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hl' hva hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs hm' =>
        hQ ok h' vs' m' hfr hl' hva hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
