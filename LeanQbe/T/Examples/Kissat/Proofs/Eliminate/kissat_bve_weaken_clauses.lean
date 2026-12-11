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
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_bve_weaken_clauses`
(`Proofs.Eliminate.kissat_bve_weaken_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

private theorem wcls_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveWeakenArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.level vs.level ⋆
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
  simp only [bveWeakenArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem wcls_sep_weakenBin
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) m ↔
    (P0 ⋆ P1 ⋆ P3 ⋆ P12 ⋆ P14 ⋆
      (P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P13 ⋆ P15)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) =
      (P0 ⋆ P1 ⋆ P3 ⋆ P12 ⋆ P14 ⋆
        (P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P13 ⋆ P15)) := by ac_rfl
  rw [heq]

private theorem wcls_sep_delBin
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) m ↔
    (P0 ⋆ P2 ⋆ P5 ⋆ P6 ⋆ P14 ⋆
      (P1 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P15)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) =
      (P0 ⋆ P2 ⋆ P5 ⋆ P6 ⋆ P14 ⋆
        (P1 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P15)) := by ac_rfl
  rw [heq]

private theorem wcls_sep_weakenCls
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) m ↔
    (P0 ⋆ P1 ⋆ P3 ⋆ P4 ⋆ P12 ⋆ P14 ⋆
      (P2 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P13 ⋆ P15)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) =
      (P0 ⋆ P1 ⋆ P3 ⋆ P4 ⋆ P12 ⋆ P14 ⋆
        (P2 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P13 ⋆ P15)) := by ac_rfl
  rw [heq]

private theorem wcls_sep_dec
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) m ↔
    (P0 ⋆ P14 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P15)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) =
      (P0 ⋆ P14 ⋆
        (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P15)) := by ac_rfl
  rw [heq]

private theorem wcls_sep_push
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) m ↔
    (P0 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P11 ⋆ P10 ⋆ P14 ⋆
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P12 ⋆ P13 ⋆ P15)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14 ⋆ P15) =
      (P0 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P11 ⋆ P10 ⋆ P14 ⋆
        (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P12 ⋆ P13 ⋆ P15)) := by ac_rfl
  rw [heq]

private theorem wcls_unpack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenArrs vsL ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.level vsL.level ⋆
      array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
      array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆
      array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL := by
  rw [wcls_arrSet_eq hL vsL] at hm
  have hp1 : hL.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hp2 : hL.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hp3 : hL.level = h0.level := congrArg FullHdrCfg.level hcfg
  have hp4 : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have hp5 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hp6 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hp7 : hL.q_stamp = h0.q_stamp := congrArg FullHdrCfg.q_stamp hcfg
  have hp8 : hL.score = h0.score := congrArg FullHdrCfg.score hcfg
  have hp9 : hL.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have hp9b : hL.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg
  have hp10 : hL.sim_sig = h0.sim_sig := congrArg FullHdrCfg.sim_sig hcfg
  have hp11 : hL.extend_stk = h0.extend_stk := congrArg FullHdrCfg.extend_stk hcfg
  have hp12 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [← hp1, ← hp2, ← hp3, ← hp4, ← hp5, ← hp6, ← hp7, ← hp8, ← hp9, ← hp9b, ← hp10, ← hp11, ← hp12]
  simpa only [sep_assoc] using hm

private theorem wcls_pack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.level vsL.level ⋆
      array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
      array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆
      array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenArrs vsL ⋆ F hp hL ⋆ R) mL := by
  rw [wcls_arrSet_eq hL vsL]
  have hp1 : hL.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hp2 : hL.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hp3 : hL.level = h0.level := congrArg FullHdrCfg.level hcfg
  have hp4 : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have hp5 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hp6 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hp7 : hL.q_stamp = h0.q_stamp := congrArg FullHdrCfg.q_stamp hcfg
  have hp8 : hL.score = h0.score := congrArg FullHdrCfg.score hcfg
  have hp9 : hL.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have hp9b : hL.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg
  have hp10 : hL.sim_sig = h0.sim_sig := congrArg FullHdrCfg.sim_sig hcfg
  have hp11 : hL.extend_stk = h0.extend_stk := congrArg FullHdrCfg.extend_stk hcfg
  have hp12 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp9b, hp10, hp11, hp12]
  simpa only [sep_assoc] using hm

private theorem wcls_scrFrame_refl (s : List (BitVec 32)) (k : Nat) :
    ScrFrame s s k (k + 1) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem wcls_scrFrame_set {s0 s1 : List (BitVec 32)} {k : Nat} {v : BitVec 32}
    (hf : ScrFrame s0 s1 k (k + 1)) :
    ScrFrame s0 (s1.set k v) k (k + 1) := by
  refine ⟨by rw [List.length_set, hf.1], fun i hi hne => ?_⟩
  have hne' : k ≠ i := by omega
  rw [List.getElem?_set_ne hne']
  exact hf.2 i hi hne

private theorem wcls_arrLens_ext {h : FullHdr} {vs : ArrVals} {el' : BitVec 64}
    {ext' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenArrs vs)
    (hext : ext'.length = vs.extend_stk.length) :
    ArrLensOk (h.set_extend_len el') bveWeakenArrs { vs with extend_stk := ext' } := by
  intro a ha; have h0 := hl a ha
  cases a <;> first | exact h0 | exact hext.trans h0

private theorem wcls_arrLens_delBin {h : FullHdr} {vs : ArrVals}
    {wu' nb' : BitVec 64} {fl' wvec' wstk' : List (BitVec 32)}
    (hl : ArrLensOk h bveWeakenArrs vs)
    (hfl : fl'.length = h.max_vars.toNat) (hwv : wvec'.length = 4 * h.max_vars.toNat)
    (hws : wstk'.length = h.wcap.toNat) :
    ArrLensOk ((h.set_wusable wu').set_num_binary nb') bveWeakenArrs
      { vs with flags := fl', watch_vec := wvec', watch_stk := wstk' } := by
  intro a ha; have h0 := hl a ha
  cases a <;> first | exact h0 | exact hfl | exact hwv | exact hws

private theorem wcls_arrLens_dec {h : FullHdr} {vs : ArrVals} {hdr : BitVec 32}
    (hl : ArrLensOk h bveWeakenArrs vs) :
    ArrLensOk (decClauseCountHdr h hdr) bveWeakenArrs vs := by
  have hcfg : h.CfgEq (decClauseCountHdr h hdr) := by
    unfold decClauseCountHdr; split <;> try rfl
    split <;> (split <;> rfl)
  exact arrLensOk_congr_hdr hcfg hl

private theorem wcls_arrLens_garb {h : FullHdr} {vs : ArrVals} {ag' : BitVec 64}
    {ar' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenArrs vs)
    (har : ar'.length = vs.arena.length) :
    ArrLensOk (h.set_arena_garbage ag') bveWeakenArrs { vs with arena := ar' } := by
  intro a ha; have h0 := hl a ha
  cases a <;> first | exact h0 | exact har.trans h0

private theorem wcls_arrLens_ws2 {h : FullHdr} {vs : ArrVals}
    {ws2' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenArrs vs)
    (hws2 : ws2'.length = vs.work_stk2.length) :
    ArrLensOk h bveWeakenArrs { vs with work_stk2 := ws2' } := by
  intro a ha; have h0 := hl a ha
  cases a <;> first | exact h0 | exact hws2.trans h0

private theorem wcls_arrLens_push {h : FullHdr} {vs : ArrVals}
    {fl' ws1' scr' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hl : ArrLensOk h bveWeakenArrs vs)
    (hfl : fl'.length = vs.flags.length)
    (hws1 : ws1'.length = 2 * h.max_vars.toNat)
    (hss : ss'.length = h.max_vars.toNat)
    (hscr : scr'.length = vs.scratch_buf.length) :
    ArrLensOk h bveWeakenArrs
      { vs with flags := fl', work_stk1 := ws1', sim_sig := ss', scratch_buf := scr' } := by
  intro a ha; have h0 := hl a ha
  cases a <;> first | exact h0 | exact hfl.trans h0 | exact hws1 | exact hss | exact hscr.trans h0

private theorem wcls_frame_ext {h0 hL : FullHdr} {el' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) (hel : el'.toNat ≤ hL.extend_cap.toNat) :
    BveWeakenFrame h0 (hL.set_extend_len el') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hel,
    rfl⟩

private theorem wcls_frame_delBin {h0 hL : FullHdr} {wu' nb' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 ((hL.set_wusable wu').set_num_binary nb') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfr.extend_len_le, rfl⟩

private theorem wcls_frame_dec {h0 hL : FullHdr} {hdr : BitVec 32}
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

private theorem wcls_frame_garb {h0 hL : FullHdr} {ag' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 (hL.set_arena_garbage ag') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfr.extend_len_le, rfl⟩

private theorem wcls_bveHeapIdx_eq {h0 hL : FullHdr} (hcfg : h0.CfgEq hL) :
    bveHeapIdx hL = bveHeapIdx h0 := by
  have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  unfold bveHeapIdx; rw [hsc]

private theorem wcls_bveHeapIdx_lt {h : FullHdr} (hb : BveWeakenBounds h) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  have h1 := hb.scr_min; unfold bveHeapIdx; split <;> omega

private theorem wcls_bveHeapIdx_of_ge {h : FullHdr} (hge : 16384 ≤ h.scratch_cap.toNat) :
    (4133#32).toNat = bveHeapIdx h := by
  unfold bveHeapIdx; simp only [hge, ↓reduceIte]; rfl

private theorem wcls_bveHeapIdx_of_lt {h : FullHdr} (hlt : ¬ 16384 ≤ h.scratch_cap.toNat) :
    (1059#32).toNat = bveHeapIdx h := by
  unfold bveHeapIdx; simp only [hlt, ↓reduceIte]; rfl

/-- Bundled loop invariant for `kissat_bve_weaken_clauses`. -/
private structure WclsInv (F : ElimExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64) : Prop where
  fr : BveWeakenFrame h0 hL
  lens : ArrLensOk hL bveWeakenArrs vsL
  vals : vsL.values = vs0.values
  lvl : vsL.level = vs0.level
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
    array (t := i32) h0.flags vsL.flags ⋆ array (t := i32) h0.level vsL.level ⋆
    array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
    array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
    array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆
    array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
    array64 h0.sim_sig vsL.sim_sig ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
    array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL

private theorem wcls_heap_push_ok {h0 hL : FullHdr} {vsL : ArrVals}
    (hb : BveWeakenBounds h0) (hfr : BveWeakenFrame h0 hL)
    (hlens : ArrLensOk hL bveWeakenArrs vsL) :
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

private theorem wcls_push_call {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL : Mem 64} {hidx ov : BitVec 32} {rs : List Ty}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hb : BveWeakenBounds h0)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv : WclsInv F F_cur hp h0 vs0 R hL vsL mL)
    (hhidx : hidx.toNat = bveHeapIdx h0)
    {fl1 : List (BitVec 32)} {m1 : Mem 64}
    (hm1 : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags fl1 ⋆ array (t := i32) h0.level vsL.level ⋆
      array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
      array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆
      array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) m1)
    (hK : ∀ hlen' ws1' ss' m2,
      hlen'.toNat ≤ hL.cur_vars.toNat →
      ws1'.length = 2 * hL.max_vars.toNat → ss'.length = hL.max_vars.toNat →
      (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
        array (t := i32) h0.flags fl1 ⋆ array (t := i32) h0.level vsL.level ⋆
        array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
        array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
        array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 ws1' ⋆
        array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
        array64 h0.sim_sig ss' ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
        array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) m2 →
      wp Γ Q X (k (hlen', ())) m2) :
    let hsc_lt : hidx.toNat < vsL.scratch_buf.length := by
      have hhl : vsL.scratch_buf.length = hL.scratch_cap.toNat := hinv.lens .scratch_buf (by decide)
      have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hinv.fr.cfg
      rw [hhl, hsc, hhidx]; exact wcls_bveHeapIdx_lt hb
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
    rw [wcls_bveHeapIdx_eq hinv.fr.cfg, ← hhidx,
      List.getElem?_eq_getElem hsc_lt, Option.getD_some] at hhi
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := (vsL.scratch_buf[hidx.toNat]'hsc_lt).isLt; omega)]
    exact hhi
  refine ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.work_stk2,
    vsL.score, vsL.sim_sig,
    array (t := i8) h0.values vsL.values ⋆ array (t := i32) h0.flags fl1 ⋆
      array (t := i32) h0.level vsL.level ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ R,
    wcls_heap_push_ok hb hinv.fr hinv.lens,
    hinv.lens .work_stk2 (by decide),
    modeWatchesInv_layout hinv.wat,
    by rw [hp_wv, hp_ws, hp_qs, hp_sc, hp_w1, hp_w2, hp_ss]; exact wcls_sep_push.mp hm1,
    fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 => ?_⟩
  rw [hp_wv, hp_ws, hp_qs, hp_sc, hp_w1, hp_w2, hp_ss] at hm2
  exact hK hlen' ws1' ss' m2 (hbd hcur_le) hws1' hss' (wcls_sep_push.mpr hm2)

private theorem wcls_inv_after_push {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL m2 : Mem 64} {hidx : BitVec 32} {hlen' : BitVec 64}
    {fl1 ws1' scr1 : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hb : BveWeakenBounds h0) (hinv : WclsInv F F_cur hp h0 vs0 R hL vsL mL)
    (hhidx : hidx.toNat = bveHeapIdx h0)
    (hfl1_len : fl1.length = vsL.flags.length)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat)
    (hbd : hlen'.toNat ≤ hL.cur_vars.toNat)
    (hscr1_eq : scr1 = vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))
    (hm2 : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.flags fl1 ⋆ array (t := i32) h0.level vsL.level ⋆
      array (t := i32) h0.arena vsL.arena ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
      array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 ws1' ⋆
      array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      array64 h0.sim_sig ss' ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf scr1 ⋆ F hp hL ⋆ R) m2) :
    WclsInv F F_cur hp h0 vs0 R hL
      { vsL with flags := fl1, work_stk1 := ws1', sim_sig := ss', scratch_buf := scr1 } m2 := by
  have hscr_len : vsL.scratch_buf.length = h0.scratch_cap.toNat := by
    have hhl : vsL.scratch_buf.length = hL.scratch_cap.toNat := hinv.lens .scratch_buf (by decide)
    have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hinv.fr.cfg
    rw [hhl, hsc]
  have hlt : bveHeapIdx h0 < vsL.scratch_buf.length := by
    rw [hscr_len]; exact wcls_bveHeapIdx_lt hb
  have hmx : h0.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb.cur_vars_le
  have hcvL_n : hL.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hinv.fr.cur_vars
  have hhi' : (scr1[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat := by
    rw [wcls_bveHeapIdx_eq hinv.fr.cfg, hscr1_eq, hhidx, List.getElem?_set_self hlt,
      Option.getD_some, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact hbd
  exact
    ⟨hinv.fr, wcls_arrLens_push hinv.lens hfl1_len hws1' hss' (by rw [hscr1_eq, List.length_set]),
     hinv.vals, hinv.lvl, hinv.qs, hinv.sc,
     by rw [hscr1_eq, hhidx]; exact wcls_scrFrame_set hinv.scr,
     hhi', hinv.ar, hinv.srch, hinv.nd, hinv.wat, hinv.refs, hm2⟩

private theorem wcls_after_mark_garb {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop}
    {m1 m3 : Mem 64} {ar1 : List (BitVec 32)} {cr : Nat}
    (hF : ElimFrameOk F) (hinv1 : WclsInv F F_cur hp h0 vs0 R h1 vs1 m1)
    (href1 : cr ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hw_ar : cr < vs1.arena.length) (hw2_ar : cr + 2 < vs1.arena.length)
    (har_bd : h1.arena_len.toNat ≤ vs1.arena.length)
    (har1_eq : ar1 = vs1.arena.set cr (arenaHdr vs1.arena cr ||| 0x00080000#32))
    {hdrW sz : BitVec 32} (hhdr : hdrW = vs1.arena[cr]'hw_ar)
    (hsz : sz = vs1.arena[cr + 2]'hw2_ar)
    {h2 h3 : FullHdr} (hh2 : h2 = decClauseCountHdr h1 hdrW)
    (hh3 : h3 = h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64))
    (hm3 : (Eq (h3.At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
      array (t := i32) h0.flags vs1.flags ⋆ array (t := i32) h0.level vs1.level ⋆
      array (t := i32) h0.arena ar1 ⋆ array (t := i32) h0.watch_vec vs1.watch_vec ⋆
      array (t := i32) h0.watch_stk vs1.watch_stk ⋆ array (t := i32) h0.q_stamp vs1.q_stamp ⋆
      array64 h0.score vs1.score ⋆ array (t := i32) h0.work_stk1 vs1.work_stk1 ⋆
      array (t := i32) h0.work_stk2 vs1.work_stk2 ⋆
      array64 h0.sim_sig vs1.sim_sig ⋆ array (t := i32) h0.extend_stk vs1.extend_stk ⋆
      array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆ F hp h2 ⋆ R) m3) :
    WclsInv F F_cur hp h0 vs0 R h3 { vs1 with arena := ar1 } m3 := by
  subst hhdr hsz hh2 hh3
  have hfr2 := wcls_frame_dec (hdr := vs1.arena[cr]'hw_ar) hinv1.fr
  have hl2 := wcls_arrLens_dec (hdr := vs1.arena[cr]'hw_ar) hinv1.lens
  let h2 := decClauseCountHdr h1 (vs1.arena[cr]'hw_ar)
  let h3 := h2.set_arena_garbage (h2.arena_garbage + 3#64 + (vs1.arena[cr + 2]'hw2_ar).setWidth 64)
  have hfr3 : BveWeakenFrame h0 h3 := wcls_frame_garb hfr2
  have hmg := arenaClausesInv_markGarb har_bd hinv1.ar href1
  have hFeq : F hp h2 = F hp h3 := hF hp h2 h3 rfl
  have hm3' : (Eq (h3.At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
      array (t := i32) h0.flags vs1.flags ⋆ array (t := i32) h0.level vs1.level ⋆
      array (t := i32) h0.arena ar1 ⋆ array (t := i32) h0.watch_vec vs1.watch_vec ⋆
      array (t := i32) h0.watch_stk vs1.watch_stk ⋆ array (t := i32) h0.q_stamp vs1.q_stamp ⋆
      array64 h0.score vs1.score ⋆ array (t := i32) h0.work_stk1 vs1.work_stk1 ⋆
      array (t := i32) h0.work_stk2 vs1.work_stk2 ⋆
      array64 h0.sim_sig vs1.sim_sig ⋆ array (t := i32) h0.extend_stk vs1.extend_stk ⋆
      array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆ F hp h3 ⋆ R) m3 := by
    rw [← hFeq]; exact hm3
  have hcv3 : h3.cur_vars = h1.cur_vars := hfr3.cur_vars.trans hinv1.fr.cur_vars.symm
  have hal3 : h3.arena_len = h1.arena_len := hfr3.arena_len.trans hinv1.fr.arena_len.symm
  have hwl3 : h3.wlen = h1.wlen := hfr3.wlen.trans hinv1.fr.wlen.symm
  have hdm3 : h3.dense_mode = h1.dense_mode := hfr3.dense_mode.trans hinv1.fr.dense_mode.symm
  refine ⟨hfr3, wcls_arrLens_garb hl2 (by rw [har1_eq, List.length_set]),
    hinv1.vals, hinv1.lvl, hinv1.qs, hinv1.sc, hinv1.scr, ?_, ?_, ?_, ?_, ?_, ?_, hm3'⟩
  · rw [wcls_bveHeapIdx_eq hfr3.cfg, ← wcls_bveHeapIdx_eq hinv1.fr.cfg, hcv3]; exact hinv1.hhi
  · rw [hcv3, hal3]; exact har1_eq ▸ hmg.2.1
  · rw [hal3]; exact har1_eq ▸ arenaLargeSrchOk_markGarb har_bd hinv1.ar href1 hinv1.srch
  · rw [hal3]; exact har1_eq ▸ hmg.2.2.1 hinv1.nd
  · rw [hcv3, hal3, hwl3, hdm3]
    exact modeWatchesInv_with_refs hinv1.wat (fun r hr => by rw [har1_eq, hmg.1]; exact hr)
  · rw [hal3, har1_eq, hmg.1, hinv1.refs]

private theorem wcls_finish {F : ElimExtraFrame} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [.bool]}
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BveWeakenFrame h0 h' → ArrLensOk h' bveWeakenArrs vs' →
      vs'.values = vs0.values → vs'.level = vs0.level →
      vs'.q_stamp = vs0.q_stamp → vs'.score = vs0.score →
      ScrFrame vs0.scratch_buf vs'.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
      Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs'.arena vs'.watch_vec vs'.watch_stk →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (ok : Bool) (hinv : WclsInv F F_cur hp h0 vs0 R hL vsL mL) :
    Q (ok, ()) mL :=
  hQ ok hL vsL mL hinv.fr hinv.lens hinv.vals hinv.lvl hinv.qs hinv.sc hinv.scr hinv.hhi
    hinv.ar hinv.srch hinv.nd hinv.wat hinv.refs (wcls_pack_mem hinv.fr.cfg hinv.mem)

private theorem wcls_inv_lens {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    (hinv : WclsInv F F_cur hp h vs R hL vsL mL) :
    vsL.values.length = 2 * h.max_vars.toNat ∧
    vsL.flags.length = h.max_vars.toNat ∧
    vsL.level.length = h.max_vars.toNat ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmv]; exact hinv.lens .values (by decide)
  · rw [← hmv]; exact hinv.lens .flags (by decide)
  · rw [← hmv]; exact hinv.lens .level (by decide)
  · rw [← hmv]; exact hinv.lens .watch_vec (by decide)
  · rw [← hac]; exact hinv.lens .arena (by decide)
  · rw [← hwc]; exact hinv.lens .watch_stk (by decide)
  · rw [← hec]; exact hinv.lens .extend_stk (by decide)
  · rw [← hsc]; exact hinv.lens .scratch_buf (by decide)

private theorem wcls_weakenBin_call {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit ot : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [Ty.bool]} {X : XPost} {mL : Mem 64}
    {k : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool]}
    (hb : BveWeakenBounds h) (hWb : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hinv : WclsInv F F_cur hp h vs R hL vsL mL)
    (hk : ∀ ok h1 vs1 m1, WclsInv F F_cur hp h vs R h1 vs1 m1 →
      vs1.values = vsL.values → vs1.scratch_buf = vsL.scratch_buf →
      wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "kissat_weaken_binary"
      (Arg.var hp, Arg.var blk_lit, Arg.var ot, PUnit.unit) k) mL := by
  obtain ⟨hva, _, hlv, _, _, _, hext, _⟩ := wcls_inv_lens hinv
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv.fr.cfg
  have hec : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hinv.fr.cfg
  have hpv : hL.values = h.values := congrArg FullHdrCfg.values hinv.fr.cfg
  have hpl : hL.level = h.level := congrArg FullHdrCfg.level hinv.fr.cfg
  have hpe : hL.extend_stk = h.extend_stk := congrArg FullHdrCfg.extend_stk hinv.fr.cfg
  have hwok : WeakenOk hL vsL.values vsL.level vsL.extend_stk :=
    ⟨by rw [hmv]; exact hva, by rw [hmv]; exact hlv, by rw [hec]; exact hext,
     hinv.fr.extend_len_le, by rw [hinv.fr.cur_vars, hmv]; exact hb.cur_vars_le,
     by have := hb.max_vars_lt; unfold dimacsBound at this; rw [hmv]; omega,
     by have := hb.extend_cap_lt; unfold dimacsBound at this; rw [hec]; omega⟩
  refine wp_call_of_spec _ _ (hWb _ mL _ X ?_)
  dsimp only [weakenBinarySpecWith, vals, Arg.val]
  refine ⟨hL, vsL.values, vsL.level, vsL.extend_stk,
    array (t := i32) h.flags vsL.flags ⋆ array (t := i32) h.arena vsL.arena ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.q_stamp vsL.q_stamp ⋆ array64 h.score vsL.score ⋆
      array (t := i32) h.work_stk1 vsL.work_stk1 ⋆ array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
      array64 h.sim_sig vsL.sim_sig ⋆
      array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ R,
    hwok, by rw [hpv, hpl, hpe]; exact wcls_sep_weakenBin.mp hinv.mem,
    fun ok el' ext' m1 hext' hel' _ hm1 => ?_⟩
  rw [hpv, hpl, hpe] at hm1
  exact hk ok (hL.set_extend_len el') { vsL with extend_stk := ext' } m1
    ⟨wcls_frame_ext hinv.fr hel', wcls_arrLens_ext (el' := el') hinv.lens hext',
     hinv.vals, hinv.lvl, hinv.qs, hinv.sc, hinv.scr, hinv.hhi, hinv.ar, hinv.srch,
     hinv.nd, hinv.wat, hinv.refs, wcls_sep_weakenBin.mpr hm1⟩ rfl rfl

private theorem wcls_delBin_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit ot : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {mL : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hb : BveWeakenBounds h) (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hinv : WclsInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ h2 vs2 m2, WclsInv F F_cur hp h vs R h2 vs2 m2 →
      vs2.values = vsL.values → vs2.scratch_buf = vsL.scratch_buf →
      wp Γ Q X (k ()) m2) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
      (Arg.var hp, Arg.var blk_lit, Arg.var ot, PUnit.unit) k) mL := by
  obtain ⟨_, hfl, _, hwv, _, hws, _, _⟩ := wcls_inv_lens hinv
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv.fr.cfg
  have hwc : hL.wcap = h.wcap := congrArg FullHdrCfg.wcap hinv.fr.cfg
  have hpf : hL.flags = h.flags := congrArg FullHdrCfg.flags hinv.fr.cfg
  have hpwv : hL.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hinv.fr.cfg
  have hpws : hL.watch_stk = h.watch_stk := congrArg FullHdrCfg.watch_stk hinv.fr.cfg
  refine wp_call_of_spec _ _ (hDb _ mL _ X ?_)
  dsimp only [deleteBinarySpecWith, vals, Arg.val]
  refine ⟨hL, vsL.flags, vsL.watch_vec, vsL.watch_stk,
    array (t := i8) h.values vsL.values ⋆ array (t := i32) h.level vsL.level ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.q_stamp vsL.q_stamp ⋆
      array64 h.score vsL.score ⋆ array (t := i32) h.work_stk1 vsL.work_stk1 ⋆
      array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
      array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.extend_stk vsL.extend_stk ⋆
      array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ R,
    by rw [hmv]; exact hb.max_vars_lt, by rw [hwc]; exact hb.wcap_lt,
    by rw [hinv.fr.cur_vars, hmv]; exact hb.cur_vars_le,
    by rw [hinv.fr.wlen, hwc]; exact hb.wlen_le,
    by rw [hmv]; exact hfl, by rw [hmv]; exact hwv, by rw [hwc]; exact hws,
    modeWatchesInv_layout hinv.wat,
    by rw [hmv]; have := hb.cur_vars_le; omega,
    by rw [hmv]; have := hb.cur_vars_le; omega,
    by rw [hpf, hpwv, hpws]; exact wcls_sep_delBin.mp hinv.mem,
    fun wu' nb' fl' wvec' wstk' m2 hfl' hwv' hws' _ hmw_pres hm2 => ?_⟩
  rw [hpf, hpwv, hpws] at hm2
  exact hk ((hL.set_wusable wu').set_num_binary nb')
    { vsL with flags := fl', watch_vec := wvec', watch_stk := wstk' } m2
    ⟨wcls_frame_delBin hinv.fr, wcls_arrLens_delBin hinv.lens hfl' hwv' hws',
     hinv.vals, hinv.lvl, hinv.qs, hinv.sc, hinv.scr, hinv.hhi, hinv.ar, hinv.srch, hinv.nd,
     hmw_pres F_cur hL.arena_len.toNat vsL.arena hinv.wat, hinv.refs,
     wcls_sep_delBin.mpr hm2⟩ rfl rfl

private theorem wcls_weakenCls_call {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit crW : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [Ty.bool]} {X : XPost} {mL : Mem 64}
    {k : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool]}
    (hb : BveWeakenBounds h) (hWc : Γ.Has "kissat_weaken_clause" (weakenClauseSpecWith F))
    (hinv : WclsInv F F_cur hp h vs R hL vsL mL)
    (hk : ∀ ok el' ext' m1, ext'.length = vsL.extend_stk.length →
      el'.toNat ≤ hL.extend_cap.toNat →
      WclsInv F F_cur hp h vs R (hL.set_extend_len el') { vsL with extend_stk := ext' } m1 →
      wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "kissat_weaken_clause"
      (Arg.var hp, Arg.var blk_lit, Arg.var crW, PUnit.unit) k) mL := by
  obtain ⟨hva, _, hlv, _, har, _, hext, _⟩ := wcls_inv_lens hinv
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv.fr.cfg
  have hac : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hinv.fr.cfg
  have hec : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hinv.fr.cfg
  have hpv : hL.values = h.values := congrArg FullHdrCfg.values hinv.fr.cfg
  have hpl : hL.level = h.level := congrArg FullHdrCfg.level hinv.fr.cfg
  have hpa : hL.arena = h.arena := congrArg FullHdrCfg.arena hinv.fr.cfg
  have hpe : hL.extend_stk = h.extend_stk := congrArg FullHdrCfg.extend_stk hinv.fr.cfg
  have hwcok : WeakenClauseOk hL vsL.values vsL.level vsL.arena vsL.extend_stk :=
    ⟨⟨by rw [hmv]; exact hva, by rw [hmv]; exact hlv, by rw [hec]; exact hext,
      hinv.fr.extend_len_le, by rw [hinv.fr.cur_vars, hmv]; exact hb.cur_vars_le,
      by have := hb.max_vars_lt; unfold dimacsBound at this; rw [hmv]; omega,
      by have := hb.extend_cap_lt; unfold dimacsBound at this; rw [hec]; omega⟩,
     by rw [hac]; exact har, by rw [hinv.fr.arena_len, hac]; exact hb.arena_len_le,
     by have := hb.arena_cap_lt; unfold dimacsBound at this; rw [hac]; omega⟩
  refine wp_call_of_spec _ _ (hWc _ mL _ X ?_)
  dsimp only [weakenClauseSpecWith, vals, Arg.val]
  refine ⟨hL, vsL.values, vsL.level, vsL.arena, vsL.extend_stk,
    array (t := i32) h.flags vsL.flags ⋆ array (t := i32) h.watch_vec vsL.watch_vec ⋆
      array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.q_stamp vsL.q_stamp ⋆
      array64 h.score vsL.score ⋆ array (t := i32) h.work_stk1 vsL.work_stk1 ⋆
      array (t := i32) h.work_stk2 vsL.work_stk2 ⋆
      array64 h.sim_sig vsL.sim_sig ⋆ array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ R,
    hwcok, by rw [hpv, hpl, hpa, hpe]; exact wcls_sep_weakenCls.mp hinv.mem,
    fun ok el' ext' m1 hext' hel' _ hm1 => ?_⟩
  rw [hpv, hpl, hpa, hpe] at hm1
  exact hk ok el' ext' m1 hext' hel'
    ⟨wcls_frame_ext hinv.fr hel', wcls_arrLens_ext (el' := el') hinv.lens hext',
     hinv.vals, hinv.lvl, hinv.qs, hinv.sc, hinv.scr, hinv.hhi, hinv.ar, hinv.srch,
     hinv.nd, hinv.wat, hinv.refs, wcls_sep_weakenCls.mpr hm1⟩

private theorem wcls_dec_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)}
    {hp : BitVec 64} {hdrW : BitVec 32} {h h1 : FullHdr} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {m1 : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hinv1 : WclsInv F F_cur hp h vs R h1 vs1 m1)
    (hk : ∀ h2 m2, h2 = decClauseCountHdr h1 hdrW →
      (Eq (h2.At hp) ⋆ array (t := i8) h.values vs1.values ⋆ array (t := i32) h.flags vs1.flags ⋆
        array (t := i32) h.level vs1.level ⋆ array (t := i32) h.arena vs1.arena ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.q_stamp vs1.q_stamp ⋆ array64 h.score vs1.score ⋆
        array (t := i32) h.work_stk1 vs1.work_stk1 ⋆ array (t := i32) h.work_stk2 vs1.work_stk2 ⋆
        array64 h.sim_sig vs1.sim_sig ⋆
        array (t := i32) h.extend_stk vs1.extend_stk ⋆
        array (t := i32) h.scratch_buf vs1.scratch_buf ⋆ F hp h2 ⋆ R) m2 →
      wp Γ Q X (k ()) m2) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (Arg.var hp, Arg.var hdrW, PUnit.unit) k) m1 := by
  refine wp_call_of_spec _ _ (hDec _ m1 _ X ?_)
  dsimp only [decClauseCountSpecWith, vals, Arg.val]
  refine ⟨h1,
    array (t := i8) h.values vs1.values ⋆ array (t := i32) h.flags vs1.flags ⋆
      array (t := i32) h.level vs1.level ⋆ array (t := i32) h.arena vs1.arena ⋆
      array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
      array (t := i32) h.q_stamp vs1.q_stamp ⋆ array64 h.score vs1.score ⋆
      array (t := i32) h.work_stk1 vs1.work_stk1 ⋆ array (t := i32) h.work_stk2 vs1.work_stk2 ⋆
      array64 h.sim_sig vs1.sim_sig ⋆
      array (t := i32) h.extend_stk vs1.extend_stk ⋆
      array (t := i32) h.scratch_buf vs1.scratch_buf ⋆ R,
    wcls_sep_dec.mp hinv1.mem, fun m2 hm2 => ?_⟩
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = decClauseCountHdr h1 hdrW := ⟨_, rfl⟩
  exact hk h2 m2 hh2 (by rw [hh2]; exact wcls_sep_dec.mpr hm2)

private def wclsOccDecSubExpr {τ : List Ty} (occ_p : BitVec 64) (lit old_l new_l : BitVec 32)
    (J : Cont []) : Expr Val Cont τ :=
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

private def wclsOccDecBinExpr {τ : List Ty} (hp wvec_p : BitVec 64)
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
            fun Jo2 => wclsOccDecSubExpr occ_p ot old_o new_o Jo2.fst)
         (Expr.jump Jo.fst ())) Blocks.nil) fun Jb =>
     wclsOccDecSubExpr occ_p blk_lit old_b new_b Jb.fst)
    (Expr.jump J ())

private theorem wcls_occ_dec_sub_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {occ_p : BitVec 64} {lit old_l new_l : BitVec 32} {ws2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hlit : lit.toNat < ws2.length) (_hbd : ws2.length < 2 ^ 30)
    (hm : (array (t := i32) occ_p ws2 ⋆ R) m)
    (hJ : ∀ ws2' m', ws2'.length = ws2.length →
      (array (t := i32) occ_p ws2' ⋆ R) m' → J () m') :
    wp Γ Q X (wclsOccDecSubExpr occ_p lit old_l new_l J) m := by
  unfold wclsOccDecSubExpr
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

private theorem wcls_occ_dec_bin_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {blk_lit ot old_b old_o : BitVec 32}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hinv2 : WclsInv F F_cur hp h vs R h2 vs2 m2)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hJ : ∀ ws2' m', WclsInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2' } m' → J () m') :
    wp Γ Q X (wclsOccDecBinExpr hp h.watch_vec blk_lit ot old_b old_o J) m2 := by
  have hmx := hb.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hwv2_l : vs2.watch_vec.length = 4 * h.max_vars.toNat := (wcls_inv_lens hinv2).2.2.2.1
  have hmv2 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv2.fr.cfg
  have hpw2 : h2.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hinv2.fr.cfg
  have hws2_l : vs2.work_stk2.length = 2 * h.max_vars.toNat := by
    rw [← hmv2]; exact hinv2.lens .work_stk2 (by decide)
  have hmem := hinv2.mem
  have hsep : ∀ ws2' m',
      (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
        array (t := i32) h.level vs2.level ⋆ array (t := i32) h.arena vs2.arena ⋆
        array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
        array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
        array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array (t := i32) h.work_stk2 ws2' ⋆
        array64 h.sim_sig vs2.sim_sig ⋆ array (t := i32) h.extend_stk vs2.extend_stk ⋆
        array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R) m' ↔
      (array (t := i32) h.work_stk2 ws2' ⋆
        (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
          array (t := i32) h.level vs2.level ⋆ array (t := i32) h.arena vs2.arena ⋆
          array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
          array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
          array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array64 h.sim_sig vs2.sim_sig ⋆
          array (t := i32) h.extend_stk vs2.extend_stk ⋆
          array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) m' := fun ws2' m' => by
    rw [show (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆
      array (t := i32) h.flags vs2.flags ⋆ array (t := i32) h.level vs2.level ⋆
      array (t := i32) h.arena vs2.arena ⋆ array (t := i32) h.watch_vec vs2.watch_vec ⋆
      array (t := i32) h.watch_stk vs2.watch_stk ⋆ array (t := i32) h.q_stamp vs2.q_stamp ⋆
      array64 h.score vs2.score ⋆ array (t := i32) h.work_stk1 vs2.work_stk1 ⋆
      array (t := i32) h.work_stk2 ws2' ⋆ array64 h.sim_sig vs2.sim_sig ⋆
      array (t := i32) h.extend_stk vs2.extend_stk ⋆
      array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R) =
      (array (t := i32) h.work_stk2 ws2' ⋆
        (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
          array (t := i32) h.level vs2.level ⋆ array (t := i32) h.arena vs2.arena ⋆
          array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
          array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
          array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array64 h.sim_sig vs2.sim_sig ⋆
          array (t := i32) h.extend_stk vs2.extend_stk ⋆
          array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) by ac_rfl]
  have hupd : ∀ ws2' m', ws2'.length = vs2.work_stk2.length →
      (array (t := i32) h.work_stk2 ws2' ⋆
        (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆ array (t := i32) h.flags vs2.flags ⋆
          array (t := i32) h.level vs2.level ⋆ array (t := i32) h.arena vs2.arena ⋆
          array (t := i32) h.watch_vec vs2.watch_vec ⋆ array (t := i32) h.watch_stk vs2.watch_stk ⋆
          array (t := i32) h.q_stamp vs2.q_stamp ⋆ array64 h.score vs2.score ⋆
          array (t := i32) h.work_stk1 vs2.work_stk1 ⋆ array64 h.sim_sig vs2.sim_sig ⋆
          array (t := i32) h.extend_stk vs2.extend_stk ⋆
          array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) m' →
      WclsInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2' } m' := fun ws2' m' hl hm' =>
    ⟨hinv2.fr, wcls_arrLens_ws2 hinv2.lens hl, hinv2.vals, hinv2.lvl, hinv2.qs, hinv2.sc,
     hinv2.scr, hinv2.hhi, hinv2.ar, hinv2.srch, hinv2.nd, hinv2.wat, hinv2.refs,
     (hsep ws2' m').mpr hm'⟩
  unfold wclsOccDecBinExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (α := List (BitVec 32))
          (fun ws2a mA => ws2a.length = vs2.work_stk2.length ∧
            (array (t := i32) h.work_stk2 ws2a ⋆
              (Eq (h2.At hp) ⋆ array (t := i8) h.values vs2.values ⋆
                array (t := i32) h.flags vs2.flags ⋆ array (t := i32) h.level vs2.level ⋆
                array (t := i32) h.arena vs2.arena ⋆ array (t := i32) h.watch_vec vs2.watch_vec ⋆
                array (t := i32) h.watch_stk vs2.watch_stk ⋆
                array (t := i32) h.q_stamp vs2.q_stamp ⋆
                array64 h.score vs2.score ⋆ array (t := i32) h.work_stk1 vs2.work_stk1 ⋆
                array64 h.sim_sig vs2.sim_sig ⋆ array (t := i32) h.extend_stk vs2.extend_stk ⋆
                array (t := i32) h.scratch_buf vs2.scratch_buf ⋆ F hp h2 ⋆ R)) mA) ?_ ?_
        · rintro _ ws2a mA ⟨hws2a, hmA⟩
          rw [Blocks.get_here]
          have hmA' := (hsep ws2a mA).mpr hmA
          clear hmA
          refine wp_join_state0 (α := List (BitVec 32))
            (fun ws2b mB => WclsInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2b } mB)
            (fun _ ws2b mB hinvB => by rw [Blocks.get_here]; exact hJ ws2b mB hinvB) ?_
          intro _ hJo
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_state0 (α := List (BitVec 32))
                  (fun ws2b mB => WclsInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2b } mB)
                  (fun _ ws2b mB hinvB => by rw [Blocks.get_here]; exact hJo ws2b mB hinvB) ?_
                intro _ hJo2
                rw [hpw2]
                exact wcls_occ_dec_sub_wp (by omega) (by omega) ((hsep ws2a mA).mp hmA')
                  fun ws2b mB hlenB hmB => hJo2 ws2b mB (hupd ws2b mB (hlenB.trans hws2a) hmB)
            · ftactic => exact hJo ws2a mA (hupd ws2a mA hws2a ((hsep ws2a mA).mp hmA'))
        · intro _ hJb
          rw [hpw2]
          exact wcls_occ_dec_sub_wp (by omega) (by omega) ((hsep vs2.work_stk2 m2).mp hmem)
            fun ws2a mA hlenA hmA => hJb ws2a mA ⟨hlenA, hmA⟩
    · ftactic => exact hJ vs2.work_stk2 m2 hinv2

private theorem wcls_hidx_branch_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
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
        refine ⟨wcls_bveHeapIdx_of_ge ?_, rfl⟩
        have hge : (16384 : BitVec 64).toNat ≤ h.scratch_cap.toNat := by assumption
        rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hge; exact hge
    · ftactic =>
        refine ⟨wcls_bveHeapIdx_of_lt ?_, rfl⟩
        have hlt : ¬ (16384 : BitVec 64).toNat ≤ h.scratch_cap.toNat := by assumption
        rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hlt; exact hlt

private def wclsPushCandExpr {τ : List Ty}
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

private theorem wcls_push_cand_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {v bv hidx : BitVec 32}
    {h hC : FullHdr} {vs vsC : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv : WclsInv F F_cur hp h vs R hC vsC mC)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ vsC' mC', vsC'.arena = vsC.arena →
      WclsInv F F_cur hp h vs R hC vsC' mC' → J () mC') :
    wp Γ Q X (wclsPushCandExpr hp h.flags h.values h.scratch_buf h.cur_vars v bv hidx J) mC := by
  have hmx := hb.max_vars_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hsc
  have hcv := hb.cur_vars_le
  obtain ⟨hvaC_len, hflC_len, _, _, _, _, _, hscrC_len⟩ := wcls_inv_lens hinv
  have _hvaC_bd : vsC.values.length < 2 ^ 32 := by omega
  have _hflC_bd : vsC.flags.length < 2 ^ 30 := by omega
  have _hscrC_bd : vsC.scratch_buf.length < 2 ^ 30 := by omega
  have hhidx_lt : hidx.toNat < vsC.scratch_buf.length := by
    rw [hscrC_len, hhidx]; exact wcls_bveHeapIdx_lt hb
  have hmC := hinv.mem
  unfold wclsPushCandExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 fl1 hfl1_eq hfl1_len hm1
        refine wcls_push_call hb hPush hinv hhidx (by simpa only [sep_assoc] using hm1)
          (fun hlen' ws1' ss' m2 hbd hws1' hss' hm2 => ?_)
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m3 scr1 hscr1_eq _ hm3
            let vsC' :=
              { vsC with flags := fl1, work_stk1 := ws1', sim_sig := ss', scratch_buf := scr1 }
            exact hJ vsC' m3 rfl
              (wcls_inv_after_push hb hinv hhidx hfl1_len hws1' hss' hbd hscr1_eq
                (by simpa only [sep_assoc] using hm3))
    all_goals (ftactic => exact hJ vsC mC rfl hinv)

private def wclsBinBranchExpr {τ : List Ty}
    (hp wvec_p fl_p vals_p scr_p cv : BitVec 64)
    (blk_lit ot old_b old_o bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
    (Arg.var hp, Arg.var blk_lit, Arg.var ot, ()) fun _ =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var ot, Arg.imm 1, ())⟩ fun p =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
      fun Js => wclsPushCandExpr hp fl_p vals_p scr_p cv p.fst bv hidx Js.fst) Blocks.nil)
    fun Jb => wclsOccDecBinExpr hp wvec_p blk_lit ot old_b old_o Jb.fst

private theorem wcls_bin_branch_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {blk_lit ot old_b old_o bv hidx : BitVec 32}
    {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv1 : WclsInv F F_cur hp h vs R h1 vs1 m1)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ hK vsK mK, WclsInv F F_cur hp h vs R hK vsK mK → J () mK) :
    wp Γ Q X (wclsBinBranchExpr hp h1.watch_vec h.flags h.values h.scratch_buf h.cur_vars
      blk_lit ot old_b old_o bv hidx J) m1 := by
  have hpwv1 : h1.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hinv1.fr.cfg
  unfold wclsBinBranchExpr
  refine wcls_delBin_call hb hDb hinv1 hblk hot_lt
    (fun h2 vs2 m2 hinv2 _ _ => ?_)
  refine wp_join_state0 (α := List (BitVec 32))
    (fun ws2' m' => WclsInv F F_cur hp h vs R h2 { vs2 with work_stk2 := ws2' } m')
    (fun _ ws2' m2' hinv2' => ?_)
    (fun _ hJocc => by rw [hpwv1]; exact wcls_occ_dec_bin_wp hb hinv2 hblk hot_lt hJocc)
  rw [Blocks.get_here]
  let vs2' := { vs2 with work_stk2 := ws2' }
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (α := FullHdr × ArrVals)
        (fun (hK, vsK) mK => WclsInv F F_cur hp h vs R hK vsK mK)
        (fun _ ⟨hK, vsK⟩ mK hinvK => by rw [Blocks.get_here]; exact hJ hK vsK mK hinvK)
        (fun _ hK => ?_)
      exact wcls_push_cand_wp hb hPush hinv2' hhidx
        fun vsK mK _ hinvK => hK (h2, vsK) mK hinvK

private def wclsLargeLoopExpr {τ : List Ty}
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
       wclsPushCandExpr hp fl_p vals_p scr_p cv p7.fst bv hidx Js2.fst)
      (Expr.jump J ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem wcls_large_loop_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {crW sz bv hidx : BitVec 32}
    {h h3 : FullHdr} {vs vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv3 : WclsInv F F_cur hp h vs R h3 vs3 m3)
    (hcr_sz : crW.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hK : ∀ vsJ mJ, WclsInv F F_cur hp h vs R h3 vsJ mJ → J () mJ) :
    wp Γ Q X (wclsLargeLoopExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      crW sz bv hidx J) m3 := by
  have hac := hb.arena_cap_lt; unfold dimacsBound at hac
  let JLp := BitVec 32 × ArrVals
  let JInv : JLp → Mem 64 → Prop := fun (j, vsJ) mJ =>
    j.toNat ≤ sz.toNat ∧ vsJ.arena = vs3.arena ∧ WclsInv F F_cur hp h vs R h3 vsJ mJ
  unfold wclsLargeLoopExpr
  refine wp_while_state1 (t := i32) (α := JLp) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat) JInv ?_ ?_
  · intro _ hJLoop
    sym =>
      fsteps_nogrp
      ftactic => exact hJLoop (0#32, vs3) m3 ⟨Nat.zero_le _, rfl, hinv3⟩
  · rintro _ ⟨j, vsJ⟩ mJ ⟨hj_le, harJ, hinvJ⟩ hJLoop
    rw [Blocks.get_here]; dsimp only
    have hmJ := hinvJ.mem
    obtain ⟨_, _, _, _, harJ_len, _, _, _⟩ := wcls_inv_lens hinvJ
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
                (fun vsN mN => vsN.arena = vs3.arena ∧ WclsInv F F_cur hp h vs R h3 vsN mN)
                (fun _ vsN mN ⟨harN, hinvN⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hJLoop (j + 1#32, vsN) mN (by dsimp only; rw [hj1_n]; omega)
                        ⟨by rw [hj1_n]; omega, harN, hinvN⟩)
                (fun _ hN => ?_)
              exact wcls_push_cand_wp hb hPush hinvJ hhidx
                fun vsN mN harEq hinvN => hN vsN mN ⟨harEq.trans harJ, hinvN⟩
      · ftactic => exact hK vsJ mJ hinvJ

private def wclsLargeBranchExpr {τ : List Ty}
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
       (wclsLargeLoopExpr hp ar_p fl_p vals_p scr_p cv crW sz bv hidx J))

private theorem wcls_large_branch_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {crW hdrW bv hidx : BitVec 32}
    {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hinv1 : WclsInv F F_cur hp h vs R h1 vs1 m1)
    (href1 : crW.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hw_ar : crW.toNat < vs1.arena.length) (hw2_ar : crW.toNat + 2 < vs1.arena.length)
    (hhdrW : hdrW = vs1.arena[crW.toNat]'hw_ar)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hK : ∀ hK vsK mK, WclsInv F F_cur hp h vs R hK vsK mK → J () mK) :
    wp Γ Q X (wclsLargeBranchExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      crW hdrW bv hidx J) m1 := by
  have hac := hb.arena_cap_lt; unfold dimacsBound at hac
  have hal := hb.arena_len_le
  have har_len1 := (wcls_inv_lens hinv1).2.2.2.2.1
  have hal1_n : h1.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hinv1.fr.arena_len
  have hwf := hinv1.ar.refs_wf _ href1
  have _har_bd : vs1.arena.length < 2 ^ 30 := by omega
  unfold wclsLargeBranchExpr
  refine wcls_dec_call hDec hinv1 fun h2 m2 hh2 hm2 => ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ar1 har1 _ _ m3 hm3
      have har1_eq : ar1 =
          vs1.arena.set crW.toNat (arenaHdr vs1.arena crW.toNat ||| 0x00080000#32) := by
        rw [har1]; unfold arenaHdr
        rw [List.getElem?_eq_getElem hw_ar, Option.getD_some, ← hhdrW]
      let sz := vs1.arena[crW.toNat + 2]'hw2_ar
      obtain ⟨h3, hh3⟩ : ∃ h3, h3 =
          h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64) := ⟨_, rfl⟩
      have hm3_g : (Eq (h3.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
          array (t := i32) h.flags vs1.flags ⋆ array (t := i32) h.level vs1.level ⋆
          array (t := i32) h.arena ar1 ⋆ array (t := i32) h.watch_vec vs1.watch_vec ⋆
          array (t := i32) h.watch_stk vs1.watch_stk ⋆ array (t := i32) h.q_stamp vs1.q_stamp ⋆
          array64 h.score vs1.score ⋆ array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs1.work_stk2 ⋆
          array64 h.sim_sig vs1.sim_sig ⋆ array (t := i32) h.extend_stk vs1.extend_stk ⋆
          array (t := i32) h.scratch_buf vs1.scratch_buf ⋆ F hp h2 ⋆ R) m3 := by
        rw [hh3]; simpa only [sep_assoc] using hm3
      have hinv3 := wcls_after_mark_garb hF hinv1 href1 hw_ar hw2_ar (by omega)
        har1_eq hhdrW rfl hh2 hh3 hm3_g
      have hsz_eq : sz.toNat = arenaClauseSize vs1.arena crW.toNat := by
        unfold arenaClauseSize; simp only [sz]
        rw [List.getElem?_eq_getElem hw2_ar, Option.getD_some]
      have hcr_sz : crW.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat := by
        have hwf2 := hwf.2.2; rw [← hsz_eq] at hwf2; have hwf1 := hwf.1; omega
      exact wcls_large_loop_wp hb hPush hinv3 hcr_sz hhidx fun vsJ mJ hinvJ =>
        hK h3 vsJ mJ hinvJ

/-- Framed FrameCalc WP soundness proof for `kissat_bve_weaken_clauses`. -/
public theorem kissat_bve_weaken_clauses_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hWb : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hWc : Γ.Has "kissat_weaken_clause" (weakenClauseSpecWith F))
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F)) :
    ∀ a m Q X, bveWeakenClausesSpecWith F a m Q X →
      Func.wp Γ kissat_bve_weaken_clauses_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hdisj, hhi, hit, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := hb.wcap_lt
  have hsc : h.scratch_cap.toNat < dimacsBound := hb.scratch_cap_lt
  have hec : h.extend_cap.toNat < dimacsBound := hb.extend_cap_lt
  unfold dimacsBound at hmx hac hwc hsc hec
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hal : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have hwl : h.wlen.toNat ≤ h.wcap.toNat := hb.wlen_le
  have hel : h.extend_len.toNat ≤ h.extend_cap.toNat := hb.extend_len_le
  have hscr_min : 1060 ≤ h.scratch_cap.toNat := hb.scr_min
  have hm0 := wcls_unpack_mem rfl hm
  clear hm
  unfold Func.wp kissat_bve_weaken_clauses_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32])
        (fun (hidx, ()) mJ => hidx.toNat = bveHeapIdx h ∧ m = mJ) ?_ ?_
      · rintro _ ⟨hidx, ⟨⟩⟩ mJ ⟨hhidx, rfl⟩
        rw [Blocks.get_here]; dsimp only
        let LpSt := BitVec 32 × FullHdr × ArrVals
        let LpInv : LpSt → Mem 64 → Prop := fun (i, hL, vsL) mL =>
          i.toNat ≤ cnt.toNat ∧ WclsInv F F_cur hp h vs R hL vsL mL
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state1 (t := i32) (α := LpSt) (fun s => s.1)
              (fun s => cnt.toNat - s.1.toNat) LpInv ?_ ?_
            · intro _ hLoop
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hLoop (0#32, h, vs) m
                    ⟨Nat.zero_le _, BveWeakenFrame.refl hel, hlens, rfl, rfl, rfl, rfl,
                     wcls_scrFrame_refl vs.scratch_buf (bveHeapIdx h), hhi, ha, hsrch, hnd, hw,
                     rfl, hm0⟩
            · rintro _ ⟨i, hL, vsL⟩ mL ⟨hi_le, hinvL⟩ hLoop
              rw [Blocks.get_here]; dsimp only
              have hfrL := hinvL.fr; have hmL := hinvL.mem
              obtain ⟨hva_lenL, hfl_lenL, _, _, har_lenL, _, _, hscr_lenL⟩ := wcls_inv_lens hinvL
              have hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat :=
                hlens .scratch_buf (by decide)
              have halL_n : hL.arena_len.toNat = h.arena_len.toNat :=
                congrArg BitVec.toNat hfrL.arena_len
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_lt : i.toNat < cnt.toNat := by assumption
                    have hoffi_n : (off + i).toNat = off.toNat + i.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    have hoffi_lt : (off + i).toNat < vsL.scratch_buf.length := by omega
                    have hi1_n : (i + 1#32).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    have hscr_i : vsL.scratch_buf[(off + i).toNat]? =
                        vs.scratch_buf[off.toNat + i.toNat]? := by
                      rw [hoffi_n]
                      exact hinvL.scr.2 (off.toNat + i.toNat) (by omega) (Or.inl (by omega))
                    have hw_eq : vs.scratch_buf[off.toNat + i.toNat]?.getD 0#32 =
                        vsL.scratch_buf[(off + i).toNat] := by
                      rw [← hscr_i, List.getElem?_eq_getElem hoffi_lt, Option.getD_some]
                    have hitem := hit i.toNat hi_lt
                    rw [hw_eq] at hitem
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state0 (α := FullHdr × ArrVals)
                          (fun (hJ, vsJ) mJ => WclsInv F F_cur hp h vs R hJ vsJ mJ) ?_ ?_
                        · rintro _ ⟨hJ, vsJ⟩ mJ hinvJ
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hLoop (i + 1#32, hJ, vsJ) mJ
                                (by dsimp only; rw [hi1_n]; omega)
                                ⟨by rw [hi1_n]; omega, hinvJ⟩
                        · intro _ hJ
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hbin : (vsL.scratch_buf[(off + i).toNat] &&& 0x80000000#32) ≠
                                    0#32 := by
                                  intro heq
                                  exact (by assumption : ¬(vsL.scratch_buf[off.toNat + i.toNat] &&&
                                    2147483648) = 0) (by simp only [← hoffi_n]; exact heq)
                                unfold BveWeakItemOk at hitem
                                rw [ite_eq_left hbin] at hitem
                                refine wcls_weakenBin_call hb hWb hinvL
                                  (fun ok h1 vs1 m1 hinv1 hva1 hscr1 => ?_)
                                clear hm0 hmL hinvL hfrL
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hm1_inv := hinv1.mem
                                      have hwv1_l : vs1.watch_vec.length = 4 * h.max_vars.toNat :=
                                        (wcls_inv_lens hinv1).2.2.2.1
                                      have hpwv1 : h1.watch_vec = h.watch_vec :=
                                        congrArg FullHdrCfg.watch_vec hinv1.fr.cfg
                                      have hot_lt : (vsL.scratch_buf[off.toNat + i.toNat] &&&
                                          0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat := by
                                        simp only [← hoffi_n]; exact hitem
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact wcls_bin_branch_wp hb hDb hPush hinv1 hblk hot_lt
                                            hhidx fun hK vsK mK hinvK => hJ (hK, vsK) mK hinvK
                                  · ftactic => exact wcls_finish hQ false hinv1
                            · ftactic =>
                                have hnb : (vsL.scratch_buf[(off + i).toNat] &&& 0x80000000#32) =
                                    0#32 := by
                                  simp only [hoffi_n]
                                  exact (by assumption :
                                    (vsL.scratch_buf[off.toNat + i.toNat] &&& 2147483648) = 0)
                                unfold BveWeakItemOk at hitem
                                rw [ite_eq_right (fun hne => hne hnb)] at hitem
                                have hrefL : vsL.scratch_buf[(off + i).toNat].toNat ∈
                                    arenaClauseRefs vsL.arena hL.arena_len.toNat := by
                                  rw [hinvL.refs]; exact hitem
                                have hwf := hinvL.ar.refs_wf _ hrefL
                                have hw_ar : vsL.scratch_buf[(off + i).toNat].toNat <
                                    vsL.arena.length := by omega
                                have hw2_ar : vsL.scratch_buf[(off + i).toNat].toNat + 2 <
                                    vsL.arena.length := by omega
                                have _har_bd : vsL.arena.length < 2 ^ 30 := by omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_state0 (α := FullHdr × ArrVals)
                                      (fun (hK, vsK) mK =>
                                        WclsInv F F_cur hp h vs R hK vsK mK)
                                      (fun _ ⟨hK, vsK⟩ mK hinvK => by
                                        rw [Blocks.get_here]; exact hJ (hK, vsK) mK hinvK)
                                      (fun _ hK => ?_)
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          refine wcls_weakenCls_call hb hWc hinvL
                                            (fun ok el' ext' m1 hext' hel' hinv1 => ?_)
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                let crW := vsL.scratch_buf[off.toNat + i.toNat]'(by
                                                  simp only [← hoffi_n]; exact hoffi_lt)
                                                have hcr_eq : crW.toNat =
                                                    vsL.scratch_buf[(off + i).toNat].toNat := by
                                                  simp only [crW, hoffi_n]
                                                have hw_ar' : crW.toNat < vsL.arena.length := by
                                                  rw [hcr_eq]; exact hw_ar
                                                have hw2_ar' :
                                                    crW.toNat + 2 < vsL.arena.length := by
                                                  rw [hcr_eq]; exact hw2_ar
                                                exact wcls_large_branch_wp hb hF hDec hPush hinv1
                                                  (hcr_eq.symm ▸ hrefL) hw_ar' hw2_ar' rfl hhidx
                                                  fun hN vsN mN hinvN => hK (hN, vsN) mN hinvN
                                            · ftactic => exact wcls_finish hQ false hinv1
                                      · ftactic => exact hK (hL, vsL) mL hinvL
                · ftactic => exact wcls_finish hQ true hinvL
      · intro _ hJ
        dsimp only
        exact wcls_hidx_branch_wp (h := h) (by simpa only [sep_assoc] using hm0)
          fun ⟨hidx, _⟩ m1 hres => hJ (hidx, ()) m1 hres

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_weaken_clauses`. -/
public theorem kissat_bve_weaken_clauses_wp (Γ : Env)
    (hWb : Γ.Has "kissat_weaken_binary" weakenBinarySpec)
    (hWc : Γ.Has "kissat_weaken_clause" weakenClauseSpec)
    (hDb : Γ.Has "kissat_delete_binary" deleteBinarySpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveWeakenClausesSpec a m Q X →
      Func.wp Γ kissat_bve_weaken_clauses_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hdisj, hhi, hit, hm, hQ⟩
  exact kissat_bve_weaken_clauses_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (weakenBinarySpecWith_emp_of_spec hWb)
    (weakenClauseSpecWith_emp_of_spec hWc)
    hDb
    (decClauseCountSpecWith_emp_of_spec hDec)
    (elimHeapPushSpecWith_emp_of_spec hPush)
    (hp, blk_lit, off, cnt, ()) m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hdisj, hhi, hit,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hl' hva hlv hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs hm' =>
        hQ ok h' vs' m' hfr hl' hva hlv hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
