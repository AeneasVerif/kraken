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

/-!
# WP Soundness Proof for `kissat_bve_commit_resolvents`
(`Proofs.Eliminate.kissat_bve_commit_resolvents`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. State Package & `ArrSet` Footprint Carving -/

private structure CommitStateOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop where
  frame : BveCommitFrame h0 h
  bounds : DenseHdrBounds h
  arr_lens : ArrLensOk h bveCommitArrs vs
  witness : CoreWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  refs_mono : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
    cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  scr_eq : vs.scratch_buf = vs0.scratch_buf

private abbrev CommitMem (F : ElimExtraFrame) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ F hp h ⋆ R) m

private def commitScrArrs : List ArrayFieldTag := [.scratch_buf]
private def commitFlArrs : List ArrayFieldTag := [.flags]
private def commitArArrs : List ArrayFieldTag := [.arena]
private def commitCopyArrs : List ArrayFieldTag := [.arena, .scratch_buf, .flags]
private def commitPushArrs : List ArrayFieldTag := [.arena, .watch_vec, .watch_stk, .wsort]

private abbrev commitRest (sub : List ArrayFieldTag) : List ArrayFieldTag :=
  bveCommitArrs.filter (· ∉ sub)

private theorem assignUnitArrs_nodup_c : assignUnitArrs.Nodup := by decide
private theorem addBinArrs_nodup_c : addBinArrs.Nodup := by decide
private theorem commitScrArrs_sub : commitScrArrs ⊆ bveCommitArrs := by decide
private theorem commitScrArrs_nodup : commitScrArrs.Nodup := by decide
private theorem commitFlArrs_sub : commitFlArrs ⊆ bveCommitArrs := by decide
private theorem commitFlArrs_nodup : commitFlArrs.Nodup := by decide
private theorem commitArArrs_sub : commitArArrs ⊆ bveCommitArrs := by decide
private theorem commitArArrs_nodup : commitArArrs.Nodup := by decide
private theorem commitCopyArrs_sub : commitCopyArrs ⊆ bveCommitArrs := by decide
private theorem commitCopyArrs_nodup : commitCopyArrs.Nodup := by decide
private theorem commitPushArrs_sub : commitPushArrs ⊆ bveCommitArrs := by decide
private theorem commitPushArrs_nodup : commitPushArrs.Nodup := by decide

private theorem commit_carve_sub {F : ElimExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {sub : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ bveCommitArrs) (hnd : sub.Nodup) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ F hp h ⋆ (ArrSet h (commitRest sub) vs ⋆ R)) m := by
  unfold CommitMem at hm; rw [ArrSet.carve sub hsub bveCommitArrs_nodup hnd] at hm; framecalc

private theorem commit_uncarve_sub {F : ElimExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {sub : List ArrayFieldTag} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ bveCommitArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hout : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆ F hp h' ⋆
      (ArrSet h (commitRest sub) vs ⋆ R)) m') :
    CommitMem F hp h' vs' R m' := by
  have hc := arrSet_carve_sub_congr hsub bveCommitArrs_nodup hnd hcfg hout
  have htail : ArrSet h (commitRest sub) vs = ArrSet h' (commitRest sub) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      exact (hout a ha.2).symm
  unfold CommitMem; rw [hc.2, ← htail]; framecalc

private theorem commit_carve_scr {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf vs.scratch_buf ⋆
      ArrSet h0 (commitRest commitScrArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitScrArrs commitScrArrs_sub bveCommitArrs_nodup
    commitScrArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.scratch_buf] vs ⋆ ArrSet h0 (commitRest commitScrArrs) vs) ⋆
    F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_scr {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf vs.scratch_buf ⋆
      ArrSet h0 (commitRest commitScrArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h vs R m := by
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitScrArrs commitScrArrs_sub bveCommitArrs_nodup
    commitScrArrs_nodup]
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.scratch_buf] vs ⋆ ArrSet h0 (commitRest commitScrArrs) vs) ⋆
    F hp h ⋆ R) m
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]; framecalc

private theorem commit_carve_fl {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (array (t := i32) h0.flags vs.flags ⋆
      (Eq (h.At hp) ⋆ ArrSet h0 (commitRest commitFlArrs) vs ⋆ F hp h ⋆ R)) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitFlArrs commitFlArrs_sub bveCommitArrs_nodup
    commitFlArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.flags] vs ⋆ ArrSet h0 (commitRest commitFlArrs) vs) ⋆
    F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_fl {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {fl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (array (t := i32) h0.flags fl' ⋆
      (Eq (h.At hp) ⋆ ArrSet h0 (commitRest commitFlArrs) vs ⋆ F hp h ⋆ R)) m) :
    CommitMem F hp h { vs with flags := fl' } R m := by
  let vs' := { vs with flags := fl' }
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitFlArrs commitFlArrs_sub bveCommitArrs_nodup
    commitFlArrs_nodup]
  have hrest : ArrSet h0 (commitRest commitFlArrs) vs' = ArrSet h0 (commitRest commitFlArrs) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2; cases a <;> first | rfl | exact absurd (by decide) hne
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.flags] vs' ⋆ ArrSet h0 (commitRest commitFlArrs) vs') ⋆
    F hp h ⋆ R) m
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_carve_ar {F : ElimExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ F hp h ⋆
      (ArrSet h (commitRest commitArArrs) vs ⋆ R)) m := by
  unfold CommitMem at hm
  rw [ArrSet.carve commitArArrs commitArArrs_sub bveCommitArrs_nodup commitArArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h [.arena] vs ⋆ ArrSet h (commitRest commitArArrs) vs) ⋆
    F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_ar {F : ElimExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {vs : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ F hp h' ⋆
      (ArrSet h (commitRest commitArArrs) vs ⋆ R)) m') :
    CommitMem F hp h' { vs with arena := ar' } R m' := by
  let vs' := { vs with arena := ar' }
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitArArrs commitArArrs_sub bveCommitArrs_nodup
    commitArArrs_nodup]
  have hrest : ArrSet h (commitRest commitArArrs) vs' = ArrSet h (commitRest commitArArrs) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2; cases a <;> first | rfl | exact absurd (by decide) hne
  change (Eq (h'.At hp) ⋆ (ArrSet h [.arena] vs' ⋆ ArrSet h (commitRest commitArArrs) vs') ⋆
    F hp h' ⋆ R) m'
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_carve_copy {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ array (t := i32) h0.flags vs.flags ⋆
      ArrSet h0 (commitRest commitCopyArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitCopyArrs commitCopyArrs_sub bveCommitArrs_nodup
    commitCopyArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .scratch_buf, .flags] vs ⋆
    ArrSet h0 (commitRest commitCopyArrs) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_copy {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {ar' fl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
      array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ array (t := i32) h0.flags fl' ⋆
      ArrSet h0 (commitRest commitCopyArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h { vs with arena := ar', flags := fl' } R m := by
  let vs' := { vs with arena := ar', flags := fl' }
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitCopyArrs commitCopyArrs_sub bveCommitArrs_nodup
    commitCopyArrs_nodup]
  have hrest : ArrSet h0 (commitRest commitCopyArrs) vs' =
      ArrSet h0 (commitRest commitCopyArrs) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2; cases a <;> first | rfl | exact absurd (by decide) hne
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .scratch_buf, .flags] vs' ⋆
    ArrSet h0 (commitRest commitCopyArrs) vs') ⋆ F hp h ⋆ R) m
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_carve_push {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i32) h0.watch_stk vs.watch_stk ⋆
      array (t := i32) h0.wsort vs.wsort ⋆
      ArrSet h0 (commitRest commitPushArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitPushArrs commitPushArrs_sub bveCommitArrs_nodup
    commitPushArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .watch_vec, .watch_stk, .wsort] vs ⋆
    ArrSet h0 (commitRest commitPushArrs) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_push {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {ar' wv' ws' so' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
      array (t := i32) h0.watch_vec wv' ⋆ array (t := i32) h0.watch_stk ws' ⋆
      array (t := i32) h0.wsort so' ⋆
      ArrSet h0 (commitRest commitPushArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h
      { vs with arena := ar', watch_vec := wv', watch_stk := ws', wsort := so' } R m := by
  let vs' := { vs with arena := ar', watch_vec := wv', watch_stk := ws', wsort := so' }
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitPushArrs commitPushArrs_sub bveCommitArrs_nodup
    commitPushArrs_nodup]
  have hrest : ArrSet h0 (commitRest commitPushArrs) vs' =
      ArrSet h0 (commitRest commitPushArrs) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2; cases a <;> first | rfl | exact absurd (by decide) hne
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .watch_vec, .watch_stk, .wsort] vs' ⋆
    ArrSet h0 (commitRest commitPushArrs) vs') ⋆ F hp h ⋆ R) m
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_push_call_mem {F : ElimExtraFrame} {hp : BitVec 64} {h0 hP : FullHdr}
    {arK : List (BitVec 32)} {vsP : ArrVals} {R : Mem 64 → Prop} {mP : Mem 64}
    (hcfgP : h0.CfgEq hP)
    (hmP : (Eq (hP.At hp) ⋆ array (t := i32) h0.arena arK ⋆
      array (t := i32) h0.watch_vec vsP.watch_vec ⋆ array (t := i32) h0.watch_stk vsP.watch_stk ⋆
      array (t := i32) h0.wsort vsP.wsort ⋆
      ArrSet h0 (commitRest commitPushArrs) vsP ⋆ F hp hP ⋆ R) mP) :
    (Eq (hP.At hp) ⋆ array (t := i32) hP.watch_vec vsP.watch_vec ⋆
      array (t := i32) hP.watch_stk vsP.watch_stk ⋆ array (t := i32) hP.wsort vsP.wsort ⋆
      F hp hP ⋆ (array (t := i32) h0.arena arK ⋆ ArrSet h0 (commitRest commitPushArrs) vsP ⋆ R))
      mP := by
  have h1 : hP.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfgP
  have h2 : hP.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfgP
  have h3 : hP.wsort = h0.wsort := congrArg FullHdrCfg.wsort hcfgP
  rw [h1, h2, h3]; framecalc

private theorem commit_push_post_mem {F : ElimExtraFrame} {hp : BitVec 64} {h0 hP hP1 : FullHdr}
    {arK wv' ws' so' : List (BitVec 32)} {vsP : ArrVals} {R : Mem 64 → Prop} {mP1 : Mem 64}
    (hcfgP : h0.CfgEq hP)
    (hmP1 : (Eq (hP1.At hp) ⋆ array (t := i32) hP.watch_vec wv' ⋆
      array (t := i32) hP.watch_stk ws' ⋆ array (t := i32) hP.wsort so' ⋆
      F hp hP1 ⋆ (array (t := i32) h0.arena arK ⋆ ArrSet h0 (commitRest commitPushArrs) vsP ⋆ R))
      mP1) :
    let vsP1 := { vsP with watch_vec := wv', watch_stk := ws', wsort := so' }
    (Eq (hP1.At hp) ⋆ array (t := i32) h0.arena arK ⋆
      array (t := i32) h0.watch_vec wv' ⋆ array (t := i32) h0.watch_stk ws' ⋆
      array (t := i32) h0.wsort so' ⋆
      ArrSet h0 (commitRest commitPushArrs) vsP1 ⋆ F hp hP1 ⋆ R) mP1 := by
  intro vsP1
  have h1 : hP.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfgP
  have h2 : hP.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfgP
  have h3 : hP.wsort = h0.wsort := congrArg FullHdrCfg.wsort hcfgP
  have hrest : ArrSet h0 (commitRest commitPushArrs) vsP1 =
      ArrSet h0 (commitRest commitPushArrs) vsP :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2; cases a <;> first | rfl | exact absurd (by decide) hne
  rw [h1, h2, h3] at hmP1; rw [hrest]; framecalc

/-! ## 2. Pure Invariant Transition Helpers -/

private theorem commit_after_empty {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [])) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_inconsistent 1#64) vsL ∧ F0.Unsat := by
  have hunsF : (cnfOfClauses F_cur).Unsat := fwd_entails_empty_unsat hent
  have huns0 : F0.Unsat := hst.witness.ext_sound.2 hunsF
  have hfr : BveCommitFrame h0 (hL.set_inconsistent 1#64) :=
    hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _⟩
  refine ⟨⟨hfr, denseHdrBounds_set_inconsistent hst.bounds 1#64, hst.arr_lens,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl (fun _ => hunsF)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq⟩, huns0⟩

private theorem commit_after_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_oom 1#64) vsL := by
  have hfr : BveCommitFrame h0 (hL.set_oom 1#64) :=
    hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _⟩
  exact ⟨hfr, { hst.bounds with max_vars_lt := hst.bounds.max_vars_lt }, hst.arr_lens,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq⟩

private theorem commit_after_num_irred {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (ni : BitVec 64) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_num_irred ni) vsL := by
  have hfr : BveCommitFrame h0 (hL.set_num_irred ni) :=
    hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _⟩
  exact ⟨hfr, { hst.bounds with max_vars_lt := hst.bounds.max_vars_lt }, hst.arr_lens,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq⟩

private theorem commit_after_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {fl' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hfl' : fl'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with flags := fl' } := by
  refine ⟨hst.frame, hst.bounds, ?_,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq⟩
  intro a ha; cases a with | flags => exact hfl' | _ => exact hst.arr_lens _ ha

private theorem commit_after_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AssignUnitPost F0 F_cur hL
      (assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss')
      vsL vs' lit ok) :
    let h' := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have hfrStep : BveCommitFrame hL h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hpost.cur_level_zero, Nat.le_refl _⟩
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hwv' : vs'.watch_vec = vsL.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws' : vs'.watch_stk = vsL.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hb' : DenseHdrBounds h' :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, hst.bounds.arena_len_le, hst.bounds.wlen_le,
     hpost.ok_post.trail_end_le, hpost.ok_post.propagated_le⟩
  have hlen' : ArrLensOk h' bveCommitArrs vs' := by
    intro a ha
    by_cases hmem : a ∈ assignUnitArrs
    · exact hpost.ok_post.arr_lens a hmem
    · have heq := hpost.unowned_eq a hmem
      have h0a := hst.arr_lens a ha
      have hexp : expectedArrLen h' a = expectedArrLen hL a := by cases a <;> rfl
      rw [hexp, ← h0a]
      cases a <;> simpa [ArrVals.get] using congrArg List.length heq
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok_post.trail_ok hpost.cur_level_zero
      (by rw [har']; exact hst.witness.arena)
      (by rw [har', hwv', hws']; exact hst.witness.watches)
      (by rw [har']; exact hst.witness.srch_ok)
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', har' ▸ hst.nodup,
    fun cr hcr => har' ▸ hst.refs_mono cr hcr, hscr'.trans hst.scr_eq⟩

private theorem commit_after_addBin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL vs' : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AddBinPost F0 F_cur hL
      (addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc') vsL vs' r) :
    let h' := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have hfrStep : BveCommitFrame hL h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _⟩
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hb' : DenseHdrBounds h' :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, hst.bounds.arena_len_le, hpost.ok.wlen_le,
     hpost.ok.trail_end_le, hpost.ok.propagated_le⟩
  have hlen' : ArrLensOk h' bveCommitArrs vs' := by
    intro a ha
    by_cases hmem : a ∈ addBinArrs
    · exact hpost.ok.arr_lens a hmem
    · have heq := hpost.unowned_eq a hmem
      have h0a := hst.arr_lens a ha
      have hexp : expectedArrLen h' a = expectedArrLen hL a := by cases a <;> rfl
      rw [hexp, ← h0a]
      cases a <;> simpa [ArrVals.get] using congrArg List.length heq
  have hmw' := modeWatchesInv_of_bin_extend hst.witness.watches hpost.ok.layout hpost.watch_ext
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok.trail_ok hst.frame.cur_level_zero
      (by rw [har']; exact hst.witness.arena)
      (by rw [har']; exact hmw')
      (by rw [har']; exact hst.witness.srch_ok)
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', har' ▸ hst.nodup,
    fun cr hcr => har' ▸ hst.refs_mono cr hcr, hscr'.trans hst.scr_eq⟩

private theorem commit_after_copy {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {arK flK : List (BitVec 32)}
    {p sz : Nat} {sz_bv : BitVec 32}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hdm : h0.dense_mode ≠ 0#64) (hsz_eq : sz_bv.toNat = sz) (hge3 : 3 ≤ sz)
    (hcap_ok : hL.arena_len.toNat + 3 + sz ≤ hL.arena_cap.toNat)
    (hp_le : p + 1 + sz ≤ vs0.scratch_buf.length)
    (hlits_lt : ∀ k < sz, (vs0.scratch_buf[p + 1 + k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range sz).map fun k =>
      (vs0.scratch_buf[p + 1 + k]?.getD 0#32).toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range sz).map fun k => (vs0.scratch_buf[p + 1 + k]?.getD 0#32).toNat)))
    (harK_len : arK.length = hL.arena_cap.toNat)
    (hflK_len : flK.length = hL.max_vars.toNat)
    (hhold : ∀ i < hL.arena_len.toNat, arK[i]? = vsL.arena[i]?)
    (hhdr : arK[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (hsrch_slot : arK[hL.arena_len.toNat + 1]? = some 2#32)
    (hsz_slot : arK[hL.arena_len.toNat + 2]? = some sz_bv)
    (hlits_eq : ∀ i < sz, arK[hL.arena_len.toNat + 3 + i]? = vs0.scratch_buf[p + 1 + i]?) :
    let hA := hL.set_arena_len (hL.arena_len + 3#64 + sz_bv.setWidth 64)
    let vsA := { vsL with arena := arK, flags := flK }
    CommitStateOk F0 F_cur h0 vs0 hA vsA ∧
    hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat := by
  intro hA vsA
  have hac := hst.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_eq : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
  have halA_n : hA.arena_len.toNat = hL.arena_len.toNat + 3 + sz := by
    change (hL.arena_len + 3#64 + sz_bv.setWidth 64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, Dense.bv32_setWidth64_toNat, hsz_eq]
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    rw [h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbits := elim_arenaHdrWord_bits 0#32 false
  have hnoshrk : (arK[hL.arena_len.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hbits.1
  have hnogarb : (arK[hL.arena_len.toNat]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hbits.2
  have hsz_get : (arK[hL.arena_len.toNat + 2]?.getD 0#32).toNat = sz := by
    rw [hsz_slot, Option.getD_some, hsz_eq]
  have harL_len : vsL.arena.length = hL.arena_cap.toNat := hst.arr_lens .arena (by decide)
  obtain ⟨hrefs_eq, haA, hndA_fn⟩ := arenaClausesInv_append_slice
    (p := p + 1) (scr := vs0.scratch_buf)
    (hcv_eq ▸ hst.witness.arena) (by omega) hge3 (by omega) (by omega)
    hlits_lt hnd_lits hent hhold hnoshrk hnogarb hsz_get hlits_eq
  have hhrefs : arenaClauseRefs arK hA.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat ++ [hL.arena_len.toNat] := by
    rw [halA_n]; exact hrefs_eq
  have hmonoStep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat,
      r ∈ arenaClauseRefs arK hA.arena_len.toNat := fun r hr => by
    rw [hhrefs]; exact List.mem_append.mpr (Or.inl hr)
  have hdmL : hL.dense_mode ≠ 0#64 := hst.frame.dense_mode ▸ hdm
  have hmwL := hst.witness.watches
  simp only [ModeWatchesInv, hdmL, ↓reduceIte] at hmwL
  have hentId : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hdwA : DenseWatchesInv F_cur hL.cur_vars.toNat hA.arena_len.toNat hL.wlen.toNat
      arK vsL.watch_vec vsL.watch_stk :=
    ⟨hmwL.layout, fun l hl =>
      denseWatchSliceOk_mono hentId (Nat.le_refl _) hmonoStep (fun _ _ => rfl) (hmwL.slices l hl)⟩
  have hdmA : hA.dense_mode ≠ 0#64 := hdmL
  have hmwA : ModeWatchesInv F_cur hA.cur_vars.toNat hA.arena_len.toNat hA.wlen.toNat
      hA.dense_mode vsA.arena vsA.watch_vec vsA.watch_stk := by
    simp only [ModeWatchesInv, hdmA, ↓reduceIte]; exact hdwA
  have hfrStep : BveCommitFrame hL hA :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, by omega⟩
  have hbA : DenseHdrBounds hA :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, by rw [halA_n]; exact hcap_ok, hst.bounds.wlen_le,
     hst.bounds.trail_end_le, hst.bounds.propagated_le⟩
  have hlenA : ArrLensOk hA bveCommitArrs vsA := by
    intro a ha
    cases a with
    | arena => exact harK_len
    | flags => exact hflK_len
    | _ => exact hst.arr_lens _ ha
  have hwA : CoreWitnessInv F0 F_cur hA vsA :=
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl
      (by change ArenaClausesInv F_cur hL.cur_vars.toNat hA.arena_len.toNat arK
          rw [halA_n, hcv_eq]; exact haA) hmwA
      (by
        change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arK hA.arena_len.toNat) arK
        rw [halA_n]
        exact arenaLargeSrchOk_append hst.witness.srch_ok
          (fun r hr => (hst.witness.arena.refs_wf r hr).1) hrefs_eq hhold
          (by rw [hsrch_slot, Option.getD_some]; rfl) (by rw [hsz_get]; exact hge3))
  refine ⟨⟨hst.frame.trans hfrStep, hbA, hlenA, hwA, halA_n ▸ hndA_fn hst.nodup,
    fun cr hcr => hmonoStep cr (hst.refs_mono cr hcr), hst.scr_eq⟩, ?_⟩
  rw [hhrefs]; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

private theorem commit_after_push {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hP : FullHdr} {vs0 vsP : ArrVals}
    {wlen' wusable' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    {lit sz_bv cref : BitVec 32} {ok : Bool}
    (hst : CommitStateOk F0 F_cur h0 vs0 hP vsP)
    (hdm : h0.dense_mode ≠ 0#64) (hsz3 : 3 ≤ sz_bv.toNat) (hsz_lt : sz_bv.toNat < 2 ^ 31)
    (hcr_lt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs vsP.arena hP.arena_len.toNat)
    (hpost : PushWatchPost hP vsP.watch_vec vsP.watch_stk lit (sz_bv &&& 0x7FFFFFFF#32)
      cref 2#32 ok wlen' wvec' wstk' wsort') :
    let h' := (hP.set_wlen wlen').set_wusable wusable'
    let vs' := { vsP with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h' vs'
  obtain ⟨hwl', hwv', hws', hso', hlay', hoth, htrue, hfalse⟩ := hpost
  have hdmP : hP.dense_mode ≠ 0#64 := hst.frame.dense_mode ▸ hdm
  have hmwP := hst.witness.watches
  simp only [ModeWatchesInv, hdmP, ↓reduceIte] at hmwP
  have hmask : (sz_bv &&& 0x7FFFFFFF#32) = sz_bv := fwd_bv32_mask_7fffffff_eq hsz_lt
  have hnb : ((sz_bv &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide]; simp
  have hdw' : DenseWatchesInv F_cur hP.cur_vars.toNat hP.arena_len.toNat wlen'.toNat
      vsP.arena wvec' wstk' :=
    denseWatchesInv_of_push_occ hmwP hlay' hoth
      (fun ht => by
        obtain ⟨hl, _, hsz', hcpy, hw0, hw1⟩ := htrue ht
        exact ⟨hl, hsz', hcpy, hw0, hw1 (by decide)⟩)
      hfalse hnb (by rw [hmask]; exact hsz3) hcr_lt href
  have hdm' : h'.dense_mode ≠ 0#64 := hdmP
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    simp only [ModeWatchesInv, hdm', ↓reduceIte]; exact hdw'
  have hfrStep : BveCommitFrame hP h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, hst.bounds.arena_len_le, hwl',
     hst.bounds.trail_end_le, hst.bounds.propagated_le⟩
  have hlen' : ArrLensOk h' bveCommitArrs vs' := by
    intro a ha
    cases a with
    | watch_vec => exact hwv' | watch_stk => exact hws' | wsort => exact hso'
    | _ => exact hst.arr_lens _ ha
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl hst.witness.arena hmw' hst.witness.srch_ok
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', hst.nodup, hst.refs_mono, hst.scr_eq⟩

private theorem commit_after_push_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hP : FullHdr} {vs0 vsP : ArrVals} {cr : Nat} {ag : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hP vsP)
    (href : cr ∈ arenaClauseRefs vsP.arena hP.arena_len.toNat) (hcr_lt : cr < vsP.arena.length) :
    let arG := vsP.arena.set cr (vsP.arena[cr] ||| 0x00080000#32)
    let hG := (hP.set_arena_garbage ag).set_oom 1#64
    CommitStateOk F0 F_cur h0 vs0 hG { vsP with arena := arG } := by
  intro arG hG
  have harL : vsP.arena.length = hP.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hal_le : hP.arena_len.toNat ≤ vsP.arena.length := by rw [harL]; exact hst.bounds.arena_len_le
  have hhdr_eq : vsP.arena[cr] = arenaHdr vsP.arena cr := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  have hmg := arenaClausesInv_markGarb hal_le hst.witness.arena href
  have harG_eq : arG = vsP.arena.set cr (arenaHdr vsP.arena cr ||| 0x00080000#32) := by
    simp only [arG, hhdr_eq]
  have hrefsG : arenaClauseRefs arG hP.arena_len.toNat =
      arenaClauseRefs vsP.arena hP.arena_len.toNat := harG_eq ▸ hmg.1
  have haG : ArenaClausesInv F_cur hP.cur_vars.toNat hP.arena_len.toNat arG := harG_eq ▸ hmg.2.1
  have hndG : ArenaVarsNodup hP.arena_len.toNat arG := harG_eq ▸ hmg.2.2.1 hst.nodup
  have hmwG := modeWatchesInv_with_refs hst.witness.watches (fun r hr => hrefsG ▸ hr)
  have hfrStep : BveCommitFrame hP hG :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _⟩
  have hbG : DenseHdrBounds hG :=
    { denseHdrBounds_set_arena_garbage hst.bounds ag with max_vars_lt := hst.bounds.max_vars_lt }
  have hlenG : ArrLensOk hG bveCommitArrs { vsP with arena := arG } := by
    intro a ha
    cases a with
    | arena =>
      change (vsP.arena.set cr (vsP.arena[cr] ||| 0x00080000#32)).length = hP.arena_cap.toNat
      rw [List.length_set]; exact harL
    | _ => exact hst.arr_lens _ ha
  have hwG : CoreWitnessInv F0 F_cur hG { vsP with arena := arG } :=
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl haG hmwG
      (by
        change arenaLargeSrchOk (arenaClauseRefs arG hP.arena_len.toNat) arG
        simpa only [harG_eq] using
          arenaLargeSrchOk_markGarb hal_le hst.witness.arena href hst.witness.srch_ok)
  exact ⟨hst.frame.trans hfrStep, hbG, hlenG, hwG, hndG,
    fun r hr => hrefsG ▸ hst.refs_mono r hr, hst.scr_eq⟩

/-! ## 3. AST-Extracted Sub-Proofs (`flags`, Copy Loop, Push Loop) -/

private def commitFlagUpdAst (flPtr cv : BitVec 64) (lit v : BitVec 32)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
    fun Js =>
    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, PUnit.unit)⟩ fun p_1 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
      (Arg.var p_1.fst, Arg.var cv, PUnit.unit)⟩ fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, PUnit.unit)⟩ fun p_3 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p_3.fst, Arg.imm 4, PUnit.unit)⟩ fun p_4 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var flPtr, Arg.var p_4.fst, PUnit.unit)⟩ fun p_5 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var v, PUnit.unit)⟩ fun p_6 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p_6.fst, Arg.imm 4, PUnit.unit)⟩ fun p_7 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var flPtr, Arg.var p_7.fst, PUnit.unit)⟩ fun p_8 =>
       Expr.load (t := i32) (Arg.var p_8.fst) fun ld =>
       Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.imm 8, PUnit.unit)⟩ fun p_9 =>
       Expr.let_ ⟨OpCode.or i32, (Arg.var p_9.fst, Arg.imm 16, PUnit.unit)⟩ fun p_10 =>
       Expr.group (sig := [[i32]])
         (fun _ => Blocks.cons (fun p =>
           Expr.let_ ⟨OpCode.or i32, (Arg.var p_10.fst, Arg.var p.fst, PUnit.unit)⟩ fun p =>
           Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_5.fst) (Expr.jump Js.fst PUnit.unit))
           Blocks.nil)
         fun Js =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var lit, Arg.imm 1, PUnit.unit)⟩ fun p =>
         Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
           (Arg.var p.fst, Arg.imm 0, PUnit.unit)⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.jump Js.fst (Arg.imm 64, PUnit.unit))
           (Expr.jump Js.fst (Arg.imm 32, PUnit.unit)))
      (Expr.jump Js.fst PUnit.unit)

private theorem commit_flag_upd_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (flPtr cv : BitVec 64) (lit v : BitVec 32) (fl0 : List (BitVec 32))
    (R_fl : Mem 64 → Prop) (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hcv_le : cv.toNat ≤ fl0.length) (hm0 : (array (t := i32) flPtr fl0 ⋆ R_fl) m0)
    (hCont : ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = fl0.length → (array (t := i32) flPtr fl' ⋆ R_fl) m' → wp Γ Q X cont m') :
    wp Γ Q X (commitFlagUpdAst flPtr cv lit v cont) m0 := by
  unfold commitFlagUpdAst
  let FlInv : List (BitVec 32) → Mem 64 → Prop := fun fl m =>
    fl.length = fl0.length ∧ (array (t := i32) flPtr fl ⋆ R_fl) m
  refine wp_join_state0 (α := List (BitVec 32)) FlInv ?_ ?_
  · rintro _ fl' m' ⟨hlen, hm'⟩
    rw [Blocks.get_here]; exact hCont fl' m' hlen hm'
  · intro _ hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : (BitVec.setWidth 64 v).toNat < fl0.length := by
            have hlt : v.toNat % 2 ^ 64 < cv.toNat := by assumption
            rw [Dense.bv32_setWidth64_toNat]
            have hmod : v.toNat % 2 ^ 64 = v.toNat := Nat.mod_eq_of_lt (by omega)
            omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (t := i32) (α := BitVec 32) id (fun _ m' => m' = m0) ?_ ?_
              · rintro _ w m' rfl
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m1 fl1 hfl1 _ hm1
                    exact hJ fl1 m1 ⟨by rw [hfl1, List.length_set], hm1⟩
              · intro _ hSel
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl
      · ftactic => exact hJ fl0 m0 ⟨rfl, hm0⟩

private def commitCopyLoopAst (arPtr scrPtr flPtr cv p1 cr : BitVec 64) (sz_bv : BitVec 32)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons (fun p_1 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide),
          (Arg.var p_1.fst, Arg.var sz_bv, PUnit.unit)⟩ fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_1.fst, PUnit.unit)⟩ fun p_3 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p1, Arg.var p_3.fst, PUnit.unit)⟩ fun p =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var scrPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
           Expr.load (t := i32) (Arg.var p.fst) fun ld =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var cr, Arg.imm 3, PUnit.unit)⟩ fun p =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_1.fst, PUnit.unit)⟩ fun p_4 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_4.fst, PUnit.unit)⟩ fun p =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var arPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
           Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
             (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, PUnit.unit)⟩ fun p =>
              commitFlagUpdAst flPtr cv ld p.fst
                (Expr.let_ ⟨OpCode.add i32, (Arg.var p_1.fst, Arg.imm 1, PUnit.unit)⟩ fun p =>
                 Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))))
          cont)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit)

private theorem commit_copy_loop_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (arPtr scrPtr flPtr cv p1 cr : BitVec 64) (sz_bv : BitVec 32)
    (ar0 scr fl0 : List (BitVec 32)) (R_cp : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hcv_le : cv.toNat ≤ fl0.length)
    (hp1_le : p1.toNat + sz_bv.toNat ≤ scr.length) (hscr_lt : scr.length < dimacsBound)
    (har_le : cr.toNat + 3 + sz_bv.toNat ≤ ar0.length) (har_lt : ar0.length < 2 * dimacsBound)
    (hm0 : (array (t := i32) arPtr ar0 ⋆ array (t := i32) scrPtr scr ⋆
      array (t := i32) flPtr fl0 ⋆ R_cp) m0)
    (hCont : ∀ (arK flK : List (BitVec 32)) (mK : Mem 64),
      arK.length = ar0.length → flK.length = fl0.length →
      (∀ i < cr.toNat + 3, arK[i]? = ar0[i]?) →
      (∀ j < sz_bv.toNat, arK[cr.toNat + 3 + j]? = scr[p1.toNat + j]?) →
      (array (t := i32) arPtr arK ⋆ array (t := i32) scrPtr scr ⋆
        array (t := i32) flPtr flK ⋆ R_cp) mK → wp Γ Q X cont mK) :
    wp Γ Q X (commitCopyLoopAst arPtr scrPtr flPtr cv p1 cr sz_bv cont) m0 := by
  unfold dimacsBound at hscr_lt har_lt
  unfold commitCopyLoopAst
  let CpSt := BitVec 32 × List (BitVec 32) × List (BitVec 32)
  let CpInv : CpSt → Mem 64 → Prop := fun (k, arK, flK) mK =>
    k.toNat ≤ sz_bv.toNat ∧ arK.length = ar0.length ∧ flK.length = fl0.length ∧
    (∀ i < cr.toNat + 3, arK[i]? = ar0[i]?) ∧
    (∀ j < k.toNat, arK[cr.toNat + 3 + j]? = scr[p1.toNat + j]?) ∧
    (array (t := i32) arPtr arK ⋆ array (t := i32) scrPtr scr ⋆
      array (t := i32) flPtr flK ⋆ R_cp) mK
  refine wp_while_state1 (t := i32) (α := CpSt) (fun s => s.1)
    (fun s => sz_bv.toNat - s.1.toNat) CpInv ?_ ?_
  · intro _ hCp
    sym =>
      fsteps_nogrp
      ftactic => exact hCp (0#32, ar0, fl0) m0 ⟨by simp, rfl, rfl, fun _ _ => rfl,
        fun _ hj => by simp at hj, hm0⟩
  · rintro _ ⟨k, arK, flK⟩ mK ⟨hk_le, harK_len, hflK_len, hhold, hlits, hmK⟩ hCp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz_bv.toNat := by assumption
          have hpk_scr : p1.toNat + k.toNat < scr.length := by omega
          have har_idx : cr.toNat + k.toNat + 3 < arK.length := by omega
          have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mK1 arK1 harK1 _ hmK1
              have harK1_len : arK1.length = ar0.length := by
                rw [harK1, List.length_set]; exact harK_len
              have hmK1_fl : (array (t := i32) flPtr flK ⋆
                  (array (t := i32) arPtr arK1 ⋆ array (t := i32) scrPtr scr ⋆ R_cp)) mK1 := by
                framecalc
              refine commit_flag_upd_wp Γ Q X flPtr cv scr[p1.toNat + k.toNat]
                (scr[p1.toNat + k.toNat] >>> 1#32) flK
                (array (t := i32) arPtr arK1 ⋆ array (t := i32) scrPtr scr ⋆ R_cp) _ mK1
                (by rw [hflK_len]; exact hcv_le) hmK1_fl fun flK2 mK2 hflK2 hmK2 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hCp (k + 1#32, arK1, flK2) mK2 (by dsimp only; rw [hk1_n]; omega)
                    ⟨by rw [hk1_n]; omega, harK1_len, hflK2.trans hflK_len, ?_, ?_,
                     by framecalc⟩
                  · intro i hi
                    rw [harK1, List.getElem?_set_ne (by omega)]; exact hhold i hi
                  · intro j hj; rw [hk1_n] at hj
                    by_cases hjk : j = k.toNat
                    · subst hjk
                      rw [harK1, show cr.toNat + 3 + k.toNat = cr.toNat + k.toNat + 3 by omega,
                        List.getElem?_set_self har_idx, List.getElem?_eq_getElem hpk_scr]
                    · rw [harK1, List.getElem?_set_ne (by omega)]; exact hlits j (by omega)
      · ftactic =>
          have hk_eq : k.toNat = sz_bv.toNat := by omega
          exact hCont arK flK mK harK_len hflK_len hhold (hk_eq ▸ hlits) hmK

private def commitPushLoopAst (hp arPtr cr : BitVec 64) (sz_bv : BitVec 32)
    (Jstep : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons (fun p_3 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide),
          (Arg.var p_3.fst, Arg.var sz_bv, PUnit.unit)⟩ fun p_4 =>
        Expr.jnz (Arg.var p_4.fst)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var cr, Arg.imm 3, PUnit.unit)⟩ fun p_5 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_3.fst, PUnit.unit)⟩ fun p_6 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p_5.fst, Arg.var p_6.fst, PUnit.unit)⟩ fun p_7 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, PUnit.unit)⟩ fun p_8 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var arPtr, Arg.var p_8.fst, PUnit.unit)⟩ fun p_9 =>
           Expr.load (t := i32) (Arg.var p_9.fst) fun ld =>
           Expr.let_ ⟨OpCode.and i32,
             (Arg.var sz_bv, Arg.imm 2147483647, PUnit.unit)⟩ fun p_10 =>
           Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var cr, PUnit.unit)⟩ fun p_11 =>
           Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
             (Arg.var hp, Arg.var ld, Arg.var p_10.fst, Arg.var p_11.fst, Arg.imm 2, PUnit.unit)
             fun p_12 =>
           Expr.jnz (Arg.var p_12.fst)
             (Expr.let_ ⟨OpCode.add i32, (Arg.var p_3.fst, Arg.imm 1, PUnit.unit)⟩ fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
             (Expr.let_ ⟨OpCode.mul i64, (Arg.var cr, Arg.imm 4, PUnit.unit)⟩ fun p_13 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var arPtr, Arg.var p_13.fst, PUnit.unit)⟩ fun p_14 =>
              Expr.let_ ⟨OpCode.mul i64, (Arg.var cr, Arg.imm 4, PUnit.unit)⟩ fun p_15 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var arPtr, Arg.var p_15.fst, PUnit.unit)⟩ fun p_16 =>
              Expr.load (t := i32) (Arg.var p_16.fst) fun ld =>
              Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.imm 524288, PUnit.unit)⟩ fun p_17 =>
              Expr.store (t := i32) (Arg.var p_17.fst) (Arg.var p_14.fst)
                (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, PUnit.unit)⟩ fun p_18 =>
                 Expr.load (t := i64) (Arg.var p_18.fst) fun ld =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.imm 3, PUnit.unit)⟩ fun p_19 =>
                 Expr.let_ ⟨OpCode.zext 32 64, (Arg.var sz_bv, PUnit.unit)⟩ fun p_20 =>
                 Expr.let_ ⟨OpCode.add i64,
                   (Arg.var p_19.fst, Arg.var p_20.fst, PUnit.unit)⟩ fun p_21 =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, PUnit.unit)⟩ fun p_22 =>
                 Expr.store (t := i64) (Arg.var p_21.fst) (Arg.var p_22.fst)
                   (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, PUnit.unit)⟩ fun p_23 =>
                    Expr.store (t := i64) (Arg.imm 1) (Arg.var p_23.fst)
                      (Expr.ret (Arg.imm 2, PUnit.unit))))))
          (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 488, PUnit.unit)⟩ fun p =>
           Expr.load (t := i64) (Arg.var p.fst) fun ld =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.imm 1, PUnit.unit)⟩ fun p =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 488, PUnit.unit)⟩ fun p_5 =>
           Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_5.fst) (Expr.jump Jstep PUnit.unit)))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit)

private theorem commit_push_loop_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp cr : BitVec 64) (sz_bv : BitVec 32)
    (h0 hA : FullHdr) (vs0 vsA : ArrVals) (R : Mem 64 → Prop) (Jstep : Cont []) (mA : Mem 64)
    (hdm0 : h0.dense_mode ≠ 0#64) (hsz3 : 3 ≤ sz_bv.toNat) (hsz_lt31 : sz_bv.toNat < 2 ^ 31)
    (hcr_le : cr.toNat + 3 + sz_bv.toNat ≤ vsA.arena.length)
    (hcr_lt31 : cr.toNat < 2 ^ 31)
    (href_al : cr.toNat ∈ arenaClauseRefs vsA.arena hA.arena_len.toNat)
    (hstA : CommitStateOk F0 F_cur h0 vs0 hA vsA)
    (hmA : CommitMem F hp hA vsA R mA)
    (hRet : ∀ r h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp h' vs' R m' → Q (r, ()) m')
    (hStep : ∀ h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
      CommitMem F hp h' vs' R m' → Jstep () m') :
    wp Γ Q X (commitPushLoopAst hp hA.arena cr sz_bv Jstep) mA := by
  unfold commitPushLoopAst
  have hcfgA : h0.CfgEq hA := hstA.frame.hdr.cfg
  have har0_eq : hA.arena = h0.arena := congrArg FullHdrCfg.arena hcfgA
  have hcr32_n : (cr.setWidth 32).toNat = cr.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hcr32_lt31 : (cr.setWidth 32).toNat < 2 ^ 31 := by omega
  have hsz_mask := fwd_bv32_mask_7fffffff_eq hsz_lt31
  have hmP0 := commit_carve_push hcfgA hmA
  rw [← har0_eq] at hmP0
  let arK := vsA.arena
  let PsSt := BitVec 32 × FullHdr × ArrVals
  let PsInv : PsSt → Mem 64 → Prop := fun (kP, hP, vsP) mP =>
    kP.toNat ≤ sz_bv.toNat ∧ hP.arena_len = hA.arena_len ∧ vsP.arena = arK ∧
    CommitStateOk F0 F_cur h0 vs0 hP vsP ∧
    (Eq (hP.At hp) ⋆ array (t := i32) hA.arena arK ⋆
      array (t := i32) h0.watch_vec vsP.watch_vec ⋆ array (t := i32) h0.watch_stk vsP.watch_stk ⋆
      array (t := i32) h0.wsort vsP.wsort ⋆
      ArrSet h0 (commitRest commitPushArrs) vsP ⋆ F hp hP ⋆ R) mP
  refine wp_while_state1 (t := i32) (α := PsSt) (fun s => s.1)
    (fun s => sz_bv.toNat - s.1.toNat) PsInv ?_ ?_
  · intro _ hPs
    sym =>
      fsteps_nogrp
      ftactic => exact hPs (0#32, hA, vsA) mA ⟨by simp, rfl, rfl, hstA, hmP0⟩
  · rintro _ ⟨kP, hP, vsP⟩ mP ⟨hkP_le, halP_eq, harP_eq, hstP, hmP⟩ hPs
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkP_lt : kP.toNat < sz_bv.toNat := by assumption
          have harP_idx : cr.toNat + kP.toNat + 3 < arK.length := by
            change cr.toNat + kP.toNat + 3 < vsA.arena.length; omega
          have hkP1_n : (kP + 1#32).toNat = kP.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have hcfgP := hstP.frame.hdr.cfg
          have hflOkP : FlushLargeOk hP vsP.watch_vec vsP.watch_stk vsP.wsort :=
            ⟨hstP.bounds.max_vars_lt, hstP.bounds.wcap_lt, hstP.bounds.cur_vars_le,
             hstP.bounds.wlen_le, hstP.arr_lens .watch_vec (by decide),
             hstP.arr_lens .watch_stk (by decide), hstP.arr_lens .wsort (by decide)⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hPush _ mP _ X ?_)
              dsimp only [pushWatchSpecWith, vals, Arg.val]
              refine ⟨hP, vsP.watch_vec, vsP.watch_stk, vsP.wsort,
                array (t := i32) h0.arena arK ⋆ ArrSet h0 (commitRest commitPushArrs) vsP ⋆ R,
                hflOkP, modeWatchesInv_layout hstP.witness.watches,
                fun h => by simp at h,
                fun _ => ⟨by simpa [hsz_mask] using fwd_bv32_ne_sent_of_lt hsz_lt31,
                  fwd_bv32_ne_sent_of_lt hcr32_lt31⟩,
                commit_push_call_mem hcfgP (har0_eq ▸ hmP),
                fun ok wlen' wusable' wvec' wstk' wsort' mP1 hpost hmP1 => ?_⟩
              let hP1 := (hP.set_wlen wlen').set_wusable wusable'
              let vsP1 := { vsP with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
              have hstP1 := commit_after_push (wusable' := wusable') hstP hdm0 hsz3 hsz_lt31
                (by omega) (by rw [hcr32_n, harP_eq, halP_eq]; exact href_al) hpost
              have hmP1_u := commit_push_post_mem hcfgP hmP1
              dsimp only at hmP1_u
              rw [← har0_eq] at hmP1_u; clear hmP1 hmP
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hPs (kP + 1#32, hP1, vsP1) mP1 (by dsimp only; rw [hkP1_n]; omega)
                      ⟨by rw [hkP1_n]; omega, halP_eq, harP_eq, hstP1, hmP1_u⟩
                · ftactic =>
                    have hcr_lt_ar : cr.toNat < arK.length := by
                      change cr.toNat < vsA.arena.length; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i arG harG _ _ _ _ mG2 hmG2
                        let ag := hP.arena_garbage + 3#64 + sz_bv.setWidth 64
                        have hstG := commit_after_push_oom (cr := cr.toNat) (ag := ag) hstP1
                          (by change cr.toNat ∈ arenaClauseRefs vsP.arena hP.arena_len.toNat
                              rw [harP_eq, halP_eq]; exact href_al) (harP_eq ▸ hcr_lt_ar)
                        have hFeq : F hp hP1 = F hp ((hP1.set_arena_garbage ag).set_oom 1#64) :=
                          hF hp _ _ rfl
                        refine hRet 2#64 _ _ mG2 hstG (Or.inr (Or.inl rfl))
                          (fun h => by cases h) ?_
                        refine commit_uncarve_push hstG.frame.hdr.cfg ?_
                        rw [← hFeq, ← har0_eq]
                        have harG' : arG = vsP.arena.set cr.toNat
                            (vsP.arena[cr.toNat]'(harP_eq ▸ hcr_lt_ar) ||| 0x00080000#32) := by
                          simpa only [harP_eq] using harG
                        rw [← harG']; dsimp only [ag, vsP1, hP1]; framecalc
      · ftactic =>
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mN hmN
              have hstN := commit_after_num_irred hstP (hP.num_irred + 1#64)
              have hFeq : F hp hP = F hp (hP.set_num_irred (hP.num_irred + 1#64)) := hF hp _ _ rfl
              refine hStep (hP.set_num_irred (hP.num_irred + 1#64)) vsP mN hstN ?_
              refine commit_uncarve_push hstN.frame.hdr.cfg ?_
              rw [← hFeq, harP_eq, ← har0_eq]; simpa only [sep_assoc] using hmN

/-! ## 4. Main WP Soundness Proofs -/

/-- Framed FrameCalc WP soundness proof for `kissat_bve_commit_resolvents`. -/
public theorem kissat_bve_commit_resolvents_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F)) :
    ∀ a m Q X, bveCommitResolventsSpecWith F a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hsc0, hlen0, hw0, hnd0, hl0, hdm0, hle0, hre0, hbuf0, hm0, hQ⟩
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hb0.arena_cap_lt
  have hwc0 : h0.wcap.toNat < 2 * dimacsBound := hb0.wcap_lt
  have hsc0' : h0.scratch_cap.toNat < dimacsBound := hsc0
  unfold dimacsBound at hmx0 hac0 hwc0 hsc0'
  have hscr0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hst0 : CommitStateOk F0 F_cur h0 vs0 h0 vs0 :=
    ⟨BveCommitFrame.refl hl0, hb0, hlen0, hw0, hnd0, fun _ h => h, rfl⟩
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun (p, hL, vsL) mL =>
    p.toNat ≤ r_end.toNat ∧
    ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat p.toNat ∧
    CommitStateOk F0 F_cur h0 vs0 hL vsL ∧ CommitMem F hp hL vsL R mL
  have hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL :=
    fun r hL vsL mL hst hr huns hm =>
      hQ r hL vsL mL hst.frame hst.bounds hst.arr_lens hst.witness hst.nodup hst.refs_mono
        hr huns hm
  unfold Func.wp kissat_bve_commit_resolvents_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64) (α := St) (fun s => s.1)
        (fun s => r_end.toNat - s.1.toNat) Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic => exact hLoop (r_off, h0, vs0) m ⟨hle0, hbuf0, hst0, hm0⟩
      · rintro _ ⟨p, hL, vsL⟩ mL ⟨hp_le, hbuf, hst, hmL⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        have hcfgL : h0.CfgEq hL := hst.frame.hdr.cfg
        have hcvL : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
        have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
        have hacL : hL.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hcfgL
        have hacL_n : hL.arena_cap.toNat = h0.arena_cap.toNat := congrArg BitVec.toNat hacL
        have hflL_len : vsL.flags.length = h0.max_vars.toNat := by
          rw [← hmvL]; exact hst.arr_lens .flags (by decide)
        have harL_len : vsL.arena.length = h0.arena_cap.toNat := by
          rw [← hacL]; exact hst.arr_lens .arena (by decide)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hp_lt : p.toNat < r_end.toNat := by assumption
              generalize hp_eq : p.toNat = pn at hbuf
              cases hbuf with
              | nil => omega
              | @cons _ sz hsz_le hsz_get hlits_lt hnd_lits hent_lits hbuf_next =>
                subst hp_eq
                have hp_scr : p.toNat < vs0.scratch_buf.length := by omega
                have hscr_L : vsL.scratch_buf = vs0.scratch_buf := hst.scr_eq
                have hmScr := commit_carve_scr hcfgL hmL
                rw [hscr_L] at hmScr; clear hmL
                have hsz_eq : (vs0.scratch_buf[p.toNat]).toNat = sz := by
                  rw [List.getElem?_eq_getElem hp_scr, Option.getD_some] at hsz_get; exact hsz_get
                have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp; omega
                have hp_next_n : (p + 1#64 + (vs0.scratch_buf[p.toNat]).setWidth 64).toNat =
                    p.toNat + 1 + sz := by
                  rw [BitVec.toNat_add, hp1_n, Dense.bv32_setWidth64_toNat, hsz_eq]
                  exact Nat.mod_eq_of_lt (by omega)
                let StepInv : FullHdr × ArrVals → Mem 64 → Prop := fun (hS, vsS) mS =>
                  CommitStateOk F0 F_cur h0 vs0 hS vsS ∧ CommitMem F hp hS vsS R mS
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m1 hm1
                      have hsz0 : sz = 0 := by
                        have h0v : vs0.scratch_buf[p.toNat] = 0#32 := by assumption
                        rw [← hsz_eq, h0v]; rfl
                      subst hsz0
                      have hFeq : F hp hL = F hp (hL.set_inconsistent 1#64) := hF hp _ _ rfl
                      obtain ⟨hst1, huns0⟩ := commit_after_empty hst (by simpa using hent_lits)
                      refine hRet 20#64 (hL.set_inconsistent 1#64) vsL m1 hst1
                        (Or.inr (Or.inr rfl)) (fun _ => huns0) ?_
                      refine commit_uncarve_scr hst1.frame.hdr.cfg ?_
                      rw [hst1.scr_eq, ← hFeq]; simpa only [sep_assoc] using hm1
                  · ftactic =>
                      refine wp_join_state0 (α := FullHdr × ArrVals) StepInv ?_ ?_
                      · rintro _ ⟨hS, vsS⟩ mS ⟨hstS, hmS⟩
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hLoop (p + 1#64 + (vs0.scratch_buf[p.toNat]).setWidth 64,
                              hS, vsS) mS (by dsimp only; rw [hp_next_n]; omega)
                              ⟨by rw [hp_next_n]; omega, hp_next_n ▸ hbuf_next, hstS, hmS⟩
                      · intro _ hStep
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsz1 : sz = 1 := by
                                have h1v : vs0.scratch_buf[p.toNat] = 1#32 := by assumption
                                rw [← hsz_eq, h1v]; rfl
                              have hp1_scr : p.toNat + 1 < vs0.scratch_buf.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hlit_lt : (vs0.scratch_buf[p.toNat + 1]).toNat <
                                      2 * hL.cur_vars.toNat := by
                                    have h0l := hlits_lt 0 (by omega)
                                    rw [List.getElem?_eq_getElem hp1_scr, Option.getD_some] at h0l
                                    rw [hcvL]; simpa using h0l
                                  have hlit_ent : (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause [(vs0.scratch_buf[p.toNat + 1]).toNat]) := by
                                    rw [hsz1] at hent_lits
                                    simpa [List.range_succ, List.getElem?_eq_getElem hp1_scr] using
                                      hent_lits
                                  have hmBack := commit_uncarve_scr hcfgL (hscr_L ▸ hmScr)
                                  have hokU : AssignUnitOk F0 F_cur hL vsL :=
                                    ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le,
                                     hst.bounds.trail_end_le, hst.bounds.propagated_le, by omega,
                                     fun a ha => hst.arr_lens a (elim_assignUnitArrs_sub_commit ha),
                                     coreWitnessInv_to_clauseTrailOk hst.witness⟩
                                  refine wp_call_of_spec _ _ (hUnit _ mL _ X ?_)
                                  dsimp only [assignUnitSpecWith, vals, Arg.val]
                                  refine ⟨F0, F_cur, hL, vsL,
                                    ArrSet hL (commitRest assignUnitArrs) vsL ⋆ R, hokU,
                                    fun _ => hlit_ent,
                                    commit_carve_sub elim_assignUnitArrs_sub_commit
                                      assignUnitArrs_nodup_c hmBack,
                                    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
                                      vs1 m1 hpost hm1 => ?_⟩
                                  let h1 := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta'
                                    ba' hl' qsi' qss'
                                  have hst1 := commit_after_assignUnit hst hpost
                                  have hm1' := commit_uncarve_sub elim_assignUnitArrs_sub_commit
                                    assignUnitArrs_nodup_c (rfl : hL.CfgEq h1) hpost.unowned_eq hm1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hStep (h1, vs1) m1 ⟨hst1, hm1'⟩
                                    · ftactic =>
                                        exact hRet 20#64 h1 vs1 m1 hst1 (Or.inr (Or.inr rfl))
                                          (fun _ => (hpost.on_false_lt hlit_lt
                                            (by cases ok <;> simp_all)).1) hm1'
                          · ftactic =>
                              refine wp_join_state0 (α := FullHdr × ArrVals) StepInv ?_ ?_
                              · rintro _ st m' hinv
                                rw [Blocks.get_here]; dsimp only; rw [wp_jump]
                                exact hStep st m' hinv
                              · intro _ hStep2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hsz2 : sz = 2 := by
                                        have h2v : vs0.scratch_buf[p.toNat] = 2#32 := by assumption
                                        rw [← hsz_eq, h2v]; rfl
                                      have hp1_scr : p.toNat + 1 < vs0.scratch_buf.length := by
                                        omega
                                      have hp2_scr : p.toNat + 2 < vs0.scratch_buf.length := by
                                        omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have hbin_ent : (cnfOfClauses F_cur).EntailsClause
                                              (cnfClause [(vs0.scratch_buf[p.toNat + 1]).toNat,
                                                (vs0.scratch_buf[p.toNat + 2]).toNat]) := by
                                            rw [hsz2] at hent_lits
                                            simpa [List.range_succ,
                                              List.getElem?_eq_getElem hp1_scr,
                                              List.getElem?_eq_getElem hp2_scr] using hent_lits
                                          have hmBack := commit_uncarve_scr hcfgL (hscr_L ▸ hmScr)
                                          have hokB : AddBinOk F0 F_cur hL vsL :=
                                            ⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt,
                                             hst.bounds.cur_vars_le, hst.bounds.wlen_le,
                                             hst.bounds.trail_end_le, hst.bounds.propagated_le,
                                             hst.frame.cur_level_zero,
                                             fun a ha => hst.arr_lens a
                                               (elim_addBinArrs_sub_commit ha),
                                             coreWitnessInv_to_clauseTrailOk hst.witness,
                                             modeWatchesInv_layout hst.witness.watches⟩
                                          refine wp_call_of_spec _ _ (hBin _ mL _ X ?_)
                                          dsimp only [addBinTopSpecWith, vals, Arg.val]
                                          refine ⟨F0, F_cur, hL, vsL,
                                            ArrSet hL (commitRest addBinArrs) vsL ⋆ R, hokB,
                                            ⟨F_cur, hL.arena_len.toNat, vsL.arena,
                                              hst.witness.watches⟩,
                                            fun _ _ => hbin_ent,
                                            commit_carve_sub elim_addBinArrs_sub_commit
                                              addBinArrs_nodup_c hmBack,
                                            fun br te' unass' unfl' wlen' wu' nb' oom' inc'
                                              vs1 m1 hpost hm1 => ?_⟩
                                          let h1 := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom'
                                            inc'
                                          have hst1 := commit_after_addBin hst hpost
                                          have hm1' := commit_uncarve_sub elim_addBinArrs_sub_commit
                                            addBinArrs_nodup_c (rfl : hL.CfgEq h1)
                                            hpost.unowned_eq hm1
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hRet 20#64 h1 vs1 m1 hst1
                                                  (Or.inr (Or.inr rfl))
                                                  (fun _ => (hpost.on_20 (by assumption)).1) hm1'
                                            · ftactic =>
                                                exact hRet 2#64 h1 vs1 m1 hst1
                                                  (Or.inr (Or.inl rfl)) (fun h => by cases h) hm1'
                                            · ftactic =>
                                                have hmFl1 := commit_carve_fl hst1.frame.hdr.cfg
                                                  hm1'
                                                have hmv1 : h1.max_vars = h0.max_vars :=
                                                  congrArg FullHdrCfg.max_vars hst1.frame.hdr.cfg
                                                have hfl1_len : vs1.flags.length =
                                                    h0.max_vars.toNat :=
                                                  hmv1 ▸ hst1.arr_lens .flags (by decide)
                                                refine commit_flag_upd_wp Γ Q X h0.flags h0.cur_vars
                                                  vs0.scratch_buf[p.toNat + 1]
                                                  (vs0.scratch_buf[p.toNat + 1] >>> 1#32) vs1.flags
                                                  _ _ m1 (by rw [hfl1_len]; exact hb0.cur_vars_le)
                                                  hmFl1 fun fl2 m2 hfl2 hm2 => ?_
                                                refine commit_flag_upd_wp Γ Q X h0.flags h0.cur_vars
                                                  vs0.scratch_buf[p.toNat + 2]
                                                  (vs0.scratch_buf[p.toNat + 2] >>> 1#32) fl2
                                                  _ _ m2 (by rw [hfl2, hfl1_len]
                                                             exact hb0.cur_vars_le)
                                                  hm2 fun fl3 m3 hfl3 hm3 => ?_
                                                exact hStep2 (h1, { vs1 with flags := fl3 }) m3
                                                  ⟨commit_after_flags hst1
                                                    (by rw [hfl3, hfl2, hfl1_len, hmv1]),
                                                   commit_uncarve_fl hst1.frame.hdr.cfg hm3⟩
                                  · ftactic =>
                                      have hsz_ge3 : 3 ≤ sz := by
                                        have h0n : ¬vs0.scratch_buf[p.toNat] = 0#32 := by assumption
                                        have h1n : ¬vs0.scratch_buf[p.toNat] = 1#32 := by assumption
                                        have h2n : ¬vs0.scratch_buf[p.toNat] = 2#32 := by assumption
                                        have hne0 : sz ≠ 0 := fun h => h0n (by
                                          apply BitVec.eq_of_toNat_eq; rw [hsz_eq, h]; rfl)
                                        have hne1 : sz ≠ 1 := fun h => h1n (by
                                          apply BitVec.eq_of_toNat_eq; rw [hsz_eq, h]; rfl)
                                        have hne2 : sz ≠ 2 := fun h => h2n (by
                                          apply BitVec.eq_of_toNat_eq; rw [hsz_eq, h]; rfl)
                                        omega
                                      have hmBack := commit_uncarve_scr hcfgL (hscr_L ▸ hmScr)
                                      have harOk : ArenaOk hL vsL.arena :=
                                        ⟨hst.bounds.arena_len_le, hst.arr_lens .arena (by decide),
                                         by omega⟩
                                      refine wp_call_of_spec _ _ (hAlloc _ mL _ X ?_)
                                      dsimp only [allocClauseSpecWith, vals, Arg.val]
                                      refine ⟨hL, vsL.arena,
                                        ArrSet hL (commitRest commitArArrs) vsL ⋆ R,
                                        harOk, commit_carve_ar hmBack, ?_⟩
                                      split
                                      · rename_i hoom_c
                                        clear hmScr
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i mOom hmOom
                                            have hFeq : F hp hL = F hp (hL.set_oom 1#64) :=
                                              hF hp _ _ rfl
                                            have hstO := commit_after_oom hst
                                            refine hRet 2#64 (hL.set_oom 1#64) vsL mOom hstO
                                              (Or.inr (Or.inl rfl)) (fun h => by cases h) ?_
                                            have hArrEq : ArrSet hL bveCommitArrs vsL =
                                                ArrSet (hL.set_oom 1#64) bveCommitArrs vsL :=
                                              ArrSet.congr_hdr (rfl : (hL.set_oom 1#64).CfgEq hL)
                                            rw [hArrEq, hFeq] at hmOom
                                            framecalc
                                      · rename_i hcap_ok'
                                        intro mA hmA
                                        let hA := hL.set_arena_len (hL.arena_len + 3#64 +
                                          (vs0.scratch_buf[p.toNat]).setWidth 64)
                                        let arA := (((vsL.arena.set hL.arena_len.toNat
                                          (arenaHdrWord 0#32 false)).set
                                          (hL.arena_len.toNat + 1) 2#32).set
                                          (hL.arena_len.toNat + 2) vs0.scratch_buf[p.toNat])
                                        have hcfgA : h0.CfgEq hA := hcfgL
                                        have hal_ne_sent : ¬hL.arena_len = 0xFFFFFFFF#64 :=
                                          fun heq => by
                                            have h1 := congrArg BitVec.toNat heq
                                            have hff : (0xFFFFFFFF#64 : BitVec 64).toNat =
                                              0xFFFFFFFF := rfl
                                            have := hst.bounds.arena_len_le; rw [hff] at h1; omega
                                        have hcap_ok : hL.arena_len.toNat + 3 + sz ≤
                                            hL.arena_cap.toNat := by
                                          rw [hsz_eq] at hcap_ok'
                                          have := hst.bounds.arena_len_le; omega
                                        have harA_len : arA.length = h0.arena_cap.toNat := by
                                          simp only [arA, List.length_set]; exact harL_len
                                        have hmA_full := commit_uncarve_ar (rfl : hL.CfgEq hA) hmA
                                        have hmCopy0 := commit_carve_copy hcfgA hmA_full
                                        have har0_eq : hA.arena = h0.arena :=
                                          congrArg FullHdrCfg.arena hcfgA
                                        rw [hscr_L, ← har0_eq] at hmCopy0
                                        clear hmA hmA_full hmBack hmScr
                                        have hal_lt_ar : hL.arena_len.toNat < arA.length := by omega
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i mS0 arS0 harS0 _ _ _ _ hmS0
                                            dsimp only at harS0
                                            have hrestA : ArrSet h0 (commitRest commitCopyArrs)
                                                { vsL with arena := arA } =
                                                ArrSet h0 (commitRest commitCopyArrs) vsL :=
                                              ArrSet.congr_vals fun a ha => by
                                                simp only [commitRest, List.mem_filter,
                                                  decide_eq_true_eq] at ha
                                                cases a <;>
                                                  first | rfl | exact absurd (by decide) ha.2
                                            change (Eq (hA.At hp) ⋆ (array (t := i32) hA.arena arS0
                                              ⋆ (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                                                (array (t := i32) h0.flags vsL.flags ⋆
                                                  (ArrSet h0 (commitRest commitCopyArrs)
                                                    { vsL with arena := arA } ⋆
                                                    (F hp hA ⋆ R)))))) mS0 at hmS0
                                            rw [hrestA] at hmS0
                                            have harS0_len : arS0.length = h0.arena_cap.toNat := by
                                              rw [harS0, List.length_set]; exact harA_len
                                            have harA_0 : arA[hL.arena_len.toNat] =
                                                arenaHdrWord 0#32 false := by
                                              simp only [arA]
                                              rw [List.getElem_set_ne (by omega),
                                                List.getElem_set_ne (by omega),
                                                List.getElem_set_self (by
                                                  rw [List.length_set, harL_len]; omega)]
                                            have hmCpIn : (array (t := i32) hA.arena arS0 ⋆
                                                array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                                                array (t := i32) h0.flags vsL.flags ⋆
                                                (Eq (hA.At hp) ⋆
                                                  ArrSet h0 (commitRest commitCopyArrs) vsL ⋆
                                                  F hp hA ⋆ R)) mS0 := by framecalc
                                            refine commit_copy_loop_wp Γ Q X hA.arena h0.scratch_buf
                                              h0.flags h0.cur_vars (p + 1#64) hL.arena_len
                                              vs0.scratch_buf[p.toNat] arS0 vs0.scratch_buf
                                              vsL.flags _ _ mS0
                                              (by rw [hflL_len]; exact hb0.cur_vars_le)
                                              (by rw [hp1_n, hsz_eq]; omega)
                                              (by unfold dimacsBound; omega)
                                              (by rw [harS0_len, hsz_eq]; omega)
                                              (by unfold dimacsBound; omega) hmCpIn
                                              fun arK flK mK harK_len hflK_len hhold hlits hmK => ?_
                                            have hhold' : ∀ i < hL.arena_len.toNat,
                                                arK[i]? = vsL.arena[i]? := fun i hi => by
                                              rw [hhold i (by omega), harS0,
                                                List.getElem?_set_ne (by omega),
                                                List.getElem?_set_ne (by omega),
                                                List.getElem?_set_ne (by omega),
                                                List.getElem?_set_ne (by omega)]
                                            have hhdrK : arK[hL.arena_len.toNat]? =
                                                some (arenaHdrWord 0#32 false ||| 0x01000000#32) :=
                                              by
                                                rw [hhold hL.arena_len.toNat (by omega), harS0,
                                                  List.getElem?_set_self (by
                                                    rw [List.length_set, List.length_set,
                                                      List.length_set, harL_len]; omega)]
                                                exact congrArg (fun x => some (x ||| 0x01000000#32))
                                                  harA_0
                                            have hsrchK : arK[hL.arena_len.toNat + 1]? =
                                                some 2#32 := by
                                              rw [hhold (hL.arena_len.toNat + 1) (by omega),
                                                harS0, List.getElem?_set_ne (by omega),
                                                List.getElem?_set_ne (by omega),
                                                List.getElem?_set_self (by
                                                  rw [List.length_set, harL_len]; omega)]
                                            have hszK : arK[hL.arena_len.toNat + 2]? =
                                                some vs0.scratch_buf[p.toNat] := by
                                              rw [hhold (hL.arena_len.toNat + 2) (by omega), harS0,
                                                List.getElem?_set_ne (by omega),
                                                List.getElem?_set_self (by
                                                  rw [List.length_set, List.length_set, harL_len]
                                                  omega)]
                                            obtain ⟨hstA, href_al⟩ := commit_after_copy hst hdm0
                                              hsz_eq hsz_ge3 hcap_ok (by omega) hlits_lt hnd_lits
                                              hent_lits (by rw [harK_len, harS0_len, hacL])
                                              (by rw [hflK_len, hflL_len, hmvL]) hhold' hhdrK
                                              hsrchK hszK
                                              (fun i hi => by
                                                rw [hlits i (by rw [hsz_eq]; exact hi), hp1_n])
                                            let vsA := { vsL with arena := arK, flags := flK }
                                            have hmA_c : CommitMem F hp hA vsA R mK := by
                                              refine commit_uncarve_copy hcfgA ?_
                                              rw [hscr_L, ← har0_eq]; framecalc
                                            exact commit_push_loop_wp Γ Q X F hF hPush F0 F_cur hp
                                              hL.arena_len vs0.scratch_buf[p.toNat] h0 hA vs0 vsA R
                                              _ mK hdm0 (by omega) (by omega)
                                              (by change hL.arena_len.toNat + 3 +
                                                    (vs0.scratch_buf[p.toNat]).toNat ≤ arK.length
                                                  rw [harK_len, harS0_len, hsz_eq]; omega)
                                              (by have := hst.bounds.arena_len_le; omega)
                                              href_al hstA hmA_c hRet
                                              (fun h' vs' m' hst' hm' => hStep2 (h', vs') m'
                                                ⟨hst', hm'⟩)
          · ftactic =>
              exact hRet 1#64 hL vsL mL hst (Or.inl rfl) (fun h => by cases h) hmL

/-- Canonical `Spec.Eliminate` WP soundness proof for `kissat_bve_commit_resolvents`. -/
public theorem kissat_bve_commit_resolvents_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" allocClauseSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, bveCommitResolventsSpec a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hsc, hlen, hw, hnd, hl0, hdm, hle, hre, hbuf, hm, hQ⟩
  exact kissat_bve_commit_resolvents_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (assignUnitSpecWith_emp_of_spec hUnit)
    (addBinTopSpecWith_emp_of_spec hBin)
    (allocClauseSpecWith_emp_of_spec hAlloc) hPush
    (hp, r_off, r_end, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hsc, hlen, hw, hnd, hl0, hdm, hle, hre, hbuf,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hlen' hw' hnd' hmono hrdom huns hm' =>
        hQ r h' vs' m' hfr hb' hlen' hw' hnd' hmono hrdom huns
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
