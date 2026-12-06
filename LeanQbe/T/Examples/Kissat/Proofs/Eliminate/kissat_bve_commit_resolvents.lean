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
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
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
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?

private abbrev CommitMem (F : ElimExtraFrame) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ F hp h ⋆ R) m

private def commitScrArrs : List ArrayFieldTag := [.scratch_buf]
private def commitFltArrs : List ArrayFieldTag := [.scratch_buf, .tmp_lits, .values]
private def commitTmpArrs : List ArrayFieldTag := [.tmp_lits]
private def commitTmpScrArrs : List ArrayFieldTag := [.tmp_lits, .scratch_buf]
private def commitArArrs : List ArrayFieldTag := [.arena]
private def commitArTmpArrs : List ArrayFieldTag := [.arena, .tmp_lits]
private def commitArScrArrs : List ArrayFieldTag := [.arena, .scratch_buf]
private def commitMarkArrs : List ArrayFieldTag := [.flags, .glue_used]
private def commitUpdArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]
private def commitPushArrs : List ArrayFieldTag := [.arena, .watch_vec, .watch_stk, .wsort]

private abbrev commitRest (sub : List ArrayFieldTag) : List ArrayFieldTag :=
  bveCommitArrs.filter (· ∉ sub)

private theorem assignUnitArrs_nodup_c : assignUnitArrs.Nodup := by decide
private theorem addBinArrs_nodup_c : addBinArrs.Nodup := by decide
private theorem commitScrArrs_sub : commitScrArrs ⊆ bveCommitArrs := by decide
private theorem commitScrArrs_nodup : commitScrArrs.Nodup := by decide
private theorem commitFltArrs_sub : commitFltArrs ⊆ bveCommitArrs := by decide
private theorem commitFltArrs_nodup : commitFltArrs.Nodup := by decide
private theorem commitTmpArrs_sub : commitTmpArrs ⊆ bveCommitArrs := by decide
private theorem commitTmpArrs_nodup : commitTmpArrs.Nodup := by decide
private theorem commitTmpScrArrs_sub : commitTmpScrArrs ⊆ bveCommitArrs := by decide
private theorem commitTmpScrArrs_nodup : commitTmpScrArrs.Nodup := by decide
private theorem commitArArrs_sub : commitArArrs ⊆ bveCommitArrs := by decide
private theorem commitArArrs_nodup : commitArArrs.Nodup := by decide
private theorem commitArTmpArrs_sub : commitArTmpArrs ⊆ bveCommitArrs := by decide
private theorem commitArTmpArrs_nodup : commitArTmpArrs.Nodup := by decide
private theorem commitArScrArrs_sub : commitArScrArrs ⊆ bveCommitArrs := by decide
private theorem commitArScrArrs_nodup : commitArScrArrs.Nodup := by decide
private theorem commitMarkArrs_sub : commitMarkArrs ⊆ bveCommitArrs := by decide
private theorem commitMarkArrs_nodup : commitMarkArrs.Nodup := by decide
private theorem commitUpdArrs_sub : commitUpdArrs ⊆ bveCommitArrs := by decide
private theorem commitUpdArrs_nodup : commitUpdArrs.Nodup := by decide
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

private theorem commit_carve_flt {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ array (t := i8) h0.values vs.values ⋆
      ArrSet h0 (commitRest commitFltArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitFltArrs commitFltArrs_sub bveCommitArrs_nodup
    commitFltArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.scratch_buf, .tmp_lits, .values] vs ⋆
    ArrSet h0 (commitRest commitFltArrs) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_flt {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h0.tmp_lits tmp' ⋆ array (t := i8) h0.values vs.values ⋆
      ArrSet h0 (commitRest commitFltArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h { vs with tmp_lits := tmp' } R m := by
  let vs' := { vs with tmp_lits := tmp' }
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitFltArrs commitFltArrs_sub bveCommitArrs_nodup
    commitFltArrs_nodup]
  have hrest : ArrSet h0 (commitRest commitFltArrs) vs' =
      ArrSet h0 (commitRest commitFltArrs) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      cases a <;> first | rfl | exact absurd (by decide) ha.2
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.scratch_buf, .tmp_lits, .values] vs' ⋆
    ArrSet h0 (commitRest commitFltArrs) vs') ⋆ F hp h ⋆ R) m
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_carve_tmp {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      ArrSet h0 (commitRest commitTmpArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitTmpArrs commitTmpArrs_sub bveCommitArrs_nodup
    commitTmpArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.tmp_lits] vs ⋆ ArrSet h0 (commitRest commitTmpArrs) vs) ⋆
    F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_tmp {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      ArrSet h0 (commitRest commitTmpArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h vs R m := by
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitTmpArrs commitTmpArrs_sub bveCommitArrs_nodup
    commitTmpArrs_nodup]
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.tmp_lits] vs ⋆ ArrSet h0 (commitRest commitTmpArrs) vs) ⋆
    F hp h ⋆ R) m
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]; framecalc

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
      cases a <;> first | rfl | exact absurd (by decide) ha.2
  change (Eq (h'.At hp) ⋆ (ArrSet h [.arena] vs' ⋆ ArrSet h (commitRest commitArArrs) vs') ⋆
    F hp h' ⋆ R) m'
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_carve_ar_tmp {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      ArrSet h0 (commitRest commitArTmpArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitArTmpArrs commitArTmpArrs_sub
    bveCommitArrs_nodup commitArTmpArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .tmp_lits] vs ⋆
    ArrSet h0 (commitRest commitArTmpArrs) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

private theorem commit_uncarve_ar_tmp {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      ArrSet h0 (commitRest commitArTmpArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h { vs with arena := ar' } R m := by
  let vs' := { vs with arena := ar' }
  unfold CommitMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitArTmpArrs commitArTmpArrs_sub
    bveCommitArrs_nodup commitArTmpArrs_nodup]
  have hrest : ArrSet h0 (commitRest commitArTmpArrs) vs' =
      ArrSet h0 (commitRest commitArTmpArrs) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [commitRest, List.mem_filter, decide_eq_true_eq] at ha
      cases a <;> first | rfl | exact absurd (by decide) ha.2
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .tmp_lits] vs' ⋆
    ArrSet h0 (commitRest commitArTmpArrs) vs') ⋆ F hp h ⋆ R) m
  rw [hrest]; simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_uncarve_ar_eq {F : ElimExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {vs vs' : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcfg : h.CfgEq h') (hupd : vs' = { vs with arena := ar' })
    (hm' : (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ F hp h' ⋆
      (ArrSet h (commitRest commitArArrs) vs ⋆ R)) m') :
    CommitMem F hp h' vs' R m' := by
  subst hupd; exact commit_uncarve_ar hcfg hm'

private theorem commit_uncarve_ar_tmp_eq {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs vs' : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hupd : vs' = { vs with arena := ar' })
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      ArrSet h0 (commitRest commitArTmpArrs) vs ⋆ F hp h ⋆ R) m) :
    CommitMem F hp h vs' R m := by
  subst hupd; exact commit_uncarve_ar_tmp hcfg hm

private def CopyRestEq (vs vsL : ArrVals) (tmpF : List (BitVec 32)) : Prop :=
  vs.tmp_lits = tmpF ∧
  vs = { vsL with
    tmp_lits := tmpF, arena := vs.arena, flags := vs.flags, glue_used := vs.glue_used }

private theorem copyRestEq_init {vsF vsS0 vsL : ArrVals} {tmpF arS0 : List (BitVec 32)}
    (hF : vsF = { vsL with tmp_lits := tmpF }) (hS : vsS0 = { vsF with arena := arS0 }) :
    CopyRestEq vsS0 vsL tmpF := by
  subst hS; subst hF
  refine ⟨rfl, ?_⟩
  cases vsL; rfl

private theorem copyRestEq_setAr {vs vs' vsL : ArrVals} {tmpF ar' : List (BitVec 32)}
    (h : CopyRestEq vs vsL tmpF) (hupd : vs' = { vs with arena := ar' }) :
    CopyRestEq vs' vsL tmpF := by
  rcases h with ⟨_, hrec⟩; rw [hrec] at hupd; subst hupd
  refine ⟨?_, ?_⟩ <;> · cases vsL; simp

private theorem copyRestEq_setFlGu {vs vs' vsL : ArrVals} {tmpF fl' gu' : List (BitVec 32)}
    (h : CopyRestEq vs vsL tmpF) (hupd : vs' = { vs with flags := fl', glue_used := gu' }) :
    CopyRestEq vs' vsL tmpF := by
  rcases h with ⟨_, hrec⟩; rw [hrec] at hupd; subst hupd
  refine ⟨?_, ?_⟩ <;> · cases vsL; simp

private theorem copyRestEq_congr {vsK vsL : ArrVals} {tmpF : List (BitVec 32)}
    (h : CopyRestEq vsK vsL tmpF) :
    { { vsL with tmp_lits := tmpF } with
      arena := vsK.arena, flags := vsK.flags, glue_used := vsK.glue_used } = vsK := by
  rcases h with ⟨_, hrec⟩; rw [hrec]

private theorem commit_carve_ar_scr {F : ElimExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      array (t := i32) h0.scratch_buf vs.scratch_buf ⋆
      ArrSet h0 (commitRest commitArScrArrs) vs ⋆ F hp h ⋆ R) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve commitArScrArrs commitArScrArrs_sub
    bveCommitArrs_nodup commitArScrArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .scratch_buf] vs ⋆
    ArrSet h0 (commitRest commitArScrArrs) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm; framecalc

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
      cases a <;> first | rfl | exact absurd (by decide) ha.2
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
      cases a <;> first | rfl | exact absurd (by decide) ha.2
  rw [h1, h2, h3] at hmP1; rw [hrest]; framecalc

/-! ## 2. Pure Filter & State Transition Helpers -/

private theorem commit_nodup_len_le :
    ∀ {xs : List Nat} {B : Nat}, xs.Nodup → (∀ x ∈ xs, x < B) → xs.length ≤ B
  | xs, 0, _, hlt => by
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (hlt x (by simp)) (by omega)
  | xs, n + 1, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hne_er : n ∉ xs.erase n := List.Nodup.not_mem_erase hnd
      have hlt' : ∀ x ∈ xs.erase n, x < n := fun x hx => by
        have hmemx := List.mem_of_mem_erase hx
        have hne : x ≠ n := fun h => hne_er (h ▸ hx)
        have := hlt x hmemx; omega
      have hlen := commit_nodup_len_le hnd' hlt'
      have her := List.length_erase_of_mem hmem
      omega
    · exact Nat.le_trans (commit_nodup_len_le hnd fun x hx => by
        have h1 := hlt x hx; have hne : x ≠ n := fun h => hmem (h ▸ hx); omega) (Nat.le_succ _)

private theorem commit_filter_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {orig : List Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hlt : ∀ l ∈ orig, l < 2 * h.cur_vars.toNat)
    (hnsat : ∀ l ∈ orig, vs.values[l]?.getD 0#8 ≠ 1#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause orig)) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (orig.filter fun l => vs.values[l]?.getD 0#8 == 0#8)) := by
  rw [CNF.entails_clause_def]; intro α hα
  have hsat := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hent α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at hsat ⊢
  obtain ⟨l, hl_mem, hl_tr⟩ := hsat
  have hl_lt := hlt l hl_mem
  rcases hw.vals_domain l hl_lt with hv0 | hv1 | hvf
  · exact ⟨l, List.mem_filter.mpr ⟨hl_mem, by simp [hv0]⟩, hl_tr⟩
  · exact absurd hv1 (hnsat l hl_mem)
  · exfalso
    have hneg_lt : l ^^^ 1 < 2 * h.cur_vars.toNat := elim_nat_xor1_lt_two_mul hl_lt
    have hneg1 : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw.vals_neg_iff l hl_lt).mp hvf
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
      have hle := hw.vals_lvl_le (l ^^^ 1) hneg_lt hneg1
      rw [hl0] at hle; simp at hle; omega
    have hent_neg := hw.vals_level0_sound (l ^^^ 1) hneg_lt hneg1 hlvl0
    have sn := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hent_neg α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
      simpa [litNeg] using evalLitVal_litNeg α l
    rw [hnl, hl_tr] at sn; simp at sn

private theorem commit_bveHeapIdx_lt {h : FullHdr}
    (hmin : 1060 ≤ h.scratch_cap.toNat) : bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx; split <;> omega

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
    hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩, huns0⟩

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
    hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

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
    hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

private theorem commit_after_tmp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {tmp' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (htmp' : tmp'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmp' } := by
  refine ⟨hst.frame, hst.bounds, ?_,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩
  intro a ha; cases a with | tmp_lits => exact htmp' | _ => exact hst.arr_lens _ ha

private theorem commit_after_mark {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {fl' gu' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hfl' : fl'.length = hL.max_vars.toNat) (hgu' : gu'.length = 64)
    (hgu23 : gu'[23]? = vsL.glue_used[23]?) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with flags := fl', glue_used := gu' } := by
  refine ⟨hst.frame, hst.bounds, ?_,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq, hgu23.trans hst.gu23⟩
  intro a ha
  cases a with
  | flags => exact hfl'
  | glue_used => exact hgu'
  | _ => exact hst.arr_lens _ ha

private theorem commit_after_heap_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {ws1' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with work_stk1 := ws1', sim_sig := ss' } := by
  refine ⟨hst.frame, hst.bounds, ?_,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩
  intro a ha
  cases a with
  | work_stk1 => exact hws1'
  | sim_sig => exact hss'
  | _ => exact hst.arr_lens _ ha

private theorem commit_after_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AssignUnitPost F0 F_cur hL
      (assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vsL vs' lit ok) :
    let h' := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have hfrStep : BveCommitFrame hL h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hpost.cur_level_zero, Nat.le_refl _⟩
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hwv' : vs'.watch_vec = vsL.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws' : vs'.watch_stk = vsL.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hgu' : vs'.glue_used = vsL.glue_used := hpost.unowned_eq .glue_used (by decide)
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
    fun cr hcr => har' ▸ hst.refs_mono cr hcr, hscr'.trans hst.scr_eq, hgu' ▸ hst.gu23⟩

private theorem commit_after_addBin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL vs' : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AddBinPost F0 F_cur hL
      (addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vsL vs' r) :
    let h' := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have hfrStep : BveCommitFrame hL h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _⟩
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hgu' : vs'.glue_used[23]? = vsL.glue_used[23]? := hpost.glue_used_23_eq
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
    fun cr hcr => har' ▸ hst.refs_mono cr hcr, hscr'.trans hst.scr_eq,
    by rw [hgu']; exact hst.gu23⟩

private theorem commit_after_copy {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {arK flK guK tmp : List (BitVec 32)}
    {nsz : Nat} {nsz_bv : BitVec 32}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hdm : h0.dense_mode ≠ 0#64) (hsz_eq : nsz_bv.toNat = nsz) (hge3 : 3 ≤ nsz)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz ≤ hL.arena_cap.toNat)
    (htmp_le : nsz ≤ tmp.length)
    (hlits_lt : ∀ k < nsz, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range nsz).map fun k => (tmp[k]?.getD 0#32).toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz).map fun k => (tmp[k]?.getD 0#32).toNat)))
    (harK_len : arK.length = hL.arena_cap.toNat)
    (hflK_len : flK.length = hL.max_vars.toNat)
    (hguK_len : guK.length = 64)
    (hgu23 : guK[23]? = vsL.glue_used[23]?)
    (hhold : ∀ i < hL.arena_len.toNat, arK[i]? = vsL.arena[i]?)
    (hhdr : arK[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (hsrch_slot : arK[hL.arena_len.toNat + 1]? = some 2#32)
    (hsz_slot : arK[hL.arena_len.toNat + 2]? = some nsz_bv)
    (hlits_eq : ∀ i < nsz, arK[hL.arena_len.toNat + 3 + i]? = tmp[i]?) :
    let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz_bv.setWidth 64)
    let vsA := { vsL with arena := arK, flags := flK, glue_used := guK }
    CommitStateOk F0 F_cur h0 vs0 hA vsA ∧
    hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat := by
  intro hA vsA
  have hac := hst.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_eq : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
  have halA_n : hA.arena_len.toNat = hL.arena_len.toNat + 3 + nsz := by
    change (hL.arena_len + 3#64 + nsz_bv.setWidth 64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat, hsz_eq]
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    rw [h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbits := elim_arenaHdrWord_bits 0#32 false
  have hnoshrk : (arK[hL.arena_len.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hbits.1
  have hnogarb : (arK[hL.arena_len.toNat]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hbits.2
  have hsz_get : (arK[hL.arena_len.toNat + 2]?.getD 0#32).toNat = nsz := by
    rw [hsz_slot, Option.getD_some, hsz_eq]
  have harL_len : vsL.arena.length = hL.arena_cap.toNat := hst.arr_lens .arena (by decide)
  obtain ⟨hrefs_eq, haA, hndA_fn⟩ := arenaClausesInv_append_slice
    (p := 0) (scr := tmp)
    (hcv_eq ▸ hst.witness.arena) (by omega) hge3 (by omega) (by omega)
    (by simpa using hlits_lt) (by simpa using hnd_lits) (by simpa using hent)
    hhold hnoshrk hnogarb hsz_get (by simpa using hlits_eq)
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
    | glue_used => exact hguK_len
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
    fun cr hcr => hmonoStep cr (hst.refs_mono cr hcr), hst.scr_eq, hgu23.trans hst.gu23⟩, ?_⟩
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
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', hst.nodup, hst.refs_mono, hst.scr_eq,
    hst.gu23⟩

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
    fun r hr => hrefsG ▸ hst.refs_mono r hr, hst.scr_eq, hst.gu23⟩

/-! ## 3. Compact Call Wrappers -/

private theorem commit_call_assignUnit {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {lit : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {k : Tup Val [Ty.bool] → Expr Val Cont [i64]}
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hmL : CommitMem F hp hL vsL R mL)
    (hlit_lt : lit.toNat < 2 * hL.cur_vars.toNat)
    (hlit_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hk : ∀ ok h1 vs1 m1, CommitStateOk F0 F_cur h0 vs0 h1 vs1 →
      (ok = false → F0.Unsat) → CommitMem F hp h1 vs1 R m1 → wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var lit, PUnit.unit) k) mL := by
  have hokU : AssignUnitOk F0 F_cur hL vsL :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le, hst.bounds.trail_end_le,
     hst.bounds.propagated_le, by rw [hst.frame.cur_level_zero]; simp,
     fun a ha => hst.arr_lens a (elim_assignUnitArrs_sub_commit ha),
     coreWitnessInv_to_clauseTrailOk hst.witness⟩
  refine wp_call_of_spec _ _ (hUnit _ mL _ X ?_)
  dsimp only [assignUnitSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, hL, vsL, ArrSet hL (commitRest assignUnitArrs) vsL ⋆ R, hokU,
    fun _ => hlit_ent,
    commit_carve_sub elim_assignUnitArrs_sub_commit assignUnitArrs_nodup_c hmL,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 hpost hm1 => ?_⟩
  let h1 := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  exact hk ok h1 vs1 m1 (commit_after_assignUnit hst hpost)
    (fun hf => (hpost.on_false_lt hlit_lt hf).1)
    (commit_uncarve_sub elim_assignUnitArrs_sub_commit assignUnitArrs_nodup_c
      (rfl : hL.CfgEq h1) hpost.unowned_eq hm1)

private theorem commit_call_addBin {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {l0 l1 : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hmL : CommitMem F hp hL vsL R mL)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hk : ∀ br h1 vs1 m1, CommitStateOk F0 F_cur h0 vs0 h1 vs1 →
      (br = 20#64 → F0.Unsat) → CommitMem F hp h1 vs1 R m1 → wp Γ Q X (k (br, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
      (Arg.var hp, Arg.var l0, Arg.var l1, PUnit.unit) k) mL := by
  have hokB : AddBinOk F0 F_cur hL vsL :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le, hst.bounds.wlen_le,
     hst.bounds.trail_end_le, hst.bounds.propagated_le, hst.frame.cur_level_zero,
     fun a ha => hst.arr_lens a (elim_addBinArrs_sub_commit ha),
     coreWitnessInv_to_clauseTrailOk hst.witness, modeWatchesInv_layout hst.witness.watches⟩
  refine wp_call_of_spec _ _ (hBin _ mL _ X ?_)
  dsimp only [addBinTopSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, hL, vsL, ArrSet hL (commitRest addBinArrs) vsL ⋆ R, hokB,
    ⟨F_cur, hL.arena_len.toNat, vsL.arena, hst.witness.watches⟩,
    fun _ _ => hent,
    commit_carve_sub elim_addBinArrs_sub_commit addBinArrs_nodup_c hmL,
    fun br te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs1 m1 hpost hm1 => ?_⟩
  let h1 := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  exact hk br h1 vs1 m1 (commit_after_addBin hst hpost)
    (fun h20 => (hpost.on_20 h20).1)
    (commit_uncarve_sub elim_addBinArrs_sub_commit addBinArrs_nodup_c
      (rfl : hL.CfgEq h1) hpost.unowned_eq hm1)

private theorem commit_call_heapUpd {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp hlen : BitVec 64} {v : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {k : Tup Val [] → Expr Val Cont [i64]}
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hmL : CommitMem F hp hL vsL R mL)
    (hk : ∀ vs1 m1, vs1.arena = vsL.arena →
      CommitStateOk F0 F_cur h0 vs0 hL vs1 → CommitMem F hp hL vs1 R m1 →
      wp Γ Q X (k ()) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) (bs := []) "kissat_elim_heap_update"
      (Arg.var hp, Arg.var hlen, Arg.var v, PUnit.unit) k) mL := by
  have hok : ElimHeapPushOk hL vsL.watch_vec vsL.watch_stk vsL.q_stamp vsL.work_stk1
      vsL.score vsL.sim_sig :=
    ⟨⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le, hst.bounds.wlen_le,
      hst.arr_lens .watch_vec (by decide), hst.arr_lens .watch_stk (by decide),
      hst.arr_lens .q_stamp (by decide), hst.arr_lens .score (by decide)⟩,
     ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le,
      hst.arr_lens .work_stk1 (by decide), hst.arr_lens .sim_sig (by decide)⟩⟩
  have hmC := commit_carve_sub commitUpdArrs_sub commitUpdArrs_nodup hmL
  change (Eq (hL.At hp) ⋆ ArrSet hL [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1,
    .sim_sig] vsL ⋆ F hp hL ⋆ (ArrSet hL (commitRest commitUpdArrs) vsL ⋆ R)) mL at hmC
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hmC
  refine wp_call_of_spec _ _ (hUpd _ mL _ X ?_)
  dsimp only [elimHeapUpdateSpecWith, vals, Arg.val]
  refine ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.score, vsL.sim_sig,
    ArrSet hL (commitRest commitUpdArrs) vsL ⋆ R, hok, modeWatchesInv_layout hst.witness.watches,
    by framecalc, fun ws1' ss' m1 hws1' hss' hm1 => ?_⟩
  let vs1 := { vsL with work_stk1 := ws1', sim_sig := ss' }
  refine hk vs1 m1 rfl (commit_after_heap_upd hst hws1' hss') ?_
  refine commit_uncarve_sub commitUpdArrs_sub commitUpdArrs_nodup (rfl : hL.CfgEq hL)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
  change (Eq (hL.At hp) ⋆ ArrSet hL [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1,
    .sim_sig] vs1 ⋆ F hp hL ⋆ (ArrSet hL (commitRest commitUpdArrs) vsL ⋆ R)) m1
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs1]; framecalc

private theorem commit_call_mark {Γ : Env} {F : ElimExtraFrame} {hp : BitVec 64}
    {lk : BitVec 32} {hA : FullHdr} {vsK : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mK : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hcv_lt : hA.cur_vars.toNat < 2 ^ 32)
    (hcv_le : hA.cur_vars.toNat ≤ vsK.flags.length) (hgu_len : vsK.glue_used.length = 64)
    (hmK : CommitMem F hp hA vsK R mK)
    (hk : ∀ fl' gu' vs' m', fl'.length = vsK.flags.length → gu'.length = 64 →
      gu'[23]? = vsK.glue_used[23]? →
      vs' = { vsK with flags := fl', glue_used := gu' } →
      CommitMem F hp hA vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var lk, PUnit.unit) k) mK := by
  let flK := vsK.flags
  let guK := vsK.glue_used
  have hmC := commit_carve_sub commitMarkArrs_sub commitMarkArrs_nodup hmK
  change (Eq (hA.At hp) ⋆ ArrSet hA [.flags, .glue_used] vsK ⋆ F hp hA ⋆
    (ArrSet hA (commitRest commitMarkArrs) vsK ⋆ R)) mK at hmC
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hmC
  refine wp_call_of_spec _ _ (hMark _ mK _ X ?_)
  dsimp only [markAddedLiteralSpecWith, vals, Arg.val]
  refine ⟨hA, flK, guK, ArrSet hA (commitRest commitMarkArrs) vsK ⋆ R,
    hcv_lt, hcv_le, hgu_len, by framecalc, ?_⟩
  split
  · exact hk flK guK vsK mK rfl hgu_len rfl (by cases vsK; rfl) hmK
  · intro m' hm'
    let v := lk.toNat / 2
    let fv := flK[v]?.getD 0#32
    let fbit := if (lk &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := flK.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32
      then extSet64List guK 24 (extGet64Val guK 24 + 1#64) else guK
    have hgu' : gu'.length = 64 := by
      dsimp only [gu']; split
      · simp only [extSet64List, List.length_set, guK]; exact hgu_len
      · exact hgu_len
    have hgu23' : gu'[23]? = vsK.glue_used[23]? := by
      dsimp only [gu']; split
      · unfold extSet64List
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
      · rfl
    let vs' := { vsK with flags := fl', glue_used := gu' }
    refine hk fl' gu' vs' m' List.length_set hgu' hgu23' rfl ?_
    refine commit_uncarve_sub commitMarkArrs_sub commitMarkArrs_nodup (rfl : hA.CfgEq hA)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    change (Eq (hA.At hp) ⋆ ArrSet hA [.flags, .glue_used] vs' ⋆ F hp hA ⋆
      (ArrSet hA (commitRest commitMarkArrs) vsK ⋆ R)) m'
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc, vs']; framecalc

private theorem commit_flt_facts
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {p_nat sz nsz_nat : Nat} {tmpF : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hcvL : hL.cur_vars = h0.cur_vars)
    (hcur_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (htmp_len : tmpF.length = h0.max_vars.toNat)
    (hsz_le_cv : sz ≤ h0.cur_vars.toNat)
    (hlits_lt : ∀ j < sz, (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range sz).map fun j =>
      (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat / 2).Nodup)
    (hent_lits : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range sz).map fun j =>
        (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat)))
    (hnsz_len : nsz_nat =
      (((List.range sz).map fun j =>
        (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat).filter fun l =>
          vsL.values[l]?.getD 0#8 == 0#8).length)
    (htmp_flt : ∀ j < nsz_nat, (tmpF[j]?.getD 0#32).toNat =
      (((List.range sz).map fun j =>
        (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat).filter fun l =>
          vsL.values[l]?.getD 0#8 == 0#8)[j]?.getD 0)
    (horig_nsat : ∀ l ∈ ((List.range sz).map fun j =>
      (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat), vsL.values[l]?.getD 0#8 ≠ 1#8) :
    nsz_nat ≤ sz ∧ nsz_nat ≤ tmpF.length ∧
    (∀ j < nsz_nat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat)) := by
  have hcvL_n : hL.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hcvL
  let orig := (List.range sz).map fun j => (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat
  let flt := orig.filter fun l => vsL.values[l]?.getD 0#8 == 0#8
  have hflt_sub : List.Sublist flt orig := List.filter_sublist
  have hnsz_le_sz : nsz_nat ≤ sz := by
    rw [hnsz_len]; exact Nat.le_trans hflt_sub.length_le (by simp [orig])
  have hnsz_le_tmp : nsz_nat ≤ tmpF.length := by omega
  have horig_lt : ∀ l ∈ orig, l < 2 * hL.cur_vars.toNat := by
    intro l hl
    simp only [orig, List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    rw [hcvL_n]; exact hlits_lt j hj
  have hflt_eq_range : ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat) = flt := by
    apply List.ext_getElem (by simp [hnsz_len]; rfl)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have h1 := htmp_flt j (by simp at hj1; exact hj1)
    rw [List.getElem?_eq_getElem hj2, Option.getD_some] at h1
    exact h1
  refine ⟨hnsz_le_sz, hnsz_le_tmp, ?_, ?_, ?_⟩
  · intro j hj
    have hmem : (tmpF[j]?.getD 0#32).toNat ∈ flt := by
      rw [← hflt_eq_range]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have := horig_lt _ (hflt_sub.subset hmem)
    rwa [hcvL_n] at this
  · have hmap : ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2) =
        flt.map (· / 2) := by
      rw [← hflt_eq_range, List.map_map]; rfl
    rw [hmap]
    have hnd_orig : (orig.map (· / 2)).Nodup := by
      dsimp only [orig]; rw [List.map_map]; exact hnd_lits
    exact (hflt_sub.map _).nodup hnd_orig
  · rw [hflt_eq_range]
    exact commit_filter_entails hst.witness hst.frame.cur_level_zero horig_lt horig_nsat hent_lits

/-! ## 4. Factored Sub-Proofs & Main WP Soundness Proofs -/

private abbrev commitUpLoopExpr (hp cr scr ar : BitVec 64) (hidx nsz : BitVec 32)
    (J : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p : Tup Val [i32]) =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
        (Arg.var p.fst, Arg.var nsz, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p_3 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_3.fst, ())) fun p_4 =>
              Expr.load i32 (Arg.var p_4.fst) fun ld =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p_5 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cr, Arg.imm 3, ())) fun p_6 =>
                    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p_7 =>
                      Expr.let_ (Op.mk (OpCode.add i64)
                          (Arg.var p_6.fst, Arg.var p_7.fst, ())) fun p_8 =>
                        Expr.let_ (Op.mk (OpCode.mul i64)
                            (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
                          Expr.let_ (Op.mk (OpCode.add i64)
                              (Arg.var ar, Arg.var p_9.fst, ())) fun p_10 =>
                            Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
                              Expr.let_ (Op.mk (OpCode.lshr i32)
                                  (Arg.var ld_1, Arg.imm 1, ())) fun p_11 =>
                                Expr.call (as := [i64, i64, i32]) (bs := [])
                                  "kissat_elim_heap_update"
                                  (Arg.var hp, Arg.var p_5.fst, Arg.var p_11.fst, ()) fun _ =>
                                  Expr.let_ (Op.mk (OpCode.add i32)
                                      (Arg.var p.fst, Arg.imm 1, ())) fun p_13 =>
                                    Expr.jump Js.fst (Arg.var p_13.fst, ()))
        (Expr.jump J (Arg.var p.fst, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem commit_up_loop_wp (Γ : Env) (F : ElimExtraFrame)
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL hN : FullHdr} {vs0 vsP : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mN : Mem 64} {nsz hidx : BitVec 32} {arK : List (BitVec 32)}
    {Step2 : BitVec 32 × FullHdr × ArrVals → Mem 64 → Prop} {J : Cont [i32]}
    (hStep2 : ∀ s m, Step2 s m → J (s.1, ()) m)
    (hStep2_ok : ∀ kB vsU mU, CommitStateOk F0 F_cur h0 vs0 hN vsU →
      CommitMem F hp hN vsU R mU → Step2 (kB, hN, vsU) mU)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (harK_len : arK.length = h0.arena_cap.toNat)
    (hcr_lt_ar : hL.arena_len.toNat < arK.length)
    (har0_eq : hL.arena = h0.arena)
    (harP_eq : vsP.arena = arK)
    (hstN : CommitStateOk F0 F_cur h0 vs0 hN vsP)
    (hmN_c : CommitMem F hp hN vsP R mN) :
    wp Γ Q X (commitUpLoopExpr hp hL.arena_len h0.scratch_buf hL.arena hidx nsz J) mN := by
  have _hac0 := hb0.arena_cap_lt
  unfold dimacsBound at _hac0
  let UpSt := BitVec 32 × ArrVals
  let UpInv : UpSt → Mem 64 → Prop := fun (kU, vsU) mU =>
    kU.toNat ≤ nsz.toNat ∧ vsU.arena = arK ∧
    CommitStateOk F0 F_cur h0 vs0 hN vsU ∧ CommitMem F hp hN vsU R mU
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i32) (α := UpSt) (fun s => s.1)
        (fun s => nsz.toNat - s.1.toNat) UpInv ?_ ?_
      · intro _ hUp
        sym =>
          fsteps_nogrp
          ftactic => exact hUp (0#32, vsP) mN ⟨by simp, harP_eq, hstN, hmN_c⟩
      · rintro _ ⟨kU, vsU⟩ mU ⟨hkU_le, harU, hstU, hmU⟩ hUp
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkU_lt : kU.toNat < nsz.toNat := by assumption
              have hkU1_n : (kU + 1#32).toNat = kU.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
              have harU_idx : hL.arena_len.toNat + kU.toNat + 3 < arK.length := by omega
              have hmAS := commit_carve_ar_scr hstU.frame.hdr.cfg hmU
              rw [harU, hstU.scr_eq, ← har0_eq] at hmAS
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine commit_call_heapUpd hUpd hstU hmU (fun vsU1 mU1 harU1 hstU1 hmU1 => ?_)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hUp (kU + 1#32, vsU1) mU1 (by dsimp only; rw [hkU1_n]; omega)
                        ⟨by rw [hkU1_n]; omega, harU1.trans harU, hstU1, hmU1⟩
          · ftactic =>
              exact hStep2 (kU, hN, vsU) mU (hStep2_ok kU vsU mU hstU hmU)

private abbrev commitPsLoopExpr (hp cr scr ar : BitVec 64) (hidx nsz : BitVec 32)
    (J : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p : Tup Val [i32]) =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
        (Arg.var p.fst, Arg.var nsz, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cr, Arg.imm 3, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p_3 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_2.fst, Arg.var p_3.fst, ())) fun p_4 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p_5.fst, ())) fun p_6 =>
                  Expr.load i32 (Arg.var p_6.fst) fun ld =>
                    Expr.let_ (Op.mk (OpCode.and i32)
                        (Arg.var nsz, Arg.imm 2147483647, ())) fun p_7 =>
                      Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var cr, ())) fun p_8 =>
                        Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                          "kissat_push_watch"
                          (Arg.var hp, Arg.var ld, Arg.var p_7.fst, Arg.var p_8.fst,
                            Arg.imm 2, ()) fun p_9 =>
                          Expr.jnz (Arg.var p_9.fst)
                            (Expr.let_ (Op.mk (OpCode.add i32)
                                (Arg.var p.fst, Arg.imm 1, ())) fun p_10 =>
                              Expr.jump Js.fst (Arg.var p_10.fst, ()))
                            (Expr.let_ (Op.mk (OpCode.mul i64)
                                (Arg.var cr, Arg.imm 4, ())) fun p_a =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                  (Arg.var ar, Arg.var p_a.fst, ())) fun p_b =>
                                Expr.let_ (Op.mk (OpCode.mul i64)
                                    (Arg.var cr, Arg.imm 4, ())) fun p_10 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                      (Arg.var ar, Arg.var p_10.fst, ())) fun p_11 =>
                                    Expr.load i32 (Arg.var p_11.fst) fun ld_1 =>
                                      Expr.let_ (Op.mk (OpCode.or i32)
                                          (Arg.var ld_1, Arg.imm 524288, ())) fun p_12 =>
                                        Expr.store (Arg.var p_12.fst) (Arg.var p_b.fst)
                                          (Expr.let_ (Op.mk (OpCode.add i64)
                                              (Arg.var hp, Arg.imm 472, ())) fun p_c =>
                                            Expr.load i64 (Arg.var p_c.fst) fun ld_2 =>
                                              Expr.let_ (Op.mk (OpCode.add i64)
                                                  (Arg.var ld_2, Arg.imm 3, ())) fun p_d =>
                                                Expr.let_ (Op.mk (OpCode.zext 32 64)
                                                    (Arg.var nsz, ())) fun p_13 =>
                                                  Expr.let_ (Op.mk (OpCode.add i64)
                                                      (Arg.var p_d.fst, Arg.var p_13.fst, ()))
                                                      fun p_e =>
                                                    Expr.let_ (Op.mk (OpCode.add i64)
                                                        (Arg.var hp, Arg.imm 472, ())) fun p_14 =>
                                                      Expr.store (Arg.var p_e.fst)
                                                        (Arg.var p_14.fst)
                                                        (Expr.let_ (Op.mk (OpCode.add i64)
                                                            (Arg.var hp, Arg.imm 760, ()))
                                                            fun p_f =>
                                                          Expr.store (Arg.imm (t := i64) 1)
                                                            (Arg.var p_f.fst)
                                                            (Expr.ret
                                                              (Arg.imm (t := i64) 2, ()))))))
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 488, ())) fun p_a =>
          Expr.load i64 (Arg.var p_a.fst) fun ld_1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_1, Arg.imm 1, ())) fun p_b =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 488, ())) fun p_c =>
                Expr.store (Arg.var p_b.fst) (Arg.var p_c.fst)
                  (commitUpLoopExpr hp cr scr ar hidx nsz J))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem commit_ps_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL hA : FullHdr} {vs0 vsA : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} {nsz hidx : BitVec 32} {arK : List (BitVec 32)}
    {Step2 : BitVec 32 × FullHdr × ArrVals → Mem 64 → Prop} {J : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep2 : ∀ s m, Step2 s m → J (s.1, ()) m)
    (hStep2_ok : ∀ kB hN vsU mU, CommitStateOk F0 F_cur h0 vs0 hN vsU →
      CommitMem F hp hN vsU R mU → Step2 (kB, hN, vsU) mU)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hsz_lt31 : nsz.toNat < 2 ^ 31)
    (hcr_lt31 : hL.arena_len.toNat < 2 ^ 31) (harK_len : arK.length = h0.arena_cap.toNat)
    (hcr_lt_ar : hL.arena_len.toNat < arK.length)
    (har0_eq : hA.arena = h0.arena) (harA_eq : hL.arena = hA.arena)
    (hvsA_ar : vsA.arena = arK)
    (href_al : hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat)
    (hstA : CommitStateOk F0 F_cur h0 vs0 hA vsA)
    (hmP0 : (Eq (hA.At hp) ⋆ array (t := i32) hA.arena arK ⋆
      array (t := i32) h0.watch_vec vsA.watch_vec ⋆ array (t := i32) h0.watch_stk vsA.watch_stk ⋆
      array (t := i32) h0.wsort vsA.wsort ⋆ ArrSet h0 (commitRest commitPushArrs) vsA ⋆
      F hp hA ⋆ R) mK) :
    wp Γ Q X (commitPsLoopExpr hp hL.arena_len h0.scratch_buf hL.arena hidx nsz J) mK := by
  have hcr32_n : (hL.arena_len.setWidth 32).toNat = hL.arena_len.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsz_mask := fwd_bv32_mask_7fffffff_eq hsz_lt31
  let PsSt := BitVec 32 × FullHdr × ArrVals
  let PsInv : PsSt → Mem 64 → Prop := fun (kP, hP, vsP) mP =>
    kP.toNat ≤ nsz.toNat ∧ hP.arena_len = hA.arena_len ∧ vsP.arena = arK ∧
    CommitStateOk F0 F_cur h0 vs0 hP vsP ∧
    (Eq (hP.At hp) ⋆ array (t := i32) hA.arena arK ⋆
      array (t := i32) h0.watch_vec vsP.watch_vec ⋆
      array (t := i32) h0.watch_stk vsP.watch_stk ⋆ array (t := i32) h0.wsort vsP.wsort ⋆
      ArrSet h0 (commitRest commitPushArrs) vsP ⋆ F hp hP ⋆ R) mP
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i32) (α := PsSt) (fun s => s.1)
        (fun s => nsz.toNat - s.1.toNat) PsInv ?_ ?_
      · intro _ hPs
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hPs (0#32, hA, vsA) mK ⟨by simp, rfl, hvsA_ar, hstA, hmP0⟩
      · rintro _ ⟨kP, hP, vsP⟩ mP ⟨hkP_le, halP_eq, harP_eq, hstP, hmP⟩ hPs
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkP_lt : kP.toNat < nsz.toNat := by assumption
              have harP_idx : hL.arena_len.toNat + kP.toNat + 3 < arK.length := by omega
              have hkP1_n : (kP + 1#32).toNat = kP.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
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
                    hflOkP, modeWatchesInv_layout hstP.witness.watches, fun h => by simp at h,
                    fun _ => ⟨by simpa [hsz_mask] using fwd_bv32_ne_sent_of_lt hsz_lt31,
                      fwd_bv32_ne_sent_of_lt (by omega)⟩,
                    commit_push_call_mem hcfgP (har0_eq ▸ hmP),
                    fun ok wlen' wusable' wvec' wstk' wsort' mP1 hpost hmP1 => ?_⟩
                  let hP1 := (hP.set_wlen wlen').set_wusable wusable'
                  let vsP1 := { vsP with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
                  have hstP1 := commit_after_push (wusable' := wusable') hstP hdm0 hnsz_ge3
                    hsz_lt31 (by omega) (by rw [hcr32_n, harP_eq, halP_eq]; exact href_al) hpost
                  have hmP1_u := commit_push_post_mem hcfgP hmP1
                  dsimp only [FullHdr.At] at hmP1_u
                  rw [← har0_eq] at hmP1_u
                  clear hmP1 hmP
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hPs (kP + 1#32, hP1, vsP1) mP1 (by dsimp only; rw [hkP1_n]; omega)
                          ⟨by rw [hkP1_n]; omega, halP_eq, harP_eq, hstP1, hmP1_u⟩
                    · ftactic =>
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i arG harG _ _ _ _ mG2 hmG2
                            let ag := hP.arena_garbage + 3#64 + nsz.setWidth 64
                            have hstG := commit_after_push_oom (cr := hL.arena_len.toNat) (ag := ag)
                              hstP1 (by
                                change hL.arena_len.toNat ∈ arenaClauseRefs vsP.arena
                                  hP.arena_len.toNat
                                rw [harP_eq, halP_eq]; exact href_al) (harP_eq ▸ hcr_lt_ar)
                            have hFeq : F hp hP1 =
                                F hp ((hP1.set_arena_garbage ag).set_oom 1#64) := hF hp _ _ rfl
                            refine hRet 2#64 _ _ mG2 hstG (Or.inr (Or.inl rfl))
                              (fun h => by cases h) ?_
                            refine commit_uncarve_push hstG.frame.hdr.cfg ?_
                            rw [← hFeq, ← har0_eq, ← harA_eq]
                            have harG' : arG = vsP.arena.set hL.arena_len.toNat
                                (vsP.arena[hL.arena_len.toNat]'(harP_eq ▸ hcr_lt_ar) |||
                                  0x00080000#32) := by
                              simpa only [harP_eq] using harG
                            rw [← harG']
                            dsimp only [ag, vsP1, hP1]
                            framecalc
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i mN hmN
                  let hN := hP.set_num_irred (hP.num_irred + 1#64)
                  have hstN := commit_after_num_irred hstP (hP.num_irred + 1#64)
                  have hFeq : F hp hP = F hp hN := hF hp _ _ rfl
                  have hmN_c : CommitMem F hp hN vsP R mN := by
                    refine commit_uncarve_push hstN.frame.hdr.cfg ?_
                    rw [har0_eq] at hmN
                    rw [← hFeq, harP_eq]
                    simpa only [sep_assoc] using hmN
                  clear hmN hmP
                  exact commit_up_loop_wp Γ F hUpd hStep2 (fun kB vsU mU => hStep2_ok kB hN vsU mU)
                    hb0 hhidx_lt hcap_ok harK_len hcr_lt_ar (harA_eq.trans har0_eq) harP_eq hstN
                    hmN_c

private abbrev commitCpLoopExpr (hp cr scr tmp ar cv : BitVec 64) (hidx nsz : BitVec 32)
    (J : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group (fun (Js_1 : Tup Cont [[i32]]) => Blocks.cons (fun (p_8 : Tup Val [i32]) =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
        (Arg.var p_8.fst, Arg.var nsz, ())) fun p_9 =>
      Expr.jnz (Arg.var p_9.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_8.fst, ())) fun p_10 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_10.fst, Arg.imm 4, ())) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p_11.fst, ())) fun p_12 =>
              Expr.load i32 (Arg.var p_12.fst) fun ld_2 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cr, Arg.imm 3, ())) fun p_a =>
                  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_8.fst, ())) fun p_13 =>
                    Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var p_a.fst, Arg.var p_13.fst, ())) fun p_b =>
                      Expr.let_ (Op.mk (OpCode.mul i64)
                          (Arg.var p_b.fst, Arg.imm 4, ())) fun p_c =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                            (Arg.var ar, Arg.var p_c.fst, ())) fun p_d =>
                          Expr.store (Arg.var ld_2) (Arg.var p_d.fst)
                            (Expr.let_ (Op.mk (OpCode.lshr i32)
                                (Arg.var ld_2, Arg.imm 1, ())) fun p_e =>
                              Expr.group (fun (Js : Tup Cont [[]]) =>
                                Blocks.cons (fun (_ : Tup Val []) =>
                                Expr.let_ (Op.mk (OpCode.add i32)
                                    (Arg.var p_8.fst, Arg.imm 1, ())) fun p_f =>
                                  Expr.jump Js_1.fst (Arg.var p_f.fst, ())) Blocks.nil)
                                fun Js =>
                                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_e.fst, ()))
                                    fun p_f =>
                                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                                      (Arg.var p_f.fst, Arg.var cv, ())) fun p_g =>
                                    Expr.jnz (Arg.var p_g.fst)
                                      (Expr.call (as := [i64, i32]) (bs := [])
                                        "kissat_mark_added_literal"
                                        (Arg.var hp, Arg.var ld_2, ()) fun _ =>
                                        Expr.jump Js.fst ())
                                      (Expr.jump Js.fst ())))
        (commitPsLoopExpr hp cr scr ar hidx nsz J)) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem commit_cp_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mS0 : Mem 64} {nsz hidx : BitVec 32} {tmpF arS0 : List (BitVec 32)} {vsS0 : ArrVals}
    {Step2 : BitVec 32 × FullHdr × ArrVals → Mem 64 → Prop} {J : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep2 : ∀ s m, Step2 s m → J (s.1, ()) m)
    (hStep2_ok : ∀ kB hN vsU mU, CommitStateOk F0 F_cur h0 vs0 hN vsU →
      CommitMem F hp hN vsU R mU → Step2 (kB, hN, vsU) mU)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hmvL : hL.max_vars = h0.max_vars) (hacL : hL.arena_cap = h0.arena_cap)
    (hflL_len : vsL.flags.length = h0.max_vars.toNat) (hguL_len : vsL.glue_used.length = 64)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat)
    (hnsz_le_tmp : nsz.toNat ≤ tmpF.length) (htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_nd : ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (harS0_len : arS0.length = h0.arena_cap.toNat)
    (harS0_0 : arS0[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (harS0_1 : arS0[hL.arena_len.toNat + 1]? = some 2#32)
    (harS0_2 : arS0[hL.arena_len.toNat + 2]? = some nsz)
    (harS0_pref : ∀ i < hL.arena_len.toNat, arS0[i]? = vsL.arena[i]?)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hrestS0 : CopyRestEq vsS0 vsL tmpF) (hvsS0_ar : vsS0.arena = arS0)
    (hvsS0_fl : vsS0.flags = vsL.flags) (hvsS0_gu : vsS0.glue_used = vsL.glue_used)
    (hmS0_c : CommitMem F hp (hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64))
      vsS0 R mS0) :
    wp Γ Q X (commitCpLoopExpr hp hL.arena_len h0.scratch_buf h0.tmp_lits hL.arena h0.cur_vars
      hidx nsz J) mS0 := by
  have _hmx0 := hb0.max_vars_lt
  have _hac0 := hb0.arena_cap_lt
  unfold dimacsBound at _hmx0 _hac0
  have hacL_n : hL.arena_cap.toNat = h0.arena_cap.toNat := congrArg BitVec.toNat hacL
  let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
  have hcfgA : h0.CfgEq hA := hcfgL
  have har0_eq : hA.arena = h0.arena := congrArg FullHdrCfg.arena hcfgA
  have harA_eq : hL.arena = hA.arena := rfl
  let CpSt := BitVec 32 × ArrVals
  let CpInv : CpSt → Mem 64 → Prop := fun (k, vsK) mK =>
    k.toNat ≤ nsz.toNat ∧ vsK.arena.length = h0.arena_cap.toNat ∧
    vsK.flags.length = h0.max_vars.toNat ∧ vsK.glue_used.length = 64 ∧
    vsK.glue_used[23]? = vsL.glue_used[23]? ∧
    (∀ i < hL.arena_len.toNat + 3, vsK.arena[i]? = arS0[i]?) ∧
    (∀ j < k.toNat, vsK.arena[hL.arena_len.toNat + 3 + j]? = tmpF[j]?) ∧
    CopyRestEq vsK vsL tmpF ∧ CommitMem F hp hA vsK R mK
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i32) (α := CpSt) (fun s => s.1)
        (fun s => nsz.toNat - s.1.toNat) CpInv ?_ ?_
      · intro _ hCp
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hCp (0#32, vsS0) mS0
              ⟨by simp, by rw [hvsS0_ar, harS0_len], by rw [hvsS0_fl, hflL_len],
               by rw [hvsS0_gu, hguL_len], by rw [hvsS0_gu], fun i _ => by rw [hvsS0_ar],
               fun _ hj => by simp at hj, hrestS0, hmS0_c⟩
      · rintro _ ⟨k, vsK⟩ mK
          ⟨hk_le, harK_len, hflK_len, hguK_len, hgu23_K, hhold, hlits, hrestK, hmK⟩ hCp
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < nsz.toNat := by assumption
              have hk_tmp : k.toNat < tmpF.length := by omega
              have har_idx : hL.arena_len.toNat + k.toNat + 3 < vsK.arena.length := by omega
              have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
              have hmAT := commit_carve_ar_tmp hcfgA hmK
              dsimp only [FullHdr.At] at hmAT
              rw [← har0_eq, hrestK.1] at hmAT
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i mK1 arK1 harK1 _ hmK1
                  have harK1_len : arK1.length = h0.arena_cap.toNat := by
                    rw [harK1, List.length_set]; exact harK_len
                  obtain ⟨vsK1, hvsK1⟩ : ∃ vsK1, vsK1 = { vsK with arena := arK1 } := ⟨_, rfl⟩
                  have hrestK1 := copyRestEq_setAr hrestK hvsK1
                  have hvsK1_ar : vsK1.arena = arK1 := by rw [hvsK1]
                  have hvsK1_fl : vsK1.flags = vsK.flags := by rw [hvsK1]
                  have hvsK1_gu : vsK1.glue_used = vsK.glue_used := by rw [hvsK1]
                  have hmK1_c : CommitMem F hp hA vsK1 R mK1 := by
                    refine commit_uncarve_ar_tmp_eq hcfgA hvsK1 ?_
                    rw [← har0_eq, hrestK.1]; framecalc
                  clear hmK1 hmAT
                  have hhold1 : ∀ i < hL.arena_len.toNat + 3, arK1[i]? = arS0[i]? := fun i hi => by
                    rw [harK1, List.getElem?_set_ne (by omega)]; exact hhold i hi
                  have hlits1 : ∀ j < (k + 1#32).toNat,
                      arK1[hL.arena_len.toNat + 3 + j]? = tmpF[j]? := by
                    intro j hj; rw [hk1_n] at hj
                    by_cases hjk : j = k.toNat
                    · subst hjk
                      rw [harK1, show hL.arena_len.toNat + 3 + k.toNat =
                        hL.arena_len.toNat + k.toNat + 3 by omega,
                        List.getElem?_set_self har_idx, List.getElem?_eq_getElem hk_tmp]
                    · rw [harK1, List.getElem?_set_ne (by omega)]; exact hlits j (by omega)
                  refine wp_join_state0 (α := ArrVals)
                    (fun vs2 m2 => vs2.flags.length = h0.max_vars.toNat ∧
                      vs2.glue_used.length = 64 ∧ vs2.glue_used[23]? = vsL.glue_used[23]? ∧
                      vs2.arena = arK1 ∧ CopyRestEq vs2 vsL tmpF ∧ CommitMem F hp hA vs2 R m2)
                    (fun _ vs2 m2 ⟨hfl2, hgu2, hgu23_2, har2, hrest2, hm2⟩ => by
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hCp (k + 1#32, vs2) m2 (by dsimp only; rw [hk1_n]; omega)
                            ⟨by rw [hk1_n]; omega, by rw [har2, harK1_len], hfl2, hgu2, hgu23_2,
                             fun i hi => by rw [har2]; exact hhold1 i hi,
                             fun j hj => by rw [har2]; exact hlits1 j hj, hrest2, hm2⟩)
                    (fun _ hMk => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine commit_call_mark hMark
                          (by have := hb0.cur_vars_le; change hL.cur_vars.toNat < 2 ^ 32
                              rw [hcvL]; omega)
                          (by change hL.cur_vars.toNat ≤ vsK1.flags.length
                              rw [hcvL, hvsK1_fl, hflK_len]; exact hb0.cur_vars_le)
                          (by rw [hvsK1_gu, hguK_len]) hmK1_c
                          (fun fl2 gu2 vs2 m2 hfl2 hgu2 hgu23_mk hvs2 hm2 =>
                            hMk vs2 m2 ⟨by rw [hvs2]; dsimp; rw [hvsK1_fl] at hfl2; omega,
                              by rw [hvs2]; exact hgu2,
                              by rw [hvs2]; dsimp only; rw [hgu23_mk, hvsK1_gu]; exact hgu23_K,
                              by rw [hvs2]; exact hvsK1_ar,
                              copyRestEq_setFlGu hrestK1 hvs2, hm2⟩)
                    · ftactic =>
                        exact hMk vsK1 mK1 ⟨by rw [hvsK1_fl, hflK_len],
                          by rw [hvsK1_gu, hguK_len], by rw [hvsK1_gu]; exact hgu23_K,
                          hvsK1_ar, hrestK1, hmK1_c⟩
          · ftactic =>
              have hk_eq : k.toNat = nsz.toNat := by omega
              have hhold' : ∀ i < hL.arena_len.toNat, vsK.arena[i]? = vsL.arena[i]? :=
                fun i hi => by rw [hhold i (by omega)]; exact harS0_pref i hi
              have hhdrK : vsK.arena[hL.arena_len.toNat]? =
                  some (arenaHdrWord 0#32 false ||| 0x01000000#32) := by
                rw [hhold hL.arena_len.toNat (by omega)]; exact harS0_0
              have hsrchK : vsK.arena[hL.arena_len.toNat + 1]? = some 2#32 := by
                rw [hhold (hL.arena_len.toNat + 1) (by omega)]; exact harS0_1
              have hszK : vsK.arena[hL.arena_len.toNat + 2]? = some nsz := by
                rw [hhold (hL.arena_len.toNat + 2) (by omega)]; exact harS0_2
              obtain ⟨hstA, href_al⟩ := commit_after_copy hstF hdm0 rfl hnsz_ge3 hcap_ok
                hnsz_le_tmp hflt_lt hflt_nd hflt_ent (by rw [harK_len, hacL])
                (by rw [hflK_len, hmvL]) hguK_len hgu23_K hhold' hhdrK hsrchK hszK (hk_eq ▸ hlits)
              have hstA' : CommitStateOk F0 F_cur h0 vs0 hA vsK := by
                rwa [copyRestEq_congr hrestK] at hstA
              have hcr_lt31 : hL.arena_len.toNat < 2 ^ 31 := by
                have := hstF.bounds.arena_len_le; omega
              have hsz_lt31 : nsz.toNat < 2 ^ 31 := by
                have := hb0.cur_vars_le; omega
              have hmP0 := commit_carve_push hcfgA hmK
              rw [← har0_eq] at hmP0
              exact commit_ps_loop_wp Γ F hF hPush hUpd hRet hStep2 hStep2_ok hb0 hhidx_lt
                (by rw [hacL] at hcap_ok; exact hcap_ok) hdm0
                hnsz_ge3 hsz_lt31 hcr_lt31 harK_len (by omega) har0_eq harA_eq
                rfl href_al hstA' hmP0

private abbrev commitPostFltElse1Expr (hp scr tmp cv : BitVec 64)
    (hidx nsz kB : BitVec 32) (J : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group (fun (_ : Tup Cont [[i32]]) =>
      Blocks.cons (fun (p : Tup Val [i32]) => Expr.jump J (Arg.var p.fst, ())) Blocks.nil)
    fun Js =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
        (Arg.var nsz, Arg.imm 2, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p_0 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_0.fst, Arg.imm 4, ())) fun p_1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p_1.fst, ())) fun p_2 =>
              Expr.load i32 (Arg.var p_2.fst) fun ld =>
                Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_3 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
                    Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var tmp, Arg.var p_4.fst, ())) fun p_5 =>
                      Expr.load i32 (Arg.var p_5.fst) fun ld_1 =>
                        Expr.call (as := [i64, i32, i32]) (bs := [i64])
                          "kissat_new_binary_clause"
                          (Arg.var hp, Arg.var ld, Arg.var ld_1, ()) fun p_6 =>
                          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                              (Arg.var p_6.fst, Arg.imm 20, ())) fun p_7 =>
                            Expr.jnz (Arg.var p_7.fst) (Expr.ret (Arg.imm (t := i64) 20, ()))
                              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                                  (Arg.var p_6.fst, Arg.imm 2, ())) fun p_8 =>
                                Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm (t := i64) 2, ()))
                                  (Expr.let_ (Op.mk (OpCode.lshr i32)
                                      (Arg.var ld, Arg.imm 1, ())) fun p_9 =>
                                    Expr.let_ (Op.mk (OpCode.lshr i32)
                                        (Arg.var ld_1, Arg.imm 1, ())) fun p_10 =>
                                      Expr.let_ (Op.mk (OpCode.zext 32 64)
                                          (Arg.var hidx, ())) fun p_11 =>
                                        Expr.let_ (Op.mk (OpCode.mul i64)
                                            (Arg.var p_11.fst, Arg.imm 4, ())) fun p_12 =>
                                          Expr.let_ (Op.mk (OpCode.add i64)
                                              (Arg.var scr, Arg.var p_12.fst, ())) fun p_13 =>
                                            Expr.load i32 (Arg.var p_13.fst) fun ld_2 =>
                                              Expr.let_ (Op.mk (OpCode.zext 32 64)
                                                  (Arg.var ld_2, ())) fun p_14 =>
                                                Expr.call (as := [i64, i64, i32]) (bs := [])
                                                  "kissat_elim_heap_update"
                                                  (Arg.var hp, Arg.var p_14.fst,
                                                    Arg.var p_9.fst, ()) fun _ =>
                                                  Expr.let_ (Op.mk (OpCode.zext 32 64)
                                                      (Arg.var hidx, ())) fun p_15 =>
                                                    Expr.let_ (Op.mk (OpCode.mul i64)
                                                        (Arg.var p_15.fst, Arg.imm 4, ()))
                                                        fun p_16 =>
                                                      Expr.let_ (Op.mk (OpCode.add i64)
                                                          (Arg.var scr, Arg.var p_16.fst, ()))
                                                          fun p_17 =>
                                                        Expr.load i32 (Arg.var p_17.fst) fun ld_3 =>
                                                          Expr.let_ (Op.mk (OpCode.zext 32 64)
                                                              (Arg.var ld_3, ())) fun p_18 =>
                                                            Expr.call (as := [i64, i64, i32])
                                                              (bs := []) "kissat_elim_heap_update"
                                                              (Arg.var hp, Arg.var p_18.fst,
                                                                Arg.var p_10.fst, ()) fun _ =>
                                                              Expr.jump Js.fst
                                                                (Arg.var kB, ()))))
        (Expr.call (as := [i64, i32, i32, .bool]) (bs := [i64]) "kissat_allocate_clause"
          (Arg.var hp, Arg.var nsz, Arg.imm 0, Arg.imm false, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
              (Arg.var p.fst, Arg.imm 4294967295, ())) fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 760, ())) fun p_2 =>
                Expr.store (Arg.imm (t := i64) 1) (Arg.var p_2.fst)
                  (Expr.ret (Arg.imm (t := i64) 2, ())))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 112, ())) fun p_2 =>
                Expr.load i64 (Arg.var p_2.fst) fun ld =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_3 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_3.fst, ())) fun p_4 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_5 =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                            (Arg.var ld, Arg.var p_5.fst, ())) fun p_6 =>
                          Expr.load i32 (Arg.var p_6.fst) fun ld_1 =>
                            Expr.let_ (Op.mk (OpCode.or i32)
                                (Arg.var ld_1, Arg.imm 16777216, ())) fun p_7 =>
                              Expr.store (Arg.var p_7.fst) (Arg.var p_4.fst)
                                (commitCpLoopExpr hp p.fst scr tmp ld cv hidx nsz Js.fst)))

private theorem commit_post_flt_else1_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mF : Mem 64} {nsz hidx kB : BitVec 32} {tmpF : List (BitVec 32)} {J : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep : ∀ (s : BitVec 32 × FullHdr × ArrVals) m,
      (CommitStateOk F0 F_cur h0 vs0 s.2.1 s.2.2 ∧ CommitMem F hp s.2.1 s.2.2 R m) →
      J (s.1, ()) m)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hmvL : hL.max_vars = h0.max_vars) (hacL : hL.arena_cap = h0.arena_cap)
    (hflL_len : vsL.flags.length = h0.max_vars.toNat) (hguL_len : vsL.glue_used.length = 64)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (hne0 : ¬nsz = 0#32) (hne1 : ¬nsz = 1#32)
    (hnsz_le_tmp : nsz.toNat ≤ tmpF.length) (htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_nd : ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF) :
    wp Γ Q X (commitPostFltElse1Expr hp h0.scratch_buf h0.tmp_lits h0.cur_vars hidx nsz kB J)
      mF := by
  let StepInv : FullHdr × ArrVals → Mem 64 → Prop := fun (hS, vsS) mS =>
    CommitStateOk F0 F_cur h0 vs0 hS vsS ∧ CommitMem F hp hS vsS R mS
  refine wp_join_state1 (t := i32) (α := BitVec 32 × FullHdr × ArrVals) (fun s => s.1)
    (fun (_, hS, vsS) mS => StepInv (hS, vsS) mS)
    (fun _ ⟨kS, hS, vsS⟩ m' hinv => by
      rw [Blocks.get_here]; exact hStep (kS, hS, vsS) m' hinv)
    (fun _ hStep2 => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnsz2 : nsz.toNat = 2 := by
          have h2v : nsz = 2#32 := by assumption
          rw [h2v]; rfl
        have h0_lt : 0 < tmpF.length := by omega
        have h1_lt : 1 < tmpF.length := by omega
        have hmTmp := commit_carve_tmp hcfgL hmF_c
        dsimp only [FullHdr.At] at hmTmp
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmBack : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF :=
              commit_uncarve_tmp hcfgL (by framecalc)
            have hbin_ent : (cnfOfClauses F_cur).EntailsClause
                (cnfClause [(tmpF[0]'h0_lt).toNat, (tmpF[1]'h1_lt).toNat]) := by
              rw [hnsz2] at hflt_ent
              simpa [List.range_succ, List.getElem?_eq_getElem h0_lt,
                List.getElem?_eq_getElem h1_lt] using hflt_ent
            refine commit_call_addBin hBin hstF hmBack hbin_ent
              (fun br h1 vs1 m1 hst1 huns1 hm1 => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hRet 20#64 h1 vs1 m1 hst1 (Or.inr (Or.inr rfl))
                    (fun _ => huns1 (by assumption)) hm1
              · ftactic =>
                  exact hRet 2#64 h1 vs1 m1 hst1 (Or.inr (Or.inl rfl)) (fun h => by cases h) hm1
              · ftactic =>
                  have hmS1 := commit_carve_scr hst1.frame.hdr.cfg hm1
                  rw [hst1.scr_eq] at hmS1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hm1_u := commit_uncarve_scr hst1.frame.hdr.cfg (hst1.scr_eq ▸ hmS1)
                      refine commit_call_heapUpd hUpd hst1 hm1_u (fun vs2 m2 _ hst2 hm2 => ?_)
                      have hmS2 := commit_carve_scr hst2.frame.hdr.cfg hm2
                      rw [hst2.scr_eq] at hmS2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hm2_u := commit_uncarve_scr hst2.frame.hdr.cfg (hst2.scr_eq ▸ hmS2)
                          refine commit_call_heapUpd hUpd hst2 hm2_u (fun vs3 m3 _ hst3 hm3 =>
                            hStep2 (kB, h1, vs3) m3 ⟨hst3, hm3⟩)
    · ftactic =>
        have hnsz_ge3 : 3 ≤ nsz.toNat := by
          have h2n : ¬nsz = 2#32 := by assumption
          have hne0' : nsz.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq (by simpa using h))
          have hne1' : nsz.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
          have hne2' : nsz.toNat ≠ 2 := fun h => h2n (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have _hac0 := hb0.arena_cap_lt
        unfold dimacsBound at _hac0
        have hacL_n : hL.arena_cap.toNat = h0.arena_cap.toNat := congrArg BitVec.toNat hacL
        have harOk : ArenaOk hL vsL.arena :=
          ⟨hstF.bounds.arena_len_le, hstF.arr_lens .arena (by decide), by omega⟩
        refine wp_call_of_spec _ _ (hAlloc _ mF _ X ?_)
        dsimp only [allocClauseSpecWith, vals, Arg.val]
        refine ⟨hL, vsL.arena,
          ArrSet hL (commitRest commitArArrs) { vsL with tmp_lits := tmpF } ⋆ R,
          harOk, commit_carve_ar hmF_c, ?_⟩
        split
        · rename_i hoom_c
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mOom hmOom
              have hFeq : F hp hL = F hp (hL.set_oom 1#64) := hF hp _ _ rfl
              have hstO := commit_after_oom hstF
              refine hRet 2#64 (hL.set_oom 1#64) { vsL with tmp_lits := tmpF } mOom
                hstO (Or.inr (Or.inl rfl)) (fun h => by cases h) ?_
              have hAEq : ArrSet hL bveCommitArrs { vsL with tmp_lits := tmpF } =
                  ArrSet (hL.set_oom 1#64) bveCommitArrs { vsL with tmp_lits := tmpF } :=
                ArrSet.congr_hdr (rfl : (hL.set_oom 1#64).CfgEq hL)
              change (Eq ((hL.set_oom 1#64).toBytes.At hp) ⋆
                ArrSet (hL.set_oom 1#64) bveCommitArrs { vsL with tmp_lits := tmpF } ⋆
                F hp (hL.set_oom 1#64) ⋆ R) mOom
              rw [← hAEq, ← hFeq]
              simpa only [sep_assoc] using hmOom
        · rename_i hcap_ok'
          intro mA hmA
          let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
          let arA := (((vsL.arena.set hL.arena_len.toNat (arenaHdrWord 0#32 false)).set
            (hL.arena_len.toNat + 1) 2#32).set (hL.arena_len.toNat + 2) nsz)
          have hcfgA : h0.CfgEq hA := hcfgL
          have hal_ne_sent : ¬hL.arena_len = 0xFFFFFFFF#64 := fun heq => by
            have h1 := congrArg BitVec.toNat heq
            have hff : (0xFFFFFFFF#64 : BitVec 64).toNat = 0xFFFFFFFF := rfl
            have := hstF.bounds.arena_len_le; rw [hff] at h1; omega
          have hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat := by
            have := hstF.bounds.arena_len_le; omega
          have harA_len : arA.length = h0.arena_cap.toNat := by
            simp only [arA, List.length_set]; exact harL_len
          obtain ⟨vsF, hvsF⟩ : ∃ vsF, vsF = { vsL with tmp_lits := tmpF } := ⟨_, rfl⟩
          have hvsF_tmp : vsF.tmp_lits = tmpF := by rw [hvsF]
          rw [← hvsF] at hmA
          obtain ⟨vsA0, hvsA0⟩ : ∃ vsA0, vsA0 = { vsF with arena := arA } := ⟨_, rfl⟩
          have hvsA0_tmp : vsA0.tmp_lits = tmpF := by rw [hvsA0, hvsF]
          have hvsA0_ar : vsA0.arena = arA := by rw [hvsA0]
          have hmA_full := commit_uncarve_ar_eq (rfl : hL.CfgEq hA) hvsA0 hmA
          have hmArTmp0 := commit_carve_ar_tmp hcfgA hmA_full
          have har0_eq : hA.arena = h0.arena := congrArg FullHdrCfg.arena hcfgA
          rw [← har0_eq, hvsA0_ar] at hmArTmp0
          clear hmA hmA_full
          have hal_lt_ar : hL.arena_len.toNat < arA.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mS0 arS0 harS0 _ hmS0
              have harS0_len : arS0.length = h0.arena_cap.toNat := by
                rw [harS0, List.length_set]; exact harA_len
              have harA_0 : arA[hL.arena_len.toNat] = arenaHdrWord 0#32 false := by
                simp only [arA]
                rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                  List.getElem_set_self (by rw [List.length_set, harL_len]; omega)]
              obtain ⟨vsS0, hvsS0⟩ : ∃ vsS0, vsS0 = { vsA0 with arena := arS0 } := ⟨_, rfl⟩
              have hmS0_c : CommitMem F hp hA vsS0 R mS0 := by
                refine commit_uncarve_ar_tmp_eq hcfgA hvsS0 ?_
                rw [← har0_eq, hvsA0_tmp]; framecalc
              clear hmS0 hmArTmp0
              have harS0_0 : arS0[hL.arena_len.toNat]? =
                  some (arenaHdrWord 0#32 false ||| 0x01000000#32) := by
                rw [harS0, List.getElem?_set_self (by omega)]
                exact congrArg (fun x => some (x ||| 0x01000000#32)) harA_0
              have harS0_1 : arS0[hL.arena_len.toNat + 1]? = some 2#32 := by
                rw [harS0, List.getElem?_set_ne (by omega)]
                rw [List.getElem?_set_ne (by omega),
                  List.getElem?_set_self (by rw [List.length_set, harL_len]; omega)]
              have harS0_2 : arS0[hL.arena_len.toNat + 2]? = some nsz := by
                rw [harS0, List.getElem?_set_ne (by omega)]
                rw [List.getElem?_set_self (by
                  rw [List.length_set, List.length_set, harL_len]; omega)]
              have harS0_pref : ∀ i < hL.arena_len.toNat, arS0[i]? = vsL.arena[i]? := fun i hi => by
                rw [harS0, List.getElem?_set_ne (by omega)]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega)]
              have hrestF : CopyRestEq vsF vsL tmpF := ⟨hvsF_tmp, by rw [hvsF]⟩
              exact commit_cp_loop_wp Γ F hF hPush hMark hUpd hRet hStep2
                (fun _ hN vsU mU hstU hmU => ⟨hstU, hmU⟩) hb0 hhidx_lt hdm0 hcfgL hcvL
                hmvL hacL hflL_len hguL_len harL_len hnsz_ge3 hcap_ok hnsz_le_tmp htmpF_len
                hflt_lt hflt_nd hflt_ent harS0_len harS0_0 harS0_1 harS0_2 harS0_pref hstF
                (copyRestEq_setAr (copyRestEq_setAr hrestF hvsA0) hvsS0)
                (by rw [hvsS0]) (by rw [hvsS0, hvsA0, hvsF])
                (by rw [hvsS0, hvsA0, hvsF]) hmS0_c

private abbrev commitFltBodyExpr (scr tmp vals p1 : BitVec 64)
    (sz k nsz : BitVec 32) (JsB : Cont [Ty.bool, i32, i32]) (JsL : Cont [i32, i32]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
      (Arg.var k, Arg.var sz, ())) fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var k, ())) fun p_3 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1, Arg.var p_3.fst, ())) fun p_4 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_5.fst, ())) fun p_6 =>
              Expr.load i32 (Arg.var p_6.fst) fun ld =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p_7 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p_7.fst, ())) fun p_8 =>
                    Expr.load i8 (Arg.var p_8.fst) fun ld_1 =>
                      Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_9 =>
                        Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_1, ())) fun p_10 =>
                          Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_9.fst, ())) fun p_11 =>
                            Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                                (Arg.var p_10.fst, Arg.var p_11.fst, ())) fun p_12 =>
                              Expr.jnz (Arg.var p_12.fst)
                                (Expr.jump JsB (Arg.imm true, Arg.var nsz, Arg.var k, ()))
                                (Expr.group (fun (Js : Tup Cont [[i32]]) =>
                                  Blocks.cons (fun (p_13 : Tup Val [i32]) =>
                                    Expr.let_ (Op.mk (OpCode.add i32)
                                        (Arg.var k, Arg.imm 1, ())) fun p_14 =>
                                      Expr.jump JsL (Arg.var p_13.fst, Arg.var p_14.fst, ()))
                                    Blocks.nil) fun Js =>
                                  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_13 =>
                                    Expr.let_ (Op.mk (OpCode.sext 8 32)
                                        (Arg.var ld_1, ())) fun p_14 =>
                                      Expr.let_ (Op.mk (OpCode.sext 8 32)
                                          (Arg.var p_13.fst, ())) fun p_15 =>
                                        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool
                                            (by decide))
                                            (Arg.var p_14.fst, Arg.var p_15.fst, ())) fun p_16 =>
                                          Expr.jnz (Arg.var p_16.fst)
                                            (Expr.let_ (Op.mk (OpCode.zext 32 64)
                                                (Arg.var nsz, ())) fun p_17 =>
                                              Expr.let_ (Op.mk (OpCode.mul i64)
                                                  (Arg.var p_17.fst, Arg.imm 4, ())) fun p_18 =>
                                                Expr.let_ (Op.mk (OpCode.add i64)
                                                    (Arg.var tmp, Arg.var p_18.fst, ())) fun p_19 =>
                                                  Expr.store (Arg.var ld) (Arg.var p_19.fst)
                                                    (Expr.let_ (Op.mk (OpCode.add i32)
                                                        (Arg.var nsz, Arg.imm 1, ())) fun p_20 =>
                                                      Expr.jump Js.fst (Arg.var p_20.fst, ())))
                                            (Expr.jump Js.fst (Arg.var nsz, ()))))
      (Expr.jump JsB (Arg.imm false, Arg.var nsz, Arg.var k, ()))

private theorem commit_flt_body_wp (Γ : Env) (F : ElimExtraFrame)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp p r_end : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} (sz : Nat) {k nsz : BitVec 32} {tmpK : List (BitVec 32)}
    {JsB : Cont [Ty.bool, i32, i32]} {JsL : Cont [i32, i32]}
    (origLits fltLits : Nat → List Nat)
    (horig_def : ∀ k, origLits k =
      (List.range k).map fun j => (vs0.scratch_buf[p.toNat + 1 + j]?.getD 0#32).toNat)
    (hflt_def : ∀ k, fltLits k = (origLits k).filter fun l => vsL.values[l]?.getD 0#8 == 0#8)
    (hB : ∀ (s : Bool × BitVec 32 × BitVec 32 × List (BitVec 32)) mB,
      (s.2.2.2.length = h0.max_vars.toNat ∧
        (s.1 = false → s.2.1.toNat = (fltLits sz).length ∧
          (∀ j < s.2.1.toNat, (s.2.2.2[j]?.getD 0#32).toNat = (fltLits sz)[j]?.getD 0) ∧
          (∀ l ∈ origLits sz, vsL.values[l]?.getD 0#8 ≠ 1#8)) ∧
        (Eq (hL.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
          array (t := i32) h0.tmp_lits s.2.2.2 ⋆ array (t := i8) h0.values vsL.values ⋆
          ArrSet h0 (commitRest commitFltArrs) vsL ⋆ F hp hL ⋆ R) mB) →
      JsB (s.1, s.2.1, s.2.2.1, ()) mB)
    (hFL : ∀ (s : BitVec 32 × BitVec 32 × List (BitVec 32)) m',
      sz - s.1.toNat < sz - k.toNat →
      (s.1.toNat ≤ sz ∧ s.2.2.length = h0.max_vars.toNat ∧
        s.2.1.toNat = (fltLits s.1.toNat).length ∧
        (∀ j < s.2.1.toNat, (s.2.2[j]?.getD 0#32).toNat = (fltLits s.1.toNat)[j]?.getD 0) ∧
        (∀ l ∈ origLits s.1.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8) ∧
        (Eq (hL.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
          array (t := i32) h0.tmp_lits s.2.2 ⋆ array (t := i8) h0.values vsL.values ⋆
          ArrSet h0 (commitRest commitFltArrs) vsL ⋆ F hp hL ⋆ R) m') →
      JsL (s.2.1, s.1, ()) m')
    (hb0 : DenseHdrBounds h0) (hsc0' : h0.scratch_cap.toNat < dimacsBound)
    (hscr0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hre0 : r_end.toNat ≤ h0.scratch_cap.toNat) (hsz_le : p.toNat + 1 + sz ≤ r_end.toNat)
    (hsz_eq : vs0.scratch_buf[p.toNat].toNat = sz)
    (hsz_le_cv : sz ≤ h0.cur_vars.toNat)
    (hcvL : hL.cur_vars = h0.cur_vars)
    (hvaL_len : vsL.values.length = 2 * h0.max_vars.toNat)
    (hlits_lt : ∀ j < sz,
      (vs0.scratch_buf[p.toNat + 1 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hk_le : k.toNat ≤ sz) (htmpK_len : tmpK.length = h0.max_vars.toNat)
    (hnsz_len : nsz.toNat = (fltLits k.toNat).length)
    (htmp_flt : ∀ j < nsz.toNat, (tmpK[j]?.getD 0#32).toNat = (fltLits k.toNat)[j]?.getD 0)
    (horig_nsat : ∀ l ∈ origLits k.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8)
    (hmK : (Eq (hL.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
      array (t := i32) h0.tmp_lits tmpK ⋆ array (t := i8) h0.values vsL.values ⋆
      ArrSet h0 (commitRest commitFltArrs) vsL ⋆ F hp hL ⋆ R) mK) :
    wp Γ Q X (commitFltBodyExpr h0.scratch_buf h0.tmp_lits h0.values (p + 1#64)
      (vs0.scratch_buf[p.toNat]) k nsz JsB JsL) mK := by
  have _hmx0 := hb0.max_vars_lt
  unfold dimacsBound at _hmx0 hsc0'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk_lt : k.toNat < sz := by
          have hc : k.toNat < (vs0.scratch_buf[p.toNat]).toNat := by assumption
          rw [hsz_eq] at hc; exact hc
        have hpk_scr : p.toNat + 1 + k.toNat < vs0.scratch_buf.length := by omega
        have hlk_lt : (vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat < 2 * h0.cur_vars.toNat := by
          have h1 := hlits_lt k.toNat hk_lt
          rw [List.getElem?_eq_getElem hpk_scr, Option.getD_some] at h1; exact h1
        have hlk_va : (vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat < vsL.values.length := by
          have := hb0.cur_vars_le; omega
        have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have hnsz_le_k : nsz.toNat ≤ k.toNat := by
          rw [hnsz_len, hflt_def]
          exact Nat.le_trans List.filter_sublist.length_le (by simp [horig_def])
        have hnsz_lt_tmp : nsz.toNat < tmpK.length := by
          have := hb0.cur_vars_le; omega
        have hnsz1_n : (nsz + 1#32).toNat = nsz.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have _hva_bd : vsL.values.length < 2 ^ 32 := by omega
        have _htmp_bd : tmpK.length < 2 ^ 30 := by omega
        have _hscr_bd : vs0.scratch_buf.length < 2 ^ 30 := by omega
        have hidx_eq : p.toNat + k.toNat + 1 = p.toNat + 1 + k.toNat := by omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hB (true, nsz, k, tmpK) mK ⟨htmpK_len, fun h => Bool.noConfusion h, hmK⟩
          · ftactic =>
              have hidx1 : p.toNat + k.toNat + 1 < vs0.scratch_buf.length := by
                rw [hidx_eq]; exact hpk_scr
              have hscr_k : vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1 =
                  vs0.scratch_buf[p.toNat + 1 + k.toNat]'hpk_scr := by simp only [hidx_eq]
              have hlk_va1 : (vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat <
                  vsL.values.length := by rw [hscr_k]; exact hlk_va
              have hlv_eq1 : vsL.values[(vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat]'
                  hlk_va1 = vsL.values[(vs0.scratch_buf[p.toNat + 1 + k.toNat]'hpk_scr).toNat]'
                  hlk_va := by simp only [hscr_k]
              have hnsgt : BitVec.slt (BitVec.ofNat 32 0)
                  (BitVec.signExtend 32 (vsL.values[(vs0.scratch_buf[p.toNat + k.toNat +
                    1]'hidx1).toNat]'hlk_va1)) = false := by assumption
              have hlv_ne1 : vsL.values[(vs0.scratch_buf[p.toNat + 1 +
                  k.toNat]).toNat]?.getD 0#8 ≠ 1#8 := by
                intro heq
                rw [List.getElem?_eq_getElem hlk_va, Option.getD_some] at heq
                rw [hlv_eq1, heq] at hnsgt; exact absurd hnsgt (by decide)
              have horig_succ : origLits (k.toNat + 1) = origLits k.toNat ++
                  [(vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat] := by
                simp only [horig_def, List.range_succ, List.map_append, List.map_cons,
                  List.map_nil, List.getElem?_eq_getElem hpk_scr, Option.getD_some]
              have hnsat1 : ∀ l ∈ origLits (k.toNat + 1), vsL.values[l]?.getD 0#8 ≠ 1#8 := by
                intro l hl; rw [horig_succ, List.mem_append] at hl
                rcases hl with h1 | h2
                · exact horig_nsat l h1
                · rw [List.mem_singleton] at h2; subst h2; exact hlv_ne1
              let StepF := BitVec 32 × List (BitVec 32)
              refine wp_join_state1 (t := i32) (α := StepF) (fun s => s.1)
                (fun (nsz', tmp') m' => tmp'.length = h0.max_vars.toNat ∧
                  nsz'.toNat = (fltLits (k.toNat + 1)).length ∧
                  (∀ j < nsz'.toNat, (tmp'[j]?.getD 0#32).toNat =
                    (fltLits (k.toNat + 1))[j]?.getD 0) ∧
                  (Eq (hL.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                    array (t := i32) h0.tmp_lits tmp' ⋆ array (t := i8) h0.values vsL.values ⋆
                    ArrSet h0 (commitRest commitFltArrs) vsL ⋆ F hp hL ⋆ R) m')
                (fun _ ⟨nsz', tmp'⟩ m' ⟨ht', hn', hf', hm'⟩ => by
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hFL (k + 1#32, nsz', tmp') m' (by dsimp only; rw [hk1_n]; omega)
                        ⟨by rw [hk1_n]; omega, ht', by rw [hk1_n]; exact hn',
                         by rw [hk1_n]; exact hf', by rw [hk1_n]; exact hnsat1, hm'⟩)
                (fun _ hJF => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i mK1 tmpK1 htmpK1 _ hmK1
                    have heqv : BitVec.signExtend 32
                        (vsL.values[(vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat]'hlk_va1)
                        = BitVec.ofNat 32 0 := by assumption
                    have hlv0 : vsL.values[(vs0.scratch_buf[p.toNat + 1 +
                        k.toNat]).toNat]?.getD 0#8 = 0#8 := by
                      rw [List.getElem?_eq_getElem hlk_va, Option.getD_some]
                      rw [hlv_eq1] at heqv
                      rcases hst.witness.vals_domain _ (by rw [hcvL]; exact hlk_lt) with
                        hv | hv | hv <;>
                      rw [List.getElem?_eq_getElem hlk_va, Option.getD_some] at hv
                      · exact hv
                      · rw [hv] at heqv; exact absurd heqv (by decide)
                      · rw [hv] at heqv; exact absurd heqv (by decide)
                    have hflt_succ : fltLits (k.toNat + 1) = fltLits k.toNat ++
                        [(vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat] := by
                      simp only [hflt_def, horig_succ, List.filter_append, List.filter_cons, hlv0,
                        beq_self_eq_true, ↓reduceIte, List.filter_nil]
                    refine hJF (nsz + 1#32, tmpK1) mK1
                      ⟨by rw [htmpK1, List.length_set]; exact htmpK_len,
                       by rw [hnsz1_n, hflt_succ, List.length_append, List.length_singleton,
                           hnsz_len],
                       ?_, by simpa only [sep_assoc] using hmK1⟩
                    intro j hj; rw [hnsz1_n] at hj; rw [hflt_succ]
                    by_cases hjn : j = nsz.toNat
                    · subst hjn
                      rw [htmpK1, List.getElem?_set_self hnsz_lt_tmp, Option.getD_some,
                        List.getElem?_append_right (by omega),
                        show nsz.toNat - (fltLits k.toNat).length = 0 by omega]
                      simp [hidx_eq]
                    · rw [htmpK1, List.getElem?_set_ne (by omega),
                        List.getElem?_append_left (by omega)]
                      exact htmp_flt j (by omega)
                · ftactic =>
                    have hnev : ¬BitVec.signExtend 32
                        (vsL.values[(vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat]'hlk_va1)
                        = BitVec.ofNat 32 0 := by assumption
                    have hlv_ne0 : vsL.values[(vs0.scratch_buf[p.toNat + 1 +
                        k.toNat]).toNat]?.getD 0#8 ≠ 0#8 := by
                      rw [List.getElem?_eq_getElem hlk_va, Option.getD_some]
                      intro heq; rw [hlv_eq1, heq] at hnev; exact hnev (by decide)
                    have hflt_succ : fltLits (k.toNat + 1) = fltLits k.toNat := by
                      simp only [hflt_def, horig_succ, List.filter_append, List.filter_cons,
                        beq_iff_eq, hlv_ne0, ↓reduceIte, List.filter_nil, List.append_nil]
                    exact hJF (nsz, tmpK) mK
                      ⟨htmpK_len, by rw [hflt_succ]; exact hnsz_len,
                       by rw [hflt_succ]; exact htmp_flt, hmK⟩
    · ftactic =>
        have hnc : ¬k.toNat < vs0.scratch_buf[p.toNat].toNat := by assumption
        have hk_eq : k.toNat = sz := by rw [hsz_eq] at hnc; omega
        exact hB (false, nsz, k, tmpK) mK
          ⟨htmpK_len, fun _ => ⟨hk_eq ▸ hnsz_len, hk_eq ▸ htmp_flt, hk_eq ▸ horig_nsat⟩, hmK⟩

/-- Framed FrameCalc WP soundness proof for `kissat_bve_commit_resolvents`. -/
public theorem kissat_bve_commit_resolvents_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F)) :
    ∀ a m Q X, bveCommitResolventsSpecWith F a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hsc_min, hsc0, hlen0, hw0, hnd0, hl0, hdm0, hle0, hre0,
     hhi0, hbuf0, hm0, hQ⟩
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hb0.arena_cap_lt
  have hwc0 : h0.wcap.toNat < 2 * dimacsBound := hb0.wcap_lt
  have hsc0' : h0.scratch_cap.toNat < dimacsBound := hsc0
  unfold dimacsBound at hmx0 hac0 hwc0 hsc0'
  have hscr0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hst0 : CommitStateOk F0 F_cur h0 vs0 h0 vs0 :=
    ⟨BveCommitFrame.refl hl0, hb0, hlen0, hw0, hnd0, fun _ h => h, rfl, rfl⟩
  have hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL :=
    fun r hL vsL mL hst hr huns hm =>
      hQ r hL vsL mL hst.frame hst.bounds hst.arr_lens hst.witness hst.nodup hst.scr_eq
        hst.refs_mono hr huns hst.gu23 hm
  unfold Func.wp kissat_bve_commit_resolvents_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32])
        (fun (hidx, ()) mJ => hidx.toNat = bveHeapIdx h0 ∧ m = mJ) ?_ ?_
      · rintro _ ⟨hidx, ⟨⟩⟩ mJ ⟨hhidx, rfl⟩
        rw [Blocks.get_here]; dsimp only
        have hhidx_lt : hidx.toNat < vs0.scratch_buf.length := by
          rw [hscr0_len, hhidx]; exact commit_bveHeapIdx_lt hsc_min
        let St := BitVec 64 × FullHdr × ArrVals
        let Inv : St → Mem 64 → Prop := fun (p, hL, vsL) mL =>
          p.toNat ≤ r_end.toNat ∧
          ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat p.toNat ∧
          CommitStateOk F0 F_cur h0 vs0 hL vsL ∧ CommitMem F hp hL vsL R mL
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
              have hflL_len : vsL.flags.length = h0.max_vars.toNat := by
                rw [← hmvL]; exact hst.arr_lens .flags (by decide)
              have hguL_len : vsL.glue_used.length = 64 := hst.arr_lens .glue_used (by decide)
              have harL_len : vsL.arena.length = h0.arena_cap.toNat := by
                rw [← hacL]; exact hst.arr_lens .arena (by decide)
              have htmpL_len : vsL.tmp_lits.length = h0.max_vars.toNat := by
                rw [← hmvL]; exact hst.arr_lens .tmp_lits (by decide)
              have hvaL_len : vsL.values.length = 2 * h0.max_vars.toNat := by
                rw [← hmvL]; exact hst.arr_lens .values (by decide)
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
                      have hsz_le_cv : sz ≤ h0.cur_vars.toNat := by
                        have hlen := commit_nodup_len_le hnd_lits (fun x hx => by
                          simp only [List.mem_map, List.mem_range] at hx
                          obtain ⟨k, hk, rfl⟩ := hx
                          have := hlits_lt k hk; exact Nat.div_lt_of_lt_mul (by omega))
                        simpa using hlen
                      have hsz_eq : (vs0.scratch_buf[p.toNat]).toNat = sz := by
                        rw [List.getElem?_eq_getElem hp_scr, Option.getD_some] at hsz_get
                        exact hsz_get
                      have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by
                        rw [BitVec.toNat_add]; simp; omega
                      have hp_next_n : (p + 1#64 + (vs0.scratch_buf[p.toNat]).setWidth 64).toNat =
                          p.toNat + 1 + sz := by
                        rw [BitVec.toNat_add, hp1_n, Common.bv32_setWidth64_toNat, hsz_eq]
                        exact Nat.mod_eq_of_lt (by omega)
                      have hmFlt0 := commit_carve_flt hcfgL hmL
                      rw [hscr_L] at hmFlt0; clear hmL
                      let origLits : Nat → List Nat := fun k =>
                        (List.range k).map fun j =>
                          (vs0.scratch_buf[p.toNat + 1 + j]?.getD 0#32).toNat
                      let fltLits : Nat → List Nat := fun k =>
                        (origLits k).filter fun l => vsL.values[l]?.getD 0#8 == 0#8
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let BrkSt := Bool × BitVec 32 × BitVec 32 × List (BitVec 32)
                          let FltSt := BitVec 32 × BitVec 32 × List (BitVec 32)
                          let FltPost : BrkSt → Mem 64 → Prop := fun (sat, nsz, _, tmpF) mF =>
                            tmpF.length = h0.max_vars.toNat ∧
                            (sat = false →
                              nsz.toNat = (fltLits sz).length ∧
                              (∀ j < nsz.toNat,
                                (tmpF[j]?.getD 0#32).toNat = (fltLits sz)[j]?.getD 0) ∧
                              (∀ l ∈ origLits sz, vsL.values[l]?.getD 0#8 ≠ 1#8)) ∧
                            (Eq (hL.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                              array (t := i32) h0.tmp_lits tmpF ⋆
                              array (t := i8) h0.values vsL.values ⋆
                              ArrSet h0 (commitRest commitFltArrs) vsL ⋆ F hp hL ⋆ R) mF
                          let FltInv : FltSt → Mem 64 → Prop := fun (k, nsz, tmpK) mK =>
                            k.toNat ≤ sz ∧ tmpK.length = h0.max_vars.toNat ∧
                            nsz.toNat = (fltLits k.toNat).length ∧
                            (∀ j < nsz.toNat, (tmpK[j]?.getD 0#32).toNat =
                              (fltLits k.toNat)[j]?.getD 0) ∧
                            (∀ l ∈ origLits k.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8) ∧
                            (Eq (hL.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                              array (t := i32) h0.tmp_lits tmpK ⋆
                              array (t := i8) h0.values vsL.values ⋆
                              ArrSet h0 (commitRest commitFltArrs) vsL ⋆ F hp hL ⋆ R) mK
                          refine wp_while_break_state
                            (β := BrkSt) (α := FltSt)
                            (brkTs := [Ty.bool, i32, i32]) (lpTs := [i32, i32])
                            (fun s => (s.1, s.2.1, s.2.2.1, ())) FltPost
                            (fun s => (s.2.1, s.1, ())) (fun s => sz - s.1.toNat) FltInv
                            ?_ ?_ ?_
                          · rintro _ ⟨sat, nsz, _kB, tmpF⟩ mF ⟨htmpF_len, hsatF, hmF⟩
                            rw [Blocks.get_here]; dsimp only
                            have hstF := commit_after_tmp hst (by rw [hmvL]; exact htmpF_len)
                            have hmF_c := commit_uncarve_flt hcfgL (hscr_L ▸ hmF)
                            clear hmF hmFlt0
                            let StepInv : FullHdr × ArrVals → Mem 64 → Prop := fun (hS, vsS) mS =>
                              CommitStateOk F0 F_cur h0 vs0 hS vsS ∧ CommitMem F hp hS vsS R mS
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hLoop (p + 1#64 + (vs0.scratch_buf[p.toNat]).setWidth 64,
                                    hL, { vsL with tmp_lits := tmpF }) mF
                                    (by dsimp only; rw [hp_next_n]; omega)
                                    ⟨by rw [hp_next_n]; omega, hp_next_n ▸ hbuf_next, hstF, hmF_c⟩
                              · ftactic =>
                                  rename_i m1 hm1
                                  have hsat_f : sat = false := by cases sat <;> simp_all
                                  obtain ⟨hnsz_len, htmp_flt, horig_nsat⟩ := hsatF hsat_f
                                  obtain ⟨_, _, _, _, hflt_ent⟩ := commit_flt_facts hst hcvL
                                    hb0.cur_vars_le htmpF_len hsz_le_cv hlits_lt hnd_lits hent_lits
                                    hnsz_len htmp_flt horig_nsat
                                  have hnsz0 : nsz.toNat = 0 := by
                                    have h0v : nsz = 0#32 := by assumption
                                    rw [h0v]; rfl
                                  have hFeq : F hp hL = F hp (hL.set_inconsistent 1#64) :=
                                    hF hp _ _ rfl
                                  obtain ⟨hst1, huns0⟩ := commit_after_empty hstF
                                    (by rw [hnsz0] at hflt_ent; simpa using hflt_ent)
                                  refine hRet 20#64 (hL.set_inconsistent 1#64)
                                    { vsL with tmp_lits := tmpF } m1 hst1
                                    (Or.inr (Or.inr rfl)) (fun _ => huns0) ?_
                                  have hAEq :
                                      ArrSet hL bveCommitArrs { vsL with tmp_lits := tmpF } =
                                      ArrSet (hL.set_inconsistent 1#64) bveCommitArrs
                                        { vsL with tmp_lits := tmpF } :=
                                    ArrSet.congr_hdr (rfl : (hL.set_inconsistent 1#64).CfgEq hL)
                                  change (Eq ((hL.set_inconsistent 1#64).toBytes.At hp) ⋆
                                    ArrSet (hL.set_inconsistent 1#64) bveCommitArrs
                                      { vsL with tmp_lits := tmpF } ⋆
                                    F hp (hL.set_inconsistent 1#64) ⋆ R) m1
                                  rw [← hAEq, ← hFeq]; simpa only [sep_assoc] using hm1
                              · ftactic =>
                                  have hsat_f : sat = false := by cases sat <;> simp_all
                                  obtain ⟨hnsz_len, htmp_flt, horig_nsat⟩ := hsatF hsat_f
                                  obtain ⟨hnsz_le_sz, hnsz_le_tmp, hflt_lt, hflt_nd, hflt_ent⟩ :=
                                    commit_flt_facts hst hcvL hb0.cur_vars_le htmpF_len hsz_le_cv
                                      hlits_lt hnd_lits hent_lits hnsz_len htmp_flt horig_nsat
                                  refine wp_join_state1 (t := i32)
                                    (α := BitVec 32 × FullHdr × ArrVals) (fun s => s.1)
                                    (fun (_, hS, vsS) mS => StepInv (hS, vsS) mS)
                                    (fun _ ⟨_, hS, vsS⟩ mS ⟨hstS, hmS⟩ => by
                                      rw [Blocks.get_here]; dsimp only
                                      exact hLoop (p + 1#64 +
                                        (vs0.scratch_buf[p.toNat]).setWidth 64, hS, vsS) mS
                                        (by dsimp only; rw [hp_next_n]; omega)
                                        ⟨by rw [hp_next_n]; omega, hp_next_n ▸ hbuf_next,
                                          hstS, hmS⟩)
                                    (fun _ hStep => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hnsz1 : nsz.toNat = 1 := by
                                              have h1v : nsz = 1#32 := by assumption
                                              rw [h1v]; rfl
                                            have h0_lt : 0 < tmpF.length := by omega
                                            have hmTmp := commit_carve_tmp hcfgL hmF_c
                                            dsimp only [FullHdr.At] at hmTmp
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                have hmBack : CommitMem F hp hL
                                                    { vsL with tmp_lits := tmpF } R mF :=
                                                  commit_uncarve_tmp hcfgL (by framecalc)
                                                have hl0_lt : (tmpF[0]'h0_lt).toNat <
                                                    2 * hL.cur_vars.toNat := by
                                                  have h1 := hflt_lt 0 (by omega)
                                                  rw [List.getElem?_eq_getElem h0_lt,
                                                    Option.getD_some] at h1
                                                  rw [hcvL]; exact h1
                                                have hl0_ent : (cnfOfClauses F_cur).EntailsClause
                                                    (cnfClause [(tmpF[0]'h0_lt).toNat]) := by
                                                  rw [hnsz1] at hflt_ent
                                                  simpa [List.range_succ,
                                                    List.getElem?_eq_getElem h0_lt] using hflt_ent
                                                refine commit_call_assignUnit hUnit hstF hmBack
                                                  hl0_lt hl0_ent
                                                  (fun ok h1 vs1 m1 hst1 huns1 hm1 => ?_)
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hStep (_kB, h1, vs1) m1 ⟨hst1, hm1⟩
                                                  · ftactic =>
                                                      exact hRet 20#64 h1 vs1 m1 hst1
                                                        (Or.inr (Or.inr rfl))
                                                        (fun _ => huns1 (by
                                                          cases ok <;> simp_all)) hm1
                                        · ftactic =>
                                            have hne0 : ¬nsz = 0#32 := by assumption
                                            have hne1 : ¬nsz = 1#32 := by assumption
                                            exact commit_post_flt_else1_wp Γ F hF hBin hAlloc hPush
                                              hMark hUpd hRet hStep hb0 hhidx_lt hdm0 hcfgL
                                              hcvL hmvL hacL hflL_len hguL_len harL_len hne0 hne1
                                              (by omega) htmpF_len hflt_lt hflt_nd hflt_ent hstF
                                              hmF_c)
                          · rintro _ _ ⟨k, nsz, tmpK⟩ mK hB hFL
                              ⟨hk_le, htmpK_len, hnsz_len, htmp_flt, horig_nsat, hmK⟩
                            rw [Blocks.get_here]; dsimp only
                            exact commit_flt_body_wp Γ F sz origLits fltLits
                              (fun _ => rfl) (fun _ => rfl) hB hFL hb0 hsc0' hscr0_len hre0 hsz_le
                              hsz_eq hsz_le_cv hcvL hvaL_len hlits_lt hst hk_le htmpK_len hnsz_len
                              htmp_flt horig_nsat hmK
                          · intro _ _ _ hFL
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hFL (0#32, 0#32, vsL.tmp_lits) mL
                                  ⟨Nat.zero_le _, htmpL_len, by simp [fltLits, origLits],
                                   fun _ hj => by simp at hj,
                                   fun _ hl => by simp [origLits] at hl, hmFlt0⟩
                · ftactic =>
                    exact hRet 1#64 hL vsL mL hst (Or.inl rfl) (fun h => by cases h) hmL
      · intro _ hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine ⟨?_, rfl⟩
              rename_i hc; unfold bveHeapIdx
              rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hc
              rw [show (4133 : BitVec 32).toNat = 4133 from rfl]
              split <;> omega
          · ftactic =>
              refine ⟨?_, rfl⟩
              rename_i hc; unfold bveHeapIdx
              rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hc
              rw [show (1059 : BitVec 32).toNat = 1059 from rfl]
              split <;> omega

/-- Canonical `Spec.Eliminate` WP soundness proof for `kissat_bve_commit_resolvents`. -/
public theorem kissat_bve_commit_resolvents_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" allocClauseSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hUpd : Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec) :
    ∀ a m Q X, bveCommitResolventsSpec a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hsc_min, hsc, hlen, hw, hnd, hl0, hdm, hle, hre, hhi, hbuf, hm, hQ⟩
  exact kissat_bve_commit_resolvents_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (assignUnitSpecWith_emp_of_spec hUnit)
    (addBinTopSpecWith_emp_of_spec hBin)
    (allocClauseSpecWith_emp_of_spec hAlloc) hPush
    (markAddedLiteralSpecWith_emp_of_spec hMark)
    (elimHeapUpdateSpecWith_emp_of_spec hUpd)
    (hp, r_off, r_end, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hsc_min, hsc, hlen, hw, hnd, hl0, hdm, hle, hre, hhi, hbuf,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hlen' hw' hnd' hscr' hmono hrdom huns hgu23' hm' =>
        hQ r h' vs' m' hfr hb' hlen' hw' hnd' hscr' hmono hrdom huns hgu23'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
