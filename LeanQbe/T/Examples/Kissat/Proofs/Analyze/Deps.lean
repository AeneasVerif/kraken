/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_reason_side_literals
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_restore_bump_analyzed_mode
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_failed_literal
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_core
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint Upstream & Framed Callee Specs for `Proofs.Analyze` (`Proofs.Analyze.Deps`)

Minimal small-footprint (`ArrSet` / `FullHdr` / `M6Geom`) contracts for the upstream callees of
`Src.Analyze` whose canonical `Spec/*` modules have not yet landed (`Tiers`, `Limits`, `Bump`,
`Deduce`, `Backtrack`), plus frame-parameterized (`*With F`) call contracts and Group A/B/C
refinement bridges (`Reasons`, `RestoreBump`, `FailedLit`, `Analyze`).
(`AnalyzeCore` pure-spec bridges live in `Proofs.Analyze.CoreDeps`.)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze

/-! ## 1. Shared Empty Extra Frame & Minimal Small-Footprint Upstream Specs -/

@[expose] public def analyzeEmpFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

@[expose] public def assign0Arrays : List ArrayFieldTag :=
  assignArrays ++ [.q_prev, .q_next, .q_stamp, .heap, .pos, .score]

@[expose] public def failedLitAssign0RestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ assign0Arrays)

public theorem assign0Arrays_nodup : assign0Arrays.Nodup := by decide
public theorem assign0Arrays_subset_failedLit : assign0Arrays ⊆ failedLitArrays := by decide

private theorem sep_swap_23 (A B C D : Mem 64 → Prop) :
    ((A ⋆ B) ⋆ (C ⋆ D)) = ((A ⋆ C) ⋆ (B ⋆ D)) := by
  rw [sep_assoc A B, ← sep_assoc B C, sep_comm B C, sep_assoc C B, ← sep_assoc A C]

public theorem failedLitMem_carve_assign0 (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      ((Eq (h.At hp) ⋆ ArrSet h assign0Arrays vs) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitAssign0RestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) assign0Arrays
    assign0Arrays_subset_failedLit failedLitArrays_nodup assign0Arrays_nodup
  dsimp only [FailedLitMem]; rw [hc]
  simp only [failedLitAssign0RestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]

@[expose] public def backtrackRawArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .q_stamp, .frame_trail,
   .heap, .pos, .score]

@[expose] public def failedLitBtRawRestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ backtrackRawArrays)

public theorem backtrackRawArrays_nodup : backtrackRawArrays.Nodup := by decide
public theorem backtrackRawArrays_subset_failedLit : backtrackRawArrays ⊆ failedLitArrays := by
  decide

public theorem failedLitMem_carve_backtrackRaw (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      (Spec.Backtrack.BacktrackRawMem hp h vs.values vs.flags vs.level vs.reason vs.trail
          vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitBtRawRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) backtrackRawArrays
    backtrackRawArrays_subset_failedLit failedLitArrays_nodup backtrackRawArrays_nodup
  dsimp only [FailedLitMem]; rw [hc]
  simp only [failedLitBtRawRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [Spec.Backtrack.BacktrackRawMem, backtrackRawArrays, ArrSet.cons, ArrSet.nil, arrAtom,
    sep_emp, sep_assoc]

/-- Pure `0`-array `M6HdrExt` W2a delay/rate contract (`kissat_delaying`,
`kissat_decision_rate_allow`, `kissat_bump_delay`, `kissat_reduce_delay`). -/
@[expose] public def m6DelayW2aSpec (extraArgs rs : List Ty) : Spec (i64 :: extraArgs) rs :=
  fun args m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom args.1 ext ∧
      (Eq (h.At args.1) ⋆ array64 (args.1 - 2304#64) ext ⋆ R) m ∧
      ∀ (r : Tup Val rs) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom args.1 ext' → M6ExtW2aRel ext ext' →
        (Eq (h.At args.1) ⋆ array64 (args.1 - 2304#64) ext' ⋆ R) m' → Q r m'

/-- Pure `0`-array `M6HdrExt` tier-limit update contract (`kissat_update_tier_limits`). -/
@[expose] public def updateTierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → h'.min_clr_len = h.min_clr_len →
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m'

/-- Pure `0`-array `M6HdrExt` decision-rate update contract (`kissat_decision_rate_update`). -/
@[expose] public def drUpdateSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m'

/-- Pure `0`-array header-scratch void contract (`kissat_tick_reluctant`,
`kissat_update_smooth`): modifies only scratch header scalars. -/
@[expose] public def hdrScratchVoidSpec (extraArgs : List Ty) : Spec (i64 :: extraArgs) [] :=
  fun args m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At args.1) ⋆ R) m ∧
      ∀ (h' : FullHdr) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → h'.min_clr_len = h.min_clr_len →
        (Eq (h'.At args.1) ⋆ R) m' → Q () m'

/-- Minimal `2`-array contract for `kissat_reset_analyzed(h)` (`mark`, `work_stk1`). -/
@[expose] public def resetAnalyzedSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (mrk : List (BitVec 8)) (ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.min_clr_len.toNat ≤ h.max_vars.toNat ∧
      mrk.length = h.max_vars.toNat ∧
      ws1.length = 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
        mrk'.length = h.max_vars.toNat →
        (∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) →
        (AnaMarksCov h mrk ws1 → MrkZero h mrk') →
        (Eq ((h.set_min_clr_len 0#64).At hp) ⋆ array (t := i8) h.mark mrk' ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ R) m' → Q () m'

/-- Mode-dependent precondition for `kissat_bump_analyzed(h, allow_reasons)`. -/
@[expose] public def BumpPre (allow_reasons : Bool) (h : FullHdr) (vs : ArrVals) : Prop :=
  if allow_reasons then AnaMarksCov h vs.mark vs.work_stk1
  else h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
    ∀ k < h.min_clr_len.toNat, (vs.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat

/-- Postcondition package for `kissat_bump_analyzed(h, allow_reasons)` over `restoreBumpArrays`. -/
public structure BumpPost (allow_reasons : Bool) (hp : BitVec 64) (h h' : FullHdr)
    (ext ext' : List (BitVec 64)) (vs vs' : ArrVals)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Prop where
  hdr : RestoreBumpHdrFrame h h'
  m6 : M6Geom hp ext'
  ext_w2a : ExtRel ext ext'
  lengths : RestoreBumpLengthsOk h' vs'
  values_eq : vs'.values = vs.values
  flags_eq : vs'.flags = vs.flags
  level_eq : vs'.level = vs.level
  reason_eq : vs'.reason = vs.reason
  tmp_lits_eq : vs'.tmp_lits = vs.tmp_lits
  arena_eq : vs'.arena = vs.arena
  cov_pres : AnaMarksCov h vs.mark vs.work_stk1 → AnaMarksCov h' vs'.mark vs'.work_stk1
  no_reasons : allow_reasons = false →
    vs'.mark = vs.mark ∧ h'.min_clr_len = h.min_clr_len ∧ ext' = ext ∧
    ∀ k < h'.min_clr_len.toNat, (vs'.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat

/-- Minimal `17`-array + `M6HdrExt` contract for `kissat_bump_analyzed(h, allow_reasons)`. -/
@[expose] public def bumpAnalyzedSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64, .bool] [] :=
  fun (hp, allow_reasons, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ RestoreBumpLengthsOk h vs ∧ BumpPre allow_reasons h vs ∧
      (RestoreBumpMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        BumpPost allow_reasons hp h h' ext ext' vs vs' ExtRel →
        (RestoreBumpMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

public abbrev bumpAnalyzedSpec : Spec [i64, .bool] [] :=
  bumpAnalyzedSpecWith analyzeEmpFrame

/-- Postcondition package for `kissat_backtrack_after_conflict(h, 0)` over `backtrackArrays`. -/
public structure BtAfterConfl0Post (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  cfg_eq : h.CfgEq h'
  lengths : FailedLitLengthsOk h' vs'
  unowned_eq : ∀ a, a ∉ backtrackArrays → vs' a = vs a
  core : FailedLitSparseCoreInvW F0 F_cur h' vs'
  cur_level_zero : h'.cur_level = 0#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  arena_len_eq : h'.arena_len = h.arena_len
  wlen_eq : h'.wlen = h.wlen
  fuel_eq : h'.fuel = h.fuel
  probing_eq : h'.probing = h.probing
  dense_mode_eq : h'.dense_mode = h.dense_mode
  oom_eq : h'.oom = h.oom
  extend_len_eq : h'.extend_len = h.extend_len
  tmp_len_eq : h'.tmp_len = h.tmp_len
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len

/-- Minimal `13`-array contract for `kissat_backtrack_after_conflict(h, 0)`. -/
@[expose] public def btAfterConfl0Spec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FailedLitLengthsOk h vs ∧
      FailedLitOtfsCoreInvW F0 F_cur h vs ∧
      0 < h.cur_level.toNat ∧ target_lvl = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h backtrackArrays vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BtAfterConfl0Post F0 F_cur h h' vs vs' →
        (Eq (h'.At hp) ⋆ ArrSet h' backtrackArrays vs' ⋆ R) m' → Q () m'

/-- Minimal `13`-array contract for `kissat_assign_at_level(h, lit, rsn, 0)`. -/
@[expose] public def assignAtLevel0Spec : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FailedLitLengthsOk h vs ∧ alvl = 0#32 ∧
      lit.toNat / 2 < h.cur_vars.toNat ∧
      h.trail_end.toNat < h.max_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      (Eq (h.At hp) ⋆ ArrSet h assign0Arrays vs ⋆ R) m ∧
      ∀ (flags' qp' qn' hp' ps' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        qp'.length = h.max_vars.toNat → qn'.length = h.max_vars.toNat →
        hp'.length = h.max_vars.toNat → ps'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' : FullHdr :=
          { h with trail_end := h.trail_end + 1#64, unassigned := unass',
                   unflushed := unfl', q_search_idx := qsi', q_search_stamp := qss',
                   q_first := qf', q_last := ql', heap_len := hl' }
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags'
            level := vs.level.set v 0#32
            reason := vs.reason.set v 0xFFFFFFFF#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
            phases := phases'
            q_prev := qp'
            q_next := qn'
            heap := hp'
            pos := ps' }
        (Eq (h'.At hp) ⋆ ArrSet h' assign0Arrays vs' ⋆ R) m' → Q () m'

/-- Postcondition package for `kissat_deduce_first_uip_clause(h)` over `AnalyzeMem`. -/
public structure Deduce1uipPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  lengths : AnalyzeLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_eq : h'.fuel = h.fuel
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  on_20 : r = 20#64 → F0.Unsat ∧ AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' ∧
    h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.dense_mode = h.dense_mode
  on_0 : r = 0#64 → AnalyzeOtfsInvW F0 F_cur hp h' ext' vs'
  on_1 : r = 1#64 → AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' ∧
    h'.cur_level = h.cur_level ∧
    1 ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h'.cur_vars.toNat ∧
    ((vs'.tmp_lits.take h'.tmp_len.toNat).map fun x => x.toNat / 2).Nodup ∧
    (∀ k < h'.tmp_len.toNat, let l := (vs'.tmp_lits[k]?.getD 0#32).toNat
      l < 2 * h'.cur_vars.toNat ∧ vs'.values[l]?.getD 0#8 = 0xFF#8) ∧
    (∀ k, 1 ≤ k → k < h'.tmp_len.toNat →
      let lv := (vs'.level[(vs'.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
      0 < lv ∧ lv < h'.cur_level.toNat) ∧
    (vs'.level[(vs'.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h'.cur_level.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat))
  on_2 : r = 2#64 → ∃ cut' ≤ h'.trail_end.toNat,
    AnalyzeCutInvW F0 F_cur cut' hp h' ext' vs' ∧
    SparseWatchLargePairs0 h' vs' ∧
    h'.cur_level = h.cur_level ∧ LearnConflictOkCut F_cur cut' h' vs'

/-- Minimal `35`-array + `M6HdrExt` contract for `kissat_deduce_first_uip_clause(h)`. -/
@[expose] public def deduce1uipSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeCutInvW F0 F_cur cut hp h ext vs ∧ SparseWatchLargePairs0 h vs ∧
      0 < h.cur_level.toNat ∧ LearnConflictOkCut F_cur cut h vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        Deduce1uipPost F0 F_cur hp h h' ext' vs vs' r →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

public abbrev deduce1uipSpec : Spec [i64] [i64] :=
  deduce1uipSpecWith analyzeEmpFrame

public theorem m6DelayW2aSpec_xfree (ea rs : List Ty) : Spec.XFree (m6DelayW2aSpec ea rs) := by
  intro _ _ _ _ _ h; exact h
public theorem updateTierLimitsSpec_xfree : Spec.XFree updateTierLimitsSpec := by xfree
public theorem drUpdateSpec_xfree : Spec.XFree drUpdateSpec := by xfree
public theorem hdrScratchVoidSpec_xfree (ea : List Ty) : Spec.XFree (hdrScratchVoidSpec ea) := by
  intro _ _ _ _ _ h; exact h
public theorem resetAnalyzedSpec_xfree : Spec.XFree resetAnalyzedSpec := by xfree
public theorem bumpAnalyzedSpec_xfree : Spec.XFree bumpAnalyzedSpec := by xfree
public theorem btAfterConfl0Spec_xfree : Spec.XFree btAfterConfl0Spec := by xfree
public theorem btWithoutPhasesSpec_xfree :
    Spec.XFree Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec := by xfree
public theorem assignAtLevel0Spec_xfree : Spec.XFree assignAtLevel0Spec := by xfree
public theorem deduce1uipSpec_xfree : Spec.XFree deduce1uipSpec := by xfree

/-! ## 2. Frame-Parameterized Call Specs (`*With F`) for All `5` Analyze Functions -/

@[expose] public def reasonsCallHdrRel (exactHdr : Bool) (h h' : FullHdr) : Prop :=
  if exactHdr then h' = h
  else RestoreBumpHdrFrame h h' ∧ h'.min_clr_len = h.min_clr_len

@[expose] public def reasonsOutHdrRel (exactHdr : Bool) (h h' : FullHdr)
    (mcl' : BitVec 64) : Prop :=
  if exactHdr then ∃ ticks', h' = analyzeReasonsHdr h mcl' ticks'
  else RestoreBumpHdrFrame h h' ∧ h'.min_clr_len = mcl'

public structure AnalyzeReasonsBounds (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (mrk : List (BitVec 8)) (lvl rsns tmp ar ws1 : List (BitVec 32)) : Prop where
  m6 : M6Geom hp ext
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mrk_len : mrk.length = h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  rsns_len : rsns.length = h.max_vars.toNat
  tmp_len_arr : tmp.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat

public theorem AnalyzeReasonsPre.toBounds {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    (hp0 : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1) :
    AnalyzeReasonsBounds hp h ext mrk lvl rsns tmp ar ws1 :=
  ⟨hp0.m6, hp0.max_vars_lt, hp0.arena_cap_lt, hp0.cur_vars_le, hp0.arena_len_le, hp0.tmp_len_le,
   hp0.min_clr_len_le, hp0.mrk_len, hp0.lvl_len, hp0.rsns_len, hp0.tmp_len_arr, hp0.ar_len,
   hp0.ws1_len⟩

public structure AnalyzeReasonsPostRel
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hp : BitVec 64) (h : FullHdr) (ext ext' : List (BitVec 64))
    (mrk mrk' : List (BitVec 8)) (ws1 ws1' : List (BitVec 32)) (mcl' : BitVec 64) : Prop where
  m6 : M6Geom hp ext'
  ext_w2a : ExtRel ext ext'
  mrk_len : mrk'.length = mrk.length
  ws1_len : ws1'.length = ws1.length
  mcl_le : mcl'.toNat ≤ h.max_vars.toNat
  mrk_zero : MrkZero h mrk'
  probing_zero : h.probing = 0#64 → mcl'.toNat ≤ h.cur_vars.toNat ∧
    ∀ k < mcl'.toNat, (ws1'[k]?.getD 0#32).toNat < h.cur_vars.toNat
  probing_nz : h.probing ≠ 0#64 → mcl' = h.min_clr_len

public structure RestoreBumpPostRel
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hp : BitVec 64) (h h' : FullHdr) (ext ext' : List (BitVec 64))
    (vs vs' : ArrVals) : Prop where
  hdr : RestoreBumpHdrFrame h h'
  m6 : M6Geom hp ext'
  ext_w2a : ExtRel ext ext'
  lengths : RestoreBumpLengthsOk h' vs'
  values_eq : vs'.values = vs.values
  flags_eq : vs'.flags = vs.flags
  level_eq : vs'.level = vs.level
  reason_eq : vs'.reason = vs.reason
  tmp_lits_eq : vs'.tmp_lits = vs.tmp_lits
  arena_eq : vs'.arena = vs.arena
  mrk_zero : MrkZero h' vs'.mark
  probing_zero : h.probing = 0#64 → h'.min_clr_len = 0#64
  probing_nz : h.probing ≠ 0#64 → h'.min_clr_len = h.min_clr_len

public structure FailedLitPostRel
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  ext_w2a : ExtRel ext ext'
  lengths : FailedLitLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  arena_len_eq : h'.arena_len = h.arena_len
  wlen_eq : h'.wlen = h.wlen
  fuel_eq : h'.fuel = h.fuel
  probing_eq : h'.probing = h.probing
  dense_mode_eq : h'.dense_mode = h.dense_mode
  oom_eq : h'.oom = h.oom
  extend_len_eq : h'.extend_len = h.extend_len
  arena_eq : vs'.arena = vs.arena
  frame_dec_eq : vs'.frame_dec = vs.frame_dec
  mrk_zero : MrkZero h' vs'.mark
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat
  on_20 : r = 20#64 → F0.Unsat ∧ FailedLitOtfsCoreInvW F0 F_cur h' vs'
  on_0 : r = 0#64 → FailedLitOtfsCoreInvW F0 F_cur h' vs'
  on_1 : r = 1#64 → FailedLitSparseCoreInvW F0 F_cur h' vs' ∧
    h'.cur_level.toNat < h.cur_level.toNat

@[expose] public def reasonsM6CallSpecWith (exactHdr : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (extraArgs rs : List Ty)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec (i64 :: extraArgs) rs :=
  fun args m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (mrk : List (BitVec 8))
      (lvl rsns tmp ar ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      AnalyzeReasonsBounds args.1 h ext mrk lvl rsns tmp ar ws1 ∧
      (AnalyzeReasonsMem args.1 h ext mrk lvl rsns tmp ar ws1 ⋆ F args.1 h ⋆ R) m ∧
      ∀ (r : Tup Val rs) (h' : FullHdr) (ext' : List (BitVec 64)) (m' : Mem 64),
        reasonsCallHdrRel exactHdr h h' → M6Geom args.1 ext' → ExtRel ext ext' →
        (AnalyzeReasonsMem args.1 h' ext' mrk lvl rsns tmp ar ws1 ⋆ F args.1 h' ⋆ R) m' → Q r m'

@[expose] public def reasonsCallSpecWith (exactHdr : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (mrk : List (BitVec 8))
      (lvl rsns tmp ar ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1 ∧
      (AnalyzeReasonsMem hp h ext mrk lvl rsns tmp ar ws1 ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (mcl' : BitVec 64) (ext' : List (BitVec 64))
        (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
        reasonsOutHdrRel exactHdr h h' mcl' →
        AnalyzeReasonsPostRel ExtRel hp h ext ext' mrk mrk' ws1 ws1' mcl' →
        (AnalyzeReasonsMem hp h' ext' mrk' lvl rsns tmp ar ws1' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def restoreBumpCallSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64, .bool] [] :=
  fun (hp, _allow_reasons, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      RestoreBumpPre hp h ext vs ∧
      (RestoreBumpMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpPostRel ExtRel hp h h' ext ext' vs vs' →
        (RestoreBumpMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def restoreResetSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ RestoreBumpLengthsOk h vs ∧
      (RestoreBumpMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
        let h' := h.set_min_clr_len 0#64
        let vs' := { vs with mark := mrk' }
        mrk'.length = h.max_vars.toNat →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) →
        (AnaMarksCov h vs.mark vs.work_stk1 → MrkZero h mrk') →
        (RestoreBumpMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def failedLitCallSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (P_w : List (List Nat) → FullHdr → List (BitVec 32) → Prop := fun _ _ _ => True)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      FailedLitPre F0 F_cur cut hp h ext vs ∧ P_w F_cur h vs.arena ∧
      (FailedLitMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
        (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

@[expose] public def flResetSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ FailedLitLengthsOk h vs ∧
      (FailedLitMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
        let h' := h.set_min_clr_len 0#64
        let vs' := { vs with mark := mrk' }
        mrk'.length = h.max_vars.toNat →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) →
        (AnaMarksCov h vs.mark vs.work_stk1 → MrkZero h mrk') →
        (FailedLitMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def flBumpSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64, .bool] [] :=
  fun (hp, allow_reasons, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ FailedLitLengthsOk h vs ∧ BumpPre allow_reasons h vs ∧
      (FailedLitMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        BumpPost allow_reasons hp h h' ext ext' vs vs' ExtRel →
        FailedLitLengthsOk h' vs' →
        vs'.trail = vs.trail → vs'.trail_pos = vs.trail_pos →
        vs'.frame_trail = vs.frame_trail → vs'.frame_dec = vs.frame_dec →
        (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def flBacktrack0SpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (P_w : List (List Nat) → FullHdr → List (BitVec 32) → Prop := fun _ _ _ => True) :
    Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ FailedLitLengthsOk h vs ∧ FailedLitOtfsCoreInvW F0 F_cur h vs ∧
      FrameDecOk h vs.frame_dec ∧ P_w F_cur h vs.arena ∧
      0 < h.cur_level.toNat ∧ target_lvl = 0#64 ∧
      (FailedLitMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BtAfterConfl0Post F0 F_cur h h' vs vs' →
        (FailedLitMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def flAssign0SpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ FailedLitLengthsOk h vs ∧ alvl = 0#32 ∧
      lit.toNat / 2 < h.cur_vars.toNat ∧ h.trail_end.toNat < h.max_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      (FailedLitMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (flags' qp' qn' hp' ps' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        qp'.length = h.max_vars.toNat → qn'.length = h.max_vars.toNat →
        hp'.length = h.max_vars.toNat → ps'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' : FullHdr :=
          { h with trail_end := h.trail_end + 1#64, unassigned := unass',
                   unflushed := unfl', q_search_idx := qsi', q_search_stamp := qss',
                   q_first := qf', q_last := ql', heap_len := hl' }
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags'
            level := vs.level.set v 0#32
            reason := vs.reason.set v 0xFFFFFFFF#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
            phases := phases'
            q_prev := qp'
            q_next := qn'
            heap := hp'
            pos := ps' }
        (FailedLitMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def flHdrVoidSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (extraArgs : List Ty) : Spec (i64 :: extraArgs) [] :=
  fun args m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom args.1 ext ∧ FailedLitLengthsOk h vs ∧
      (FailedLitMem args.1 h ext vs ⋆ F args.1 h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → h'.min_clr_len = h.min_clr_len →
        FailedLitLengthsOk h' vs' →
        vs'.values = vs.values → vs'.mark = vs.mark → vs'.level = vs.level →
        vs'.reason = vs.reason → vs'.trail = vs.trail → vs'.trail_pos = vs.trail_pos →
        vs'.frame_trail = vs.frame_trail → vs'.frame_dec = vs.frame_dec →
        vs'.arena = vs.arena →
        (FailedLitMem args.1 h' ext vs' ⋆ F args.1 h' ⋆ R) m' → Q () m'

@[expose] public def analyzeCallSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzePre F0 F_cur hp h ext vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        AnalyzePost F0 F_cur hp h h' ext' vs vs' r →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

@[expose] public def analyzeCoreCallSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzePre F0 F_cur hp h ext vs ∧
      0 < h.cur_level.toNat ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        AnalyzePost F0 F_cur hp h h' ext' vs vs' r →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

@[expose] public def acOneLitSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeCutInvW F0 F_cur cut hp h ext vs ∧ SparseWatchLargePairs0 h vs ∧
      LearnConflictOkCut F_cur cut h vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 20#64 → F0.Unsat ∧ AnalyzeOtfsInvW F0 F_cur hp h' ext vs' ∧
          h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.dense_mode = h.dense_mode) →
        (r = 1#64 → AnalyzeSparseInvW F0 F_cur hp h' ext vs' ∧
          h'.cur_level.toNat < h.cur_level.toNat) →
        (r = 2#64 → AnalyzeOtfsInvW F0 F_cur hp h' ext vs') →
        (r = 0#64 → ∃ cut' ≤ h'.trail_end.toNat,
          AnalyzeCutInvW F0 F_cur cut' hp h' ext vs' ∧ 0 < h'.cur_level.toNat ∧
          h'.cur_level.toNat ≤ h.cur_level.toNat ∧ LearnConflictOkCut F_cur cut' h' vs' ∧
          (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs')) →
        (AnalyzeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

@[expose] public def acFailedLitSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeCutInvW F0 F_cur cut hp h ext vs ∧
      0 < h.cur_level.toNat ∧ LearnConflictOkCut F_cur cut h vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        AnalyzePost F0 F_cur hp h h' ext' vs vs' r →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

@[expose] public def acTierLimitsSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeCutInvW F0 F_cur cut hp h ext vs ∧ LearnConflictOkCut F_cur cut h vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → h'.min_clr_len = h.min_clr_len →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.arena = vs.arena → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        AnalyzeCutInvW F0 F_cur cut hp h' ext' vs' →
        LearnConflictOkCut F_cur cut h' vs' →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def acRestoreBumpSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool] [] :=
  fun (hp, _allow_reasons, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeCutInvW F0 F_cur cut hp h ext vs ∧ LearnConflictOkCut F_cur cut h vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.arena = vs.arena → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        AnalyzeCutInvW F0 F_cur cut hp h' ext' vs' →
        LearnConflictOkCut F_cur cut h' vs' →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def acReasonsSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeOtfsInvW F0 F_cur hp h ext vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpHdrFrame h h' →
        vs'.values = vs.values → vs'.level = vs.level → vs'.tmp_lits = vs.tmp_lits →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' →
        (h.probing = 0#64 → h'.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
          ∀ k < h'.min_clr_len.toNat, (vs'.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def acHdrVoidSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (extraArgs : List Ty) : Spec (i64 :: extraArgs) [] :=
  fun args m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeOtfsInvW F0 F_cur args.1 h ext vs ∧
      (AnalyzeMem args.1 h ext vs ⋆ F args.1 h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → h'.min_clr_len = h.min_clr_len →
        vs'.values = vs.values → vs'.level = vs.level → vs'.tmp_lits = vs.tmp_lits →
        vs'.work_stk1 = vs.work_stk1 → vs'.glue_used[23]? = vs.glue_used[23]? →
        AnalyzeOtfsInvW F0 F_cur args.1 h' ext vs' →
        (AnalyzeMem args.1 h' ext vs' ⋆ F args.1 h' ⋆ R) m' → Q () m'

@[expose] public def acLearnSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeOtfsInvW F0 F_cur hp h ext vs ∧
      0 < h.cur_level.toNat ∧
      1 ≤ h.tmp_len.toNat ∧ h.tmp_len.toNat ≤ h.cur_vars.toNat ∧
      ((vs.tmp_lits.take h.tmp_len.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ k < h.tmp_len.toNat, let l := (vs.tmp_lits[k]?.getD 0#32).toNat
        l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ k, 1 ≤ k → k < h.tmp_len.toNat →
        let lv := (vs.level[(vs.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
        0 < lv ∧ lv < h.cur_level.toNat) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs.tmp_lits.take h.tmp_len.toNat).map BitVec.toNat)) ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        h'.probing = h.probing → h'.min_clr_len = h.min_clr_len →
        vs'.work_stk1 = vs.work_stk1 → vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 20#64 → F0.Unsat ∧ AnalyzeSparseInvW F0 F_cur hp h' ext' vs' ∧
          h'.cur_level.toNat < h.cur_level.toNat) →
        (r = 0#64 → AnalyzeSparseInvW F0 F_cur hp h' ext' vs') →
        (r = 1#64 → AnalyzeSparseInvW F0 F_cur hp h' ext' vs' ∧
          h'.cur_level.toNat < h.cur_level.toNat) →
        (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

@[expose] public def acBumpFalseSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool] [] :=
  fun (hp, allow_reasons, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      allow_reasons = false ∧
      AnalyzeSparseInvW F0 F_cur hp h ext vs ∧
      h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
      (∀ k < h.min_clr_len.toNat, (vs.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        RestoreBumpHdrFrame h h' → h'.min_clr_len = h.min_clr_len →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        AnalyzeSparseInvW F0 F_cur hp h' ext vs' →
        (AnalyzeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def acResetSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzeSparseInvW F0 F_cur hp h ext vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
        let h' := h.set_min_clr_len 0#64
        let vs' := { vs with mark := mrk' }
        AnalyzeSparseInvW F0 F_cur hp h' ext vs' →
        (AnalyzeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

@[expose] public def acDrUpdateSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ AnalyzeLengthsOk h vs ∧
      (AnalyzeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' →
        (AnalyzeMem hp h ext' vs ⋆ F hp h ⋆ R) m' → Q () m'

/-! ## 3. `patchArrVals` & Group A/B/C Pure-Spec Bridges -/

@[expose] public def patchArrVals (tags : List ArrayFieldTag) (vs vs' : ArrVals) : ArrVals where
  values := if .values ∈ tags then vs'.values else vs.values
  lit_mark := if .lit_mark ∈ tags then vs'.lit_mark else vs.lit_mark
  mark := if .mark ∈ tags then vs'.mark else vs.mark
  flags := if .flags ∈ tags then vs'.flags else vs.flags
  level := if .level ∈ tags then vs'.level else vs.level
  reason := if .reason ∈ tags then vs'.reason else vs.reason
  trail := if .trail ∈ tags then vs'.trail else vs.trail
  trail_pos := if .trail_pos ∈ tags then vs'.trail_pos else vs.trail_pos
  tmp_lits := if .tmp_lits ∈ tags then vs'.tmp_lits else vs.tmp_lits
  min_clr := if .min_clr ∈ tags then vs'.min_clr else vs.min_clr
  frame_trail := if .frame_trail ∈ tags then vs'.frame_trail else vs.frame_trail
  frame_dec := if .frame_dec ∈ tags then vs'.frame_dec else vs.frame_dec
  watch_vec := if .watch_vec ∈ tags then vs'.watch_vec else vs.watch_vec
  repr := if .repr ∈ tags then vs'.repr else vs.repr
  min_stk := if .min_stk ∈ tags then vs'.min_stk else vs.min_stk
  arena := if .arena ∈ tags then vs'.arena else vs.arena
  watch_stk := if .watch_stk ∈ tags then vs'.watch_stk else vs.watch_stk
  walk_vals := if .walk_vals ∈ tags then vs'.walk_vals else vs.walk_vals
  phases := if .phases ∈ tags then vs'.phases else vs.phases
  phases_target := if .phases_target ∈ tags then vs'.phases_target else vs.phases_target
  phases_best := if .phases_best ∈ tags then vs'.phases_best else vs.phases_best
  walk_best := if .walk_best ∈ tags then vs'.walk_best else vs.walk_best
  heap := if .heap ∈ tags then vs'.heap else vs.heap
  pos := if .pos ∈ tags then vs'.pos else vs.pos
  shrink_stk := if .shrink_stk ∈ tags then vs'.shrink_stk else vs.shrink_stk
  q_prev := if .q_prev ∈ tags then vs'.q_prev else vs.q_prev
  q_next := if .q_next ∈ tags then vs'.q_next else vs.q_next
  q_stamp := if .q_stamp ∈ tags then vs'.q_stamp else vs.q_stamp
  wsort := if .wsort ∈ tags then vs'.wsort else vs.wsort
  work_stk1 := if .work_stk1 ∈ tags then vs'.work_stk1 else vs.work_stk1
  work_stk2 := if .work_stk2 ∈ tags then vs'.work_stk2 else vs.work_stk2
  tarjan_mark := if .tarjan_mark ∈ tags then vs'.tarjan_mark else vs.tarjan_mark
  tarjan_reach := if .tarjan_reach ∈ tags then vs'.tarjan_reach else vs.tarjan_reach
  score := if .score ∈ tags then vs'.score else vs.score
  sim_sig := if .sim_sig ∈ tags then vs'.sim_sig else vs.sim_sig
  glue_used := if .glue_used ∈ tags then vs'.glue_used else vs.glue_used
  last_learned := if .last_learned ∈ tags then vs'.last_learned else vs.last_learned
  delayed := if .delayed ∈ tags then vs'.delayed else vs.delayed
  red_refs := if .red_refs ∈ tags then vs'.red_refs else vs.red_refs
  extend_stk := if .extend_stk ∈ tags then vs'.extend_stk else vs.extend_stk
  scratch_buf := if .scratch_buf ∈ tags then vs'.scratch_buf else vs.scratch_buf

public theorem patchArrVals_in (tags : List ArrayFieldTag) (vs vs' : ArrVals) :
    ∀ a ∈ tags, (patchArrVals tags vs vs').get a = vs'.get a := by
  intro a ha; cases a <;> (simp only [patchArrVals, ArrVals.get, ha, ↓reduceIte]; rfl)

public theorem patchArrVals_out (tags : List ArrayFieldTag) (vs vs' : ArrVals) :
    ∀ a ∉ tags, (patchArrVals tags vs vs').get a = vs.get a := by
  intro a ha; cases a <;> (simp only [patchArrVals, ArrVals.get, ha, ↓reduceIte]; rfl)

public theorem eq_len {α : Type} {xs ys : List α} {n : Nat}
    (h1 : xs = ys) (h2 : ys.length = n) : xs.length = n :=
  h1 ▸ h2

public theorem reasonsM6CallSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ea rs : List Ty} :
    (reasonsM6CallSpecWith true F ea rs).Le (m6DelayW2aSpec ea rs) := by
  intro args m Q X ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hb, hm, hQ⟩
  dsimp only [AnalyzeReasonsMem] at hm
  refine ⟨h, ext, (array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1) ⋆ F args.1 h ⋆ R,
    hb.m6, by simpa only [sep_assoc] using hm, fun r ext' m' hm6 hw2a hm' =>
      hQ r h ext' m' rfl hm6 hw2a
        (by dsimp only [AnalyzeReasonsMem]; simpa only [sep_assoc] using hm')⟩

public theorem analyzeReasonsSpec_le_framed :
    Spec.Analyze.analyzeReasonsSpec.Le (reasonsCallSpecWith true analyzeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hpre, hm, hQ⟩
  refine ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hpre,
    by simpa only [analyzeEmpFrame, sep_emp] using hm, ?_⟩
  rintro h' mcl' ext' mrk' ws1' m' ⟨ticks', rfl⟩ hpst hm'
  exact hQ mcl' ticks' ext' mrk' ws1' m'
    ⟨hpst.m6, hpst.ext_w2a, hpst.mrk_len, hpst.ws1_len, hpst.mcl_le, hpst.mrk_zero,
     hpst.probing_zero, hpst.probing_nz⟩
    (by simpa only [analyzeEmpFrame, sep_emp] using hm')

public theorem restoreBumpSpec_le_framed :
    Spec.Analyze.restoreBumpAnaModeSpec.Le (restoreBumpCallSpecWith analyzeEmpFrame) := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hpre, hm, hQ⟩
  refine ⟨h, ext, vs, R, hpre, by simpa only [analyzeEmpFrame, sep_emp] using hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  exact hQ h' ext' vs' m'
    ⟨hpst.hdr, hpst.m6, hpst.ext_w2a, hpst.lengths, hpst.values_eq, hpst.flags_eq, hpst.level_eq,
     hpst.reason_eq, hpst.tmp_lits_eq, hpst.arena_eq, hpst.mrk_zero, hpst.probing_zero,
     hpst.probing_nz⟩
    (by simpa only [analyzeEmpFrame, sep_emp] using hm')

public theorem restoreResetSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h') :
    (restoreResetSpecWith F).Le resetAnalyzedSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hl, hm, hQ⟩
  rw [restoreBumpMem_carve_reset] at hm
  refine ⟨h, vs.mark, vs.work_stk1,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h restoreResetRestTags vs) ⋆ F hp h ⋆ R,
    hl.max_vars_lt, hl.cur_vars_le, hl.min_clr_len_le, hl.mark_len, hl.work_stk1_len,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro mrk' m' hml hpres hcov hm'
  let h' := h.set_min_clr_len 0#64
  let vs' := { vs with mark := mrk' }
  have hrest : ArrSet h' restoreResetRestTags vs' = ArrSet h restoreResetRestTags vs := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
    exact ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ mrk' m' hml hpres hcov ?_
  rw [restoreBumpMem_carve_reset, hrest, ← hF hp h h' ⟨rfl, rfl, rfl⟩]
  simpa only [h', vs', FullHdr.set_min_clr_len, sep_assoc] using hm'

public theorem failedLitSpec_le_framed :
    Spec.Analyze.anaFailedLitSpec.Le (failedLitCallSpecWith analyzeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hpre, hm, hQ⟩
  refine ⟨F0, F_cur, cut, h, ext, vs, R, hpre, trivial,
    by simpa only [analyzeEmpFrame, sep_emp] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  exact hQ r h' ext' vs' m'
    ⟨hpst.cfg_eq, hpst.m6, hpst.ext_w2a, hpst.lengths, hpst.ret_cases, hpst.cur_vars_eq,
     hpst.arena_len_eq, hpst.wlen_eq, hpst.fuel_eq, hpst.probing_eq, hpst.dense_mode_eq,
     hpst.oom_eq, hpst.extend_len_eq, hpst.arena_eq, hpst.frame_dec_eq, hpst.mrk_zero,
     hpst.cur_level_le, hpst.on_20, hpst.on_0, hpst.on_1⟩
    (by simpa only [analyzeEmpFrame, sep_emp] using hm')

public theorem flResetSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen → F hp h = F hp h') :
    (flResetSpecWith F).Le resetAnalyzedSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hl, hm, hQ⟩
  rw [failedLitMem_carve_reset] at hm
  refine ⟨h, vs.mark, vs.work_stk1,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitResetRestTags vs) ⋆ F hp h ⋆ R,
    hl.max_vars_lt, hl.cur_vars_le, hl.min_clr_len_le, hl.mark_len, hl.work_stk1_len,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro mrk' m' hml hpres hcov hm'
  let h' := h.set_min_clr_len 0#64
  let vs' := { vs with mark := mrk' }
  have hrest : ArrSet h' failedLitResetRestTags vs' = ArrSet h failedLitResetRestTags vs := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
    exact ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ mrk' m' hml hpres hcov ?_
  rw [failedLitMem_carve_reset, hrest, ← hF hp h h' rfl rfl rfl]
  simpa only [h', vs', FullHdr.set_min_clr_len, sep_assoc] using hm'

public theorem flBumpSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen → F hp h = F hp h') :
    (flBumpSpecWith F).Le bumpAnalyzedSpec := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hl, hbp, hm, hQ⟩
  rw [failedLitMem_carve_bump] at hm
  refine ⟨h, ext, vs, ArrSet h failedLitBumpRestTags vs ⋆ F hp h ⋆ R,
    hm6, hl.toRestoreBumpLengthsOk, hbp,
    by simpa only [analyzeEmpFrame, sep_emp, sep_assoc] using hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  let vs'' := patchArrVals restoreBumpArrays vs vs'
  have hin := patchArrVals_in restoreBumpArrays vs vs'
  have hout := patchArrVals_out restoreBumpArrays vs vs'
  have hrb_eq : ArrSet h' restoreBumpArrays vs'' = ArrSet h' restoreBumpArrays vs' :=
    ArrSet.congr_vals hin
  have hrest_eq : ArrSet h' failedLitBumpRestTags vs'' = ArrSet h failedLitBumpRestTags vs := by
    rw [ArrSet.congr_hdr hpst.hdr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [failedLitBumpRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hpst.hdr.core
  have hwl : h'.wlen = h.wlen := congrArg CoreHdrExceptMcl.wlen hpst.hdr.core
  have hmk_eq : vs''.mark = vs'.mark := hin .mark (by decide)
  have hws1_eq : vs''.work_stk1 = vs'.work_stk1 := hin .work_stk1 (by decide)
  have hpst'' : BumpPost ar hp h h' ext ext' vs vs'' :=
    { hdr := hpst.hdr, m6 := hpst.m6, ext_w2a := hpst.ext_w2a
      lengths := by
        have hlen := hpst.lengths
        exact ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.scratch_cap_lt, hlen.cur_vars_le,
          hlen.arena_len_le, hlen.tmp_len_le, hlen.min_clr_len_le,
          eq_len (hin .values (by decide)) hlen.values_len,
          eq_len (hin .mark (by decide)) hlen.mark_len,
          eq_len (hin .flags (by decide)) hlen.flags_len,
          eq_len (hin .level (by decide)) hlen.level_len,
          eq_len (hin .reason (by decide)) hlen.reason_len,
          eq_len (hin .tmp_lits (by decide)) hlen.tmp_lits_len,
          eq_len (hin .repr (by decide)) hlen.repr_len,
          eq_len (hin .arena (by decide)) hlen.arena_len_arr,
          eq_len (hin .heap (by decide)) hlen.heap_len_arr,
          eq_len (hin .pos (by decide)) hlen.pos_len,
          eq_len (hin .q_prev (by decide)) hlen.q_prev_len,
          eq_len (hin .q_next (by decide)) hlen.q_next_len,
          eq_len (hin .q_stamp (by decide)) hlen.q_stamp_len,
          eq_len (hin .wsort (by decide)) hlen.wsort_len,
          eq_len (hin .work_stk1 (by decide)) hlen.work_stk1_len,
          eq_len (hin .score (by decide)) hlen.score_len,
          eq_len (hin .scratch_buf (by decide)) hlen.scratch_buf_len⟩
      values_eq := (hin .values (by decide)).trans hpst.values_eq
      flags_eq := (hin .flags (by decide)).trans hpst.flags_eq
      level_eq := (hin .level (by decide)).trans hpst.level_eq
      reason_eq := (hin .reason (by decide)).trans hpst.reason_eq
      tmp_lits_eq := (hin .tmp_lits (by decide)).trans hpst.tmp_lits_eq
      arena_eq := (hin .arena (by decide)).trans hpst.arena_eq
      cov_pres := fun hc => by rw [hmk_eq, hws1_eq]; exact hpst.cov_pres hc
      no_reasons := fun hnr => by rw [hmk_eq, hws1_eq]; exact hpst.no_reasons hnr }
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.hdr.cfg
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hpst.hdr.core
  have hpr : h'.propagated = h.propagated := congrArg CoreHdrExceptMcl.propagated hpst.hdr.core
  have hfl_len : FailedLitLengthsOk h' vs'' :=
    { toRestoreBumpLengthsOk := hpst''.lengths
      trail_end_le := by rw [hte, hcv]; exact hl.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hl.propagated_le
      trail_len := eq_len (hout .trail (by decide)) (hmv.symm ▸ hl.trail_len)
      trail_pos_len := eq_len (hout .trail_pos (by decide)) (hmv.symm ▸ hl.trail_pos_len)
      frame_trail_len := eq_len (hout .frame_trail (by decide)) (hmv.symm ▸ hl.frame_trail_len)
      frame_dec_len := eq_len (hout .frame_dec (by decide)) (hmv.symm ▸ hl.frame_dec_len)
      phases_len := eq_len (hout .phases (by decide)) (hmv.symm ▸ hl.phases_len)
      phases_target_len := eq_len (hout .phases_target (by decide))
        (hmv.symm ▸ hl.phases_target_len)
      phases_best_len := eq_len (hout .phases_best (by decide)) (hmv.symm ▸ hl.phases_best_len) }
  refine hQ h' ext' vs'' m' hpst'' hfl_len (hout .trail (by decide)) (hout .trail_pos (by decide))
    (hout .frame_trail (by decide)) (hout .frame_dec (by decide)) ?_
  rw [failedLitMem_carve_bump, ← hF hp h h' hpst.hdr.cfg hcv hwl]
  dsimp only [RestoreBumpMem] at hm' ⊢
  rw [hrb_eq, hrest_eq]
  simpa only [analyzeEmpFrame, sep_emp, sep_assoc] using hm'

public theorem flBacktrack0SpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen → F hp h = F hp h') :
    (flBacktrack0SpecWith F).Le btAfterConfl0Spec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, _, hl, hc, _, _, hpos, htl0, hm, hQ⟩
  rw [failedLitMem_carve_backtrack] at hm
  refine ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitBtRestTags vs) ⋆ F hp h ⋆ R,
    hl, hc, hpos, htl0, by simpa only [sep_assoc] using hm, ?_⟩
  intro h' vs' m' hpst hm'
  have hrest_eq : ArrSet h' failedLitBtRestTags vs' = ArrSet h failedLitBtRestTags vs := by
    rw [ArrSet.congr_hdr hpst.cfg_eq.symm]
    exact ArrSet.congr_vals fun a ha => hpst.unowned_eq a (by
      simp only [failedLitBtRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  refine hQ h' vs' m' hpst ?_
  rw [failedLitMem_carve_backtrack, hrest_eq,
    ← hF hp h h' hpst.cfg_eq hpst.cur_vars_eq hpst.wlen_eq]
  simpa only [sep_assoc] using hm'

private theorem nodup_map_div2_of_inj {trl : List (BitVec 32)} {n : Nat}
    (hn : n ≤ trl.length)
    (hinj : ∀ i j, i < n → j < n →
      (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j) :
    ((trl.take n).map (fun l => l.toNat / 2)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hlen : ((trl.take n).map (fun l => l.toNat / 2)).length = n := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hn]
  have hi' : i < n := hlen ▸ hi
  have hj' : j < n := hlen ▸ hj
  simp only [List.getElem_map, List.getElem_take] at heq
  have hi_l : i < trl.length := by omega
  have hj_l : j < trl.length := by omega
  have h1 : (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 := by
    simpa [List.getElem?_eq_getElem hi_l, List.getElem?_eq_getElem hj_l] using heq
  have := hinj i j hi' hj' h1
  omega

private theorem inj_of_nodup_map_div2 {trl : List (BitVec 32)} {n : Nat}
    (hn : n ≤ trl.length)
    (hnd : ((trl.take n).map (fun l => l.toNat / 2)).Nodup) :
    ∀ i j, i < n → j < n →
      (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j := by
  have hpw := List.pairwise_iff_getElem.mp hnd
  have hlen : ((trl.take n).map (fun l => l.toNat / 2)).length = n := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hn]
  intro i j hi hj heq
  by_cases hij : i = j
  · exact hij
  · have hi_l : i < trl.length := by omega
    have hj_l : j < trl.length := by omega
    simp only [List.getElem?_eq_getElem hi_l, List.getElem?_eq_getElem hj_l,
      Option.getD_some] at heq
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have h := hpw i j (by omega) (by omega) hlt
      simp only [List.getElem_map, List.getElem_take] at h
      exact absurd heq h
    · have h := hpw j i (by omega) (by omega) hgt
      simp only [List.getElem_map, List.getElem_take] at h
      exact absurd heq.symm h

public theorem flBacktrack0SpecWith_of_rawSpec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen → F hp h = F hp h') :
    (flBacktrack0SpecWith F).Le Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, _, hl, hc, _, _, hpos, htl0, hm, hQ⟩
  rw [failedLitMem_carve_backtrackRaw] at hm
  have hmv_lt := hl.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hl.cur_vars_le
  have hte_le := hl.trail_end_le
  have hok : Spec.Backtrack.BacktrackRawOk h vs.values vs.flags vs.level vs.reason vs.trail
      vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score tl :=
    { cur_vars_le := hcv_le
      max_vars_lt := by omega
      trail_end_le := hte_le
      target_lvl_lt := fun hlt => by
        have hcl_le := hc.cur_level_le
        rw [hl.frame_trail_len]; omega
      vals_len := by rw [hl.values_len]; omega
      fl_len := by rw [hl.flags_len]; omega
      lvl_len := by rw [hl.level_len]; omega
      rsns_len := by rw [hl.reason_len]; omega
      trl_len := by rw [hl.trail_len]; omega
      tpos_len := by rw [hl.trail_pos_len]; omega
      qs_len := by rw [hl.q_stamp_len]; omega
      hp_len := by rw [hl.heap_len_arr]; omega
      ps_len := by rw [hl.pos_len]; omega
      sc_len := by rw [hl.score_len]; omega }
  refine ⟨h, vs.values, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, vs.q_stamp,
    vs.frame_trail, vs.heap, vs.pos, vs.score,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitBtRawRestTags vs) ⋆ F hp h ⋆ R,
    hok, by simpa only [sep_assoc] using hm, ?_⟩
  have hnot : ¬ (h.cur_level.toNat ≤ tl.toNat) := by rw [htl0]; exact Nat.not_le_of_gt hpos
  rw [ite_eq_right hnot]
  intro hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' m'
  dsimp only
  intro hraw hm'
  let h' := Spec.Backtrack.backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' tl
  let vs' : ArrVals :=
    { vs with
      values := vals', level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
      heap := hp', pos := ps' }
  have hcfg' : h.CfgEq h' := by cases h; rfl
  have hinv0 : Spec.Backtrack.BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos
      vs.frame_trail :=
    ⟨hc.trail_lits_lt,
     nodup_map_div2_of_inj (by rw [hl.trail_len]; omega) hc.trail_vars_nodup,
     hc.vals_domain, hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le,
     hc.trail_pos_inv, hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt⟩
  rcases hraw with ⟨hvl, hll, hrl, htl_len, htpl, hhpl, hpsl, htele, hprople, _, _, _, _,
    hrsn_le0, hpost⟩
  obtain ⟨hinv', _, _, hvals_eq, _, _⟩ := hpost hinv0
  have hcl' : h'.cur_level = 0#64 := htl0
  have hcl0 : h'.cur_level.toNat = 0 := by rw [hcl']; rfl
  have hcv' : h'.cur_vars = h.cur_vars := rfl
  have hmv' : h'.max_vars = h.max_vars := rfl
  have hte' : h'.trail_end = te' := rfl
  have hal' : h'.arena_len = h.arena_len := rfl
  have hwl' : h'.wlen = h.wlen := rfl
  have hvl0_old : ∀ l < 2 * h.cur_vars.toNat, vals'[l]?.getD 0#8 = 1#8 →
      (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 1#8 := by
    intro l hl_lt hv1
    have hve := hvals_eq l hl_lt
    rw [htl0] at hve
    by_cases h0 : (vs.level[l / 2]?.getD 0#32).toNat ≤ (0#64 : BitVec 64).toNat
    · rw [ite_eq_left h0] at hve
      exact ⟨Nat.le_zero.mp h0, hve.symm.trans hv1⟩
    · rw [ite_eq_right h0] at hve
      rw [hve] at hv1; cases hv1
  have hvl0_rsn : ∀ l < 2 * h'.cur_vars.toNat, vs'.values[l]?.getD 0#8 = 1#8 →
      (vs'.level[l / 2]?.getD 0#32).toNat = 0 →
      vs'.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro l hl_lt hv1 _
    rw [hcv'] at hl_lt
    obtain ⟨hl0, hv_old⟩ := hvl0_old l hl_lt hv1
    have hr_eq := hrsn_le0 (l / 2) (by omega) (by rw [htl0]; exact Nat.le_of_eq hl0)
    exact hr_eq.trans (hc.vals_level0_rsn_none l hl_lt hv_old hl0)
  have htrl_rsn_none : ∀ idx < h'.trail_end.toNat,
      vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro idx hidx
    have hlt := hinv'.trail_lits_lt idx hidx
    have hvt := hinv'.trail_vals_true idx hidx
    have hlv := hinv'.vals_lvl_le _ hlt hvt
    rw [hcl'] at hlv
    exact hvl0_rsn _ hlt hvt (Nat.le_zero.mp hlv)
  have hlen' : FailedLitLengthsOk h' vs' :=
    { max_vars_lt := hl.max_vars_lt
      arena_cap_lt := hl.arena_cap_lt
      scratch_cap_lt := hl.scratch_cap_lt
      cur_vars_le := hcv_le
      arena_len_le := hl.arena_len_le
      tmp_len_le := hl.tmp_len_le
      min_clr_len_le := hl.min_clr_len_le
      values_len := hvl.trans hl.values_len
      mark_len := hl.mark_len
      flags_len := hl.flags_len
      level_len := hll.trans hl.level_len
      reason_len := hrl.trans hl.reason_len
      tmp_lits_len := hl.tmp_lits_len
      repr_len := hl.repr_len
      arena_len_arr := hl.arena_len_arr
      heap_len_arr := hhpl.trans hl.heap_len_arr
      pos_len := hpsl.trans hl.pos_len
      q_prev_len := hl.q_prev_len
      q_next_len := hl.q_next_len
      q_stamp_len := hl.q_stamp_len
      wsort_len := hl.wsort_len
      work_stk1_len := hl.work_stk1_len
      score_len := hl.score_len
      scratch_buf_len := hl.scratch_buf_len
      trail_end_le := Nat.le_trans htele hte_le
      propagated_le := hprople
      trail_len := htl_len.trans hl.trail_len
      trail_pos_len := htpl.trans hl.trail_pos_len
      frame_trail_len := hl.frame_trail_len
      frame_dec_len := hl.frame_dec_len
      phases_len := hl.phases_len
      phases_target_len := hl.phases_target_len
      phases_best_len := hl.phases_best_len }
  have hcore' : FailedLitSparseCoreInvW F0 F_cur h' vs' :=
    { ext_sound := hc.ext_sound
      inconsistent_sound := hc.inconsistent_sound
      dense_zero := hc.dense_zero
      arena := arenaClausesInv_congr_hdr (h := h) (h' := h') hcv' hal' hc.arena
      cur_level_le := by rw [hcl']; exact Nat.zero_le _
      trail_lits_lt := hinv'.trail_lits_lt
      trail_vars_nodup :=
        inj_of_nodup_map_div2 (by
          have h1 := hlen'.trail_len; have h2 := hlen'.trail_end_le; have h3 := hlen'.cur_vars_le
          omega)
          hinv'.trail_vars_nodup
      vals_domain := hinv'.vals_domain
      vals_neg_iff := hinv'.vals_neg_iff
      trail_vals_true := hinv'.trail_vals_true
      vals_pos_on_trail := hinv'.vals_pos_on_trail
      vals_lvl_le := hinv'.vals_lvl_le
      dec_earliest := fun _ j _ hj _ ⟨hpos_lv, _⟩ => by
        have hlt := hinv'.trail_lits_lt j hj
        have hvt := hinv'.trail_vals_true j hj
        have hlv := hinv'.vals_lvl_le _ hlt hvt
        dsimp only [vs'] at hpos_lv
        rw [hcl0] at hlv; omega
      levels_inhabited := fun L h1 hle => by rw [hcl0] at hle; omega
      vals_level0_sound := fun l hl_lt hv1 _ => by
        obtain ⟨hl0, hv_old⟩ := hvl0_old l hl_lt hv1
        exact hc.vals_level0_sound l hl_lt hv_old hl0
      trail_pos_inv := hinv'.trail_pos_inv
      vals_level0_rsn_none := hvl0_rsn
      frame_trail_lt := hinv'.frame_trail_lt
      frame_trail_mono := hinv'.frame_trail_mono
      frame_trail_before_lt := fun L h1 hle => by rw [hcl0] at hle; omega
      reason_inv_below := fun idx hidx _ hne => absurd (htrl_rsn_none idx hidx) hne
      reason_lit_mem_below := fun idx hidx _ hne => absurd (htrl_rsn_none idx hidx) hne
      reason_inv := fun idx hidx hne => absurd (htrl_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (htrl_rsn_none idx hidx) hne }
  have hunowned : ∀ a, a ∉ backtrackArrays → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hrest_eq : ArrSet h' failedLitBtRawRestTags vs' = ArrSet h failedLitBtRawRestTags vs := by
    rw [ArrSet.congr_hdr hcfg'.symm]
    exact ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ h' vs' m'
    ⟨hcfg', hlen', hunowned, hcore', hcl', hcv', hal', hwl', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  rw [failedLitMem_carve_backtrackRaw, hrest_eq, ← hF hp h h' hcfg' hcv' hwl']
  simpa only [h', vs', sep_assoc] using hm'

public theorem flAssign0SpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen → F hp h = F hp h') :
    (flAssign0SpecWith F).Le assignAtLevel0Spec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hl, hal0, hlt, hte, hval0, hm, hQ⟩
  rw [failedLitMem_carve_assign0] at hm
  refine ⟨h, vs, (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitAssign0RestTags vs) ⋆ F hp h ⋆ R,
    hl, hal0, hlt, hte, hval0, by simpa only [sep_assoc] using hm, ?_⟩
  intro flags' qp' qn' hp' ps' phases' unass' unfl' qsi' qss' qf' ql' hl' m'
    hfll hphl hqpl hqnl hhpl hpsl
  dsimp only
  intro hm'
  let v := lit.toNat / 2
  let h' : FullHdr :=
    { h with trail_end := h.trail_end + 1#64, unassigned := unass',
             unflushed := unfl', q_search_idx := qsi', q_search_stamp := qss',
             q_first := qf', q_last := ql', heap_len := hl' }
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags', level := vs.level.set v 0#32, reason := vs.reason.set v 0xFFFFFFFF#32
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32), phases := phases',
      q_prev := qp', q_next := qn', heap := hp', pos := ps' }
  have hrest_eq : ArrSet h' failedLitAssign0RestTags vs' =
      ArrSet h failedLitAssign0RestTags vs := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
    exact ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ flags' qp' qn' hp' ps' phases' unass' unfl' qsi' qss' qf' ql' hl' m'
    hfll hphl hqpl hqnl hhpl hpsl ?_
  rw [failedLitMem_carve_assign0, hrest_eq, ← hF hp h h' rfl rfl rfl]
  simpa only [h', vs', sep_assoc] using hm'

public theorem flHdrVoidSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ea : List Ty}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen → F hp h = F hp h') :
    (flHdrVoidSpecWith F ea).Le (hdrScratchVoidSpec ea) := by
  intro args m Q X ⟨h, ext, vs, R, _, hl, hm, hQ⟩
  dsimp only [FailedLitMem] at hm
  refine ⟨h, (array64 (args.1 - 2304#64) ext ⋆ ArrSet h failedLitArrays vs) ⋆ F args.1 h ⋆ R,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' m' hf hmcl hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have hwl : h'.wlen = h.wlen := congrArg CoreHdrExceptMcl.wlen hf.core
  have hl' := failedLitLengthsOk_congr_hdr hf.cfg hf.core
    (by rw [hmcl, hmv]; exact hl.min_clr_len_le) hl
  refine hQ h' vs m' hf hmcl hl' rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [FailedLitMem]
  rw [ArrSet.congr_hdr hf.cfg.symm, ← hF args.1 h h' hf.cfg hcv hwl]
  simpa only [sep_assoc] using hm'

public theorem analyzeSpec_le_framed :
    Spec.Analyze.analyzeSpec.Le (analyzeCallSpecWith analyzeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hpre, by simpa only [analyzeEmpFrame, sep_emp] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  exact hQ r h' ext' vs' m' hpst (by simpa only [analyzeEmpFrame, sep_emp] using hm')

public theorem analyzeCoreSpec_le_framed :
    Spec.Analyze.analyzeCoreSpec.Le (analyzeCoreCallSpecWith analyzeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hpos, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hpre, hpos, by simpa only [analyzeEmpFrame, sep_emp] using hm,
    ?_⟩
  intro r h' ext' vs' m' hpst hm'
  exact hQ r h' ext' vs' m' hpst (by simpa only [analyzeEmpFrame, sep_emp] using hm')

public theorem acAnalyzeCoreSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (analyzeCoreCallSpecWith F).Le Spec.Analyze.analyzeCoreSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hpos, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, F hp h ⋆ R, hpre, hpos, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  refine hQ r h' ext' vs' m' hpst ?_
  rw [← hF hp h h' hpst.cfg_eq hpst.cur_vars_eq]
  simpa only [sep_assoc] using hm'

public theorem acDrUpdateSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} :
    (acDrUpdateSpecWith F).Le drUpdateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, _, hm, hQ⟩
  dsimp only [AnalyzeMem] at hm
  refine ⟨h, ext, ArrSet h analyzeArrays vs ⋆ F hp h ⋆ R, hm6, by simpa only [sep_assoc] using hm,
    fun ext' m' hm6' hm' =>
      hQ ext' m' hm6' (by dsimp only [AnalyzeMem]; simpa only [sep_assoc] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
