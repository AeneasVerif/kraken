/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_eagerly_subsume_last_learned
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_learn_clause
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce_purge
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseHelpers
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts for `kissat_learn_clause` (`Proofs.Learn.LearnClauseCtx`)

Parameterizes the `8` callees and top-level contract of `kissat_learn_clause` by an extra heap
frame `F : LearnExtraFrame` carried alongside `LearnClauseMem`. Specializing at `learnEmpFrame`
recovers the pure small-footprint `Spec.Learn.learnClauseSpec` proof, while specializing at
`learnExtraFrame c` lets `Proof.Learn.Cert` adapt legacy `FullMem`/`FullM6HdrMem` callees.

Zero `Proof.*` imports, zero `FullMem`, zero hub imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Extra-Frame Type & Framed `learnClauseSpecWith` -/

/-- Extra frame carried alongside `LearnClauseMem` (`emp` for pure small-footprint proofs,
`learnExtraFrame c` for Stage-2a legacy `FullM6HdrMem` certificates). -/
public abbrev LearnExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Header fields preserved across every step of `kissat_learn_clause`. -/
public abbrev LearnFrameInv (h₁ h₂ : FullHdr) : Prop :=
  h₁.CfgEq h₂ ∧ h₂.cur_vars = h₁.cur_vars ∧ h₂.min_clr_len = h₁.min_clr_len

/-- Empty extra frame (`emp`), recovering pure small-footprint `learnClauseSpec`. -/
@[expose] public def learnEmpFrame : LearnExtraFrame := fun _ _ => emp

public theorem learnEmpFrame_inv :
    ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → learnEmpFrame hp h₁ = learnEmpFrame hp h₂ :=
  fun _ _ _ _ => rfl

/-- Framed top-level contract for `kissat_learn_clause`. -/
@[expose] public def learnClauseSpecWith (F : LearnExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClausePre F0 F_cur hp h ext vs ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
        (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q (r, ()) m'

/-! ## 2. Shared Postcondition Packages for `reduce`/`reduce_purge`, `new_clause`, `eager_sub` -/

/-- Shared postcondition of `kissat_reduce (force = true)` and `kissat_reduce_purge` on
`LearnClauseMem`. -/
public structure LearnReducePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  sparse : LearnClauseSparseInvW F0 F_cur hp h' ext' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  unsat_of_20 : r = 20#64 → F0.Unsat
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  tmp_eq : vs'.tmp_lits = vs.tmp_lits
  tmp_len_eq : h'.tmp_len = h.tmp_len
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  work_stk1_eq : vs'.work_stk1 = vs.work_stk1
  work_stk2_eq : vs'.work_stk2 = vs.work_stk2
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  trail_pres : 0 < h'.cur_level.toNat →
    h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
    vs'.trail = vs.trail ∧ h'.trail_end = h.trail_end

/-- Postcondition of `kissat_new_clause` (`len ≥ 2`) on `LearnClauseMem`. -/
public structure LearnNewClausePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (len : BitVec 32) (h h' : FullHdr) (ext : List (BitVec 64)) (vs vs' : ArrVals)
    (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  sparse : LearnClauseSparseInvW F0 F_cur hp h' ext vs'
  cur_level_eq : h'.cur_level = h.cur_level
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_eq : h'.fuel = h.fuel
  tmp_eq : vs'.tmp_lits = vs.tmp_lits
  tmp_len_eq : h'.tmp_len = h.tmp_len
  vals_eq : vs'.values = vs.values
  lvl_eq : vs'.level = vs.level
  trl_eq : vs'.trail = vs.trail
  te_eq : h'.trail_end = h.trail_end
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  work_stk1_eq : vs'.work_stk1 = vs.work_stk1
  work_stk2_eq : vs'.work_stk2 = vs.work_stk2
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  ret_bin : len.toNat = 2 → (r = 0xFFFFFFFF#64 ∨ r = 0xFFFFFFFE#64)
  ret_large : 3 ≤ len.toNat →
    (r = 0xFFFFFFFF#64 ∨ r = h.arena_len) ∧
    (r = h.arena_len →
      h'.arena_len.toNat = h.arena_len.toNat + 3 + len.toNat ∧
      h.arena_len.toNat ∈ arenaClauseRefs h' vs'.arena ∧
      arenaClauseGarb vs'.arena h.arena_len.toNat = false ∧
      arenaClauseLits vs'.arena h.arena_len.toNat =
        (vs.tmp_lits.take len.toNat).map BitVec.toNat)

/-- Postcondition of `kissat_eagerly_subsume_last_learned` on `LearnClauseMem`. -/
public structure LearnEsubPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext : List (BitVec 64)) (vs vs' : ArrVals) : Prop where
  cfg_eq : h.CfgEq h'
  sparse : LearnClauseSparseInvW F0 F_cur hp h' ext vs'
  cur_level_eq : h'.cur_level = h.cur_level
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_eq : h'.fuel = h.fuel
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  work_stk1_eq : vs'.work_stk1 = vs.work_stk1
  work_stk2_eq : vs'.work_stk2 = vs.work_stk2
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?

/-! ## 3. Eight Framed Callee Contracts (`LearnClauseMem ⋆ (F hp h ⋆ R)`) -/

/-- Framed `kissat_determine_new_level` callee contract on `LearnClauseMem`. -/
@[expose] public def learnDnlSpecWith (F : LearnExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, jump, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseLengthsOk h vs ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (h.cur_level = 0#64 → r = 0#64) →
        (0 < h.cur_level.toNat → jump.toNat < h.cur_level.toNat →
          jump.toNat ≤ r.toNat ∧ r.toNat < h.cur_level.toNat) →
        (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m' →
        Q (r, ()) m'

/-- Framed `kissat_backtrack_after_conflict` callee contract on `LearnClauseMem`. -/
@[expose] public def learnBtSpecWith (F : LearnExtraFrame) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseOtfsInvW F0 F_cur hp h ext vs ∧
      (target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat) ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (te' prop' cl' unass' ta' ba' hl' qsi' qss' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
        BacktrackPost F0 F_cur h h' vs vs' target_lvl →
        (LearnClauseMem hp h' ext vs' ⋆ (F hp h' ⋆ R)) m' →
        Q () m'

/-- Framed `kissat_assign_at_level` callee contract on `LearnClauseMem`. -/
@[expose] public def learnAsgnSpecWith (F : LearnExtraFrame) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseLengthsOk h vs ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64)
          (flags' qp' qn' hp' ps' : List (BitVec 32)) (phases' : List (BitVec 8))
          (m' : Mem 64),
          flags'.length = h.max_vars.toNat →
          phases'.length = h.max_vars.toNat →
          qp'.length = h.max_vars.toNat →
          qn'.length = h.max_vars.toNat →
          hp'.length = h.max_vars.toNat →
          ps'.length = h.max_vars.toNat →
          (alvl ≠ 0#32 →
            unfl' = h.unflushed ∧ qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp ∧
            qf' = h.q_first ∧ ql' = h.q_last ∧ hl' = h.heap_len ∧
            qp' = vs.q_prev ∧ qn' = vs.q_next ∧ hp' = vs.heap ∧ ps' = vs.pos) →
          let h' := assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl'
          let vs' := assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases'
          (LearnClauseMem hp h' ext vs' ⋆ (F hp h' ⋆ R)) m' →
          Q () m'

/-- Framed `kissat_defrag_vectors` callee contract on `LearnClauseMem`. -/
@[expose] public def learnDefragSpecWith (F : LearnExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseLengthsOk h vs ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchSortLengthsOk h' vs' →
        WatchStackLayout h' wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (LearnClauseMem hp h' ext vs' ⋆ (F hp h' ⋆ R)) m' →
        Q () m'

/-- Framed `kissat_reduce (force = true)` callee contract on `LearnClauseMem`. -/
@[expose] public def learnRedSpecWith (F : LearnExtraFrame) : Spec [i64, .bool] [i64] :=
  fun (hp, force, ()) m Q _ =>
    force = true ∧
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseSparseInvW F0 F_cur hp h ext vs ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LearnReducePost F0 F_cur hp h h' ext' vs vs' r →
        (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q (r, ()) m'

/-- Framed `kissat_reduce_purge` callee contract on `LearnClauseMem`. -/
@[expose] public def learnRedPurgeSpecWith (F : LearnExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseSparseInvW F0 F_cur hp h ext vs ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LearnReducePost F0 F_cur hp h h' ext' vs vs' r →
        (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q (r, ()) m'

/-- Framed `kissat_new_clause` (`len ≥ 2`) callee contract on `LearnClauseMem`. -/
@[expose] public def learnNewClauseSpecWith (F : LearnExtraFrame) :
    Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, len, _glue, red, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseSparseInvW F0 F_cur hp h ext vs ∧
      red = true ∧
      2 ≤ len.toNat ∧ len.toNat ≤ h.max_vars.toNat ∧
      (∀ l ∈ (vs.tmp_lits.take len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat) ∧
      ((vs.tmp_lits.take len.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs.tmp_lits.take len.toNat).map BitVec.toNat)) ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        LearnNewClausePost F0 F_cur hp len h h' ext vs vs' r →
        (LearnClauseMem hp h' ext vs' ⋆ (F hp h' ⋆ R)) m' →
        Q (r, ()) m'

/-- Framed `kissat_eagerly_subsume_last_learned` callee contract on `LearnClauseMem`. -/
@[expose] public def learnEsubSpecWith (F : LearnExtraFrame) : Spec [i64, i64] [] :=
  fun (hp, new_ref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClauseSparseInvW F0 F_cur hp h ext vs ∧
      (∀ k < h.tmp_len.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
      (new_ref.toNat < 0x80000000 → new_ref.toNat ∈ arenaClauseRefs h vs.arena) ∧
      (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        LearnEsubPost F0 F_cur hp h h' ext vs vs' →
        (LearnClauseMem hp h' ext vs' ⋆ (F hp h' ⋆ R)) m' →
        Q () m'

/-! ## 4. Pure Small-Footprint Specializations (`F := learnEmpFrame`) -/

public theorem learnDnl_of_small {Γ : Env}
    (hDnl : ∀ a m Q X, detNewLevelSpec a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X) :
    ∀ a m Q X, learnDnlSpecWith learnEmpFrame a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X := by
  rintro ⟨hp, jump, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hm, hQ⟩
  exact hDnl _ m Q X ⟨h, _, learnMem_focus_hdr hm,
    hQ _ m (fun h0 => by rw [h0, detNewLevel_zero]) (fun hpos hlt => detNewLevel_bounds hpos hlt)
      hm⟩

public theorem learnBt_of_small {Γ : Env}
    (hBt : ∀ a m Q X, backtrackAfterConflictSpec a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X) :
    ∀ a m Q X, learnBtSpecWith learnEmpFrame a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, htl, hm, hQ⟩
  refine hBt _ m Q X ⟨F0, F_cur, h, vs, _, LearnClauseLengthsOk.toBacktrack hinv.lengths,
    hinv.core, htl, learnMem_carve_sub backtrackArrays_subset_learn backtrackArrays_nodup hm,
    fun te' prop' cl' unass' ta' ba' hl' qsi' qss' vs' m' hbt hm' => ?_⟩
  exact hQ te' prop' cl' unass' ta' ba' hl' qsi' qss' vs' m' hbt
    (learnMem_merge_sub backtrackArrays_subset_learn backtrackArrays_nodup rfl hbt.unowned_eq hm')

public theorem learnAsgn_of_small {Γ : Env}
    (hAsgn : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X) :
    ∀ a m Q X, learnAsgnSpecWith learnEmpFrame a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hlen, hm, hQ⟩
  refine hAsgn _ m Q X ⟨h, vs, _, LearnClauseLengthsOk.toAssignLvl hlen,
    learnMem_carve_sub assignLvlArrays_subset_learn assignLvlArrays_nodup hm, ?_⟩
  by_cases hc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hc, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hc, ↓reduceIte] at hQ ⊢
    intro un' unfl' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' ph' m'
      hfl hph hqp hqn hhp hps hpres hm'
    exact hQ un' unfl' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' ph' m'
      hfl hph hqp hqn hhp hps hpres
      (learnMem_merge_sub assignLvlArrays_subset_learn assignLvlArrays_nodup rfl
        (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm')

public theorem learnDefrag_of_small {Γ : Env}
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X) :
    ∀ a m Q X, learnDefragSpecWith learnEmpFrame a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hlen, hlay, hm, hQ⟩
  refine hDefrag _ m Q X ⟨h, vs, _, LearnClauseLengthsOk.toWatchSort hlen, hlay,
    learnMem_carve_sub watchSortArrays_subset_learn watchSortArrays_nodup hm,
    fun wv' ws' wso' wl' m' hl' hlay' h1 hsame hm' => ?_⟩
  exact hQ wv' ws' wso' wl' m' hl' hlay' h1 hsame
    (learnMem_merge_sub watchSortArrays_subset_learn watchSortArrays_nodup rfl
      (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm')

public theorem learnRed_of_small {Γ : Env}
    (hRed : ∀ a m Q X, reduceSpec a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X) :
    ∀ a m Q X, learnRedSpecWith learnEmpFrame a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X := by
  rintro ⟨hp, force, ⟨⟩⟩ m Q X ⟨rfl, F0, F_cur, h, ext, vs, R, hsp, hm, hQ⟩
  refine hRed _ m Q X ⟨F0, F_cur, h, ext, vs, _, hsp.toReduceInvW, (fun hc => by cases hc),
    learnMem_carve_ext_sub reduceArrays_subset_learnClause reduceArrays_nodup hm, ?_⟩
  intro rr h_r ext_r vs_r m_r _ _ hr_dom _ hr_fu _ _ hr_20 _ hr_force _ hm_r
  have hf := hr_force rfl
  let vs_p := patchArrs vs reduceArrays vs_r
  refine hQ rr h_r ext_r vs_p m_r
    ⟨hf.cfg_eq, learnSparse_of_reduce hsp hf, hr_dom, hr_20, hf.cur_level_le, hf.cur_vars_eq,
      hr_fu,
      patchArrs_not_mem vs reduceArrays vs_r (a := .tmp_lits) (by decide),
      hf.tmp_len_eq, hf.probing_eq, hf.min_clr_len_eq,
      (patchArrs_mem vs reduceArrays vs_r (a := .work_stk1) (by decide)).trans hf.work_stk1_eq,
      (patchArrs_mem vs reduceArrays vs_r (a := .work_stk2) (by decide)).trans hf.work_stk2_eq,
      (congrArg (fun x => x[23]?)
        (patchArrs_mem vs reduceArrays vs_r (a := .glue_used) (by decide))).trans
        hf.glue_used23_eq,
      fun hpos => by
        obtain ⟨h1, h2, h3, h4, _, h6⟩ := hf.trail_pres hpos
        exact ⟨h1,
          (patchArrs_mem vs reduceArrays vs_r (a := .values) (by decide)).trans h2,
          (patchArrs_mem vs reduceArrays vs_r (a := .level) (by decide)).trans h3,
          (patchArrs_mem vs reduceArrays vs_r (a := .trail) (by decide)).trans h4, h6⟩⟩
    (learnMem_merge_patch_ext_sub reduceArrays_subset_learnClause reduceArrays_nodup hf.cfg_eq hm_r)

public theorem learnRedPurge_of_small {Γ : Env}
    (hRedPurge : ∀ a m Q X, reducePurgeSpec a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X) :
    ∀ a m Q X, learnRedPurgeSpecWith learnEmpFrame a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hsp, hm, hQ⟩
  refine hRedPurge _ m Q X ⟨F0, F_cur, h, ext, vs, _,
    LearnClauseSparseInvW.toReducePurgeInvW hsp,
    learnMem_carve_ext_sub reducePurgeArrays_subset_learn reducePurgeArrays_nodup hm, ?_⟩
  intro rr h_r ext_r vs_r m_r hpst hm_r
  let vs_p := patchArrs vs reducePurgeArrays vs_r
  refine hQ rr h_r ext_r vs_p m_r
    ⟨hpst.cfg_eq, learnSparse_of_reducePurge hsp hpst, hpst.ret_cases, hpst.unsat_of_20,
      hpst.cur_level_le, hpst.cur_vars_eq, hpst.fuel_le,
      patchArrs_not_mem vs reducePurgeArrays vs_r (a := .tmp_lits) (by decide),
      hpst.tmp_len_eq, hpst.probing_eq, hpst.min_clr_len_eq,
      patchArrs_not_mem vs reducePurgeArrays vs_r (a := .work_stk1) (by decide),
      patchArrs_not_mem vs reducePurgeArrays vs_r (a := .work_stk2) (by decide),
      (congrArg (fun x => x[23]?)
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .glue_used) (by decide))).trans
        hpst.glue_used23_eq,
      fun hpos => by
        obtain ⟨h1, h2, h3, h4, _, h6⟩ := hpst.trail_pres hpos
        exact ⟨h1,
          (patchArrs_mem vs reducePurgeArrays vs_r (a := .values) (by decide)).trans h2,
          (patchArrs_mem vs reducePurgeArrays vs_r (a := .level) (by decide)).trans h3,
          (patchArrs_mem vs reducePurgeArrays vs_r (a := .trail) (by decide)).trans h4, h6⟩⟩
    (learnMem_merge_patch_ext_sub reducePurgeArrays_subset_learn reducePurgeArrays_nodup
      hpst.cfg_eq hm_r)

public theorem learnNewClause_of_small {Γ : Env}
    (hAddCl : ∀ a m Q X, newClauseSpec a m Q X →
      Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] a m Q X) :
    ∀ a m Q X, learnNewClauseSpecWith learnEmpFrame a m Q X →
      Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] a m Q X := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hsp, hred, hlen2, hlen_max, hlits, hnd, hent, hm, hQ⟩
  refine hAddCl _ m Q X ⟨F_cur, h, vs, _, LearnClauseLengthsOk.toNewClause hsp.lengths, hred,
    hsp.core.dense_zero, hsp.core.arena, hsp.core.arena_nodup, hsp.core.watches,
    hlen_max, fun _ => ⟨hlits, hnd, hent⟩,
    learnMem_carve_sub newClauseArrays_subset_learn newClauseArrays_nodup hm, ?_⟩
  simp only [show ¬ len.toNat < 2 by omega, ↓reduceIte]
  by_cases h2 : len.toNat = 2
  · simp only [h2, ↓reduceIte]
    intro r wlen' wu' nb' flags' wvec' wstk' wsort' gu' m' hr hnl' hw' hgu23 hm'
    let h' := newClauseBinHdr h wlen' wu' nb'
    let vs' : ArrVals :=
      { vs with
        flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort',
        glue_used := gu' }
    refine hQ r h' vs' m'
      ⟨rfl, learnSparse_of_newClauseBin hsp hnl' hw', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, hgu23, fun _ => hr, fun h3 => by omega⟩
      (learnMem_merge_sub newClauseArrays_subset_learn newClauseArrays_nodup rfl
        (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm')
  · simp only [h2, ↓reduceIte]
    intro r alen' wlen' wu' fred' ni' nr' flags' ar' wvec' wstk' wsort' gu' m' hr hnl'
      hfl_eq hgu_eq ha' hnd' hw' hfrok hpres hok hm'
    let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
    let vs' : ArrVals :=
      { vs with
        flags := flags', arena := ar', watch_vec := wvec', watch_stk := wstk',
        wsort := wsort', glue_used := gu' }
    refine hQ r h' vs' m'
      ⟨rfl, learnSparse_of_newClauseLarge hsp hnl' ha' hnd' hw' hfrok hpres, rfl, rfl, rfl, rfl,
        rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [vs']; rw [hgu_eq],
        fun h2' => absurd h2' h2, fun _ => ⟨hr, hok⟩⟩
      (learnMem_merge_sub newClauseArrays_subset_learn newClauseArrays_nodup rfl
        (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm')

public theorem learnEsub_of_small {Γ : Env}
    (hEsub : ∀ a m Q X, eagerSubsumeSpec a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X) :
    ∀ a m Q X, learnEsubSpecWith learnEmpFrame a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X := by
  rintro ⟨hp, new_ref, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hsp, htmp, href, hm, hQ⟩
  refine hEsub _ m Q X ⟨h, vs.lit_mark, vs.values, vs.tmp_lits, vs.arena, vs.last_learned,
    vs.level, vs.reason, _, LearnClauseSparseInvW.toEagerPre hsp htmp href,
    learnMem_open_eagerSub hm, ?_⟩
  intro ag' nr' es' ar' ll' m' _ hrel hll_len hll_wf hm'
  let h' := eagerSubsumeHdr h ag' nr' es'
  let vs' : ArrVals := { vs with arena := ar', last_learned := ll' }
  exact hQ h' vs' m'
    ⟨rfl, learnSparse_of_eagerSubsume hsp hrel hll_len hll_wf,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (learnMem_close_eagerSub rfl hm')

end LeanQbe.T.Examples.Kissat.Proofs.Learn
