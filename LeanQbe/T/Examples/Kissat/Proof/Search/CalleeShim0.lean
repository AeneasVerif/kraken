/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Extend.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Probe.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reorder.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Restart.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Walk.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Search.Shim
public import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv
public import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges

/-!
# Legacy Upstream Dependency Projections & Preprocess/Init Shims (`Proof.Search.CalleeShim0`)

Provides `searchDeps`, all `23` `deps_has_*` projections, `kissat_check_model`,
`kissat_init_workspace`, `kissat_parse_dimacs_body`, and all `9` preprocess/simplify callee
adapters parameterized over `{r : Option FullCfg}` and `{Pad : Mem 64 → Prop}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Search

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Search

/-! ## 1. Dependency Table, `23` Projections (`deps_has_*`) & `kissat_check_model` Adapter -/

/-- Combined upstream specification table across the `19` `Proof.*.Spec` callees of
`Src.Search.fns` (`165` distinct symbols). -/
@[expose] public def searchDeps : List SpecEntry :=
  Internal.Spec.specs ++ Limits.Spec.specs ++ Extend.Spec.specs ++
  Collect.Spec.specs ++ Tiers.Spec.specs ++ Decide.Spec.specs ++
  Restart.Spec.specs ++ Reorder.Spec.specs ++ Walk.Spec.specs ++
  Compact.Spec.specs ++ Backtrack.Spec.specs ++ Reduce.Spec.specs ++
  Analyze.Spec.specs ++ Parse.Spec.specs ++ Dimacs.Spec.specs ++
  Probe.Spec.specs ++ Lucky.Spec.specs ++ Eliminate.Spec.specs ++
  PropSearch.Spec.specs

private theorem sat_l {Γ : Env} {a b : List SpecEntry} (h : Γ.Sat (a ++ b)) : Γ.Sat a :=
  fun _ he => h _ (List.mem_append.mpr (Or.inl he))

private theorem sat_r {Γ : Env} {a b : List SpecEntry} (h : Γ.Sat (a ++ b)) : Γ.Sat b :=
  fun _ he => h _ (List.mem_append.mpr (Or.inr he))

private theorem sat_deps_prop_search {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat PropSearch.Spec.specs := sat_r h
private theorem sat_deps_eliminate {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Eliminate.Spec.specs := sat_r (sat_l h)
private theorem sat_deps_lucky {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Lucky.Spec.specs := sat_r (sat_l (sat_l h))
private theorem sat_deps_probe {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Probe.Spec.specs := sat_r (sat_l (sat_l (sat_l h)))
private theorem sat_deps_dimacs {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Dimacs.Spec.specs := sat_r (sat_l (sat_l (sat_l (sat_l h))))
private theorem sat_deps_parse {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Parse.Spec.specs := sat_r (sat_l (sat_l (sat_l (sat_l (sat_l h)))))
private theorem sat_deps_analyze {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Analyze.Spec.specs := sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l h))))))
private theorem sat_deps_reduce {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Reduce.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l h)))))))
private theorem sat_deps_backtrack {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Backtrack.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l h))))))))
private theorem sat_deps_compact {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Compact.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l h)))))))))
private theorem sat_deps_walk {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Walk.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l h))))))))))
private theorem sat_deps_reorder {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Reorder.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l h)))))))))))
private theorem sat_deps_restart {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Restart.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l (sat_l h))))))))))))
private theorem sat_deps_decide {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Decide.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l h)))))))))))))
private theorem sat_deps_tiers {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Tiers.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l (sat_l h))))))))))))))
private theorem sat_deps_collect {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Collect.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l (sat_l (sat_l h)))))))))))))))
private theorem sat_deps_extend {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Extend.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l (sat_l (sat_l (sat_l h))))))))))))))))
private theorem sat_deps_limits {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Limits.Spec.specs :=
  sat_r (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l (sat_l (sat_l (sat_l (sat_l h)))))))))))))))))
private theorem sat_deps_internal {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Sat Internal.Spec.specs :=
  sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l (sat_l
    (sat_l (sat_l (sat_l (sat_l (sat_l h)))))))))))))))))

public theorem deps_has_mem_init {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_init_workspace" Internal.Spec.fullM6MemInitExactSpec :=
  Internal.Spec.has_kissat_init_workspace_exact (sat_deps_internal h)

public theorem deps_has_update_classify {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_classify" (m6HdrW2aSpec [] []) :=
  Internal.Spec.has_kissat_classify (sat_deps_internal h)

public theorem deps_has_scale_delta {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_scale_delta_probe" Limits.Spec.schedScaleDeltaSpec :=
  Lib.SpecTable.has_at (sat_deps_limits h) 3 rfl
    (Limits.Spec.specs_xfree _ (List.getElem_mem (l := Limits.Spec.specs) (n := 3) (by decide)))

public theorem deps_has_extend {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_extend" Kissat.Spec.Extend.extendSpec :=
  Kissat.Spec.Extend.has_kissat_extend (sat_deps_extend h)

public theorem deps_has_arena_sweep {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_sparse_collect" fullArenaSweepSpec :=
  Collect.Spec.has_kissat_sparse_collect (sat_deps_collect h)

public theorem deps_has_set_watermark {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_set_watermark" (m6HdrW2aSpec [i64, i64] []) :=
  Tiers.Spec.has_kissat_set_watermark (sat_deps_tiers h)

public theorem deps_has_decide {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_decide" Decide.Spec.decideSpec :=
  Lib.SpecTable.has_at (sat_deps_decide h) 4 rfl
    (by unfold Decide.Spec.decideSpec; exact M6HdrContract.toSpec_xfree _)

public theorem deps_has_switch_mode {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_switch_search_mode" Restart.Spec.switchModeSpec :=
  Lib.SpecTable.has_at (sat_deps_restart h) 2 rfl
    (by unfold Restart.Spec.switchModeSpec; exact M6HdrContract.toSpec_xfree _)

public theorem deps_has_restart_due {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_restarting" Restart.Spec.restartDueSpec :=
  Lib.SpecTable.has_at (sat_deps_restart h) 0 rfl
    (by unfold Restart.Spec.restartDueSpec; exact FullContract.toSpec_xfree _)

public theorem deps_has_restart {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_restart" Restart.Spec.restartSpec :=
  Lib.SpecTable.has_at (sat_deps_restart h) 1 rfl
    (by unfold Restart.Spec.restartSpec; exact FullContract.toSpec_xfree _)

public theorem deps_has_reorder {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_reorder" Reorder.Spec.reorderSpec :=
  Lib.SpecTable.has_at (sat_deps_reorder h) 2 rfl
    (by unfold Reorder.Spec.reorderSpec; exact FullContract.toSpec_xfree _)

public theorem deps_has_rephase {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_rephase" Walk.Spec.rephaseSpec :=
  Lib.SpecTable.has_at (sat_deps_walk h) 12 rfl
    (by unfold Walk.Spec.rephaseSpec; exact M6HdrContract.toSpec_xfree _)

public theorem deps_has_compact_needed {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_compacting" Compact.Spec.compactNeededSpec :=
  Lib.SpecTable.has_at (sat_deps_compact h) 0 rfl
    (by unfold Compact.Spec.compactNeededSpec; exact FullContract.toSpec_xfree _)

public theorem deps_has_compact {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_compact" Compact.Spec.compactSpec :=
  Lib.SpecTable.has_at (sat_deps_compact h) 12 rfl
    (by unfold Compact.Spec.compactSpec; exact M6HdrCfgContract.toSpec_xfree _)

public theorem deps_has_backtrack {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_backtrack" fullBacktrackSpec :=
  Backtrack.Spec.has_kissat_backtrack (sat_deps_backtrack h)

public theorem deps_has_reduce {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_reduce" Reduce.Spec.reduceSpec :=
  Lib.SpecTable.has_at (sat_deps_reduce h) 3 rfl
    (by unfold Reduce.Spec.reduceSpec; exact M6HdrCfgContract.toSpec_xfree _)

public theorem deps_has_analyze {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_analyze" Analyze.Spec.analyzeSpec :=
  Lib.SpecTable.has_at (sat_deps_analyze h) 4 rfl
    (by unfold Analyze.Spec.analyzeSpec; exact M6HdrContract.toSpec_xfree _)

public theorem deps_has_parse_body {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_parse_dimacs_body" Parse.Spec.fullParseBodyM6Spec :=
  Parse.Spec.has_kissat_parse_dimacs_body (sat_deps_parse h)

public theorem deps_has_check_model {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_check_model" kissatCheckModelExactSpec :=
  Dimacs.Spec.has_kissat_check_model (sat_deps_dimacs h)

public theorem deps_has_probe {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_probe" Probe.Spec.fullProbeM6Spec :=
  Probe.Spec.has_kissat_probe (sat_deps_probe h)

public theorem deps_has_lucky_late {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_lucky" Lucky.Spec.luckySpec :=
  Lib.SpecTable.has_at (sat_deps_lucky h) 3 rfl
    (by unfold Lucky.Spec.luckySpec; exact M6HdrContract.toSpec_xfree _)

public theorem deps_has_eliminate {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_eliminate" Eliminate.Spec.fullEliminateM6Spec :=
  Eliminate.Spec.has_kissat_eliminate (sat_deps_eliminate h)

public theorem deps_has_propagate {Γ : Env} (h : Γ.Sat searchDeps) :
    Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec :=
  PropSearch.Spec.has_kissat_search_propagate (sat_deps_prop_search h)

private theorem dimacsState_eq_At (p mv nc cur val : BitVec 64) :
    Proof.Spec.dimacsState p mv nc cur val =
      Eq (({ mv := mv, nc := nc, cur := cur, val := val : Kissat.Spec.KissatDimacs }).At p) := by
  have hbytes :
      bytes64 [mv, nc, cur, val] =
        ({ mv := mv, nc := nc, cur := cur, val := val : Kissat.Spec.KissatDimacs }).toBytes := by
    simp [bytes64, Kissat.Spec.KissatDimacs.toBytes]
  have hbytesOf :
      bytesOf (t := i64) [mv, nc, cur, val] = bytes64 [mv, nc, cur, val] := by
    simp [bytesOf, bytes64, Ty.bytes, Ty.size, i64, toBits]
  funext m
  apply propext
  constructor
  · intro hm
    rw [Proof.Spec.dimacsState, array64_eq_array] at hm
    have heq := array_eq_bytesOf (t := i64) p [mv, nc, cur, val]
      (by simp [Ty.bytes, Ty.size, i64]) hm
    rw [hbytesOf, hbytes] at heq
    exact heq.symm
  · intro hm
    change ({ mv := mv, nc := nc, cur := cur, val := val : Kissat.Spec.KissatDimacs }).At p =
      m at hm
    subst hm
    change array64 p [mv, nc, cur, val] _
    dsimp only [Kissat.Spec.KissatDimacs.At]
    rw [← hbytes]
    exact array64_bytes p [mv, nc, cur, val] (by simp)

private def toOldNextLit : Kissat.Spec.Dimacs.NextLitRes → Proof.Spec.NextLitRes
  | .err => .err
  | .endClause rest => .endClause rest
  | .lit l rest => .lit l rest

private theorem toOldNextLit_eq (mv : Nat) (bs : List UInt8) :
    toOldNextLit (Kissat.Spec.Dimacs.nextLitPure mv bs) = Proof.Spec.nextLitPure mv bs := by
  simp only [Kissat.Spec.Dimacs.nextLitPure, Proof.Spec.nextLitPure]
  cases Ref.skipWsComments bs with
  | nil => rfl
  | cons b rest =>
    dsimp only
    by_cases hb : (b == 45) = true
    · simp only [hb, ↓reduceIte]
      cases Ref.parseNat rest with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hrng : (decide (1 ≤ p.1) && decide (p.1 ≤ mv)) = true <;>
          simp [hrng, toOldNextLit]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases Ref.parseNat (b :: rest) with
      | none => rfl
      | some p =>
        rcases p with ⟨v, r'⟩
        cases v with
        | zero => rfl
        | succ k => by_cases hle : k + 1 ≤ mv <;> simp [hle, toOldNextLit]

private theorem checkClauseValsAux_eq (fuel mv : Nat) (valsBytes : List UInt8)
    (sat : Bool) (bs : List UInt8) :
    Kissat.Spec.Dimacs.checkClauseValsAux fuel mv valsBytes sat bs =
      Proof.Spec.checkClauseValsAux fuel mv valsBytes sat bs := by
  induction fuel generalizing sat bs with
  | zero => rfl
  | succ fuel ih =>
    rw [Kissat.Spec.Dimacs.checkClauseValsAux.eq_2, Proof.Spec.checkClauseValsAux.eq_2]
    have hnl := toOldNextLit_eq mv bs
    cases h : Kissat.Spec.Dimacs.nextLitPure mv bs with
    | err => rw [h] at hnl; simp only [toOldNextLit] at hnl; rw [← hnl]
    | endClause rest => rw [h] at hnl; simp only [toOldNextLit] at hnl; rw [← hnl]
    | lit l rest =>
      rw [h] at hnl
      simp only [toOldNextLit] at hnl
      rw [← hnl]
      exact ih (sat || Kissat.Spec.Dimacs.evalLitVals valsBytes l) rest

private theorem checkClausesVals_eq (mv : Nat) (valsBytes : List UInt8)
    (nc : Nat) (bs : List UInt8) :
    Kissat.Spec.Dimacs.checkClausesVals mv valsBytes nc bs =
      Proof.Spec.checkClausesVals mv valsBytes nc bs := by
  induction nc generalizing bs with
  | zero => rfl
  | succ nc ih =>
    rw [Kissat.Spec.Dimacs.checkClausesVals.eq_2, Proof.Spec.checkClausesVals.eq_2,
      checkClauseValsAux_eq]
    cases Proof.Spec.checkClauseValsAux (bs.length + 1) mv valsBytes false bs with
    | none => rfl
    | some p =>
      rcases p with ⟨b, rest⟩
      cases b with
      | false => rfl
      | true => exact ih rest

private theorem runKissatCheckModel_eq (cnfBytes valsBytes : List UInt8) (mv_max : Nat) :
    Kissat.Spec.Dimacs.runKissatCheckModel cnfBytes valsBytes mv_max =
      Proof.Spec.runKissatCheckModel cnfBytes valsBytes mv_max := by
  simp only [Kissat.Spec.Dimacs.runKissatCheckModel, Proof.Spec.runKissatCheckModel]
  cases Ref.parseHeader cnfBytes with
  | none => rfl
  | some p =>
    rcases p with ⟨mv, nc, rest⟩
    dsimp only
    by_cases hgt : mv > mv_max
    · simp [hgt]
    · simp [hgt, checkClausesVals_eq]

private theorem kissatCheckModel_new_to_old {xs m Q X1 X2}
    (h : Kissat.Spec.Dimacs.kissatCheckModelSpec xs m Q X1) :
    Proof.Spec.kissatCheckModelExactSpec xs m Q X2 := by
  rcases xs with ⟨cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ⟨⟩⟩
  rcases h with ⟨⟨mv0, nc0, cur0, val0⟩, cnfBytes, valsBytes, R,
    hcend, hfit, hvals, hvalsFit, hm, hpost⟩
  have hmveq' : mv_max_v = BitVec.ofNat 64 mv_max_v.toNat := by simp
  refine ⟨mv0, nc0, cur0, val0, cnfBytes, valsBytes, mv_max_v.toNat, R,
    hcend, hmveq', hfit, mv_max_v.isLt, hvals, hvalsFit, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · intro r mv' nc' cur' val' m' hr hm'
    rw [← runKissatCheckModel_eq] at hr
    exact hpost r ⟨mv', nc', cur', val'⟩ m' hr (by simpa [dimacsState_eq_At] using hm')

/-- Adapt legacy `kissatCheckModelExactSpec` handle to `Kissat.Spec.Dimacs.kissatCheckModelSpec`. -/
public theorem adapt_check_model {Γ : Env}
    (hChk : Γ.Has "kissat_check_model" kissatCheckModelExactSpec) :
    Γ.Has "kissat_check_model" Kissat.Spec.Dimacs.kissatCheckModelSpec :=
  hChk.of_le fun _ _ _ _ hs => kissatCheckModel_new_to_old hs

/-! ## 2. Pure Helpers & `CompactCfgCompat` Conversion -/

public theorem toFullHdr_cfgEq (c : FullCfg) (s s' : FullState) :
    (toFullHdr c s).CfgEq (toFullHdr c s') := rfl

private theorem fullM6HdrCfgOk_ne_zero {c : FullCfg} (h : FullM6HdrCfgOk c) : c.hdr ≠ 0#64 := by
  intro hz
  have h0 : c.hdr.toNat = 0 := by rw [hz]; rfl
  unfold FullM6HdrCfgOk Src.fullM6ExtBytes at h
  omega

/-- Convert legacy `FullCfgCompat c c'` into `Spec.Compact.CompactCfgCompat` over `toFullHdr`. -/
public theorem compactCfgCompat_of_fullCfgCompat {c c' : FullCfg} {s s' : FullState}
    (hc : FullCfgCompat c c') :
    CompactCfgCompat (toFullHdr c s) (toFullHdr c' s') := by
  obtain ⟨hmv, _, hmax, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hmv', _, _, hbva', _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c' s'
  have hp_eq : c'.pVals = c.pVals ∧ c'.pMark = c.pMark ∧ c'.pLevel = c.pLevel ∧
      c'.pReason = c.pReason ∧ c'.pTrail = c.pTrail ∧ c'.pWvec = c.pWvec ∧
      c'.pArena = c.pArena ∧ c'.pWstk = c.pWstk ∧ c'.pDelayed = c.pDelayed ∧
      c'.pTmp = c.pTmp ∧ c'.pHeap = c.pHeap ∧ c'.pPos = c.pPos ∧
      c'.pScore = c.pScore ∧ c'.pPhases = c.pPhases ∧ c'.pMinStk = c.pMinStk ∧
      c'.pMinClr = c.pMinClr ∧ c'.pTrailPos = c.pTrailPos ∧ c'.pQPrev = c.pQPrev ∧
      c'.pQNext = c.pQNext ∧ c'.pQStamp = c.pQStamp ∧ c'.pPhasesTarget = c.pPhasesTarget ∧
      c'.pPhasesBest = c.pPhasesBest ∧ c'.pWsort = c.pWsort ∧ c'.pShrinkStk = c.pShrinkStk ∧
      c'.pRedRefs = c.pRedRefs ∧ c'.pGlueUsed = c.pGlueUsed ∧ c'.pFlags = c.pFlags ∧
      c'.pLitMark = c.pLitMark ∧ c'.pRepr = c.pRepr ∧ c'.pSimSig = c.pSimSig ∧
      c'.pFrameTrail = c.pFrameTrail ∧ c'.pFrameDec = c.pFrameDec ∧
      c'.pWorkStk1 = c.pWorkStk1 ∧ c'.pWorkStk2 = c.pWorkStk2 ∧
      c'.pTarjanMark = c.pTarjanMark ∧ c'.pTarjanReach = c.pTarjanReach ∧
      c'.pWalkVals = c.pWalkVals ∧ c'.pWalkBest = c.pWalkBest ∧
      c'.pExtendStk = c.pExtendStk ∧ c'.pScratchBuf = c.pScratchBuf ∧
      c'.pLastLearned = c.pLastLearned := by
    rcases hc with ⟨hhdr, hav, _, hmx, hnc, har, hwc, hdl, hrd, hex, hsc⟩
    cases c; cases c'
    dsimp only at hhdr hav hmx hnc har hwc hdl hrd hex hsc
    subst hhdr hav hmx hnc har hwc hdl hrd hex hsc
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have hcfg :
      { (toFullHdr c' s').cfg with
        mv := (toFullHdr c s).d.mv, bva_cap := (toFullHdr c s).bva_cap } =
        (toFullHdr c s).cfg := by
    simp only [toFullHdr, toKissatDimacs, FullHdr.cfg, FullCfg.minDepth,
      hc.max_vars, hc.nc, hc.arena_cap, hc.wcap, hc.delayed_cap, hc.red_cap,
      hc.extend_cap, hc.scratch_cap, hp_eq]
  exact ⟨hcfg, by rw [hmv', hmv]; exact hc.mv_le,
    Or.inr (by rw [hmv', hbva', ← c'.hbva, hc.max_vars, ← hmax])⟩

/-! ## 3. Init & DIMACS Body Adapters (`kissat_solve_bytes_seeded`) -/

/-- Adapt legacy `fullM6MemInitExactSpec` to `initWorkspaceSpecWith legacyPadOk`. -/
public theorem adapt_init_workspace {Γ : Env}
    (hInit : Γ.Has "kissat_init_workspace" Internal.Spec.fullM6MemInitExactSpec) :
    Γ.Has "kissat_init_workspace" (initWorkspaceSpecWith legacyPadOk) := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hfit, hwb_fit, hm, hfail, hok⟩
  refine hInit (cnf_ptr, cend, work_base, avail, fuel, ()) m Q X
    ⟨cnfBytes, R, hcend, hfit, hwb_fit, hm, hfail, ?_⟩
  intro c ext s j rest m' hc_hdr hc_av hcfg hext_init hph hj hdrop hinv
    hcv hdcur hal hwl hte hpr hcl hfl hoom hinc hprob hvals hwv hm'
  have hm6 : M6Geom c.hdr ext := m6Geom_of_initOk hcfg hext_init
  have hlen := hinv.sparse.lengths
  have hb := searchHdrBounds_of_legacy hlen
  have hmd_le : (toFullHdr c s).min_depth.toNat ≤ 1000 := by
    have hle_m := fullMinDepthOf_le c.max_vars
    have hlt_m : Proof.Spec.fullMinDepthOf c.max_vars < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hle_m (by decide)
    dsimp only [toFullHdr, FullCfg.minDepth]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_m]
    exact hle_m
  have hl := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have hsp := searchSparseInv_of_legacy hinv.sparse
  have hne : c.hdr ≠ 0#64 := fullM6HdrCfgOk_ne_zero hcfg
  have hpad_ok : legacyPadOk c.hdr (toFullHdr c s) c.pad := by
    unfold legacyPadOk
    exact ⟨c, s, (fun _ hnone => nomatch hnone), rfl, hcfg, CompactCfgCompat.refl _, hlen, rfl⟩
  have hle_ext : fullM6ExtBytes ≤ avail.toNat := by
    have hsz := c.hsize
    have hfb : 0 < Proof.Spec.fullFixedBytes c.max_vars := by
      unfold Proof.Spec.fullFixedBytes; omega
    have hext_eq : fullM6ExtBytes = Src.fullM6ExtBytes := rfl
    rw [hext_eq]
    omega
  have hm_body : ∀ m_body,
      (region c.hdr 1152 ⋆ region (c.hdr - 2304#64) 2304 ⋆
        ArrRegionSet (toFullHdr c s) ArrayFieldTag.all ⋆ c.pad) m_body →
      region work_base avail.toNat m_body := fun m_body hm_b =>
    init_body_to_region c s hc_hdr hc_av hle_ext (by omega) hm_b
  rw [fullM6HdrMem_eq_init_arrSet] at hm'
  obtain ⟨hmv_eq, hnc_eq, hmax_eq, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨_, hal_eq, hwl_eq, hte_eq, hpr_eq, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_eq : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl]
  have hcv_eq : (toFullHdr c s).cur_vars = (toFullHdr c s).d.mv := by
    dsimp only [toFullHdr, toKissatDimacs]; rw [hcv]
  have hdcur_eq : (toFullHdr c s).d.cur = cnf_ptr + BitVec.ofNat 64 j := by
    dsimp only [toFullHdr, toKissatDimacs]; exact hdcur
  have hal_bv : (toFullHdr c s).arena_len = 0#64 := by
    dsimp only [toFullHdr]; rw [hal]
  have hwl_bv : (toFullHdr c s).wlen = 1#64 := by
    dsimp only [toFullHdr]; rw [hwl]
  have hte_bv : (toFullHdr c s).trail_end = 0#64 := by
    dsimp only [toFullHdr]; rw [hte]
  have hpr_bv : (toFullHdr c s).propagated = 0#64 := by
    dsimp only [toFullHdr]; rw [hpr]
  rw [hc_hdr] at hne hpad_ok hm6 hm_body hm' ⊢
  have hvals' : (toArrVals s).values = List.replicate (2 * (toFullHdr c s).max_vars.toNat) 0#8 := by
    rw [hmax_eq]; exact hvals
  have hwv' :
      (toArrVals s).watch_vec = List.replicate (4 * (toFullHdr c s).max_vars.toNat) 0#32 := by
    rw [hmax_eq]; exact hwv
  have hm'_cast :
      (bytes cnf_ptr cnfBytes ⋆
        Eq ((toFullHdr c s).At (work_base + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
        array64 ((work_base + BitVec.ofNat 64 fullM6ExtBytes) - 2304#64) ext ⋆
        ArrSet (toFullHdr c s) ArrayFieldTag.all (toArrVals s) ⋆ c.pad ⋆ R) m' :=
    sep_cast hm' (by ac_rfl)
  refine hok (toFullHdr c s) ext (toArrVals s) j rest c.pad m'
    hne hpad_ok hm6 hb hmd_le hl hsp (hmv_eq.symm ▸ hnc_eq.symm ▸ hph) hj hdrop
    hcv_eq hdcur_eq hal_bv hwl_bv hte_bv hpr_bv hcl_eq ?_ ?_ ?_ ?_ hvals' hwv' hm_body hm'_cast
  · exact hfl
  · exact hoom
  · exact hinc
  · exact hprob

/-- Adapt legacy `fullParseBodyM6Spec` to `parseDimacsBodySpecWith (extraArrFrame ...)`. -/
public theorem adapt_parse_dimacs_body {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hParse : Γ.Has "kissat_parse_dimacs_body" Parse.Spec.fullParseBodyM6Spec) :
    Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨h, ext, vs, cnf_ptr, cnfBytes, i0, R,
    hcend, hfit, hi0, hph, hcv, hdcur, hcl, hte, hpr, hal, hoom, hprob, hinc,
    hvals, hwv, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, hcv_eq, hal_eq, hte_eq, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, hinc_eq, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad)
      (R := bytes cnf_ptr cnfBytes ⋆ R) hm6 hb hl (sep_cast hm (by ac_rfl))
  obtain ⟨hmv_eq, hnc_eq, hmax_eq, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hsp_leg : FullSparseInv c (shiftDownCnf CNF.empty) s :=
    searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  have hinv_leg : FullM6HdrInv c (shiftDownCnf CNF.empty) ext s := ⟨hcfg, hext, hsp_leg⟩
  have hmax_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmax_eq
  have hval_s : s.core.vals = List.replicate (2 * c.max_vars) 0#8 := by
    have h1 : s.core.vals = vs.values := hin .values (by decide)
    rw [h1, hvals, hmax_h]
  have hwv_s : s.core.wvec = List.replicate (4 * c.max_vars) 0#32 := by
    have h1 : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
    rw [h1, hwv, hmax_h]
  have hdcur_s : s.core.d_cur = cnf_ptr + BitVec.ofNat 64 i0 := by
    have h1 : (toFullHdr c s).d.cur = h.d.cur := congrArg (fun x => x.d.cur) hhdr
    exact h1.trans hdcur
  have hpr_s : s.core.propagated = 0 := by
    have h1 := (hdr_cur_toNat_eqs c s hlen).2.2.2.2.1
    rw [hhdr, hpr] at h1; exact h1.symm
  have hprob_s : s.core.probing = 0#64 := by
    have h1 : (toFullHdr c s).probing = h.probing := congrArg FullHdr.probing hhdr
    exact h1.trans hprob
  subst hhp
  refine hParse (c.hdr, cend, ()) m Q X ?_
  dsimp only [Parse.Spec.fullParseBodyM6Spec]
  refine ⟨c, ext, s, cnf_ptr, cnfBytes, i0, R,
    rfl, hcend, hfit, hi0,
    by rw [← hmv_eq, ← hnc_eq, hhdr]; exact hph,
    by rw [hcv_eq, hcv, ← hhdr, hmv_eq],
    hdcur_s,
    by rw [hcl_eq, hcl]; rfl,
    by rw [hte_eq, hte]; rfl,
    hpr_s,
    by rw [hal_eq, hal]; rfl,
    hoom_eq.trans hoom,
    hprob_s,
    hinc_eq.trans hinc,
    hval_s, hwv_s, hinv_leg, sep_cast hm_m6 (by ac_rfl), ?_⟩
  intro res ext' s' m' hlen' hext' hres hfl' hoom' hprob' h20 h1p hu hm'
  have hm_m6' : (FullM6HdrMem c ext' s' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m' :=
    sep_cast hm' (by ac_rfl)
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext' hlen' hm_m6'
  have hc_eq : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hu' : Kissat.Spec.UnitUnsatTrace h.d.mv.toNat (vs.values.take (2 * h.d.mv.toNat))
      (cnfBytes.drop i0) h.d.nc.toNat → res = 20#64 := fun hu_spec => by
    apply hu
    have hmv_c : c.mv = h.d.mv.toNat := by rw [← hmv_eq, hhdr]
    have hnc_c : c.nc = h.d.nc.toNat := by rw [← hnc_eq, hhdr]
    have hvs_eq : s.core.vals = vs.values := hin .values (by decide)
    rw [hmv_c, hnc_c, hvs_eq]
    exact (unitUnsatTrace_iff _ _ _ _).mp hu_spec
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hc_eq hb' hl' hres
    (by dsimp only [toFullHdr]; rw [hfl', ← hfl_eq])
    (fun hne => by dsimp only [toFullHdr]; exact hoom' hne)
    (by dsimp only [toFullHdr]; exact hprob')
    h20
    (fun h1eq => let ⟨cnf, hc, hi, hcl0⟩ := h1p h1eq
      ⟨cnf, hc, searchSparseInv_of_legacy hi.sparse, by dsimp only [toFullHdr]; rw [hcl0]⟩)
    hu' (by unfold SearchPrepMem; exact sep_cast hm_sp' (by ac_rfl))

/-! ## 4. Preprocess & Simplify Callee Adapters (`9` Functions over `preprocessArrs`) -/

/-- Arena variable-nodup preservation under `FullArenaPermEq`. -/
public theorem fullArenaVarsNodup_of_permEq {s s' : FullState}
    (hn : FullArenaVarsNodup s) (hp : FullArenaPermEq s.core s'.core) :
    FullArenaVarsNodup s' := by
  intro r hr hng
  have hr0 : r ∈ fullArenaClauseRefs s := by
    dsimp [fullArenaClauseRefs] at hr ⊢
    exact hp.2.1 ▸ hr
  have hinfo := hp.2.2 r hr0
  have hng0 : fullArenaClauseGarb s r = false := by
    dsimp [fullArenaClauseGarb] at hng ⊢
    exact hinfo.2.1 ▸ hng
  have hnd : (List.map (fun x => x / 2) (fullArenaClauseLitsCore s.core r)).Nodup :=
    hn r hr0 hng0
  exact (List.Perm.nodup_iff (List.Perm.map (fun x => x / 2) hinfo.2.2)).mpr hnd

/-- Learned-clause-stack well-formedness preservation under `FullArenaPermEq`. -/
public theorem fullLastLearnedWf_of_permEq {s s' : FullState}
    (hlw : FullLastLearnedWf s) (hll : s'.scratch.last_learned = s.scratch.last_learned)
    (hp : FullArenaPermEq s.core s'.core) : FullLastLearnedWf s' := by
  intro i hi
  have h0 := hlw i hi
  dsimp only [fullArenaClauseRefs] at h0 ⊢
  rw [hll]
  rcases h0 with h | h
  · exact Or.inl h
  · exact Or.inr (hp.2.1 ▸ h)

/-- Adapt `PropSearch.Spec.propagateM6Spec` over `SearchPrepMem` (`preprocessArrs`). -/
public theorem adapt_prep_propagate {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (searchPropagateSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hspW, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, hte_eq, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have ⟨hsp_leg, hw_leg⟩ :=
    searchSparseInvW_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hspW
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  refine ⟨c, F0, F_cur, ext, s, R, rfl, hcfg, hext, hlen, hw_leg, hsp_leg.2.2.1,
    hsp_leg.2.2.2.2, hm_m6, ?_⟩
  intro res ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk'
    wlen' wu' fuel' ctype' cref' c0' c1' oom' sc' m' s'
    hext' _ hlen' hw' hte_ext _ hperm hprobe_pr _ _ _ _ hfuel hr h0 h1 h2 _ hm'
  have hll' : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_permEq hsp_leg.2.2.2.1.1 hprobe_pr.1.1 hperm
  have hext_ok' : FullExtScratchOk c s' := ⟨hll', hprobe_pr.1.2 ▸ hsp_leg.2.2.2.1.2⟩
  have hnd' : FullArenaVarsNodup s' := fullArenaVarsNodup_of_permEq hsp_leg.2.2.1 hperm
  have hinvW' : FullM6HdrInvW c F0 F_cur ext' s' :=
    FullM6HdrInvW.mk_inv hcfg hext' ⟨hlen', hw', hsp_leg.2.1, hnd', hext_ok', hsp_leg.2.2.2.2⟩
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext' hlen' hm'
  have hc_eq : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hpr_s : s.core.propagated = h.propagated.toNat :=
    (hdr_cur_toNat_eqs c s hlen).2.2.2.2.1.symm.trans
      (congrArg (fun x => x.propagated.toNat) hhdr)
  obtain ⟨_, _, _, hte_s', _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hte_bv : s.core.trail_end ≤ s'.core.trail_end := hte_ext.1
  have hte_le : h.trail_end.toNat ≤ (toFullHdr c s').trail_end.toNat := by
    rw [hte_s', ← hte_eq]; exact hte_bv
  have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfuel
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hc_eq hb' hl'
    (searchSparseInvW_of_legacy hlen' hw' hsp_leg.2.1 hnd' hext_ok' hsp_leg.2.2.2.2)
    (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; rfl)
    hfl_le hte_le hr ?_ ?_ ?_ hm_sp'
  · intro heq0
    obtain ⟨hpt, ho0, hlt⟩ := h0 heq0
    refine ⟨by dsimp only [toFullHdr]; exact congrArg (BitVec.ofNat 64) hpt,
      fun hho => by dsimp only [toFullHdr]; exact ho0 (hoom_eq.trans hho),
      fun hlt_prop => ?_⟩
    have hlt_s : s.core.propagated < s.core.trail_end := by
      rw [hpr_s, hte_eq]; exact hlt_prop
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hlt hlt_s
  · intro heq1
    obtain ⟨hflt, ho0, hcf⟩ := h1 heq1
    refine ⟨by dsimp only [toFullHdr]; rw [← hfl_eq]; exact hflt,
      by dsimp only [toFullHdr]; exact ho0,
      learnConflictOkW_of_legacy hlen' hcf⟩
  · intro heq2; dsimp only [toFullHdr]; exact h2 heq2

/-- Adapt `fullArenaSweepSpec` (`kissat_sparse_collect`) over `SearchPrepMem`. -/
public theorem adapt_prep_sparse_collect {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_sparse_collect" fullArenaSweepSpec) :
    Γ.Has "kissat_sparse_collect"
      (sparseCollectSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, hte_eq, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg := searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  obtain ⟨F_cur, hw⟩ := hsp_leg.1.witness
  have hcl_s0 : s.core.cur_level = 0 := by rw [hcl_eq, hcl0]; rfl
  have hm_f : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m := by
    unfold FullM6HdrMem at hm_m6
    exact sep_cast hm_m6 (by ac_rfl)
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  refine ⟨c, F0, F_cur, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R, rfl, hlen,
    ⟨s.core.dense_mode, s.core.oom, fun _ => ⟨hsp_leg.2.2.2.2, rfl⟩, hw⟩,
    hsp_leg.2.2.1, hsp_leg.2.2.2.2, fun hlt => absurd hlt (by omega), hm_f, ?_⟩
  intro res vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen'
    wlen' wu' fred' ni' nr' nb' oom' sc' m' s'
    hlen' hr hex_len hws2 hll' hw' hnodup' h01 _ h1 h2 h3 hm'
  have hinv' : FullM6HdrInv c F0 ext s' :=
    ⟨hcfg, hext, ⟨⟨hlen', ⟨F_cur, hw'⟩⟩, hsp_leg.2.1, hnodup',
      ⟨hll', hex_len ▸ hsp_leg.2.2.2.1.2⟩, hsp_leg.2.2.2.2⟩⟩
  have hm_m6' : (FullM6HdrMem c ext s' ⋆ R) m' := by
    unfold FullM6HdrMem
    exact sep_cast hm' (by ac_rfl)
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext hlen' hm_m6'
  have hc_eq : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hte_s' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
  refine hQ res (toFullHdr c s') ext (toArrVals s') m' hm6' hc_eq hb' hl'
    (searchSparseInv_of_legacy hinv'.sparse)
    (by rw [← hhdr]; rfl)
    (by dsimp only [toFullHdr]; rw [hcl_s0])
    hfl_eq
    hr
    (fun he01 => by dsimp only [toFullHdr]; exact h01 he01)
    (fun he1 => by rw [hte_s', ← hte_eq]; exact (h1 he1).2)
    (fun he2 => (h2 he2).2)
    (fun he3 => by dsimp only [toFullHdr]; exact h3 he3)
    hm_sp'

/-- Adapt `Limits.Spec.schedScaleDeltaSpec` over `SearchPrepMem`. -/
public theorem adapt_prep_scale_delta {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_scale_delta_probe" Limits.Spec.schedScaleDeltaSpec) :
    Γ.Has "kissat_scale_delta_probe"
      (prepScaleDeltaSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, base, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hb, hl, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, _, hhp, _, _, hlen, _, _, _, _, _, _, _, _, _, _, hm_m6⟩ :=
    reconstruct_fullMem_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hb hl (sep_cast hm (by ac_rfl))
  subst hhp
  refine hFn (c.hdr, base, ()) m Q X ?_
  refine ⟨c, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R, rfl, hlen, ?_, hQ⟩
  unfold FullM6HdrMem at hm_m6
  exact sep_cast hm_m6 (by ac_rfl)

/-- Adapt `Compact.Spec.compactNeededSpec` over `SearchPrepMem`. -/
public theorem adapt_prep_compact_needed {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_compacting" Compact.Spec.compactNeededSpec) :
    Γ.Has "kissat_compacting"
      (prepCompactNeededSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hb, hl, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hlen, hhdr, _, _, _, hcl_eq, _, _, _, _, hin, hm_m6⟩ :=
    reconstruct_fullMem_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hb hl (sep_cast hm (by ac_rfl))
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    rw [hcl_eq]; exact h.cur_level.isLt
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Compact.Spec.compactNeededSpec]
  refine FullContract.intro (R := m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)
    (w := ()) hlen hcl_lt ?_ ?_
  · unfold FullM6HdrMem at hm_m6
    exact sep_cast hm_m6 (by ac_rfl)
  rintro ⟨res, ⟨⟩⟩ s' m' _ ⟨hs_eq, _⟩ hm'
  have hm_full : (FullM6HdrMem c ext s ⋆ R) m' := by
    unfold FullM6HdrMem
    rw [← hs_eq]
    exact sep_cast hm' (by ac_rfl)
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s preprocessArrs preprocessArrs_nodup,
    hhdr, ArrSet.congr_vals hin] at hm_full
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm_full
  have hl_ex := arrLensOk_of_legacy hlen (ArrayFieldTag.all.filter (· ∉ preprocessArrs))
  have hok_ex : legacyPadOkFrom r c.hdr h Pad :=
    ⟨c, s, hroot, rfl, hcfg, by rw [hhdr]; exact .refl h, hlen, hpad_eq⟩
  have hmem_orig : (SearchPrepMem c.hdr h ext vs ⋆
      extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad c.hdr h ⋆ R) m' := by
    unfold SearchPrepMem
    refine sep_cast (sep_mono_r
      (P := Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆ ArrSet h preprocessArrs vs)
      (Q := (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) (toArrVals s) ⋆ c.pad) ⋆ R)
      (Q' := extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad c.hdr h ⋆ R)
      (fun _ hx => sep_mono (fun _ hy =>
        ⟨hok_ex, toArrVals s, by rw [← hhdr]; exact hl_ex, by rw [hpad_eq]; exact hy⟩) hx)
      (sep_cast hm_full (by ac_rfl))) (by ac_rfl)
  exact hQ res m' hmem_orig

/-- Adapt `Compact.Spec.compactSpec` over `SearchPrepMem`. -/
public theorem adapt_prep_compact {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_compact" Compact.Spec.compactSpec) :
    Γ.Has "kissat_compact"
      (prepCompactSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg := searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  have hinv_leg : FullM6HdrInv c F0 ext s := ⟨hcfg, hext, hsp_leg⟩
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Compact.Spec.compactSpec]
  refine M6HdrCfgContract.intro (w := F0) hcfg hext hlen hinv_leg hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ c' ext' s' m' hc hcfg' hext' _ hlen' ⟨hinv', hr, _, hfl', h20, h1⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot hc hpad_eq
      hcfg' hext' hlen' hm'
  have hcmp' : CompactCfgCompat h (toFullHdr c' s') := by
    rw [← hhdr]; exact compactCfgCompat_of_fullCfgCompat hc
  have hfl_le : (toFullHdr c' s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  refine hQ res (toFullHdr c' s') ext' (toArrVals s') m' hm6' hcmp' hb' hl' hr hfl_le h20
    (fun he1 =>
      ⟨searchSparseInv_of_legacy hinv'.sparse, by dsimp only [toFullHdr]; rw [h1 he1]⟩)
    hm_sp'

/-- Adapt `Lucky.Spec.luckySpec` over `SearchPrepMem`. -/
public theorem adapt_prep_lucky {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_lucky" Lucky.Spec.luckySpec) :
    Γ.Has "kissat_lucky"
      (prepLuckySpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg := searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Lucky.Spec.luckySpec]
  refine M6HdrContract.intro (w := F0) hcfg hext hlen hsp_leg hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hr, hfl', _, h20, h02, h10⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext' hlen' hm'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  have hec_eq := (hdr_cap_toNat_eqs c s').2.2.2.2.2.2.2.2.1
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl' hr hfl_le h20
    (fun he02 => let ⟨hsp', hcl0'⟩ := h02 he02
      ⟨searchSparseInv_of_legacy hsp', by dsimp only [toFullHdr]; rw [hcl0']⟩)
    (fun he10 => by
      have hel_s' := hdr_extend_len_toNat (h10 he10)
      rw [hel_s', hec_eq]; exact h10 he10)
    hm_sp'

/-- Adapt `Probe.Spec.fullProbeM6Spec` over `SearchPrepMem`. -/
public theorem adapt_prep_probe {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_probe" Probe.Spec.fullProbeM6Spec) :
    Γ.Has "kissat_probe"
      (probeSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg := searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  have hinv_leg : FullM6HdrInv c F0 ext s := ⟨hcfg, hext, hsp_leg⟩
  have hcl_s0 : s.core.cur_level = 0 := by rw [hcl_eq, hcl0]; rfl
  subst hhp
  refine hFn (c.hdr, initial, ()) m Q X ?_
  exact ⟨c, F0, ext, s, R, rfl, hinv_leg, hcl_s0, hm_m6,
    fun res ext' s' m' hlen' hext' hfl' hr h20 h1 hm' => by
      obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
        open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
          hcfg hext' hlen' hm'
      have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
      have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
        dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
      exact hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl' hfl_le hr h20
        (fun he1 => let ⟨hi', hcl0'⟩ := h1 he1
          ⟨searchSparseInv_of_legacy hi'.sparse, by dsimp only [toFullHdr]; rw [hcl0']⟩)
        hm_sp'⟩

/-- Adapt `fullBacktrackSpec` (`kissat_backtrack`) over `SearchPrepMem`. -/
public theorem adapt_prep_backtrack {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack"
      (backtrackSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, htl_le, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, hinc_eq, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg := searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  obtain ⟨F_cur, hw⟩ := hsp_leg.1.witness
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by rw [hcl_eq]; exact h.cur_level.isLt
  have hmv0 : target_lvl.toNat < s.core.cur_level → target_lvl.toNat < c.max_vars := by
    intro hlt; have := hw.cur_level_le; have := hlen.core_ok.trail_end_le
    have := hlen.core_ok.cur_vars_le; omega
  have hm_f : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m := by
    unfold FullM6HdrMem at hm_m6
    exact sep_cast hm_m6 (by ac_rfl)
  subst hhp
  refine hFn (c.hdr, target_lvl, ()) m Q X ?_
  refine ⟨c, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R, rfl, hlen, hcl_lt,
    hmv0, hw.trail_lits_lt, hm_f, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' s'
    hlen' _ _ hcl_s' hpr_s' _ _ _ hbt_ok _ hm'
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    hbt_ok F0 F_cur hw (by rw [hcl_eq]; exact htl_le)
  have hll' : FullLastLearnedWf s' := by
    intro i hi
    have h0 := hsp_leg.2.2.2.1.1 i hi
    dsimp only [fullArenaClauseRefs] at h0 ⊢
    rw [hpr_s'.1.1]; exact h0
  have hinv' : FullM6HdrInv c F0 ext s' :=
    ⟨hcfg, hext, ⟨⟨hlen', ⟨F_cur, hw'⟩⟩, hsp_leg.2.1, hsp_leg.2.2.1,
      ⟨hll', hpr_s'.1.2 ▸ hsp_leg.2.2.2.1.2⟩, hsp_leg.2.2.2.2⟩⟩
  have hm_m6' : (FullM6HdrMem c ext s' ⋆ R) m' := by
    unfold FullM6HdrMem
    exact sep_cast hm' (by ac_rfl)
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext hlen' hm_m6'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hcl_to' := hdr_cur_level_toNat hlen' hw'.cur_level_le
  refine hQ (toFullHdr c s') ext (toArrVals s') m' hm6' hce' hb' hl'
    (searchSparseInv_of_legacy hinv'.sparse)
    (by rw [hcl_to']; change cl' = _; rw [hcl_s', hcl_eq])
    hfl_eq hoom_eq hinc_eq
    (by unfold SearchPrepMem; exact sep_cast hm_sp' (by ac_rfl))

/-- Adapt `Eliminate.Spec.fullEliminateM6Spec` over `SearchPrepMem`. -/
public theorem adapt_prep_eliminate {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_eliminate" Eliminate.Spec.fullEliminateM6Spec) :
    Γ.Has "kissat_eliminate"
      (eliminateSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg := searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  have hinv_leg : FullM6HdrInv c F0 ext s := ⟨hcfg, hext, hsp_leg⟩
  have hcl_s0 : s.core.cur_level = 0 := by rw [hcl_eq, hcl0]; rfl
  subst hhp
  refine hFn (c.hdr, initial, ()) m Q X ?_
  exact ⟨c, F0, ext, s, R, rfl, hinv_leg, hcl_s0, hm_m6,
    fun res ext' s' m' hinv' hcl' hfl' hr h20 hm' => by
      obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
        open_m6_split r preprocessArrs preprocessArrs_nodup hroot (.refl c) hpad_eq
          hinv'.cfgOk hinv'.extOk hinv'.sparse.lengths hm'
      have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
      have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
        dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
      exact hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl'
        (searchSparseInv_of_legacy hinv'.sparse)
        (by dsimp only [toFullHdr]; rw [hcl'])
        hfl_le hr h20 hm_sp'⟩

end LeanQbe.T.Examples.Kissat.Proof.Search