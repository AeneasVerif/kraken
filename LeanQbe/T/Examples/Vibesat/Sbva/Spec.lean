/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base
public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor

/-!
# FrameCalc Specifications for `SBVA` 3-Hop Structured BVA (`Vibesat.Sbva.Spec`)

Canonical `XFree` contracts for the `6` functions in `Vibesat.Sbva.Src`:
- `sbvaVig3BuildSpec`: `5`-array contract (`watch_vec`, `repr`, `arena`, `watch_stk`, `work_stk2`)
  populating bounded 2-hop VIG scores in `work_stk2` (leaving `FullHdr` and all other arrays
  unchanged).
- `sbvaVig3EvalSpec`: `4`-array strictly read-only contract (`watch_vec`, `arena`, `watch_stk`,
  `work_stk2`) evaluating 3-hop VIG incidence affinity.
- `vibesat_sbva_scan_candidates` → `Kissat.Spec.Factor.factorScanCandidatesSpec`.
- `vibesat_sbva_try_literal` → `Kissat.Spec.Factor.factorTryLiteralSpec`.
- `vibesat_sbva_factor` → `Kissat.Spec.Factor.factorSpec`.
- `sbvaPreprocessSpec`: level-0 sparse-mode SBVA preprocessing pass preserving `SearchSparseInv`
  / `ExtUnsatSound` (`r = 20#64 → F0.Unsat`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Sbva.Spec

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Probe

/-- Exact `5`-array footprint of `vibesat_sbva_vig3_build`. -/
@[expose] def sbvaVig3BuildArrs : List ArrayFieldTag :=
  [.watch_vec, .repr, .arena, .watch_stk, .work_stk2]

/-- Exact `4`-array read-only footprint of `vibesat_sbva_vig3_eval`. -/
@[expose] def sbvaVig3EvalArrs : List ArrayFieldTag :=
  [.watch_vec, .arena, .watch_stk, .work_stk2]

/-- Small-footprint `5`-array contract for `vibesat_sbva_vig3_hop1_lit(h, sl, v0, n1)`. -/
@[expose] def sbvaVig3Hop1Spec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, _sl, _v0, _n1, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h sbvaVig3BuildArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) m ∧
      ∀ (n1' : BitVec 32) (w2' : List (BitVec 32)) (m' : Mem 64),
        w2'.length = vs.work_stk2.length →
        (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m' →
        Q (n1', ()) m'

/-- Small-footprint `5`-array contract for `vibesat_sbva_vig3_hop2_lit(h, l1, v0, v1, w1)`. -/
@[expose] def sbvaVig3Hop2Spec : Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, _l1, _v0, _v1, _w1, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h sbvaVig3BuildArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) m ∧
      ∀ (w2' : List (BitVec 32)) (m' : Mem 64),
        w2'.length = vs.work_stk2.length →
        (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m' →
        Q () m'

/-- Small-footprint `5`-array contract for `vibesat_sbva_vig3_build(h, f0)`. -/
@[expose] def sbvaVig3BuildSpec : Spec [i64, i32] [i32] :=
  fun (hp, _f0, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h sbvaVig3BuildArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) m ∧
      ∀ (n1 : BitVec 32) (w2' : List (BitVec 32)) (m' : Mem 64),
        w2'.length = vs.work_stk2.length →
        (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m' →
        Q (n1, ()) m'

/-- Small-footprint strictly read-only `4`-array contract for `vibesat_sbva_vig3_eval(h, cand)`. -/
@[expose] def sbvaVig3EvalSpec : Spec [i64, i32] [i32] :=
  fun (hp, _cand, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h sbvaVig3EvalArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h sbvaVig3EvalArrs vs ⋆ R) m ∧
      ∀ (score : BitVec 32), Q (score, ()) m

/-- Level-0 sparse-mode SBVA preprocessing contract over `ProbeMem` (matching `probeSpec`). -/
@[expose] def sbvaPreprocessSpec : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      ProbeSparseInv F0 h vs ∧
      (ProbeMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → ProbeSparseInv F0 h' vs') →
        (ProbeMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sbvaVig3Hop1Spec_xfree : Spec.XFree sbvaVig3Hop1Spec := by
  unfold sbvaVig3Hop1Spec; xfree

theorem sbvaVig3Hop2Spec_xfree : Spec.XFree sbvaVig3Hop2Spec := by
  unfold sbvaVig3Hop2Spec; xfree

theorem sbvaVig3BuildSpec_xfree : Spec.XFree sbvaVig3BuildSpec := by
  unfold sbvaVig3BuildSpec; xfree

theorem sbvaVig3EvalSpec_xfree : Spec.XFree sbvaVig3EvalSpec := by
  unfold sbvaVig3EvalSpec; xfree

theorem factorScanCandidatesSpec_xfree : Spec.XFree factorScanCandidatesSpec := by
  unfold factorScanCandidatesSpec; xfree

theorem factorTryLiteralSpec_xfree : Spec.XFree factorTryLiteralSpec := by
  unfold factorTryLiteralSpec; xfree

theorem factorSpec_xfree : Spec.XFree factorSpec := by
  unfold factorSpec; xfree

theorem sbvaPreprocessSpec_xfree : Spec.XFree sbvaPreprocessSpec := by
  unfold sbvaPreprocessSpec; xfree

/-- Canonical `8`-row `SpecEntry` table matching `Vibesat.Sbva.Src.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_sbva_vig3_hop1_lit", [i64, i32, i32, i32], [i32], sbvaVig3Hop1Spec, true⟩
  , ⟨"vibesat_sbva_vig3_hop2_lit", [i64, i32, i32, i32, i32], [], sbvaVig3Hop2Spec, true⟩
  , ⟨"vibesat_sbva_vig3_build", [i64, i32], [i32], sbvaVig3BuildSpec, true⟩
  , ⟨"vibesat_sbva_vig3_eval", [i64, i32], [i32], sbvaVig3EvalSpec, true⟩
  , ⟨"vibesat_sbva_scan_candidates", [i64, i32, i32, i64], [i32], factorScanCandidatesSpec, true⟩
  , ⟨"vibesat_sbva_try_literal", [i64, i32, i64], [.bool], factorTryLiteralSpec, true⟩
  , ⟨"vibesat_sbva_factor", [i64, i64], [i64], factorSpec, true⟩
  , ⟨"vibesat_sbva_preprocess", [i64, i64], [i64], sbvaPreprocessSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

end LeanQbe.T.Examples.Vibesat.Sbva.Spec
