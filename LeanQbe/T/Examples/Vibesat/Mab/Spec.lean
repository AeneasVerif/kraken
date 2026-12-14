/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Vibesat.Mab.Ref

/-!
# FrameCalc Specifications for `Kissat-MAB` UCB1 Bandit (`Vibesat.Mab.Spec`)

Canonical `XFree` contracts for the `6` functions in `Vibesat.Mab.Src`:
- `mabIlog2Spec`, `mabIsqrtSpec`, `mabEpochRewardSpec`: exact pure functional specs.
- `mabUcb1SelectSpec`: exact `ucb1SelectRef` UCB1 arm selection over `rewards`/`pulls` arrays.
- `mabApplyArmSpec`: `5`-array heuristic update (`flags`, `heap`, `pos`, `score`, `q_stamp`).
- `mabSwitchModeSpec`: full `SearchMem` mode-switch + UCB1 bandit contract preserving
  `SearchSparseInv`, `M6Geom`, `ArrLensOk`, `fuel`, `oom`, and all core solver fields.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Mab.Spec

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Mab.Ref
open Kraken.Bedrock2.Test

/-- Exact `5`-array footprint of `vibesat_mab_apply_arm(h, arm)`. -/
@[expose] def mabApplyArrs : List ArrayFieldTag :=
  [.flags, .heap, .pos, .score, .q_stamp]

/-- Spatial footprint of `vibesat_mab_apply_arm`. -/
@[expose] def MabApplyMem (hp : BitVec 64) (h : FullHdr)
    (fl hpa ps qs : List (BitVec 32)) (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.heap hpa ⋆
  array (t := i32) h.pos ps ⋆
  array (t := i64) h.score sc ⋆
  array (t := i32) h.q_stamp qs

/-- Exact functional specification of `vibesat_mab_ilog2(x)`. -/
@[expose] def mabIlog2Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (BitVec.ofNat 64 (ilog2Ref x.toNat), ()) m

/-- Exact functional specification of `vibesat_mab_isqrt(x)`. -/
@[expose] def mabIsqrtSpec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (BitVec.ofNat 64 (isqrtRef x.toNat), ()) m

/-- Exact functional specification of `vibesat_mab_epoch_reward(bumped, confls)`. -/
@[expose] def mabEpochRewardSpec : Spec [i64, i64] [i64] :=
  fun (bumped, confls, ()) m Q _ =>
    Q (BitVec.ofNat 64 (mabEpochRewardRef bumped.toNat confls.toNat), ()) m

/-- Functional specification of `vibesat_mab_ucb1_select(rewards, pulls, n_arms, total, c)`. -/
@[expose] def mabUcb1SelectSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rewPtr, pulPtr, nArms, total, cQ16, ()) m Q _ =>
    ∃ (rews puls : List (BitVec 64)) (R : Mem 64 → Prop),
      nArms.toNat ≤ rews.length ∧
      nArms.toNat ≤ puls.length ∧
      nArms.toNat < 2 ^ 60 ∧
      (array (t := i64) rewPtr rews ⋆ array (t := i64) pulPtr puls ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (ucb1SelectRef (rews.map BitVec.toNat) (puls.map BitVec.toNat)
            nArms.toNat total.toNat cQ16.toNat), ()) m

/-- Small-footprint `5`-array contract for `vibesat_mab_apply_arm(h, arm)`. -/
@[expose] def mabApplyArmSpec : Spec [i64, i64] [] :=
  fun (hp, _arm, ()) m Q _ =>
    ∃ (h : FullHdr) (fl hpa ps qs : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.cur_vars.toNat ≤ fl.length ∧
      h.cur_vars.toNat ≤ hpa.length ∧
      h.cur_vars.toNat ≤ ps.length ∧
      h.cur_vars.toNat ≤ sc.length ∧
      h.cur_vars.toNat ≤ qs.length ∧
      (MabApplyMem hp h fl hpa ps qs sc ⋆ R) m ∧
      ∀ (hl' : BitVec 64) (hpa' ps' : List (BitVec 32)) (sc' : List (BitVec 64))
        (m' : Mem 64),
        hpa'.length = hpa.length →
        ps'.length = ps.length →
        sc'.length = sc.length →
        (MabApplyMem hp (h.set_heap_len hl') fl hpa' ps' qs sc' ⋆ R) m' →
        Q () m'

/-- Full `SearchMem` contract for `vibesat_mab_switch_mode(h)`: preserves `M6Geom`, `ArrLensOk`,
`SearchSparseInv`, `fuel`, `oom`, and all core solver fields (decision heuristic updates never
invalidate solver soundness). -/
@[expose] def mabSwitchModeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' →
        h.CfgEq h' →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.wlen = h.wlen →
        h'.trail_end = h.trail_end →
        h'.propagated = h.propagated →
        h'.cur_level = h.cur_level →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.inconsistent = h.inconsistent →
        h'.dense_mode = h.dense_mode →
        h'.extend_len = h.extend_len →
        h'.fuel = h.fuel →
        h'.oom = h.oom →
        ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        (SearchMem hp h' ext' vs' ⋆ R) m' →
        Q () m'

theorem mabIlog2Spec_xfree : Spec.XFree mabIlog2Spec := by
  unfold mabIlog2Spec; xfree

theorem mabIsqrtSpec_xfree : Spec.XFree mabIsqrtSpec := by
  unfold mabIsqrtSpec; xfree

theorem mabEpochRewardSpec_xfree : Spec.XFree mabEpochRewardSpec := by
  unfold mabEpochRewardSpec; xfree

theorem mabUcb1SelectSpec_xfree : Spec.XFree mabUcb1SelectSpec := by
  unfold mabUcb1SelectSpec; xfree

theorem mabApplyArmSpec_xfree : Spec.XFree mabApplyArmSpec := by
  unfold mabApplyArmSpec; xfree

theorem mabSwitchModeSpec_xfree : Spec.XFree mabSwitchModeSpec := by
  unfold mabSwitchModeSpec; xfree

/-- Canonical `6`-row `SpecEntry` table matching `Vibesat.Mab.Src.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_mab_ilog2", [i64], [i64], mabIlog2Spec, true⟩
  , ⟨"vibesat_mab_isqrt", [i64], [i64], mabIsqrtSpec, true⟩
  , ⟨"vibesat_mab_epoch_reward", [i64, i64], [i64], mabEpochRewardSpec, true⟩
  , ⟨"vibesat_mab_ucb1_select", [i64, i64, i64, i64, i64], [i64], mabUcb1SelectSpec, true⟩
  , ⟨"vibesat_mab_apply_arm", [i64, i64], [], mabApplyArmSpec, true⟩
  , ⟨"vibesat_mab_switch_mode", [i64], [], mabSwitchModeSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

end LeanQbe.T.Examples.Vibesat.Mab.Spec
