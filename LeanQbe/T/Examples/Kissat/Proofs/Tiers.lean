module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_ensure_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_sync_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_compute_tier_limits_mode
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_compute_and_set_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_update_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_record_glue_used
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_tier1_limit
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_tier2_limit
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_delaying
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_bump_delay
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_reduce_delay
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_watermark
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_set_watermark
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_update
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_allow

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem specs_nodup : (Spec.Tiers.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Tiers.specs.all SpecEntry.noExit = true := rfl

public theorem sigs_eq :
    Spec.Tiers.specs.map SpecEntry.sig = Src.Tiers.fns.map Fn.sig := by
  decide

public theorem segCert :
    SegCert Spec.Float64.specs Src.Tiers.fns Spec.Tiers.specs := by
  intro Γ hdeps hrows
  have hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec := SpecTable.has_at hdeps 8 rfl (by xfree)
  have hAdd : Γ.Has "f64u_add" f64uAddSpec := SpecTable.has_at hdeps 3 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" f64uSubSpec := SpecTable.has_at hdeps 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec := SpecTable.has_at hdeps 5 rfl (by xfree)
  have hDiv : Γ.Has "f64u_div" f64uDivSpec := SpecTable.has_at hdeps 6 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec := SpecTable.has_at hdeps 9 rfl (by xfree)
  have hInit := has_kissat_tiers_init hrows
  have hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hComputeMode : Γ.Has "kissat_compute_tier_limits_mode" computeTierLimitsModeSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  have hComputeAndSet : Γ.Has "kissat_compute_and_set_tier_limits" computeAndSetTierLimitsSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec :=
    SpecTable.has_at hrows 15 rfl (by xfree)
  refine ⟨SpecEntry.Impl.of (kissat_tiers_init_wp Γ), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_tiers_ensure_init_wp Γ hInit), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_add_ticks_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_sync_tier_limits_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of
    (kissat_compute_tier_limits_mode_wp Γ hEnsure hSync hFromU64 hMul hToU64), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_compute_and_set_tier_limits_wp Γ hComputeMode), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_update_tier_limits_wp Γ hEnsure hComputeAndSet), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_record_glue_used_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_get_tier1_limit_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_get_tier2_limit_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_delaying_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_delay_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_reduce_delay_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_get_watermark_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_set_watermark_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_decision_rate_init_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_decision_rate_update_wp Γ hDrInit hFromU64 hSub hMul hAdd), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_decision_rate_allow_wp Γ hEnsure hSub hDiv), trivial⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Tiers.fns, Spec.Tiers.specs, Spec.Float64.specs, sigs_eq, specs_noExit, segCert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
