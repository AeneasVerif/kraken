module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Logic.CanonicalEnv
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
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem sigs_eq :
    Spec.Tiers.specs.map SpecEntry.sig = Src.Tiers.fns.map Fn.sig := by
  decide

public theorem segCert :
    SegCert Spec.Float64.specs Src.Tiers.fns Spec.Tiers.specs := by
  intro Γ hdeps hrows
  have hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec :=
    hdeps.has (e := ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩)
      (by simp [Spec.Float64.specs]) (by xfree)
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    hdeps.has (e := ⟨"f64u_add", [i64, i64], [i64], f64uAddSpec, true⟩)
      (by simp [Spec.Float64.specs]) (by xfree)
  have hSub : Γ.Has "f64u_sub" f64uSubSpec :=
    hdeps.has (e := ⟨"f64u_sub", [i64, i64], [i64], f64uSubSpec, true⟩)
      (by simp [Spec.Float64.specs]) (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    hdeps.has (e := ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩)
      (by simp [Spec.Float64.specs]) (by xfree)
  have hDiv : Γ.Has "f64u_div" f64uDivSpec :=
    hdeps.has (e := ⟨"f64u_div", [i64, i64], [i64], f64uDivSpec, true⟩)
      (by simp [Spec.Float64.specs]) (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec :=
    hdeps.has (e := ⟨"f64u_to_u64", [i64], [i64], f64uToU64Spec, true⟩)
      (by simp [Spec.Float64.specs]) (by xfree)
  have hInit : Γ.Has "kissat_tiers_init" tiersInitSpec :=
    hrows.has (e := ⟨"kissat_tiers_init", [i64], [], tiersInitSpec, true⟩)
      (by simp [Spec.Tiers.specs]) (by xfree)
  have hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec :=
    hrows.has (e := ⟨"kissat_tiers_ensure_init", [i64], [], tiersEnsureInitSpec, true⟩)
      (by simp [Spec.Tiers.specs]) (by xfree)
  have hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec :=
    hrows.has (e := ⟨"kissat_sync_tier_limits", [i64], [], syncTierLimitsSpec, true⟩)
      (by simp [Spec.Tiers.specs]) (by xfree)
  have hComputeMode : Γ.Has "kissat_compute_tier_limits_mode" computeTierLimitsModeSpec :=
    hrows.has (e := ⟨"kissat_compute_tier_limits_mode", [i64, i64], [],
      computeTierLimitsModeSpec, true⟩)
      (by simp [Spec.Tiers.specs]) (by xfree)
  have hComputeAndSet : Γ.Has "kissat_compute_and_set_tier_limits" computeAndSetTierLimitsSpec :=
    hrows.has (e := ⟨"kissat_compute_and_set_tier_limits", [i64], [],
      computeAndSetTierLimitsSpec, true⟩)
      (by simp [Spec.Tiers.specs]) (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec :=
    hrows.has (e := ⟨"kissat_decision_rate_init", [i64], [], decisionRateInitSpec, true⟩)
      (by simp [Spec.Tiers.specs]) (by xfree)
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

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
