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

public theorem sigs_eq :
    Spec.Tiers.specs.map SpecEntry.sig = Src.Tiers.fns.map Fn.sig := by
  decide

public theorem segCert :
    SegCert Spec.Float64.specs Src.Tiers.fns Spec.Tiers.specs := by
  intro Γ hdeps hrows
  have hFromU64 := has_f64u_from_u64 hdeps
  have hAdd := has_f64u_add hdeps
  have hSub := has_f64u_sub hdeps
  have hMul := has_f64u_mul hdeps
  have hDiv := has_f64u_div hdeps
  have hToU64 := has_f64u_to_u64 hdeps
  have hInit := has_kissat_tiers_init hrows
  have hEnsure := has_kissat_tiers_ensure_init hrows
  have hSync := has_kissat_sync_tier_limits hrows
  have hComputeMode := has_kissat_compute_tier_limits_mode hrows
  have hComputeAndSet := has_kissat_compute_and_set_tier_limits hrows
  have hDrInit := has_kissat_decision_rate_init hrows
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
  ⟨Src.Tiers.fns, Spec.Tiers.specs, Spec.Float64.specs, sigs_eq, Spec.Tiers.specs_noExit, segCert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
