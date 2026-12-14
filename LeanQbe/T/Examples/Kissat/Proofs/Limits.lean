/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_isqrt
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ilog10
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_tick_reluctant
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_scale_delta_probe
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_update_smooth
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_scale_delta
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_fill_u64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_sort_u32
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_max_u64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_elim_delta_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_lcg_next
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ext_get64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ext_set64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_dec_clause_count
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_mark_added_literal
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_mode_state_init
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_swap_averages

/-!
# Canonical FrameCalc Certification Hub for `Limits` (`Proofs.Limits`)

Collects all `17` per-function FrameCalc WP proofs in `Proofs.Limits.*` (`framecalc.check true`,
`0` `Proof.*` imports) into `cert : SegCert Spec.Float64.specs Src.Limits.fns Spec.Limits.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem specs_nodup : (Spec.Limits.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Limits.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Limits.specs.map SpecEntry.sig = Src.Limits.fns.map Fn.sig := by
  decide

public theorem cert : SegCert Spec.Float64.specs Src.Limits.fns Spec.Limits.specs := by
  intro Γ hdeps hrows
  have hFromU64 : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    SpecTable.has_at hdeps 8 rfl (by xfree)
  have hAdd : Γ.Has "f64u_add" Spec.Float64.f64uAddSpec :=
    SpecTable.has_at hdeps 3 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hdeps 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hdeps 5 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hdeps 9 rfl (by xfree)
  have hLog10 : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    SpecTable.has_at hdeps 12 rfl (by xfree)
  have hMax : Γ.Has "kissat_max_u64" maxU64Spec := SpecTable.has_at hrows 8 rfl (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec := SpecTable.has_at hrows 11 rfl (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec := SpecTable.has_at hrows 12 rfl (by xfree)
  have hInit : Γ.Has "kissat_mode_state_init" modeStateInitSpec :=
    SpecTable.has_at hrows 15 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_isqrt_wp Γ),
         SpecEntry.Impl.of (kissat_ilog10_wp Γ),
         SpecEntry.Impl.of (kissat_tick_reluctant_wp Γ),
         SpecEntry.Impl.of (kissat_scale_delta_probe_wp Γ hLog10 hSub hMul hAdd hFromU64 hToU64),
         SpecEntry.Impl.of (kissat_update_smooth_wp Γ hFromU64 hSub hMul hAdd),
         SpecEntry.Impl.of (kissat_scale_delta_wp Γ hLog10 hSub hMul hAdd hFromU64 hToU64),
         SpecEntry.Impl.of (kissat_fill_u64_wp Γ),
         SpecEntry.Impl.of (kissat_sort_u32_wp Γ),
         SpecEntry.Impl.of (kissat_max_u64_wp Γ),
         SpecEntry.Impl.of (kissat_elim_delta_ticks_wp Γ hMax),
         SpecEntry.Impl.of (kissat_lcg_next_wp Γ),
         SpecEntry.Impl.of (kissat_ext_get64_wp Γ),
         SpecEntry.Impl.of (kissat_ext_set64_wp Γ),
         SpecEntry.Impl.of (kissat_dec_clause_count_wp Γ),
         SpecEntry.Impl.of (kissat_mark_added_literal_wp Γ hGet64 hSet64),
         SpecEntry.Impl.of (kissat_mode_state_init_wp Γ hGet64 hSet64),
         SpecEntry.Impl.of (kissat_swap_averages_wp Γ hInit hGet64 hSet64),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Limits.fns, Spec.Limits.specs, Spec.Float64.specs, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Limits
