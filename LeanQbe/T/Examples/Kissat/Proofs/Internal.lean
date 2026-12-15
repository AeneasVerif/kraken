/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part1
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part2
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_fixed_bytes
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_header
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_extend_cap
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_scratch_cap
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_arenas
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_workspace
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_fresh_variable
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_classify

/-!
# Canonical FrameCalc Certification Hub for `Internal` (`Proofs.Internal`)

Collects all `14` per-function FrameCalc WP proofs in `Proofs.Internal.*` (`framecalc.check true`,
`0` `Proof.*` imports) into `cert` and `fullCert`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Spec.Internal

@[expose] public def deps : List SpecEntry :=
  Spec.Dimacs.specs ++ Spec.Float64.specs ++ Spec.Heap.specs ++ Spec.Limits.specs ++
    Spec.Tiers.specs

public theorem specs_nodup : (Spec.Internal.specs.map SpecEntry.name).Nodup := by decide

public theorem fullSpecs_nodup : (Spec.Internal.fullSpecs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Internal.specs.all SpecEntry.noExit = true := rfl

public theorem fullSpecs_noExit : Spec.Internal.fullSpecs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Internal.specs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig := by
  decide

public theorem fullSpecs_sigs :
    Spec.Internal.fullSpecs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig := by
  decide

public theorem cert : SegCert deps Src.Internal.fns Spec.Internal.specs := by
  intro Γ hdeps hrows
  have hDimacs := hdeps.left.left.left.left
  have hFloat := hdeps.left.left.left.right
  have hHeap := hdeps.left.left.right
  have hLimits := hdeps.left.right
  have hTiers := hdeps.right
  have hHdr := SpecTable.has_at hDimacs 5 rfl (fun _ _ _ _ _ h => h)
  have hInv : Γ.Has "f64u_inv_u64" Spec.Float64.f64uInvU64Spec :=
    SpecTable.has_at hFloat 7 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hFloat 4 rfl (by xfree)
  have hWmGet : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFloat 14 rfl (by xfree)
  have hWmSet : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFloat 15 rfl (by xfree)
  have hPush := SpecTable.has_at hHeap 2 rfl (fun _ _ _ _ _ h => h)
  have hMark : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLimits 14 rfl (by xfree)
  have hTiersInit : Γ.Has "kissat_tiers_init" Spec.Tiers.tiersInitSpec :=
    SpecTable.has_at hTiers 0 rfl (by xfree)
  have hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
    SpecTable.has_at hrows 2 rfl (by xfree)
  have hPtrs : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  have hMaxV : Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hExt : Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
    SpecTable.has_at hrows 6 rfl (by xfree)
  have hScr : Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
    SpecTable.has_at hrows 7 rfl (by xfree)
  have hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec :=
    SpecTable.has_at hrows 8 rfl (by xfree)
  have hImpl : Γ.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
    SpecTable.has_at hrows 9 rfl (by xfree)
  have hInitState : Γ.Has "kissat_init_state" kissatInitStateSpec :=
    SpecTable.has_at hrows 10 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_zero_tables_part1_wp Γ),
         SpecEntry.Impl.of (kissat_zero_tables_part2_wp Γ),
         SpecEntry.Impl.of (kissat_fixed_bytes_wp Γ),
         SpecEntry.Impl.of (kissat_init_ptrs_wp Γ),
         SpecEntry.Impl.of (kissat_init_header_wp Γ),
         SpecEntry.Impl.of (kissat_calc_max_vars_wp Γ hFixed),
         SpecEntry.Impl.of (kissat_calc_extend_cap_wp Γ),
         SpecEntry.Impl.of (kissat_calc_scratch_cap_wp Γ),
         SpecEntry.Impl.of (kissat_init_arenas_wp Γ hPtrs),
         SpecEntry.Impl.of (kissat_init_state_impl_wp Γ
           hHdr hFixed hMaxV hExt hScr hArenas hInitHdr hZt1 hZt2),
         SpecEntry.Impl.of (kissat_init_state_wp Γ hImpl),
         SpecEntry.Impl.of (kissat_init_workspace_wp Γ hInitState hTiersInit),
         SpecEntry.Impl.of (kissat_init_fresh_variable_wp Γ hInv hSub hMark hPush),
         SpecEntry.Impl.of (kissat_classify_wp Γ hWmGet hWmSet),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Internal.fns, Spec.Internal.specs, deps, specs_sigs, specs_noExit, cert⟩

/-- Full-array segmented soundness certificate for `Src.Internal` (`Spec.Internal.fullSpecs`). -/
public theorem fullCert : SegCert deps Src.Internal.fns Spec.Internal.fullSpecs := by
  intro Γ hdeps hrows
  have hDimacs := hdeps.left.left.left.left
  have hFloat := hdeps.left.left.left.right
  have hHeap := hdeps.left.left.right
  have hLimits := hdeps.left.right
  have hTiers := hdeps.right
  have hHdr := SpecTable.has_at hDimacs 5 rfl (fun _ _ _ _ _ h => h)
  have hInv : Γ.Has "f64u_inv_u64" Spec.Float64.f64uInvU64Spec :=
    SpecTable.has_at hFloat 7 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hFloat 4 rfl (by xfree)
  have hWmGet : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFloat 14 rfl (by xfree)
  have hWmSet : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFloat 15 rfl (by xfree)
  have hPush := SpecTable.has_at hHeap 2 rfl (fun _ _ _ _ _ h => h)
  have hMark : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLimits 14 rfl (by xfree)
  have hTiersInit : Γ.Has "kissat_tiers_init" Spec.Tiers.tiersInitSpec :=
    SpecTable.has_at hTiers 0 rfl (by xfree)
  have hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
    SpecTable.has_at hrows 2 rfl (by xfree)
  have hPtrs : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  have hMaxV : Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hExt : Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
    SpecTable.has_at hrows 6 rfl (by xfree)
  have hScr : Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
    SpecTable.has_at hrows 7 rfl (by xfree)
  have hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec :=
    SpecTable.has_at hrows 8 rfl (by xfree)
  have hImpl : Γ.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
    SpecTable.has_at hrows 9 rfl (by xfree)
  have hInitState : Γ.Has "kissat_init_state" kissatInitStateSpec :=
    SpecTable.has_at hrows 10 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_zero_tables_part1_wp Γ),
         SpecEntry.Impl.of (kissat_zero_tables_part2_wp Γ),
         SpecEntry.Impl.of (kissat_fixed_bytes_wp Γ),
         SpecEntry.Impl.of (kissat_init_ptrs_wp Γ),
         SpecEntry.Impl.of (kissat_init_header_wp Γ),
         SpecEntry.Impl.of (kissat_calc_max_vars_wp Γ hFixed),
         SpecEntry.Impl.of (kissat_calc_extend_cap_wp Γ),
         SpecEntry.Impl.of (kissat_calc_scratch_cap_wp Γ),
         SpecEntry.Impl.of (kissat_init_arenas_wp Γ hPtrs),
         SpecEntry.Impl.of (kissat_init_state_impl_wp Γ
           hHdr hFixed hMaxV hExt hScr hArenas hInitHdr hZt1 hZt2),
         SpecEntry.Impl.of (kissat_init_state_wp Γ hImpl),
         SpecEntry.Impl.of (kissat_init_workspace_full_wp Γ hInitState hTiersInit),
         SpecEntry.Impl.of (kissat_init_fresh_variable_wp Γ hInv hSub hMark hPush),
         SpecEntry.Impl.of (kissat_classify_wp Γ hWmGet hWmSet),
         ⟨⟩⟩

@[expose] public def fullSubsysCert : SubsystemCert :=
  ⟨Src.Internal.fns, Spec.Internal.fullSpecs, deps, fullSpecs_sigs, fullSpecs_noExit,
    fullCert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal
