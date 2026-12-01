/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part1
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part2
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_extend_cap
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_scratch_cap
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_arenas
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_fresh_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_classify
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical FrameCalc Certification Hub for `Internal` (`Proofs.Internal`)

Collects all `15` per-function FrameCalc WP proofs in `Proofs.Internal.*` (`framecalc.check true`,
`0` `Proof.*` imports) into `cert : SegCert ...`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Spec.Internal

public theorem kissatZeroTables1Spec_xfree : kissatZeroTables1Spec.XFree := by xfree
public theorem kissatZeroTables2Spec_xfree : kissatZeroTables2Spec.XFree := by xfree
public theorem kissatFixedBytesSpec_xfree : kissatFixedBytesSpec.XFree := by xfree
public theorem kissatInitPtrsSpec_xfree : kissatInitPtrsSpec.XFree := by xfree
public theorem kissatInitHeaderSpec_xfree : kissatInitHeaderSpec.XFree := by xfree
public theorem kissatCalcMaxVarsSpec_xfree : kissatCalcMaxVarsSpec.XFree := by xfree
public theorem kissatCalcExtendCapSpec_xfree : kissatCalcExtendCapSpec.XFree := by xfree
public theorem kissatCalcScratchCapSpec_xfree : kissatCalcScratchCapSpec.XFree := by xfree
public theorem kissatInitArenasSpec_xfree : kissatInitArenasSpec.XFree := by xfree
public theorem kissatInitStateImplSpec_xfree : kissatInitStateImplSpec.XFree := by xfree
public theorem kissatInitStateSpec_xfree : kissatInitStateSpec.XFree := by xfree
public theorem kissatInitWorkspaceSpec_xfree : kissatInitWorkspaceSpec.XFree := by xfree
public theorem kissatDeactivateVariableSpec_xfree : kissatDeactivateVariableSpec.XFree := by xfree
public theorem kissatInitFreshVariableSpec_xfree : kissatInitFreshVariableSpec.XFree := by xfree
public theorem kissatClassifySpec_xfree : kissatClassifySpec.XFree := by xfree

public theorem specs_nodup : (Spec.Internal.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Internal.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Internal.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Internal.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> xfree

public theorem specs_sigs :
    Spec.Internal.specs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig := by
  decide

public theorem mem_kissat_zero_tables_part1 :
    ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_zero_tables_part2 :
    ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_fixed_bytes :
    ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_ptrs :
    ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_header :
    ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_calc_max_vars :
    ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_calc_extend_cap :
    ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_calc_scratch_cap :
    ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_arenas :
    ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩ ∈
      Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_state_impl :
    ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      kissatInitStateImplSpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_state :
    ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
      kissatInitStateSpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_workspace :
    ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      kissatInitWorkspaceSpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_deactivate_variable :
    ⟨"kissat_deactivate_variable", [i64, i32, i32], [],
      kissatDeactivateVariableSpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_init_fresh_variable :
    ⟨"kissat_init_fresh_variable", [i64, i32], [],
      kissatInitFreshVariableSpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem mem_kissat_classify :
    ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ∈ Spec.Internal.specs := by
  simp [Spec.Internal.specs]

public theorem has_kissat_zero_tables_part1 {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
  Env.Sat.has h mem_kissat_zero_tables_part1 kissatZeroTables1Spec_xfree

public theorem has_kissat_zero_tables_part2 {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
  Env.Sat.has h mem_kissat_zero_tables_part2 kissatZeroTables2Spec_xfree

public theorem has_kissat_fixed_bytes {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
  Env.Sat.has h mem_kissat_fixed_bytes kissatFixedBytesSpec_xfree

public theorem has_kissat_init_ptrs {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec :=
  Env.Sat.has h mem_kissat_init_ptrs kissatInitPtrsSpec_xfree

public theorem has_kissat_init_header {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_header" kissatInitHeaderSpec :=
  Env.Sat.has h mem_kissat_init_header kissatInitHeaderSpec_xfree

public theorem has_kissat_calc_max_vars {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
  Env.Sat.has h mem_kissat_calc_max_vars kissatCalcMaxVarsSpec_xfree

public theorem has_kissat_calc_extend_cap {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
  Env.Sat.has h mem_kissat_calc_extend_cap kissatCalcExtendCapSpec_xfree

public theorem has_kissat_calc_scratch_cap {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
  Env.Sat.has h mem_kissat_calc_scratch_cap kissatCalcScratchCapSpec_xfree

public theorem has_kissat_init_arenas {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_arenas" kissatInitArenasSpec :=
  Env.Sat.has h mem_kissat_init_arenas kissatInitArenasSpec_xfree

public theorem has_kissat_init_state_impl {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
  Env.Sat.has h mem_kissat_init_state_impl kissatInitStateImplSpec_xfree

public theorem has_kissat_init_state {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_state" kissatInitStateSpec :=
  Env.Sat.has h mem_kissat_init_state kissatInitStateSpec_xfree

public theorem has_kissat_init_workspace {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_workspace" kissatInitWorkspaceSpec :=
  Env.Sat.has h mem_kissat_init_workspace kissatInitWorkspaceSpec_xfree

public theorem has_kissat_deactivate_variable {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec :=
  Env.Sat.has h mem_kissat_deactivate_variable kissatDeactivateVariableSpec_xfree

public theorem has_kissat_init_fresh_variable {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_init_fresh_variable" kissatInitFreshVariableSpec :=
  Env.Sat.has h mem_kissat_init_fresh_variable kissatInitFreshVariableSpec_xfree

public theorem has_kissat_classify {Γ : Env} (h : Γ.Sat Spec.Internal.specs) :
    Γ.Has "kissat_classify" kissatClassifySpec :=
  Env.Sat.has h mem_kissat_classify kissatClassifySpec_xfree

public theorem cert : SegCert Spec.Internal.deps Src.Internal.fns Spec.Internal.specs := by
  intro Γ hdeps hrows
  have hDimacs := hdeps.left.left.left
  have hFloat := hdeps.left.left.right
  have hHeap := hdeps.left.right
  have hTiers := hdeps.right
  have hHdr := Spec.Dimacs.has_kissat_parse_header hDimacs
  have hWmGet := Spec.Float64.has_kissat_get_watermark4 hFloat
  have hWmSet := Spec.Float64.has_kissat_set_watermark4 hFloat
  have hUp := Spec.Heap.has_kissat_bubble_up hHeap
  have hDown := Spec.Heap.has_kissat_bubble_down hHeap
  have hPush := Spec.Heap.has_kissat_push_heap hHeap
  have hTiersInit := Spec.Tiers.has_kissat_tiers_init hTiers
  have hZt1 := has_kissat_zero_tables_part1 hrows
  have hZt2 := has_kissat_zero_tables_part2 hrows
  have hFixed := has_kissat_fixed_bytes hrows
  have hPtrs := has_kissat_init_ptrs hrows
  have hInitHdr := has_kissat_init_header hrows
  have hMaxV := has_kissat_calc_max_vars hrows
  have hExt := has_kissat_calc_extend_cap hrows
  have hScr := has_kissat_calc_scratch_cap hrows
  have hArenas := has_kissat_init_arenas hrows
  have hImpl := has_kissat_init_state_impl hrows
  have hInitState := has_kissat_init_state hrows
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
         SpecEntry.Impl.of (kissat_deactivate_variable_wp Γ hUp hDown),
         SpecEntry.Impl.of (kissat_init_fresh_variable_wp Γ hPush),
         SpecEntry.Impl.of (kissat_classify_wp Γ hWmGet hWmSet),
         ⟨⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal
