/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Internal.ShimInit
import LeanQbe.T.Examples.Kissat.Proof.Internal.Shim

/-!
# Canonical Segment Certificate for `Kissat.Src.Internal` (`Proof.Internal.Cert`)

Proves `cert : SegCert Spec.deps Src.Internal.fns Spec.specs` via `CanonicalEnv`,
`Env.Sat.has`, `Spec.has_*`, and `SpecEntry.Impl.of` (`15` functions, UNSAT soundness scope).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Proof.Internal.Spec

theorem cert : SegCert Spec.deps Src.Internal.fns Spec.specs := by
  intro Γ hdeps hrows
  have hTr : Γ.Sat Tiers.Spec.specs := Env.Sat.right hdeps
  have hHp : Γ.Sat Heap.Spec.specs := Env.Sat.right (Env.Sat.left hdeps)
  have hFl : Γ.Sat Float64.Spec.specs := Env.Sat.right (Env.Sat.left (Env.Sat.left hdeps))
  have hDi : Γ.Sat Dimacs.Spec.specs := Env.Sat.left (Env.Sat.left (Env.Sat.left hdeps))
  have hHdr := Dimacs.Spec.has_kissat_parse_header hDi
  have hGet : Γ.Has "kissat_get_watermark4" (m6HdrW2aSpec [] [i64]) :=
    Float64.Spec.has_m6Wm4Get_to_w2a
      (Env.Sat.has hFl (List.getElem_mem (l := Float64.Spec.specs) (n := 13) (by decide))
        Float64.Spec.m6Wm4GetSpec_xfree)
  have hSet : Γ.Has "kissat_set_watermark4" (m6HdrW2aSpec [i64] []) :=
    Env.Sat.has hFl (List.getElem_mem (l := Float64.Spec.specs) (n := 14) (by decide))
      (fun _ _ _ _ _ h => m6HdrW2aSpec_monoX h)
  have hUp := Heap.Spec.has_kissat_bubble_up hHp
  have hDown := Heap.Spec.has_kissat_bubble_down hHp
  have hHeapPush := Heap.Spec.has_kissat_push_heap hHp
  have hHdrInit := Tiers.Spec.has_kissat_tiers_init hTr
  have hZt1 := Spec.has_kissat_zero_tables_part1 hrows
  have hZt2 := Spec.has_kissat_zero_tables_part2 hrows
  have hFixed := Spec.has_kissat_fixed_bytes hrows
  have hPtrs := Spec.has_kissat_init_ptrs hrows
  have hInitHdr := Spec.has_kissat_init_header hrows
  have hMaxV := Spec.has_kissat_calc_max_vars hrows
  have hExt := Spec.has_kissat_calc_extend_cap hrows
  have hScr := Spec.has_kissat_calc_scratch_cap hrows
  have hArenas := Spec.has_kissat_init_arenas hrows
  have hInitM5 := Spec.has_kissat_init_state_impl hrows
  have hInitState := Spec.has_kissat_init_state hrows
  exact
    ⟨ SpecEntry.Impl.of (ShimInit.kissat_zero_tables_part1_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_zero_tables_part2_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_fixed_bytes_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_init_ptrs_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_init_header_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_calc_max_vars_shim Γ hFixed)
    , SpecEntry.Impl.of (ShimInit.kissat_calc_extend_cap_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_calc_scratch_cap_shim Γ)
    , SpecEntry.Impl.of (ShimInit.kissat_init_arenas_shim Γ hPtrs)
    , SpecEntry.Impl.of
        (Shim.kissat_init_state_impl_shim Γ hHdr hFixed hMaxV hExt hScr hArenas hInitHdr
          hZt1 hZt2)
    , SpecEntry.Impl.of (Shim.kissat_init_state_shim Γ hInitM5)
    , SpecEntry.Impl.of (Shim.kissat_init_workspace_shim Γ hInitState hHdrInit)
    , SpecEntry.Impl.of (Shim.kissat_deactivate_variable_shim Γ hUp hDown)
    , SpecEntry.Impl.of (Shim.kissat_init_fresh_variable_shim Γ hHeapPush)
    , SpecEntry.Impl.of (Shim.kissat_classify_shim Γ hGet hSet)
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Internal
