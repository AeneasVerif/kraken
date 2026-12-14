/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part1
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part2
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_extend_cap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_scratch_cap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_arenas
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state_impl
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_fresh_variable
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Internal` (`Spec.Internal`)

Coalesced specification module defining `Internal` contracts and `specs` matching `Src.Internal.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64

/-- Small-footprint contract for `kissat_classify(h)`: reads `h.num_binary` and `h.num_irred`
and updates bit `1` (`bigbig`) of `watermark4` in `M6HdrExt`. -/
@[expose] def kissatClassifySpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (hd : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      let clauses := hd.num_binary + hd.num_irred
      let bigbig : Bool :=
        (100000#64).ult clauses && (clauses * 990#64).ule (hd.num_binary * 1000#64)
      let wm4 := wm4Read ext
      let wm4' := if bigbig then wm4 ||| 2#64 else wm4 &&& ~~~2#64
      ∀ ext' m',
        ext' = wm4Write ext wm4' →
        (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Canonical `14`-row `SpecEntry` table matching `Src.Internal.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], kissatInitFreshVariableSpec, true⟩
  , ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ]

/-- Full-array variant of `Spec.Internal.specs` (replaces `kissat_init_workspace` row with
`kissatInitWorkspaceFullSpec`, keeping `Spec.Internal.specs` unchanged for `Cec`/`Proof/`). -/
@[expose] def fullSpecs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceFullSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], kissatInitFreshVariableSpec, true⟩
  , ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Internal
