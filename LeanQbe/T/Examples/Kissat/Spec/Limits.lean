/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_isqrt
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ilog10
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_tick_reluctant
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta_probe
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_update_smooth
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_fill_u64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_max_u64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_elim_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_lcg_next
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_swap_averages
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Limits` (`Spec.Limits`)

Re-exports all `17` per-function `Limits` contracts and defines `specs` in exact 1-to-1 row
order matching `Src.Limits.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T

/-- Canonical `17`-row `SpecEntry` table matching `Src.Limits.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_isqrt",            [i64],           [i64], isqrtSpec,            true⟩
  , ⟨"kissat_ilog10",           [i64],           [i64], ilog10Spec,           true⟩
  , ⟨"kissat_tick_reluctant",   [i64],           [],    tickReluctantSpec,    true⟩
  , ⟨"kissat_scale_delta_probe",[i64, i64],      [i64], scaleDeltaProbeSpec,  true⟩
  , ⟨"kissat_update_smooth",    [i64, i64],      [],    updateSmoothSpec,     true⟩
  , ⟨"kissat_scale_delta",      [i64, i64],      [i64], scaleDeltaSpec,       true⟩
  , ⟨"kissat_fill_u64",         [i64, i64, i64], [],    fillU64Spec,          true⟩
  , ⟨"kissat_sort_u32",         [i64, i32],      [],    sortU32Spec,          true⟩
  , ⟨"kissat_max_u64",          [i64, i64],      [i64], maxU64Spec,           true⟩
  , ⟨"kissat_elim_delta_ticks", [i64, .bool],    [i64], elimDeltaTicksSpec,   true⟩
  , ⟨"kissat_lcg_next",         [i64],           [i64], lcgNextSpec,          true⟩
  , ⟨"kissat_ext_get64",        [i64, i64],      [i64], extGet64Spec,         true⟩
  , ⟨"kissat_ext_set64",        [i64, i64, i64], [],    extSet64Spec,         true⟩
  , ⟨"kissat_dec_clause_count", [i64, i32],      [],    decClauseCountSpec,   true⟩
  , ⟨"kissat_mark_added_literal",[i64, i32],     [],    markAddedLiteralSpec, true⟩
  , ⟨"kissat_mode_state_init",  [i64],           [],    modeStateInitSpec,    true⟩
  , ⟨"kissat_swap_averages",    [i64, i64, i64], [],    swapAveragesSpec,     true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Limits
