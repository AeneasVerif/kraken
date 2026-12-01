/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base
public import LeanQbe.T.Examples.Kissat.Spec.Probe.kissat_probe_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Probe.kissat_probe

/-!
# Canonical Upward-Only Specification Hub for `Probe` (`Spec.Probe`)

Re-exports both per-function `Probe` contracts and defines `specs : List SpecEntry` matching
`Src.Probe.fns` 1-to-1 (`0` theorems, `0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Probe

open LeanQbe.T

/-- Canonical `2`-row `SpecEntry` table aligned 1-to-1 with `Src.Probe.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_probe_delta_ticks", [i64, .bool], [i64], probeDeltaTicksSpec, true⟩
  , ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Probe
