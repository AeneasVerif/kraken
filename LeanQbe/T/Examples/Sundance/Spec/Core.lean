/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver

/-!
# Shared Sundance Checker Core Spec Alias (`Sundance.Spec.Core`)

100% theorem-free `[P-Spec]`-pure alias binding Sundance onto the unified `Cpc.CheckCore.Spec`
workspace `StateLens` (`CpcWork`, `cpcWorkSchema`, `CpcWorkReady`), 128-byte `CpcState`, and
`mode_flags` (`CPC_MODE_SUNDANCE = 7#64`) shared by both `cpc_check_bytes` and
`sundance_check_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Core

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

@[expose] public section

/-- Canonical `mode_flags` bitmask for `sundance_check_bytes` (`ALLOW_REAL | ALLOW_DT_QUANT |
ALLOW_SUB_EXT = 7#64`). -/
def sundanceModeFlags : BitVec 64 := 7#64

/-- Unified 128-byte checker state header shared with `Cpc.CheckCore`. -/
abbrev SundanceCheckStateCore := CpcState

/-- Unified 5-slice workspace `StateLens` tag shared with `Cpc.CheckCore`. -/
abbrev SundanceWorkTag := CpcWorkTag

/-- Unified 5-slice workspace store shared with `Cpc.CheckCore`. -/
abbrev SundanceWork := CpcWork

/-- Unified 5-slice workspace `Ws.Schema` shared with `Cpc.CheckCore`. -/
abbrev sundanceWorkSchema := cpcWorkSchema

/-- Post-validation carved workspace invariant shared with `Cpc.CheckCore`. -/
abbrev SundanceWorkReady := CpcWorkReady

/-- Active pre-validated step rule context in `CPC_MODE_SUNDANCE` (`WfMode.fullDtQuant`). -/
abbrev SundanceStepRuleActiveCtx := RawStepRuleActiveCtx .fullDtQuant

/-- Mode-parameterized Pass-2 replay certificate validity specialized to `sundanceModeFlags`. -/
abbrev SundanceProofOkCore := RawProofOkExt sundanceModeFlags

end

end LeanQbe.T.Examples.Sundance.Spec.Core
