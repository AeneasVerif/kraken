/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas

/-!
# Compatibility Re-Export (`Cpc.Src.Header` → `Cpc.CheckCore.Src.{Header,HeaderLemmas}`)

Canonical shared `cpc_internal.h` C0 header (`0` proof imports) and `c0_record_bytes!` views now
live in `Cpc.CheckCore.Src.Header`, with wire equivalence theorems in `HeaderLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Src

export LeanQbe.T.Examples.Cpc.CheckCore.Src (
  CpcRawRec CpcSortRec CpcSymRec CpcNodeRec CpcStepHdr CpcScopeEntry
  CpcProbHdr CpcCertHdr CpcRomHdr CpcRomEntry CpcState
  bv32ToU32 int_toBytes4_eq_u32ToBytesLE
)

end LeanQbe.T.Examples.Cpc.Src
