/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art

/-!
# Computable Emission Data for Hybrid `CEC + Kissat + Bitblast + ARiSCA` on AAPCS64 Arm64

Pure computable function list `fns` (deduplicating Kissat's `u64_mul128` in favor of
`baHostFns`) and matching oracle hint list `hints` with zero arch cert imports, linked directly
to `Cec.Build.Arm64.HybLinked.cecHybCert` via `cecHyb_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.HybEmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.Arm64

/-- Combined ARiSCA + Bitblast + Kissat (deduped) + CEC Core + CEC Art function list
matching `HybLinked.cecHybCert` order. -/
@[expose] def fns : List Fn :=
  (AEmitData.fns ++
    ((LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
      LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns.filter
        (fun fn => fn.name != "u64_mul128"))) ++
  (LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns ++
    LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_art_fns)

/-- Combined hint list matching `HybLinked.cecHybCert.chunks` (dropping Kissat chunk `10`
`u64_mul128`). -/
@[expose] def hints : List armIsa.Hints :=
  ((AEmitData.hints ++
    (KEmitData.kissatHints.take 10 ++ KEmitData.kissatHints.drop 11)) ++
    LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints) ++
  LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art.hints

end LeanQbe.T.Examples.Cec.Build.Arm64.HybEmitData
