/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0CardSolver` (`55` fns, `4` exports)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenL0CardSolverImg := LeanQbe.T.LinkedCert.code bwenL0CardSolverCert
  exports ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes", "bwen_l0_card_solve_arena",
    "bwen_l0_card_path_arena"]

public theorem bwenL0CardSolver_abiClean :
    abiClean bwenL0CardSolverCert.code = true :=
  bwenL0CardSolverImg.shards.abiClean_prog

public theorem bwenL0CardSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardSolverImg.hostOf base).prog = true := by
  intro base _
  exact bwenL0CardSolverImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolverImg

public abbrev bwenL0CardSolverImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0Card.bwenL0CardSolverImg

public noncomputable abbrev bwenL0CardSolverCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0Card.bwenL0CardSolverCert

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolverImg
