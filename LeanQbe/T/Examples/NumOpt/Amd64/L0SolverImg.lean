/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0VerifiedSolver` (`55` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenL0VerifiedSolverImg := LeanQbe.T.LinkedCert.code bwenL0VerifiedSolverCert
  exports ["bwen_l0_vsolv_solve_and_check_bytes", "bwen_l0_verified_solve_arena"]

public theorem bwenL0VerifiedSolver_abiClean :
    abiClean bwenL0VerifiedSolverCert.code = true :=
  bwenL0VerifiedSolverImg.shards.abiClean_prog

public theorem bwenL0VerifiedSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0VerifiedSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0VerifiedSolverImg.hostOf base).prog = true := by
  intro base _
  exact bwenL0VerifiedSolverImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0SolverImg

public abbrev bwenL0VerifiedSolverImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0.bwenL0VerifiedSolverImg

public noncomputable abbrev bwenL0VerifiedSolverCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0.bwenL0VerifiedSolverCert

end LeanQbe.T.Examples.NumOpt.Amd64.L0SolverImg
