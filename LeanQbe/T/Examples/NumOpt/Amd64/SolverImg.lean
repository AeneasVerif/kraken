/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.VerifiedSolver` (`58` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenVerifiedSolverImg := LeanQbe.T.LinkedCert.code bwenVerifiedSolverCert
  exports ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]

public theorem bwenVerifiedSolver_abiClean : abiClean bwenVerifiedSolverCert.code = true :=
  bwenVerifiedSolverImg.shards.abiClean_prog

public theorem bwenVerifiedSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenVerifiedSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenVerifiedSolverImg.hostOf base).prog = true := by
  intro base _
  exact bwenVerifiedSolverImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.Convex

namespace LeanQbe.T.Examples.NumOpt.Amd64.SolverImg

public abbrev bwenVerifiedSolverImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.Convex.bwenVerifiedSolverImg

public noncomputable abbrev bwenVerifiedSolverCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.Convex.bwenVerifiedSolverCert

end LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
