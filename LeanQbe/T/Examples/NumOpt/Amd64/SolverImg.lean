/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Chk

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.VerifiedSolver` (`55` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenVerifiedSolverImg := bwenVerifiedSolverCert.code
  from [ds0, ds1, ds2, ds3, ds4]
  with [sChk0, sChk1, sChk2, sChk3, sChk4]
  using bwenVerifiedSolverMeta
  proof bwenVerifiedSolverCode_eq_flatten

public theorem bwenVerifiedSolver_abiClean : abiClean bwenVerifiedSolverCert.code = true := by
  rw [bwenVerifiedSolverCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, Bool.and_self]

public theorem bwenVerifiedSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenVerifiedSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenVerifiedSolverImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenVerifiedSolverCert.code = true
  rw [bwenVerifiedSolverCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, noBareRel_ds4, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.Convex

namespace LeanQbe.T.Examples.NumOpt.Amd64.SolverImg

public abbrev bwenVerifiedSolverImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.Convex.bwenVerifiedSolverImg

public noncomputable abbrev bwenVerifiedSolverCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.Convex.bwenVerifiedSolverCert

end LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
