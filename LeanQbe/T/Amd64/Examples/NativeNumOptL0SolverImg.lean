/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.SkL0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Chk0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Chk1
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Chk2
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Lit
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Chk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Chk1
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Chk2

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0VerifiedSolver` (`47` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenL0VerifiedSolverImg := bwenL0VerifiedSolverCert.code
  from [NativeNumOpt.ds0, NativeNumOpt.ds1, NativeNumOpt.ds2, dsL0_0, dsL0_1]
  with [l0Chk0, l0Chk1, l0Chk2, l0Chk3, l0Chk4]
  using bwenL0VerifiedSolverMeta
  proof bwenL0VerifiedSolverCode_eq_flatten

public theorem bwenL0VerifiedSolver_abiClean :
    abiClean bwenL0VerifiedSolverCert.code = true := by
  rw [bwenL0VerifiedSolverCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    NativeNumOpt.abiClean_ds0, NativeNumOpt.abiClean_ds1, NativeNumOpt.abiClean_ds2,
    abiClean_dsL0_0, abiClean_dsL0_1, Bool.and_self]

public theorem bwenL0VerifiedSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0VerifiedSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0VerifiedSolverImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenL0VerifiedSolverCert.code = true
  rw [bwenL0VerifiedSolverCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    NativeNumOpt.noBareRel_ds0, NativeNumOpt.noBareRel_ds1, NativeNumOpt.noBareRel_ds2,
    noBareRel_dsL0_0, noBareRel_dsL0_1, Bool.and_self]

end LeanQbe.T.Amd64.Examples.NativeNumOptL0

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0SolverImg

public abbrev bwenL0VerifiedSolverImg :=
  LeanQbe.T.Amd64.Examples.NativeNumOptL0.bwenL0VerifiedSolverImg

public noncomputable abbrev bwenL0VerifiedSolverCert :=
  LeanQbe.T.Amd64.Examples.NativeNumOptL0.bwenL0VerifiedSolverCert

end LeanQbe.T.Amd64.Examples.NativeNumOptL0SolverImg
