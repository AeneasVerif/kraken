/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.SkCard
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Chk0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Chk1
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Chk2
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Lit
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Chk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Chk1
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Chk2

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0CardSolver` (`52` fns, `2` exports)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenL0CardSolverImg := bwenL0CardSolverCert.code
  from [NativeNumOpt.ds0, NativeNumOpt.ds1, NativeNumOpt.ds2, dsCard0, dsCard1, dsCard2]
  with [cardChk0, cardChk1, cardChk2, cardChk3, cardChk4, cardChk5]
  using bwenL0CardSolverMeta
  proof bwenL0CardSolverCode_eq_flatten

public theorem bwenL0CardSolver_abiClean :
    abiClean bwenL0CardSolverCert.code = true := by
  rw [bwenL0CardSolverCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    NativeNumOpt.abiClean_ds0, NativeNumOpt.abiClean_ds1, NativeNumOpt.abiClean_ds2,
    abiClean_dsCard0, abiClean_dsCard1, abiClean_dsCard2, Bool.and_self]

public theorem bwenL0CardSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardSolverImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenL0CardSolverCert.code = true
  rw [bwenL0CardSolverCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    NativeNumOpt.noBareRel_ds0, NativeNumOpt.noBareRel_ds1, NativeNumOpt.noBareRel_ds2,
    noBareRel_dsCard0, noBareRel_dsCard1, noBareRel_dsCard2, Bool.and_self]

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolverImg

public abbrev bwenL0CardSolverImg :=
  LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.bwenL0CardSolverImg

public noncomputable abbrev bwenL0CardSolverCert :=
  LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.bwenL0CardSolverCert

end LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolverImg
