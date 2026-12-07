/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realizations of `GrindCheckers.Linarith` (`LFK1` + `ORD1`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `orderCert` / `orderImg` / `orderReal`: closed host-free x86-64 realization of `orderUnit`
  exporting `["order_check_unsat_bytes"]`.
- `lfkCert` / `lfkImg` / `lfkReal`: closed host-free x86-64 realization of `lfkUnit`
  (`7` `LcnfC0BigNum` primitives + `10` `lfk_*` functions) exporting `["lfk_check_bytes"]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeGrindLinarith

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. `ORD1` Direct Bellman-Ford Negative-Cycle Solver (`orderReal`) -/

open scoped LeanQbe.T in
linked_seg_cert! orderCert
  x64Target x64Layout x64LegalTarget x64LabelClean orderUnit.mod (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image orderImg := orderCert.code exports ["order_check_unsat_bytes"]

public theorem order_abiClean : abiClean orderCert.code = true := by
  t_kernel_rfl

public theorem order_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + orderImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (orderImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck orderImg.check base).prog = true
  rw [(checkImage_loaded orderImg.check base hfit).1]
  t_kernel_rfl

/-- Closed host-free x86-64 realization of `orderUnit` (`<= std3`, `abiClean`). -/
@[expose, native_realization] public noncomputable def orderReal :
    Realization byteSem orderUnit :=
  realizeLinked orderUnit orderCert (by decide)
    orderImg ["order_check_unsat_bytes"] (ImageOk.of_checkValidNat orderImg.valid)
    orderImg.hostOf orderImg.loaded order_abiClean order_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `order_check_unsat_bytes`. -/
public theorem orderX64_spec (workLen : Nat) :
    orderImg.Spec byteSem (orderDom workLen) "order_check_unsat_bytes"
      (orderAbi workLen) orderPost :=
  orderReal.lift List.mem_cons_self (order_callSpec workLen)

/-! ## 2. `LFK1` Farkas Checker (`i128` + `LcnfC0BigNum`, `lfkReal`) -/

open scoped LeanQbe.T in
linked_seg_cert! lfkCert
  x64Target x64Layout x64LegalTarget x64LabelClean lfkUnit.mod (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image lfkImg := lfkCert.code exports ["lfk_check_bytes"]

public theorem lfk_abiClean : abiClean lfkCert.code = true := by
  t_kernel_rfl

public theorem lfk_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + lfkImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (lfkImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck lfkImg.check base).prog = true
  rw [(checkImage_loaded lfkImg.check base hfit).1]
  t_kernel_rfl

/-- Closed host-free x86-64 realization of `lfkUnit` (`<= std3`, `abiClean`). -/
@[expose, native_realization] public noncomputable def lfkReal :
    Realization byteSem lfkUnit :=
  realizeLinked lfkUnit lfkCert (by decide)
    lfkImg ["lfk_check_bytes"] (ImageOk.of_checkValidNat lfkImg.valid)
    lfkImg.hostOf lfkImg.loaded lfk_abiClean lfk_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `lfk_check_bytes`. -/
public theorem lfkX64_spec (workLen : Nat) :
    lfkImg.Spec byteSem (lfkDom workLen) "lfk_check_bytes"
      (lfkAbi workLen) lfkPost :=
  lfkReal.lift List.mem_cons_self (lfk_callSpec workLen)

end LeanQbe.T.Amd64.Examples.NativeGrindLinarith
