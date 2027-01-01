/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

/-! # Shared Arm64 Symbol Tables & Decoder for `WasmGuestS00..S05` -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestCommon

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X10))), ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X12))),
  ((XRegOrSp.reg (XReg.X13))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X15))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X14))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28))),
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X16)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X27)))), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.slot 0 .w64), (.slot 1 .w64), (.slot 2 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X13)))), (.slot 4 .w64), (.slot 5 .w64), (.slot 3 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X14)))), (.slot 6 .w64), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.slot 7 .w64), (.slot 8 .w64), (.slot 9 .w64), (.slot 10 .w64), (.slot 13 .w64),
  (.slot 11 .w64), (.slot 12 .w64), (.slot 14 .w64), (.slot 15 .w64), (.slot 16 .w64),
  (.slot 17 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.slot 18 .w64), (.slot 19 .w64),
  (.slot 24 .w64), (.slot 21 .w64), (.slot 23 .w64), (.slot 20 .w64), (.slot 25 .w64),
  (.slot 22 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.slot 26 .w64), (.slot 29 .w64),
  (.slot 27 .w64), (.slot 28 .w64), (.slot 34 .w64), (.slot 30 .w64), (.slot 35 .w64),
  (.slot 36 .w64), (.slot 33 .w64), (.slot 31 .w64), (.slot 32 .w64), (.slot 37 .w64),
  (.slot 38 .w64), (.slot 39 .w64), (.slot 40 .w64), (.slot 43 .w64), (.slot 42 .w64),
  (.slot 41 .w64), (.slot 44 .w64), (.slot 45 .w64), (.slot 46 .w64), (.slot 47 .w64),
  (.slot 49 .w64), (.slot 48 .w64), (.slot 50 .w64), (.slot 51 .w64), (.slot 53 .w64),
  (.slot 52 .w64), (.slot 55 .w64), (.slot 54 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.slot 59 .w64), (.slot 56 .w64), (.slot 58 .w64), (.slot 63 .w64), (.slot 57 .w64),
  (.slot 62 .w64), (.slot 60 .w64), (.slot 66 .w64), (.slot 65 .w64), (.slot 64 .w64),
  (.slot 61 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.lt)), (.slot 67 .w64), (.slot 75 .w64),
  (.slot 77 .w64), (.slot 76 .w64), (.slot 82 .w64), (.slot 81 .w64), (.slot 79 .w64),
  (.slot 73 .w64), (.slot 72 .w64), (.slot 71 .w64), (.slot 70 .w64), (.slot 78 .w64),
  (.slot 74 .w64), (.slot 80 .w64), (.slot 68 .w64), (.slot 69 .w64),
  (.flag (LeanQbe.T.Arm64.ArmCond.ge)), (.flag (LeanQbe.T.Arm64.ArmCond.le)),
  (.flag (LeanQbe.T.Arm64.ArmCond.gt))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestCommon
