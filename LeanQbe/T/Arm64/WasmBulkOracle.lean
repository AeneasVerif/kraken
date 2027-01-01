module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.WasmBulkOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64
open Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X0)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X0))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_test_mem_size : armIsa.Hints := _decH #["330000000010000040V0000000"]
@[expose] def ext_test_mem_size : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_grow : armIsa.Hints := _decH #[
  "N31121304040500060607080901093A050B200A0B030A015003C54003500254002253D4H64C3531313026R",
  "5D4H64CP1O30620006R5D4H64CP1O320B622006B69696165656A0XeoeW00eaWmafaW00XX00d/dp+/tap/V0",
  "000000"]
@[expose] def ext_test_mem_grow : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_fill : armIsa.Hints := _decH #[
  "R55130A0C00060903060309020C0505073A0B000C073A3A0B000A0C5002CB0021001B001031L23B0C10300",
  "2L2O53B0C203031L23B0C1030104001012976460646861606B64620XWm00XXYYXYWme80ea00lyzxuzx+ldF",
  "0000000"]
@[expose] def ext_test_mem_fill : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_copy : armIsa.Hints := _decH #[
  "XJ52150A03060C0004090905010509080002074A0B0C000203074A4A0B0C0002030A0300074A0B02030C00",
  "074A4A0B02030A0C008002CB0021001B0010504BC020040004BC020040304BC020040304B2C00040004B2C",
  "00040304B2C00040108003045052021M86067606560666060606D61606760666062606B6560620XWoW00me",
  "mmYaXWaeeXYamfW80eWW00l+Zk+WxtyXtlWjxslalF0000000"]
@[expose] def ext_test_mem_copy : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_test_mem_size, hint_test_mem_grow,
    hint_test_mem_fill, hint_test_mem_copy]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Arm64.WasmBulkOracle
