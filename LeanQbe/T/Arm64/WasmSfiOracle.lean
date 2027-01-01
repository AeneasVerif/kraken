module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.WasmSfiOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64
open Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X23))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X1)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.flag (LeanQbe.T.Arm64.ArmCond.eq)),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.gpr ((XRegOrSp.reg (XReg.X24))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_mix32 : armIsa.Hints := _decH #[
  "H40000001000000010000000000000200030081606061606160626000000dzJ0d//V0000000"]
@[expose] def ext_mix32 : List (SigEntry × Nat) := []

@[expose] def hint_write_hash : armIsa.Hints := _decH #[
  "E44150607083729000A020B13030330030830035044C8469A5283442235I84CJ3846905K00104001023286",
  "76XWWWW20G0XaXY80eWWWW00Z/ydzxF00004204500"]
@[expose] def ext_write_hash : List (SigEntry × Nat) :=
  [(("mix32", [i64, i64, i32, i32], [i32, i64, i32]), 0)]

@[expose] def hint_sum_mix : armIsa.Hints := _decH #[
  "M44150707000D4101010E0A080B12070D37070C0B000D30030D300350549A56F7G8440DC35C4C2AF049A56",
  "F7GHCI3GD84K10ApO0020806708109A003T209A876163616C6662616mWWW20YWXWWW00YfYWoWX80aW00/vj",
  "x+Z/zF0000620458600"]
@[expose] def ext_sum_mix : List (SigEntry × Nat) :=
  [(("mix32", [i64, i64, i32, i32], [i32, i64, i32]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_mix32, hint_write_hash, hint_sum_mix]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Arm64.WasmSfiOracle
