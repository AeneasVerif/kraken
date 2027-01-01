module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertToy.Build.Oracle.Arm64.S1

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_toy_inc : armIsa.Hints := _decH #["110001060000000030000000"]
@[expose] def ext_toy_inc : List (SigEntry × Nat) := []

@[expose] def hint_toy_helper1 : armIsa.Hints := _decH #["21000001060000001070000000"]
@[expose] def ext_toy_helper1 : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_toy_inc, hint_toy_helper1]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbeTest.T.SegCertToy.Build.Oracle.Arm64.S1
