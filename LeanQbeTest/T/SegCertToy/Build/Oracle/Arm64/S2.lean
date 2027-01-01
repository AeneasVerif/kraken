module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertToy.Build.Oracle.Arm64.S2

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[(XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_toy_add_inc : armIsa.Hints := _decH #["2200000206060000001070000000"]
@[expose] def ext_toy_add_inc : List (SigEntry × Nat) := []

@[expose] def hint_toy_mix2 : armIsa.Hints := _decH #["33000000102001316060600000060V00001000"]
@[expose] def ext_toy_mix2 : List (SigEntry × Nat) := [(("toy_helper1", [i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_toy_add_inc, hint_toy_mix2]

@[expose] def ext : List (SigEntry × Nat) := [(("toy_helper1", [i64], [i64]), 0)]

end LeanQbeTest.T.SegCertToy.Build.Oracle.Arm64.S2
