module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertToy.Build.Oracle.Arm64.S3

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_toy_step3 : armIsa.Hints := _decH #["110001060000000030000000"]
@[expose] def ext_toy_step3 : List (SigEntry × Nat) := []

@[expose] def hint_toy_main : armIsa.Hints := _decH #["14002020010202112600000000F000020200"]
@[expose] def ext_toy_main : List (SigEntry × Nat) :=
  [(("toy_mix2", [i64, i64], [i64]), 16),
   (("toy_step3", [i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_toy_step3, hint_toy_main]

@[expose] def ext : List (SigEntry × Nat) := [(("toy_mix2", [i64, i64], [i64]), 16)]

end LeanQbeTest.T.SegCertToy.Build.Oracle.Arm64.S3
