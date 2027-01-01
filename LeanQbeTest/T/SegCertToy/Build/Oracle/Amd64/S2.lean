module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2

open Kraken.X64
open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[Reg64.rbx, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.gpr Reg64.rax)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_toy_add_inc : x64Isa.Hints := _decH #["220010000000001070000000"]
@[expose] def ext_toy_add_inc : List (SigEntry × Nat) := []

@[expose] def hint_toy_mix2 : x64Isa.Hints := _decH #["33202020102001000000060V00001000"]
@[expose] def ext_toy_mix2 : List (SigEntry × Nat) := [(("toy_helper1", [i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_toy_add_inc, hint_toy_mix2]

@[expose] def ext : List (SigEntry × Nat) := [(("toy_helper1", [i64], [i64]), 0)]

end LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S2
