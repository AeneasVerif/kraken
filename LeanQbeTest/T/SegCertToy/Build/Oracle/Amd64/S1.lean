module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[Reg64.rax, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[(.gpr Reg64.rax)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_toy_inc : x64Isa.Hints := _decH #["1100102001000000000300000"]
@[expose] def ext_toy_inc : List (SigEntry × Nat) := []

@[expose] def hint_toy_helper1 : x64Isa.Hints := _decH #["210000102001000000010700000"]
@[expose] def ext_toy_helper1 : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_toy_inc, hint_toy_helper1]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S1
