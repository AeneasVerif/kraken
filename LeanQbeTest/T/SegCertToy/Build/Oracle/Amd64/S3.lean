module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S3

open Kraken.X64
open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[Reg64.rax, Reg64.rdi, Reg64.rbx, Reg64.r12]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[(.gpr Reg64.rax)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_toy_step3 : x64Isa.Hints := _decH #["110010200100000000030000000"]
@[expose] def ext_toy_step3 : List (SigEntry × Nat) := []

@[expose] def hint_toy_main : x64Isa.Hints := _decH #["140020202102030000000000F000022300"]
@[expose] def ext_toy_main : List (SigEntry × Nat) :=
  [(("toy_mix2", [i64, i64], [i64]), 16),
   (("toy_step3", [i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_toy_step3, hint_toy_main]

@[expose] def ext : List (SigEntry × Nat) := [(("toy_mix2", [i64, i64], [i64]), 16)]

end LeanQbeTest.T.SegCertToy.Build.Oracle.Amd64.S3
