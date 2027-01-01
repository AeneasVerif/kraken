module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r14), (Reg64.r8), (Reg64.rbx), (Reg64.rdx), (Reg64.r12), (Reg64.rdi), (Reg64.rcx)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.gpr (Reg64.rax)), (.flag (CondCode.c)), (.gpr (Reg64.rdi)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.rcx)), (.gpr (Reg64.r12)), (.gpr (Reg64.rdx)),
  (.gpr (Reg64.rsi))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_solve_bytes : x64Isa.Hints := _decH #[
  "T5000000102010101030204054115360000111505112702070223180805200110010000000020600102304",
  "5G23060qWXggXwmWWWW0000XaWWqWWWWeaL0mYWWuWWWbY00/////ynl+d////dYL0001324000"]
@[expose] def ext_bv_solve_bytes : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592),
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592),
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry
