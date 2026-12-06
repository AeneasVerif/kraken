module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rcx), (Reg64.r8), (Reg64.rdi), (Reg64.rsi)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.gpr (Reg64.rax)), (.flag (CondCode.c)), (.gpr (Reg64.r9)),
  (.gpr (Reg64.rdx)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rsi)), (.gpr (Reg64.rdi))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_solve_bytes : x64Isa.Hints := _decH #[
  "T50000001020101010302040541153600001115051127020702271606051001100109G2300063313223131",
  "2200322003220022200Q231422200222000qWXggXwmWWWW0000XaWWqWWWWeaL0mYWWuWWWbY00l////ynl+d",
  "////dYL00040"]
@[expose] def ext_bv_solve_bytes : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1816)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1816)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry
