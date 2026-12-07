module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[Reg64.r9, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r8), (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.rax), (.flag CondCode.c),
  (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.flag CondCode.nc)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_arena_next : x64Isa.Hints := _decH #[
  "M30110203046505030416030436130436140503030303300130010319113101002917015201001XE51XuWy",
  "Wmlu50aYWXYWWW00YXXWnaWY00YWeWaWXce00/vxyz+zmlvV0000000"]
@[expose] def ext_kissat_arena_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_allocate_clause : x64Isa.Hints := _decH #[
  "C4702101300040218090125011001300101020010ZtZYWK000a00XpXWY10X///lmN0000000"]
@[expose] def ext_kissat_allocate_clause : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_arena_next, hint_kissat_allocate_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena
