module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.WasmSfiOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64
open Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r12), (Reg64.rdx), (Reg64.rbx), (Reg64.rdi), (Reg64.r14), (Reg64.r15), (Reg64.r13),
  (Reg64.rcx), (Reg64.rbp), (Reg64.rsi)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rdi)), (.gpr (Reg64.rcx)), (.gpr (Reg64.r14)),
  (.gpr (Reg64.r15)), (.flag (CondCode.nz)), (.flag (CondCode.z)), (.gpr (Reg64.rsi)),
  (.gpr (Reg64.r12)), (.flag (CondCode.nc)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.r8)), (.gpr (Reg64.rbp)), (.gpr (Reg64.r13))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_mix32 : x64Isa.Hints := _decH #[
  "H4000000100000001000000000000020202000000000be00d//V0000000"]
@[expose] def ext_mix32 : List (SigEntry × Nat) := []

@[expose] def hint_write_hash : x64Isa.Hints := _decH #[
  "D4314050607362800091912020230030A20031044B8368A42A2442235IA4BJ2836805K001040010230XWmW",
  "W20G0XaXY8000Z/ytzxF00004204500"]
@[expose] def ext_write_hash : List (SigEntry × Nat) :=
  [(("mix32", [i64, i64, i32, i32], [i32, i64, i32]), 0)]

@[expose] def hint_sum_mix : x64Isa.Hints := _decH #[
  "L43140606070A4000000C091912060A36060B09070A30030A100350548A46D7E8347AB15C4C2AF748A46D7",
  "EHBI1GA83K00ApO00208067081019003T20370meWW20YWXWWW00YfYWoWX80aW00/vjx+h/zF000062045860", "0"]
@[expose] def ext_sum_mix : List (SigEntry × Nat) :=
  [(("mix32", [i64, i64, i32, i32], [i32, i64, i32]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_mix32, hint_write_hash, hint_sum_mix]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Amd64.WasmSfiOracle
