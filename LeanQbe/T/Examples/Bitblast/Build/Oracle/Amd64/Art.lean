module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rdi), (Reg64.r12), (Reg64.rax), (Reg64.r14), (Reg64.rdx), (Reg64.rsi),
  (Reg64.r15), (Reg64.rbp), (Reg64.rcx), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.r12)), (.gpr (Reg64.r14)), (.gpr (Reg64.rax)), (.flag (CondCode.nz)),
  (.flag (CondCode.c)), (.flag (CondCode.nc)), (.gpr (Reg64.rbp)), (.gpr (Reg64.r8)),
  (.gpr (Reg64.r9)), (.gpr (Reg64.rbx)), (.gpr (Reg64.r15)), (.gpr (Reg64.rcx)),
  (.gpr (Reg64.rdi)), (.gpr (Reg64.rsi)), (.gpr (Reg64.rdx)), (.flag (CondCode.z))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_check_miter_root : x64Isa.Hints := _decH #[
  "L40000001000202011301120201130112020000120420014001000000004020010202302043X0100000XWa",
  "W00pmcWwO0i/z/t/V0000302400"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : x64Isa.Hints := _decH #[
  "G35000605277807050428042502040005700120010000000004594A619610401015B06196594A0500005B0",
  "594A619618501005B0594A619618501035594A6196B0050001060450060710eWbgrW00eWWaWqWWWW00aaWY",
  "WgWWWW80XWWWW00lrt/v/X////D000050247800"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576)]

@[expose] def hint_bv_fill_miter_olit : x64Isa.Hints := _decH #[
  "XA533262050205122B3B0B3838083B3B0B3838083B3B0B3838083B3B0B3838020B0504122B3B0B38380204",
  "3000000015874C5D796E125P1105874C5D796E125P111020090kykuWXxnxnxnxnxnxnxnxWWlvO0eWWWWgWW",
  "WWWWWWWWWWWWWWWaWW20aWWWWbWWWWWWWWWWWWWWWWXYWW10dkdiWmzuzmzuzmzuzmzuzmmcuO0Zp////m////",
  "////////////yx//T00001000"]
@[expose] def ext_bv_fill_miter_olit : List (SigEntry × Nat) := []

@[expose] def hint_bv_solve_bytes_arisca : x64Isa.Hints := _decH #[
  "Y66F0F0F020402040202020C0400082E041F1B1C0C3F1D0D0D0D17070D0C0C0C12020D0C1D120D0D0D291D",
  "0D090C040C0D0C0C050C0C0E0E040E08040C020B08182E022B1212372001200100000000K0402A001J630B",
  "3A9325522B0R63163493334235602265023630437329632353020A3L22B07239B263332352540223724389",
  "2940630131A366222101223302266622A10oqoiwWWWWWqWWWaayqWWWWW00oWWW00XYXWmWWWWWXWXaWYXaL0",
  "ceWWqweWuZcnmaWWWXeo00d////////yhy+l/////z/zt/vuoL000B20200"]
@[expose] def ext_bv_solve_bytes_arisca : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 624),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_fill_miter_olit", [i64, i64, i32, i32, i32], []), 8),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_fill_miter_olit, hint_bv_solve_bytes_arisca]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art
