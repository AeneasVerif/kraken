module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rdi), (Reg64.r12), (Reg64.rax), (Reg64.r14), (Reg64.rsi), (Reg64.rdx),
  (Reg64.r15), (Reg64.rbp), (Reg64.rcx), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.r12)), (.gpr (Reg64.r14)), (.gpr (Reg64.rax)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.nz)), (.flag (CondCode.c)), (.flag (CondCode.nc)), (.gpr (Reg64.rbp)),
  (.gpr (Reg64.r9)), (.gpr (Reg64.r8)), (.gpr (Reg64.rbx)), (.gpr (Reg64.r15)),
  (.gpr (Reg64.rcx)), (.gpr (Reg64.rdi)), (.gpr (Reg64.rdx)), (.flag (CondCode.z))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_check_miter_root : x64Isa.Hints := _decH #[
  "L4000000100020203140312020314031202000012052001500100000000802001020230204382305222504",
  "230522250C100000XWaW00pmcWwO0i/z/t/V0001302400"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : x64Isa.Hints := _decH #[
  "G360007062879080605290526020500067001200100000000045A4B619710401015B061975A4B0500005B0",
  "5A4B619719501005B05A4B6197195010355A4B6197B0050001060460050710eWbgrW00eWWaWmWWWW00aaWY",
  "WgWWWW80XWWWW00lrt/v/X////D000050247800"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576)]

@[expose] def hint_bv_fill_miter_olit : x64Isa.Hints := _decH #[
  "XA543262060206122C3C0C3838083C3C0C3838083C3C0C3838083C3C0C3838020C0605122C3C0C38380205",
  "3000000015894D537A6E125P1105894D537A6E125P111020090kykuWXxnxnxnxnxnxnxnxWWlvO0eWWWWeWW",
  "WWWWWWWWWWWWWWWaWW20aWWWWbWWWWWWWWWWWWWWWWXYWW10dkdiWmzuzmzuzmzuzmzuzmmcuO0Zp////m////",
  "////////////yx//T00001000"]
@[expose] def ext_bv_fill_miter_olit : List (SigEntry × Nat) := []

@[expose] def hint_bv_solve_bytes_arisca : x64Isa.Hints := _decH #[
  "Y66F0F0F020502050202020D0500082E051F1C1D0D3F130303031909030D0D0D1202030D13120303032A13",
  "030A0D050D030D0D060D0D0E0E0E0508050D020C08182E022C1212392001200100000000K0402A001J630B",
  "3A9326522B0R63153493334235502255023630437329632353020A3L22B07239B263332352640223724389",
  "2940630131A365222101223302256622A10oqoiwWWWWWqWWWaayqWWWWW00oWWW00XaXWmWWWWWXWXaWYXaL0",
  "ceWXqweWuZcnmaWWWXeo00d////////yty+l/////z/zt/vuoL000B20200"]
@[expose] def ext_bv_solve_bytes_arisca : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 48),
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
