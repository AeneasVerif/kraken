module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rdi), (Reg64.r12), (Reg64.rax), (Reg64.r14), (Reg64.rdx), (Reg64.rsi),
  (Reg64.r15), (Reg64.rbp), (Reg64.rcx), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.r12)), (.gpr (Reg64.r14)), (.gpr (Reg64.rax)), (.flag (CondCode.nz)),
  (.flag (CondCode.c)), (.flag (CondCode.nc)), (.gpr (Reg64.rbp)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.r15)), (.gpr (Reg64.rcx)), (.gpr (Reg64.r9)), (.gpr (Reg64.r8)),
  (.gpr (Reg64.rdi)), (.gpr (Reg64.rsi)), (.gpr (Reg64.rdx)), (.flag (CondCode.z))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_check_miter_root : x64Isa.Hints := _decH #[
  "L40000001000202011301120201130112020000120420014001000000004020010202302043X0100000XWa",
  "W00pmcWwO0i/z/t/V0000302400"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : x64Isa.Hints := _decH #[
  "93500F6053502040005400120010000000004574861O610401015574861Q0O6050001060450060710Z//S0",
  "YWWWWWWWWW00XXWWWWWeWW0000Zzj/////l//T000050247800"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592)]

@[expose] def hint_bv_fill_miter_olit : x64Isa.Hints := _decH #[
  "XB5332620502050003122939093A3A0A3939093A3A0A3939093A3A0A3939093A3A020504122939093A3A02",
  "04400000001000000058B4C5D776E125P11268B4C5D776EO0126XP111020090ZtZsWWzuzuzuzuzuzuzuzmW",
  "WlvO0YWWWWYmWWWWWWWWWWWWWWWWYaWW20XWWWWXeWWWWWWWWWWWWWWWWnYWW10XpXoWWiuiuiuiuiuiuiuimW",
  "mcuO0Xy////yd///////////////+yx//T000020200"]
@[expose] def ext_bv_fill_miter_olit : List (SigEntry × Nat) := []

@[expose] def hint_bv_solve_bytes_arisca : x64Isa.Hints := _decH #[
  "Y66F0F0F020402040202020C04000A2E041F191C0C3F1D0D0D0D1B0B0D0C0C0C12020D0C1D120D0D0D271D",
  "0D070C040C0D0C0C050C0C0E0E040E0A040C02090A1A2E022912123B2001200100000000J0402A001J630B",
  "3A9325522B0R63163493334235602265023630437329632353020A3L22B07239B283893332352940223736",
  "30131A366222101223302266622A10oqoiwWWWWWqWWWaayqWWWWW00oWWW00XYXWmWWWWWXWXaWYXaL0aeWWq",
  "weWuZcnmaWWWXeo00d////////yhy+l/////z/zt/vuoL000B20200"]
@[expose] def ext_bv_solve_bytes_arisca : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 640),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_fill_miter_olit", [i64, i64, i32, i32, i32], []), 24),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_fill_miter_olit, hint_bv_solve_bytes_arisca]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art
