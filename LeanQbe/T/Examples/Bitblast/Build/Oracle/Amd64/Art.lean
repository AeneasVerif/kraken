module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rdi), (Reg64.rbp), (Reg64.rax), (Reg64.r12), (Reg64.rsi), (Reg64.rdx),
  (Reg64.r13), (Reg64.r14), (Reg64.r8), (Reg64.rcx), (Reg64.r9), (Reg64.r15)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rbp)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.rsi)), (.flag (CondCode.nz)), (.flag (CondCode.c)), (.flag (CondCode.nc)),
  (.gpr (Reg64.r14)), (.gpr (Reg64.r9)), (.gpr (Reg64.r8)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.r13)), (.flag (CondCode.z)), (.gpr (Reg64.r15)), (.gpr (Reg64.rcx)),
  (.slot 2 .w64), (.slot 4 .w64), (.slot 6 .w64), (.slot 5 .w64), (.slot 1 .w64),
  (.slot 3 .w64), (.slot 0 .w64), (.gpr (Reg64.rdi))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_write_u32_le : x64Isa.Hints := _decH #[
  "A5000100000100000110100436464636XXX30000010///V00000"]
@[expose] def ext_bv_write_u32_le : List (SigEntry × Nat) := []

@[expose] def hint_bv_check_miter_root : x64Isa.Hints := _decH #[
  "L4202020302000004150410000415041000020210061001600109020010202302043823052225042305222",
  "50910100000XWaW00omYWgO0/z/t/V00013024"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : x64Isa.Hints := _decH #[
  "G37020807297A0907062A062700020207600100010045B4C639812401015B263985B4C0500005B25B4C639",
  "81A501005B25B4C63981A5010355B4C6398B2050001060460050710eWbgrW00eWWaWmWWWW00aaWYWgWWWW8",
  "0XWWWWXWWWW00dtd/v/X////D0000502478"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576)]

@[expose] def hint_bv_bitblast_to_amit : x64Isa.Hints := _decH #[
  "YN6D0D00060006050006000C0C000623081D100000001C0C0C100000000010000804181E0404042B1F0E06",
  "0F0C0C0C080F0F0F0D0610051F330B0C0401010C03030B061F132E01200F053131071B040F31040F310B06",
  "000050010001046829G4B7863540600098Y7HXP882Y3CY48XKIXLJQ3080000CY7HXP882Y3KY48XKIXLJQLY",
  "0MYB0YBGXUE1BCYe01128Y7HXP882Z03Z7MZ8GZ3EY3C1B8YG11F0802908A046001A232BXC20C35435C3630",
  "2083B230A6234A6232314317334I42712437223502236B432A30332230E22300kZmWyyZcqWWXuYWWWXeWWW",
  "nXWWWWWW00eWWWWWXWWWmWWWWWWWWWWWWWWWfWWYW00aWWWaWWmWWeWWWeXeWeWWWWWWeWaWnf50dXuWiiXoWW",
  "WayWWZcWXWYgaiWWYmeaG0d//p///t/+///d///lzl/d//////l/p+jaL0007602478C"]
@[expose] def ext_bv_bitblast_to_amit : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 48),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 624),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_write_u32_le", [i64, i64, i32], []), 0)]

@[expose] def hint_bv_solve_bytes_art : x64Isa.Hints := _decH #[
  "ZT6D0D0D000600060006000F0F0006220901061D1F1F0F3D110101011404010F0F0F1000040F141F040404",
  "2F110406010F0104070N0N0704060N19790B070629064F142F14042D192B0F220510071F0A24340F043131",
  "0F04313104013F3F0F04313104013F3F0F04313104013F3F0A0F0716101F0A24340F0431310A0610700100",
  "010GBY10YIN637CX1LXSIXTHQ2Y3FY81YG40Bu0000BY10YIN637CX1LXSIXTHQ2Y3FY81YG419Bu0100BY10Y",
  "IN637CX1LXSIXTHQ2Y3FY81YG41BBu01047YIN637CY10ZL9ZS2ZOB1A7Z01107YIN637CY10ZL9ZS2ZOB1A7Z",
  "01107YIN637CY10ZL9ZS2ZOB1A7Z011L0802907A046001H230A2231B522A0022B13230B5233A42263D4316",
  "323423450225402353022A53434A363H22B0XP4301313020A302210642332A4022A6322310XxmzmWWdkZtX",
  "xmzukydkZtXxWWcjYYqorWaWYrgmWWWbWWWXXdbWWWWWW00XWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWWWYWeWW",
  "WWWWWWWWWWWWWWXaWWW00mWWWWYaWWWWWWWWWWWWWWWWWWmmWeWWWWXWbWWWWfYXWWWWWWeWfWWmfaL0zukuWY",
  "ZtXxWzukudkZsXxmzmWZaWeWWWWWWmWWWWfmWaWfaiXWWWWgao00X///+l////xp/////////////////+k//l",
  "////y/m////avy//////l/j/+kaoL000740247"]
@[expose] def ext_bv_solve_bytes_art : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 48),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 624),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656)]

@[expose] def hint_arisca_check_amit_bytes : x64Isa.Hints := _decH #[
  "YA6D0D0D0615000600060006153D070C0E0F070808000F0F0F050F0F0F0N060B0F197A0907062A064F101F",
  "0F0F2404043D0D0C05120C041C1N0A38000008020615100227101C0224121610700100010E9XDB6G7L43X2",
  "8PEOCQ0XEF0900009PEOCXDBQ0XEF6G7L43X281A901009PEOCXDBQ0XEF6G7L43X281A901055XDB6G7L43X2",
  "M0500007XDB6G7L43X2MPEYLK127Y01125XDB6G7L43X28125011B06009025041J631B33A32632073020C3O",
  "22B1Y32317023080230842083222A1S22800YZWYWaWZmWWYmeaorWaWYrgmWWWWWWWWe00eWWWWWmWWWWWWWW",
  "WWYWeWWWWWWWWWWWWW00aWWaWeeWWWaqWWWWWXWbWWWWaYWegYfaoL0XWWWWWvuYWWYXmWWWWWmWWWYnzaWWao",
  "W00////p//t/ld///st/////y/m////px/dZxaowL0004602478C"]
@[expose] def ext_arisca_check_amit_bytes : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_write_u32_le, hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_bitblast_to_amit, hint_bv_solve_bytes_art,
    hint_arisca_check_amit_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art
