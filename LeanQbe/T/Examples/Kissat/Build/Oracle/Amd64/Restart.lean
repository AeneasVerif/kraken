module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r15, Reg64.rax, Reg64.r12, Reg64.r14, Reg64.rcx, Reg64.rdx,
  Reg64.r8, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.nz),
  (.gpr Reg64.rsi), (.gpr Reg64.r12), (.gpr Reg64.rdi), (.gpr Reg64.r14), (.flag CondCode.nc),
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.slot 0 .w64), (.gpr Reg64.r15),
  (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rbp), (.gpr Reg64.r13), (.vec RegMm.mm0),
  (.slot 1 .w64), (.slot 2 .w64), (.slot 3 .w64), (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : x64Isa.Hints := _decH #[
  "X53031022314151617000018002020003801000121020101010109090808210A080210011123A001100100",
  "0000000000000314B111010054BLCN7J5H405000244BLCN7J51D4010144BLCUDN7154010134BN7X1503000",
  "314B111010024BXK921A2020502001M2301A202342043720532XT5123umWWWWeWWWWWWXgpZJ0YWWoWaWYWW",
  "WWWYeWWW00XWWfWoWWWWgYYXaWae40YWWWWWWWWWWW00/z/tj+hv/llhxwzt/tlN00014045200"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_restart : x64Isa.Hints := _decH #[
  "XD5039021A031E2316251101010838081101010868020F2101010816251101010838081101010868020F21",
  "01010850000000014711101011471410103647D9JEGAO6R5341B6X0307647D9JEGAXR6XU5341B603010205",
  "10XmdWXWyYwWcWyWaZmhfqYXW70YWWWWWWWWWeWWXWWWWWmeY00mXeWmbXWWYWbWYWqaWYWeaX00mXWWWaWeWY",
  "WaWWWmXWWWWW00Z+/zl+/rz//x/r/x+tt/x/ltzV0000304500"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_backtrack", [i64, i64], []), 200)]

@[expose] def hint_kissat_switch_search_mode : x64Isa.Hints :=
  let h := _decH #[
  "cF3031021606062A020908010104040A010801311121321A21014102111A090A0A0A2A110209030A571G1H",
  "1B231909202350011A03080A0239000624040223040221080A090611010A0802332E0319093A0A08380143",
  "112D0203080A1I61080231021923110109090103230853040B02A3111A020A331101030101010171010A0A",
  "0A0A0A230A4011030201010109090808210A0803010231211A0A1909090A0016061A0A0A060A0A09090806",
  "062A020908010104070A01080712071A020908010104040A01080411171707110A111101O000000001452B",
  "7102021451110104545YGGYE7YKBYIH1950101345YGGYE70300015YKBYE745YIHYGG1D501016YKBYE745YI",
  "HYGGZ1D060005AYKBYE745YIHYGGZ1DZM4Z9AZCAZH90Ac0007BYKBYE745YIHYGGZ1DZM4a36ZS4a2Aa2J11B",
  "Y0110HYKBYE745YIHYGGZ1DZM4a36a3KZS4a2Aa2Ja4Ea4LaHFaHMa0C11HY0115445YGGYE7YR9040000545Y",
  "GGYE7YR9YKB1150102745YGGYE7YR9YKBbEAbGI1170104345YGGYE71B30101345YGGYE7030002445YGGYE7",
  "cFB040002345cOBcP703000114501000014501000200000011451110101245eK921A20205245fUB1720102",
  "245gE7142010902041bN230312316722610433132742348J221122212dQ20038j23XE62625AXA6365636Yf",
  "YeWWWWWWWWWWoWfguWWWWXYyuWngrWXWoneczuWXyWcWWpaXmWrieWWWWcWcuydWckWeXmWcWuZmWWm+Zaawrg",
  "qYoXekawcrbmWWWYZJ0mWWXXWYWeeWWWWWWWWWWWWWWWmWWmmmWWWmXeWWWoaWWWXWWWWWWWWWWYYWmWWWWWYW",
  "WmWWWWWWWWWWWWmWWWWWWWW80oWWWoWWWWeWWWmmfWaaWWWWWWWeXWWWeWWeYWeeeWaWeWqWWWfYWWWWmXXWWm",
  "mqWeXXWeWeXXYXWaeXWWWWWWWXWWWeWWWWYeWe40XeWWXeWYWcWZWWWWWWaWWiWmWWWaWWWWWWWWWWaWWWeWWW",
  "mWWaWWWWWYWYeaZeYYWWWWWYWeWmWWWWWWWWWWWWWeWWWeWWWWbWWWW00d////t+htt+hv///d//+w/byttz//",
  "////lz/t/l//dx/lll/t/d+Z///bv///+/zz/+++d/Xqb/l/lyixz/tlz///yl//z///l//+/vl/lN00056045",
  "29A00"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 64)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_restarting, hint_kissat_restart,
    hint_kissat_switch_search_mode]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
