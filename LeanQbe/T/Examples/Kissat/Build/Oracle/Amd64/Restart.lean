module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.rcx,
  Reg64.rdx, Reg64.r8, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.nz),
  (.gpr Reg64.rsi), (.gpr Reg64.r14), (.gpr Reg64.r15), (.gpr Reg64.rbp), (.flag CondCode.nc),
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.r8),
  (.gpr Reg64.rdi), (.gpr Reg64.r9), (.gpr Reg64.r13), (.vec RegMm.mm0), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.slot 4 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : x64Isa.Hints := _decH #[
  "X430310223141516170000180020200038003821020101010109090808210A080210011123A00110010000",
  "00000000000314B181010054BL6N7J5H405000244BL6N7J51C4010144BL6UCN7154010044BL6UCN7040005",
  "14B111010024BXM921A2020502001X120234204372023820232Y15123ieWWWWaWWWWWWWXgpZJ0XWWfWYWXW",
  "WWWWWYeWWW00mWamfWWWaWgYYXaWae40XWWWWWWWWWWWW00l+/xs/by+ttlhxwzt/tlN000050245600"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_restart : x64Isa.Hints := _decH #[
  "XD5039021A031D231E2C1101010838081101010868020F210101081E2C1101010838081101010868020F21",
  "01010850000000014511101011451410103645D9JDGAOERC341B6X0307645D9JDGAXREXUC341B603010204",
  "10XmdWXWyYwWcWyWaZmhfqYXW70YWWWWWWWWWeWWXWWWWWmeY00mXeWmbXWWYWbWYWqaWYWeaX00mXWWWaWeWY",
  "WaWWWmXWWWWW00Z+/zl+/rz//x/r/x+tt/x/ltzV0000302400"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_backtrack", [i64, i64], []), 232)]

@[expose] def hint_kissat_switch_search_mode : x64Isa.Hints :=
  let h := _decH #[
  "cI3031021E0E0E2A020908010104040A010801311121321A21014102111A090A0A0A2A110209030A56171G",
  "1B231909202350011A03080A0239000E24040223040221080A090E11010A0802332D0319093A0A08380143",
  "11250203080A1H61080231021923110109090103230808530B02040B02A3111A020A331101030101010171",
  "010A0A0A0A0A230A4011030201010109090808210A0803010231211A0A1909090A001E0E1A0A0A0E0A0A09",
  "09080E0E2A020908010104050A01080512051A020908010104040A01080411151505110A111101M0000000",
  "014C2B51020214C111010454CYE6YG7YKBYIG195010134CYE6YG70300015YKBYE64CYIGYG715501016YKBY",
  "E64CYIGYG7Z15060005AYKBYE64CYIGYG7Z15ZM4Z9AZCAZH90Ac0007BYKBYE64CYIGYG7Z15ZM4a3EZS4a2A",
  "a2I11BY0110HYKBYE64CYIGYG7Z15ZM4a3Ea3JZS4a2Aa2Ia4Da4KaHFaHLa0M11HY011544CYE6YG7YR90400",
  "0054CYE6YG7YR9YKB115010274CYE6YG7YR9YKBbEAbGH117010434CYE6YG71B3010734CcRBcS503000114C",
  "01000014C010002000000114C111010124CeN921A2020524Cg1B152010224CgH5142010902021bN2303123",
  "17722710433132842349J221122212dV20038j73XE62625AXA6365636YfYeWWWWWWWWWWoWfguWWWWXYyuWn",
  "grWXWoneczuWWdmWcWWpaXmWrieWWWWcWcuydWckWeXmWcWuZmWWm+ZaawrgqYoXekawcrbmWWWYZJ0mWWXXWY",
  "WeeWWWWWWWWYWWWmWWmaWWWWmWWWmXeWWWoaWWWXWWWWWWWWWWYYWmWWWWWYWWmWWWWWWWWWWWWmWWWWWWWW80",
  "oWWWoWWWWeWWWmmfWaaWWWWWWWeXWWWeWWeYeXXeeWaWeWqWWWfYWWWWmXXWWmmqWeXXWeWeXXYXWaeXWWWWWW",
  "WXWWWeWWWWYeWe40XeWWXeWYWcWZWWWWWWaWWiWmWWWaWWWWWWWWWWWmWWWeWWWmWWaWWWWWZWYiaZeYYWWWWW",
  "YWeWmWWWWWWWWWWWWWeWWWeWWWWbWWWW00d////t+htt+hv///d//+w/byttz//////lz/t/l//dvlzzll/t/d",
  "+Z///bv///+/zz/+++d/Xqb/l/lyixz/tlz///yl//z///l//+/vl/lN0005602456A00"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_switch_search_mode }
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
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
