module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r15, Reg64.rbp, Reg64.rsi, Reg64.rax,
  Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.z), (.gpr Reg64.rcx), (.gpr Reg64.rbp),
  (.flag CondCode.nc), (.gpr Reg64.r14), (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 0 .w64),
  (.slot 1 .w64), (.gpr Reg64.r9), (.gpr Reg64.r8), (.flag CondCode.l)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : x64Isa.Hints :=
  let h := _decH #[
  "XM20111223141506633718180835050608061506633718180835050608061915030A05050A5337230A0505",
  "0A03230A170A530506370506B00150010000000003A2608103000154B6081A2F405000054B6081A2F42585",
  "020174B6081A2K8F4J507000454B6081A2F42585020174B6081A2XF8F4XE50700045A26081Y794B1550103",
  "5A26081Y794B0500053A260811530101020010kWlWaXmWWedZuWWqWZaodZuaWZaodZubcL0eWeWWWWaWfWWe",
  "WXaWnWWWWeWWnWWWWeWWW00amamXegYaameaWmoWemWWeaWmemWWeaWme00YWXWWWWWWWXWeWWWWXWWXWWWWXW",
  "WXWWWW00lo/o/zlhxmo/lt+Yh/Y///lt+/Y///lt+/lV000052304500"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_next_decision_variable }
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 104)]

@[expose] def hint_kissat_next_random_decision_level : x64Isa.Hints := _decH #[
  "YM31072323151808140404080726180814040408261C0C1808080C080804040A0C0C2806040A05050C0C08",
  "050A04160418060D0A05050C0C08050A0C151D140415081515051C1D040406041315050505054308063708",
  "06600150010000000032714202000337142XNE143010237142Y7F1C301026ZB4Z5CZ7D71422Y0XeXhxlxxs",
  "lWgFG186010602021B2306F2260V4067306J2318J22816XJ62625AXE65636ZmZuWaYmaoamWWWWWWWWWXauf",
  "cWfevH0YWYWWWWWWWWWWWWWWWWWWWWWWWWmWWW00XaXaWWeWWWWWWWXaWWXaWWWXWWeeWXY40mWeeWeWWWWWYm",
  "WWYmWaWiWZWWZWWW00/ytyt//j//////lytllytp//y//ll/zxN000222300"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_next_random_decision : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128)]

@[expose] def hint_kissat_decide_core : x64Isa.Hints := _decH #[
  "V2727141D1C1H27180808070G070G17231D030G171G1D0D050I0D150826441860015001000000000142151",
  "0102642HHFC85B4DD1G60101542HHFC85B41G50102442HHFC851G40101020210a+imYWeuWYcre00mYYWWmW",
  "W40mWWeXXWWeWY20mWWWWWWWW00Z//+lt/jzzm/l/xR00001200"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_decide : x64Isa.Hints :=
  let h := _decH #[
  "XG2727141D1C1H27180808070G070G17231D030G171G1D0D050I0D15082644182513080713050803150505",
  "057805060508B001500100000000000000001420100001421510102642HHFC85B4DD1G60101542HHFC85B4",
  "1G50102442HHFC851G401021421510100142010002142010001020210greaWaWhWa+imYWeuWYcre00XWWWW",
  "WWmWWWWWWWWmYYWWmWW40mWWWXWeamWWWmWWeXXWWeWY20aWWWXWWWWWWWWWWmWWWWWWWW00l+l///z/ls///+",
  "lt/jzzm/l/xR00001200"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_decide }
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 104),
   (("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
