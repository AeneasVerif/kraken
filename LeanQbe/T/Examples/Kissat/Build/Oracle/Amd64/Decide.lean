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
  Reg64.rdx, Reg64.r9, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.z), (.gpr Reg64.rcx), (.gpr Reg64.rbp),
  (.flag CondCode.nc), (.gpr Reg64.r14), (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 0 .w64),
  (.slot 1 .w64), (.gpr Reg64.r8), (.gpr Reg64.r9), (.flag CondCode.l), (.slot 4 .w64),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : x64Isa.Hints :=
  let h := _decH #[
  "XM20111223141506633718180835050806061506633718180835050806061915030A05050A5337230A0505",
  "0A03230A170A530506370506B00150010000000003A2608103000154B6081A2F405000054B6081A2F42585",
  "020174B6081A2K8F4J507000454B6081A2F42585020174B6081A2XF8F4XE50700045A26081Y794B1550103",
  "5A26081Y794B0500053A260811530101020010kWlWaXmWWedZuWWqWZaodZuaWZaodZubcL0eWeWWWWaWfWWe",
  "WXaWoWWWWeWWoWWWWeWWW00amamXegYaameaWmoWfWWWeaWmfWWWeaWme00YWXWWWWWWWXWeWWWWXWWXWWWWXW",
  "WXWWWW00lo/o/zlhxmo/lt+Yh/b///lt+/b///lt+/lV000052304500"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_next_decision_variable }
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 104)]

@[expose] def hint_kissat_next_random_decision_level : x64Isa.Hints := _decH #[
  "YM31072323151808140404080726180814040408261C0C1808080C080804040A0C0C2806040A05050C0C08",
  "050A04160418060D0A05050C0C08050A0C151D140415081515051C1D040406041315050505054308063708",
  "06600150010000000032714202000337142XNE143010237142Y7F1C301025ZB4Z5CZ7D7142185010602021",
  "B2306F2260V4067306J2318J22816XJ62625AXE65636ZmZuWaYmaoamWWWWWWWWWXaufcWfevH0YWYWWWWWWW",
  "WWWWWWWWWWWWWWWWWmWWW00XaXaWWeWWWWWWWXaWWXaWWWXWWeeWXY40mWeeWeWWWWWYmWWYmWaWiWZWWZWWW0",
  "0/ytyt//j//////lytllytp//y//ll/zxN000222300"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_next_random_decision : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_decide_core : x64Isa.Hints := _decH #[
  "XP2727141G1D1C27180808070H070H17231G030H171H1505040I051804264G140G0D2A180A180C230H1H1H",
  "1H1H1H0C6318030827230808277808A00150010000000001421510102642HCFD85B4DG1H60101542HCFD85",
  "B41H50102442HCFD851H401020000003A42XF5YHJYJKXUDXTGYFLXS4YDMYBN0AX2002942XF5YHJYJKXUDXT",
  "GYFLXS4YDM09X2001542XF5YHJYJKXUD05200E02021YP236912329123391234912359U2216322A2322A322",
  "2A3043073164427026132285322841a06ZiiyocXnmYdsbgnoaua+imYWeuWYcre00aWmmWWWWWWWWWWWWmYYW",
  "WmWW40mWYWeeWWWYWnWWWmWWeXXWWeWY20aWWWWWWWWWoWWWeWWWWWWmWWWWWWWW00Z/////+/xx/ll///x+z/",
  "/+lt/jzzm/l/xR00071200"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_decide : x64Isa.Hints :=
  let h := _decH #[
  "YA2727141G1D1C27180808070H070H17231G030H171H1505040I051804264G140G0D2A180A180C230H1H1H",
  "1H1H1H0C63180308272308082778086513080713050803150505057805060508E001500100000000000000",
  "001420100001421510102642HCFD85B4DG1H60101542HCFD85B41H50102442HCFD851H40105A42XF5YHJYJ",
  "KXUDXTGYFLXS4YDMYBN0AX2002942XF5YHJYJKXUDXTGYFLXS4YDM09X2001542XF5YHJYJKXUD05200114215",
  "1010014201000214201000E02021YP236912329123391234912359U2216322A2322A3222A3043073164427",
  "026132285322841a06bgqYWYWbmZiiyocXnmYdsbgnoaua+imYWeuWYcre00mWWWWWeWWWWWWWWWWaWmmWWWWW",
  "WWWWWWWmYYWWmWW40eWWWWmaYeWWWWWWmWYWeeWWWYWnWWWmWWeXXWWeWY20YWWWWmWWWWWWaWWWWWWWWWoWWW",
  "eWWWWWWmWWWWWWWW00d/d///+/txl/////+/xx/ll///x+z//+lt/jzzm/l/xR00071200"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_decide }
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 104),
   (("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
