module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rcx, Reg64.rax, Reg64.r12, Reg64.rdx, Reg64.r8, Reg64.r9,
  Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.r13, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.flag CondCode.c), (.flag CondCode.z), (.gpr Reg64.r12), (.flag CondCode.nc),
  (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.gpr Reg64.r15), (.slot 3 .w64), (.slot 1 .w64), (.gpr Reg64.rbx), (.slot 6 .w64),
  (.slot 2 .w64), (.slot 4 .w64), (.gpr Reg64.rbp), (.slot 0 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : x64Isa.Hints :=
  let h := _decH #[
  "Z3201112231410056336111101300001050510052543361111013000010517102318000008433601000605",
  "04090A0B200A052300052C080001041D0E0D0805332A0901086404082A0B0527070529050104093824240B",
  "0901081120030323160853360005H00100010036F8GA203000154H6F8GA2F405000074H696F8B8GA2F4201",
  "7020194H696F8B8GA2K1F4J009000474H696F8B8GA2F42017020294H696F8B8GA2XF1F4XE009000376F818",
  "GA24HY77Y7I107010366F8GA2Y77Y7I4H06000266F8GA2Y77Y7I4H060002B6F8GA2Y77Y7I4HZ50Z09YV4YR",
  "1Z2B0BY0007B6F8GA2Y77Y7I4HZIJZBBZBKZ5KZH01LBm0100E6F8GA2Y7I4HZIJZBKZ5KZH0ZJ4ZJMZFCZMEa",
  "0N4D91LEa0402Fa7L6F8GA2Y7I4HZIJZBKZ5KZH0ZJMZFCZMEa4Da0N3149Fe03255646F818GA21050101564",
  "6F818GA20500036646F818GA2bP006000J0200184312333YK2364O2253X723433221492264523221435730",
  "5A2210D2260D22127224602246022463225402232I2231322230Xu+WaiWWWiWWvmXmiZXmZdWaWuWcXmWWkd",
  "mWcqWvanu+WaWZaodZubcL0aWYWeXXXWWWWWWWWaXWWWWWWWWXYWmWWWWmWeWWmWWWYWmWoWWWWeWWW00YYXWa",
  "emmmWWXWWaWYWmeXWegWaWnWeWbWmeaaeWeWWYXWemfWWWeaWme00eYWWWWWWcWWimWmaXWmXXWWWWWYWmWWYW",
  "mWWWWeWWeWWWWXWWXWWWW00Xvxz/tk++///y//sdx+/ly/lZ/mwz/l/n+/lmtl/l//xz/k/b///lt+/lV00076",
  "0489AB00"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_next_decision_variable }
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_random_decision_level : x64Isa.Hints :=
  let h := _decH #[
  "YK37062323101101140404010625110114040401251B0B1101010B01010404080B0B210504080000040B0B",
  "0100041504110502080000020B0B0100001112140410011010001B12050404041310000000004336010560",
  "010001032774H0200033774HXNM14301023774HY7G10301025Z5BZ72774HZB411501016Z5BZ72774HZB4ZE",
  "106000602001B230CF22C0V40C330CJ2315J22517XJ62625AXE65636A5GdZuWaYmaoamWWWWWWWWWXaufcWf",
  "evH0mWeWWWWWWWWWWWWWWWWWWWWWWWmWWW00eeaWWeWWWWWWWXaWWXaWWWXWWeeWXY40XWeWXmWWWWWbWWWbWW",
  "aWiWZWWZWWW00X/dlt//il//////utl/utp//y//ll/zxN000220400"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_next_random_decision_level }
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_next_random_decision : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_decide_core : x64Isa.Hints :=
  let h := _decH #[
  "XP26261419121B26110101060A060116231903011611110000040011042549140902281108110B230A1A1A",
  "1A1A1A0B6311030126230101267101900100010014H101010264HHBF280B4D9116010154HHBF280B411501",
  "0244HHBF28011401020000003A4HXF0YHKYJNXU2XT9YFFXS4YDJYBI0AX200294HXF0YHKYJNXU2XT9YFFXS4",
  "YDJ09X200154HXF0YHKYJNXU205200E02001YP236712327123371234712357U22163222232223222230430",
  "331C442302C132255322541a06ZiiyocXnmYdsbgnoaua+imYWeuWYcre00aWmmWWWWWWWWWWWWmYYWWmWW40m",
  "WYWeeWWWYWnWWWmWWeXXWWeWY20aWWWWWWWWWoWWWeWWWWWXWWWWWWWWW00X/////+/xx/ll///x+z//+l//jz",
  "zm/l/xR00071000"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_decide_core }
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72)]

@[expose] def hint_kissat_decide : x64Isa.Hints :=
  let h := _decH #[
  "YB26261419121B26110101060A060116231903011611110000040011042549140902281108110B230A1A1A",
  "1A1A1A0B6311030126230101267101562013010613000103100000007100050001C00100010014H1010100",
  "14H101010264HHBF280B4D9116010154HHBF280B4115010244HHBF2801140105A4HXF0YHKYJNXU2XT9YFFX",
  "S4YDJYBI0AX200294HXF0YHKYJNXU2XT9YFFXS4YDJ09X200154HXF0YHKYJNXU205200214H101010014H010",
  "00214H01000E02001YP236712327123371234712357U22163222232223222230430331C442302C13225532",
  "2541a06rgmeWeWsWZiiyocXnmYdsbgnoaua+imYWeuWYcre00YWWWWWXWWWWWWWWWWWaWmmWWWWWWWWWWWWmYY",
  "WWmWW40XWWWWYWmfWmWWWWWmWYWeeWWWYWnWWWmWWeXXWWeWY20eWWWYWWWWWWWaWWWWWWWWWoWWWeWWWWWXWW",
  "WWWWWWW00ly////x+/j+/////+/xx/ll///x+z//+l//jzzm/l/xR00071000"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_decide }
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
