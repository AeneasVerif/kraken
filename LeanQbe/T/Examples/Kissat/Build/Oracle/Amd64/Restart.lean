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
  Reg64.rbx, Reg64.rdi, Reg64.rsi, Reg64.rcx, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.rdx,
  Reg64.r9, Reg64.r8, Reg64.r13, Reg64.r15, Reg64.rbp]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.nz),
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.r14), (.gpr Reg64.rsi), (.flag CondCode.nc),
  (.gpr Reg64.rbx), (.slot 1 .w64), (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.rdi),
  (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.rbp), (.gpr Reg64.r13), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 4 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : x64Isa.Hints := _decH #[
  "X4303102231415161700001800202000380038210201010101040408082105080210011123A00110010000",
  "0000000000031491810100649L6N7NAJ5H4060002449L6NAJ51B40101449L6UBNA1140100549L6UBN7NA05",
  "00051491110100249XM42152020802001L2312A230304045230522214230512045820451Y151ieWWWWaWWW",
  "WWWWXgpZJ0XWWfWYWXWWWWWWYeWWW00mWamfWWWaWgYYXaWae40XWWWWWWWWWWWW00l+/xs/by+ttlhxwzt/tl",
  "N0002304600"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_restart : x64Isa.Hints := _decH #[
  "XD50340215031C231D2B1101010838081101010868020E210101081D2B1101010838081101010868020E21",
  "01010850000000014611101011461710103646D4JCG5ODRB37196X0307646D4JCG5XRDXUB3719603010206",
  "10XmdWXWyYwWcWyWaZmhfqYXW70YWWWWWWWWWeWWXWWWWWmeY00mXeWmbXWWYWbWYWqaWYWeaX00mXWWWaWeWY",
  "WaWWWmXWWWWW00Z+/zl+/rz//x/r/x+tt/x/ltzV0000304600"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_backtrack", [i64, i64], []), 232)]

@[expose] def hint_kissat_switch_search_mode : x64Isa.Hints :=
  let h := _decH #[
  "cH3031021D0D0D250204080101070705010801311121321521014102111504050505251102040305591F16",
  "15231707202350041D03080D023C000E2707022307022D08040C0E1G0G040802332H031H0H3G0G08380443",
  "1421020308A104080231021723110107070103230808530602070602A31115020533110103010101017101",
  "0505050505230540110302010101040408082105080301023121150514040405001D0D1505050D05050404",
  "080D0D2502040801010706050108061206150204080101070705010807111616061105111101M000000001",
  "4B2961020214B111010454BYE9YGFYK5YI6175010134BYE9YGF0300015YK5YE94BYI6YGF11501016YK5YE9",
  "4BYI6YGFZ11060005AYK5YE94BYI6YGFZ11ZM7Z9DZCDZHC0Ac0007BYK5YE94BYI6YGFZ11ZM7a3IZS7a2Ca2",
  "J14BY0110GYK5YE94BYI6YGFZ11ZM7a3Ca3IZS7a2Ja4Ea4KaHHaHLa0D14GY011544BYE9YGFYR704000054B",
  "YE9YGFYR7YK5115010054BYE9YGFYR7YK5115010634BYE9YGF163010734BcT9cU603000114B01000014B01",
  "0002000000114B111010124BeP42152020524Bg39162010224BgJ6172010L02041bP232772272043483394",
  "235A72292622954229222293A2213043033150423025104303315042302510430331504230251043033150",
  "42302510430331504230251dE20057kQ62625AXA6365636XanaWWWWWWWWWWfWariWWWWWnkiWergmWmfeqZk",
  "yWWZuWZWWfoWuWbgriWWWWcWcuydWckWeXmWcWuZmWWm+ZaawrgqYoXekawcrbmWWWYZJ0eWWWmmXWaaWWWWWW",
  "WWXWWWeWWeYWWWWeWWWeWmWWWWYaWWWXWWWWWWWWWWYYWmWWWWWYWWmWWWWWWWWWWWWmWWWWWWWW80fWWWfWWW",
  "WaWWWeeamYYWWWWWWWaWmWWaWWaXaWmqaWYWaWgWWWWfYWWWWmXXWWmmqWeXXWeWeXXYXWaeXWWWWWWWXWWWeW",
  "WWWYeWe40qWWWqWXWZWXmWWWWWYWWcWeWWWYWWWWWWWWWWWeWWWaWWWeXWWWaWWWWZWYiaZeYYWWWWWYWeWmWW",
  "WWWWWWWWWWWeWWWeWWWWbWWWW00Z////x/bxx/by///p///jlo+hx+//////t+/x/t//pyt++tt/x/p/X////b",
  "v///+/zz/+++d/Xqb/l/lyixz/tlz///yl//z///l//+/vl/lN00066046BCA00"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_restarting, hint_kissat_restart,
    hint_kissat_switch_search_mode]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 152),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("f64u_log10_u64", [i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
