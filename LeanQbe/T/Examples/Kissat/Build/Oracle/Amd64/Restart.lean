module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS36

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rax, Reg64.rdi, Reg64.rcx, Reg64.rsi, Reg64.rbp, Reg64.rbx, Reg64.r8,
  Reg64.r9, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.nz),
  (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.rdx), (.flag CondCode.nc), (.slot 0 .w64),
  (.gpr Reg64.rdi), (.slot 3 .w64), (.slot 4 .w64), (.gpr Reg64.r8), (.gpr Reg64.r9),
  (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.gpr Reg64.r13), (.gpr Reg64.r12),
  (.gpr Reg64.r14), (.slot 2 .w64), (.slot 1 .w64), (.slot 7 .w64), (.slot 8 .w64),
  (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : x64Isa.Hints := _decH #[
  "X6303102231415111600001700202000372102010101150206070101060404050101100105012360011001",
  "031481710100549LANBJ5H4050002448LANBJ51140101448LAU1NB1440104148111010CN43403314230244",
  "3023230223202302223110404121154324311020310231172220O22201XP51XmWWWWWmWWWWWXgpZJ0aWWWW",
  "WWaWWWWWeWeW00YWWWXaWWWgYYXaWae40bWWaWWWWWWWWWW00lx/l/utpxlhxwzt/tlN00050"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_restart : x64Isa.Hints := _decH #[
  "X350360215031C231D291101010737120E21010107371D291101010737120E210101073750000000014F11",
  "1010114F141010364FODR9D6JCG5146410564FXJDXM9D6JCG51460101020520kXmWyYwXucWZmhfqYXW70YW",
  "WWWWWWeWWWWWmeY00mmXXXWWYYWaaaWYWeaX00YWmWaWeWeYWWmXWWWWW00Z++/zzz//xx/ttt/x/ltzV00002",
  "65"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_backtrack", [i64, i64], []), 216)]

@[expose] def hint_kissat_switch_search_mode : x64Isa.Hints :=
  let h := _decH #[
  "eQ303102190909250206070101060404050101311121321521014102111506050505251102060305561115",
  "152319202350041F03070F0239000C2G0G02230G022D07090H0C1I0I1702332J031I0I3F0F17370443142H",
  "0704090C1C0J0C0702332F0I09076F0F072D0C022I0I022C02090F0I372F2C0D0I09071921020307A10407",
  "02310219233353050I04070C0933010704010124070F0H0911011702332G031404350517370143112J02A3",
  "11010301010101810105050505052305401103020101010606070722010507030125012116061404040614",
  "04190909040205040605050606110611110100011909150505090505060607090925020607010106040I05",
  "010I120I150206070101060404050101151I1I0I1105111101T0000000014E2461020214E111010454EYE6",
  "YK5YIKYGL195010134EYGLYE60300015YK5YE64EYIKYGL11501016YK5YE64EYIKYGLZ01060005BZLG4EZ8F",
  "YK5YIDYIKZBFYE6YGLZ01ZG90B50038YK5YE64EYIKYGLZ01ZRGZLG08a0004AYK5YE64EYIKYGLZ01ZRGZLGa",
  "2Ha1914Aa0110CYK5YE64EYIKYGLZ01ZRGZLGa2Ha19a3CaGJ14Ca0118AYK5YE64EYIKYGLZ01bDMZRGZLGbC",
  "41CAe0100FYK5YE64EYIKYGLZ01bDMZRGZLGbC4bEDbEBbAHbHJbRN4OI9AFe0402Hc2AYK5YE64EYIKYGLZ01",
  "bDMZRGZLGbC4bEDbEBbAHbHJbVObRN39FIHm032544EYGLYE6YQ904000054EYE6YQ9YK5YGL115010054EYE6",
  "YQ9YK5YGL115010644EYGDYGLYE61J4010154EYGDYGLYE6eBJ05000894EYGDYGLYE6eBJf5HeIIeH5f4F119",
  "0110B4EYGDYGLYE6eBJf5HeIIeH8f4Ff69fJG11B011514E01000014E010002000000114E111010124Ei262",
  "152020414E151010224Ek5F1I2010224EkLI112010N02062Z5232332311H2241M227262282YS2347D22841",
  "23721238504357337N4307274143672701229652275342732976435833772247ZR2303O22301223002230b",
  "G2051Bp36265636E62625AXA6365636XanaWWWWWWWWWWfWamWWWoYgoWWWWWetcWcbgqWaZdkWWWuWxZokWiy",
  "amXmWyWZuifoWuWbgriWWWcWWiuWucXmuXpmYWWcWcuypmZdXaWuWZWiXuWWelXoawrgqYoXekawcrbmWWWYZJ",
  "0aWWWXWWWWWYYWmYYWWWWWWWWWeWWaWWWaWWWWWWWWWWWWWWeWWWWeWmWWWWYaWWWWWWWYWmWWWWWWWWWXWWWW",
  "WWWWWWXXWeWWWWWXWWWWWWWWWWWWWWWmWWWWWWWW80fWWWfWWWWYWWWWmWWWWXXYeXXWWWWWWWXWaWWYWWWYWa",
  "aWXXXeWmWfWeaWmYWaWgWWWWfYWWWmWYWXWeaWmabWYWWWmXXWWeegWaWmmaWaWmnWmYaXWWWWWWWXWWWeWWWW",
  "YeWe40XeWWXeWXWZWWWWWmcWuWWWWWXWWZWaWWWWmWWWWWWWiWfmmcmaaWWWuWWWWeWWWWeXWWWaWWWZWWceWe",
  "YWmeWmmWWWZWYiaXqXXWWWWWXWaWeWWWWWWWWWWWWWeWWWeWWWWgWWWW00Z/////+bx/+by///x///s/////rz",
  "vlbz/l/////z/t//v///x/tt/zzyl+//j/lt+/x/p/X////bv//+l/xZz/lt+ltn/x//+/zz//llZ/t+Y/t/t+",
  "cj+/xtz///yl//z///l////nl/lN00096659ABC"]
  { h with crossData := CrossOracleS36.cd_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_restarting, hint_kissat_restart,
    hint_kissat_switch_search_mode]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
