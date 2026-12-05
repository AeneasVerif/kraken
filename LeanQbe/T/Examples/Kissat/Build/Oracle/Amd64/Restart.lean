module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rax, Reg64.rdi, Reg64.rcx, Reg64.rsi, Reg64.r12, Reg64.rbx, Reg64.r8,
  Reg64.r9, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.nz),
  (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.rdx), (.flag CondCode.nc), (.slot 0 .w64),
  (.gpr Reg64.rdi), (.slot 3 .w64), (.slot 4 .w64), (.gpr Reg64.r8), (.gpr Reg64.r9),
  (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.r14),
  (.gpr Reg64.rbp), (.slot 2 .w64), (.slot 1 .w64), (.slot 7 .w64), (.slot 8 .w64),
  (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : x64Isa.Hints := _decH #[
  "X6303102231415111600001700202000372102010101150206070101060404050101100105012360011001",
  "031481710100549LANBJ5H4050002448LANBJ51140101448LAU1NB1440104148111010CN43403314230244",
  "3023230223202302223110404121154324311020310231172220O22201XP51XmWWWWWmWWWWWXgpZJ0aWWWW",
  "WWaWWWWWeWeW00YWWWXaWWWgYYXaWae40bWWaWWWWWWWWWW00lx/l/utpxlhxwzt/tlN0005000"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_restart : x64Isa.Hints := _decH #[
  "X350360215031C231D291101010737120E21010107371D291101010737120E210101073750000000014F11",
  "1010114F141010364FODR9D6JCG5146410564FXJDXM9D6JCG51460101020520kXmWyYwXucWZmhfqYXW70YW",
  "WWWWWWeWWWWWmeY00mmXXXWWYYWaaaWYWeaX00YWmWaWeWeYWWmXWWWWW00Z++/zzz//xx/ttt/x/ltzV00002",
  "6500"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_backtrack", [i64, i64], []), 216)]

@[expose] def hint_kissat_switch_search_mode : x64Isa.Hints :=
  let h := _decH #[
  "eG303102190909250206070101060404050101311121321521014102111506050505251102060305561115",
  "15231909202350041F03070F0239000C2G0G02230G022D07090H0C1I0I1702332J031I0I3F0F1737044314",
  "2H0704090C1C0J0C0702332F0I09076F0F072D0C022I0I022C02090F0I372F2C0D0I09071921020307A104",
  "07023102192311010909012353050I04070C0933010704010124070F0H0911011702332G03140435051737",
  "0143112J02A311150205331101030101010171010505050505230540110302010101060607072201050703",
  "013121150516060605001909150505090505060607090925020607010106040I05010I120I150206070101",
  "060404050101151I1I0I1105111101T0000000014E2FI1020214E111010454EYE6YK5YIKYGL195010134EY",
  "GLYE60300015YK5YE64EYIKYGL11501016YK5YE64EYIKYGLZ11060005BZMG4EZ9FYK5YIDYIKZCFYE6YGLZ1",
  "1ZH90B50038YK5YE64EYIKYGLZ11ZSGZMG08a0004AYK5YE64EYIKYGLZ11ZSGZMGa3Ha2914Aa0110CYK5YE6",
  "4EYIKYGLZ11ZSGZMGa3Ha29a4CaHJ14Ca0118AYK5YE64EYIKYGLZ11bEMZSGZMGbD41CAe0100FYK5YE64EYI",
  "KYGLZ11bEMZSGZMGbD4bFDbFBbBHbIJbSN4OI9AFe0402Hc3AYK5YE64EYIKYGLZ11bEMZSGZMGbD4bFDbFBbB",
  "HbIJc0ObSN39FIHm032544EYGLYE6YR904000054EYE6YR9YK5YGL115010054EYE6YR9YK5YGL115010644EY",
  "GDYGLYE61J4010154EYGDYGLYE6eHJ05000894EYGDYGLYE6eHJfBHeOIeN5fAF1190110B4EYGDYGLYE6eHJf",
  "BHeOIeN8fAFfC9fPG11B011534EgLFgMI03000114E01000014E010002000000114E111010124EiH6215202",
  "0524EjRF1I2010224EkBI112010N02062Z5232332311I2241M227262282YS2347D22841237212385043573",
  "37N4307274143672701229652275342732976435833772247a02303O22301223002230b020517pL62625AX",
  "A6365636XanaWWWWWWWWWWfWariWWWWWnkiWergmWmfeqZkyWWXmXsdayWvufWZWXuWdmuWpaXmWgrguWWWiWW",
  "vmXmiZXmZdWaWWiWjnvdWckYeXmWcWuZmWWm+ZaawrgqYoXekawcrbmWWWYZJ0eWWWaaXWaaWWWWWWWWXWWWeW",
  "WeWWWeWWWWWWWWWWWWWWmWWWWWmXWWWWWaeWWWWWWWaXWWWWWWWWWWYWWWWWWWWWWYYWmWWWWWYWWWWWWWWWWW",
  "WWWWmWWWWWWWW80fWWWfWWWWaWWWYYamYYWWWWWWWaWmWWaWWaWWWaWeeWYYYmXWWoWmeXWWaWeWqWWWWoaWWX",
  "WWaWYWmeXWegWaWWXWYYWWmmqWeXXWeWeXXYXWaeXWWWWWWWXWWWeWWWWYeWe40XeWWXeWXWZWXmWWWWWYWWcW",
  "eWWWYWWWWWWWWWWWuWpXWjWeeWWXmWWWWmWeWWWmYWWWeWWWcWWimWmaXWmXXWWWWcWaueZeYYWWWWWYWeWmWW",
  "WWWWWWWWWWWeWWWeWWWWgWWWW00Z/////+bx/+by///p///hxo+hx+//////t+/x/t//p///t/ll/xxu/z/+x+",
  "/lz//t/d+Z///+hp//y//sdx+/ly/lZ/t//z/xx/+++d/lyb/l/lyixz/tlz///yl//z///l////nl/lN00096",
  "659ABC00"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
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
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
