module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rcx, Reg64.rax, Reg64.rbp, Reg64.rdx, Reg64.r8, Reg64.r9,
  Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.flag CondCode.c), (.flag CondCode.z), (.gpr Reg64.rbp), (.flag CondCode.nc),
  (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.r12), (.gpr Reg64.r15),
  (.gpr Reg64.r13), (.slot 3 .w64), (.slot 1 .w64), (.gpr Reg64.rbx), (.slot 6 .w64),
  (.slot 2 .w64), (.slot 4 .w64), (.gpr Reg64.r14), (.slot 0 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : x64Isa.Hints := _decH #[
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
  "0489AB"]
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_random_decision_level : x64Isa.Hints := _decH #[
  "Z9370623231011011404040114041B0B0B041B050B0401010104040004101000162500110114040401251B",
  "0B1101010B01010404080B0B210504080000040B0B0100041504110502080000020B0B0100001112140410",
  "011010001B120004040413100000000043360105700100010334H5M7711301012774H0200033774HYIM143",
  "01023774HZ2G10301025a0Ba22774Ha6411501016a0Ba22774Ha64a9106000602001B230CXF22C0X040C33",
  "0CJ2315J2251AX86264636V62625AXE65636Xu+WXWqXanaWWWWWWWWWWfcYeuXaWWYYefevH0aWYWWWWWWWWW",
  "WWWWWWWWWWWWWWYWWWWmWWWWW00YYXWWYWWWWWWWWfWWWfWWWWeWXXWWWWeWWWXY40eYWWiWWWWWXeWWXeWXWZ",
  "WWuWWWWWeWuZWWW00lvxz//x///////+bx/+by///d/zz///xl///zxN0002204"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_next_random_decision : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_decide_core : x64Isa.Hints := _decH #[
  "XP26261419121B26110101060A0601162319030116111100000400110425491401012812081200230B191A",
  "1B1B1B0A631203022623020226A401900100010014H101010264HHBF280B4D9116010154HHBF280B411501",
  "0244HHBF28011401020000003A4HXF0YHGYJJXU1YLBYFMXS4YD9YBF0A200294HXF0YHGYJJXU1YLBYFMXS4Y",
  "D909200154HXF0YHGYJJXU105200A02001YT2331123111232112307S22737225022250C22C2322511a06xZ",
  "dkocXnmYdsbgnoaua+imYWeuWYcre00aWmmWWWWWWWWWWWWmYYWWmWW40mWYWeeWWWYWnWWWmWWeXXWWeWY20X",
  "WWWWWWWWWWoWWWeWWWWWXWWWWWWWWW00l/////+/xx/ll///x+z//+l//jzzm/l/xR000410"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104)]

@[expose] def hint_kissat_decide : x64Isa.Hints := _decH #[
  "YB26261419121B26110101060A0601162319030116111100000400110425491401012812081200230B191A",
  "1B1B1B0A631203022623020226A401562013010613000103100000007100050001C00100010014H1010100",
  "14H101010264HHBF280B4D9116010154HHBF280B4115010244HHBF2801140105A4HXF0YHGYJJXU1YLBYFMX",
  "S4YD9YBF0A200294HXF0YHGYJJXU1YLBYFMXS4YD909200154HXF0YHGYJJXU105200214H101010014H01000",
  "214H01000A02001YT2331123111232112307S22737225022250C22C2322511a06bgqYWYWbmWxZdkocXnmYd",
  "sbgnoaua+imYWeuWYcre00mWWWWWeWWWWWWWWWWWaWmmWWWWWWWWWWWWmYYWWmWW40eWWWWmaYeaWWWWWWmWYW",
  "eeWWWYWnWWWmWWeXXWWeWY20YWWWWmWWWWWWXWWWWWWWWWWoWWWeWWWWWXWWWWWWWWW00Z/d///+/txlt/////",
  "+/xx/ll///x+z//+l//jzzm/l/xR000410"]
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
