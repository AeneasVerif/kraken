module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdx), (.gpr Reg64.r8), (.gpr Reg64.rcx), (.flag CondCode.c),
  (.flag CondCode.z), (.flag CondCode.l), (.gpr Reg64.rsi), (.gpr Reg64.rdi), (.gpr Reg64.rbx),
  (.gpr Reg64.r12), (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.r9), (.gpr Reg64.r15),
  (.gpr Reg64.rbp), (.flag CondCode.g), (.flag CondCode.nc)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_weaken_binary : x64Isa.Hints := _decH #[
  "S40000112130104004526101304030413270730101304030513270700500100010000000000000000348A1",
  "57036000248570220000jWgWyjWgZZuYH0eXW00fWWWWfWaaWm00aaWWiaaWWWuW00///b////b/tt+/V00000",
  "00"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : x64Isa.Hints := _decH #[
  "XK49010024320200041A0A181B07190C2330000C0004010D450126000113041013110401041E20030C2130",
  "000C00040D45262311049001000100000000000000027P8RBNAS7U94FH2117Y81007P8RBNAS7U94FH22137",
  "Y82218P8RBNAS7U94FH2X13118c81068P8RBNAS7U94FH2Y5E2138Y82119P8RBNAS7U94FH2Y5EYB1139g810",
  "1BP8RBNAS7U94FH2YB1YC3YI0Y5E0Bs8001020011XO51uilWWyWcmbWWulWWkWooXvH0XWWXWaeWWWWWYWWWW",
  "aWWWWWW00mWmmYaWYWamXWWmXYWYWWmY00eWZWWiWYYWWYWZWWcWmWiu00X/+l++/xt/x/o/yv+/yh/x/+XvV0",
  "00052345000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : x64Isa.Hints :=
  let h := _decH #[
  "Y1211D17120C5C35031310041A0F0C2B4C0C19090E1C043D0D0000043G08040E0000042E2E0E00000H0H0C",
  "1D2808040310031A03131C24380815031310040D00040CH00000000461C2A7480400005618DC248A710501",
  "016618DC248A7E00600006618DC248A7E0060003461C2X0FA71A40101561C2X0FX2AA71B50100561C2X0FX",
  "2AA710501025XBB61C2X0FA70500016XBB61C2X0FA7XEE06X00007XBB61C2X0FA7XEEX2A187X01018XBB61",
  "C2X0FA7XEEX2AXI808X00067XD9C2YAEXBB61X0FA7070000761C2XD9XBBX0FYAEA710701018YHD61C2XD9X",
  "BBX0FYAEA70800027XD9C2YAEXBB61X0FA72D0702019XD9C2YAEXBB61X0FA7Z30Z2D18901000XaXuWXaoWu",
  "WWXpWWWyWuYWXyWeXaXvyYL0nWmWWYWmWWeWYeWWeYWXWWWWmWWXWWWWWW00emeWmXWeWWaWfaWWaXXWmWqWgW",
  "YWmWYYWe00uWWWWWeWZWnYWWaeeWeWaWWWWWeaW00dkld+/z/l//t/ip//tyz+/+t/h/x+l/xx/lV000052345",
  "000"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : x64Isa.Hints :=
  let h := _decH #[
  "Y12305241D02010C020218040104100C1127070436071303140C0H081101171G0707010101171G07070101",
  "01171G0707010101171G0707030H041101171G070703047000000053H2O0G20340005O0J8CDH2G2135G101",
  "7R1O0J8CDH2G2Q3177X010200000002H2O013201023H2O0XD81330101020615Y36A6A6A6H6qWWYmXeWqWgW",
  "WXWyZWeYWfH0aWWYmWWWWWWWWXaeWXWWWWWW00YWWXeWWWWWWWWWoaWWmXYeaY40YWXWWmWWWWeaXWXWWW00Z/",
  "vx/ydl/t/x/z/+htz+/zvYpvN0000000"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_unpermute_model }
@[expose] def ext_kissat_unpermute_model : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend : x64Isa.Hints := _decH #["00102021000000000700001200"]
@[expose] def ext_kissat_extend : List (SigEntry × Nat) :=
  [(("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_weaken_binary,
    hint_kissat_weaken_clause, hint_kissat_extend_stack, hint_kissat_unpermute_model,
    hint_kissat_extend]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
