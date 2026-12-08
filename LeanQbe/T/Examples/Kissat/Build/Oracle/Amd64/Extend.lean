module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS23

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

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
  "XR49010024320200041A0A181B07190C2033030C000403040100040D450100042601000400041113100400",
  "041E20030C2130000C00040D45262311048001000100000000000000027P8RBNAS7U94FH2117Y810074FH2",
  "S7P8RBNAU92107622C8P8RBNAS7U94FH2YBE2138Y82119P8RBNAS7U94FH2YBEYH1139g8101BP8RBNAS7U94",
  "FH2YH1YI3YO0YBE0Bs8001020010Xmu+WXuWjWgWWZWZuWWWkWooXvH0YWWYWemWWWWWaaWaWWmXWWWWWWW00X",
  "WXXWaeWaWfWYYaYaWemoWYWWmY00mWcWWyWaaWWWWWWuWWWdWmWiu00Z/y/zz/tl/t/b/vvtvt/ccf/x/+XvV0",
  "00052345000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : x64Isa.Hints :=
  let h := _decH #[
  "YD291711120C5C350004031310041A0F0C234C0C17070B1C0438080D0D0407043G07040C0B0707040C2B2C",
  "0B0B00000H0C0H0C0C182A0A040C0D100D1E0D1D1C0C243D0D150D1D10040C0800040CD00000000469C2A1",
  "480400005C2486987A110501016C2486987A1E00600044X2F69C2A11A401015X2F69C2A1X4A13501005X2F",
  "69C2A1X4A10501036XD3X2F69C2A1XGB06X00007XD3X2F69C2A1XGBX4A177X010D7XF7C2YHBXD369X2FA10",
  "700007XD3X2F69C2XF7YHBA110701047XF7C2YHBXD369A1X2F280702029XF7C2YHBXD369A1X2FZE0ZD81D9",
  "01000YeZmWWofWXmWWWWciWWWZmWcWmWlWYWoWXvyYL0YmbWWWaaaWWYWWYXWXWWmXYWYWWWWaWWWeWXWWWW00",
  "XeYmXWYYYWWXeWneqWmWgWnaXaWbWYmWmaWWoYWe00XmWWWWWWmWWZWYaXWWWmYYWYWXWWWWWWeaW00Xzdwlz/",
  "xxx//zl+zcp+//h+ytyt/r/w/+/p/+hx/lV000052345000"]
  { h with crossData := CrossOracleS22.cd_x64_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : x64Isa.Hints :=
  let h := _decH #[
  "Y12305241D02010C020218040104100C112707043607130314030H081101171G0707010101171G07070101",
  "01171G0707010101171G0707030H041101171G070703046000000053H2O0G20340005O0J8CDH2G2135G101",
  "7R1O0J8CDH2G2Q3177X01022H2O013201043H2O0XD81330101020615Y76A6A6A6H6gWWXeWqWgWbWWWXWyZW",
  "eYWfH0YWWXeWWWWWWWWWaaeWXWWWWWW00XWWWqWWWWWWWWWYWaWWmXYeaY40XWWmWeWWWWWeaXWXWWW00/yz/+",
  "Zt/x/z/+//vxtz+/zvYpvN0000000"]
  { h with crossData := CrossOracleS23.cd_x64_kissat_unpermute_model }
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
