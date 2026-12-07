module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS29

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.slot 0 .w64), (.slot 4 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 6 .w64), (.slot 5 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : armIsa.Hints := _decH #[
  "XL2011121304551406070809090A0607140B280C25140B060728080C0607240445140607080C0C0A06071A",
  "2809151A0607280809060770019001004C360A28129B402004C360A2813CB6403056C360A281G6O82CB602",
  "04019001014C360A281296402056C360A281XP6Y181960100KI656367636165606761606H65636A6165676",
  "1606iWmieWWXiWWXmXWueWWXiYL0XWWmWXXWXWWYaWYWWWXWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWWaWWW",
  "WaWWWmWWeWWWWaW00+l/b/++h+h/jv/yx/++h+h/lV0000000"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : armIsa.Hints := _decH #[
  "Y9301B0455083814060709140514050206072A0A04040D041606080235141C050A05180235141C050A0518",
  "0235141C050A051802351416050A0606050D0738023514060719050A0506079000000003709B5122930200",
  "351709B329630307351709B16301003709B5119301035709B51XC9XE60500015709B51XC9XE60500015709",
  "B51XC9XE60500014709B51XC90400009J64655116L6Y7606I6A6YWhpWWWnkeYbvWetaXYyWWWWWfWYyu50mW",
  "eWWYWWaWWWmWWYWWWeWWWmWmWYWWW00eWamWXeWYWWWeWWXWWWaWWggqeWXaWWG0XvWaWWcWWWuWWZWWWieWWW",
  "XWWWke00X/c/o//ydtx/+/l/xz//lt//Xedaxyt/+V0000000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : armIsa.Hints := _decH #[
  "E4918150E122525250E222525250E2000000015604651A88915501002B6I6XXpiYZcueL0mWWWWWWa00eWWW",
  "mWWY00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : armIsa.Hints := _decH #[
  "Y84B0B1F1G1H1I1J191K2L1M1N350E4O0P0O0O2103033202020Q0Q0735081A050507071C0R0A07010C0E07",
  "012C4121010721071808010105040504050505040538080505070K0K010E70016001000000000CJJHI46UN",
  "SM60FHQLDGBF9BL92KPC0201FX9P46SM60HIFHQLDGBF9BL9JJX4KUNXG318F0100IX9PJJHI46X4KUNSMXG3X",
  "M260XBOXOQFHQLDGBF9BL911IYW010CFX9PJJHI46UNSM60FHQLDGBF9BL9X4KZ410F0000FX9P46SM60HIFHQ",
  "LDGBF9BL9JJX4KZ41UN0F0002a5K3703013323933543253163873683490K20721022323924525226127828",
  "6294HL616C64676068636XA6C6560616A6863636ZmWWWWWqWitcWWWYWXcWZnmuZrjgr90XWWWWWWWYWWmWWW",
  "YWeWeWWWWWWWWWWWW00mWWWYXWXWWeWWWXebebYWaWWWWeWWWW00YWXmWWdWWWWaXoWWWWWWYWfnmeWWWWW00X",
  "+v//txz/y//l///zlqlqh/t////l////V000A6ABCDEF00"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_backbone_analyze : armIsa.Hints := _decH #[
  "X7581B1C151203390A0F380A0A310E182101200A200A1A00000129040E1E110E310122010E000000500100",
  "01136H246F5DCI3OF106XG1107H246F5I3OFBBDC117O1007H246F5I3OFBBDC117O1074XU046F5DC1241100",
  "3X46I6X26iuWWWWuaiciXgXukgL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00ceWWWWiWaXaWWWmaW0",
  "0d/n/+/t+x/j+//t+tz//V0000000"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : armIsa.Hints :=
  let h := _decH #[
  "ZV4S16061L1911151T1I18643H060E2N0U3V0R010A0C01070626313621101205010E182121210E0A05072X",
  "0310R0A0701080E07283235172X1072X1072X12X1063604072X107063114050501074E06080E010106020X",
  "20505060X2050X20521010808010500010D07660500071441003V2607083214010102071200010E1821212",
  "10E110X0C065QNI8S4MLTDL4X0X1U960400DNI5QLTF9FX34M8S6X4JX5HX6DLPX7BX83X0X1UD0307KX1X0XA",
  "UNI5QLTF9FX34M8S6X4JX5HX6DLX2X1X9NPX7BX8Y66XICXIX90KamW0000NX1X0XAUNI5QLTF9FX34M8S6X4J",
  "X5HX6DLX2X1X9NPX7BX8Y66XICXIX9X4HY85Y7211NamW0103JX2X1XAUNI5QLTF9FX34M8S6X4JX5HX6DLPX7",
  "BX8YO5XICXIX9Y661X0JfWW010E74MaPX0aS98SLTNIDL15701008aS95QNI8S4MLTDLaPX0250802008aS95Q",
  "NI8S4MLTDLaPX02508020A44MaPX0aS98S164010188S4Mc35LTNIDLaPX0aS9206802044cU64MaPX0aS9040",
  "0007cU64MaPX0aS98Sd00cV2117010E040B90C182306GA36G33H329351342M231IF229222213F42602I104",
  "2602I1L229542226X022122222382260G2260TX56B6C666G6Q6X36C6767646F6D68676164606C616260606",
  "D606C686D6D6nWixWWWXkWiyuWW+WWWWWWWWWWWtWcWkZZWiXmWcppWWWZZWWZcuWXecppWWXvmW/rgr50aWWW",
  "WaWWaWWWXWWaWWXXWmanYWWYWeWWWaWmWWWWWWWWWWfXWWWWWWWWWWWWWaWWWWW00YWWWmYWWYXWWmmWYmWWmm",
  "eYWnWWXWbWWWYWeWmWWWXebeWammWWaWWWWWXYgWYXWWWW00afWWWWdWaaeWWgWebWWYWmWWWZmYWdXXWaWmWY",
  "WvWWWXXWWXYeWWWYWvWWWemWWWWW00Z/x//+/xx/xz/++l/ul//Yddvczz/z/r///x/l+////zlql/s+///t//",
  "///yxZ/xz////V0007BABCDEFJKLMN00"]
  { h with crossData := CrossOracleS29.cd_arm_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 144),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 0)]

@[expose] def hint_kissat_binary_clauses_backbone : armIsa.Hints :=
  let h := _decH #[
  "YP36041016160A0A0A1A0A0606040606062X11Q2N060604060505100000050606050101040601010505010",
  "S0D0S440404350A01041M1U0M040116060D3115050Q071A1A0A1T070401042A160A160A110A11040416110",
  "E1A040604E001L00100000000024I5Q02000634ICX35Q16301016UH4ICX3X2NTX1VQ15601017UH4ICX3X2N",
  "TX1VQXC00700012CX34I2HL202005CX34IX2NTX1XSS3HLT503058YBHCX34IX2NTX1XSSY6TYEU1L801018YB",
  "HCX34IX2NTX1XSSY6TYEU1L80100AY5LYBHCX34IX2NTX1XSSY6TYEUYFM1QA010B2CX34I1L201054ZBLCX34",
  "IZH60400013ZBLCX34I03000C040B90A1B2301O20E1XR20E1XR221052210522105221052210X3221012210",
  "12210IP6367646365606060626361606X2686C616G6ggWWWgWaYXWmWWWWWWWZWWWeWWWdmWWWWWXemWWWYq1",
  "0XYeWWYWmWYaWnWamWWWWWWWWWWWWWW80onWmmeaYXWnaWqnWWYWYWemoeWWXWWWmWWagbeW40XWWWWWWWWWYW",
  "YYWWWWWWWWW00d////+uz++/ltxz+zp+cy//x/x/k+xlt/z//+///tZrl/N0001AABCDEFJKLM00"]
  { h with crossData := CrossOracleS29.cd_arm_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 0),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 304),
   (("kissat_assign_unit", [i64, i32], [.bool]), 240),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 0)]

@[expose] def hint_kissat_count_watches : armIsa.Hints := _decH #[
  "P3530000035050A0D18050E2614060006074014000606010701300110010000000032N5M826120200756D6",
  "851052A5105216hWYuaXuT0XWWWWYWWW00mWYWXXeW00YXWmeWWuO0d+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_assign_unit", [i64, i32], [.bool]), 240)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
