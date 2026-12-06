module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22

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
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X26)),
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
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))), (.slot 0 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 6 .w64), (.slot 5 .w64),
  (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : armIsa.Hints := _decH #[
  "XL2011121304551406070809090A0607140B280C25140B060728080C0607240445140607080C0C0A06071A",
  "2809151A0607280809060770019001004C360A28129B402004C360A2813CB6403056C360A281G6O82CB602",
  "04019001014C360A281296402056C360A281XP6Y181960100KI656367636165606761606H65636A6165676",
  "1606iWmieWWXiWWXmXWueWWXiYL0XWWmWXXWXWWYaWYWWWXWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWWaWWW",
  "WaWWWmWWeWWWWaW00+l/b/++h+h/jv/yx/++h+h/lV0000000"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : armIsa.Hints :=
  let h := _decH #[
  "Y63018045502321406070C140514050906072A0A04040D1505090C32141A090202390C32141A090202390C",
  "32141A090202320935141A02050506050D17320935141A0205050607B00000000370985129C30200351709",
  "839C6303073709851163010037098511630100370985116301025709851XB6XD50500015709851XB6XD505",
  "00015709851XB6XD50500014709851XB60400034709851ZG60400008J64655116I6YD606R6YbvmWWahpmah",
  "pmahpmahmWWWWfWYyu50XWWmWYaWXWWWXWWWXWWWXWWWmWmWYWWW00mWeWXYWWmWWWmWWWmWWWmWYgqeWXaWWG",
  "0umXWWXnmWXnmWXnmWXnWWWXWWWke00Z+kdl/zvyk//yk//yk//yk//vedaxyt/+V0000000"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_keep_backbone_candidates }
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : armIsa.Hints := _decH #[
  "E4918150E122525250E222525250E2000000015604651A88915501002B6I6XXpiYZcueL0mWWWWWWa00eWWW",
  "mWWY00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : armIsa.Hints := _decH #[
  "Y84B0B1F1G1H1I1J191K2L1M1N350E4O0P0O0O210303320202010Q0735081A050507071C0R0A07010C0E07",
  "012C4121010721071808010105040504050505040538080505070K0K010E6001600100CJJHI46UNSM60FHQ",
  "LDGBF9BL92KPC0201FX9P46SM60HIFHQLDGBF9BL9JJX4KUNXG318F0100IX9PJJHI46X4KUNSMXG3XM260XBO",
  "XOQFHQLDGBF9BL911IYW010CFX9PJJHI46UNSM60FHQLDGBF9BL9X4KZ410F0000FX9P46SM60HIFHQLDGBF9B",
  "L9JJX4KZ41UN0F0002a5K3703013323933543253163873683490K207210223239245252261278286294HL6",
  "16C64676068636XA6C6560616A6863636ZmWWWWWqWitcWWWYWXcWZnmuZrjgr90XWWWWWWWYWWmWWWYWeWeWW",
  "WWWWWWWWWW00mWWWYXWXWWeWWWXebebYWaWWWWeWWWW00YWXmWWdWWWWaXoWWWWWWYWfnWeWWWWW00+v//txz/",
  "y//l///zlqlqh/t////l////V000A6ABCDEF00"]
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
  "Z64S16061H1911151T1Q18643N060E2M0L3U0R010A0C01070626313621101201050E182525250E0A05072V",
  "310R0A0701080E07283235172X0072X0072X02X0063604072X0070631140505010747610600071441003U2",
  "607053814010108071800010E152121210E110VB065X1NQ8S4ILTDH4VX00260400D5X1LTNQF9FX24I8S6X3",
  "JX4HX5DHPX6BX73VX00D0307KX1VXAL5X1LTNQF9FX24I8S6X3JX4HX5DHX2X0X9MPX6BX7Y66XICXIX80KmW0",
  "000NX1VXAL5X1LTNQF9FX24I8S6X3JX4HX5DHX2X0X9MPX6BX7Y66XICXIX8X4NY81Y7215NmW0103JX2X0XAL",
  "5X1NQLTF9FX24I8S6X3JX4HX5DHPX6BX7YO5XICXIX8Y661VJXWW010E74IaPVaS28SLTNQDH1X0701008aS25",
  "X1NQ8S4ILTDHaPV2608020244IaPVaS28S164010188S4Ib8X0LTNQDHaPVaS2206802044c364IaPVaS20400",
  "007c364IaPVaS28Sc50c48117010E040G90A182306GA36H33I329351342M231JF229222213F42602J10426",
  "02J1L229542226X022122222382260G2260JX56B6C666G6Q6X36C6767646F6D6F606C686D6D6YaXpiWWWbu",
  "XppWWZuWWtWcWkZZWiXmWcppWWWZZWWZcuWXecppWWXvmW/rgr50mWWWWmWWmWWWaWWYWWYWeWWWaWmWWWWWWW",
  "WWWfXWWWWWWWWWWWWWaWWWWW00eWWYWeWWeaWYYWWnWWXWbWWWYWeWmWWWXebeWammWWaWWWWWXYgWYXWWWW00",
  "naWWWWyWmnWWXeWWZmYWdXXWaWmWYWvWWWXXWWXYeWWWYWvWWWemWWWWW00l/l//x/ll/lt/xv/+zz/z/r///x",
  "/l+////zlql/s+///t/////yxZ/xz////V0007BABCDEFGKLMN00"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 144),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 0)]

@[expose] def hint_kissat_binary_clauses_backbone : armIsa.Hints :=
  let h := _decH #[
  "YN36041016160A0A0A1A0A0606040606062X01Q2N0101040101011S0S0S010000000505040105050000050",
  "D0S0S44340104050A05041M1T0M040116060D3115050Q071A1A0A11072A160A160A110A11040416110E1A0",
  "40604D001L0010024I5Q02000634ICX25Q16301015U64ICX2X2NTX011501016U64ICX2X2NTX0XCS0600012",
  "CX24I2HL202005CX24IX2NTX0XSS36LX1503058YCHCX24IX2NTX0XSSY4X1YFT1L801018YCHCX24IX2NTX0X",
  "SSY4X1YFT1L80100AY3LYCHCX24IX2NTX0XSSY4X1YFTYGM1QA01092CX24I1L201054Z9LCX24IZF60400013",
  "Z9LCX24I03000B040B90A1B2301YL20E1XK221052210522105221052210X322101221012210IP636764636",
  "5606060626361606X3686C616G6bbWWWbWYXWmeWWWWWWcWWWmWWWdmWWWWWXemWWWYq10mWWaXWWaeXYaeWWW",
  "WWWWWWWWWWWW80femeeaYXWmeXfYWWaWaWnYaeWWXWWWmWWagbeW40YWWWWWWWWWYWYYWWWWWWWWW00X/////i",
  "k/lltxz+/dyjv//t/t+zxtlp/z//+///tZrl/N0001AABCDEFGKLM00"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 0),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 304),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 0)]

@[expose] def hint_kissat_count_watches : armIsa.Hints := _decH #[
  "P3530000035050A0D18050E261406000607401400060601070120011001032N5M826120200756D6851052A",
  "5105216hWYuaXuT0XWWWWYWWW00mWYWXXeW00YXWmeWWuK0Z+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
