module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS28

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X6))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.slot 3 .w64), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.slot 2 .w64), (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.slot 5 .w64), (.slot 4 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : armIsa.Hints := _decH #[
  "X920111213045514060707081409260A25140926060A2B0C240445140907070818290A151829090A1B0C90",
  "01A001004C3A281602A9402004C3A281603A9B403015C3A28160GB2A9502026C3A28160GBM62A96020301A",
  "001014C3A281602AB402015C3A28160XLB1A501026C3A28160XLBXR91A60100EK676361656461616J6A616",
  "961616XnWumWsWWWiaZXWXiYL0eWaWYaYWXYWWWWWeaWW00aWYWXYXWanWWeWYaYWe00nWemWoWWWaaXXWXaW0",
  "0dp/x/zxz/sy//l/xtx/lV0000000"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : armIsa.Hints := _decH #[
  "T3A1904550030140214051405032B0C2808040430033B14120B080B050C60000000037A99512323020057A",
  "99512Y0a0D2Y0e0E332B5030167A9951DB2Y0a0D2Y0e0E2326020537A9951153010147A9951XA50400004K",
  "655126X16YbvmWWWoYyu50XWWmWWWYWWeWW00mWeWXgnWWaWWG0aumWWYoYie00Z+k/l/zWyvtt/+V0000000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : armIsa.Hints := _decH #[
  "E4310150F152525250F252525250F20000000156A4B51A08315501002B6I6XXpiYZcueL0mWWWWWWa00eWWW",
  "mWWY00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : armIsa.Hints := _decH #[
  "Y84G0G1H1I1J1K171L1M2N161O3B0F420P02022B03031B15050509090C3B18010B0B0C1A0Q080A000F0A2A",
  "4A2B0B2C010C0111010B0B010401040101010401012A0A01010C0M0M0B0F8001B001000000000FJ7JRHK4S",
  "UOUTS6SU6VFJQNDIBH9GLL2MPF0201IX9P4SS6SU6VHKFJQNDIBH9GLLJ7JRX4MUOUTXG311I0100NX9PJ7JRH",
  "K4SX4MUOUTS6SUXG3XM56VXB2XO9FJQNDIBH9GLL2Y0dVD2Y01E11NmW0102OY01X9PJ7JRHK4SX4MUOUTS6SU",
  "XG3XM56VXB2XO9FJQNDIBH9GLL2Y0dVD2Y01E0OXWW0007JX9PJ7JRHK4SUOUTS6SU6VFJQNDIBH9GLLX4MZ2B",
  "Z2X00J0000JX9P4SS6SU6VHKFJQNDIBH9GLLJ7JRX4MZ2BZ2X0UOUT0J000404001023V6314325336YR23032",
  "8230241252263KL616C646363606B606X16D646160616A646363636uWWWWWWbWvkiWWeWsWYnmuZrjgr90ea",
  "WWWWWeeYWWWWWWWWWWWW00aWWWWmeWaYWWWWWabXXWaWWWWeWWWW00mWeWWXuWWWWeYaWWWWoXenmeWWWWW00l",
  "sl/z+/l/px/////tnzz/t////l////V0004B27890ABCDEF00"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_backbone_analyze : armIsa.Hints := _decH #[
  "X75B121915130630080O3B08083A0F1A2101200821081801010B20040F1F110F310123010F0B0B0B5001B0",
  "01136H347F5D9I6OO1B6XG1108H347F5I6OOB2D92Y01D1A8O1008H347F5I6OOB2D92Y01D1A8O1074XUB47F",
  "5D91341101020633X46I6X26iuWWWWuaiciXgXukgL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00aeW",
  "WWWfaaWaWWWmaW00d/n/+/t+x/j+//t+tz//V0000000"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : armIsa.Hints :=
  let h := _decH #[
  "ZR4M1B0B1N1312161P1S1O643I0B0F2G0L3X10Q010809010C0B2B313B211A1005010F112121210F08050C2",
  "J310Q0801000F2032351C2V0C2V0C20200B3B042V1C0B31140505010C4F0B0X20F151A0X3110B0X30X3010",
  "X3020X33A150B11191A30030X30C6B00030C14410A3X12B0C0533140101030C150A010F112121210F110JF",
  "065KNS8M4HLPDN4J03760400DNS5KLPF3FX44H8M6RJX5HTDNPUBX03JVLD0307KX1JXALNS5KLPF3FX44H8M6",
  "RJX5HTDNX2VX9GPUBX0Y6BXI9XIX60KamW0000NX1JXALNS5KLPF3FX44H8M6RJX5HTDNX2VX9GPUBX0Y6BXI9",
  "XIX6X4IY85Y7011NamW0103JX2VXAL5KNS8M4HLPDNF3FX46RJX5HTPUBX0YO5XI9XIX6Y6B1JJfWW0102GYTJ",
  "X2VXALNS5KLPF3FX44H8M6RJX5HTDNPUBX00G0006FX1JXALNS5KLPF3FX44H8M6RJX5HTDNPUBX01VF010374",
  "HaNJaQ78MLPNSDN10701008aQ75KNS8M4HLPDNaNJ20380205AaO0aP3aQ75KNS8M4HLPDNaNJ0A00029aQ75K",
  "NSbB28M4HLPDNaNJ2039020444HaNJaQ78M1B40101A8M4HcB0LPNSDNaNJaQ72Y0a0D2Y0e0E2ABA02044d6B",
  "4HaNJaQ70400007d6B4HaNJaQ78Md8Ad75117010B040AG073RC30331532H33134435IX462G22J32145236K",
  "C42I52K6042I52K6L221042261Q62322K3214822I5K22I5UX56B6C666G6Q6T6D6767646C6E686761646065",
  "6565616E606D606C686D6D6emcjmWWWtWckiWWlWWrbfeWWWmqWWWbuWukZZWiXmWZfvmWZZWWZcuWXecppWWX",
  "vmW/rgr50YWWWWYWWYWWWWmWYmWWWWWWeaXaemWWmYWWWaWmWWWWWWWWWXXWWWWWWWWWWWWWaWWWWW00XWWWeX",
  "WWXWmWeeWXeWWWWmfaYWoaeWWeXWWWYWeWmWWWXXeWammWWaWWWWWXYgWYXWWWW00YamWWapWYYaWWbWWWWXeW",
  "aYmaWWXauWecXXWaWmWXWemWXXWWXYeWWWYWnWWWemWWWWW00X/z///lzz/z+//ld/yd///+/bnu+ftll/lz//",
  "/x/l+////zzl/s+///t/////yxZ/xz////V0007B27890ABCDEF00"]
  { h with crossData := CrossOracleS28.cd_arm_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 128),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 0)]

@[expose] def hint_kissat_binary_clauses_backbone : armIsa.Hints :=
  let h := _decH #[
  "YJ3B041A1K1B08080818080B0B040B0B0B2N1H2G0B0B040B0A0A1B0B0B0A01010A0505040105050A0A050P",
  "0X20P440404350805041L1I0L04011B0B0X23111010H0C1818081J0C040104281B081B081B081B04180MD0",
  "01M001000000000000000024S5H02000634SCK5H1B301016UV4SCKX2GTNVH1A601017UV4SCKX2GTNVHXCB0",
  "700012CK4S2VM202002CK4S1V201005CK4SX2GTNXSP3VMJ503058YBVCK4SX2GTNXSPY6JYEI1M801018YBVC",
  "K4SX2GTNXSPY6JYEI1M80100AY5MYBVCK4SX2GTNXSPY6JYEIYFL1HA01030407G023X42003XR2003IP63676",
  "46365606060626361606X2686C616G6aYXWmWWWWWWWZWWWeWWWdmWWWWWXemWWWYq10XYeWWYWmWYaWnWamWW",
  "WWWWWWWWWWWW80meaYXWnaWqnWWYWYWemoeWWXWWWmWWagbeW40XWWWeWWWWWZWZcWWWmWWWWW00X//++/ltxz",
  "+zp+cy//x/x/k+xlt/z//+///tZrl/N0000B27890ABCDEF00"]
  { h with crossData := CrossOracleS28.cd_arm_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 0),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 288),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 0),
   (("kissat_flush_trail", [i64], [i64]), 944)]

@[expose] def hint_kissat_count_watches : armIsa.Hints := _decH #[
  "Q353A0A0A151505080X210050F2B140B0A0B0C4114010B0B0A0C0A3001A0010000000032N5M02BA2020085",
  "63696851052A5105216hWYuaXeT0XWWWWYWWW00mWYWXXeW00YfWoeWWeO0d+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192),
   (("kissat_flush_trail", [i64], [i64]), 944)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
