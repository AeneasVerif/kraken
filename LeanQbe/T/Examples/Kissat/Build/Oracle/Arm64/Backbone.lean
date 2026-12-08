module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS30

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X6))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 1 .w64), (.slot 2 .w64), (.slot 3 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.slot 5 .w64), (.slot 4 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : armIsa.Hints := _decH #[
  "XL2011121304551406070809090A0607140B280C25140B060728080C0607240445140607090B0B0A06071A",
  "290C151A060729090C06077001C001004C360A2812CB402004C360A2813CB6403056C360A281G6O82CB602",
  "0401C001014C360A2812C6402056C360A281XP6Y191C60100KI656367636165606761606H65636A6165676",
  "1606iWmieWWXiWWXmXWueWWXiYL0XWWmWXXWXWWYaWYWWWXWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWmaeWW",
  "XaWWWmXWeeWWXaW00+l/b/++h+h/jv/yx/++h+h/lV0000000"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : armIsa.Hints := _decH #[
  "X13C120451053514060703140114010B06072A0A0404350B3614010713060A0601074000000003507C922B",
  "3302005507C922Y0a0D2Y0e0E3B36503073507C9211301006J64655116P6A6eXkiWWWfWYyu50YWXWWWWWmW",
  "YWWW00XWWoWWgqeWXaWWG0XdaWWXfWYke00dyx+h//edaxyt/+V0000000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : armIsa.Hints := _decH #[
  "E4B151C0F1C2C2C2C0F2C2C2C2C0F2000000015614650A58B1C501002B6I6XXpiYZcueL0mWWWWWWa00eWWW",
  "mWWY00vaWXoeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : armIsa.Hints := _decH #[
  "YB4G0G1H19181I1J1K1L2M1N13360F4O0P0O0O260505161606060202073C1A000C0C0707110Q0A07010B0F",
  "070121412101072007001000000O0604060406060604060620000606070L0L060F70016001000000000GJJ",
  "HI4RU3USSN6TF8FUQMQVD9DX0BH9GLK2LPG0201JX9P4RSN6THIF8FUQMQVD9DX0BH9GLKJJX4LU3USXG510J0",
  "100OX9PJJHI4RX4LU3USSNXG5XM66TXBOXO2F8FUQMQVD9DX0BH9GLK2Y0dVD2Y01E10OaW010CJX9PJJHI4RU",
  "3USSN6TF8FUQMQVD9DX0BH9GLKX4LZ5O0J0000JX9P4RSN6THIF8FUQMQVD9DX0BH9GLKJJX4LZ5OU3US0J000",
  "304001023V8304315326337Z68240251262273KL616C646363606B606XA6C646160616A646363636cWWWWW",
  "WqWitcWWWYWWsWYnmuZrjgr90YWWWWWWWYWWmWWWYWeWeWWWWWWWWWWWW00XWWWWaYWXWWeWWWXebebXWaWWWW",
  "eWWWW00aWZWWWkWWWWaXpWWWWWWoXfnmeWWWWW00Zzp//ltx/y//l///zlqlqj/t////l////V0004B289A0BC",
  "DEFG00"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_backbone_analyze : armIsa.Hints := _decH #[
  "X75613121C1B08350A0M360A0A310F112000250A200A1A00000625040F1F100F30002B000F060606500160",
  "01136HB49FCD2I8OM166XG1108HB49FCI8OMB3D22Y01D118O1008HB49FCI8OMB3D22Y01D118O1074XU649F",
  "CD21B41101020733X46I6X26iuWWWWuaiciXgXukgL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00ceW",
  "WWWjaaXaWWWmaW00d/n/+/t+x/j+//t+tz//V0000000"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : armIsa.Hints :=
  let h := _decH #[
  "ZU4I16061J1B19181N1R1M643P060F2T0O3X10Q000A020007062630362011150C000F102020200F0A0C072",
  "L300Q0A0700050F0725333C172G072G072525063604072G070630140C0C00074F060X20F1C110X310060X3",
  "0X3000X30O0X3311C06101211350B0X30766050B071440013X126070C3B1400000B071C01000F102020200",
  "F100LD065HNR8I4KLNDJ4L5B360400DNR5HLNFBFX44K8I6X0JX5HVDJPUBS3LGOD0307KX1LXAONR5HLNFBFX",
  "44K8I6X0JX5HVDJX2GX9TPUBSY66XI2XIX60KamW0000NX1LXAONR5HLNFBFX44K8I6X0JX5HVDJX2GX9TPUBS",
  "Y66XI2XIX6X4PY8CY7510NamW0103JX2GXAONR5HLNFBFX44K8I6X0JX5HVDJPUBSYOCXI2XIX6Y661LJfWW01",
  "0E74KaPLaS38ILNNRDJ15701008aS35HNR8I4KLNDJaPL25B80205AaQ5aRBaS35HNR8I4KLNDJaPL0A00029a",
  "S35HNRbDO8I4KLNDJaPL25B9020444KaPLaS38I1640101A8I4KcD5LNNRDJaPLaS32Y0a0D2Y0e0E216A0204",
  "4d864KaPLaS30400007d864KaPLaS38IdA1d9C107010B040BH083RC30331632733134535IX462H22J32145",
  "236KC42I52K6042I52K6L221042271X062322K3214B22I5G22I5UX56B6C666G6Q6X36C6767646F6D686761",
  "6460656565616E606D606C686D6D6XYWvsWWWYyWvvmWXyWYqrbWWWYYmWWWtWcWkZZWiXmWcppWWWZZWWZcuW",
  "XecppWWXvmW/rgr50eWWWWeWWeWWWYWWgWWWWWWXWmanYWWYWeWWWaWmWWWWWWWWWWXXWWWWWWWWWWWWWaWWWW",
  "W00aWWXWaWWaYWXXWWbWWWWYXameYenWWXWbWWWYWeWmWWWXebeWammWWaWWWWWXYgWYXWWWW00ioWWWokWeem",
  "WWqWWWWbWWmgWmWWapmYWdXXWaWmWYWvWWWXXWWXoeWWWYWvmWWemWWWWW00d/t//z/tt/tx/zy//m////xysd",
  "Zvczz/z/r///x/l+////zlql/s+///t/////yxZ/xz////V0007B289A0BCDEFG00"]
  { h with crossData := CrossOracleS30.cd_arm_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 128),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 0)]

@[expose] def hint_kissat_binary_clauses_backbone : armIsa.Hints :=
  let h := _decH #[
  "YJ3604111H160A0A0A1A0A0606040606062J1K2G060604060101160606010000010C0C04000C0C01010C0N",
  "0X20N4404043C0A0C041O1L0O040016060X23010000K071A1A0A1P070400042A160A160A160A16041A0ID0",
  "01I001000000000000000024R5K02000634RCH5K16301016UT4RCHX2GTJVK11601017UT4RCHX2GTJVKXC60",
  "700012CH4R2TI202002CH4R1T201005CH4RX2GTJXSN3TIP503058YBTCH4RX2GTJXSNY6PYEL1I801018YBTC",
  "H4RX2GTJXSNY6PYEL1I80100AY5IYBTCH4RX2GTJXSNY6PYELYFO1KA01030408H023X42003XR2003IP63676",
  "46365606060626361606X2686C616G6aYXWmWWWWWWWZWWWeWWWdmWWWWWXemWWWYq10XYeWWYWmWYaWnWamWW",
  "WWWWWWWWWWWW80meaYXWnaWqnWWYWYWemoeWWXWWWmWWagbeW40XWWWeWWWWWZWZcWWWmWWWWW00X//++/ltxz",
  "+zp+cy//x/x/k+xlt/z//+///tZrl/N0000B289A0BCDEFG00"]
  { h with crossData := CrossOracleS30.cd_arm_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 0),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 288),
   (("kissat_assign_unit", [i64, i32], [.bool]), 224),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 0),
   (("kissat_flush_trail", [i64], [i64]), 944)]

@[expose] def hint_kissat_count_watches : armIsa.Hints := _decH #[
  "Q3C3101011C1C0C0A0X2150C0F2614060106074014000606010701300110010000000032NCM52612020085",
  "63696851052A5105216hWYuaXeT0XWWWWYWWW00mWYWXXeW00YfWoeWWuO0d+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_assign_unit", [i64, i32], [.bool]), 224),
   (("kissat_flush_trail", [i64], [i64]), 944)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
