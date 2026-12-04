module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS31

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 4 .w64), (.slot 5 .w64),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : armIsa.Hints := _decH #[
  "8300100020314050410014001000e1000X4000XyiN00000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints :=
  let h := _decH #[
  "dA2617140128080419053A17070B8C093909010D0500030D0E010E0F0G050G050G0541100DA90G3C0H056F",
  "0F3F0D0C0E0G051B0D3G020D0030030C030D030B030C030D100C030302030I0B1D0J0K0D0J0J0K0D2L0M1K",
  "0J0J3N0N0J0B0I0253030D0O020O0O0F013F010N000200010I025N0J0D2D12190109020013050910040409",
  "0219130219230B1J0G1C1F1E130P491B190B0919012B09092139091909290424042A2H0437043602070609",
  "01140D0105080A07140104020910050919090B140A341B000B09170404100210130210230B1C0F1G1E1P13",
  "0J401B100B0010012B0000213909190929042404S00140010254QQ7NA66E849RST5K48054QNA66Q7E854EF",
  "PG5I5O784QQ7NA66XSRXTSE8XUT08c400154QE8XUTXSRXTS05600084QQ7NA66XSRXTSE8XUT1P8c4110B4QE",
  "8Q7Y9PYJHNA66XSRXTSXUTYD91EBXnQ110B4QQ7Y9PYJHNA66XSRXTSYD9E8XUT3CEGBXuS376E4QYJHQ7NA66",
  "XSRXTSXUTYD9E8Z6EZCGY9PZJ00ElyA001E4QYJHQ7NA66XSRXTSXUTYD9E8Z6EZCGY9PZJ00ElyA002DYJH4Q",
  "Q7NA66XSRXTSXUTYD9E8Z6EZCGY9P0Ddy900014Q010001EYJH4QQ7NA66XSRXTSXUTYD9E8Z6EZCGY9PZV00E",
  "ly9002HYJH4QQ7NA66XSRXTSXUTYD9E8Z6EZCGY9Pa0CZV0a5Ia430Hty9000HYJH4QQ7NA66XSRXTSXUTYD9E",
  "8Z6EZCGY9Pa0CZV0a5Ia430Hty9007MYJH4QQ7NA66XSRXTSXUTYD9E8Z6EZCGY9PaTJaLKaILa0CaRNaJMZV0",
  "a5Ia430Mqdy900A44QE8XUTXSR19461020000003B4QXUTd9FdBEcL4dD3d7CE8cJ0d5Gd4J0Bi2002A4QXUTd",
  "9FdBEcL4dD3d7CE8cJ0d5G0Ai200154QXUTd9FdBEcL405200274Qf76f67eQHeNAeV7f4607ZO00244QfF8fH",
  "7fGA194A10234QfF8fH719321110000003B4QfF8h4Eh6PgF4h83h2GgC9gD7h0FgVC0Bi2002A4QfF8h4Eh6P",
  "gF4h83h2GgC9gD7h0F0Ai200154QfF8h4Eh6PgF405200F02001XK43423534634114135448110341141354Y",
  "HA3253123363073640A252221263270246J832531233630728252221263270E83253123363072825222126",
  "3270YS832531233630728252221263270D223562214A22143cN6aU6b96ccYbaiZXWahigqnqgaWhoWWeXWWa",
  "WyyxWWccYbaiZXWahigqnqgWWaWmmWmWWdiWWWWyWWWWkuWkamWWWWWWeWWWkWXuWWddWkk/maWWWWWXvuYyeu",
  "L0XWWWWWWWWWWWWWWeXXWWWWWWWWWWWWYWYWWWXYWWWXWmmWWYWWWWeWYXWWWWWWWaWXWmWWWWWWXWaaaWWWWW",
  "WWWW00XWWaWmmWWWaXWmWWWeWXaWmnWWWWWWWWWWXWWaWmmWWWaXWmWWoaXWWYWWWnWmYWmeeWWXaWWWaXXWnW",
  "XWaeWYaWqeWWYWWWWnYYYWXeWWmXWY00YWWWWWWWWWXaWWWmWXWXuWWWWWWWWkkWWWYWWWWWWWWWXaWWWmWYWW",
  "WWWWWWWZaeWWWiYaWWcencaWWWWWWmWmWacWWuWWZpWdcWWWWWWWWWyuciWW00//////z/tt++////tz+/w//l",
  "yitW+zZ/////////z/tt++////tz+/+chtz//x//+j+/x+/dl//yp///tzz+z/y/td/xn+ta//x///+zvvvWXl",
  "/+/ylxV0007789AB0CD"]
  { h with crossData := CrossOracleS31.cd_arm_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints :=
  let h := _decH #[
  "ZT3013161P191A1H1F0B020B1C0C0E5E5E5C2G0C02053C2G059M0B0M0E0J0U1N0O3C111B0C0D0E0U0L0B6E",
  "2E0B0K050G050J010G05110L0B4E0E0J0J0D0G052V0G050E3J0B0G051E010G050O0G0G0C0G0B0G0G0G1I0D",
  "1B020B1G0G0C5C5C5G240G02053C2405400B040D23040D1D040214047400020D340D0D2430230B04L00000",
  "000ALFB644DP7093JHHAF95X00A0000ALF7093B644DPJHHAF95X01GA0100ALF7093B644DPJHHAF95X01GA0",
  "1065LF7093DP5X01E50100ALFB644DP7093JHHAF95X02I7A0200BLFB644DPJHHAF970935X0Y2I1EB0106HY",
  "37LFB644DP7093Y2IYNCYDNYEOYICY6MJHHAF95X01JHdW0100IY37LFB644DP7093Y2IYNCYDNYEOYICY6MJH",
  "HAF95X0YRL3JKGIdW0347ELFB644DPJHHAF970935X0Y2IYNCYDNYEO0EeW0000IY37LFB644DPJHHAF970935",
  "X0Y2IYNCYDNYEOYICY6MZIL1GIZmW0119BLFB644DPJHHAF970935X0Y2I0B00023DP5X0aTE0300006aTELF7",
  "093DP5X014601006aTELF7093DP5X014601062DP5X00200012DP5X013201002DP5X0234202032DP5X01420",
  "1002DP5X013201062DP5X0142010392305gD2250G22500XscWZWWrgqWWWiWiWcuWcztjxWWWWWWWWWmXuWuW",
  "ZmWWWWWxmWWahoWXtuZiWZkxszmWWrgL0mWWnWYWWWWWaeWmWoWWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenW",
  "WmeWXWWeWWWWWWWaWW00eWWemXeWWWXYaWfWXWWgWWWWWWbaeWYWWoXaWfWoWXYYeaoWXYaemWeaWWmWbWWWWW",
  "WYoWW00oWWXWaWWWmmWaWaWYeXYipavaWWWWWaWWWWiWWXXmWWWWWfmXWWXoWWmWXaWncfoioWWWW00/X//kly",
  "d///yxp/b/y//X//////mtd/x/+hyt/b+h/zxvdoh/zvtk//Zt/+l/m//////uh//V0001489AB"]
  { h with crossData := CrossOracleS32.cd_arm_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints :=
  let h := _decH #[
  "bS371P1T0Q1L01023404032J02032G0G0C2C05520E2G0G0F2F053K05140404200014020800010204100508",
  "2400040410051410040D140B140004041005110B040B240B190H411101310B040B040B040B191A010D1109",
  "0B0B190D19200000010900000B1309391B030B001309091G021G1C020G1C0B1E0P1F1J1K1C0L4G1B1G0B0G",
  "1G012B0G0G21300010002009290924010401190509340B0404190219100209100B130G1C1F1E100P491B19",
  "0B0919012B090949091909290424041401M0014001016465HBTCQ9P7706800079P7746EL5HBTCQ1K7Y0101",
  "99P7746EL5HBTCQHKK4139g0100A9P7746ELHKK4PJ5HBTCQ33GCAp03256465HBTCQY6X0771868102746BTC",
  "QYE8Y6X0775H074000746BTCQYE8Y6X0775H074002746BTCQYE8Y6X0775H074006546Y6X077BTCQ145G100",
  "746BTCQZJHYE8Y6X0771A7C101846BTCQZJHYE8Y6X077ZPA08C001846BTCQZJHYE8Y6X077ZPA148C10A546",
  "aD4CQY6X077054002546aD4CQY68Y6X01054115C46aD4CQc3Jc5KbG9c7Cc1FbD0bE3bVPbUE0Cu4002B46aD",
  "4CQc3Jc5KbG9c7Cc1FbD0bE3bVP0Bu4001646aD4CQc3Jc5KbG9064001346CQBT1932103146010003946CQe",
  "IFeKEdV4eM0eGCeEGeD3092002846CQeIFeKEdV4eM0eGCeEG082004040B5091YF230462210a922C03YD5l/",
  "//////////VcT6ZP6eaWiiermiaWnjngoabYXmYWoWWccYbaiZXWahigqnXemXkeWWjXWWWYWWWWWWdYWcWWee",
  "YWgaaWmWpYWuccXmiiZZWaL0eoWWWWWWWWWWWWYWWmWWWWWWWWWeXWWeWWWmWWW00mWWWWWWWmYYWWWWmmeaWW",
  "oWWWWWWWXWWaWmmWWWaaYWWWXWmWabafWYWfbWqeWWmonWWeYWmWWYmWWaWmWaXWWeWYm00aWWWWWWWWamWWWW",
  "WmWWWWWWYWWWWWWWWWXaWWWWWaWdWWWaWWWWWWWWWWWWWWYWWYWWXWXWWWWXuWeZoWmdaXvWW00l+//////++/",
  "xx///++/lt/Yh///////z/tt++////ttx/h/z+//nrtj/x/jn+tl/++uyl/lv+d/uwp//p+//tz//l/w/V0001",
  "789AB0CD"]
  { h with crossData := CrossOracleS31.cd_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_reduce_purge", [i64], [i64]), 880),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_reduce_purge", [i64], [i64]), 880)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
