module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS14
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS15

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
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 4 .w64),
  (.slot 5 .w64), (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.gt), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : armIsa.Hints := _decH #[
  "83001000203140504100140010024626e1000X4000XyiN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints :=
  let h := _decH #[
  "d62617140128080419053A17070B8C093909010D0500030D0E010E0F0G050G050G0541100DA90G3C0H056F",
  "0F3F0D0C0E0G051B0D3G020D0030030C030D030B030C030D100C030302030I0B1D0J0K0D0J0J0K0D2L0M1K",
  "0J0J3N0N0J0B0I0253030D0O020O0O0F013F010N000200010I025N0J0D2D12190109020013050910070704",
  "0214190214290B1F0913161A1G0C441B140B0414012B0404213404240424042A2H04370436020706090114",
  "0D0105080A07140104020910050914040B190A391B000B04170606190219100219200B130G101A1H1C0F49",
  "1B190B0919012B090921340424042404S00140010254PQ7NA66E849QRS5K48054PNA66Q7E854EFTG5I5O78",
  "4PQ7NA66XSQXTRE8XUS08c400154PE8XUSXSQXTR05600084PQ7NA66XSQXTRE8XUS1T8c4110B4PE8Q7Y9TYJ",
  "HNA66XSQXTRXUSYD91EBXnQ110B4PQ7Y9TYJHNA66XSQXTRYD9E8XUS3CEGBXuS376E4PYJHQ7NA66XSQXTRXU",
  "SYD9E8Z6EZCGY9TZJ00ElyA001E4PYJHQ7NA66XSQXTRXUSYD9E8Z6EZCGY9TZJ00ElyA002DYJH4PQ7NA66XS",
  "QXTRXUSYD9E8Z6EZCGY9T0Ddy900014P010001EYJH4PQ7NA66XSQXTRXUSYD9E8Z6EZCGY9TZV00Ely9002HY",
  "JH4PQ7NA66XSQXTRXUSYD9E8Z6EZCGY9Ta0CZV0a5Ia430Hty9000HYJH4PQ7NA66XSQXTRXUSYD9E8Z6EZCGY",
  "9Ta0CZV0a5Ia430Hty9007MYJH4PQ7NA66XSQXTRXUSYD9E8Z6EZCGY9TaTJaLKaILa0CaRNaJMZV0a5Ia430M",
  "qdy900A44PE8XUSXSQ19461020000003B4PXUSd96dBAcL7cK7d73E8cJ0d59d4F0Bj2002A4PXUSd96dBAcL7",
  "cK7d73E8cJ0d590Aj200154PXUSd96dBAcL705200274Pf46f37eNHeKAeS7f1607ZO00244PfC8fE7fDA194A",
  "10234PfC8fE714321110000003B4PfC8h1Ah3HgC6gB6gV0g94gA7gTGgS30Bj2002A4PfC8h1Ah3HgC6gB6gV",
  "0g94gA7gTG0Aj200154PfC8h1Ah3HgC605200F02001XK43423534634114135448110341141354YHA325312",
  "3363073640A252221263270246J832531233630728252221263270E832531233630728252221263270YS83",
  "2531233630728252221263270D223562214A2214X4C69606K6564646T6G6T6B666X46A6A6268646D65656A",
  "616V626XN6B6F6B6XG62686Y16B6F6B6ZZXanmiaWnjngocnemXkeWXWaWWmZppiWWuufaiZXWahigqnqgWWaW",
  "mmWmWWdiWWWWyWWWWkuWkamWWWWWWeWWWkWXuWWddWkk/maWWWWWXvuYyeuL0aWWWWWWWWWWWWWeXXWWWWWWWW",
  "WWWWYWYWWWXYWWWXWmmWWYWWWWeWYXWWWWWWWaWXWmWWWWWWXWaaaWWWWWWWWW00aWWmYYWWWWmaYWWWXWWamY",
  "YaWWWWWWWWWXWWaWmmWWWaXWmWWoaXWWYWWWnWmYWmeeWWXaWWWaXXWnWXWaeWYaWqeWWYWWWWnYYYWXeWWmXW",
  "Y00XWWWWWWWWWamWWYWWWWdWWWWWWWWXvuWWWeWWWWWWWWXaWWWmWWWWWWWWWWWZaeWWWiYaWWcencaWWWWWWm",
  "WmWacWWuWWZpWdcWWWWWWWWWyuciWW00l/////t++/xx///+/tx/h/z/noyZxql////////z/tt++////tz+/+",
  "chtz//x//+j+/x+/dl//yp///tzz+z/y/td/xn+ta//x///+zvvvWXl/+/ylxV0007789AB0CD00"]
  { h with crossData := CrossOracleS14.cd_arm_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints :=
  let h := _decH #[
  "ZT3013161T191A1H1F0B020B1C0C0E5E5E5C2G0C02053C2G059M0B0M0E0J0U1N0O3C111B0C0D0E0U0L0B6E",
  "2E0B0K050G050J010G05110L0B4E0E0J0J0D0G052V0G050E3J0B0G051E010G050O0G0G0C0G0B0G0G0G1I0D",
  "1B020B1G0G0C5C5C5G240G02053C2405400B040D23040D1D040214047400020D340D0D2430230B04L00000",
  "000ALFB644DT7093JHHAF95X00A0000ALF7093B644DTJHHAF95X01GA0100ALF7093B644DTJHHAF95X01GA0",
  "1065LF7093DT5X01E50100ALFB644DT7093JHHAF95X02I7A0200BLFB644DTJHHAF970935X0Y2I1EB0106HY",
  "37LFB644DT7093Y2IYNCYDNYEOYICY6MJHHAF95X01JHdW0100IY37LFB644DT7093Y2IYNCYDNYEOYICY6MJH",
  "HAF95X0YRL3JKGIdW0347ELFB644DTJHHAF970935X0Y2IYNCYDNYEO0EeW0000IY37LFB644DTJHHAF970935",
  "X0Y2IYNCYDNYEOYICY6MZIL1GIZmW0119BLFB644DTJHHAF970935X0Y2I0B00023DT5X0aTE0300006aTELF7",
  "093DT5X014601006aTELF7093DT5X014601062DT5X00200012DT5X013201002DT5X0234202032DT5X01420",
  "1002DT5X013201062DT5X0142010392305gD2250G2250X1R6P606D6H656H636D6268686D686B6868606564",
  "626F6P606D6C676067656F606A6XscWZWWrgqWWWiWiWcuWcztjxWWWWWWWWWmXuWuWZmWWWWWxmWWahoWXtuZ",
  "iWZkxszmWWrgL0mWWnWYWWWWWaeWmWoWWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenWWmeWXWWeWWWWWWWaWW0",
  "0eWWemXeWWWXYaWfWXWWgWWWWWWbaeWYWWoXaWfWoWXYYeaoWXYaemWeaWWmWbWWWWWWYoWW00oWWXWaWWWmmW",
  "aWaWYeXYipavaWWWWWaWWWWiWWXXmWWWWWfmXWWXoWWmWXaWncfoioWWWW00/X//klyd///yxp/b/y//X/////",
  "/mtd/x/+hyt/b+h/zxvdoh/zvtk//Zt/+l/m//////uh//V0001489AB00"]
  { h with crossData := CrossOracleS14.cd_arm_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints :=
  let h := _decH #[
  "bO371T1S0P1L01023404032J02032G0G0C2C05520E2G0G0F2F053K05140404200014020800010204100508",
  "2400040410051410040D140B140004041005110B040B240B190H411101310B040B040B040B191A010D1104",
  "0B0B140D14290904010904040B1009391B000B04190707100210130200130B1G0C131H181F0E401B100B00",
  "10012B00002134042404240424010401190509340B0707140214190204190B1900131A1H1G0C441B140B04",
  "14012B04044404240424041401M0014001016465HBSCP9T7706800079T7746EL5HBSCP1K7Y010199T7746E",
  "L5HBSCPHKK4139g0100A9T7746ELHKK4PJ5HBSCP33GCAp03256465HBSCPY6X0771868102746BSCPYE8Y6X0",
  "775H074000746BSCPYE8Y6X0775H074002746BSCPYE8Y6X0775H074006546Y6X077BSCP1A5G100746BSCPZ",
  "JHYE8Y6X0771A7C101846BSCPZJHYE8Y6X077ZPA08C001846BSCPZJHYE8Y6X077ZPA148C10A546aDACPY6X",
  "077054002546aDACPY68Y6X01454115C46aDACPc3Hc58bG7bF7c13bD4bE9bVCbUG0Cw4002B46aDACPc3Hc5",
  "8bG7bF7c13bD4bE9bVC0Bw4001646aDACPc3Hc58bG7064001346CPBS1932103146010003946CPeFAeHHdS7",
  "dR7eD3eB0eA909X2002846CPeFAeHHdS7dR7eD3eB008X2005040B5091YF230462210XU20A1YA22C0KQ6I6F",
  "6F5l///////////V56B60686F606Y26X16XV6B6F6B6YE6B6A6A6aYWccasXmmYbsbgemqecWeYeWWuufaiZXW",
  "ahigqnXemXkeWWjXWWWYWWWWWWdYWcWWeeYWgaaWmWpYWuccXmiiZZWaL0eoWWWWWWWWWWWWYWWmWWWWWWWWWe",
  "XWWeWWWmWWW00eWWWWWWYWeeWWWYYXWmWYeWWWWWWXWWaWmmWWWaaYWWWXWmWabafWYWfbWqeWWmonWWeYWmWW",
  "YmWWaWmWaXWWeWYm00YWWWWWWWWoWWWWWWWWWWWWWeWWWWWWWWXaWWWWWWWdWWWaWWWWWWWWWWWWWWYWWYWWXW",
  "XWWWWXuWeZoWmdaXvWW00d/l/////xx/ll///xxz+/yfl//////z/tt++////ttx/h/z+//nrtj/x/jn+tl/++",
  "uyl/lv+d/uwp//p+//tz//l/w/V0001789AB0CD00"]
  { h with crossData := CrossOracleS15.cd_arm_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_reduce_purge", [i64], [i64]), 864),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_reduce_purge", [i64], [i64]), 864)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
