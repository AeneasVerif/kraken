module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS18
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 4 .w64), (.slot 5 .w64),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : armIsa.Hints := _decH #[
  "83001000203140506100160010024626e1000X4000XyiN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints :=
  let h := _decH #[
  "bN271416012808061005191A090B8C063606010D050E0F0D0401040G0H050H050H0541140D760H3E0I056G",
  "0G3G0D0E0J0H051B0D3H020D04300403040D040B0403040D102D0214010402061005041009091402141602",
  "14260B1G0613171A1H0E441B140B0414012B0404213404240424042A2I043904370209070601140D010508",
  "0A09140104020610050614040B160A361B000B04190707160216100216200B130H101A1I1E0G461B160B06",
  "16012B060621340424042404Q001400100000000000000000000000000000254KO9NA67E846LMC5K48054K",
  "NA67O9E85J4GNH5I5O784KO9NA67XQLXRME8XSC08c400154KE8XSCXQLXRM05600084KO9NA67XQLXRME8XSC",
  "1N8c4110B4KYEINA67O9XQLXRMY86E8Y4NXSC1JBXy6110B4KO9Y4NYEINA67XQLXRMY86E8XSC3EJHBXuS376",
  "EYEI4KO9NA67XQLXRMXSCY86E8Z1JZ7HY4NZE00Ely9001E4KYEIO9NA67XQLXRMXSCY86E8Z1JZ7HY4NZE00E",
  "lyA00544KE8XSCXQL14461020000003B4KXSCb17b3AaC9aB9aV3E8aA0aT6aSG0Bj2002A4KXSCb17b3AaC9a",
  "B9aV3E8aA0aT60Aj200154KXSCb17b3AaC905200274KcS7cR9cFIcCAcK9cP707ZO00244Kd48d69d5A164A1",
  "0234Kd48d6914321110000003B4Kd48ePAeRIe47e37eN0e14e29eLHeK30Bj2002A4Kd48ePAeRIe47e37eN0",
  "e14e29eLH0Aj200154Kd48ePAeRIe4705200C02001XI43413524634311135148110341141354YEA3253133",
  "363073640A252231263270246A832531333630744263270042522315222562234A2234PC65626K6564646Q",
  "6G6T6B666I626XO6B6F6B6XG62686Y16B6F6B6uufaiZXWahigqnqgaWhoWWeXWWaWyyxWWccYfZWueXYxYraj",
  "YnWWmYWWmeWWWkWXuWWddWkkyXWWWWWWkkWqeuL0XWWWWWWWWWWWWWYWeeWWWWWWWWWWWYWeWWWWWaWXWmWWWW",
  "WWeXXXWWWWWWWWW00XWWaWmmWWWaXWmWWWeWXaWmnWWWWWWWWWWeWXWaaWWWXWeaWWYenWWXWaeWYaWqeWWYWW",
  "WaemmmWgWWaXWY00eWWWWWWWWXaWWWmWWWXuWWWWWWWWkkWWWYWWWWWWWWWfWWWaWWWWWWWWWWmWacWWuWWZpW",
  "dcWWWWWWWWdcWaWW00X//////z/tt++////tz+/w//lyitW+zZ/////////lzz/tt///z/lt/uvkz//y/td/xn",
  "+ta//x///tkkkeWh//tylxV0007789AB0CD00"]
  { h with crossData := CrossOracleS18.cd_arm_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints :=
  let h := _decH #[
  "ZT301G1A1N16171I1H0B020B13030J3J3J33230E02053E23059O0B0O0J0F0P1Q0R1E111B0E0D0J0P0S0B6J",
  "2J0B0T0503050F010305110S0B4J0J0F0F0D03052U03050J3F0B03051J0103050R03030E030B0303031V0D",
  "1B020B14040E3E3E34240302053E2405400B040D23040D1D040214047300020D330D0D2430230B04L00000",
  "000ALHBA44DN709GJIH7F65X00A0000ALH709GBA44DNJIH7F65X013A0100ALH709GBA44DNJIH7F65X01EA0",
  "1065LH709GDN5X01950100ALHBA44DN709GJIH7F65X02V9A0200BLHBA44DNJIH7F6709G5X0XSV19B0106HX",
  "T9LHBA44DN709GXSVYFEY7QY8RYAEY0OJIH7F65X01FHdW0100IXT9LHBA44DN709GXSVYFEY7QY8RYAEY0OJI",
  "H7F65X0YJS3FT3IdW0347ELHBA44DNJIH7F6709G5X0XSVYFEY7QY8R0EeW0000IXT9LHBA44DNJIH7F6709G5",
  "X0XSVYFEY7QY8RYAEY0OZAS13IZmW0119BLHBA44DNJIH7F6709G5X0XSV0B00023DN5X0aL90300006aL9LH7",
  "09GDN5X014601006aL9LH709GDN5X013601062DN5X00200012DN5X013201002DN5X0234202032DN5X01320",
  "1002DN5X013201062DN5X0142010392305fV2250G2250X1R6J606D6H656F636D6268686D686B6868606564",
  "626F6J606D6C676067656F606A6ZiiWcWXgreWWWuWuWjmWjjjiWWWWWWWWYWdWZWWkWWWWWZkWWWnfWWxyXsW",
  "XrrrmWWrgL0XWWXYWaWWWWWemXWXaWXWWWWWWXYWWmWaWeWYWaWWWmmXWWWWnYaWeaWWmWaWWWWWWaWW00mWWn",
  "WYmWWWYaeWoWYWWqWWWWWqnWWeWYeamXaYeWaefWoeWaenYWaYWWeWYmWWWWYoWW00XaWWYWeWWXXWWeWeWamY",
  "aaaamWWWWWmWWWXmWWacWWWWWXcWaWWXWWeWWoWemmmoWWWW00X+Z/+y/ul///vtd+h/v/+Z////+Yy//l/vlo",
  "/ytvl/tla+fl/tczx/nx//d/ul////uh//V0001489AB00"]
  { h with crossData := CrossOracleS18.cd_arm_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints :=
  let h := _decH #[
  "bO391N1C0K1S01023404032F02032H0H0E2E05520J2H0H0G2G053T05140404200014020800010204100508",
  "2400040410051410040D140B140004041005110B040B240B160I411101310B040B040B040B161A010D1104",
  "0B0B140D14260604010604040B1006361B000B04160909100210130200130B1H0E131I181G0J401B100B00",
  "10012B00002134042404240424010401160506340B0909140214160204160B1600131A1I1H0E441B140B04",
  "14012B04044404240424041401P0014001000000000000000000000016475IBCCK9N7906800079N7947ES5",
  "IBCCK1T7Y010199N7947ES5IBCCKHTK4139g0100A9N7947ESHTK4PF5IBCCK33HEAp03256475IBCCKY6X079",
  "1868102747BCCKYE8Y6X0795I074000747BCCKYE8Y6X0795I074002747BCCKYE8Y6X0795I074006547Y6X0",
  "79BCCK1A5G100747BCCKZJIYE8Y6X0791A7C101847BCCKZJIYE8Y6X079ZPA08C001847BCCKZJIYE8Y6X079",
  "ZPA148C10A547aDACKY6X079054002547aDACKY68Y6X01454115C47aDACKc3Ic58bG9bF9c13bD4bE6bVEbU",
  "H0Cw4002B47aDACKc3Ic58bG9bF9c13bD4bE6bVE0Bw4001647aDACKc3Ic58bG9064001347CKBC163210314",
  "7010003947CKeFAeHIdS9dR9eD3eB0eA609X2002847CKeFAeHIdS9dR9eD3eB008X2005040B5091YF230462",
  "210XU20A1YA22C0KQ6I6F6F5l///////////V56B60686F606Y26X16XV6B6F6B6YE6B6A6A6aYWccasXmmYbs",
  "bgemqecWeYeWWuufaiZXWahigqnXemXkeWWjXWWWYWWWWWWdYWcWWeeYWgaaWmWpYWuccXmiiZZWaL0eoWWWWW",
  "WWWWWWWYWWmWWWWWWWWWeXWWeWWWmWWW00eWWWWWWYWeeWWWYYXWmWYeWWWWWWXWWaWmmWWWaaYWWWXWmWabaf",
  "WYWfbWqeWWmonWWeYWmWWYmWWaWmWaXWWeWYm00YWWWWWWWWoWWWWWWWWWWWWWeWWWWWWWWXaWWWWWWWdWWWaW",
  "WWWWWWWWWWWWWYWWYWWXWXWWWWXuWeZoWmdaXvWW00X//l/////xx/ll///xxz+/yfl//////z/tt++////ttx",
  "/h/z+//nrtj/x/jn+tl/++uyl/lv+d/uwp//p+//tz//l/w/V0001789AB0CD00"]
  { h with crossData := CrossOracleS19.cd_arm_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_reduce_purge", [i64], [i64]), 880),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_reduce_purge", [i64], [i64]), 880)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
