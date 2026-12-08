module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS02
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X15)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_rescale_scores_impl : armIsa.Hints := _decH #[
  "H201102430405060728070512191A49160740000000034B8160153010034B81602563020254BL8OC816016",
  "5010202001M20212D6S6iWWWeWu50mWWWWXWW00eWYWeWmWG0aWWWWWe00/d/x/j+h+V0000634520600"]
@[expose] def ext_kissat_rescale_scores_impl : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_rescale_scores : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_rescale_scores : List (SigEntry × Nat) :=
  [(("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_bump_variable : armIsa.Hints := _decH #[
  "YB26190A1123150A0903050D0E0A0D0A090F13090903031D02090909030D030D0A090503090D090A09030A",
  "0903090503050A0943020G0A1H1I0J2505130A0423021K021D0D3F0F0L2M0L524A5000000014665640B119",
  "42103240Y19020005640Y19YAI6656Y8H156G110940Y19YAI6656Y8HYPKYBJY5G159G11104047031EL6262",
  "636561616460606263616XC6ZmZkcZmYcXcgWeWWWWWWaYWWXj20XWWWmWWWWWWWWWYWWWWWWWWWWWWW00mWWe",
  "WmmWemqWWnWWWWWWWWWaqWW80XmXcYXqWYWYWWWWaWiWmZamWWW00X+///l++//k+d/+z/+/old+//otd/F000",
  "0334500"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_bump_score_increment : armIsa.Hints := _decH #[
  "2291A10000000102031010X00G000+V00001300"]
@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_reassign_queue_stamps : armIsa.Hints := _decH #[
  "G2F1M1H1507333505070D071323072303300000000349AH6F1330110449AH6F8M335D403102C696pXeWYuY",
  "L0eWnWWW00aWemWe00XWWWWWW00d/t/Y//lV0000000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : armIsa.Hints :=
  let h := _decH #[
  "XS35030L1D0E1D1F1J1I1H0H021H0E2H0H071H0H072H0H3H0H3H1M0H0L2M1M0L2H1H0H0L450A05150H0G0M",
  "1D07353D0D070F0715150725052I050E2303800000002849IJ83KI53GF75ED08G004A49IJ83KI53GF75EDX",
  "HHXJM0AuG001849IJ83KI53GF75ED08G001449IJ83KI040001449IJ83KI040001649IJ83KIYEMYCH156011",
  "0749IJ83KIYEMYCHYDG35DF703106I6YJ626B696J6aqYfmmWYuYWmfcWmiYcWsfncWmuebgn10XWWaWnWWWWY",
  "WWWWWWWWWWWWeWYYWWW00mWYWemWeWXWWmWXWWmWWWWaaXXWWa80YWmWWWWWWWWYWWaWYWWWmYWWWWaWW00d/+",
  "//x/Y//l/z/+//z/+/////mtzz//nF0000000"]
  { h with crossData := CrossOracleS02.cd_arm_kissat_move_to_front }
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : armIsa.Hints := _decH #[
  "Q5I0K0L4M1G0G072J1I071M0M072M140H0J4M0M072G1L2G0I0K0L600000000449658F533IKD40301849655",
  "3EDDKGM8FCI1J8011154965538FED2HJ5022184965538FEDOJPIDK1M8X01118X6H4965538FXAMEDX7J1G8b",
  "011041656A6X46XmucWuaXmg00YWWYXWaW00YWaXWWXWmYW40meYWeWWmY00Zv/tz/dz+lx/J0000000"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : armIsa.Hints :=
  let h := _decH #[
  "c32415071D1F1H1K041M0A0I021I0J0K0L024M1G0G072G1J071M0M072M14090G4M0M072J1L2G0J0K0L0202",
  "0302192H0403024M1G0G072G1J071M0M072M14090G4M0M072J1L2G0J0I0L030203020M0M072N5J0J072G1I",
  "0I0O2G0G0J0G0M073D02622975040435043505052M0M09071505052505024M0509040905052M0G650M0M2G",
  "0I39073J040505021G29151M2M0M2M0M25050D0A0759090D073M0M072G3G0G0M0G09073I0G02092D050452",
  "052D0M043J070A0G29151M2M0M2M0M25050D0A0759090D07X8000000044DFBD8553040000453DFBD851I40",
  "1015PI53BD85DF3JKH503029PI53BD85DFX0HVKX2MUJ1G901116PI53BD85DFX0H29G602219PI53BD85DFX0",
  "HXAGXBJVK1M9Y01119PI53XO9BD85DFXSMX0HXPG1J9g01153DFBD8513301014BD85YE3DF3JIH403028BD85",
  "DFYOHYNIYQMYE3YMJ1G801115DFYE3BD85YOH29G502218DFYE3BD85YOHZ2GZ3JYNI1M8X01118DFYE3ZG9BD",
  "85ZKMYOHZHG1J8b01157BD85DFFHHK49531N701115FHHK53DF492OM502008BD85DFFHHK4953aCN2OM8a020",
  "0BBD85DFFHHK4953aEMaHJaDOaCN1GBXe0112253DF1H201004b6D53b3ODF559HKJ405015b6D53b3ODFbCJ3",
  "9HK503017bAHbBK53b3ObCJb6DDF0700007b6DbAHbBK53b3ObCJDF15701007b6DbAHbBK53b3ObCJDF15701",
  "037bBKb6DbCJbAH53b3ODF19701007bAHbBK53b3ObCJb6DDF19701027bBKbAH53b3ObCJb6DDF0700007bBK",
  "b6DbCJbAH53b3ODF295702217bBKbAH53b3ObCJb6DDF1970103353DFdVH1D30100453DFdVHe0G1D401033F",
  "H53DF0300005BD85DF53FH19501007BD85DF53f09FHf3M1G7Y0112353DFFH0300003FH53DF1J301005FH53",
  "DFfIJfLI19501006FH53fIJfLIfMGDF39DM60305353DFFH1D30101453DFFHgGG1D40100XGP61686A6X46B6",
  "J6A6X46XC6G6F6A696361666C6066636A63656463656261666464616C616N6C6E6B676261666464616C616",
  "lWWiiirWWiXmiXmcWWvmiWdmWcccgmWWXuuvuuWZWiWXnmZWXgrfXWmWiZWuuWWWWuiZWiYWubWWiWWWWuiZWi",
  "YWubWWWYbg40mWYmWWWWYaWmYWWYWaWWaWeWXeWWWWWmmmWWWWWaWaWYWWXWYmWWWaWYWWWeWYXXWWaXWWXWmY",
  "WaeWWemWaXWWXWmYWamWWWW00eWXeWWWWXYWeXWeXWYWWYWaWWqWWWWWeeeWWWWWYWYWXWWWmXeWWWYYXWWWaW",
  "XWmnWYWmWWmeXWYaWaafWYWmWWmeXWYeYemWH0bWWWWWbWWaamaamYWbemaWYmWWWWYmYWWukeukWXXdWWymXW",
  "WWWXXWWYrnWeeWWWWeaXWaWWeXWWaWWWWeaXWaWWeXWWWWWW00/d/yd////zv/lz/lz/v//x/p/+Z/////ldd/",
  "////v/x/y//+lyd///xxy///t/z+ki/x+/p+/dz/vt/tti/x+/p+/dz/xdxkbg50000000"]
  { h with crossData := CrossOracleS02.cd_arm_kissat_sort_bump_queue }
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : armIsa.Hints :=
  let h := _decH #[
  "b139021C1B1P1Q1R15111618090902090302030S09020909090E1902030929032302041E140H1J040J2203",
  "0A49090907291212090909072502150E070329090903050L1M1F0A0F030L09090M0D0A590909072502150E",
  "0705290903070D0A0G07030A090409090209030309041923030704190409090203090405090301190E0233",
  "03070B0729120B070B07191A0A020303070A29120A0A3303070B0729120B070B07M00000001440KTO6AC04",
  "0001AEPO6GQQ840ACM1CBIRKT0A0000A40KTO6ACEPGQQ8M1CBIR0A0002AEPO6GQQ840ACM1CBIRKT0A0000B",
  "EPO6GQQ840ACM1CBIRKTX2S0B0006740Q8M1O6ACKTXRH070000DEPO6GQQ840XRHXVJACM1CBIRKT2Y01U23G",
  "D0202FEPO6GQQ840XRHXVJACM1CBIRKTY6GY532Y01U19F0111EEPO6GQQ840XRHXVJACM1CBIRKTY6G2Y01U0",
  "E0000F40ACM1O6CBEPGQQ8XRHXVJY6GIRKTYG92Y01U0FeW0009G40ACM1O6CBZJMEPGQQ8XRHXVJY6GZCFIRK",
  "T2Y01U2D3GaW0221H40ACM1O6CBZJMEPGQQ8XRHXVJY6GZCFIRKTZN32Y01U0HXaW0009440KTO6AC04000144",
  "0KTO6AC040000640Q8M1O6ACKT1960104440KTO6AC0400010000001140010000540bI1KTO6AC1B501075bI",
  "140KTO6AC0500015bI140KTO6AC1B5010702031L2318XE230102071d22281X92281P2281VO666462666863",
  "6XL6P63656664616X262686B6663666I66625126H6A656XI6A656YuWiWXiWWWWaWWhWXmYWWWWaWiWWWWWWW",
  "WXmWmuZmWWXeWZWXXmWmiXmXnWWWZcYWWWWWXgrgH0XWWWWWWaaaWWWWaWWWWWaYWmWWWXYYaaeWXaaYWWWeeY",
  "WWYeeaYaXWWaWWWWWWWWaWmaaWWW00YXaWoWegWgYYYWeamYeXeWWYXWgWYWWnXYYaWWoYXWXWaaXWWXaaYXYW",
  "mXYWWfXeWWmYWeYWWWW40YeWaWXaWWWWWWWfWWmWWmWWWWaWWWWWWWWWmWWeXmWZWeWXWWWmemaWmWWWWWXpWe",
  "WWWWWWWW00dvyt+h/lh/hxxx/do/vlzl+lxz/h/x/+zzvxp/+xxz/z/ptyl/zttxzx+/zxt/jzl/k/x/lx////",
  "N0002A3452069ABC00"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_bump_analyzed }
@[expose] def ext_kissat_bump_analyzed : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("kissat_bump_variable", [i64, i32], []), 176),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_rescale_scores_impl", [i64], []), 144),
   (("kissat_sort_bump_queue", [i64, i64], []), 0),
   (("kissat_move_to_front", [i64, i32], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_rescale_scores_impl,
    hint_kissat_rescale_scores, hint_kissat_bump_variable, hint_kissat_bump_score_increment,
    hint_kissat_reassign_queue_stamps, hint_kissat_move_to_front, hint_kissat_bump_queue_sift,
    hint_kissat_sort_bump_queue, hint_kissat_bump_analyzed]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump
