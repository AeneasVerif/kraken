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
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X15)))]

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
  "WmmWemqWWnWWWWWWWWWaqWW80XmXcYXqWYWYWWWWWWeWWZWWWWW00X+///l++//k+d/+z/+/old+//otd/F000",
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
  "dE2415071D1N1I1F041H0A0J021J0G0I0L024H1M0M072M1G071H0H072H14090M4H0H072G1L2M0G0I0L0202",
  "0302192F0403024H1M0M072M1G071H0H072H14090M4H0H072G1L2M0G0J0L030203020H0H072O5G0G072M1J",
  "0J0K2M0M0G0M0H07390P0262257H04043H04250H0H0H2G0G1H0H0H2G0G1H0H0H2G0G1H0H0H25050M0A073H",
  "0H0H2M0M05071H0H0H2H0H024M0H0504250H0M0M2G0O4H0M0M2G0O4H0M0M2G0O4H0M0M2G053J0A073H0M0M",
  "2G053J073D040H0H0239151F2F0F2F0F25050D0A0759090D073F0F072H3H0H0F0H09073G0H02092D050452",
  "052D0F043M070A0H29151F2F0F2F0F25050D0A0759090D07XA000000044DNBD8553040000453DNBD851J40",
  "1015PJ53BD85DN3GIF503029PJ53BD85DNX0FVIX2HUG1M901116PJ53BD85DNX0F29M602219PJ53BD85DNX0",
  "FXAMXBGVI1H9Y01119PJ53XO9BD85DNXSHX0FXPM1G9g01153DNBD8513301014BD85YE3DN3GJF403028BD85",
  "DNYOFYNJYQHYE3YMG1M801115DNYE3BD85YOF29M502218DNYE3BD85YOFZ2MZ3GYNJ1H8X01118DNYE3ZG9BD",
  "85ZKHYOFZHM1G8b01157BD85DNFIHF53491O701115FIHF53DN492KH502008BD85DNFIHF5349aCO2KH8a020",
  "0BBD85DNFIHF5349aEHaHGaDKaCO1MBXe0112353DNb7P1I301005b69b3K53b7PDN5HJIFD505016b69b3K53",
  "b7PDNbDD3JIF603018bBIbCFb3KbDD53b69b7PDN0800008b69bBIbCFb3KbDD53b7PDN1H801008b69bBIbCF",
  "b3KbDD53b7PDN1H801038b69bCFbBIb3KbDD53b7PDN15801008bBIbCFb3KbDD53b69b7PDN15801008bBIbC",
  "Fb3KbDD53b69b7PDN1M801048bCFbBIb3KbDD53b69b7PDN0800008b69bCFbBIb3KbDD53b7PDN25H802218b",
  "CFbBIb3KbDD53b69b7PDN1J801008bCFbBIb3KbDD53b69b7PDN1J80105353DNgCI1D30100453DNgCIb7P1D",
  "401033FI53DN0300005BD85DN53FI19501007BD85DN53hC9FIhFF1H7Y0112353DNFI0300003FI53DN1M301",
  "005FI53DNhUMi1G19501006FI53hUMi1Gi2HDN39DF60305353DNFI1D30101453DNFIiSH1D40100Y2P61686",
  "A6X46B6J6A6X46XC666A6F6A666263646364636463616B6361666C60666263686368636863656B63656463",
  "6761666464616C616N6C6E6B676261666464616C616dmWcccgmWcWucWuZWWiucWZuWZZZbeWWXuuuWkcbuut",
  "ZYyiaWcWuWZZWWieunnZXWcWYrgoYWmWiZWuuWWWWuiZWiYWubWWiWWWWuiZWiYWubWWWYbg40eWXeWWWWXYWe",
  "XWWXWYWWYWaWWqWWWWWmmmWWWqWWWWWWWWWWWeWeWaWWYmWWWWWWWYWbWWWWeWYWWWeWYXXWWaXWWXWmYWaeWW",
  "emWaXWWXWmYWamWWWW00aWWqWWWWWnWaWmaWmXWWXWYWWgWWWWWeeeWWWgWWWWWWWWWWWaWaWYWWXeWWWWWWWX",
  "WYmWWWaaXWWWaWXWmnWYWmWWmeXWYaWaafWYWmWWmeXWYeYemWH0YmWWWWYmWYYeYYeXWYqeYWXeWWWWXeYWWu",
  "geWcYmugZXeibaWYYgWXfWWbWgWqXfWYWWWWYWWWYrXWeeWWWWeaXWaWWeXWWaWWWWeaXWaWWeXWWWWWW00lp/",
  "+Z////+y/t+/t+/y//z/v//X/////ldd///X///////////p/t/v//yd///////y/ul///tty///t/z+ki/x+/",
  "p+/dz/vt/tti/x+/p+/dz/xdxkbg50000000"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_sort_bump_queue }
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : armIsa.Hints :=
  let h := _decH #[
  "b139021C1B1Q1R1S15111618090902090302030T09020909090E1902030929032302041E140H1J040J2203",
  "0A49090907291212090909072502150E070329090903050L1M1F0A0F030L09090M0D0A590909072502150E",
  "0705290903070D0A0G07030A090409090209030309041923030704190409090203090405090301190E0233",
  "03070B0729120B070B07191A0A020303070A29120A0A3303070B0729120B070B07M00000001440KUO6AC04",
  "0001AEQO6GRQ840ACM1CBISKU0A0000A40KUO6ACEQGRQ8M1CBIS0A0002AEQO6GRQ840ACM1CBISKU0A0000B",
  "EQO6GRQ840ACM1CBISKUX2T0B0006740Q8M1O6ACKUXRH070000DEQO6GRQ840XRHXVJACM1CBISKU2Y01V23G",
  "D0202FEQO6GRQ840XRHXVJACM1CBISKUY6GY532Y01V19F0111EEQO6GRQ840XRHXVJACM1CBISKUY6G2Y01V0",
  "E0000F40ACM1O6CBEQGRQ8XRHXVJY6GISKUYG92Y01V0FeW0009G40ACM1O6CBZJMEQGRQ8XRHXVJY6GZCFISK",
  "U2Y01V2D3GaW0221H40ACM1O6CBZJMEQGRQ8XRHXVJY6GZCFISKUZN32Y01V0HXaW0009440KUO6AC04000144",
  "0KUO6AC040000640Q8M1O6ACKU1960104440KUO6AC0400010000001140010000540bI1KUO6AC1B501075bI",
  "140KUO6AC0500015bI140KUO6AC1B5010702031L2318XE230102071d22281X92281P2281VO666462666863",
  "6XL6P63656664616X262686B6663666I66625126H6A656XI6A656YuWiWXiWWWWaWWhWXmYWWWWaWiWWWWWWW",
  "WXmWmuZmWWXeWZWXXmWmiXmXnWWWZcYWWWWWXgrgH0XWWWWWWaaaWWWWaWWWWWaYWmWWWXYYaaeWXaaYWWWeeY",
  "WWYeeaYaXWWaWWWWWWWWaWmaaWWW00YXaWoWegWgYYYWeamYeXeWWYXWgWYWWnXYYaWWoYXWXWaaXWWXaaYXYW",
  "mXYWWfXeWWmYWeYWWWW40eWaWWaWWWWWWWXWWmWWmWWWWaWWWWWWWWWmWWeXmWZWeWXWWWmWWaWmWWWWWXpWeW",
  "WWWWWWW00dvyt+h/lh/hxxx/do/vlzl+lxz/h/x/+zzvxp/+xxz/z/ptyl/zttxzx+/zxt/jzl/k/x/lx////N",
  "0002A3452069ABC00"]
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
