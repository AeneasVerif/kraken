module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS02
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X12))]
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
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X13))), (.slot 5 .w64),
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
  "636561616460606263616XC6ZmZkcZmYcXcgWeWWWWWWaYWWXj20mWWWWWWWWWYWWWWWWWWWWWWW00mWWeWmmW",
  "emqWWnWWWWWWWWWaqWW80XmXcYXqWYWYWWWWaWiWmXamWWW00X+///l++//k+d/+z/+/old+//otd/F0000334",
  "500"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_bump_score_increment : armIsa.Hints := _decH #[
  "2291A1000000010203101000G000+V00001300"]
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
  { h with crossData := CrossOracleS01.cd_arm_kissat_move_to_front }
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : armIsa.Hints := _decH #[
  "Q5I0K0L4M1G0G072J1I071M0M072M140H0J4M0M072G1L2G0I0K0L600000000449658F533IKD40301849655",
  "3EDDKGM8FCI1J8011154965538FED2HJ5022184965538FEDOJPIDK1M8X01118X6H4965538FXAMEDX7J1G8b",
  "011041656A6X46XmucWuaXmg00YWWYXWaW00YWaXWWXWmYW40meYWeWWmY00Zv/tz/dz+lx/J0000000"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : armIsa.Hints :=
  let h := _decH #[
  "c92415071D1I1K1N041H0A0O021O0J0K0L4H1M0M072G1J071H0H072H14090G4H0H072M1L2M0J0K0L020302",
  "1923044F1H0H072G1J071F0F072F14090G4F0F072H1L2H0J0K0L0M020H0H072O5G0G072M1J0J0P2M0M0G0M",
  "0H073H02622975040435043505052D0D090715050525050239051D1F1J050D0F0J0M0404450J0M04090505",
  "2D0F650D0D2M0F39073O040505021F29151H2H0H2H0H25050D0A0759090D073H0H072M3M0M0H0M09073J0M",
  "02092D050452052D0H043G070A0M29151H2H0H2H0H25050D0A0759090D07XB000000044DIBD85530400004",
  "53BD85DI1O401015PO53BD85DI0500005PO53BD85DI3JKF503019PO53BD85DIVFUKX1HTJ1G901116PO53BD",
  "85DIVF29G602219PO53BD85DIVFX9GXAJUK1H9Y01119PO53XN9BD85DIXRHVFXOG1M9g01143DIBD851M3010",
  "14DIBD85YCM0400004BD85YCMDI3JK3403018BD85DIYK3YJKYMFYCMYIJ1G801115DIYCMBD85YK329G50221",
  "8DIYCMBD85YK3YUGYVJYJK1F8X01118DIYCMZC9BD85ZGFYK3ZDG1H8b01147BD85DIFKHN49531O701115FKH",
  "N53DI492PD502008BD85DIFKHN4953a6O2PH8a0200BBD85DIFKHN4953a8HaBGa7Pa6O1MBXe0112253DI1K2",
  "01004b0H53aTPDI559KNO405015b0H53aTPDIb6O39KN503017b4Kb5N53aTPb6Ob0HDI0700007b0Hb4Kb5N5",
  "3aTPb6ODI15701007b0Hb4Kb5N53aTPb6ODI15701037b5Nb0Hb6Ob4K53aTPDI19701007b4Kb5N53aTPb6Ob",
  "0HDI19701027b5Nb4K53aTPb6Ob0HDI0700007b5Nb0Hb6Ob4K53aTPDI2MJ702207b5Nb0Hb6Ob4K53aTPDI2",
  "MG702237b5Nb4K53aTPb6Ob0HDI1970103353DIeBK1D30100453DIeBKeCF1D401033FK53DI0300005BD85D",
  "I53FK19501007BD85DI53fC9FKfFH1M7Y0112353DIFK0300003FK53DI1G301005FK53DIfUGg1J19501006F",
  "K53fUGg1Jg2MDI39DH60305353DIFK1D30101453DIFKgSM1D40100XMP61656A6X4696F6A6X46X96G6F6A69",
  "6361666967606060646B6066636A63656463656261666464616C616N6C6E6B676261666464616C616ZuWZZ",
  "ZbeWZWiZWiXmWciZWXyWXnnoqWWWkcckcWWuWWXgeZWWiiWuWgrgeeaWZWuccWWWXmucWuaXmgWiWWWZXmiXme",
  "ZWqWWYbg40aWWqWWWWWnWaWmWWmXWWXWYWWgWWWWWaaaWWWWWXWWqWWWXWWmWWeWqWWWXWWmWWYWWmeWWWYWWY",
  "XWaWWWWeWWWaWWaYWeWWWWWW00YWWgWWWWWemYWeYWeWmWWmXWWbWWWWWYYYWWWWWWmWgWWWWmWeWWaWgWWWWm",
  "meWWXWWeaYWaXWWXWmYWaWaaaWeYWWYXWaWeYemWH0XeWWWWXeWXXaXXaWmXgaXWWqWWWWWqWmWcYocYmWeWWW",
  "WefeWbaWeWWWWeeWWrieYYWWWWmeYWeWWmYWaWWWXWmaWmWXWaWWWWW00dv//X/////klx/lx/l+l/+/y//m//",
  "///xvv/////+l/X///+//d//p/X///++/d//z//lpv/tz/dz+lx/t/ttp/lx+lxy/t/dxkbg50000000"]
  { h with crossData := CrossOracleS02.cd_arm_kissat_sort_bump_queue }
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : armIsa.Hints :=
  let h := _decH #[
  "aM3902111J1O1B1N1D15161C090902090302030309020909090E19020D09290D2302041E140M1K040K2203",
  "0A49090907291212090909072D021D0E0703290909030D0L1G1H0A0H030L09090G0F0A590909072D021D0E",
  "070D290903070F0A0I07030A090409090209030309041929090719040909020309040509030C190E023303",
  "0729120B07191A0A0203030729120A33030729120B07Q00000001440KQO6A1040001AEOO6GBQC40A1M5CJI",
  "NKQ0A0000A40KQO6A1EOGBQCM5CJIN0A0002AEOO6GBQC40A1M5CJINKQ0A0000BEOO6GBQC40A1M5CJINKQX2",
  "30B00067M5O6A140QCKQXRM070000DEOO6GBQC40XRMXVKA1M5CJINKQ2Y01R23ID0202FEOO6GBQC40XRMXVK",
  "A1M5CJINKQY6IY532Y01R19F0111EEOO6GBQC40XRMXVKA1M5CJINKQY6I2Y01R0E0000F40A1M5O6CJEOGBQC",
  "XRMXVKY6IINKQYG92Y01R0FeW0009G40A1M5O6CJZJGEOGBQCXRMXVKY6IZCHINKQ2Y01R2F3GaW0221H40A1M",
  "5O6CJZJGEOGBQCXRMXVKY6IZCHINKQZN32Y01R0HXaW0009440KQO6A1040001440KQO6A10400006M5O6A140",
  "QCKQ19601016M5O6A140QCKQ060002440KQO6A10400010000001140010000540KQO6A1bHC1B50101640KQO",
  "6A1bHCbMB060004540KQO6A1bHC050001540KQO6A1bHC1B50101540KQO6A1bHC050003640KQO6A1bHCcIB0",
  "6000D02031L23586832930A31B33C082922A02B12C3DA32930A31B33C3470A2922A02B12C3274NA32930A3",
  "1B33C36102071582922A02B12C3082922A02B12C3cL22A5X322A5J22A5RO6664626668636XL6P636566646",
  "16X262686B6663666G66625126R6XN6hWuWhWWWWeWbmiWmWWWWmiWWWWWWWWXmWmuZmWWXeWZWXXmWmiXmXnW",
  "WWZcYWWWWWXgrgH0YWWWXXWeeeWXWWWWWWWWWmaWWWWYYaaeWXaaYWWWeeYWWYeeaYaXWWaWWWWWWWWWWmWaWW",
  "W00XWmaWmmaaaaWmeYWgWWWmeYWYWWnXYYaWWoYXWXWaaXWWXaaYXYWmXYWWfXeWWmYWeYWWWW40fWeWfWWWWW",
  "WamaWWaWWWWaWWWWWWWWWmWWeXmWZWeWXWWWmemaWmWWWWWXYWeWWWWWWWW00Zy+/t++/tttt+llx/h/p+/lx/",
  "x/+zzvxp/+xxz/z/ptyl/zttxzx+/zxt/jzl/k/x/lx////N000753452000"]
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
