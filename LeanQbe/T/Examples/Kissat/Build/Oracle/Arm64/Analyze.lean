module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.slot 3 .w64), (.slot 1 .w64), (.slot 0 .w64),
  (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : armIsa.Hints :=
  let h := _decH #[
  "fV201102031111040504061718193A210211021B1C1D1E1F21032101041G0H3I0I040H1J0J025103010106",
  "2G02040H1G03040H0G0H0K040H21010K040H000G0J010201010H110L31010H14010M212403030104010604",
  "062G021G030G2101310211030121010K31730J2G04040611022303010H2N3431031201040J0H3I0M0I040H",
  "1O0O5402010H030404062P02010H1J03010H0J0H0K010H24040K010H010301010624021403040H0K21010K",
  "530K200G0J010201010H110L34040H11040M162Q100G0J010234040H11040M723G240R03010H04040J0L0J",
  "000L0J1002080B0C0I0O00054J120J020J0J03220J0J4J0J0J0J2J042404010H010H010H010H0103110311",
  "03140214020414021G1J03040J03040G0J0J030J0G040G0L04000L0J04030J040G100H0B0C01020J040111",
  "011101100G0J010201010H110L34040H11040MX1001S00106B4SK7X9DG560XDFX5BM8XBEO9X7C2K4B8203D",
  "4SK7X9DG560XDFX5BM8XBEO9X7CXTIY3J2K4DYW822A4Z60Z8JZ7G4S14401014Z60Z8JZ7G4S0400025Z60Z8",
  "JZ7G4SZH4050006D4SK7X9DG560XDFX5BM8XBEO9X7Ca44a741KDYW810454SK7X9DG5602NT5820014S01000",
  "054SK7X9DG5601N58100B4SK7X9DG560X5BX7CXDFM8XBEO95KNU1VB85G1F4SK7X9DG560bAUX5BX7Cb8KXDF",
  "M8XBEO9b9NbCV2QGFmW8220F4SK7X9DG560bAUX5BX7Cb8KXDFM8XBEO9b9NbCV11FmW8104F4SK7X9DG560bA",
  "UbPQX5BX7Cb8KXDFM8bQGXBEO93NVTFaW8323Ec2N4SK7X9DG560bPQc3VXDFX5BM8XBEO9X7C3K4TEaG300E4",
  "Sc2NbPQc3VK7X9DG560X5BX7CXDFM8XBEO92KTEY8204Jc2Nc4T4SK7X9DG560bAUbPQc3VXDFX5BM8XBEO9X7",
  "CcKIbQGcRO2K1JcWn022K4eT0eVJeUG4S11401014eT0eVJeUG4S0400025eT0eVJeUG4Sf8105000344SfMQK",
  "7X9D0400007fO0fQJfPGfMQ4SK7X9D11701018fO0fQJfPGfMQ4SK7X9DfT108000214S01000044SfMQK7X9D",
  "1140107D4SfMQK7X9DgF1gIGh8Ih9OgR4hA0h7Ch6Bh580DX0002C4SfMQK7X9DgF1gIGh8Ih9OgR4hA0h7Ch6",
  "B0CX000514S01000114S01000324SiR10200024kJ0kLJkKG4S11401014kJ0kLJkKG4S0400025kJ0kLJkKG4",
  "SkU1050007kC230002200O23009220002200bN2300122002nG6YN51ecWaWWYaaWWWaWWWWbYWenYWWWWWZZW",
  "gucWWYxWWeWWWculyWYXmWfmWaZWYWWWWWWWuWacWWWWiWWWeWuWWkaWyWnuiWWXWuXeWcWmucWmuWWxWWaZWY",
  "WWWWcWWWaWiWyXWyeurgqevwqXe50mYWaXWWWWWWWWWWWWWWWWWWWWeeeeWWWWWWmaeWWWWWXWWWWWaWmWWWee",
  "XWYWmWWWWWWWXXWWWYWWmWmXWWWmWWWWWWWXYWWWWWWWWWWWWWWWWWWWeXWYWmWXWWeWeWmWWWWWWWWWWWWWWW",
  "WW00eXWYWmeWWWWWWWWWWWWeXYaeeaaaaWWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWWmmmnWXWWemfWo",
  "YafWXYXXaWWneaeXWWWWYYWWYYYegWWaWmXWeaWmWaeamfXYWeeXWYWWXYYWXWYG0YWWWWWWWWWWWWWXWWWWWW",
  "WWWWWWXWWWWWWWWfWWWWeWWeWWWWWmWWmWWXWWWWWWWWWeWWYWWWWaWWWWWeWWciuiWWyaWWWYeWWWYWWeYWWe",
  "WWWWWWXWWWWWWYWWWWWaWiZciWWWWWWWeWWW00//Zz/x+/l////yW+XaZa/lzxtllpppp/////llxt//zzx+e/",
  "+//u/lz//tn+/z/lt//t//++++y/y//c/b+hxpb/yxyjt/+zltlz////xx//xxulZ//n+/z/lt+l/plo/bzx/l",
  "Wylx//zxx/z/wV0001812345678"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_update_smooth", [i64, i64], []), 80)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : armIsa.Hints := _decH #[
  "XV34021J1B0M0B1C101O18024G0G0H040H1503040H2I040H2B0L024G0G0G0H040H2I02040H1I03040H0H04",
  "0H25040H22000G0J010201010H110L34040H11040M90000000174S51I0GCAJM8KO1I701008AJ4SEBI0GC51",
  "M8KO2I48020624S51152010184S51XDBI0GCAJM8KO2548020A00000014YG0YIJYHG4S11401014YG0YIJYHG",
  "4S0400025YG0YIJYHG4SYR1050002ZI2300022000miWeWWWmZWWWeWuWcWaWuWeWiYrYH0XWaWeYWWaYWYWmX",
  "WXWWXWmWmXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeWYWWWeWWWaWWW00Z+dx/tz+/",
  "xy/ytb+h+h/s/d/b+h/l/lN00010"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176)]

@[expose] def hint_kissat_analyze_reason_side_literals : armIsa.Hints :=
  let h := _decH #[
  "bI2S021Q140M041V1U19171X01E0241010H0S0H1G030S0H2F0S0H240L024101010H0S0H2G020S0H1G030S0",
  "H0H0S0H2F0S0H230S0S020S0102010S0S020S0S0S031S02013S31020M131M0J0I0M0I22010L4S0S0S0H2S1",
  "2120S0S0S0H240214030H012S0S0S0104063G0L0G010601011000140L3S0S0S0H010H2B02010H1B03010H0",
  "H010H042S0S010H0C0H010L0S0M0S0S020S01010S0M112S0S0H0M1S0M0S0S02010S0M040S010S020S0S0H1",
  "S0L31010H1S010MN0000000184DHUFV9QL7J9NX0PE1F8010099Q4DD4HUFVL7J9NX0PE2FS902068FV9QHU4D",
  "NX0J9L7PE1F8010194DXG4HUFV9QL7J9NX0PE2FS9020B4FV9QHU4D0400009NX09QJ9YGF4DHUFVL7PE09000",
  "09FV9QHU4DNX0J9YGFL7PE0900029NX09QJ9YGF4DHUFVL7PE0900009NX09QJ9YGF4DHUFVL7PE09000664DY",
  "GFFV9QHUZJJ060000BNX09QJ9YGF4DZJJZMIHUFVL7PE21CB0202DNX09QJ9YGF4DZJJZMIZTCHUFVZS1L7PE1",
  "SD0111CNX09QJ9YGF4DZJJZMIHUFVL7PEZTC0C0000DNX09QJ9YGF4DZJJZMIZTCHUFVL7PEa7S0DaW0009ENX",
  "09QJ9YGF4DZJJZMIZTCb3GHUFVL7bC0PE11Ee011D4FV9QHU4D0400014FV9QHU4D04000054DYGFFV9QHU1S5",
  "01044FV9QHU4D0400014FV9QHU4D1S401014FV9QHU4D0400025FV9QHU4DdOS05000302010b12300020901h",
  "M51miWmWWWWWaWiWWWWWWWXmWWYWcWXuXWWdWWiWacWYXmcWcWWWWzumWWWWWeXmWWaWiWZWYWiWaWcXgrYH0X",
  "WaWmaaWWaYWmWWWXYYaaWWmaWeWeWYWXXWeWWfXWmemaWWmWWWWWWWXWaXWXWXWeWmWmWWmeWeWmWWWWW00mYW",
  "eYYWWYXWgWYWWnXYYWWfYeamamXWWmmaWWammeaeYWaeWYegWWaWmYWnWmWoamfWfWYeaWamfWaWWW40aWWWWm",
  "WWWWaWWWWWWWWmWWWWYWWuZWiZWWaWWYWWWmYWWWWWWiuYWWWWWWWmWWWWaWXWWWaWWWYWWWW00X+dx/lxx+lx",
  "z/h/x/+zzvv//bvlo/o/z/+k/n//s+/ltlx/tk/xlh/xt+/x+z+l+ho/b/b/xlp/o/b/t//lN0001912345678", "A"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_analyze_core : armIsa.Hints := _decH #[
  "a82U1V1S170731046G021Q1303030S031303030S030S031S0311021102011102141G03010G0301040G0G03",
  "0G0401040L010J0L0G01030G01041J0H000B0S020G010S000L5G0G3G020J01040S0M1S031S031S0203101G",
  "0J0S020S0S0H110L34040H11040M0S030S0S0S020S010M0S02010S0M010103010S010S020S03030S010M01",
  "0L3S1S0H1S030S0SG001S0010084D8VAX1HX2D7IX3PX46U1Q8010834D6U8V03000444D6U8VXCS04000214D",
  "1Q1010044DYT06U8V314S4032224DZGQ0200011ZJQ0100022ZJQ4D0200015ZR0ZUJZTGZJQ4D11501015ZR0",
  "ZUJZTGZJQ4D0500026ZR0ZUJZTGZJQ4Da710600029SQ4D8VAX1HX2D7IX3PX46U0900019SQ4DIX3PX4HX2D7",
  "8VAX16U0900019SQ4DIX3PX4HX2D78VAX16U0900019SQ4D8VAX1HX2D7IX3PX46U09000902010L832B30C31",
  "9330ZS2020XU229152290822925220222200O22932YL51XE51ekWWWWWWWWWWWWaZWYWWgWYWWWWyuWWWWmWW",
  "WWqeXYaWWWWWW/poL0YWYWWWWXWeWWWWWWWeXWYWWWWWWWWaWWWWWWWWWWWWWWWWWWaWWWWWWW00XWXWWWemqa",
  "WWWeYWmaWmXWeaWYeeYYWWWmWWWWWWWWXWaenXYqoqYWWW00caWWWWaWWWWWWWXWWWWWWWWWWakeWWWWWWWaWW",
  "WWWWWWWWWWWWW00lz/z///c+dt+ptlx+/n+/z/lt/xllxvZ/+//mZuamipz/tkzzucudx///V0004512345"]
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 272),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 464),
   (("kissat_shrink_and_minimize_impl", [i64], []), 480),
   (("kissat_analyze_reason_side_literals", [i64], []), 112),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_learn_clause", [i64, i64], [i64]), 1072),
   (("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 192),
   (("kissat_analyze_failed_literal", [i64], [i64]), 256)]

@[expose] def hint_kissat_analyze : armIsa.Hints := _decH #[
  "4210311031001S00101A23000H000Y4000/xN00010"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 272),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 464),
   (("kissat_shrink_and_minimize_impl", [i64], []), 480),
   (("kissat_learn_clause", [i64, i64], [i64]), 1072),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_decision_rate_update", [i64], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
