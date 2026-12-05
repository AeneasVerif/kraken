module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS15
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X4))]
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
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.slot 2 .w64), (.slot 4 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 3 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : armIsa.Hints :=
  let h := _decH #[
  "fT201102031111040504061718193A210211021B1C1D1E1F21032101041G0H3I0I040H1J0J025103010106",
  "2G02040H1G03040H0G0H0K040H21010K040H000G0J010201010H110L31010H14010M212403030104010604",
  "062G021G030G2101310211030121010K31730J2G04040611022303010H2N3431031201040J0H3I0M0I040H",
  "1O0O5402010H030404062P02010H1J03010H0J0H0K010H24040K010H010301010624021403040H0K21010K",
  "530K200G0J010201010H110L34040H11040M162Q100G0J010234040H11040M723G210R03040H0S0S010L01",
  "0J0L011J020J000B0T090C0I41120102010103220101310121012101040H040H040H040H01031103110314",
  "0214020414021G1J03040J03040G0J0J030J0G040G0L04000L0J04030J040G100H0B0C01020J0401110111",
  "01100G0J010201010H110L34040H11040MX1001U00106B4UK7X9DG560XDFX5BM8XBEO9X7C2K4B8203D4UK7",
  "X9DG560XDFX5BM8XBEO9X7CXTIY3J2K4DYW822A4Z60Z8JZ7G4U14401014Z60Z8JZ7G4U0400025Z60Z8JZ7G",
  "4UZH4050006D4UK7X9DG560XDFX5BM8XBEO9X7Ca44a741KDYW810454UK7X9DG5602NV5820014U01000054U",
  "K7X9DG5601N58100B4UK7X9DG560X5BX7CXDFM8XBEO95KNT1SB85G1F4UK7X9DG560bATX5BX7Cb8KXDFM8XB",
  "EO9b9NbCS2QGFmW8220F4UK7X9DG560bATX5BX7Cb8KXDFM8XBEO9b9NbCS11FmW8104F4UK7X9DG560bATbPQ",
  "X5BX7Cb8KXDFM8bQGXBEO93NSVFaW8323Ec2N4UK7X9DG560bPQc3SXDFX5BM8XBEO9X7C3K4VEaG300E4Uc2N",
  "bPQc3SK7X9DG560X5BX7CXDFM8XBEO92KVEY8204Jc2Nc4V4UK7X9DG560bATbPQc3SXDFX5BM8XBEO9X7CcKI",
  "bQGcRO2K1JcWn022K4eT0eVJeUG4U11401014eT0eVJeUG4U0400025eT0eVJeUG4Uf8105000344UfMQK7X9D",
  "0400007fO0fQJfPGfMQ4UK7X9D11701018fO0fQJfPGfMQ4UK7X9DfT108000214U01000044UfMQK7X9D1440",
  "107D4UfMQK7X9DgF4gIGh8Th99gRSgQSh7Bh60h5J0Dn0002C4UfMQK7X9DgF4gIGh8Th99gRSgQSh7Bh600Cn",
  "000514U01000114U01000324UiO10200024kG0kIJkHG4U11401014kG0kIJkHG4U0400025kG0kIJkHG4UkR1",
  "05000BkC230002200O23009220002200Y66300311322022009222232211YU230012200XLXP6963606J6868",
  "606861606X46XC6J616E6R6C6A6360676F686860686160696L6561696X86B6L6S6X86A696A616464646Q6G",
  "606151X3646X46XWuWmWWemmWWWmWWWWqeXYaeWWWWWiiYucWWYxWWeWWWculyWYXmWfmWaZWYWWWWWWWuWacW",
  "WWWiWWWeWuWWkaWyWnuiWWXWuXeWcWmucWmuWWxWWaZWYWWWWcWWWaWiWyXWyeurgqevwqXe50YWeWmaWWWWWW",
  "WWWWWWWWWWWWWXXWWWWWWWWWWWWWWYaXWWWWWaWmWWWeeXWYWmWWWWWWWXXWWWYWWmWmXWWWmWWWWWWWXYWWWW",
  "WWWWWWWWWWWWWWWeXWYWmWXWWeWeWmWWWWWWWWWWWWWWWWW00XWaWeYXWWWWWWWWWWWWXWaenXWmmmmWWWWWeY",
  "aWWXXYWomWmWYWeXWWaaWmXWeaWWaWWWmmmnWXWWemfWoYafWXYXXaWWneaeXWWWWYYWWYYYegWWaWmXWeaWmW",
  "aeamfXYWeeXWYWWXYYWXWYG0eWWWWWWWWWWWWWaWWWWWWWWWWWWaWWWWWWWfWWWWWWWeWWWWWmWWmWWXWWWWWW",
  "WWWeWWYWWWWaWWWWWeWWciuiWWyaWWWYeWWWYWWeYWWeWWWWWWXWWWWWWYWWWWWaWiZciWWWWWWWeWWW00Z/yl",
  "t/lxz/////mZuamipz/tkzz+kkkl////llxt//zzx+e/+//u/lz//tn+/z/lt//t//++++y/y//c/b+hxpb/yx",
  "yjt/+zltlz////xx//xxulZ//n+/z/lt+l/plo/bzx/lWylx//zxx/z/wV000383456789A00"]
  { h with crossData := CrossOracleS15.cd_arm_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 80)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : armIsa.Hints := _decH #[
  "XV34021J1B0M0B1C101O18024G0G0H040H1503040H2I040H2B0L024G0G0G0H040H2I02040H1I03040H0H04",
  "0H25040H22000G0J010201010H110L34040H11040M90000000174U51I0GCAJM8KO1I701008AJ4UEBI0GC51",
  "M8KO2I48020624U51152010184U51XDBI0GCAJM8KO2548020A00000014YG0YIJYHG4U11401014YG0YIJYHG",
  "4U0400025YG0YIJYHG4UYR1050002ZI230002200BS6868606K69686668606XA6miWeWWWmZWWWeWuWcWaWuW",
  "eWiYrYH0XWaWeYWWaYWYWmXWXWWXWmWmXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeW",
  "YWWWeWWWaWWW00Z+dx/tz+/xy/ytb+h+h/s/d/b+h/l/lN0001000"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176)]

@[expose] def hint_kissat_analyze_reason_side_literals : armIsa.Hints :=
  let h := _decH #[
  "bI2U021Q140M041S1T19171X01E0241010H0U0H1G030U0H2F0U0H240L024101010H0U0H2G020U0H1G030U0",
  "H0H0U0H2F0U0H230U0U020U0102010U0U020U0U0U031U02013U31020M131M0J0I0M0I22010L4U0U0U0H2U1",
  "2120U0U0U0H240214030H012U0U0U0104063G0L0G010601011000140L3U0U0U0H010H2B02010H1B03010H0",
  "H010H042U0U010H0C0H010L0U0M0U0U020U01010U0M112U0U0H0M1U0M0U0U02010U0M040U010U020U0U0H1",
  "U0L31010H1U010MN0000000184DHTFS9QL7J9NX0PE1F8010099Q4DD4HTFSL7J9NX0PE2FU902068FS9QHT4D",
  "NX0J9L7PE1F8010194DXG4HTFS9QL7J9NX0PE2FU9020B4FS9QHT4D0400009NX09QJ9YGF4DHTFSL7PE09000",
  "09FS9QHT4DNX0J9YGFL7PE0900029NX09QJ9YGF4DHTFSL7PE0900009NX09QJ9YGF4DHTFSL7PE09000664DY",
  "GFFS9QHTZJJ060000BNX09QJ9YGF4DZJJZMIHTFSL7PE21CB0202DNX09QJ9YGF4DZJJZMIZTCHTFSZS1L7PE1",
  "UD0111CNX09QJ9YGF4DZJJZMIHTFSL7PEZTC0C0000DNX09QJ9YGF4DZJJZMIZTCHTFSL7PEa7U0DaW0009ENX",
  "09QJ9YGF4DZJJZMIZTCb3GHTFSL7bC0PE11Ee011D4FS9QHT4D0400014FS9QHT4D04000054DYGFFS9QHT1U5",
  "01044FS9QHT4D0400014FS9QHT4D1U401014FS9QHT4D0400025FS9QHT4DdOU05000302030b12300020B0X6",
  "X06868606K696866686068666462666Y16P636C6462606D6968666A61646B6663666I66625126T6miWmWWW",
  "WWaWiWWWWWWWXmWWYWcWXuXWWdWWiWacWYXmcWcWWWWzumWWWWWeXmWWaWiWZWYWiWaWcXgrYH0XWaWmaaWWaY",
  "WmWWWXYYaaWWmaWeWeWYWXXWeWWfXWmemaWWmWWWWWWWXWaXWXWXWeWmWmWWmeWeWmWWWWW00mYWeYYWWYXWgW",
  "YWWnXYYWWfYeamamXWWmmaWWammeaeYWaeWYegWWaWmYWnWmWoamfWfWYeaWamfWaWWW40aWWWWmWWWWaWWWWW",
  "WWWmWWWWYWWuZWiZWWaWWYWWWmYWWWWWWiuYWWWWWWWmWWWWaWXWWWaWWWYWWWW00X+dx/lxx+lxz/h/x/+zzv",
  "v//bvlo/o/z/+k/n//s+/ltlx/tk/xlh/xt+/x+z+l+ho/b/b/xlp/o/b/t//lN000193456789AC00"]
  { h with crossData := CrossOracleS15.cd_arm_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_analyze_core : armIsa.Hints :=
  let h := _decH #[
  "ZS2U111S0S340G6J021Q1303030U0313030314030U031U0311021102011102141G03010G0301040G0G030G",
  "0401040L010J0L0G01030G01041J0H000B0U020G010U0U031U031U0203101G0J0U020U0U0H110L34040H11",
  "040M0U030U0U0U020U010M0U02010U0M010103010U010U020U03030U010M010L3U1U0H1U030U0UE001U001",
  "0074D6X18X2FX3BSGX4NX51Q7010824DX5Q02000434DX5QXBU03000224DX5Q0200011YUQ0100022YUQ4D02",
  "00015Z60Z9JZ8GYUQ4D11501015Z60Z9JZ8GYUQ4D0500026Z60Z9JZ8GYUQ4DZI10600028QQ4D6X18X2FX3B",
  "SGX4NX508000184D6X18X2QQFX3BSGX4NX50800018QQ4DFX3BS6X18X2GX4NX50800018QQ4D6X18X2FX3BSG",
  "X4NX508000C02030JA33D30231134B320L2040YG2040XU22B1522B0822B35220322200O22B402212422B2E",
  "6636066646X76G606151YN6C6O6I6V6myWWWWWWWWWWWWecWaWWqWaWWWWWaWWWWbYWenWWWWWWdyyL0aWaWWW",
  "WYWmWWWWWWWmYWaWWWWWWWWWWWWWWWWWWWWWWXWWWWWWW00YWYWWWnXeeWWWmaXWeXWYWmeWammaWWWWWWWWWe",
  "XYaeerarWmWW00ieWWWWeWWWWWWWYWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00/x/x//+jyllzdk/tz/Zz/x+/",
  "l/s+/t/yW+XaZa/lzxtlkXsX+///V0005334500"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 272),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 480),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 480),
   (("kissat_analyze_reason_side_literals", [i64], []), 112),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_learn_clause", [i64, i64], [i64]), 1072),
   (("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 192),
   (("kissat_analyze_failed_literal", [i64], [i64]), 272)]

@[expose] def hint_kissat_analyze : armIsa.Hints := _decH #[
  "821031103310321011001U00101A23001M6naeWH080XWY4000d/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 272),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 480),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 480),
   (("kissat_learn_clause", [i64, i64], [i64]), 1072),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_decision_rate_update", [i64], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
