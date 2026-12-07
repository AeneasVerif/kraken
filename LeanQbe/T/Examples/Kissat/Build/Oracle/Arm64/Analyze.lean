module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X4))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.slot 3 .w64), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.slot 2 .w64), (.slot 4 .w64), (.slot 1 .w64),
  (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : armIsa.Hints :=
  let h := _decH #[
  "fQ201102031111040504061718193A210211021B1C1D1E1F21032101041G0H1I1J0J040H0I020103310106",
  "24021403040H0K21010K1G0H31030B0G00010201010H110L31010H14010M212403030104010604062G021G",
  "030G2101310211030121010K3G531G2104040614020323030N0H2O2J340312040J0P0H1Q1I0M0I0J0H0Q5J",
  "02040H030J0J062P02040H1P03040H0P0H0K040H2J0J0K040H040301010624021403040H0K21010K430K2B",
  "0G00010201010H110L34040H11040M162N1B0G00010234040H11040M723G210R03040H0909010L01000L01",
  "1002000B0C0E0J0J0I41120102010103220101310121012101040H040H040H040H01031103110314021402",
  "0414021G100304000304000G0G0B0C03040C0L040B0L00040300040G1B0H0C0J0102000401110111011B0G",
  "00010201010H110L34040H11040MX3001S001000000006B4SK7X9DG560XDFX5BM8XBEO9X7C2K4B8203D4SK",
  "7X9DG560XDFX5BM8XBEO9X7CY1IXTJ31KGDaW8353E4SK7X9DG560XDFX5BM8XBEO9X7CY1IXTJY7G1KEiW810",
  "54Z2BZ40Z3G4S14401014Z2BZ40Z3G4S0400025Z2BZ40Z3G4SZD4050006D4SK7X9DG560XDFX5BM8XBEO9X7",
  "Ca04a341KDYW810454SK7X9DG5602OL5020014S01000054SK7X9DG5601O50100B4SK7X9DG560X5BX7CXDFM",
  "8XBEO94KOGNB0401E4SK7X9DG560X5BX7Cb4KXDFM8XBEO9b5Ob7N2G1E0220E4SK7X9DG560X5BX7Cb4KXDFM",
  "8XBEO9b5Ob7N11E0105E4SK7X9DG560bLGX5BX7Cb4KXDFM8bM1XBEO92ONEYW0203E4SbUObLGbVNK7X9DG56",
  "0X5BX7CXDFM8XBEO92KLE0200E4SbUObLGbVNK7X9DG560X5BX7CXDFM8XBEO92KLE0204HbUO4SK7X9DG560b",
  "LGbVNcFIXDFX5BM8bM1cKQX7CXBEO92K4Hae022J4eLBeN0eMG4S11401014eLBeN0eMG4S0400025eLBeN0eM",
  "G4Sf0105000344SfENK7X9D0400007fGBfI0fHGfEN4SK7X9D11701018fGBfI0fHGfEN4SK7X9DfL10800021",
  "4S01000044SfENK7X9D1440107D4SfENK7X9Dg74gAGh0Eh1TgJ9gI9gVCgUBgT00Dn0002C4SfENK7X9Dg74g",
  "AGh0Eh1TgJ9gI9gVCgUB0Cn000514S01000114S01000324SiG10200024k8BkA0k9G4S11401014k8BkA0k9G",
  "4S0400025k8BkA0k9G4SkJ105000MfE1F18191B1I1415171XU230002200O23009220002200X22331X36300",
  "31232302200522233223232221YU230012200XIXP6563626R6561616XB6XB6J616F6T6C646562676F68686",
  "0686160696L6561676X86B6L6S6X86A696A616464646Q6G60606X4646X46XWuWmWWemmWWWmWWWWqeXYaeWW",
  "WWWiiYucWWYxWWeWWWculyWYXmWfmWaZWYWWWWWWZWWmuWWWXmWWXWZWWXuWgWeycWWWaZWYmWiXXmiXXmWXsW",
  "WmiWeWWWyWZWWmuWWWqeurgqevwqXe50YWeWmaWWWWWWWWWWWWWWWWWWWXXWWWWWWWWWWWWWWYaXWWWWWaWmWW",
  "WeeXWYWmWWWWWWWaaWWWeWYWYWaWWYWWWWWWWWnWWWWWWWWWWWWWWWWWWWXWaWeYWWWXWWWaaWWaWWWWWWWWWW",
  "WWW00XWaWeYXWWWWWWWWWWWWXWaenXWmmmmWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWYYYYaWaWXYXaY",
  "eenaWnWmoWWeqYnWXWWWWaaWWaaamqWWmYWaXWmYWmWYYYYXYeXWYWWXYYWXWYG0eWWWWWWWWWWWWWaWWWWWWW",
  "WWWWWaWWWWWWWfWWWWWWWeWWWWWmWWmWWXWWWWWWWWXWWWeWWWWmWWWWXWWWuiYWWkYWWWWfWWWWaWWmaWWmWW",
  "WWWWaWWWWWiWXWWWeWWcaWWWWWWWeWWW00d/ylt/lxz/////mZuapypz/tkzz+kkkl////llxt//zzx+e/+//u",
  "/lz//tn+/z/lt+/qx/hppxp/Z/uxutnlket+j+cx//ktwz/z////tt//ttm+d/+dx/tz+/x+l/xxxxzxWqlx//",
  "zxx/z/wV000454567800"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_update_smooth", [i64, i64], []), 80)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : armIsa.Hints := _decH #[
  "XV3402101C0M0C1J1B1Q18024G0G0H040H1503040H2I040H2C0L024G0G0G0H040H2I02040H1I03040H0H04",
  "0H25040H220B0G00010201010H110L34040H11040M90000000174S51IBGJA0M8KQ1I701008A04SECIBGJ51",
  "M8KQ2I48020624S51152010184S51XDCIBGJA0M8KQ2548020A00000014YGBYI0YHG4S11401014YGBYI0YHG",
  "4S0400025YGBYI0YHG4SYR1050002ZI230002200BS6868606K69686668606XA6miWeWWWmZWWWeWuWcWaWuW",
  "eWiYrYH0XWaWeYWWaYWYWmXWXWWXWmWmXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeW",
  "YWWWeWWWaWWW00Z+dx/tz+/xy/ytb+h+h/s/d/b+h/l/lN0001000"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176)]

@[expose] def hint_kissat_analyze_reason_side_literals : armIsa.Hints :=
  let h := _decH #[
  "bD2S021N140M0417191U1E1V1X00241010H0S0H1G030S0H2X10S0H240L024101010H0S0H2G020S0H1G030S",
  "0H0H0S0H2X10S0H230S0S020S0102010S0S020S0S0S031S02013S31020M131M0B0I0M0I22010L4S0S0S0H2",
  "S12120S0S0S0H240214030H012S0S0S0104061C100L0001060S0S0C040L5101010H2G021G030H0421010S0",
  "H040L0J0H010L0S0M0S0S020S01010S0M112S0S0H0M1S0M0S0S02010S0M040S010S0201010H0L1S0L31010",
  "H1S010MN0000000184DH9F79NLEJUNVPX01X18010099N4DD4H9F7LEJUNVPX02X1S9020684DF79NH9NVJULE",
  "PX01X18010194DXG4H9F79NLEJUNVPX02X1S9020B44DF79NH90400009NV9NJUYGX14DH9F7LEPX009000094",
  "DF79NH9NVJUYGX1LEPX00900029NV9NJUYGX14DH9F7LEPX00900009NV9NJUYGX14DH9F7LEPX009000664DY",
  "GX1F79NH9ZJB060000BNV9NJUYGX14DZJBZMIH9F7LEPX021JB0202DNV9NJUYGX14DZJBZMIZTJH9F7ZS1LEP",
  "X01SD0111CNV9NJUYGX14DZJBZMIH9F7LEPX0ZTJ0C0000D4DH9F79NLENVJUYGX1ZJBZMIZTJPX0a7S0DaW00",
  "09E4DH9F79NLEbACNVJUYGX1ZJBZMIZTJb30PX024SEaW0221F4DH9F79NLEbACNVJUYGX1ZJBZMIZTJb30PX0",
  "bES0FqW000944DF79NH904000144DF79NH904000054DYGX1F79NH91S5010444DF79NH90400014F79NH94D1",
  "S401045F79NH94DdIS05000302040b1230002090X2X06868606K696866686068666462666Y16P636566646",
  "16X262686B6663666I66625126V6ecWmWWWWWWmXmWWWWWWWWcWYZWkWWWbWWiWacWYXmcWcWWWWzumWWWWWeX",
  "mWWaWiWZWYWiWaWcXgrYH0mYWWWWmWWmeYWWWWaeemnWWammeWWXXWeWWfXWmemaWWmWWWWWWWXWaXWXWXWeWm",
  "WmWWmeWeWmWWWWW00eXWaXeeWWeaXeWeWYaaeemWYeeaWaWmmaWWammeaeYWaeWYegWWaWmYWnWmWoamfWfWYe",
  "aWamfWaWWW40YWWWWYWWWWWmWWWWWWWWYWWXWcWWiXWWaWWYWWWmYWWWWWWiuYWWWWWWWmWWWWaWXWWWaWWWYW",
  "WWW00/Zz/tzllv/ltzl/l/xttdkl/xllt/t+k/n//s+/ltlx/tk/xlh/xt+/x+z+l+ho/b/b/xlp/o/b/t//lN",
  "0001945678ABCD00"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_analyze_core : armIsa.Hints :=
  let h := _decH #[
  "ZU2S111707340G60021N1303030S0313030314030S031S0311021102011102141G03010G03010G0404000B",
  "03010B0L01000L0G01030G0104100H0B0C0S020G010S0S031S031S02031B1G000S020S0S0H110L34040H11",
  "040M0S030H0S0S0S020S010M0S02010S010M0103010S010S020H0S03030S010M010L3S1S0H1S030S0SG001",
  "S0010000000000000000000000074D6X28X3FX4B7GX5NT1N7010824DX5N02000434DX5NXBS03000224DX5N",
  "0200011YUN0100022YUN4D0200015Z6BZ90Z8GYUN4D11501015Z6BZ90Z8GYUN4D0500026Z6BZ90Z8GYUN4D",
  "ZI106000484D6X28X3QNFX4B7GX5NT0800018QN4DFX4B76X28X3GX5NT0800018QN4D6X28X3FX4B7GX5NT08",
  "000C02040JA33E303312349320L2050YG2050Y1229152290822935220322200R22940222242292E6636066",
  "646X76G60606YO6F6O6L6U6XXuWWWWWWWWWWWWWecWaWWqWaWWWWWaWWWWbYWenWWWWWWdyyL0aWaWWWWWXWWW",
  "WWWWeWmYWaWWWWWWWWWWWWWWWWWWWWWWXWWWWWWW00YWYWWXYYmoWWWaXWbWeXWYWmeWammaWWWWWWWWWeXYae",
  "erarWmWW00umWWWWWWWWWWWWWYWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00d/x/x//yxu+x/Zxtz/r/Zz/x+/l",
  "/s+/t/yW+Xa/a/lzxtlkXsX+///V0005345600"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 320),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 480),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 480),
   (("kissat_analyze_reason_side_literals", [i64], []), 112),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_learn_clause", [i64, i64], [i64]), 1088),
   (("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 192),
   (("kissat_analyze_failed_literal", [i64], [i64]), 272)]

@[expose] def hint_kissat_analyze : armIsa.Hints := _decH #[
  "821031103310321012001S001000000001A23001M6naeWH080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1168),
   (("kissat_decision_rate_update", [i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 320),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 480),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 480),
   (("kissat_learn_clause", [i64, i64], [i64]), 1088),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_decision_rate_update", [i64], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
