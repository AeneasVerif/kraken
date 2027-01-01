module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X13)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : armIsa.Hints :=
  let h := _decH #[
  "cK201102031111040504061718193A210211021B1C1D1E1F21032101041G0H1I1J0J040H0I020103310106",
  "24021403040H0G21010G1K0H3103212403030104010604062G021G030G2101310211030121010G3L531L2G",
  "04040614020323030M0H2N2I340312040O0P0H1Q1I0R0I0O0H0Q54020304040621021103010H0J2O0O0J1K",
  "0H04030G0G062I021I030I0H0J21010J430J362N1234210S030F0H11031101010211031103110314021402",
  "041402101G03040G03040G00000B0C030B0C0T0B040T0B04030B04001G0H0C0K01020B040111011101P001",
  "10010000000000000006B4UK7X9DG560XDFX5BM8XBEO9X7C2G4B8203E4UK7X9DG560XDFX5BM8XBEO9X7CY1",
  "IXTJ2Y01L31GKEaW8353F4UK7X9DG560XDFX5BM8XBEO9X7CY1IXTJY7K2Y01L1GFiW8109D4UK7X9DG560XDF",
  "X5BM8XBEO9X7CZB4ZE41GDYW810454UK7X9DG5602NT5820014U01000054UK7X9DG5601N58100B4UK7X9DG5",
  "60XDFX5BM8XBEO9X7C4JNLMB8481E4UK7X9DG560X5BX7CaFJXDFM8XBEO9aGNaIM2LGEeW8220E4UK7X9DG56",
  "0aFJXDFX5BM8XBEO9aGNaIMX7C1LEaW8105E4UK7X9DG560b0LX5BX7CaFJXDFM8b1GXBEO92NMEYW8223E4Ub",
  "9Nb0LbAMK7X9DG560XDFX5BM8XBEO9X7C2JTEY8200E4Ub9Nb0LbAMK7X9DG560XDFX5BM8XBEO9X7C2J4EY82",
  "04Ib9N4UK7X9DG560b0LbAMXDFX5BM8XBEO9X7Cb1GbVQbQI2Y01P2JKIYmaG220Jb9N4UK7X9DG560b0LbAMX",
  "DFX5BM8XBEO9X7Cb1GbVQbQIc1K2Y01P1JJcmaG10G14U01000044UK7X9DdTN1F4010254UK7X9DdTNe0F050",
  "00314U01000114U01000114U01000324UeQ102000102001X3XP6563626R6561616XI6J616F6V6C6465626T",
  "6561636A6L6561686J6K6C6V6G60606X4646aeeWWWeWWWWgaWnYaaWXXWWXsWpWWWWWWuWacWWWWWuWacWXuW",
  "gWeycWWWXWuWqWZWeiZWeiWWjmWyWZWWmuWWWqeurgqevwqXe50aWWXWaWeYWWWWWWWWWWWWXXWWWXWWWXXWWe",
  "WWWWWWWemWWWWWWWWWWWWWWWWWWWWXWWWaaWWaWWWWWWWWWWWWW00mYaemmYWaXWqWaWeWWYWWWmmmnWWmWWmm",
  "mnaWnWmoWWagWqeWeWWWXXWWXXXabWWYWmWYYYYXYeXWYWWXYYWXWYG0YWWWWWWWWWWWWWWoWXWWWWWWeWWYWW",
  "WWWeWWYWWuiYWeiYWWWWYeWWWXWWaXWWaWWWWWiWXWWWeWWcaWWWWWWWeWWW00X//////uXyYf+f+/xtk+/x/t",
  "y+t/t/lt/xl/++++y/+l/++++yt+j+cx//th+tl/l///zz//zzydn//x+l/xxxxzxWqlx//zxx/z/wV0000702",
  "3456700"]
  { h with crossData := CrossOracleS19.cd_arm_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 128),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_update_smooth", [i64, i64], []), 144)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : armIsa.Hints := _decH #[
  "X3310211150R051C1K181I0240000H1J032G1B0H2B0T022B2G0G0G0H2J021J030H2012227000000017IKGC",
  "A1MIK84U541G701009IKGCA14UE5MIK8542Y01E2GB90201AIKGCA14UE5MIK854PB2Y01E1GA010324U54102",
  "01018IKGCA1MIK84U542Y01E20B802019XFBIKGCA1MIK84U542Y01E1090101020014X6616D6Q6aWuWmuZWX",
  "WZWmiYrYH0XWmXaaYWWeaWaaWWWW00meWoYXWXaYWYYWeWW40eWWeXWWWXWWaWWW00Z+/l+xxz/ztv/xx/l/lN",
  "00001000"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_reset_analyzed", [i64], []), 0)]

@[expose] def hint_kissat_analyze_reason_side_literals : armIsa.Hints :=
  let h := _decH #[
  "b121021F1B0R0B1D171I1K1O1P0241010H1G0328100H200T02202404040H2G021G030H2812230101020104",
  "02040401020101010311020001210024020R131R0C0Q0R0Q22040T4101010H2112120101010H200210030H",
  "042101010400061J1B0T0B040601010J0G0T5101010H200210030H002101040H0G0T050H040T010R010102",
  "010404010R1121010H110R01010204010R000104010201010H110T34040H11040RR000000018H7FD9FLKJI",
  "4UNOPP1880100AH7FD9F4UDBLKJINOPP2Y01E280A0201BH7FD9F4UDBLKJINOPPS02Y01E18B01038FD9FH74",
  "UNOJILKPP18801019H7FD9FLKJI4UNOPP2Y01E28090201AXI0H7FD9FLKJI4UNOPP2Y01E18A01064FD9FH74",
  "U0400009NO9FJIY684UH7FDLKPP0900009FD9FH74UNOJIY68LKPP0900029NO9FJIY684UH7FDLKPP090000A",
  "NO9FJIY684UH7FDLKPPYG40A00066FD9FH74UY68Z9C060000CNO9FJIY684UZ9CZCQH7FDLKPP2Y01E245C02",
  "02ENO9FJIY684UZ9CZCQZJ5H7FDZI4LKPP2Y01E11E0111DNO9FJIY684UZ9CZCQH7FDLKPPZJ52Y01E0D0000",
  "E4UH7FD9FLKNOJIY68Z9CZCQZJ5PPZT12Y01E0EaW0009F4UH7FD9FLKb0JNOJIY68Z9CZCQZJ5aPBPP2Y01E2",
  "G4FaW0221G4UH7FD9FLKb0JNOJIY68Z9CZCQZJ5aPBPPb442Y01E0GqW00094FD9FH74U0400014FD9FH74U04",
  "00005FD9FH74UY6811501015FD9FH74UY680500024FD9FH74U0400014FD9FH74U11401014FD9FH74U04000",
  "25FD9FH74Ud6105000902001Z3A30832933A34B35C0A2802922A32B42C5DC30832933A34B35C36D0C28029",
  "22A32B42C52D6NC30831132933A34B35C020D15A2802922A32B42C50A2802922A32B42C5UXA616D6Q69666",
  "4626668636XK6P63656664616X262686B6663666G66625126T6aZWaWWWWWWmiWWWWWWWWXmWmuZmWWXeWZWX",
  "XmWmiXmXmWWWciaWWWWWYWiWeiXmWmXmecXgrYH0eXWaXXWWWWmaWWWWYYaaeWXaaYWWWeeYWWYeeaYaXWWaWW",
  "WWWWWWWXWWWeWoYXWWaYWYYWWWWW00aWmYWmmWWmeYWYWWnXYYaWWoYXWXWaaXWWXaaYXYWmXYWWoYmWXWaWma",
  "eaWfXWmWoXWXXWaWWW40XWWWWaWWWWaWWWWWWWWWmWWeXmWZWeWXWWWmemaWmWWWWWYaWmWWWWWWaWWaWmWWWm",
  "WYWWWW00ln+/x++/p+/lx/x/+zzvxp/+xxz/z/ptyl/zttxzx+/zxt+xw/+z/t+/tlt/jz+/+xy/zz/t//lN00",
  "074023400"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_analyze_core : armIsa.Hints :=
  let h := _decH #[
  "ZI21141D0DC21F1303030103130303100301031003110211020111021114030G04030G0401010B0C030G0C",
  "0T0G010T0G01030G01041B0H0C0K00020G01040103110311020301030101010201040R01020401040R0403",
  "040104010201030301040R040T1111110H010301011103010101030101D001100100000000000000000000",
  "00044U6V8X0BD1F4010824UX5F02000434UX5FXB003000224UX5F0200011YUF0100035QF4U6V8X0BD05000",
  "154U6V8X0QFBD05000154U6V8X0QFBD0500015QF4U6V8X0BD05000602001L430131DJ2021YG2021Y642E02",
  "D1722D0G6636066646X76G60606XU6O6I646M6A676XXeWWWWWWWWWWWWaWWWWWaWWWWbYWenWWWWWWl/yL0eX",
  "WWmeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWWWWWWW00aWmWeaWWXYYmmWWXWeYWammaWWWWWWWWWeXYaeer",
  "arWmWW00emWWWWWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00d/t+//lt//yxu+/u+z/lx/s+/t/yW+Xa/a/lzx",
  "tlkXsX+///V0004302300"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 336),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 464),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 368),
   (("kissat_analyze_reason_side_literals", [i64], []), 176),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_learn_clause", [i64, i64], [i64]), 1168),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 304),
   (("kissat_analyze_failed_literal", [i64], [i64]), 352)]

@[expose] def hint_kissat_analyze : armIsa.Hints := _decH #[
  "8240314033403240420011001000000001A23011M6naeWH080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1232),
   (("kissat_decision_rate_update", [i64], []), 144)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 128),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 336),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 464),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 368),
   (("kissat_learn_clause", [i64, i64], [i64]), 1168),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128),
   (("kissat_decision_rate_update", [i64], []), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
