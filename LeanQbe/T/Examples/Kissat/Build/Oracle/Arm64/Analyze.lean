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
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 0 .w64),
  (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : armIsa.Hints :=
  let h := _decH #[
  "cU201102031111040504061718193A210211021B1C1D1E1F21032101041G0H1I1J0J040H0I020103310106",
  "24021403040H0G21010G1K0H3103212403030104010604062G021G030G2101310211030121010G3L531L2G",
  "01010611020323030M0H2N2J310312010O0P0H1Q1J0R0J0O0H0Q5K02010H030K0K062402010H1O03010H0O",
  "0H0I010H24040I010H01030G0G062J021J030J0H0I21010I430I362N1234210S030E0H0E0H110311010102",
  "110311031103140214020414021G100304000304000G0G0B0C030B0C0T0B040T0B04030B040G100H0C0K01",
  "020B040111011101N00110010000000000000006B4UK7X9DG560XDFX5BM8XBEO9X7C2G1B8203E4UK7X9DG5",
  "60XDFX5BM8XBEO9X7CY1IXTJ2Y01L31GKEaW8353F4UK7X9DG560XDFX5BM8XBEO9X7CY1IXTJY7K2Y01L1GFi",
  "W8109D4UK7X9DG560XDFX5BM8XBEO9X7CZB4ZE41GDYW810454UK7X9DG5602NT5820014U01000054UK7X9DG",
  "5601N58100B4UK7X9DG560XDFX5BM8XBEO9X7C4INLMB8481E4UK7X9DG560X5BX7CaFIXDFM8XBEO9aGNaIM2",
  "LGEeW8220E4UK7X9DG560aFIXDFX5BM8XBEO9aGNaIMX7C1LEaW8105E4UK7X9DG560b0LX5BX7CaFIXDFM8b1",
  "GXBEO92NMEYW8223E4Ub9Nb0LbAMK7X9DG560XDFX5BM8XBEO9X7C2ITEY8200E4Ub9Nb0LbAMK7X9DG560XDF",
  "X5BM8XBEO9X7C2I1EY8204Ib9N4UK7X9DG560b0LbAMXDFX5BM8XBEO9X7CbQJb1GbVQ2Y01P2I1IXmaG22K14",
  "U01000044Ue4NK7X9D1E4010614U01000114U01000114U01000324Uf3102000102001X8XP6563626R65616",
  "16XI6J616F6V6C646562676F6868606861606C6L6561686J6H656C6V6G60606X4646XYYWWWYWWWWYnWaenX",
  "WWeeWWXsWpWWWWWWuWacWWWWXmWWXWZWWXuWgWeycWWWXWuWqWZWeiZWeiWWjmWyWZWWmuWWWqeurgqevwqXe5",
  "0XWWWeXWYWWeWWWWWWWWWWWXXWWWWeWYWYWaWWYWWWWWWWWemWWWWWWWWWWWWWWWWWWWWXWWWaaWWaWWWWWWWW",
  "WWWWW00aWnYaaWmXWeaqWaWeWWYWWWmmmnWWaWXYXaYeenaWnWmoWWagWqeWeWWWXXWWXXXabWWYWmWYYYYXYe",
  "XWYWWXYYWXWYG0mWWWWWWWWWWWWWWoWXWWWWWWeWWYWWWWWmWWWWXWWWuiYWekYWWWWYeWWWXWWaXWWaWWWWWi",
  "WXWWWeWWcaXWWWWWWeWWW00l/////+WlWololt+zxtt+/z/dod/t/lt/xl/++++y//p/yxytvlkit+j+cx//th",
  "+tl/l///zz//zzydn//x+l/xxxxzxWqlx//zxx/z/wV00007023456700"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 160),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_update_smooth", [i64, i64], []), 144)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : armIsa.Hints := _decH #[
  "XB3102101C0R0C1K1J151I024G0G0H010H1803010H2B010H2G0T022G2B0B0B0H022C02021C03020H022102",
  "2250000000174U54IJGKA0MIK51B701009A04UECIJGK54MIK52Y0192B19020624U54112010184U54IJGKA0",
  "MIK52Y01921G80201020016S6868606D6X66XWiWWaWuWiWaWuWeWiYrYH0eaWeaWmXWWXWmWmXWWWWW00aYWb",
  "YmgWqWameWfWoWeWW40aWWWWeWaWWWeWWWaWWW00/tx/rw/h+t/s/d/b+h/l/lN00001000"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_reset_analyzed", [i64], []), 0)]

@[expose] def hint_kissat_analyze_reason_side_literals : armIsa.Hints :=
  let h := _decH #[
  "bB21021E1G0R0G1D1L1M171V1X00244040H010H1003010H2N010H210T02212G0G0G0H022002021003020H0",
  "22N0223010102010402040X101020101010311020401210424020R131R0C050R0522040T4101010H211212",
  "0101010H2G021G030H042101010G00061K1B0T0B0G0601010K000T5101010H2G021G030H0G2101040H000T",
  "0J0H040T010R010102010404010R1124040H0R110R01010204010R0G0104010204040H0T110T34040H1104",
  "0RN0000000184UHLFD9EL7JMNVPX01N80100A9E4UDGHLFDL7JMNVPX02Y0192N1A020684UFD9EHLNVJML7PX",
  "01N8010194UHLFD9EL7JMNVPX02Y0192N19020B44UFD9EHL0400009NV9EJMYCN4UHLFDL7PX009000094UFD",
  "9EHLNVJMYCNL7PX00900029NV9EJMYCN4UHLFDL7PX0090000ANV9EJMYCN4UHLFDL7PX0YMX10A000664UYCN",
  "FD9EHLZFC060000CNV9EJMYCN4UZFCZI5HLFDL7PX02Y01924JC0202ENV9EJMYCN4UZFCZI5ZPJHLFDZO4L7P",
  "X02Y01911E0111DNV9EJMYCN4UZFCZI5HLFDL7PX0ZPJ2Y0190D0000E4UHLFD9EL7NVJMYCNZFCZI5ZPJPX0a",
  "312Y0190EaW0009F4UHLFD9EL7b6KNVJMYCNZFCZI5ZPJaVBPX02Y019204FaW0221G4UHLFD9EL7b6KNVJMYC",
  "NZFCZI5ZPJaVBPX0bA42Y0190GqW000944UFD9EHL04000144UFD9EHL04000054UYCNFD9EHL115010444UFD",
  "9EHL0400014FD9EHL4U11401045FD9EHL4UdE105000302001aT230102081X0X06868606D6X668666462666",
  "8636XK6P63656664616X262686B6663666I66625126V6miXWWWWWWXWZWWWWWWWWWiWacWyWWWgWWuWeiWaZW",
  "iWiWWWXpXWWWWWWmcWWYWiWcWYWiWaWcXgrYH0XWaWWWXWWXWmaWWWWemnXYWWfXWmWWYYWmWWoYXWnWeWXWWW",
  "WWWWWYWeYWYWaYWeWmWWmeWeWmWWWWW00mYWeYmmWWmeYmWmWaeemnWWammeWeXXWeWWfXWmemaWemWamqWWeX",
  "WaXYXWYnebWgWYeaWamfWaWWW40aWWWWaWWWWXWWWWWWWWWaWWYWiWWuYWWeWWaYaXWaWWWWWWvmaWWWWWWYWW",
  "WWaWYWWWaWWWYWWWW00X+dx/lw+/p+/lw/+//tlkky//s+/l/lyz/Z//jz+/k/t/kz/s+t/tlz/tzxz/wzlr/h",
  "/xlp/o/b/t//lN0001A02345679AB00"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_analyze_core : armIsa.Hints :=
  let h := _decH #[
  "ZK21141D0DC21E13030301031303031G0301031G0311021102011102111403000403000401010B0C03000C",
  "0T00010T0001030001041B0H0C0K0G020001040103110311020301030H0101010201040R01020401040R04",
  "0304010401020H01030301040R040T1111110H010301011103010101030101C00110010000000000000000",
  "000000044U6X28X3BD1E4010824UX5E02000434UX5EXBG03000224UX5E0200011YUE01000554U6X28X3QEB",
  "D05000154U6X28X3QEBD0500015QE4U6X28X3BD05000602001L4301318J2021YG2021YC42C028172280G66",
  "36066646X76G60606Y16O6L646L6A676YYmWWWWWWWWWWWWWaWWWWWaWWWWbYWenWWWWWWl/yL0eXWWmWWWWWW",
  "WWWWWWWWmWWWWWWWWWWWWWWWWWWWXWWWWWWW00aWmWeaWWYabXaWWWeYWgWammaWWWWWWWWWeXYaeerarWmWW0",
  "0XnWWWWWWWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00d/t+//lt//vtnzt+dtlx/h/s+/t/yW+Xa/a/lzxtlkX",
  "sX+///V0004302300"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_analyze_core }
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
   (("kissat_decision_rate_update", [i64], []), 128)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 160),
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
   (("kissat_decision_rate_update", [i64], []), 128)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
