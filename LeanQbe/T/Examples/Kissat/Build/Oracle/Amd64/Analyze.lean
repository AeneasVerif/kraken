module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rax, Reg64.rcx, Reg64.r15, Reg64.r12, Reg64.rdx, Reg64.r14,
  Reg64.rbp, Reg64.r13, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r13), (.gpr Reg64.rdi),
  (.flag CondCode.le), (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.r12), (.flag CondCode.c),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.flag CondCode.l), (.gpr Reg64.rbx), (.slot 0 .w64),
  (.slot 5 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 6 .w64), (.slot 2 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : x64Isa.Hints :=
  let h := _decH #[
  "bK2021021313040504061718193A31211B1C13141D322303042E3F0F040E1G0113023303063122040E0949",
  "1D0E430223240202030403060406312207812203493352172D04040621022202040E2F2433021103041E3F",
  "0E0F040E1G243301040E0203030631040E22040E070E09040E49040E03020404063122070E09494209362F",
  "11303H020D0E0D0E224122221302211401042117100204000204000707090B02040B060409060004020004",
  "072E090B0301000403N00130010000000000000006B4IKJX9KG560XDLX5BM8XBMONX7C294B8203D4IKJX9K",
  "G560XDLX5BM8XBMONX7CY2GXTF339DDaW8353E4IKJX9KG560XDLX5BM8XBMONX7CY2GXTFY9D19EiW8109D4I",
  "KJX9KG560XDDX5BM8XBMONX7CZE4ZH419DYW810454IKJX9KG56023E5020014I01000054IKJX9KG5601O501",
  "00B4IKJX9KG560XDLX5BM8XBMONX7C49F3PB0401E4IKJX9KG560X5BX7CaI9XDLM8XBMONaJFaLP2QDE0220E",
  "4IKJX9KG560aI9XDLX5BM8XBMONaJFaLPX7C13E0105E4IKJX9KG560b3QX5BX7CaI9XDLM8b4DXBMON2OPEYW",
  "0203E4IbCOb3QbDPKJX9KG560XDLX5BM8XBMONX7C29EE0200E4IbCOb3QbDPKJX9KG560XDLX5BM8XBMONX7C",
  "294E0204HbCO4IKJX9KG560b3QbDPXDLX5BM8XBMONX7CbTFb4Dc3G2R4HXmW022K14I01000064Ie9FK4KJX9",
  "3X9K1D6010614I01000114I01000114I01000324If8302000Q02001XM23521237372247763853613062223",
  "7R2268O23522237316385361306X22385O413Z/////V34304120322K233662327722251432734342266D22",
  "4782311XE23112221882311X22228N2322742252320XkkWWWcWWWWYpWaupZWfuuWWZsWpWWWWWcuWikWWWWj",
  "mWWZWdWWXumZoYdXmWWWucWbWcucdcucdWWZiWdmZiWcdWXXWyuvrgqvvwqXeD0XWWWeXWYWmeWWWWWWWWWWWX",
  "XWWWWeWYWYWaWWYWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWaWWWmmWWeWWWWWWWWWWWWW00aWnYaaWmXWeaqWaW",
  "eWWYWWWmmmnWWaWXYXaYeenaWaeaamWXYmbYWYWWWWeeWWeefXeWWmYWWeeeeaaeXWYWWXYYWXWYG0mWWWWWWW",
  "WWWWWWWoWXWWWWWWeWWYWWWWWmWWWWXWWWypXmWZWmWWWWYWWWWeWXWeWXWWWWWZmWaWWXWWXciWWWWWWWeWWW",
  "00l/////+WlWololt+zxtt+/z/dod/t/lt/xl/++++y//p/yxytvlkit/plps//zw/rx/x////ll//llXyl/+/",
  "v//llllttWy/x//zxx/z/wV0009605748900"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 200),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_bump_analyzed", [i64, .bool], []), 320),
   (("kissat_update_smooth", [i64, i64], []), 144)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : x64Isa.Hints := _decH #[
  "X741171C0E0C101B1D1G0144040E030E22030E2I030E230601242303030E01310122010E012I0121500000",
  "00174F5JIBG0A7MGKD1I701008A74FECIBG05JMGKD2I38020624F5J1I2010174F5JIBG0A7MGKD2I3702020",
  "2071A230A0XWiWWiXuWiWaWuWuWiYrYJ0eaWeaWmXWWXWmWmXWWWWW00aYWbYmgWqWameWfWoWeWW40aWWWWeW",
  "aWWWeWWWaWWW00/tx/rw/h+t/s/d/b+h/l/lN00014057400"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 320),
   (("kissat_reset_analyzed", [i64], []), 0)]

@[expose] def hint_kissat_analyze_reason_side_literals : x64Isa.Hints :=
  let h := _decH #[
  "a8311D170E071F1G151813140144040E030E22030E20030E230601242303030E01310122010E0120012221",
  "1301032113030221033930010E121E09030E032104064303030E2311110303030E31220E04430416300600",
  "0406350706243303030E31220E07440E07060B0E0406030E2113031E1423030E0E130E21130E0403210303",
  "0E062634040E131EN0000000194IHGFF9DL8J5JJNPPR1090100A9D4ID7HGFFL8J5JJNPPR203A020694IFF9",
  "DHGNPJ5JJL8PR109010194IHGFF9DL8J5JJNPPR2039020B44IFF9DHG040000ANP9DJ5JJYCO4IHGFFL8PR0A",
  "0000A4IFF9DHGNPJ5JJYCOL8PR0A0002ANP9DJ5JJYCO4IHGFFL8PR0A0000ANP9DJ5JJYCO4IHGFFL8PR0A00",
  "0664IYCOFF9DHGZF9060000CNP9DJ5JJYCO4IZF9ZIQHGFFL8PR24BC0202ENP9DJ5JJYCO4IZF9ZIQZPBHGFF",
  "ZO4L8PR13E0111CNP9DJJYCO4IZF9ZIQHGFFL8PRZPB0C0000E4IHGFF9DL8NPJ5JJYCOZF9ZIQZPBPRa330Ee",
  "W0009E4IHGFF9DL8b75NPJJYCOZF9ZIQZPBaV0PR274EaW0221F4IHGFF9DL8b75NPJJYCOZF9ZIQZPBaV0PRb",
  "B40FqW000944IFF9DHG04000144IFF9DHG04000064IYC7YCOFF9DHG136010444IFF9DHG0400014FF9DHG4I",
  "13401045FF9DHG4IdG305000902001F230864313342YS232AX92331M2332A2264XE2261Y422801h751XYXm",
  "qWXaYXmaWiWemiWWWWjmXnuZmYuWkacuWuyWaZWiWiWWWXxpXWuXWumcWWcWyWcWYWiWiWcXgrYJ0aWmWWWaWW",
  "aYWmWWWXYYaaeWXaaYWWWYYWmWWoYXWnWeWXWWWWWWWWYWeYWYWaYWeWmWWmeWeWmWWWWW00YWeXWgYWWYXWgW",
  "YWWnXYYaWWoYXWWmXXWeWWfXWmemaWemWamqWWeXWaXYXWYnebWgWYeaWamfWaWWW40mWWWWmWWWWaWWWWWWWW",
  "WmWWeXuYWucWWeWWaWWXWaWWWWWWvmWWWWWWWYWWWWaWYWWWaWWWYWWWW00dv/lz/hx+lxz/h/x/+zzvxp/+xx",
  "z/+/yz/d//jz+/k/t/kz/s+t/tlz/tzxz/wzlr/h/xlp/o/b/t//lN0005605748900"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_analyze_core : x64Isa.Hints :=
  let h := _decH #[
  "YO23141F0FC11D1202021212020222121302211401042117100204000204000707090B02040B0604090600",
  "04020004072E090B030100040312222102120E31130E110003040E04020414110E120203040E040633130E",
  "124232C00130010000000000000000000000044I6J8RBF1D4010824IX5D02000434IX5DXB303000224IX5D",
  "0200011YUD01000554I6J8RQDBF05000154I6J8RQDBF0500015QD4I6J8RBF05000702001L4313302J2052Y",
  "G2052YE223102260422300ZYiecaWYZmWWmYaWYYXiXWWieYWWWiWWWWbcWfnaaWYWWl/yL0eXWWmeWWWWWYWW",
  "WWWWWmWWWWWWWWWWWWWWWWWWWXWWWWWWW00aWmWeaWWYabXaWWWeYWgWammaWWWWWWWWWeXYaeerarWmWW00Xn",
  "WWWWWWWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00d/t+//lt//vtnzt+dtlx/h/s+/t/yW+Xa/a/lzxtlkXsX+",
  "///V0002305700"]
  { h with crossData := CrossOracleS22.cd_x64_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 472),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 456),
   (("kissat_analyze_reason_side_literals", [i64], []), 176),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_learn_clause", [i64, i64], [i64]), 1400),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_bump_analyzed", [i64, .bool], []), 320),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 368),
   (("kissat_analyze_failed_literal", [i64], [i64]), 448)]

@[expose] def hint_kissat_analyze : x64Isa.Hints := _decH #[
  "332224220013001000000001A23010tauXJ080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1448),
   (("kissat_decision_rate_update", [i64], []), 128)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 200),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_bump_analyzed", [i64, .bool], []), 320),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 472),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 456),
   (("kissat_learn_clause", [i64, i64], [i64]), 1400),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128),
   (("kissat_decision_rate_update", [i64], []), 128)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
