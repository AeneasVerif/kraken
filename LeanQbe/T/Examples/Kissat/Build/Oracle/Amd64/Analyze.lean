module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS15
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.rax, Reg64.rcx, Reg64.r12, Reg64.rsi, Reg64.rdx, Reg64.r14, Reg64.rdi,
  Reg64.r8, Reg64.rbx, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r8), (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r13), (.gpr Reg64.rsi),
  (.flag CondCode.le), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r15), (.flag CondCode.c),
  (.gpr Reg64.r14), (.gpr Reg64.r12), (.flag CondCode.l), (.gpr Reg64.rdi), (.slot 2 .w64),
  (.slot 5 .w64), (.slot 11 .w64), (.slot 10 .w64), (.slot 9 .w64), (.slot 1 .w64),
  (.slot 3 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 6 .w64),
  (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : x64Isa.Hints :=
  let h := _decH #[
  "e42021021313040504061718193A31211B1C1D1314322303042E3F0F040E1G0124330203030631040E2204",
  "0E070E03040E43040E0007091103030E2633030E141E232402020304030604063122078122074333720927",
  "040406212202030E2F3433021103071E3F0E0F070E1D233401030E0204040631030E22030E070E09030E49",
  "030E03020707063122090E034352042007091103030E2634040E131E162F1007091134040E131E713C3H02",
  "0G0E050516130603210407090800000B610301031221030373034G0E0G0E0G0E0G0E122213022114010421",
  "171902040902040907070200070407060400060904020904072E000B03010904037007091103030E263404",
  "0E131EX1001300106C4IKJX9DX9KG560XDLX5BM8XBMONX7C2O4CG203E4IKJX9DX9KG560XDLX5BM8XBMONX7",
  "CXTFY2G2O4EaWG22A4Z60Z89Z774I14401014Z60Z89Z774I0400025Z60Z89Z774IZH4050006E4IKJX9DX9K",
  "G560XDLX5BM8XBMO9X7Ca44a7413EaWG10454IKJX9KG5602PQ5820014I01000054IKJX9KG5601F58100C4I",
  "KJX9DX9KG560X5BX7CXDLM8XBMON5OFR3SCG501G4IKJX9DX9KG560bARX5BX7Cb8OXDLM8XBMONb9FbCS2TGG",
  "G220G4IKJX9DX9KG560bARX5BX7Cb8OXDLM8XBMONb9FbCS13GG104G4IKJX9DX9KG560bARbPTX5BX7Cb8OXD",
  "LM8bQGXBMON3PSQGeWG303Ec2P4IKJX9KG560bPTc3SXDLX5BM8XBMONX7C3347EG300E4Ic2PbPTc3SKJX9KG",
  "560X5BX7CXDLM8XBMON237EY0204Jc2Pc4Q4IKJX9KG560bARbPTc3SXDLX5BM8XBMONX7CcKFbQGcQD2O3JcW",
  "X022K4eT0eV9eU74I13401014eT0eV9eU74I0400025eT0eV9eU74If8305000354IfMFKJX9DX9K0500008fO",
  "0fQ9fP7fMF4IKJX9DX9K13801019fO0fQ9fP7fMF4IKJX9DX9KfT309000214I01000064IfMFK3KJX9DX9K1G",
  "60107E4IfMFKJX9DX9KgFGgICh88h9OgR5gQ5h79h67h540EXY0002D4IfMFKJX9DX9KgFGgICh88h9OgR5gQ5",
  "h79h670DXY000514I01000114I01000324IiO30200024kG0kI9kH74I13401014kG0kI9kH74I0400025kG0k",
  "I9kH74IkR305000XFXB2350B23A1123B27223A743943250411031104110311X62311023112224B72311023",
  "11XC23A1223B214394325P223B8239402311423114223B4231124110311041103114812038215Z/////V37",
  "5H2364663361103418833637112034242259D222AXN23142224B82314V221B9234548205312110381XI220",
  "53230702270O23079227002270X22318X323072227032221Z62307322702nG6YK51nWuamWmhpmWWXmWWWWq",
  "uXcaumWWWZijoucaWZxWWufWWkulyXYXmmfmYaZWoWYWWWWcuWikWWWZiWWWuXuWWkaWymnuiWWZWuXeXsXnvs",
  "XnuWWxWYaZWoWYWXsWWWiWyWyXWyuvrgqvvwqXeD0YWeWmaWWWWWWWWWWWWWWWWWWWXXWWWWWWWWWWWWWWYaXW",
  "WWWWaWmWWWeeXWYWmWWWWWWWXXWWWYWWmWmXWWWmWWWWWWWXYWWWWWWWWWWWWWWWWWWWeXWYWmWXWWeWeWmWWW",
  "WWWWWWWWWWWWWW00XWaWeYXWWWWWWWWWWWWXWaenXWmmmmWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWWm",
  "mmnWXWWemfWoYafWXYXXaWWneaeXWWWWYYWWYYYegWWaWmXWeaWmWaeamfXYWaeXWYWWXYYWXWYG0eWWWWWWWW",
  "WWWWWaWWWWWWWWWWWWaWWWWWWWfWWWWWWWeWWWWWmWWmWWXWWWWWWWWWeWWYWWWWaWWWWWeWWdauiWWuaWWWWe",
  "WWWYWWeYWWeWWWWWWXWWWWWWYWWWWWaWkXciWWWWWWWeWWW00Z/y/t/lxz/////mZuamipz/tkzz+kkkl////l",
  "lxt//zzx+e/+//v/lz//tp+/z/lt//t//++++y/y//c/b+hxpb/yxyzt/+zltlz////xx//xxulZ//p+/z/lt+",
  "l/plo/bzx/tWy/x//zxx/z/wV000C69360AB00"]
  { h with crossData := CrossOracleS15.cd_x64_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_update_smooth", [i64, i64], []), 96)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : x64Isa.Hints := _decH #[
  "XO41171C0E0C1G101F150144040E030E22030E2B030E2C06014404040E030E31030E22030E0E030E2D030E",
  "210007091103030E2634040E131E90000000174I5OI0GGA7M5KF1B701008A74IECI0GG5OM5KF2B38020624",
  "I5O1D2010184I5OXDCI0GGA7M5KF2D38020A00000014YG0YI9YH74I13401014YG0YI9YH74I0400025YG0YI",
  "9YH74IYR3050003J2314YU2307022700emiYeWeWmZWWWuXuWcWaWuWuWiYrYJ0XWaWeYWWaYWYWmXWXWWXWmW",
  "mXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeWYWWWeWWWaWWW00Z+lx/tz+/xy/ytb+h",
  "+h/s/d/b+h/l/lN000259360A00"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208)]

@[expose] def hint_kissat_analyze_reason_side_literals : x64Isa.Hints :=
  let h := _decH #[
  "aG311G170E071F1D181513140144040E030E22030E29030E2706014404040E030E31030E22030E0E030E29",
  "030E22211301032113030221033I39010E121E09030E032104064303030E2311110303030E31220E044304",
  "1637060704063I26033404040E030E31030E22030E0E030E0B430E000E0406030E2113031E1423030E0E13",
  "0E21130E04032103030E2634040E131EN0000000184CHDFF9GL5J8NPPU198010099G4CD7HDFFL5J8NPPU29",
  "3902068FF9GHD4CNPJ8L5PU198010194CXG7HDFF9GL5J8NPPU2939020B4FF9GHD4C0400009NP9GJ8YGO4CH",
  "DFFL5PU0900009FF9GHD4CNPJ8YGOL5PU0900029NP9GJ8YGO4CHDFFL5PU0900009NP9GJ8YGO4CHDFFL5PU0",
  "9000664CYGOFF9GHDZJ9060000BNP9GJ8YGO4CZJ9ZMJHDFFL5PU240B0202DNP9GJ8YGO4CZJ9ZMJZT0HDFFZ",
  "S4L5PU13D0111CNP9GJ8YGO4CZJ9ZMJHDFFL5PUZT00C0000DNP9GJ8YGO4CZJ9ZMJZT0HDFFL5PUa730DaW00",
  "09ENP9GJ8YGO4CZJ9ZMJZT0b37HDFFL5bBIPU13Ee011D4FF9GHD4C0400014FF9GHD4C04000064CYG7YGOFF",
  "9GHD13601044FF9GHD4C0400014FF9GHD4C13401014FF9GHD4C0400025FF9GHD4CdO305000702097M43023",
  "31Z02314X92327K2321C2253XE22701hM51emiamXaYXmaWiWemiWWWjmWWcWkWXufiWdYZiWikWYXmcWcWWWW",
  "zvmmiWmieXmWWiWyWZWYWiWiWcXgrYJ0XWaWmaaWWaYWmWWWXYYaaWWmaWeWeWXWXXWeWWfXWmemaWWmWWWWWW",
  "WXWaXWXWXWeWmWmWWmeWeWmWWWWW00mYWeYYWWYXWgWYWWnXYYWWfYeamamWmWmmaWWammeaeYWaeWYegWWaWm",
  "YWnWmWoamfWfWYeaWamfWaWWW40aWWWWmWWWWaWWWWWWWWmWWWWYWWyXWiZWWaWWYWWWmYWWWWWWiuWWWWWWWW",
  "mWWWWaWXWWWaWWWYWWWW00X+lx/lxx+lxz/h/x/+zzvv//bvlo/o/+/+k/p//s+/ltlx/tk/xlh/xt+/x+z+l+",
  "ho/b/b/xlp/o/b/t//lN000469360AB00"]
  { h with crossData := CrossOracleS15.cd_x64_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_analyze_core : x64Isa.Hints :=
  let h := _decH #[
  "Z123141F0FC11G1202021212020222121302211401042117190204090204090707020I07040706040I0609",
  "04020904072E0I0003010904031222210210190I1103030E2637070E141E1231130E1109030E0404020313",
  "11120203040E040633130E22E00130010044C6U8OBF1G4010824CX5G02000434CX5GXB303000224CX5G020",
  "0011YUG0100022YUG4C0200015Z60Z9IZ89YUG4C14501015Z60Z9IZ89YUG4C0500026Z60Z9IZ89YUG4CZI4",
  "0600025QG4C6U8OBF05000154C6U8OQGBF05000154C6U8OQGBF0500015QG4C6U8OBF05000702097J431230",
  "1L2031YG2031ZF222102250422201YJ51XnWWWmyWWaaeWaaYumaecXaWaqWieYWWWiWWWWbcWfnaaWYWWl/yL",
  "0aWaWWWWYWmWWWWWWWmYWaWWWWWWWWWWWWWWWWWWWWWWXWWWWWWW00YWYWWWnXeeWWWmaXWeXWYWmeWammaWWW",
  "WWWWWWeXYaeerarWmWW00ieWWWWeWWWWWWWYWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00/x/x//+jyllzdk/tz",
  "/dz/x+/l/s+/t/yW+XaZa/lzxtlkXsX+///V0002393600"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 408),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 496),
   (("kissat_analyze_reason_side_literals", [i64], []), 128),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_learn_clause", [i64, i64], [i64]), 1240),
   (("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 80),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 272),
   (("kissat_analyze_failed_literal", [i64], [i64]), 392)]

@[expose] def hint_kissat_analyze : x64Isa.Hints := _decH #[
  "33222421001300101A23070tauXJ080XWY4000d/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1288),
   (("kissat_decision_rate_update", [i64], []), 80)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 408),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 496),
   (("kissat_learn_clause", [i64, i64], [i64]), 1240),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 80),
   (("kissat_decision_rate_update", [i64], []), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
