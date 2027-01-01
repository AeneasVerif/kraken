module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rax, Reg64.rcx, Reg64.r15, Reg64.r12, Reg64.rdx, Reg64.r14,
  Reg64.rbp, Reg64.r13, Reg64.rsi, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r13), (.gpr Reg64.rdi),
  (.flag CondCode.le), (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.r12), (.flag CondCode.c),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.flag CondCode.l), (.gpr Reg64.rbx), (.slot 2 .w64),
  (.slot 6 .w64), (.slot 5 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : x64Isa.Hints :=
  let h := _decH #[
  "bA2021021313040504061718193A31211B1C13141D322303042E3F0F040E1G0113023303063122040E0D4D",
  "170E4302232402020304030604063122078122034D3352172F04040621022202040E272433021103041E3G",
  "0E0G040E13233401020404063122090E0D4D130E03020404063122070E0D4D420D362F11303H020D0E2241",
  "22221302211401042117100204000204000707090B02040B060409060004020004072E090B0301000403P0",
  "0130010000000000000006B4IKJX9KG560XDLX5BM8XBMONX7C2D4B8203D4IKJX9KG560XDLX5BM8XBMONX7C",
  "Y2GXTF33D7DaW8353E4IKJX9KG560XDLX5BM8XBMONX7CY2GXTFY971DEiW8109D4IKJX9KG560XDLX5BM8XBM",
  "O9X7CZE4ZH41DDYW810454IKJX9KG56023E5820014I01000054IKJX9KG5601O58100B4IKJX9KG560XDLX5B",
  "M8XBMONX7C4DO3PB8401E4IKJX9KG560X5BX7CaIDXDLM8XBMONaJOaLP2QFE8220E4IKJX9KG560aIDXDLX5B",
  "M8XBMONaJOaLPX7C13E8105E4IKJX9KG560b3QX5BX7CaIDXDLM8b4FXBMON2OPEYW8203E4IbCOb3QbDPKJX9",
  "KG560XDLX5BM8XBMONX7C2DEEY8200E4IbCOb3QbDPKJX9KG560XDLX5BM8XBMONX7C2D4EY0204HbCO4IKJX9",
  "KG560b3QbDPXDLX5BM8XBMONX7Cb4Fc3RbTG2D3HYmWG220IbCO4IKJX9KG560b3QbDPXDLX5BM8XBMONX7Cb4",
  "Fc3RbTGc531DIcmWG10G14I01000064IKGKJX95X9Ke2F1D6010274IKGKJX95X9Ke2Fe5D07000314I010001",
  "14I01000114I01000324IeV302000P02001XM236212383722487635537132622238R2215O2362223831635",
  "5371326X22371A2265D813031316Z/////V34604120312K2336E42262611431634342267D2218823024226",
  "0S2265XC2225N2312742262310bvuWWWuWWWWgiWpYiiXdZWWZsWpWWWWWcuWikWWWWcuWikWXumZoYdXmWWWu",
  "cWbWcucdcucdWWZiWdmZiWcdWXXWyuvrgqvvwqXeD0aWWXWaWeYWWWWWWWWWWWWXXWWWXWWWXXWWeWWWWWWWYW",
  "WWWWWWWWWWWWWWWWWWWWWaWWWmmWWeWWWWWWWWWWWWW00mYaemmYWaXWqWaWeWWYWWWmmmnWWmWWmmmnaWaeaa",
  "mWXYmbYWYWWWWeeWWeefXeWWmYWWeeeeaaeXWYWWXYYWXWYG0YWWWWWWWWWWWWWWoWXWWWWWWeWWYWWWWWeWWY",
  "WWupXmWZWmWWWWYWWWWeWXWeWXWWWWWZmWaWWXWWXciWWWWWWWeWWW00X//////uXyYf+f+/xtk+/x/ty+t/t/",
  "lt/xl/++++y/+l/++++yt/plps//zw/rx/x////ll//llXyl/+/v//llllttWy/x//zxx/z/wV000960574890", "0"]
  { h with crossData := CrossOracleS19.cd_x64_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 168),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_update_smooth", [i64, i64], []), 144)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : x64Isa.Hints := _decH #[
  "V411C100E00171I1D1G0143030E222B140E2306012B2303030E31220E2411217000000017IIG7ACMGKD4F5",
  "R1B701008IIG7AC4FE0MGKD5R2B4802019IIG7AC4FE0MGKD5RP41B9010324F5R14201017IIG7ACMGKD4F5R",
  "243702018XFBIIG7ACMGKD4F5R1480102020716230A0aWuXnuZWXWZXmiYrYJ0XWmXaaYWWeaWaaWWWW00meW",
  "oYXWXaYWYYWeWW40eWWeXWWWXWWaWWW00Z+/l+xxz/ztv/xx/l/lN00014057400"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_reset_analyzed", [i64], []), 0)]

@[expose] def hint_kissat_analyze_reason_side_literals : x64Isa.Hints :=
  let h := _decH #[
  "ZU311D100E001F1G151B131C0143030E2227140E230601272303030E31220E241122211301032113030221",
  "033830010E121E09030E032107064303030E2311110303030E31220E074304163006000406350706243303",
  "030E31220E07440E0706080E0706030E2113031E1723030E130E21130E04032103030E2634040E131ER000",
  "00001AHGFF9DLBJ5JO4INLPCPJ17A0100BHGFF9D4ID0LBJ5JONLPCPJ274B0201CHGFF9D4ID0LBJ5JONLPCP",
  "JS417C0103AFF9DHG4INLJ5JOLBPCPJ14A0101AHGFF9DLBJ5JO4INLPCPJ243A0201BXI7HGFF9DLBJ5JO4IN",
  "LPCPJ14B01064FF9DHG4I040000BNL9DJ5JOY6Q4IHGFFLBPCPJ0B0000BFF9DHG4INLJ5JOY64LBPCPJ0B000",
  "2ANL9DJ5JOY6Q4IHGFFLBPJ0A0000ANL9DJ5JOY6Q4IHGFFLBPJ0A00066FF9DHG4IY6QZ99060000CNL9DJ5J",
  "OY6Q4IZ99ZCPHGFFLBPJ278C0202FNL9DJ5JOY6Q4IZ99ZCPZJ8HGFFZI7LBPCPJ13F0111CNL9DJOY6Q4IZ99",
  "ZCPHGFFLBPJZJ80C0000F4IHGFF9DLBNLJ5JOY6QZ99ZCPZJ8PCPJZT30FmW0009E4IHGFF9DLBb15NLJOY6QZ",
  "99ZCPZJ8aP0PJ274EaW0221F4IHGFF9DLBb15NLJOY6QZ99ZCPZJ8aP0PJb540FqW00094FF9DHG4I0400014F",
  "F9DHG4I0400005FF9DHG4IY6Q13501016FF9DHG4IY64Y6Q0600024FF9DHG4I0400014FF9DHG4I13401014F",
  "F9DHG4I0400025FF9DHG4Id8305000F02001M632B352318YC433330C042C02B2423338230C022C0N230C62",
  "2C0022C0E2342722B222235022B2ZI22811gJ51emiamXaYXmYXmXYXmWWWXsWcdWkWhWXumxWZZmWmiXmXmWW",
  "WdkiaZWaZYWiWuyXmWmXmucXgrYJ0XWaWmaaWWWYWmWWWWeemnWWammeWWWeeYWWYeeaYaXWWaWWWWWWWWWXWW",
  "WeWoYXWWaYWYYWWWWW00mYWeYYWWYXWeWeWYaaeemWYeeaWYWaaXWWXaaYXYWmXYWWoYmWXWaWmaeaWfXWmWoX",
  "WXXWaWWW40aWWWWmWWWWmWWWWWWWWYWWXWcWeZWuWXWWWmWWaWmWWWWWZcWWWWWWWWaWWaWmWWWmWYWWWW00X+",
  "lx/lxx+lxz/l/l/xttdkl/xllt/x/pty//zttxzx+/zxt+xw/+z/t+/tlt/jz+/+xy/zz/t//lN00066057489",
  "00"]
  { h with crossData := CrossOracleS19.cd_x64_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_analyze_core : x64Isa.Hints :=
  let h := _decH #[
  "YM23141F0FC11D1202021212020222121302211401042117100204000204000707090B02040B0604090600",
  "04020004072E090B0301000403122221021231130E110003040E0402041411120203040E040633130E1242",
  "32D00130010000000000000000000000044I6R8OBF1D4010824IX5D02000434IX5DXB303000224IX5D0200",
  "011YUD0100035QD4I6R8OBF05000154I6R8OQDBF05000154I6R8OQDBF0500015QD4I6R8OBF05000702001L",
  "4313302J2052YG2052Y8223102260422300ZYiecaWXXuWWeemWeebnWWieYWWWiWWWWbcWfnaaWYWWl/yL0eX",
  "WWmeWWWWaXWWWWWWWWWWWWWWWWWWWWWWWWWWXWWWWWWW00aWmWeaWWXYYmmWWXWeYWammaWWWWWWWWWeXYaeer",
  "arWmWW00umWWWWWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00d/t+//lt//yxu+/u+z/lx/s+/t/yW+Xa/a/lzx",
  "tlkXsX+///V0002305700"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 440),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 552),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 456),
   (("kissat_analyze_reason_side_literals", [i64], []), 192),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_learn_clause", [i64, i64], [i64]), 1368),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 384),
   (("kissat_analyze_failed_literal", [i64], [i64]), 464)]

@[expose] def hint_kissat_analyze : x64Isa.Hints := _decH #[
  "332224220013001000000001A23010tauXJ080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1416),
   (("kissat_decision_rate_update", [i64], []), 128)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 168),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 440),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 552),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 456),
   (("kissat_learn_clause", [i64, i64], [i64]), 1368),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128),
   (("kissat_decision_rate_update", [i64], []), 128)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
