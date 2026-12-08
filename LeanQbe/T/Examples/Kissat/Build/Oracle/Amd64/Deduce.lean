module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS17

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rax, Reg64.r9, Reg64.rcx, Reg64.rdx, Reg64.rdi, Reg64.rsi, Reg64.rbx,
  Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r9), (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.nc),
  (.flag CondCode.z), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 2 .w64), (.gpr Reg64.rbx), (.gpr Reg64.r12),
  (.gpr Reg64.r13), (.gpr Reg64.rbp), (.gpr Reg64.r14), (.gpr Reg64.r15), (.slot 5 .w64),
  (.slot 1 .w64), (.slot 3 .w64), (.slot 7 .w64), (.slot 6 .w64), (.slot 4 .w64),
  (.slot 8 .w64), (.slot 0 .w64), (.slot 9 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_literal : x64Isa.Hints := _decH #[
  "I40111213230202242105063725181675121450012001000000000000000300000025495ACBH3P105I004A",
  "230002321X12220H22320ZnsgdcuqcZmiuwL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00X///++//z/ll",
  "nz//V0003000"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : x64Isa.Hints :=
  let h := _decH #[
  "a93517120A01261C033D060D0106170E0E041F111A1G32330303060206230314020620150206002H040206",
  "1704003383838352040633520607060G020G45272201040E02020E22060232060202060G0G121H11181G2A",
  "1E121F1A1361330202042A070106060E070106250106062F1205042A01060A01065A13111D1G2C02022421",
  "050637251816751214H0012001000000005449ND6IIC046001449ICND6I2GE4C211849ICJJVEX41X6AND6I",
  "1H8c4100A49ICJJVEX41X6AND6IX2FX8G2H2Ac42287YCH49ICND6IJJVE07XO0009YCH49ICJJVEX41X6AND6",
  "I129i8102AYCH49ICJJVEX41X6AYF0ND6I12Au8105549ND6IICa7G05M001649ND6IICa7Ga8E06M001649ND",
  "6IICa7GaI106M0031495EBFKJ10500B49bELbGGb8MND6IbJ8bJNbAHICbCO6EBFKJ1BXG6X08IcJEc2J49bEL",
  "bGGb8MND6IbJ8bJNbAHICc31c1Kc83bCOcEAbVB1FIYqc010501200105549dHAdNDdSCe4105I00PS2354F23",
  "10aD230502250XK2361323462A374383321336310V2226C224752261322284432131604321316322136432",
  "1336043213361221212213022112221212213022112221212213022110yjonvsbXmyZccreWWWWWWWZWZWWi",
  "WWWiZngrrgmWWkWiWuccWWWlsWZzxzxzxzmWWXmWsWfmWkgrWYWkfn40eWYWWWeeWmWmWWWWWWWWeYWYWWWmmW",
  "oaWWbWWWWWWWWXaaWWmWeWYWWWWeeWWWW00aaWWeYYXeeWWWWWWWaWXWgWaamfafXWWWWWWWaXWXWWWeeWfYWW",
  "YmWWWWWWWWoYeWfWamXaWWWaanWYW90mWWYWWWWXWWWWWWWWWWWXWXWWWWWWaXuWWWWWWWcWcWWWWWWWXoWWiu",
  "iuiuimWWWmWYWWmWdWWWWiceW00l///tt//lxxyll///////p/y/h/to/bpbz///////tz/z/t/ll/bv//ul//",
  "/////+hvd/b/o/yt///tsj/v/D00096789ABC00"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_analyze_reason }
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lV0000000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : x64Isa.Hints :=
  let h := _decH #[
  "ZB421G0F323105074D1304320247010422390947020601040206161C04323A093906030E02062222062702",
  "120618244230093307020601360A0801020622471108540A041G3A0G060104020E0225020D0D3701023809",
  "1218150A310132020402010433052203030204330549I001200100000000076J4HAG8A8PBF5F1B7Y111286",
  "J4HQDAG5F8PBFMB118aL11096J4HQDAG5F8PBFMBS32129aL23794HY0C8PBF6JQDAG5FMB1E9jG11094HQDAG",
  "Y0C6J5F8PBFMB323E9fI372AY0C4H8PBF6JQDAG5FMBYKE0AzG001A4HY0C8PBF6JQDAG5FMBYKE0AzG00385F",
  "MB4H8PBFY0CQD6J2EK8c32109Y0C4H8PBF6JQDAG5FMB421A89jG4F485FMB4H8PBFY0Ca3KQD128a3111Aa4N",
  "8PBFQDY0Ca2E4Ha3K5FMB1GAv911485FMB4H828PBFY0Ca3K08300165FMB4H8A8PBF06300114H01000234Hb",
  "M8bI9123410054HbM8bI95Fc612325C21K040B60A57230132260123142232112323XL2210XK42122300222",
  "134111331G2336D233622230922219223002341X322105226342260B22320XuyZmWZmWkkYqZmZmYWWWyWX+",
  "fkWWkWZpmWeaaXmwWZpmaWWWldWdpmtWZt50aWWaaWWeWWXWWeWWmWWeWWWYWWaWWWWaXWaaWeWWWWYWeWWWWW",
  "aWWWW00eYWeYYWWaWWWmWaWeeWaaWYWXWWYeWWmWWmYYWaWWWnXaamWXWWYWXeW00iXmmXmWcbWWXuXyWaWWkW",
  "WcWcWWdWXnuWWWeWXWWXnuaWWWZZmXnmpWXo00X///lv/lxx//t//+//t/dd/tt/x/yukvl/+//+lxv/ol/+zy",
  "po//zl/x/yl/V00056789ABC00"]
  { h with crossData := CrossOracleS17.cd_x64_kissat_large_on_the_fly_strengthen }
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 200),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 344),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : x64Isa.Hints :=
  let h := _decH #[
  "YS4H180G311907223E07020603470206050206250511130F5E420408000832023909090631170206010502",
  "062222062702120618080202923A3A12150D53190632020206170906371206371609090909091909171712",
  "070212070202B5F001200100000000056D4C5G8HBG2FE5523001F001108F14CA86DH95G8HBG2F28X923994",
  "CXMEXGF8HBGX9EX8F6D5G129l0100C4CXMEXGF8HBGX9EX8F6D5GYA9XU0XF312CXl010594CXMEXGF8HBGX9E",
  "X8F6D5G09l000194CXMEXGF8HBGX9EX8F6D5G09l000194CXMEXGF8HBGX9EX8F6D5G09l000484CXMEXGF8HB",
  "GZKPX9EX8F08d000164CXMEXGF8HBGZKP196X010374CXMEXGF8HBGZKPa99127X010084CZKPBGa99a73XMEX",
  "GF8H118210484CXMEXGFbA98HBGZK2ZKP08c000506084096075a62301M230182230XV22101cS51zgtWWmYf",
  "WWWyWkWedYX+YppsdaaWeeZXqWWWsWkkXz+gWWWZuWkWt50aWmWWWYXWWnWWWWWeWWWWWWWYWeeWaWmWWWWWWW",
  "WWnYWWmWWW00mWWWWYWeoWWXWmmeoWeWWaWWWWWWWXWaaWYefWaWWWWWWqenaWfWYW00eXWaWYWWmWWcWXnWWW",
  "WWWmWYWWWWYXcbWykWWWWWuWdWn00+/////x/kx/yz+k/kudl//t///////y/tp/vdb/t//d//+tcyt/b/x/V0",
  "0016789ABC00"]
  { h with crossData := CrossOracleS17.cd_x64_kissat_binary_on_the_fly_strengthen }
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 200),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 344),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_on_the_fly_subsume : x64Isa.Hints := _decH #[
  "V570512281700100031010017110701311701120702410701311709080601085000000030000001449C25A",
  "830440031490100014C25AF8830460000hmXZmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWXW50Xm",
  "WWWWWcWWYiWY00Z/+c//t//lx/+z//z/L0000000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : x64Isa.Hints :=
  let h := _decH #[
  "aE851A02240A3A19111D1328020224210506072509166502148A19111D1328020224210506272509166502",
  "14720H051G101113181D2A1255092108080427350H051H0A1H020702240706071507080F05170105160705",
  "1228170A1A0A39090A171807082817081207024A070A2A170908060A080217051607051221170818083202",
  "0817120702120702020115021502H0012001000000000000000014C1D1010214C01000554CNATDX28XA105",
  "G00854CY6AYCDYH8YP105G00324CZLD02000224Ca2I112011014C01000094Ca2IZMMZULZS0a7NZQGa4Da03",
  "3H2F90306F4CZMMb2Ab2Ob4HaG9a2IZULZS0a7NZQGa4Da03b1QaJ112FuW010A14C01000634CbT2bM103000",
  "214C01000144CbT2bM1c0804800514C01000L02075N2081bA236126346354373I2214722672C39A3863153",
  "323203037A2682512232022302A268251223202230E2219823A40631533232048251268223202122691226",
  "832216YQ6315332320482512682232020226832216XS22150aWWWWWWYWfXvXjWaWWWWWhWayWmhWamymsmYW",
  "WWWeWXWWWmZnmicsrgmWccvXpiecZWvnrguccvXpiecWZccrhWipgL0XWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWXWWWWWWXWmmWWWWWWWWWWWXWmmWWWWWXWeW00aWWWeXYWWYWgenWWWmmWmWYWm",
  "WnWWXWbaeYaYmqgWmWaaYaWmWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWWmaW00auWaWWWWWWWXWWWWWXWWYi",
  "WYWWWWWWWWWWWWWWWWaWWWWWWWWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWW00ll//t///lzx//x/hkz//+c/+//",
  "x+/+z//z/rtlxtw+ph+//ntxt+////t///xt/+/llZx//////xt/+/lill///+lt/V000B5789AB00"]
  { h with crossData := CrossOracleS17.cd_x64_kissat_deduce_first_uip_clause }
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 128),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 440),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 408)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 200),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 344),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
