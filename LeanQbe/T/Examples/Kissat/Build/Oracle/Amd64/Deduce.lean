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
  (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 2 .w64), (.gpr Reg64.r12), (.gpr Reg64.r13),
  (.gpr Reg64.rbp), (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r15), (.slot 6 .w64),
  (.slot 3 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 5 .w64),
  (.slot 9 .w64), (.slot 1 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_literal : x64Isa.Hints := _decH #[
  "I40111213230202242105063725181675121450012001000000000000000300000025495ACBH3P105I004A",
  "230002321X12220H22320ZnsgdcuqcZmiuwL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00X///++//z/ll",
  "nz//V0003000"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : x64Isa.Hints :=
  let h := _decH #[
  "a03517120A012613003C060C0106170D0D041E1A1F1G32310101060206210114020620150206002H040206",
  "1731520607060F020F45272201040D02020D22060232060202060F0F121H11181G2A1D121E1A1F613F0202",
  "042A070106060D070106250106062E1205042A01060A01065A13111C1G2F02022421050637251816751214",
  "G0012001000000005449NC6II3046001449I3NC6I2FD4C211849I3JBVDX4AX6FNC6I1H8c4100A49I3JBVDX",
  "4AX6FNC6IX2EX8G2H2Ac42287YCH49I3NC6IJBVD07XO0009YCH49I3JBVDX4AX6FNC6I129i8104549NC6II3",
  "YUF05M001649NC6II3YUFYVD06M001649NC6II3YUFZ9106M0031495DJEKB10500B49a5La7GZVMNC6IaA8aA",
  "Na1HI3a3O6DJEKB1BXG6X08IbADaPB49a5La7GZVMNC6IaA8aANa1HI3aQ1aOKaVFa3Ob5AaMJ1EIYqc010501",
  "200105549c8AcECcJFcR105I00PS2364F2322YQ430531004250201XK2371323562A384393331346327V222",
  "7C224852262322294433132604331326322146433134604331346122131221402212222131221402212222",
  "1312214022120kcveyxYmukXpZgqWWWWWWWXmXmWcWWWcXurgwreWWdWcWiZZWWWdxWWXmWsWfmWkgrWYWkfn4",
  "0aWXWWWaaWeWeWWWWWWWWaXWXWWWeeWfYWWWaWWmWeWYWWWWeeWWWW00YYWWaXXWqaWWWWWWWYWWmbWYYeaoam",
  "mWWWWWWYWmWmWWaaWanWWYYeWfWamXaWWWaanWYW90eWWXWWWWWmWWWWWWWWWWWmWmWWWWWYWyWWWWWWWZWZWW",
  "WWWWWWvWWWmWYWWmWdWWWWiceW00d///xx//tzz+dt///////v/+lr/xvlovo+///////x+/+/x/tt/oy//xvd",
  "/b/o/yt///tsj/v/D000A6789ABC00"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_analyze_reason }
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lV0000000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : x64Isa.Hints :=
  let h := _decH #[
  "ZB421G0E323105074C1304320247010422390947020601040206161F04323A093906030D02062222062702",
  "120618244230093307020601360A0801020622471108540A041G3A0G060104020D0225020C0C3701023809",
  "1218150A310132020402010433052203030204330549I001200100000000076P4HAG8A8QBE5E1B7Y111286",
  "P4HQCAG5E8QBEMB118aL11096P4HQCAG5E8QBEMBS32129aL23794HY0F8QBE6PQCAG5EMB1D9jG11094HQCAG",
  "Y0F6P5E8QBEMB323D9fI372AY0F4H8QBE6PQCAG5EMBYKD0AzG001A4HY0F8QBE6PQCAG5EMBYKD0AzG00385E",
  "MB4H8QBEY0FQC6P2DJ8c32109Y0F4H8QBE6PQCAG5EMB421A89jG4F485EMB4H8QBEY0Fa3JQC128a3111Aa4K",
  "8QBEQCY0Fa2D4Ha3J5EMB1GAv911485EMB4H828QBEY0Fa3J08300165EMB4H8A8QBE06300114H01000234Hb",
  "M8bI9123410054HbM8bI95Ec612325C21K040B60A57230132260123142232112323XL2210XK42122300222",
  "134111331G2336D233622230922219223002341X322105226342260B22320XuyZmWZmWkkYqZmZmYWWWyWX+",
  "fkWWkWZpmWeaaXmwWZpmaWWWldWdpmtWZt50aWWaaWWeWWXWWeWWmWWeWWWYWWaWWWWaXWaaWeWWWWYWeWWWWW",
  "aWWWW00eYWeYYWWaWWWmWaWeeWaaWYWXWWYeWWmWWmYYWaWWWnXaamWXWWYWXeW00iXmmXmWcbWWXuXyWaWWkW",
  "WcWcWWdWXnuWWWeWXWWXnuaWWWZZmXnmpWXo00X///lv/lxx//t//+//t/dd/tt/x/yukvl/+//+lxv/ol/+zy",
  "po//zl/x/yl/V00056789ABC00"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_large_on_the_fly_strengthen }
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : x64Isa.Hints :=
  let h := _decH #[
  "YS4H180G311907223D07020603470206050206250511130E5D420408000832023909090631170206010502",
  "062222062702120618080202923A3A12150C53190632020206170906371206371609090909091909171712",
  "070212070202B5F001200100000000056C4F5G8HBG2ED5523001E001108F14FA86CH95G8HBG2E28X923994",
  "FXMDXGE8HBGX9DX8E6C5G129l0100C4FXMDXGE8HBGX9DX8E6C5GYA9XU0XF312CXl010594FXMDXGE8HBGX9D",
  "X8E6C5G09l000194FXMDXGE8HBGX9DX8E6C5G09l000194FXMDXGE8HBGX9DX8E6C5G09l000484FXMDXGE8HB",
  "GZKQX9DX8E08d000164FXMDXGE8HBGZKQ196X010374FXMDXGE8HBGZKQa99127X010084FZKQBGa99a73XMDX",
  "GE8H118210484FXMDXGEbA98HBGZK2ZKQ08c000506084096075a62301M230182230XV22101cS51zgtWWmYf",
  "WWWyWkWedYX+YppsdaaWeeZXqWWWsWkkXz+gWWWZuWkWt50aWmWWWYXWWnWWWWWeWWWWWWWYWeeWaWmWWWWWWW",
  "WWnYWWmWWW00mWWWWYWeoWWXWmmeoWeWWaWWWWWWWXWaaWYefWaWWWWWWqenaWfWYW00eXWaWYWWmWWcWXnWWW",
  "WWWmWYWWWWYXcbWykWWWWWuWdWn00+/////x/kx/yz+k/kudl//t///////y/tp/vdb/t//d//+tcyt/b/x/V0",
  "0016789ABC00"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_binary_on_the_fly_strengthen }
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_on_the_fly_subsume : x64Isa.Hints := _decH #[
  "V570512281700100031010017110701311701120702410701311709080601085000000030000001449C25A",
  "830440031490100014C25AF8830460000hmXZmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWXW50Xm",
  "WWWWWcWWYiWY00Z/+c//t//lx/+z//z/L0000000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : x64Isa.Hints :=
  let h := _decH #[
  "aE851A02240A3A19111C1328020224210506072509166502148A19111C1328020224210506272509166502",
  "14720A051E13111G181H201255012C08080427350A051A091A020702240706071507080805170105160705",
  "122A17091909380809171807082817081207024807082817090A06080A0217051607051221170A1A0A3202",
  "0A17120702120702020C15021502H0012001000000000000000014F1C1010214F01000554FNATCX28XA105",
  "G00854FY6AYCCYH8YP105G00324FZLC02000224Fa2J1C2011014F010000B4Fa2JZMKZUNZS3ZSPa70a7BZQE",
  "a4Ha0G3A29B0306I4FZMKb29b2Lb4Ab4IaG1a2JZUNZS3ZSPa70a7BZQEa4Ha0Gb1OaJC12IcWW010A14F0100",
  "0634FbT2bM103000214F01000144FbT2bM1c0A04800514F01000Q02075N2081bA234128322334353310Q22",
  "1526385396303623660825823020122228258230201222E2219623A4123740230312266282302582012221",
  "2269122583221442247YL23031226628230258201222022583221442247XN22130aWWWWWWYWfXvXjWaWWWW",
  "WhWayWmhWamymsmYWWWWeWXWWWmZnmicsrgmWccvXpiecZWvnrguccvXpiecWZccrhWipgL0XWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWWWWWWXWmmWWWWWWWWWWWXWmmWWWWWXWeW00aWWWeXYW",
  "WYWgenWWWmmWmWYWmWnWWXWbaeYaYmqgWmWaaYaWmWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWWmaW00auWaW",
  "WWWWWWXWWWWWXWWYiWYWWWWWWWWWWWWWWWWaWWWWWWWWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWW00ll//t///l",
  "zx//x/hkz//+c/+//x+/+z//z/rtlxtw+ph+//ntxt+////t///xt/+/llZx//////xt/+/lill///+lt/V000",
  "B5789AB00"]
  { h with crossData := CrossOracleS17.cd_x64_kissat_deduce_first_uip_clause }
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 144),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 424),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 392)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
