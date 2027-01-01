module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS15

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rax, Reg64.r9, Reg64.rcx, Reg64.rbx, Reg64.rdi, Reg64.rdx, Reg64.rsi,
  Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r9), (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.nc),
  (.flag CondCode.z), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 2 .w64), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.gpr Reg64.rbp), (.gpr Reg64.rbx), (.slot 5 .w64),
  (.slot 1 .w64), (.slot 0 .w64), (.slot 6 .w64), (.slot 3 .w64), (.slot 4 .w64),
  (.slot 7 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_literal : x64Isa.Hints := _decH #[
  "I40111213230202242105063725181675121450012001000000000000000300000025495ACBH3P105I004A",
  "230002321X12220H22320ZnsgdcuqcZmiuwL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00X///++//z/ll",
  "nz//V0003000"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : x64Isa.Hints :=
  let h := _decH #[
  "ZJ3517120A01261C093D060D010617020A041E13101F1G21320202062202042915092A0411061731520607",
  "060F020F45272201040E02020E22060232060202060F0F1211181A1923191E111G10633F0202042A070609",
  "072506211E0504200G53065A19111F1C2302022421050637251816751214I001200100000000544H6IICND",
  "04A00144H6IICND2FE4A21184HICJJVKX43X606IND1A8c4100C4HICJJV8VKX43X606INDXAGX2EX8F2A1Ci4",
  "220D4HICJJV8VKX43X606INDXAGX2EX8FXC11ADai41057Y7A4H6IICNDJJVK07XK0009Y7A4HICJJVKX43X60",
  "6IND129i810454H6IICNDYPF05Q00164H6IICNDYPFYQE06Q00164H6IICNDYPFZ4106Q00314H59E1G010500",
  "B4Ha0La28a2KZQM6Ia5BZSNICNDZUO69E1G03Bn06X01C4Ha0La28a2KZQM6Ia5BZSNICNDZUOaL359E1G0CYn",
  "0504Ib39aK04Ha0La28a2KZQM6Ia5BZSNICNDaL3aJGaQFZUOb0AaHE11IYsa01040120010554Hc0Ac6FcB3c",
  "J105I00A02045R2356G4307315a223053234348320367376331B2264B226382266922170dZiqkjneidWvnr",
  "gWWWWWWWcWcWiWZWygrjgqWWZmZWcXnmWWZzmWWiYucWygrWYWkfn40aWWWWWWnXWmWWWWWWWYWWWWWWWWWanW",
  "WWaWWeYWmWWWeeWWWW00XXWWYWmmgYWWWWWWYWWWWqWemoeeWWWWWWXWeWeWWYYWYemWXYYWaXWeWWWaanWYW9",
  "0aWWWmWWWWeWWWWWWWWWWYWYWWWXWiWWWWWWWXmXWWWWWWWWimWWaWeYWiWWWWiceW00Z///zz//x++/Zx////",
  "//v///+t/k+vll//////z/l/lz/xx/vkl/zvv/tz/l///tsj/v/D00086489ABC00"]
  { h with crossData := CrossOracleS15.cd_x64_kissat_analyze_reason }
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lV0000000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : x64Isa.Hints :=
  let h := _decH #[
  "Z7421C0G323105074F110432024703042239094703041206161H04323A093906030D020622220627021206",
  "182443310030070236090802330622471108540A041C3A0C060104020D0225020F0F37010238091218150A",
  "310132020402010433052203030204330549K001200100000000076J4EAC8A8KBG5G1B7Y111286J4EQFAC5",
  "G8KBGMB138aL11096J4EQFAC5G8KBGMBS12329aL232A6J4EQFAC5G8KBGMBS1XB213AqL11494EXVHAC8KBG6",
  "JQF5GMB1D9l011094EQFACXVH6J5G8KBGMB323D9fI372AXVHAC4E8KBG6JQF5GMBYJD0A/0001A4EXVHAC8KB",
  "G6JQF5GMBYJD0A/000385GMB4E8KBGXVHQF6J2DM8c32109XVHAC4E8KBG6JQF5GMB432989l04F1AXVHAC4E8",
  "KBG6JQF5GMBZ633298A/037285GMB4E8KBGXVHa3MQF128a3111Aa4N8KBGQFXVHa2D4Ea3M5GMB1CAv911485",
  "GMB4E828KBGXVHa3M08300165GMB4E8A8KBG06300114E01000234EbM8bI9123410054EbM8bI95Gc612325C",
  "21J040B70A57230132270123162232112323XI2210XK42122300222134111331R233522230922219223002",
  "341X322105225342270B22320ykXuWXuWddXgXuXuXWWWkWW/atWWZmkkWXWmmcZeWkkWmWWldWdpmtWZt50YW",
  "WYYWWaWWWmWaWWeWWaWWWXWWYWWWWmaWmmXWWWWWmXWWWWWaWWWW00aXWaXXWWYWWWeWYWaaWYYWXWWmWXWWYW",
  "WYWeeWmWWYaeemWXWWYWXeW00cWueWuWZYWWWuWwWYWWcWWZWZWWXmccWWWXWWaWWccWmWWZZWXnmpWXo00///",
  "ty/tzz//x///l/x/pp/xx/z/+kZr//x//v/ld+f//xtdc//zl/x/yl/V00056489ABC00"]
  { h with crossData := CrossOracleS15.cd_x64_kissat_large_on_the_fly_strengthen }
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : x64Isa.Hints :=
  let h := _decH #[
  "YO4E180C331007223D070947051206250511130G5D42040800083202390909063117020601050206222206",
  "2702120618080202923A3A12150F5319063202020617090637120637160909090909190917171207021207",
  "0202B5G001200100000000056F4H5C8EBC2GD5523001G0011084HA86FH0F35C8EBC2G28XK23194HA86FH0F",
  "35C8EBCK21G9fK11694HXJDXDG8EBCX6DX5G6F5C129l0100C4HXJDXDG8EBCX6DX5G6F5CY79XR0XC312CXl0",
  "10594HXJDXDG8EBCX6DX5G6F5C09l000194HXJDXDG8EBCX6DX5G6F5C09l000194HXJDXDG8EBCX6DX5G6F5C",
  "09l000484HXJDXDG8EBCZHKX6DX5G08d000164HXJDXDG8EBCZHK196X010374HXJDXDG8EBCZHKa69127X010",
  "084HZHKBCa69a43XJDXDG8E118210484HXJDXDGb798EBCZH2ZHK08c000506086097045ZV2301M230182230",
  "XV22101cL51dgruWaWoeWWdWZmYXumlmqyznvXWYYWujWWWbmZpmllomWWdmkWt50XWaWWWWmeWaeWWWWYWWWW",
  "WWWWmYYWXWaWWWWWWWWWaamYWWW00aWWWWWmYamWWeaaYamYWWXWWWWWWWWeXXWWoYeXWWWWWWbYYeXWYW00YW",
  "eXWWmWaWWXmWieWWWWWaWWmWWWWmfnWdZmWWWXmcWn00dt////+/xs//dlptxsXx//z////////dzy/+fvlz//",
  "v///rvxlz/x/V00016489ABC00"]
  { h with crossData := CrossOracleS15.cd_x64_kissat_binary_on_the_fly_strengthen }
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_on_the_fly_subsume : x64Isa.Hints := _decH #[
  "V570512281700100031010017110701311701120702410701311709080601085000000030000001449C25A",
  "830440031490100014C25AF8830460000hmXZmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWXW50Xm",
  "WWWWWcWWYiWY00Z/+c//t//lx/+z//z/L0000000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : x64Isa.Hints :=
  let h := _decH #[
  "a9851A02240A3A19111F1328020224210506072509166502148A19111F1328020224210506272509166502",
  "147202051D19111E101G231F553C080804273502051A011208070824061508080519051607051221170A1A",
  "0A38080A1711070121170112070248070828170A0106080102151607051221170A1A0A32020A1712070212",
  "0702020C2715021502I0012001000000000000000014H1F1010214H01000554HNATFX28XA105G00854HY6A",
  "YCFYH8YP105G00324HZLF02000224Ha201C2011014H01000094Ha20ZMMZUNZS9a73ZQDa4Ga0E32F190302A",
  "aDF4Ha20ZMMZUNZS9a73ZQDa4Ga0E221A0204F4HZMMb21b2Lb42aDFa20ZUNZS9a73ZQDa4Ga0Eb1OaJC18Fu",
  "W010614H01000634HbP2bI903000214H01000144HbP2bI9bS104800414H01000N02045N2081aL2331N2343",
  "Q22142A3633773223053107823622225020128236222250201223815227732396123560632230531018236",
  "22225020112277122363221342265YL6322305310182362222502010223632213422650YWWWWWWWYWfXvXj",
  "WaWWWWYuXdWaYuXadabqWmWWaXWWWmZnmkcsrgmWccvXpiecZWvnrguccvXpiecWZccrhWipgL0mWWWmWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWWWWWWXWmmWWWWWWWWWWWXWmmWWWWWXWeW00YWeWWeXY",
  "WWYWgemWWaaWaWWmaWaeWWeXfYWeeoWmWaaYaWmWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWWmaW00auWaWWW",
  "WWWWeWWWWWeWWpWWmWWWWWWWWWWWWWaWWWWWWWWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWW00dt//x/l//lzx//",
  "x/hk///nt/t/+/t/tl//lzjx/lkh+//ntxt+////t///xt/+/llZx//////xt/+/lill///+lt/V000A6489AB",
  "C00"]
  { h with crossData := CrossOracleS15.cd_x64_kissat_deduce_first_uip_clause }
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 128),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 408),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 376)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
