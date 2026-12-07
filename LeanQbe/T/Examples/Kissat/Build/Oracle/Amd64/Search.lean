module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS81
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS82

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.rdx, Reg64.rcx, Reg64.rsi,
  Reg64.r15, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.rsi),
  (.gpr Reg64.rdx), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.r14),
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.gpr Reg64.rcx), (.slot 1 .w64), (.gpr Reg64.r15),
  (.slot 2 .w64), (.gpr Reg64.r9), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : x64Isa.Hints :=
  let h := _decH #[
  "XD302112110120111011131415005106073008090607302000310110110101160A60002011001010215110",
  "101111B00160010000000000000000000000814B191010044BU5Q3S4296402042XG94B0200002XG94B0200",
  "032XG94B02000714B01000014B01000202001YD20231XL51aoefZamWcWifYeeWaXmXpWZmZmgoecWfJ0mWWW",
  "WWYWWWWWWaWYWWWWWWWW00faoWafWqeYmWWXXgfeWgaYWXaXWaoeqY40emWmWWWWWW00/////jsx/tj+dlw///",
  "zzZil/htvdytz/sxkdxN0000302400"]
  { h with crossData := CrossOracleS81.cd_x64_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1688),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 552),
   (("kissat_compact", [i64], [i64]), 1112),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64),
   (("kissat_probe", [i64, .bool], [i64]), 1400)]

@[expose] def hint_kissat_simplify : x64Isa.Hints := _decH #[
  "O5016112021151C140050060731060710060720112010060690016001000000000000000024B6502000124",
  "B6D02000414B01000114B01000044BL5NCP4164010714B010004020014231542303022300pWWuWmZmZubei",
  "uWaC0YWmYWYWWWYWWWX10aYXWfXaXaWmWnWmWG0mWeWWWWWW00/vtxz/bytyt+/+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_probe", [i64, .bool], [i64]), 1400),
   (("kissat_eliminate", [i64, .bool], [i64]), 1640)]

@[expose] def hint_kissat_search : x64Isa.Hints :=
  let h := _decH #[
  "a53120360720203607110010621101262C0A060C0A301606150606201C0C06060C2020P041110111060110",
  "0C1A061100111C0A0C1C0A0C1011160710040C080501011A012121013A013A16070606060605050A0A260C",
  "0A071106163031060A0E0909401607260017310006001A160600050C040050060731060710060731001111",
  "0606110040U0016001000000000000000014B01000114B01000314B01000114B01000614B1C1010224BXKC",
  "162010114B01000114B01000114B01000114B39E21030314B39E2103035Z89Z9EZA24BZI60500045Z89Z9E",
  "ZA24BZI61C501124ZA24BZ9EZ8904000344BZA2Z9EZ891A401008ZA24BZ9EZ89aIFaJ5aHCaG40800027ZA2",
  "4BZ9EZ89aIFaJ5aHC14701017ZA24BZ9EZ89aIFaQ4aJ516701007ZA24BZ9EZ89aIFaQ4aJ50700054Z89Z9E",
  "ZA24B16401005Z89Z9EZA24BbH526C502054Z89Z9EZA24B0400024Z89Z9EZA24B0400024Z89Z9EZA24B040",
  "00444BZ89Z9EZA20400034Z89Z9EZA24B0400007Z89Z9EZA24Bd75d8Cd94167010D02001bI230642260X02",
  "3219433531606073253261343073350427025354313307020130230362307123031e251mWWYWWcWaWyW+WW",
  "emWXnWcYaiWYXmnoWWWWWWWWWWWWWWnaXXaWWeeaWm////+mgXmXcWfmWjeXXgqWmWyuuZp30aWmWmWWaYaWWW",
  "WWWWWWWWWWWYeWmWmaWYYYWWWWWWWWWWWWWWWWWWWWXWaWWWWWWYWWWWWWWWaWWWWW80XWqWWebWYefWfWaYXY",
  "XeYaWeeWYaWXWWXaYeWWYWbXXWoXafWWebWmoffXWWWWWWmYWWeWYXXWYmWWWXbYXXWea40aWYWXWWWWWWWWWX",
  "WWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWWmWWWWWWWWWWWWWW00X/z+d/tln/vlb/b/tvyxylv",
  "t/ll/xt/z/+ztvldhxtrzzkxztjttln++xjjz/////+/x//l/xzz/u////znxzz/ltN00044024800"]
  { h with crossData := CrossOracleS82.cd_x64_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_lucky", [i64], [i64]), 1688),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_restart", [i64], []), 264),
   (("kissat_reorder_impl", [i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1240),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1672),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1352)]

@[expose] def hint_kissat_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101060706070606060807050C04111003110100063116061G011C110630016001000000009542OHPBT",
  "D9F165010602021K4307329020035231AI22A1522920aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0Xeo0",
  "0l/z+//t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1096),
   (("kissat_preprocess", [i64], [i64]), 1720),
   (("kissat_search", [i64], [i64]), 1768),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1816)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1688),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 552),
   (("kissat_compact", [i64], [i64]), 1112),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64),
   (("kissat_probe", [i64, .bool], [i64]), 1400),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_eliminate", [i64, .bool], [i64]), 1640),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_restart", [i64], []), 264),
   (("kissat_reorder_impl", [i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1240),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1352),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1096),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
