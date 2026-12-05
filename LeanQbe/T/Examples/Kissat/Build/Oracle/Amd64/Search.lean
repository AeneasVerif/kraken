module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS62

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
  (.gpr Reg64.rdx), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.rcx),
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.gpr Reg64.r14), (.slot 1 .w64), (.gpr Reg64.r15),
  (.slot 2 .w64), (.slot 3 .w64), (.gpr Reg64.r9), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : x64Isa.Hints :=
  let h := _decH #[
  "XD302112110120111011131415005106073008090607302000310110110101160A60002011001010215110",
  "101111800160010814B1C1010044BU5Q3S4296402042XGC4B0200002XGC4B0200032XGC4B02000714B0100",
  "0014B01000202001YD20231XL51aoefZamWcWifYeeWaXmXpWZmZmgoecWfJ0mWWWWWYWWWWWWaWYWWWWWWWW0",
  "0faoWafWqeYmWWXXgfeWgaYWXaXWaoeqY40emWmWWWWWW00Z////jsx/tj+dlw///zzZil/htvdytz/sxkdxN0",
  "000302400"]
  { h with crossData := CrossOracleS62.cd_x64_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1640),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64),
   (("kissat_probe", [i64, .bool], [i64]), 1352)]

@[expose] def hint_kissat_simplify : x64Isa.Hints := _decH #[
  "O501611202115191400500607310607100607201120100606700160010024B6502000124B6D02000414B01",
  "000114B01000044BL5N9P4164010714B010004020014231542303022300pWWuWmZmZubeiuWaC0YWmYWYWWW",
  "YWWWX10aYXWfXaXaWmWnWmWG0mWeWWWWWW00dvtxz/bytyt+/+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_probe", [i64, .bool], [i64]), 1352),
   (("kissat_eliminate", [i64, .bool], [i64]), 1640)]

@[expose] def hint_kissat_search : x64Isa.Hints :=
  let h := _decH #[
  "a7312036072020360711001061011626290A06090A3016061506062019090606092020P041110111060110",
  "091A06110011190A09190A0910111607100409080601011A012121013A16070606061907050A0606050404",
  "090606110616303011060A0E0C0C401607260017310006001A160600050904005006073106071006073100",
  "11110626110040Q00160010014B01000114B01000314B01000114B01000614B191010224BXK9162010114B",
  "01000114B01000114B01000114B3CE21030314B3CE2103035Z8CZ9EZA24BZI60500045Z8CZ9EZA24BZI619",
  "501124Z8CZ9EZA24B164010344BZ8CZ9EZA21A401008Z8CZ9EZA24BaI8aJ6aH9aG40800027Z8CZ9EZA24Ba",
  "IFaJGaH914701017Z8CZ9EZA24BaIFaQ4aJG16701044Z8CZ9EZA24B16401044Z8CZ9EZA24B0400024Z8CZ9",
  "EZA24B0400024Z8CZ9EZA24B04000444BZ8CZ9EZA20400034Z8CZ9EZA24B0400007Z8CZ9EZA24Bd65d79d8",
  "4167010C02001bH230642260X0232184333321023160407326132307022705431330702013023031dP51aW",
  "WWumWXmXWdWdmWYaWWieXmnZWWmZXZaWWWWWWWWWWWWeoWmoWWaaYWel////ebWuWpWauWcrWXgqWmWyuuZp30",
  "XWaWaWWXWnWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWmYWWWWWWXWWWWWWWWaWWWWW80ebWWWY",
  "XeWoYeYeXWmemgWnWYYWWnaWYWWWWamWWYmmmfWoamWaYmefaqmmWWWWWeXWWaWXWmmWgWWWXbYXXWea40XWWm",
  "WeWWWWWWWWWWWWWWWWWqWWmWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWW00Z/ln//zxyl+hv",
  "lvlz+lc/Z+j/xx/+zt/x/z//Y+kxw++tj+xsxxtu/ljss+//////lz//t/z++//Z///znxzz/ltN0004402480", "0"]
  { h with crossData := CrossOracleS62.cd_x64_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_lucky", [i64], [i64]), 1640),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 248),
   (("kissat_reorder_impl", [i64], [i64]), 288),
   (("kissat_rephase", [i64], []), 1352),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1672),
   (("kissat_decide", [i64], [i64]), 184),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze", [i64], [i64]), 1304)]

@[expose] def hint_kissat_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101060706070606060807050904111003110100063116061H011911062001600109542OIPBTD9F1650",
  "10602021K4307329020035231AI22A1522920aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0Xeo00d/z+//",
  "t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1048),
   (("kissat_preprocess", [i64], [i64]), 1672),
   (("kissat_search", [i64], [i64]), 1752),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1800)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1640),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64),
   (("kissat_probe", [i64, .bool], [i64]), 1352),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_eliminate", [i64, .bool], [i64]), 1640),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 248),
   (("kissat_reorder_impl", [i64], [i64]), 288),
   (("kissat_rephase", [i64], []), 1352),
   (("kissat_decide", [i64], [i64]), 184),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze", [i64], [i64]), 1304),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1048),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
