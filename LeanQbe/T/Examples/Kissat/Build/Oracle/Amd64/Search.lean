module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rbp, Reg64.rax, Reg64.rdx, Reg64.rsi, Reg64.rcx, Reg64.r12,
  Reg64.r13, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rbp), (.gpr Reg64.rax),
  (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.slot 1 .w64),
  (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rdi), (.gpr Reg64.r13), (.gpr Reg64.r12),
  (.slot 2 .w64), (.slot 3 .w64), (.gpr Reg64.r8), (.gpr Reg64.r9), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : x64Isa.Hints := _decH #[
  "XC302112110120111011202031011011010113046020110010102151101011202013050604060605210010",
  "1011700130010814701000014701000214701000714701000B147010000147151010202001XB20230faWWW",
  "WavofXaioWWuuoammWeZWvoecWfJ0YYWWWWaWWWWWWWWWW00oebWWanYaoeWnaYnXWWWYYqomXYaoeqY40mWWW",
  "WWWWWWWWWWWWWWWWWWWWWWW00////+xlnxxmzxsxl+ztuzz///xwcu/zxsxkdxN0000202"]
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1608),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1272)]

@[expose] def hint_kissat_simplify : x64Isa.Hints := _decH #[
  "L5011202111201020201305160406060521001010036001300100347685903000124768020004147010004",
  "1470100001471510104020012231412305022500fWWWWepcfmWvmW30XWWWWWWWaWWa80YXeWXYaeoXXYXW40",
  "aWWWWWWWWW00d+xyk+yhtkxzzxz/N000210"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_probe", [i64, .bool], [i64]), 1272),
   (("kissat_eliminate", [i64, .bool], [i64]), 1480),
   (("kissat_compact", [i64], [i64]), 1064)]

@[expose] def hint_kissat_search : x64Isa.Hints := _decH #[
  "Z9210133260403060430131A03032030O04111011103011006140311001116040616040610111305100906",
  "0B030101140121210134130503030316050A0403030A090906030311031330301103040C0D0D4013052300",
  "1531000300141303003100111103231111310040K0013001021471610102247J6132010114701000114701",
  "00011473DC2103031473DC2103035XTDXUCXV247Y730500045XTDXUCXV247Y7316501124XTDXUCXV247134",
  "0103447XTDXUCXV214401008XTDXUCXV247Z7BZ83Z66Z590800027XTDXUCXV247Z7EZ8FZ6619701017XTDX",
  "UCXV247Z7EZF9Z8F13701044XTDXUCXV24713401044XTDXUCXV2470400024XTDXUCXV2470400024XTDXUCX",
  "V247040004447XTDXUCXV20400064XTDXUCXV247134010C02001Z7230642260X0232184333321023160405",
  "326132305022505431330502013023031bF51aWWYeWieWWuaeWWumZXYcWXWcYceWWWWWWWWWWWWnaXXaWWee",
  "aWm////wmifmauWcr00mWWWWWWWWWWWWWWWXWWWWWXWW00ebWamWWXWqXWnWqXYWaaWXYeWaWWWWfWWWbXXWoX",
  "afWWebWmoffXWWWWWWmYWXWmmWA0mWWWWWWWWWWWWWWWWXeWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00Z",
  "/ln/s//+z+dy+j+dyx/tt/zxl/t/x/+byztrzzkxztjttln++xjjz/////+/x/z++//3000440278"]
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1608),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 248),
   (("kissat_reorder_impl", [i64], [i64]), 320),
   (("kissat_rephase", [i64], []), 856),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1512),
   (("kissat_decide", [i64], [i64]), 152),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze_core", [i64], [i64]), 1304),
   (("kissat_decision_rate_update", [i64], []), 80)]

@[expose] def hint_kissat_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101030503050303030B050A060911100G110100033113031H011611032001300109542OIP7T89E1350",
  "10602021K4305329020035231AI22A1522920aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0Xeo00d/z+//",
  "t/YztvuoL0003202"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1064),
   (("kissat_preprocess", [i64], [i64]), 1640),
   (("kissat_search", [i64], [i64]), 1688),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1736)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1608),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1272),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_eliminate", [i64, .bool], [i64]), 1480),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 248),
   (("kissat_reorder_impl", [i64], [i64]), 320),
   (("kissat_rephase", [i64], []), 856),
   (("kissat_decide", [i64], [i64]), 152),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze_core", [i64], [i64]), 1304),
   (("kissat_decision_rate_update", [i64], []), 80),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1064),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
