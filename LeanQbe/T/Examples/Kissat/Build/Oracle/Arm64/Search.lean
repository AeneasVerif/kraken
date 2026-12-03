module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X4))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.hi), (.slot 2 .w64),
  (.slot 3 .w64), (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : armIsa.Hints := _decH #[
  "Y2200110021312021001120001000210011001320200011202020004055001100112010001000110025200",
  "01000100021001100110060407040406220100010001000270010001081480100001480100021480100071",
  "4801000B148010000148161010202001XB20210aemWXaaWWWeeoamWWWZWemWYWeH0YYWWWWaWWWWWWWWWW00",
  "oebWWanYaoeWnaYnXWWWYYqomXYaoeqY40mWWWWWWWWWWWWWWWWWWWWWWWWWW00////+xlnxxmzxsxl+ztuzz/",
  "//xwcu/zxsxkdxN0000202"]
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1376),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32),
   (("kissat_probe", [i64, .bool], [i64]), 1200)]

@[expose] def hint_kissat_simplify : armIsa.Hints := _decH #[
  "U4001121001100212100100011001100110061407040406220100010001006001000100348695403000124",
  "869020004148010004148010000148161010502001223131230402240F22310enYWmWemW10XWWWWWWWaWWa",
  "80YXeWXYaeoXXYXW40aWWWWWWWWW00d+xyk+yhtkxzzxz/N000210"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_eliminate", [i64, .bool], [i64]), 1232),
   (("kissat_compact", [i64], [i64]), 928)]

@[expose] def hint_kissat_search : armIsa.Hints := _decH #[
  "aO22023014040500040510000100001A00000404010400000100M00130021202000200020401040A050012",
  "010402040A0504040A05041100020004060001040A000B0202150222220237100600000014060A05000005",
  "0A0A0400001200040000000001000011000200070C0D0D0000100100040E00000001040E00001201000104",
  "050004000100001201120002000000000002000232013001K0010001021481410102248J41020101148010",
  "0011480100011483DC3103031483DC3103035XTDXUCXV348Y700500045XTDXUCXV348Y7014501124XTDXUC",
  "XV3481040103448XTDXUCXV310401008XTDXUCXV348Z70Z8BZ6AZ540800027XTDXUCXV348Z7FZ8GZ6A1470",
  "1017XTDXUCXV348Z7FZF4Z8G10701044XTDXUCXV34810401044XTDXUCXV3480400024XTDXUCXV348040002",
  "4XTDXUCXV348040004448XTDXUCXV30400064XTDXUCXV348104010E02001Z7230442240X02321522422433",
  "532102313040412313230402240543113040203102301022403bF51C5l/////////++D16l///wWWWWWWWYr",
  "00mWWWWWWWWWWWWWWWXWWWWWXWW00ebWamWWXWqXWnWqXYWaaWXYeWaWWWWfWWWbXXWoXafWWebWmoffXWWWWW",
  "WmYWXWmmWA0mWWWWWWWWWWWWWWWWZeWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00Z/ln/s//+z+dy+b+dy",
  "h/tt/zxl/t/xucby/trzzkxztjttln++xjjz/////+/x/z++//3000440267"]
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1376),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 160),
   (("kissat_reorder_impl", [i64], [i64]), 272),
   (("kissat_rephase", [i64], []), 672),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1264),
   (("kissat_decide", [i64], [i64]), 96),
   (("kissat_switch_search_mode", [i64], []), 128),
   (("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64)]

@[expose] def hint_kissat_solve_bytes_seeded : armIsa.Hints := _decH #[
  "U620202000E000E0000000H060A0B0412110I120201003210001J021B12002001000109543OKP8T99F1050",
  "10702021K4304328020015231972282A2291522820aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0eWWWWW",
  "WXeo00d/z+//t/YztvuoL0003202"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 928),
   (("kissat_preprocess", [i64], [i64]), 1408),
   (("kissat_search", [i64], [i64]), 1456),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1504)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1376),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_eliminate", [i64, .bool], [i64]), 1232),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 160),
   (("kissat_reorder_impl", [i64], [i64]), 272),
   (("kissat_rephase", [i64], []), 672),
   (("kissat_decide", [i64], [i64]), 96),
   (("kissat_switch_search_mode", [i64], []), 128),
   (("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 928),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
