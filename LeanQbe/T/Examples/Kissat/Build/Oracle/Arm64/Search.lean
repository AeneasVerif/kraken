module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS81
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS82

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X4))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.slot 1 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))), (.slot 2 .w64),
  (.gpr (XRegOrSp.reg (XReg.X6)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : armIsa.Hints :=
  let h := _decH #[
  "Y3200110021312021001120001000214151601470200080707070107090008200110010132020001120202",
  "00070A50010110011201000100011002520001000100020002B00100010000000000000000000000814B19",
  "1010044BU6Q4S5290402042XGC4B0200002XGC4B0200032XGC4B02000714B01000014B01000402001XU230",
  "2E2031X522204XC65625116fXWWWYWafYeWWWXmWnWWWXmgmWYWeH0mWWWWWYWWWWWWaWYWWWWWWWW00faoWaf",
  "WqeYmWWXXgfeWgaYWXaXWaoeqY40emWmWWWWWW00/////jsx/tj+dlw///zzZil/htvdytz/sxkdxN00012030", "0"]
  { h with crossData := CrossOracleS81.cd_arm_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1440),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1232)]

@[expose] def hint_kissat_simplify : armIsa.Hints := _decH #[
  "X24001101210011002101614013911070D05050502070D11070D1001121001000100009001000100000000",
  "0000000024B6902000124B6E02000414B01000114B01000044BL0P4N6174010714B0100040200142312423",
  "01022104XC6563676XWWeWmWWYubeaeWa40YWmYWYWWWYWWWX10aYXWfXaXaWmWnWmWG0mWeWWWWWW00/vtxz/",
  "bytyt+/+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_probe", [i64, .bool], [i64]), 1232),
   (("kissat_eliminate", [i64, .bool], [i64]), 1456)]

@[expose] def hint_kissat_search : armIsa.Hints :=
  let h := _decH #[
  "bT2002100110170810011001101708120100016312022017070A00070A1000010000001900090707010007",
  "0709090703000100000100N0013002120200020002070107090A001201070207090A0707090A0711000200",
  "070800010709000602021A022222023F023F10080000000009090A0A20070F081200070000000001000000",
  "02000F0G0H0H0000100100070D00000001070D000012010001070A00070001090604013711000D05050502",
  "000D11000D00001201120002000012013001U0010001000000000000000014B01000114B01000314B01000",
  "114B01000614B171010224BXK7102010114B01000124BY8302000114B01000114B3HG31030314B3HG31030",
  "35Z8HZ9GZA34BZI00500045Z8HZ9GZA34BZI017501124ZA34BZ9GZ8H04000344BZA3Z9GZ8H10401008ZA34",
  "BZ9GZ8HaIIaJ6aH9aG70800027ZA34BZ9GZ8HaIIaJ6aH917701017ZA34BZ9GZ8HaIIaQ7aJ610701007ZA34",
  "BZ9GZ8HaIIaQ7aJ60700054Z8HZ9GZA34B10401005Z8HZ9GZA34BbH9207502054Z8HZ9GZA34B0400024Z8H",
  "Z9GZA34B0400024Z8HZ9GZA34B04000444BZ8HZ9GZA30400034Z8HZ9GZA34B0400007Z8HZ9GZA34Bd79d94",
  "d86107010G02001bI230442240X02321522423433531206041253221343043350424025354311304020210",
  "230102240523041230102240TYA696365616361606566676XK6YG511696B62696D61616D6C6X4656367666",
  "H6aWWWsWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWl///+WWWWWWWWWWbeXXgqWWWqeeYn10aWmW",
  "mWWaYaWWWWWWWWWWWWWWYeWmWmaWYYYWWWWWWWWWWWWWWWWWWWWXWaWWWWWWYWWWWWWWWaWWWWW80XWqWWebWY",
  "efWfWaYXYXeYaWeeWYaWXWWXaYeWWYWbXXWoXafWWebWmoffXWWWWWWmYWWeWYXXWYmWWWXbYXXWea40aWYWXW",
  "WWWWWWWWXWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWWmWWWWWWWWWWWWWW00X/z+d/tln/vlb/",
  "b/tvyhylut/ll/xt/z/+ztvldxxtrzzkxztjttln++xjjz/////+/x//l/xzz/u////znxzz/ltN0YWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW0044036700"]
  { h with crossData := CrossOracleS82.cd_arm_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_lucky", [i64], [i64]), 1440),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_restart", [i64], []), 208),
   (("kissat_reorder_impl", [i64], [i64]), 240),
   (("kissat_rephase", [i64], []), 1072),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1488),
   (("kissat_decide", [i64], [i64]), 128),
   (("kissat_switch_search_mode", [i64], []), 128),
   (("kissat_analyze", [i64], [i64]), 1184)]

@[expose] def hint_kissat_solve_bytes_seeded : armIsa.Hints := _decH #[
  "U620202000D000D0000000J0809060712110512020100321000140216120030010001000000009543OCPBT",
  "E9I105010702031K4304328020015231972282A229152282B662626060606260606F6D6aYeWaWWWWWW00XW",
  "WeWmWWWWW00mWaWgnaYXaL0eWWWWWWXeo00l/z+//t/YztvuoL000320300"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 144),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 912),
   (("kissat_preprocess", [i64], [i64]), 1472),
   (("kissat_search", [i64], [i64]), 1568),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1616)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1440),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1232),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_eliminate", [i64, .bool], [i64]), 1456),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_restart", [i64], []), 208),
   (("kissat_reorder_impl", [i64], [i64]), 240),
   (("kissat_rephase", [i64], []), 1072),
   (("kissat_decide", [i64], [i64]), 128),
   (("kissat_switch_search_mode", [i64], []), 128),
   (("kissat_analyze", [i64], [i64]), 1184),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 144),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 912),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
