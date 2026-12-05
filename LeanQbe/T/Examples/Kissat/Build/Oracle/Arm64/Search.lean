module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS62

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
  (.slot 3 .w64), (.gpr (XRegOrSp.reg (XReg.X6)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : armIsa.Hints :=
  let h := _decH #[
  "Y3200110021312021001120001000214151601470200080707070107090008200110010132020001120202",
  "00070A50010110011201000100011002520001000100020002800100010814B191010044BU6Q4S52904020",
  "42XGC4B0200002XGC4B0200032XGC4B02000714B01000014B01000402001XU2302E2031X522204XC656251",
  "16fXWWWYWafYeWWWXmWnWWWXmgmWYWeH0mWWWWWYWWWWWWaWYWWWWWWWW00faoWafWqeYmWWXXgfeWgaYWXaXW",
  "aoeqY40emWmWWWWWW00Z////jsx/tj+dlw///zzZil/htvdytz/sxkdxN000120300"]
  { h with crossData := CrossOracleS62.cd_arm_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 912),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1200)]

@[expose] def hint_kissat_simplify : armIsa.Hints := _decH #[
  "X24001101210011002101614013911070D05050502070D11070D100112100100010000700100010024B690",
  "2000124B6E02000414B01000114B01000044BL0P4N6174010714B010004020014231242301022104XC6563",
  "676XWWeWmWWYubeaeWa40YWmYWYWWWYWWWX10aYXWfXaXaWmWnWmWG0mWeWWWWWW00dvtxz/bytyt+/+z+/+V0",
  "0021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424)]

@[expose] def hint_kissat_search : armIsa.Hints :=
  let h := _decH #[
  "c12002100110170810011001101708120100016202102017070A00070A1000010000001900090707010007",
  "0709090703000100000100N0013002120200020002070107090A001201070207090A0707090A0711000200",
  "070800010709000602021A022222023F10080000001708090A00000A090907000012000700000000010000",
  "110002000F0G0H0H0000100100070D00000001070D000012010001070A00070001090604013711000D0505",
  "0502000D11000D000012011200020000000012013001Q00100010014B01000114B01000314B01000114B01",
  "000614B171010224BXK7102010114B01000124BY8302000114B01000114B3HG31030314B3HG3103035Z8HZ",
  "9GZA34BZI00500045Z8HZ9GZA34BZI017501124Z8HZ9GZA34B104010344BZ8HZ9GZA310401008Z8HZ9GZA3",
  "4BaI0aJ6aH9aG70800027Z8HZ9GZA34BaIIaJJaH917701017Z8HZ9GZA34BaIIaQ7aJJ10701044Z8HZ9GZA3",
  "4B10401044Z8HZ9GZA34B0400024Z8HZ9GZA34B0400024Z8HZ9GZA34B04000444BZ8HZ9GZA30400034Z8HZ",
  "9GZA34B0400007Z8HZ9GZA34Bd69d84d76107010E02001bH230442240X0232152242243353210231204041",
  "221323040224054311304020210230102240X1Y9696365616361606566676XK6Y85116462625l/////////",
  "++D16862696F61616D6C6X4656367666I636XWWWbmWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWd/",
  "///WWWWWWWWWWYrWXgqWWWqeeYn10XWaWaWWXWnWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWmY",
  "WWWWWWXWWWWWWWWaWWWWW80ebWWWYXeWoYeYeXWmemgWnWYYWWnaWYWWWWamWWYmmmfWoamWaYmefaqmmWWWWW",
  "eXWWaWXWmmWgWWWXbYXXWea40XWWmWeWWWWWWWWWWWWWWWWXqWWmWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWW",
  "WWWWWWWWWWWWWW00Z/ln//zxyl+hvlvlz+lY/Z+b/xx/+zt/x/zyZY+lxw++tj+xsxxtu/ljss+//////lz//t",
  "/z++//Z///znxzz/ltN00044036700"]
  { h with crossData := CrossOracleS62.cd_arm_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 160),
   (("kissat_reorder_impl", [i64], [i64]), 240),
   (("kissat_rephase", [i64], []), 1120),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1456),
   (("kissat_decide", [i64], [i64]), 112),
   (("kissat_switch_search_mode", [i64], []), 112),
   (("kissat_analyze", [i64], [i64]), 1168)]

@[expose] def hint_kissat_solve_bytes_seeded : armIsa.Hints := _decH #[
  "U620202000D000D0000000K080906071211051202010032100014021612002001000109543OCPBTE9I1050",
  "10702031K4304328020015231972282A229152282B662626060606260606F6D6aYeWaWWWWWW00XWWeWmWWW",
  "WW00mWaWgnaYXaL0eWWWWWWXeo00d/z+//t/YztvuoL000320300"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 896),
   (("kissat_preprocess", [i64], [i64]), 1456),
   (("kissat_search", [i64], [i64]), 1536),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1584)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 912),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_restart", [i64], []), 160),
   (("kissat_reorder_impl", [i64], [i64]), 240),
   (("kissat_rephase", [i64], []), 1120),
   (("kissat_decide", [i64], [i64]), 112),
   (("kissat_switch_search_mode", [i64], []), 112),
   (("kissat_analyze", [i64], [i64]), 1168),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 896),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
