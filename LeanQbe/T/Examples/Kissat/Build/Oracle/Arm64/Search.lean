module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS73

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X4))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.hi), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X6))), (.slot 0 .w64),
  (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : armIsa.Hints :=
  let h := _decH #[
  "Y0200110021312021001120001000214151601470217070107081009200110010132020001120202000A0B",
  "50010110011201000100011002520001000100020002C00100010000000000000000000000814C18101004",
  "Q4S54CU6280402015Q4S54CU6X1018501022XF84C0200002XF84C0200032XF84C02000714C01000014C010",
  "00202001YA20213XE625126XaaWWWeWnafWWWWcWYaWXXmgmWYWeH0YWWWWWWeWWWWWWmWeWWWWWWW00XaoeWn",
  "aYnWgWWWabfbWXemeWaXWaoeqY40nWmWWWWWW00Z////zsxl+ztuz/h///tqjn/zk/cltz/sxkdxN000030230", "0"]
  { h with crossData := CrossOracleS73.cd_arm_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1328)]

@[expose] def hint_kissat_simplify : armIsa.Hints := _decH #[
  "T40011012100110021716010011110B3A1111000D100112100100010000B0010001000000000000000024C",
  "6702000124C6E02000414C01000114C01000034CN6L7103010134CN6L703000344CN6L7V004000314C0100",
  "04020014231442301022101XT6eWYWYbmXYXeaeWa40meWmYWeeYWWWX10XWmeaaeXYaaWnWmWG0YamXYWWWWW",
  "W00d+j+/lptlzxtt+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_probe", [i64, .bool], [i64]), 1328),
   (("kissat_eliminate", [i64, .bool], [i64]), 1488)]

@[expose] def hint_kissat_search : armIsa.Hints :=
  let h := _decH #[
  "b920021001101A0912131202201A0A0B000A0B1000010000001700070A0A01000A0A07070AM00100024202",
  "000200020A010F0A0B0012010A020A070B0A0A070B0A110A020A07090A010A0F000G02021B022222023H00",
  "020010090000000007070B0B200A0H0912000A0000000A01000002000H0I080800001001000A0D00000001",
  "0A0D0000120100010A0B000A00010706010011110B3A1111000D000012011200020000120130010002S001",
  "0001000000000000000014C01000114C01000514C1A1010224CX1A102010114C01000114C38I31030314C3",
  "8I3103035YF8YGIYH34CYN00500045YF8YGIYH34CYN01A501124YH34CYGIYF804000344CYH3YGIYF810401",
  "0084CYH3YGIYF8ZN0ZOGZMFZLA08000274CYH3YGIYF8ZN0ZOGZMF1J7010174CYH3YGIYF8ZN0ZVJZOG1F701",
  "0164CYH3YGIYF8ZOGa2F0600034YF8YGIYH34C10401005YF8YGIYH34CaK720A502054YF8YGIYH34C040002",
  "44CYF8YGIYH304000244CYF8YGIYH304000444CYF8YGIYH304000344CYF8YGIYH304000064CYF8YGIYH3cA",
  "6c97106010164CYF8YGIYH3cA6c9706000374CYF8YGIYH3cA6c97cI007000A02001bD23010405121032301",
  "040612103230104071210523010205102061NX5696365616361606XS6YE511696B62686D61616D6C6XO656",
  "K6niWemWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWX////mWWWWWWXgWeWYn10YWaWmYYYXYWWWWW",
  "WWWWWWWWWWoWaWaWWeeeWWWWWWWWWWWWWWYWWWWWWWWWWWWmWWWWWW80fWbWWWeXeXXYWenXXWnWbWemXXWWem",
  "WeWWfWoWWWWqaaYeanaWXWbWmofeXaWWWWWWYWWmeeWqWmea40naWemWmWWWWWWWWWaWWWWWWWWWYWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWcWaWWaWWWWWWW00Z//j/n//llylyzx/kzzy+b/n/Y/zz//k//l/tj+hv+++ttrxlszs+",
  "z/n++xjlzt//////x/+/ll+d+/ltN0mWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW0017023876900"]
  { h with crossData := CrossOracleS73.cd_arm_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 176),
   (("kissat_reorder_impl", [i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1136),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1520),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1248)]

@[expose] def hint_kissat_solve_bytes_seeded : armIsa.Hints := _decH #[
  "U620202000D000D0000000K0907060A12110512020100321000140216120030010001000000009543OLPCT",
  "M9E105010602021K430531A020015232B722A1A42512B2B662626060606260606F6D6aYeWaWWWWWW00XWWe",
  "WmWWWWW00mWaWgnaYXaL0eWWWWWWXio00l/z+//t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 976),
   (("kissat_preprocess", [i64], [i64]), 1456),
   (("kissat_search", [i64], [i64]), 1600),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1648)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1328),
   (("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_eliminate", [i64, .bool], [i64]), 1488),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 176),
   (("kissat_reorder_impl", [i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1136),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1248),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 976),
   (("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
