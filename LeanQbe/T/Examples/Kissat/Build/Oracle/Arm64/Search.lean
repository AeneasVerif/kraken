module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS76
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS77

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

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
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.hi), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X6))), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : armIsa.Hints :=
  let h := _decH #[
  "Y2200110021312021001120001000214151601470200081707010709000820011001013202000112020200",
  "070A50010110011201000100011002520001000100020002B00100010000000000000000000000814B1910",
  "10044BU6Q4S5290402042XG94B0200002XG94B0200032XG94B02000714B01000014B01000202001YD20214",
  "XC65625116fXWWWYWafYeWWWXmWnWWmXmgmWYWeH0mWWWWWYWWWWWWaWYWWWWWWWW00faoWafWqeYmWWXXgfeW",
  "gaYWXaXWaoeqY40emWmWWWWWW00/////jsx/tj+dlw///zzZil/htvdytz/sxkdxN0000302300"]
  { h with crossData := CrossOracleS76.cd_arm_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1328)]

@[expose] def hint_kissat_simplify : armIsa.Hints := _decH #[
  "X040011012100110021C160100110A110A3711000D11000D10011210010001000090010001000000000000",
  "000024B6C02000124B6E02000414B01000114B01000034BLCN6103010914B0100040200142314423010221",
  "02XP676eWYWaWsWeYXeaeWa40maWmWWWWeYWWWX10XWmeYefWYmqaWnWmWG0aWoWeYWWWWWW00d+j+/lvlb/w+",
  "tt+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_probe", [i64, .bool], [i64]), 1328),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424)]

@[expose] def hint_kissat_search : armIsa.Hints :=
  let h := _decH #[
  "bC20021001101708121312022017070A00070A1000010000001C000C0707010007070C0C07M00100024202",
  "0002000207010F070A0012010702070C0A07070C0A07110702070C080701070F000G02021A022222023H00",
  "02001008000000000C0C0A0A20070H081200070000000701000002000H0I09090000100100070D00000001",
  "070D000012010001070A000700010C060100110A110A3711000D11000D0000120112000200001201300100",
  "02Q0010001000000000000000014B01000114B01000514B171010224BX17102010114B01000114B39I3103",
  "0314B39I3103035YF9YGIYH34BYN00500045YF9YGIYH34BYN017501124YH34BYGIYF904000344BYH3YGIYF",
  "9104010084BYH3YGIYF9ZNJZOGZMFZL708000274BYH3YGIYF9ZNJZOGZMF1K7010174BYH3YGIYF9ZNJZVKZO",
  "G1F7010164BYH3YGIYF9ZOGa2F0600034YF9YGIYH34B10401005YF9YGIYH34BaKC207502054YF9YGIYH34B",
  "04000244BYF9YGIYH304000244BYF9YGIYH304000444BYF9YGIYH304000344BYF9YGIYH304000064BYF9YG",
  "IYH3c9CcA6106010602001b8230152250420614207172061OX5696365616361606XS6YE511696B62686D61",
  "616D6C6XK67666K6XWbmYWmWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWX////mWWWWWWXgWeWYn1",
  "0XWaWWWWYYXYWWWWWWWWWWWWWWWoWaWaWWeeeWWWWWWWWWWWWWWYWWWWWWWWWWWWmWWWWWW80fWbWWWeXeWoYe",
  "WqbXXWnWbWemXXWWemWeWWfWoWWWWqaaYeanaWXWbWmofeXaWWWWWWYWWmeeWqWmea40XWamYWmWmWWWWWWWWW",
  "aWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWcWaWWaWWWWWWW00Z//j/n//llyl+hvl+trzy+b/n/Y/zz//k",
  "//l/tj+hv+++ttrxlszs+z/n++xjlzt//////x/+/ll+d+/ltN0mWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWW0017023876900"]
  { h with crossData := CrossOracleS77.cd_arm_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 208),
   (("kissat_reorder_impl", [i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1136),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1456),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1248)]

@[expose] def hint_kissat_solve_bytes_seeded : armIsa.Hints := _decH #[
  "U620202000D000D0000000L080C060712110512020100321000140216120030010001000000009543OJPBT",
  "M9E105010602021K430531A020015232B722A1A42512B2B662626060606260606F6D6aYeWaWWWWWW00XWWe",
  "WmWWWWW00mWaWgnaYXaL0eWWWWWWXio00l/z+//t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 976),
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
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1328),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 208),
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
