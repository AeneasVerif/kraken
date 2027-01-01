module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X0))),
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X7)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X12)))),
  (.gpr ((XRegOrSp.reg (XReg.X13)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X26)))),
  (.gpr ((XRegOrSp.reg (XReg.X27))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_art_read_pairs : armIsa.Hints := _decH #[
  "C30010223140101330501360730023200220000000439258491631111060010230451T6dWWWm00YWWmWY00",
  "XWeWoW50ZWWWW00/y/l+x/H00004460200"]
@[expose] def ext_cec_art_read_pairs : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_map_cut : armIsa.Hints := _decH #[
  "D3301121A0B400401340B3608073002360022000000014495CCAA226842231040730452X2606dXuWWYH0aW",
  "WWXWW00YWaYeXW40ZWuWWW00l/v/tulz/N0000646027800"]
@[expose] def ext_cec_art_map_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_build_cone : armIsa.Hints := _decH #[
  "XC5D0D070B010E3D7F01074F071G1H1F1I0B5D3E0B2E0J0J0E0E0K3K0L3L00000K0J0K0L0E0L3K0L0L0K25",
  "0M0760023500220000000147543645N04500047564435N1F4311257564435NEE1F5J11374364XAIX8F5NX6",
  "HX4G25M72230A268636F6B6T6I626D606cWyWXvuZZtWreZmWrgquW10aWWWWWWWWWWWWXWXeWWWWo00YWWWWq",
  "WWWeWYWWmWqWWWWf80YcfaWyzfXZWWWXmWWWWuW40//v///+t///l/x/+l+Z////b70000000"]
@[expose] def ext_cec_art_build_cone : List (SigEntry × Nat) :=
  [(("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_map_olit : armIsa.Hints := _decH #[
  "K5E050B030D3D000D030D014D0F3F001F0D0F03074001300100000000000000024A5649E5N13411103F6J6",
  "26eyyWXu10XWWWWWWWG0mYWWeaW80XWkaXWy00d+lx//lt/F0000000"]
@[expose] def ext_cec_art_map_olit : List (SigEntry × Nat) := []

@[expose] def hint_cec_art_read_targets : armIsa.Hints := _decH #[
  "B522B330O0301333D0B16074001300100000000000000005786A5C92491651111080290810730451T6akyW",
  "WD0YWWWWm00XXWXaWG0YiWW00/yz/yd+V0000646027800"]
@[expose] def ext_cec_art_read_targets : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_commit : armIsa.Hints := _decH #[
  "A5E0B036D014D3F3F03072000000014759E5N6413411102P656kzuZ+10eWWWWW80aWWWmW40diuXs00Zp//+",
  "//N0000000"]
@[expose] def ext_cec_art_commit : List (SigEntry × Nat) := []

@[expose] def hint_cec_check_equiv_art_cut : armIsa.Hints := _decH #[
  "XD301300600106030C0308030303020B031N0N0103030N040415050N0N140407120A0N04040N03A3331415",
  "1D1F1B2001300100000000A060010A3045620632207322023XD63033153215233342333223450225444231",
  "2B2GM61616365626062606067616060606N6bfbfWWWWWYYYWYWWWWW40fWWWWWWWWWfa00XWWWWWWWWWWmWWm",
  "eWbWWH0XWezsebmWWW00l/z/////////+Z/+ZZ/n/+T00057460278A00"]
@[expose] def ext_cec_check_equiv_art_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_art_read_pairs", [i64, i64, i32], [.bool, i32]), 80),
   (("cec_art_map_cut", [i64, i32], [.bool, i32]), 96),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32]), 16),
   (("cec_art_map_olit", [i64, i64, i64, i32], [.bool]), 0),
   (("cec_art_read_targets", [i64, i64, i64, i32], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_art_commit", [i64, i64, i64, i32], []), 0)]

@[expose] def hint_cec_art_read_aux : armIsa.Hints := _decH #[
  "C4B430O230O360N0N0609080730023900220000000036C5A422983123208049071083005420632O606kWW0",
  "0aWWYX00YWWme10Zcea00lv/+/lT0000646027800"]
@[expose] def ext_cec_art_read_aux : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_read_aux_olits : armIsa.Hints := _decH #[
  "P7P060B330O0O0505390Q040B490N3F000N0O05053F090F030Q60013001000000000000000066CC68872BP",
  "5R06E000888C66C729S4ABP5R198R1147R46CC68872BP5R137T1110C0CD02E0090710F30856E656L616562",
  "6kWkkWWkWW10XWWWWWWaWWe00mWXWWaYWYW80XcmdcWWcnW00Z+l+j//tv+h/F00009460278AFC00"]
@[expose] def ext_cec_art_read_aux_olits : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_check_equiv_art_cut_aux : armIsa.Hints := _decH #[
  "XO301300A001010F010603230C0302030A130303040B031N0N0105050N0303031D04040D0D0N0N13030713",
  "0N0D0D0405C505221514151D1F1B2001300100000000I040A3045523010202322063220732200322083O22",
  "10X2C30531932333D34E35102095240930E512369020E5363630930E5240D30E53202532095182502312G3",
  "2B4NR666161626163656260606460606067606060606R60646gofemWWWWWaaWmWeXWiWWWWW40ofa00YWWWW",
  "WWWWWWXWWWYXWWWfgWWWH0YWWWWWXWnwkvWtWiWWWWW00Z//x//////////yd//uil//bh//+T00077460278A",
  "00"]
@[expose] def ext_cec_check_equiv_art_cut_aux : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_art_read_pairs", [i64, i64, i32], [.bool, i32]), 80),
   (("cec_art_map_cut", [i64, i32], [.bool, i32]), 96),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32]), 16),
   (("cec_art_read_aux", [i64, i64, i32, i32], [.bool, i32]), 96),
   (("cec_art_read_aux_olits", [i64, i64, i64, i32, i32, i32], [.bool]), 112),
   (("cec_art_read_targets", [i64, i64, i64, i32], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_art_commit", [i64, i64, i64, i32], []), 0)]

@[expose] def hint_cec_re_strash : armIsa.Hints := _decH #[
  "K2Q1B26060B1R122B330O03013804040808302A074001300100000000000000044APH249FR1A4111504063",
  "045520A3G2063G207502015386Q6B6XmWkWWcqW40mWWWWeWWY00eaWWoWeXW90mbaWWWWu40X//dt/+Z/lz/D",
  "00008460278AF00"]
@[expose] def ext_cec_re_strash : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_exec_hint_op_hybrid : armIsa.Hints := _decH #[
  "A330B130B13400000161320013001000000006020459430531302063E223002315122310qWWeH0oW00XgWY",
  "4000X///yZ/xN000224600"]
@[expose] def ext_cec_exec_hint_op_hybrid : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_exec_hint_op", [i64], [.bool]), 1920),
   (("cec_check_equiv_art_cut_aux", [i64, i64, i32], [.bool]), 31008),
   (("cec_re_strash", [i64, i32], [.bool]), 144),
   (("cec_check_equiv_art_cut", [i64, i64, i32], [.bool]), 30992)]

@[expose] def hint_cec_run_ctx_hybrid : armIsa.Hints := _decH #[
  "G331N00130B26040Q130N0B130B130B0340013001000000001149010000249521620111040030451F6XYYW",
  "WY50eeW00emaWeG000X/tk/n/kV0000346000"]
@[expose] def ext_cec_run_ctx_hybrid : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op_hybrid", [i64, i64], [.bool]), 31056),
   (("cec_run_ctx", [i64], [i64]), 1952)]

@[expose] def hint_cec_check_bytes_hybrid : armIsa.Hints := _decH #[
  "560031N102N200130010000000030A04D0D90B10930154230E322E00be8000Y1000//xT00011400"]
@[expose] def ext_cec_check_bytes_hybrid : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 272),
   (("cec_run_ctx_hybrid", [i64, i64], [i64]), 31088)]

@[expose] def hints : List armIsa.Hints := [hint_cec_art_read_pairs, hint_cec_art_map_cut,
    hint_cec_art_build_cone, hint_cec_art_map_olit, hint_cec_art_read_targets,
    hint_cec_art_commit, hint_cec_check_equiv_art_cut, hint_cec_art_read_aux,
    hint_cec_art_read_aux_olits, hint_cec_check_equiv_art_cut_aux, hint_cec_re_strash,
    hint_cec_exec_hint_op_hybrid, hint_cec_run_ctx_hybrid, hint_cec_check_bytes_hybrid]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64),
   (("cec_exec_hint_op", [i64], [.bool]), 1920),
   (("cec_run_ctx", [i64], [i64]), 1952),
   (("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 272)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art
