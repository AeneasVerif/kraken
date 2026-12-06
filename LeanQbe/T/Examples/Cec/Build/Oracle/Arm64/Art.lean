module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X0))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X8)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X26)))),
  (.gpr ((XRegOrSp.reg (XReg.X27))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_art_read_pairs : armIsa.Hints := _decH #[
  "D3001020324150101340601370820024200225392594A1731111060010230451X06XuWWaW00mWaWWo00eYW",
  "amX50uWWWW00Z/dx/s/zH00004640200"]
@[expose] def ext_cec_art_read_pairs : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_map_cut : armIsa.Hints := _decH #[
  "D3401121B0340050134033704082002470022144A5CCBA227942231040730452X2606dXuWWYH0aWWWXWW00",
  "YWaYeXW40ZWuWWW00d/v/tulz/N0000664027800"]
@[expose] def ext_cec_art_map_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_build_cone : armIsa.Hints := _decH #[
  "XD5606080301033D7E0601084E081F1G1E1H03563D032D0I0I0D0D0J3J0K3K00000J0I0J0K0D0K3J0K0K0J",
  "2L0M0850024L0022147L44655N04500047L65445N1E4311047L65445N1E4311674465XBHX9E5NX7GX5F2LM",
  "722310409303AA26E6F606B6T6I626D606XmdWWkkWuzubgWyWYrgpWW10XWWWWWWWWWWWWWeWeWWWWWY00mWW",
  "WbWWWYWWmWaWbWWWWXf80noWWddeeeuWWWiWmWWZWW40Z/+l///r///x/+//p/m////yb70000000"]
@[expose] def ext_cec_art_build_cone : List (SigEntry × Nat) :=
  [(("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_map_olit : armIsa.Hints := _decH #[
  "K5N0603040E3E000E040E014E0D3D001D0E0D040820014001024A6659N5L14411103F6J626eyyWXu10XWWW",
  "WWWWG0mYWWeaW80kaWWy00X+lx//lt/F0000000"]
@[expose] def ext_cec_art_map_olit : List (SigEntry × Nat) := []

@[expose] def hint_cec_art_read_targets : armIsa.Hints := _decH #[
  "B5223340O0401343E03170820014001005796B5C924A17511110802A0810730451T6akyWWD0YWWWWm00XXW",
  "XaWG0YiWW00dyz/yd+V0000664027800"]
@[expose] def ext_cec_art_read_targets : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_commit : armIsa.Hints := _decH #[
  "V5E03046D0104014D3N3N0D3N3D3D0D3N3D3D0D3N3D3D040D01184D3N3N04084000000014769E5L6514411",
  "104769E5L6514411104769E5L651441110CH6B65676567656765606F656dkyWWzxnxtZtkdkyWZ+10aWWWnW",
  "WWWWWWWWWWWXWW80YWWWemWWWWWWWWWWWemW40ZsiWekvmzpXxcZsiaXs00Xv///kl///////////c//N00000",
  "00"]
@[expose] def ext_cec_art_commit : List (SigEntry × Nat) := []

@[expose] def hint_cec_check_equiv_art_cut : armIsa.Hints := _decH #[
  "XD30140060010A040L04050404040603041606010606060L050504040405140408140L0E0E0506A6361516",
  "1E1D13100140010G0206554331323020434230384313210122A1322B3UA37A36135B333345523834238322",
  "39502259442A72541221504230211D2232FM616163656260626060676160606N6YqoqmWWWWYYWWYWWWWW40",
  "amWWWWWWWWfa00mWWWWWWWWWmWWmeWbWWH0ezsebmWWW00Z/+/////////+Z/+ZZ/n/+T000A26400"]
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
  "C43440O240O3A0L0L0A0706082002470022036C5B42279312320806A071083005420432O606kWW00aWWYX0",
  "0YWWme10Zcea00dv/+/lT0000664027800"]
@[expose] def ext_cec_art_read_aux : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_read_aux_olits : armIsa.Hints := _decH #[
  "P7P0A03360O0O0505370Q05034D0N3N00060O0E063N0D0N040Q400140010066CCA8972BP5R06E000889CA6",
  "C729S4BBP5R178R1147R56CCA8972BP5R147T1110C0CD02B00A0710E30856E656L6165626kWkkWWkWW10XW",
  "WWWWWaWWe00mWXWWaYWYW80cmdcWWcnW00+l+j//tv+h/F00009640278FEC00"]
@[expose] def ext_cec_art_read_aux_olits : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_check_equiv_art_cut_aux : armIsa.Hints := _decH #[
  "XO301400A001010E01050626040N060N0D1N0N0N0M030N1M0M010L0L0L04060D0D0504060604040D140408",
  "1406050D0LC505251E15161E1D13100140010Q02065543713232231322303223332234322250122114236B",
  "522D102293122G4622H782353OA3B33AD39138A375523C3423C3220D332315022514423B25712219042332",
  "A4022B5722B662232MR6661616261636562606062626060676060606R60646bfaqeWWWWWaaWWWeXWiWWWWW",
  "40ofa00XWWWWWWWWWWXWWWYXWWWfgWWWH0XWWWWWWWnqkvWtWiWWWWW00//z//////////yd//uil//bh//+T0",
  "00D1600"]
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
  "K2Q132707031R1223350O05013L04040L0C30240820014001044APH24AFR194011404063045520F3G2063G",
  "2085386Q6B6XmWkWWcqW40mWWWWeWWY00eaWWoWeXW90maaWWWWu00l/dt/+Z/lz/D00008640278FE00"]
@[expose] def ext_cec_re_strash : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_exec_hint_op_hybrid : armIsa.Hints := _decH #[
  "A3403140314400000141L10014001090206594315323223030201312230922110432330502230022320qWW",
  "eH0oW00XgWY4000///yZ/xN00031600"]
@[expose] def ext_cec_exec_hint_op_hybrid : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_exec_hint_op", [i64], [.bool]), 1856),
   (("cec_check_equiv_art_cut_aux", [i64, i64, i32], [.bool]), 31008),
   (("cec_re_strash", [i64, i32], [.bool]), 144),
   (("cec_check_equiv_art_cut", [i64, i64, i32], [.bool]), 30992)]

@[expose] def hint_cec_run_ctx_hybrid : armIsa.Hints := _decH #[
  "G341L00140325040Q140L0314031403043001400101147010000247521A20111040030651F6XYYWWY50eeW",
  "00emaWeG000/tk/n/kV0000364000"]
@[expose] def ext_cec_run_ctx_hybrid : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op_hybrid", [i64, i64], [.bool]), 31056),
   (("cec_run_ctx", [i64], [i64]), 1888)]

@[expose] def hint_cec_check_bytes_hybrid : armIsa.Hints := _decH #[
  "560041L102L1001400104060G10930154430D31B322B1122D00be8000Y1000l/xT0002000"]
@[expose] def ext_cec_check_bytes_hybrid : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 128),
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
   (("cec_exec_hint_op", [i64], [.bool]), 1856),
   (("cec_run_ctx", [i64], [i64]), 1888),
   (("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 128)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art
