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
  ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X7))),
  ((XRegOrSp.reg (XReg.X5)))]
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
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X25))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_art_read_pairs : armIsa.Hints := _decH #[
  "D3001020324150101340601370820024200225392594A1731111060010230450XuWWaW00mWaWWo00eYWamX",
  "50uWWWW00Z/dx/s/zH000046402"]
@[expose] def ext_cec_art_read_pairs : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_map_cut : armIsa.Hints := _decH #[
  "D3401121B0340050134033704082002470022144A5CCBA227942231040730450dXuWWYH0aWWWXWW00YWaYe",
  "XW40ZWuWWW00d/v/tulz/N00006640278"]
@[expose] def ext_cec_art_map_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_build_cone : armIsa.Hints := _decH #[
  "XD5606080301033D7E0601084E081F1G1E1H03563D032D0I0I0D0D0J3J0K3K00000J0I0J0K0D0K3J0K0K0J",
  "2L0M0850024L0022147L44655N04500047L65445N1E4311047L65445N1E4311674465XBHX9E5NX7GX5F2LM",
  "722310409303A0XmdWWkkWuzubgWyWYrgpWW10XWWWWWWWWWWWWWeWeWWWWWY00mWWWbWWWYWWmWaWbWWWWXf8",
  "0noWWddeeeuWWWiWmWWZWW40Z/+l///r///x/+//p/m////yb700000"]
@[expose] def ext_cec_art_build_cone : List (SigEntry × Nat) :=
  [(("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_map_olit : armIsa.Hints := _decH #[
  "K5N0603040E3E000E040E014E0D3D001D0E0D040820014001024A6659N5L14411100eyyWXu10XWWWWWWWG0",
  "mYWWeaW80kaWWy00X+lx//lt/F00000"]
@[expose] def ext_cec_art_map_olit : List (SigEntry × Nat) := []

@[expose] def hint_cec_art_read_targets : armIsa.Hints := _decH #[
  "B5223340O0401343E03170820014001005796B5C924A17511110802A0810730450akyWWD0YWWWWm00XXWXa",
  "WG0YiWW00dyz/yd+V00006640278"]
@[expose] def ext_cec_art_read_targets : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_commit : armIsa.Hints := _decH #[
  "V5E03046D0104014D3N3N0D3N3D3D0D3N3D3D0D3N3D3D040D01184D3N3N04084000000014769E5L6514411",
  "104769E5L6514411104769E5L6514411100dkyWWzxnxtZtkdkyWZ+10aWWWnWWWWWWWWWWWWXWW80YWWWemWW",
  "WWWWWWWWWemW40ZsiWekvmzpXxcZsiaXs00Xv///kl///////////c//N00000"]
@[expose] def ext_cec_art_commit : List (SigEntry × Nat) := []

@[expose] def hint_cec_check_equiv_art_cut : armIsa.Hints := _decH #[
  "XD30140060010A040L04050404040603041606010606060L050504040405140408140L0E0E0506A6361516",
  "1E1D13100140010G0206554331323020434230384313210122A1322B3UA37A36135B333345523834238322",
  "39502259442A72541221504230211D22320YqoqmWWWWYYWWYWWWWW40amWWWWWWWWfa00mWWWWWWWWWmWWmeW",
  "bWWH0ezsebmWWW00Z/+/////////+Z/+ZZ/n/+T000A264"]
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

@[expose] def hint_cec_re_strash : armIsa.Hints := _decH #[
  "K2P132707031Q1223350O05013L04040L0C30240820014001044ARH24AFQ194011404063045520C3G2063G",
  "20850XmWkWWcqW40mWWWWeWWY00eaWWoWeXW90maaWWWWu00l/dt/+Z/lz/D00008640278CD"]
@[expose] def ext_cec_re_strash : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_exec_hint_op_hybrid : armIsa.Hints := _decH #[
  "934031403144000141L10014001090206594315323223030201312230722110432330502230022320bWWeH",
  "0oW00gWY4000X///Z/xN000316"]
@[expose] def ext_cec_exec_hint_op_hybrid : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_exec_hint_op", [i64], [.bool]), 1776),
   (("cec_re_strash", [i64, i32], [.bool]), 144),
   (("cec_check_equiv_art_cut", [i64, i64, i32], [.bool]), 30992)]

@[expose] def hint_cec_run_ctx_hybrid : armIsa.Hints := _decH #[
  "G341L00140325040P140L0314031403043001400101147010000247521A20111040030650XYYWWY50eeW00",
  "emaWeG000/tk/n/kV00003640"]
@[expose] def ext_cec_run_ctx_hybrid : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op_hybrid", [i64, i64], [.bool]), 31040),
   (("cec_run_ctx", [i64], [i64]), 1808)]

@[expose] def hint_cec_check_bytes_hybrid : armIsa.Hints := _decH #[
  "560041L102L1001400104060E10930154430F31B322B1122F00be8000Y1000l/xT00020"]
@[expose] def ext_cec_check_bytes_hybrid : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 128),
   (("cec_run_ctx_hybrid", [i64, i64], [i64]), 31072)]

@[expose] def hints : List armIsa.Hints := [hint_cec_art_read_pairs, hint_cec_art_map_cut,
    hint_cec_art_build_cone, hint_cec_art_map_olit, hint_cec_art_read_targets,
    hint_cec_art_commit, hint_cec_check_equiv_art_cut, hint_cec_re_strash,
    hint_cec_exec_hint_op_hybrid, hint_cec_run_ctx_hybrid, hint_cec_check_bytes_hybrid]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64),
   (("cec_exec_hint_op", [i64], [.bool]), 1776),
   (("cec_run_ctx", [i64], [i64]), 1808),
   (("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 128)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art
