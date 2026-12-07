module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X7)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X8))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_check_miter_root : armIsa.Hints := _decH #[
  "L4000010000020201130112020113011202000012042001200100000000302001020210203196606263636",
  "363606160000XWaW00pmcWx80Xy/z/t/V0000302300"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : armIsa.Hints := _decH #[
  "G3500060527780705042804290A0B00057001200100000000045C4D619610401015B061965C4D0500005B0",
  "5C4D619618501005B05C4D6196185010355C4D6196B005000106034005061486F60696eWbgrW00eWWaWqWW",
  "WW00aaWYWgWWWW80XWWWW00lrt/v/X////D000050236700"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 160),
   (("bv_eval_program", [i64], [.bool]), 560)]

@[expose] def hint_bv_fill_miter_olit : armIsa.Hints := _decH #[
  "X85338680508054E3E0E3F3F0E3F3F0F3E3E0E3F3F0F3E3E0E3F3F0F3E3E080E050B4E3E0E3F3F080B3000",
  "00001587425A7G6H185P110587425A7G6H185P110MJ67656365636563656365636563656365606A6563656",
  "kykyWXxnxnxnxnxnxnxnxmWlvO0eWWWWgWWWWWWWWWWWWWWWWWaWW20aWWWWbWWWWWWWWWWWWWWWWXYWW10dkd",
  "iWmzuzmzuzmzuzmzuzmmcuO0Zp////m////////////////yx//T0000000"]
@[expose] def ext_bv_fill_miter_olit : List (SigEntry × Nat) := []

@[expose] def hint_bv_solve_bytes_arisca : armIsa.Hints := _decH #[
  "Y76I0I0I020B020B020202070400082H041I1H17072A0I1A0A0A1E0E0E0E07070712020A071A170707072C",
  "1A0A0C0E040E0A0E0E0502020E0E040E080B020F0J0J081E2H3G1E1E372001200100000000L04028001J63",
  "093AA32452290R631B3443312224112355022550236102256122411237102081E221332290E42A4246322C",
  "70C39938D30131835533E22210122E30225562281V6626260606062606T606160636061636067626061626",
  "0646062606060606F6XbfazqWWWWWqWWWYaiqWWWWW00oWWW00XYXWmWWWWWXWXaWYXaL0immWqweWuZcumaWW",
  "WXeo00l////////yhy+l/////z/zt/vuoL000B20200"]
@[expose] def ext_bv_solve_bytes_arisca : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 608),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_fill_miter_olit", [i64, i64, i32, i32, i32], []), 0),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List armIsa.Hints := [hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_fill_miter_olit, hint_bv_solve_bytes_arisca]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 160),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art
