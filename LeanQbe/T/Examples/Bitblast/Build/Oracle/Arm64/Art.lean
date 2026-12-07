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
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X5))),
  ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X7))),
  ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X8)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X8))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_check_miter_root : armIsa.Hints := _decH #[
  "L4000010000020201130112020113011202000012042001200100000000802001020210230122230523032",
  "2230423032223096606263636363606160000XWaW00pmcWx80Xy/z/t/V000120200"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : armIsa.Hints := _decH #[
  "G350006052778070504280429010A00057001200100000000045B4C6D9610401015B06D965B4C0500005B0",
  "5B4C6D9618501005B05B4C6D96185010355B4C6D96B005000106045003061486F60696eWbgrW00eWWaWmWW",
  "WW00aaWYWgWWWW80XWWWW00lrt/v/X////D000050246700"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560)]

@[expose] def hint_bv_fill_miter_olit : armIsa.Hints := _decH #[
  "X85337670507054E3E0E3F3F0E3F3F0F3E3E0E3F3F0F3E3E0E3F3F0F3E3E070E050A4E3E0E3F3F070A3000",
  "0000158842517G6H175P11058842517G6H175P110MJ67656365636563656365636563656365606A6563656",
  "kykyWXxnxnxnxnxnxnxnxmWlvO0eWWWWeWWWWWWWWWWWWWWWWWaWW20aWWWWbWWWWWWWWWWWWWWWWXYWW10dkd",
  "iWmzuzmzuzmzuzmzuzmmcuO0Zp////m////////////////yx//T0000000"]
@[expose] def ext_bv_fill_miter_olit : List (SigEntry × Nat) := []

@[expose] def hint_bv_solve_bytes_arisca : armIsa.Hints := _decH #[
  "Y76I0I0I020A020A0202020E0408072H041I1H1E0E210I1101011F0F0F0F0E0E0E1202010E111E0E0E0E2B",
  "11010B0E040E010E0E0502020E0E0E04070A020F0J0J071E2H3G1E1E382001200100000000P02001J83183",
  "093BA3355228162290K632B355341222521236302236023710223712252123810209102210D22544228142",
  "250842A52C7322C80C3A839D31132936334B1229002211122B40223662292V6626260606062606T6061606",
  "360616360676260616260626262606060606F6XbfazqWWWWWqWWWYaiqWWWWW00oWWW00XaXWmWWWWWXWXaWY",
  "XaL0immWqweWuZcumaWWWXeo00l////////yty+l/////z/zt/vuoL000C1000"]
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
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art
