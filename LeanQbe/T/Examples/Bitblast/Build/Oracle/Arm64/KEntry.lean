module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X1)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.gpr ((XRegOrSp.reg (XReg.X1))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_solve_bytes : armIsa.Hints := _decH #[
  "T5000000102010101030405064718380000171606172102010227180806100170010AG2300063313223130",
  "204302200322003220022200Q231422200222000qWXggXwmWWWW0000XaWWqWWWWeaL0mYWWuWWWbY00l////",
  "ynl+d////dYL00040"]
@[expose] def ext_bv_solve_bytes : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_coi_mark", [i64, i32], []), 0),
   (("bv_dimacs_write", [i64, i32], [.bool]), 192),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1600)]

@[expose] def hints : List armIsa.Hints := [hint_bv_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_coi_mark", [i64, i32], []), 0),
   (("bv_dimacs_write", [i64, i32], [.bool]), 192),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1600)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry
