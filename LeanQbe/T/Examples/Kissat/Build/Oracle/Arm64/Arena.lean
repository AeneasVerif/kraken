module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Arena

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_arena_next : armIsa.Hints := _decH #[
  "Q3011020304120512020304160307220613072206170203030303300130011319113101002917013201005",
  "563646H6B51cWZWaYe50XWmWemWW00meeafWY00mYWXWaee00d+k/dltiYfV0000000"]
@[expose] def ext_kissat_arena_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_allocate_clause : armIsa.Hints := _decH #[
  "D48021913090702150A01150201100130010104001023416462666bXYWK000a00XWY10Z//lmN0000000"]
@[expose] def ext_kissat_allocate_clause : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_arena_next, hint_kissat_allocate_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Arena
