module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CompilerOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X21)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.flag (LeanQbe.T.Arm64.ArmCond.eq))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_tracer_tracer : armIsa.Hints := _decH #["130001060000000070000000"]
@[expose] def ext_tracer_tracer : List (SigEntry × Nat) := []

@[expose] def hint_ifelse_ifelse : armIsa.Hints := _decH #[
  "52102010303002260600000090X30000000"]
@[expose] def ext_ifelse_ifelse : List (SigEntry × Nat) := []

@[expose] def hint_sumto_sumto : armIsa.Hints := _decH #[
  "91302030102200301022001000101023000200346560600mW40eY20aX10dlxR0000000"]
@[expose] def ext_sumto_sumto : List (SigEntry × Nat) := []

@[expose] def hint_evenodd_evenodd : armIsa.Hints := _decH #[
  "6230200130200300100010001000100010001002565600m80e40a20llN0000000"]
@[expose] def ext_evenodd_evenodd : List (SigEntry × Nat) := []

@[expose] def hint_nested_nested : armIsa.Hints := _decH #[
  "C34050402262004070218040240010001003538561280302014538561B810401005538561B8D6240502010",
  "200147636065600YXWW00XWmW80meW50z+//F0000000"]
@[expose] def ext_nested_nested : List (SigEntry × Nat) := []

@[expose] def hint_swap_swap : armIsa.Hints := _decH #[
  "8370204070234070220010001010341000301040210132465600eW40aY20YX10ZtxR0000000"]
@[expose] def ext_swap_swap : List (SigEntry × Nat) := []

@[expose] def hint_spill10_spill10 : armIsa.Hints := _decH #[
  "K210407060805090A0B000107060805090A0B000000A06060606060606060606000000l/W00X///V000000", "0"]
@[expose] def ext_spill10_spill10 : List (SigEntry × Nat) := []

@[expose] def hint_callinc_inc : armIsa.Hints := _decH #["110001060000000030000000"]
@[expose] def ext_callinc_inc : List (SigEntry × Nat) := []

@[expose] def hint_callinc_callinc : armIsa.Hints := _decH #["130010204311600000000700001400"]
@[expose] def ext_callinc_callinc : List (SigEntry × Nat) := [(("inc", [i64], [i64]), 0)]

@[expose] def hint_twice_check : armIsa.Hints := _decH #["2130200000002010R0000000"]
@[expose] def ext_twice_check : List (SigEntry × Nat) := []

@[expose] def hint_twice_twice : armIsa.Hints := _decH #["14002020530204112600000000F000024500"]
@[expose] def ext_twice_twice : List (SigEntry × Nat) := [(("check", [i64], [i64]), 0)]

@[expose] def hint_sumcall_inc : armIsa.Hints := _decH #["110001060000000030000000"]
@[expose] def ext_sumcall_inc : List (SigEntry × Nat) := []

@[expose] def hint_sumcall_sumcall : armIsa.Hints := _decH #[
  "B21021C03020D3E0C01020D2001D0010115D2CE10201040630415563636063600aWW40YWa20XWY10Zx/tR0",
  "000345600"]
@[expose] def ext_sumcall_sumcall : List (SigEntry × Nat) := [(("inc", [i64], [i64]), 0)]

@[expose] def hint_evenOddRec_isEven : armIsa.Hints := _decH #[
  "21F00100100010012600001000ZT0000000"]
@[expose] def ext_evenOddRec_isEven : List (SigEntry × Nat) := []

@[expose] def hint_evenOddRec_isOdd : armIsa.Hints := _decH #[
  "21F00100100010012600001000ZT0000000"]
@[expose] def ext_evenOddRec_isOdd : List (SigEntry × Nat) := []

@[expose] def hint_recSum_recSum : armIsa.Hints := _decH #[
  "52F0F000310100100010102041346061600005000Z/L00001400"]
@[expose] def ext_recSum_recSum : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_tracer_tracer, hint_ifelse_ifelse,
    hint_sumto_sumto, hint_evenodd_evenodd, hint_nested_nested, hint_swap_swap,
    hint_spill10_spill10, hint_callinc_inc, hint_callinc_callinc, hint_twice_check,
    hint_twice_twice, hint_sumcall_inc, hint_sumcall_sumcall, hint_evenOddRec_isEven,
    hint_evenOddRec_isOdd, hint_recSum_recSum]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def tracerHints : List armIsa.Hints := [hint_tracer_tracer]
@[expose] def ifelseHints : List armIsa.Hints := [hint_ifelse_ifelse]
@[expose] def sumtoHints : List armIsa.Hints := [hint_sumto_sumto]
@[expose] def evenoddHints : List armIsa.Hints := [hint_evenodd_evenodd]
@[expose] def nestedHints : List armIsa.Hints := [hint_nested_nested]
@[expose] def swapHints : List armIsa.Hints := [hint_swap_swap]
@[expose] def spill10Hints : List armIsa.Hints := [hint_spill10_spill10]
@[expose] def callincHints : List armIsa.Hints := [hint_callinc_inc, hint_callinc_callinc]
@[expose] def twiceHints : List armIsa.Hints := [hint_twice_check, hint_twice_twice]
@[expose] def sumcallHints : List armIsa.Hints := [hint_sumcall_inc, hint_sumcall_sumcall]
@[expose] def evenOddRecHints : List armIsa.Hints := [hint_evenOddRec_isEven, hint_evenOddRec_isOdd]
@[expose] def recSumHints : List armIsa.Hints := [hint_recSum_recSum]

end LeanQbe.T.Arm64.CompilerOracle
