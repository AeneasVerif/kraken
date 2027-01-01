module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CompilerOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64
open Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rax), (Reg64.rdi), (Reg64.rbx), (Reg64.rsi), (Reg64.rcx), (Reg64.r12), (Reg64.r14)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rsi)), (.flag (CondCode.nz)),
  (.gpr (Reg64.rdx)), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)), (.gpr (Reg64.r8)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.r12)), (.gpr (Reg64.r14)), (.flag (CondCode.z))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_tracer_tracer : x64Isa.Hints := _decH #["130010200100000000070000000"]
@[expose] def ext_tracer_tracer : List (SigEntry × Nat) := []

@[expose] def hint_ifelse_ifelse : x64Isa.Hints := _decH #["5200100020000000000080XV0000000"]
@[expose] def ext_ifelse_ifelse : List (SigEntry × Nat) := []

@[expose] def hint_sumto_sumto : x64Isa.Hints := _decH #[
  "9110301040320010403200100010102100020102001000mW40eY2000dlxR0000000"]
@[expose] def ext_sumto_sumto : List (SigEntry × Nat) := []

@[expose] def hint_evenodd_evenodd : x64Isa.Hints := _decH #[
  "620030510030530010001000150010001500100000m80e4000llN0000000"]
@[expose] def ext_evenodd_evenodd : List (SigEntry × Nat) := []

@[expose] def hint_nested_nested : x64Isa.Hints := _decH #[
  "C30020003262100070315070340011001003588264251302014588264B511401005588264B5D6201502010",
  "2023000YXWW00XWmW8000z+//F00001200"]
@[expose] def ext_nested_nested : List (SigEntry × Nat) := []

@[expose] def hint_swap_swap : x64Isa.Hints := _decH #[
  "837030105033105032001000101031400030104003041000eW40aY2000ZtxR0000000"]
@[expose] def ext_swap_swap : List (SigEntry × Nat) := []

@[expose] def hint_spill10_spill10 : x64Isa.Hints := _decH #[
  "K210407060008090A02050107060008090A0205050182303000000000X///V0001325600"]
@[expose] def ext_spill10_spill10 : List (SigEntry × Nat) := []

@[expose] def hint_callinc_inc : x64Isa.Hints := _decH #["110010200100000000030000000"]
@[expose] def ext_callinc_inc : List (SigEntry × Nat) := []

@[expose] def hint_callinc_callinc : x64Isa.Hints := _decH #["1300102023000000000700001200"]
@[expose] def ext_callinc_callinc : List (SigEntry × Nat) := [(("inc", [i64], [i64]), 0)]

@[expose] def hint_twice_check : x64Isa.Hints := _decH #["2100300000002000R0000000"]
@[expose] def ext_twice_check : List (SigEntry × Nat) := []

@[expose] def hint_twice_twice : x64Isa.Hints := _decH #["140020205302020000000000F000022500"]
@[expose] def ext_twice_twice : List (SigEntry × Nat) := [(("check", [i64], [i64]), 0)]

@[expose] def hint_sumcall_inc : x64Isa.Hints := _decH #["110010200100000000030000000"]
@[expose] def ext_sumcall_inc : List (SigEntry × Nat) := []

@[expose] def hint_sumcall_sumcall : x64Isa.Hints := _decH #[
  "B21031801030A390801030A2001A0010115A2891020104063021000aWW40YWa2000Zx/tR0000325600"]
@[expose] def ext_sumcall_sumcall : List (SigEntry × Nat) := [(("inc", [i64], [i64]), 0)]

@[expose] def hint_evenOddRec_isEven : x64Isa.Hints := _decH #[
  "21B051001000100000001000ZT0000000"]
@[expose] def ext_evenOddRec_isEven : List (SigEntry × Nat) := []

@[expose] def hint_evenOddRec_isOdd : x64Isa.Hints := _decH #[
  "21B051001000100000001000ZT0000000"]
@[expose] def ext_evenOddRec_isOdd : List (SigEntry × Nat) := []

@[expose] def hint_recSum_recSum : x64Isa.Hints := _decH #[
  "52B0B050210100100010102021000005000Z/L00001200"]
@[expose] def ext_recSum_recSum : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_tracer_tracer, hint_ifelse_ifelse,
    hint_sumto_sumto, hint_evenodd_evenodd, hint_nested_nested, hint_swap_swap,
    hint_spill10_spill10, hint_callinc_inc, hint_callinc_callinc, hint_twice_check,
    hint_twice_twice, hint_sumcall_inc, hint_sumcall_sumcall, hint_evenOddRec_isEven,
    hint_evenOddRec_isOdd, hint_recSum_recSum]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def tracerHints : List x64Isa.Hints := [hint_tracer_tracer]
@[expose] def ifelseHints : List x64Isa.Hints := [hint_ifelse_ifelse]
@[expose] def sumtoHints : List x64Isa.Hints := [hint_sumto_sumto]
@[expose] def evenoddHints : List x64Isa.Hints := [hint_evenodd_evenodd]
@[expose] def nestedHints : List x64Isa.Hints := [hint_nested_nested]
@[expose] def swapHints : List x64Isa.Hints := [hint_swap_swap]
@[expose] def spill10Hints : List x64Isa.Hints := [hint_spill10_spill10]
@[expose] def callincHints : List x64Isa.Hints := [hint_callinc_inc, hint_callinc_callinc]
@[expose] def twiceHints : List x64Isa.Hints := [hint_twice_check, hint_twice_twice]
@[expose] def sumcallHints : List x64Isa.Hints := [hint_sumcall_inc, hint_sumcall_sumcall]
@[expose] def evenOddRecHints : List x64Isa.Hints := [hint_evenOddRec_isEven, hint_evenOddRec_isOdd]
@[expose] def recSumHints : List x64Isa.Hints := [hint_recSum_recSum]

end LeanQbe.T.Amd64.CompilerOracle
