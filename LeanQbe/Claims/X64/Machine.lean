module

public import Kraken.X64.OmniSemantics
public import LeanQbe.T.Amd64.Base
public import LeanQbe.T.Amd64.Frame
public import LeanQbe.T.Amd64.Targ

/-!
# SysV x86-64 Machine Semantics & ABI `KeyDefinitions` (`LeanQbe/Claims/X64/Machine.lean`)

## Plain-English Claim
Arch-specific `KeyDefinitions` for the Kraken x86-64 omnisemantic machine model and SysV ABI
adapter (`x64Mach`, `x64Frame`, `x64FramePreds`, `x64Target`):
1. **Kraken x86-64 step & effects (`step1`, `Effects.All`, `Host.exe`)**: Restates via
   `rfl` / `Iff.rfl` that every machine fault (`unimplemented`, `gp_unaligned`, `divide_error`,
   `unaligned_sp`, `nonmem_load`, `nonmem_store`, `nonmem_rmw`) evaluates to `False`, `undefined`
   universally quantifies over all nondeterministic values, and memory/exec access checks are
   no-ops.
2. **SysV x86-64 calling convention (`ArgsIn`, `RetsIn`, `Restored`, `Entry`, `Exit`)**:
   - `argRegs = [rdi, rsi, rdx, rcx, r8, r9]`, `retRegs = [rax, rdx, rcx, rsi, rdi, r8, r9]`
     (extended multi-value return bank beyond standard 2-register SysV C ABI);
   - `calleeSaved = [rbx, rbp, r12, r13, r14, r15]`, `sp = rsp`, `raBytes = 8`;
   - `spEntry sp ↔ (sp + 8#64).toNat % 16 = 0`, `RetAddr sp ra ↔ cell64 sp ra.toBitVec`;
   - sub-64-bit `.bits n` / `.bool` GPR arguments and returns require 64-bit zero-extension
     (`AbiGprHolds`, restated in `Claims/Core/MachineModel.lean`).
3. **Exact SysV frame soundness (`x64_frameSpec`)**: Exposes `FrameSpec x64Mach x64Frame
   x64CondReads x64FramePreds` (`T/Amd64/Targ.lean:36`).

## Trusted Definitions (TCB)
* Kraken x86-64 `Host`, `Executable.step`, `Effects`, `Effects.All`, `step1`, `MachineData`.
* `x64Mach`, `x64Frame`, `x64FramePreds`, `x64Target` (restated inline below).

## Explicit Non-Claims / Known Gaps
* **Assembly directive-level execution**: `step1 Host.exe` fetches directives from `Host.prog`;
  code bytes do not live in `dmem` (byte-fetching `stepB` is outside this model).
* **Unstated ABI control registers**: `DF` (direction flag), `MXCSR`, and x87 control word are
  not part of `x64Target.Restored` (scalar/SSE code relies on default host state).
* **ISA isolation**: Imports only `Kraken.X64.*` / `LeanQbe.T.Amd64.*` (`0` Arm64 imports).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Machine

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64
open Kraken (AddressBound NondetSupportingType)
open Kraken.X64

public section

section KeyDefinitions

/-! ### 1. Kraken x86-64 `Host`, `step1`, and `Effects.All` -/

/-- `Host.exe` applies `Host.layout` to `Host.prog`. -/
theorem Host.exe_def [Host] : Host.exe = Kraken.Layout.apply Host.prog Host.layout := rfl

/-- Single x86-64 omnisemantic step `step1 e s post` evaluates `Executable.step` under
`Effects.All`. -/
theorem step1_def (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    step1 e s post ↔ Kraken.Effects.All post (Executable.step e s .done) := Iff.rfl

/-- `Effects.All`: `.done a` checks `post a`. -/
theorem Effects.All_done_def (post : MachineState → Prop) (a : MachineState) :
    Kraken.Effects.All post (.done a : Effects) ↔ post a := Iff.rfl

/-- `Effects.All`: every machine fault evaluates strictly to `False`. -/
theorem Effects.All_unimplemented_def (post : MachineState → Prop) (msg : String) :
    Kraken.Effects.All post (.unimplemented msg : Effects) ↔ False := Iff.rfl

theorem Effects.All_gp_unaligned_def (post : MachineState → Prop) (a : BitVec 64) (w : Nat) :
    Kraken.Effects.All post (.gp_unaligned a w) ↔ False := Iff.rfl

theorem Effects.All_divide_error_def (post : MachineState → Prop) :
    Kraken.Effects.All post (.divide_error : Effects) ↔ False := Iff.rfl

theorem Effects.All_unaligned_sp_def (post : MachineState → Prop) (sp : BitVec 64) :
    Kraken.Effects.All post (.unaligned_sp sp) ↔ False := Iff.rfl

theorem Effects.All_nonmem_load_def (post : MachineState → Prop) (dmem : DataMem)
    (addr : BitVec 64) (bytes : Nat) (ret : List UInt8 → DataMem → Effects) :
    Kraken.Effects.All post (.nonmem_load dmem addr bytes ret) ↔ False := Iff.rfl

theorem Effects.All_nonmem_store_def (post : MachineState → Prop) (dmem : DataMem)
    (addr : BitVec 64) (bs : List UInt8) (ret : DataMem → Effects) :
    Kraken.Effects.All post (.nonmem_store dmem addr bs ret) ↔ False := Iff.rfl

theorem Effects.All_nonmem_rmw_def (post : MachineState → Prop) (dmem : DataMem)
    (addr : BitVec 64) (bits : Nat) (op : BitVec bits → Option (BitVec bits))
    (ret : BitVec bits → DataMem → Effects) :
    Kraken.Effects.All post (.nonmem_rmw dmem addr bits op ret) ↔ False := Iff.rfl

/-- `Effects.All`: `.undefined` universally quantifies over all nondeterministic values. -/
theorem Effects.All_undefined_def (post : MachineState → Prop) {α : Type}
    [NondetSupportingType α] (cont : α → Effects) :
    Kraken.Effects.All post (.undefined cont) ↔ ∀ v : α, Kraken.Effects.All post (cont v) := Iff.rfl

/-- `Effects.All`: memory/exec access checks are no-ops continuing with `cont ()`. -/
theorem Effects.All_require_read_def (post : MachineState → Prop) (span : Std.Rco AddressBound)
    (cont : Unit → Effects) :
    Kraken.Effects.All post (.require_read_access span cont) ↔
      Kraken.Effects.All post (cont ()) := Iff.rfl

theorem Effects.All_require_write_def (post : MachineState → Prop) (span : Std.Rco AddressBound)
    (cont : Unit → Effects) :
    Kraken.Effects.All post (.require_write_access span cont) ↔
      Kraken.Effects.All post (cont ()) := Iff.rfl

theorem Effects.All_require_exec_def (post : MachineState → Prop) (p : Std.Rco Int64)
    (cont : Unit → Effects) :
    Kraken.Effects.All post (.require_exec_access p cont) ↔
      Kraken.Effects.All post (cont ()) := Iff.rfl

/-! ### 2. SysV x86-64 `x64Mach`, `x64Frame`, and ABI Predicates -/

/-- `x64Mach.step h` is Kraken x86-64 `step1 Host.exe` at host `h`. -/
theorem x64Mach_step_def (h : Host) (st : MachineState) (post : MachineState → Prop) :
    x64Mach.step h st post ↔ step1 (@Host.exe h) st post := Iff.rfl

/-- SysV x86-64 register banks and return-address slot size (`8` bytes on stack). -/
theorem x64Frame_abi_def :
    x64Frame.sp = .rsp ∧ x64Frame.raBytes = 8 ∧
    x64Frame.calleeSaved = [.rbx, .rbp, .r12, .r13, .r14, .r15] ∧
    x64Frame.argRegs = [.rdi, .rsi, .rdx, .rcx, .r8, .r9] ∧
    x64Frame.retRegs = [.rax, .rdx, .rcx, .rsi, .rdi, .r8, .r9] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- SysV x86-64 frame entry predicates: `(rsp + 8) % 16 = 0`, return address stored at `[rsp]`,
and `raReg` vacuous (`True`, return address lives on stack). -/
theorem x64FramePreds_def (sp : BitVec 64) (s : MachineData) (ra : Int64) (m : Mem 64) :
    (x64FramePreds.spEntry sp ↔ (sp + 8#64).toNat % 16 = 0) ∧
    (x64FramePreds.RetAddr sp ra m ↔ cell64 sp ra.toBitVec m) ∧
    (x64FramePreds.raReg s ra ↔ True) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Incoming SysV x86-64 ABI arguments (`ArgsIn`): uses `x64Target.toIsa.assignArgs` with
64-bit zero-extended sub-64-bit GPRs (`AbiGprHolds`). -/
theorem x64ArgsIn_def {as : List Ty} (args : Tup Val as) (s : MachineData) :
    x64Target.ArgsIn args s ↔
      ∃ locs, x64Target.toIsa.assignArgs as = some locs ∧
        TRel (x64Mach.AbiHolds s) locs args := Iff.rfl

/-- Outgoing SysV x86-64 ABI return values (`RetsIn`). -/
theorem x64RetsIn_def {bs : List Ty} (rets : Tup Val bs) (s : MachineData) :
    x64Target.RetsIn rets s ↔
      ∃ locs, x64Target.toIsa.assignRets bs = some locs ∧
        TRel (x64Mach.AbiHolds s) locs rets := Iff.rfl

/-- SysV x86-64 callee-saved restoration (`rbx, rbp, r12..r15`) and `rsp' = rsp + 8`. -/
theorem x64Restored_def (s s' : MachineData) :
    x64Target.Restored s s' ↔
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], s'.regs.get64 r = s.regs.get64 r) ∧
        s'.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 := Iff.rfl

/-- SysV x86-64 stack entry/exit (`[rsp - n, rsp) ⋆ cell64 rsp ra` -> `[rsp - n, rsp + 8)`). -/
theorem x64Entry_Exit_def (sp : BitVec 64) (ra : Int64) (n : Nat) (m : Mem 64) :
    (x64Target.Entry sp ra n m ↔
      (region (sp - BitVec.ofNat 64 n) n ⋆ cell64 sp ra.toBitVec) m) ∧
    (x64Target.Exit sp n m ↔ region (sp - BitVec.ofNat 64 n) (n + 8) m) :=
  ⟨Iff.rfl, Iff.rfl⟩

end KeyDefinitions

/-- Exact verified SysV x86-64 frame contract (`T/Amd64/Targ.lean:36`). -/
theorem x64_frameSpec : FrameSpec x64Mach x64Frame x64CondReads x64FramePreds :=
  LeanQbe.T.Amd64.x64_frameSpec

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/--
info: 'LeanQbe.Claims.X64.Machine.step1_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.Machine.step1_def

/--
info: 'LeanQbe.Claims.X64.Machine.Effects.All_divide_error_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Machine.Effects.All_divide_error_def

/--
info: 'LeanQbe.Claims.X64.Machine.Effects.All_undefined_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Machine.Effects.All_undefined_def

/--
info: 'LeanQbe.Claims.X64.Machine.x64Restored_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.Machine.x64Restored_def

/--
info: 'LeanQbe.Claims.X64.Machine.x64_frameSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.Machine.x64_frameSpec

end LeanQbe.Claims.X64.Machine
