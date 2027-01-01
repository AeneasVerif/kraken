module

public import Kraken.AArch64.OmniSemantics
public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.Arm64.Frame
public import LeanQbe.T.Arm64.Targ

/-!
# AAPCS64 AArch64 Machine Semantics & ABI `KeyDefinitions` (`LeanQbe/Claims/Arm64/Machine.lean`)

## Plain-English Claim
Arch-specific `KeyDefinitions` for the Kraken AArch64 omnisemantic machine model and AAPCS64 ABI
adapter (`armMach`, `armFrame`, `armFramePreds`, `armTarget`):
1. **Kraken AArch64 step & effects (`step1`, `Effects.All`, `Host.exe`)**: Restates via
   `rfl` / `Iff.rfl` that every machine fault (`unimplemented`, `gp_unaligned`, `divide_error`,
   `unaligned_sp`, `nonmem_load`, `nonmem_store`, `nonmem_rmw`) evaluates to `False`, `undefined`
   universally quantifies over all nondeterministic values, and memory/exec access checks are
   no-ops.
2. **AAPCS64 calling convention (`ArgsIn`, `RetsIn`, `Restored`, `Entry`, `Exit`)**:
   - `argRegs = [X0..X7]`, `retRegs = [X0..X7]` (multi-value return bank matching `armFrame`),
     `calleeSaved = [X19..X29]`, `raRegs = [X30]`, `sp = SP`, `raBytes = 0`;
   - `spEntry sp ↔ sp.toNat % 16 = 0`, `spOk sp ↔ sp.toNat % 16 = 0`,
     `raReg s ra ↔ get s (.reg .X30) = ra.toBitVec`, `RetAddr sp _ ↔ region sp 0`;
   - sub-64-bit `.bits n` / `.bool` GPR arguments and returns require 64-bit zero-extension
     (`AbiGprHolds`, restated in `Claims/Core/MachineModel.lean`).
3. **Exact AAPCS64 frame soundness (`arm_frameSpec`)**: Exposes the exact
   `FrameSpec armMach armFrame armCondReads armFramePreds` (`T/Arm64/Targ.lean:196`, strictly
   stronger than existential `Nonempty (FrameTarget ...)`).

## Trusted Definitions (TCB)
* Kraken AArch64 `Host`, `Executable.step`, `Effects`, `Effects.All`, `step1`, `MachineData`.
* `armMach`, `armFrame`, `armFramePreds`, `armTarget` (restated inline below).

## Explicit Non-Claims / Known Gaps
* **Assembly directive-level execution**: `step1 Host.exe` fetches directives from `Host.prog`;
  code bytes do not live in `dmem` (byte-fetching `stepB` is outside this model).
* **Scalar AAPCS64 only**: `VReg := Empty`; `X18` (platform register) and FP/SIMD callee-saved
  `d8..d15` are not part of `armTarget.Restored` (sound because scalar code never writes them,
  yet unstated in `Restored`).
* **ISA isolation**: Imports only `Kraken.AArch64.*` / `LeanQbe.T.Arm64.*` (`0` x86-64 imports).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Machine

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64
open Kraken (AddressBound NondetSupportingType)
open Kraken.AArch64

public section

section KeyDefinitions

/-! ### 1. Kraken AArch64 `Host`, `step1`, and `Effects.All` -/

/-- `Host.exe` applies `Host.layout` to `Host.prog`. -/
theorem Host.exe_def [Host] : Host.exe = Kraken.Layout.apply Host.prog Host.layout := rfl

/-- Single AArch64 omnisemantic step `step1 e s post` evaluates `Executable.step` under
`Effects.All`. -/
theorem step1_def (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    step1 e s post ↔ Kraken.Effects.All post (Executable.step e s .done) := Iff.rfl

/-- `Effects.All`: `.done a` checks `post a`. -/
theorem Effects.All_done_def (post : MachineState → Prop) (a : MachineState) :
    Kraken.Effects.All post (.done a : Effects) ↔ post a := Iff.rfl

/-- `Effects.All`: every AArch64 machine fault evaluates strictly to `False`. -/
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

/-! ### 2. AAPCS64 `armMach`, `armFrame`, and ABI Predicates -/

/-- `armMach.step h` is Kraken AArch64 `step1 Host.exe` at host `h`. -/
theorem armMach_step_def (h : Host) (st : MachineState) (post : MachineState → Prop) :
    armMach.step h st post ↔ step1 (@Host.exe h) st post := Iff.rfl

/-- AAPCS64 register banks (`X0..X7` args/rets, `X19..X29` callee-saved, `X30` link reg,
`SP` stack pointer, `raBytes = 0`). -/
theorem armFrame_abi_def :
    armFrame.sp = .SP ∧ armFrame.raBytes = 0 ∧ armFrame.raRegs = [.reg .X30] ∧
    armFrame.calleeSaved =
      [.reg .X19, .reg .X20, .reg .X21, .reg .X22, .reg .X23, .reg .X24,
       .reg .X25, .reg .X26, .reg .X27, .reg .X28, .reg .X29] ∧
    armFrame.argRegs =
      [.reg .X0, .reg .X1, .reg .X2, .reg .X3, .reg .X4, .reg .X5, .reg .X6, .reg .X7] ∧
    armFrame.retRegs =
      [.reg .X0, .reg .X1, .reg .X2, .reg .X3, .reg .X4, .reg .X5, .reg .X6, .reg .X7] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact AAPCS64 frame entry predicates (`armFramePreds`, `T/Arm64/Frame.lean:294`):
16-byte aligned `SP`, link reg `X30 = ra`, and empty stack return-address slot (`region sp 0`). -/
theorem armFramePreds_def (sp : BitVec 64) (s : MachineData) (ra : Int64) (m : Mem 64) :
    (armFramePreds.spEntry sp ↔ sp.toNat % 16 = 0) ∧
    (armFramePreds.spOk sp ↔ sp.toNat % 16 = 0) ∧
    (armFramePreds.raReg s ra ↔ get s (.reg .X30) = ra.toBitVec) ∧
    (armFramePreds.RetAddr sp ra m ↔ region sp 0 m) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Incoming AAPCS64 ABI arguments (`ArgsIn`): uses `armTarget.toIsa.assignArgs` with
64-bit zero-extended sub-64-bit GPRs (`AbiGprHolds`). -/
theorem armArgsIn_def {as : List Ty} (args : Tup Val as) (s : MachineData) :
    armTarget.ArgsIn args s ↔
      ∃ locs, armTarget.toIsa.assignArgs as = some locs ∧
        TRel (armMach.AbiHolds s) locs args := Iff.rfl

/-- Outgoing AAPCS64 ABI return values (`RetsIn`). -/
theorem armRetsIn_def {bs : List Ty} (rets : Tup Val bs) (s : MachineData) :
    armTarget.RetsIn rets s ↔
      ∃ locs, armTarget.toIsa.assignRets bs = some locs ∧
        TRel (armMach.AbiHolds s) locs rets := Iff.rfl

/-- AAPCS64 callee-saved restoration (`X19..X29`) and unchanged `SP` (`raBytes = 0`). -/
theorem armRestored_def (s s' : MachineData) :
    armTarget.Restored s s' ↔
      (∀ r ∈ armFrame.calleeSaved, armMach.getGpr s' r = armMach.getGpr s r) ∧
        armMach.getGpr s' .SP = armMach.getGpr s .SP + 0#64 := Iff.rfl

/-- AAPCS64 stack entry and exit regions (`[SP - n, SP) ⋆ region SP 0` -> `[SP - n, SP)`). -/
theorem armEntry_Exit_def (sp : BitVec 64) (ra : Int64) (n : Nat) (m : Mem 64) :
    (armTarget.Entry sp ra n m ↔
      (region (sp - BitVec.ofNat 64 n) n ⋆ region sp 0) m) ∧
    (armTarget.Exit sp n m ↔ region (sp - BitVec.ofNat 64 n) (n + 0) m) :=
  ⟨Iff.rfl, Iff.rfl⟩

end KeyDefinitions

/-- Exact verified AAPCS64 frame contract (`T/Arm64/Targ.lean:196`): binds `armFramePreds`
(`SP % 16 = 0`, `X30 = ra`, `region sp 0`) directly, unlike weak `Nonempty (FrameTarget ...)`. -/
theorem arm_frameSpec : FrameSpec armMach armFrame armCondReads armFramePreds :=
  LeanQbe.T.Arm64.arm_frameSpec

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/--
info: 'LeanQbe.Claims.Arm64.Machine.step1_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Machine.step1_def

/--
info: 'LeanQbe.Claims.Arm64.Machine.Effects.All_unaligned_sp_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Machine.Effects.All_unaligned_sp_def

/--
info: 'LeanQbe.Claims.Arm64.Machine.Effects.All_undefined_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Machine.Effects.All_undefined_def

/--
info: 'LeanQbe.Claims.Arm64.Machine.armRestored_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Machine.armRestored_def

/--
info: 'LeanQbe.Claims.Arm64.Machine.arm_frameSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Machine.arm_frameSpec

end LeanQbe.Claims.Arm64.Machine
