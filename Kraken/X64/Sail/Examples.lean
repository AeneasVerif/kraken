import Kraken.X64.Sail.Arith

/-!
# Using the theorems

The hypotheses of the theorems in this directory can be met, and their conclusions say something:
a related pair of states exists, and `add_refines` yields the model's result for `add rax, rbx`.
-/

open SailX86 (Register)
open SailX86.Functions

namespace Kraken.X64.Sail.Examples

local instance : AddressSize := ⟨.W64⟩
local instance : Labels := ⟨fun _ => none⟩

/-- From any related states, the model's `add rax, rbx` succeeds, and ends related to a Kraken
state whose `rax` holds the sum. -/
example {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64} (h : Rel c ⟨s, p.upper⟩ σ) :
    ∃ σ' m', run (execute_ADD false 64 (.rm_REG (.REG_NORMAL 0)) (.rmi_REG (.REG_NORMAL 3))) σ = .ok () σ' ∧
      Rel false m' σ' ∧ m'.data.regs.get64 .rax = s.regs.get64 .rbx + s.regs.get64 .rax ∧ m'.pc = p.upper := by
  have hr := add_refines (w := .W64) (dst := .reg (.low .rax .W64)) (src := .regOrMem (.reg (.low .rbx .W64)))
    (l := .reg (.low .rax .W64)) (x := .loc (.reg (.low .rbx .W64))) (o := .rmi_REG (.REG_NORMAL 3))
    h (.reg _) (.loc (.reg _)) (.reg _) rfl (by intro i; nofun)
  refine hr (fun m' => m'.data.regs.get64 .rax = s.regs.get64 .rbx + s.regs.get64 .rax ∧ m'.pc = p.upper) ?_
  simp [step, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    Effects.All, Reg64s.get, Reg64s.set, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset, BitVec.take,
    BitVec.drop]

/-- A related pair of states exists. -/
example : ∃ σ : State, Rel true ⟨{}, 4⟩ σ := by
  let regs : Std.ExtDHashMap Register SailX86.RegisterType :=
    ((∅ : Std.ExtDHashMap Register SailX86.RegisterType).insert Register.rflags (0 : BitVec 64)).insert
      Register.rip (4 : BitVec 64)
  let σ0 : State := { regs, mem := ∅, tags := (), cycleCount := 0, sailOutput := #[] }
  let σ : State := [Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12,
    .r13, .r14, .r15].foldl (fun σ r => setGpr σ r 0) σ0
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro r
    cases r <;> simp [σ, σ0, regs, gpr?, setGpr, Std.ExtDHashMap.get?_insert] <;> rfl
  · refine ⟨0, ?_, ?_⟩
    · simp [σ, σ0, regs, setGpr, Std.ExtDHashMap.get?_insert]
    · simp [FlagsRel]
  · intro a
    simp [σ, σ0, setGpr]
  · simp [σ, σ0, regs, setGpr, Std.ExtDHashMap.get?_insert]

end Kraken.X64.Sail.Examples
