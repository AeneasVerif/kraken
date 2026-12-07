import Kraken.X64.Sail.Flags
import Kraken.X64.Sail.Operand

/-!
# `push`, `pop`, `call` and `ret`

Kraken's 64-bit `push` and `pop`, and its `call` and `ret`, against the Sail model's `PUSH`, `POP`,
`CALL` and `RET`. The stack slot does not wrap around the address space.

The model has no 16-bit `pop`, and its 16-bit `push` moves the stack pointer by 8: see
`Kraken/X64/Sail/Counterexamples.lean`.
-/

open Sail.ArchSem.PreSail (readReg)
open SailX86 (Register rmi_operand)
open SailX86.Functions (execute_PUSH execute_POP execute_CALL execute_RET
  read_rm_operand_without_lock read_rmi_operand_without_lock write_rm_operand_without_lock)

namespace Kraken.X64.Sail

variable [Labels] [AddressSize] {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64}

/--
The model's operand size and operand for a 64-bit push of `x`. The model takes a register or
memory operand at 64 bits, and an immediate at a smaller size, which it sign-extends.
-/
inductive PushEncodes : Src .W64 → Nat → rmi_operand → Prop
  | loc {l : Loc .W64} {o : rmi_operand} : (Src.loc l).Encodes o → PushEncodes (.loc l) 64 o
  | imm {w : Width} {i : SailX86.imm} {v : w.type} : w ≠ .W64 → immValue w i = some v →
    PushEncodes (.imm (v.signExtend 64)) w.bits (.rmi_IMM i)

omit [Labels] [AddressSize] in
/-- The model reads a mapped stack slot as Kraken loads it. -/
private theorem run_read_stack_some {pc : Int64} (h : Rel c ⟨s, pc⟩ σ) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) {i : Int} (hi : Mem.loadInt s.dmem a 8 = some i) :
    run (read_rm_operand_without_lock 64 (.rm_MEM a)) σ = .ok (BitVec.ofInt 64 i) σ :=
  run_read_loc_some h (l := (.mem a : Loc .W64)) ha (by simp [Loc.read, hi])

omit [Labels] [AddressSize] in
/-- The model fails to read an unmapped stack slot. -/
private theorem run_read_stack_none {pc : Int64} (h : Rel c ⟨s, pc⟩ σ) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hi : Mem.loadInt s.dmem a 8 = none) :
    ∃ e, run (read_rm_operand_without_lock 64 (.rm_MEM a)) σ = .error e σ :=
  run_read_loc_none h (l := (.mem a : Loc .W64)) ha (by simp [Loc.read, hi])

omit [Labels] [AddressSize] in
/--
Once the model has moved the stack pointer down by 8, it reads the stack pointer and the program
counter back, and writes the slot as Kraken stores to it, whether or not the slot is mapped.
-/
private theorem run_write_stack {pc : Int64} (h : Rel c ⟨s, pc⟩ σ)
    (hwrap : (s.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64) (v : BitVec 64) :
    ∃ σ₁ : State, σ₁ = { σ with regs := σ.regs.insert Register.rsp (s.regs.get64 .rsp - 8#64) } ∧
      run (readReg Register.rsp) σ₁ = .ok (s.regs.get64 .rsp - 8#64) σ₁ ∧
      run (readReg Register.rip) σ₁ = .ok pc.toBitVec σ₁ ∧
      ∃ σ₂, run (write_rm_operand_without_lock 64 (.rm_MEM (s.regs.get64 .rsp - 8#64)) v) σ₁ =
          .ok () σ₂ ∧
        Rel c ⟨{ s with
          regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8)
          dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8) 8 v.toInt }, pc⟩ σ₂ :=
  have h₁ := h.write_gpr .rsp (s.regs.get64 .rsp - 8)
  ⟨_, rfl, run_readReg_rsp (h₁.regs .rsp), run_readReg_rip h₁.rip,
    run_write_loc h₁ (l := (.mem _ : Loc .W64)) hwrap v⟩

omit [Labels] [AddressSize] in
/-- A write to a location other than `rsp` commutes with moving the stack pointer up by 8. -/
private theorem Loc.write_rsp {l : Loc .W64} (hl : l ≠ .reg (.low .rsp .W64)) (s : MachineData)
    (v : BitVec 64) :
    l.write { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) } v =
      { l.write s v with
        regs := (l.write s v).regs.set64 .rsp ((l.write s v).regs.get64 .rsp + 8) } := by
  rcases l with ⟨⟨r⟩⟩ | a
  · cases r <;> first | rfl | exact absurd rfl hl
  · rfl

/-- The model's `PUSH` simulates Kraken's 64-bit `push`. -/
theorem push_refines {src : Operand .W64} {x : Src .W64} {n : Nat} {o : rmi_operand}
    (h : Rel c ⟨s, p.upper⟩ σ) (hsrc : SrcDenotes s.regs p src x) (ho : PushEncodes x n o)
    (hwrap : (s.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64) :
    Refines c (step (.push src) p s) (execute_PUSH n o) σ := by
  intro post hall
  simp only [step, Operation.interp] at hall
  rw [All_interp_src hsrc] at hall
  obtain ⟨v, hv, hall⟩ := hall
  simp only [MachineData.store, Effects.All_require_write_access] at hall
  split at hall
  · obtain ⟨_, rfl, hrsp, -, σ₂, hw, h₂⟩ := run_write_stack h hwrap v
    cases ho with
    | loc ho =>
      have hr := run_read_src_some h ho hsrc.noWrap hv
      cases ho <;>
        simp [execute_PUSH, read_rmi_operand_without_lock, sail_run, _root_.Sail.BitVec.zeroExtend,
          _root_.Sail.BitVec.signExtend, hr, run_readReg_rsp (h.regs .rsp), hrsp, hw] <;>
        exact ⟨_, h₂, hall⟩
    | @imm w _ _ hne hi =>
      have hr := run_read_src_some h (.imm hi) trivial rfl
      cases hv
      cases w
      case W64 => exact absurd rfl hne
      all_goals
        simp [execute_PUSH, read_rmi_operand_without_lock, sail_run, _root_.Sail.BitVec.zeroExtend,
          _root_.Sail.BitVec.signExtend, hr, run_readReg_rsp (h.regs .rsp), hrsp, hw]
        exact ⟨_, h₂, hall⟩
  · simp [Effects.All] at hall

/--
Kraken's 64-bit `push` cannot fail when the model's succeeds, provided the stack slot is mapped:
the model writes to unmapped memory, and Kraken does not.
-/
theorem push_safe {src : Operand .W64} {x : Src .W64} {n : Nat} {o : rmi_operand}
    (h : Rel c ⟨s, p.upper⟩ σ) (hsrc : SrcDenotes s.regs p src x) (ho : PushEncodes x n o)
    (hmapped : (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8) 8).isSome) :
    Safe (step (.push src) p s) (execute_PUSH n o) σ := by
  intro σ' hrun
  simp only [step, Operation.interp]
  rw [All_interp_src hsrc]
  cases hx : x.read s with
  | none =>
    cases ho with
    | loc ho =>
      obtain ⟨e, he⟩ := run_read_src_none h ho hsrc.noWrap hx
      cases ho <;> simp [execute_PUSH, read_rmi_operand_without_lock, sail_run, he] at hrun
    | imm => cases hx
  | some v =>
    refine ⟨v, rfl, ?_⟩
    simp only [MachineData.store, Effects.All_require_write_access]
    split
    · simp [Effects.All]
    · simp_all

/--
The model's `POP` simulates Kraken's 64-bit `pop`. Kraken evaluates the destination after moving
the stack pointer, and the destination is not `rsp`: the model moves the stack pointer after
writing the destination, so it ends with `rsp` 8 above the popped value.
-/
theorem pop_refines {dst : Dst .W64} {l : Loc .W64} (h : Rel c ⟨s, p.upper⟩ σ)
    (hdst : DstDenotes (s.regs.set64 .rsp (s.regs.get64 .rsp + 8)) p dst l)
    (hrsp : l ≠ .reg (.low .rsp .W64)) (hwrap : (s.regs.get64 .rsp).toNat + 8 ≤ 2 ^ 64) :
    Refines c (step (.pop dst) p s) (execute_POP 64 l.rm) σ := by
  intro post hall
  simp only [step, Operation.interp, MachineData.load, Effects.All_require_read_access] at hall
  split at hall
  · next i hi =>
    obtain ⟨-, hall⟩ := (All_set_dst
      (s := { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }) hdst _ _ _).1 hall
    rw [Loc.write_rsp hrsp] at hall
    obtain ⟨σ₁, hw, h₁⟩ := run_write_loc h hdst.noWrap (BitVec.ofInt 64 i)
    simp [execute_POP, write_rm_operand_without_lock, sail_run, run_readReg_rsp (h.regs .rsp),
      run_read_stack_some h hwrap hi, hw, run_readReg_rsp (h₁.regs .rsp)]
    exact ⟨_, h₁.write_gpr .rsp _, hall⟩
  · simp [Effects.All] at hall

/--
Kraken's 64-bit `pop` cannot fail when the model's succeeds, provided the destination is mapped:
the model writes to unmapped memory, and Kraken does not.
-/
theorem pop_safe {dst : Dst .W64} {l : Loc .W64} (h : Rel c ⟨s, p.upper⟩ σ)
    (hdst : DstDenotes (s.regs.set64 .rsp (s.regs.get64 .rsp + 8)) p dst l)
    (hwrap : (s.regs.get64 .rsp).toNat + 8 ≤ 2 ^ 64) (hmapped : (l.read s).isSome) :
    Safe (step (.pop dst) p s) (execute_POP 64 l.rm) σ := by
  intro σ' hrun
  simp only [step, Operation.interp, MachineData.load, Effects.All_require_read_access]
  split
  · exact (All_set_dst (s := { s with regs := _ }) hdst _ _ _).2
      ⟨by cases l <;> exact hmapped, by simp [Effects.All]⟩
  · next hi =>
    obtain ⟨e, he⟩ := run_read_stack_none h hwrap hi
    simp [execute_POP, sail_run, run_readReg_rsp (h.regs .rsp), he] at hrun

/-- The model's `CALL` simulates Kraken's `call` to a relative target. -/
theorem call_refines {w : Width} {t : ConstExpr} {d : Int64} {rel32 : BitVec 32}
    (h : Rel c ⟨s, p.upper⟩ σ) (ht : Yields (t.interp p) d)
    (hd : d.toBitVec = rel32.signExtend 64)
    (hwrap : (s.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64) :
    Refines c (step (w := w) (.call (.rel t)) p s) (execute_CALL rel32) σ := by
  intro post hall
  simp only [step, Operation.interp, RelRegOrMem.interp] at hall
  rw [ht] at hall
  simp only [MachineData.store, Effects.All_require_write_access] at hall
  split at hall
  · obtain ⟨_, rfl, hrsp, hrip, σ₂, hw, h₂⟩ := run_write_stack h hwrap p.upper.toBitVec
    simp [execute_CALL, sail_run, _root_.Sail.BitVec.zeroExtend, _root_.Sail.BitVec.signExtend,
      run_readReg_rsp (h.regs .rsp), hrsp, hrip, hw, run_readReg_rip h₂.rip, ← hd,
      ← Int64.toBitVec_add]
    exact ⟨_, h₂.write_rip _, hall⟩
  · simp [Effects.All] at hall

/--
Kraken's `call` to a relative target cannot fail, whatever the model does, provided the stack slot
is mapped: the model writes to unmapped memory, and Kraken does not.
-/
theorem call_safe {w : Width} {t : ConstExpr} {d : Int64} {m : SailX86.SailM Unit}
    (ht : Yields (t.interp p) d)
    (hmapped : (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8) 8).isSome) :
    Safe (step (w := w) (.call (.rel t)) p s) m σ := by
  intro σ' _
  simp only [step, Operation.interp, RelRegOrMem.interp]
  rw [ht]
  simp only [MachineData.store, Effects.All_require_write_access]
  split
  · simp [Effects.All]
  · simp_all

/-- The model's `RET` simulates Kraken's `ret`. -/
theorem ret_refines {w : Width} (h : Rel c ⟨s, p.upper⟩ σ)
    (hwrap : (s.regs.get64 .rsp).toNat + 8 ≤ 2 ^ 64) :
    Refines c (step (w := w) .ret p s) (execute_RET ()) σ := by
  intro post hall
  simp only [step, Operation.interp, MachineData.load, Effects.All_require_read_access] at hall
  split at hall
  · next i hi =>
    have h' : Rel c ⟨s, .ofBitVec (.ofInt 64 i)⟩
        { σ with regs := σ.regs.insert Register.rip (.ofInt 64 i) } := h.write_rip _
    simp [execute_RET, sail_run, run_readReg_rsp (h.regs .rsp), run_read_stack_some h hwrap hi,
      run_readReg_rsp (h'.regs .rsp)]
    exact ⟨_, h'.write_gpr .rsp _, hall⟩
  · simp [Effects.All] at hall

/-- Kraken's `ret` cannot fail when the model's succeeds. -/
theorem ret_safe {w : Width} (h : Rel c ⟨s, p.upper⟩ σ)
    (hwrap : (s.regs.get64 .rsp).toNat + 8 ≤ 2 ^ 64) :
    Safe (step (w := w) .ret p s) (execute_RET ()) σ := by
  intro σ' hrun
  simp only [step, Operation.interp, MachineData.load, Effects.All_require_read_access]
  split
  · simp [Effects.All]
  · next hi =>
    obtain ⟨e, he⟩ := run_read_stack_none h hwrap hi
    simp [execute_RET, sail_run, run_readReg_rsp (h.regs .rsp), he] at hrun

end Kraken.X64.Sail
