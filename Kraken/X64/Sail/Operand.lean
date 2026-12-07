import Kraken.X64.Sail.Memory

/-!
# Operands

Kraken's operands are syntax, evaluated in continuation-passing style. The Sail model's operands
are already decoded: a register, an address or an immediate. `Loc` and `Src` say what an operand
denotes, and both semantics are related to them.
-/

open SailX86 (rm_operand rmi_operand)
open SailX86.Functions (read_rm_operand_with_lock read_rmi_operand_with_lock
  write_rm_operand_with_lock)

namespace Kraken.X64.Sail

/-- Where an operand of width `w` lives: in a register, or in memory at an address. -/
inductive Loc (w : Width) where
  | reg (r : Reg w)
  | mem (addr : BitVec 64)

namespace Loc

variable {w : Width}

/-- The value at `l`, when its memory is mapped. -/
def read (s : MachineData) : Loc w → Option w.type
  | .reg r => some (s.regs.get r)
  | .mem a => (Mem.loadInt s.dmem a w.bytes).map (BitVec.ofInt _)

/-- `s` with `v` stored at `l`. -/
def write (s : MachineData) (v : w.type) : Loc w → MachineData
  | .reg r => s.setReg r v
  | .mem a => { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt }

/-- An access to `l` does not wrap around the address space. -/
def NoWrap : Loc w → Prop
  | .reg _ => True
  | .mem a => a.toNat + w.bytes ≤ 2 ^ 64

def isMem : Loc w → Bool
  | .reg _ => false
  | .mem _ => true

/-- The model's operand for `l`. -/
def rm : Loc w → rm_operand
  | .reg r => .rm_REG (Kraken.X64.Sail.reg r)
  | .mem a => .rm_MEM a

theorem read_status (l : Loc w) (s : MachineData) (f : StatusFlags) :
    l.read { s with status := f } = l.read s := by
  cases l <;> rfl

theorem write_status (l : Loc w) (s : MachineData) (f : StatusFlags) (v : w.type) :
    l.write { s with status := f } v = { l.write s v with status := f } := by
  cases l <;> rfl

end Loc

/-- What a source operand of width `w` denotes: the contents of a location, or an immediate. -/
inductive Src (w : Width) where
  | loc (l : Loc w)
  | imm (v : w.type)

namespace Src

variable {w : Width}

/-- The value of `x`, when its memory is mapped. -/
def read (s : MachineData) : Src w → Option w.type
  | .loc l => l.read s
  | .imm v => some v

/-- An access to `x` does not wrap around the address space. -/
def NoWrap : Src w → Prop
  | .loc l => l.NoWrap
  | .imm _ => True

def isMem : Src w → Bool
  | .loc l => l.isMem
  | .imm _ => false

end Src

/--
The value the model gives the immediate `i` in an operation of width `w`. An 8-bit immediate is
sign-extended to any width, and a 32-bit one to 64 bits; the others must match the width.
-/
def immValue (w : Width) : SailX86.imm → Option w.type
  | .IMM8 i => some (i.signExtend _)
  | .IMM16 i => if w = .W16 then some (i.signExtend _) else none
  | .IMM32 i => if w = .W32 ∨ w = .W64 then some (i.signExtend _) else none
  | .IMM64 i => if w = .W64 then some (i.signExtend _) else none

/-- `o` is a model operand for `x`. -/
inductive Src.Encodes {w : Width} : Src w → rmi_operand → Prop
  | reg (r : Reg w) : Encodes (.loc (.reg r)) (.rmi_REG (reg r))
  | mem (a : BitVec 64) : Encodes (.loc (.mem a)) (.rmi_MEM a)
  | imm {i : SailX86.imm} {v : w.type} : immValue w i = some v → Encodes (.imm v) (.rmi_IMM i)

section Kraken

variable [Labels] [AddressSize]

/-- Running `m` amounts to running its continuation on `a`. -/
def Yields {α : Type} (m : (α → Effects) → Effects) (a : α) : Prop :=
  ∀ ret post, (m ret).All post ↔ (ret a).All post

/-- Kraken's address expression `a` evaluates to `addr`. -/
def AddrDenotes (regs : Reg64s) (p : Std.Rco Int64) (a : AddrExpr) (addr : BitVec 64) : Prop :=
  ∃ x, Yields (a.interp regs p) x ∧ addr = x.zeroExtend 64

/-- Kraken's operand `d` denotes the location `l`, and an access to it does not wrap. -/
inductive DstDenotes (regs : Reg64s) (p : Std.Rco Int64) {w : Width} : Dst w → Loc w → Prop
  | reg (r : Reg w) : DstDenotes regs p (.reg r) (.reg r)
  | mem {a : AddrExpr} {addr : BitVec 64} :
    AddrDenotes regs p a addr → addr.toNat + w.bytes ≤ 2 ^ 64 →
    DstDenotes regs p (.mem a) (.mem addr)

/-- Kraken's operand `o` denotes `x`, and an access to it does not wrap. -/
inductive SrcDenotes (regs : Reg64s) (p : Std.Rco Int64) {w : Width} : Operand w → Src w → Prop
  | loc {d : RegOrMem w} {l : Loc w} : DstDenotes regs p d l →
    SrcDenotes regs p (.regOrMem d) (.loc l)
  | imm {c : ConstExpr} {v : Int64} : Yields (c.interp p) v →
    SrcDenotes regs p (.imm c) (.imm (v.toBitVec.truncate _))

variable {regs : Reg64s} {s : MachineData} {p : Std.Rco Int64} {w : Width}

theorem DstDenotes.noWrap {d : Dst w} {l : Loc w} (h : DstDenotes regs p d l) : l.NoWrap := by
  cases h with
  | reg r => trivial
  | mem _ hw => exact hw

theorem SrcDenotes.noWrap {o : Operand w} {x : Src w} (h : SrcDenotes regs p o x) : x.NoWrap := by
  cases h with
  | loc hd => exact hd.noWrap
  | imm _ => trivial

/-- Kraken reads a destination operand as `Loc.read` does. -/
theorem All_interp_dst {d : RegOrMem w} {l : Loc w} (h : DstDenotes s.regs p d l)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) :
    (d.interp s p ret).All post ↔ ∃ v, l.read s = some v ∧ (ret v s).All post := by
  cases h with
  | reg r => simp [RegOrMem.interp, Loc.read]
  | mem ha _ =>
    obtain ⟨x, hx, rfl⟩ := ha
    rw [RegOrMem.interp, hx, MachineData.load, Effects.All_require_read_access]
    cases hi : Mem.loadInt s.dmem (x.zeroExtend 64) w.bytes <;> simp [Loc.read, hi, Effects.All]

/-- Kraken reads a source operand as `Src.read` does. -/
theorem All_interp_src {o : Operand w} {x : Src w} (h : SrcDenotes s.regs p o x)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) :
    (o.interp s p ret).All post ↔ ∃ v, x.read s = some v ∧ (ret v s).All post := by
  cases h with
  | loc hd => exact All_interp_dst hd ret post
  | imm hc => simp [Operand.interp, hc _ _, Src.read]

/-- Kraken writes a destination operand as `Loc.write` does, provided its memory is mapped. -/
theorem All_set_dst {d : Dst w} {l : Loc w} (h : DstDenotes s.regs p d l) (v : w.type)
    (ret : MachineData → Effects) (post : MachineState → Prop) :
    (s.set d v p ret).All post ↔ (l.read s).isSome ∧ (ret (l.write s v)).All post := by
  cases h with
  | reg r => simp [MachineData.set, Loc.read, Loc.write]
  | mem ha _ =>
    obtain ⟨x, hx, rfl⟩ := ha
    rw [MachineData.set, hx, MachineData.store, Effects.All_require_write_access]
    cases hi : Mem.loadInt s.dmem (x.zeroExtend 64) w.bytes <;>
      simp [Loc.read, Loc.write, hi, Effects.All]

end Kraken

section Model

variable {c : Bool} {s : MachineData} {pc : Int64} {σ : State} {w : Width}

/-- The model reads a mapped location as `Loc.read` does. -/
theorem run_read_loc_some (h : Rel c ⟨s, pc⟩ σ) {l : Loc w} (hl : l.NoWrap) {v : w.type}
    (hv : l.read s = some v) : run (read_rm_operand_with_lock false w.bits l.rm) σ = .ok v σ := by
  cases l with
  | reg r =>
    cases hv
    exact run_read_GPR h r
  | mem a =>
    simp only [Loc.read, Option.map_eq_some_iff] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have := run_read_memory_some h w a (SailX86.Functions.create_readAccessDescriptor ()) hl hi
    cases w <;> simp [read_rm_operand_with_lock, Loc.rm, sail_run] at this ⊢ <;> simp [this]

/-- The model fails to read an unmapped location. -/
theorem run_read_loc_none (h : Rel c ⟨s, pc⟩ σ) {l : Loc w} (hl : l.NoWrap)
    (hv : l.read s = none) :
    ∃ e, run (read_rm_operand_with_lock false w.bits l.rm) σ = .error e σ := by
  cases l with
  | reg r => simp [Loc.read] at hv
  | mem a =>
    simp only [Loc.read, Option.map_eq_none_iff] at hv
    obtain ⟨e, he⟩ :=
      run_read_memory_none h w a (SailX86.Functions.create_readAccessDescriptor ()) hl hv
    refine ⟨e, ?_⟩
    cases w <;> simp [read_rm_operand_with_lock, Loc.rm, sail_run] at he ⊢ <;> simp [he]

private theorem run_read_rmi_loc {l : Loc w} {o : rmi_operand} (ho : Src.Encodes (.loc l) o) :
    run (read_rmi_operand_with_lock false w.bits o) σ =
      run (read_rm_operand_with_lock false w.bits l.rm) σ := by
  cases ho <;> cases w <;>
    simp [read_rmi_operand_with_lock, read_rm_operand_with_lock, Loc.rm, sail_run]

/-- The model reads a mapped source as `Src.read` does. -/
theorem run_read_src_some (h : Rel c ⟨s, pc⟩ σ) {x : Src w} {o : rmi_operand} (ho : x.Encodes o)
    (hx : x.NoWrap) {v : w.type} (hv : x.read s = some v) :
    run (read_rmi_operand_with_lock false w.bits o) σ = .ok v σ := by
  cases x with
  | loc l => rw [run_read_rmi_loc ho]; exact run_read_loc_some h hx hv
  | imm _ =>
    cases hv
    cases ho with | @imm i _ hi =>
    cases w <;> cases i <;>
      simp_all [immValue, read_rmi_operand_with_lock, SailX86.Functions.read_imm,
        _root_.Sail.BitVec.signExtend, sail_run]

/-- The model fails to read an unmapped source. -/
theorem run_read_src_none (h : Rel c ⟨s, pc⟩ σ) {x : Src w} {o : rmi_operand} (ho : x.Encodes o)
    (hx : x.NoWrap) (hv : x.read s = none) :
    ∃ e, run (read_rmi_operand_with_lock false w.bits o) σ = .error e σ := by
  cases x with
  | loc l => rw [run_read_rmi_loc ho]; exact run_read_loc_none h hx hv
  | imm v => simp [Src.read] at hv

/-- The model writes a location as `Loc.write` does, whether or not its memory is mapped. -/
theorem run_write_loc (h : Rel c ⟨s, pc⟩ σ) {l : Loc w} (hl : l.NoWrap) (v : w.type) :
    ∃ σ', run (write_rm_operand_with_lock false w.bits l.rm v) σ = .ok () σ' ∧
      Rel c ⟨l.write s v, pc⟩ σ' := by
  cases l with
  | reg r => exact run_write_GPR h r v
  | mem a =>
    cases w <;>
      simpa [write_rm_operand_with_lock, Loc.rm, Loc.write, sail_run] using
        run_write_memory_rel h _ a v (SailX86.Functions.create_writeAccessDescriptor ()) hl

end Model

end Kraken.X64.Sail
