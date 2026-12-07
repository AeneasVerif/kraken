import Kraken.X64.OmniSemantics
import Kraken.X64.Sail.Attr
import Kraken.X64.Sail.SailX86.TinyX86

/-!
# Running the Sail model

The Sail model is `rems-project/sail-tiny-x86`, translated to Lean in `Kraken/X64/Sail/SailX86`
(see `generate.sh`). This file runs its computations on a state, relates that state to Kraken's,
and shows that the model's register accessors agree with Kraken's.
-/

open Sail.ArchSem (SequentialState interpretSailEffects FreeM interpretInstructionEffect)
open Sail.ArchSem.PreSail (readReg writeReg)
open SailX86 (Register)
open SailX86.Functions (GPRs read_GPR write_GPR)

namespace Kraken.X64.Sail

/-- The state of the Sail model under its sequential interpretation. -/
abbrev State := SequentialState SailX86.RegisterType

/-- Runs a computation of the Sail model from `σ`. -/
def run {α : Type} (m : SailX86.SailM α) (σ : State) :
    EStateM.Result (_root_.Sail.Error SailX86.exception) State α :=
  (interpretSailEffects m).run σ

@[sail_run] theorem run_pure {α : Type} (a : α) (σ : State) : run (pure a) σ = .ok a σ := rfl

@[sail_run] theorem run_bind {α β : Type} (m : SailX86.SailM α) (f : α → SailX86.SailM β)
    (σ : State) :
    run (m >>= f) σ = match run m σ with
      | .ok a σ' => run (f a) σ'
      | .error e σ' => .error e σ' := by
  induction m generalizing σ with
  | pure a => rfl
  | impure eff cont ih =>
    simp only [run, interpretSailEffects, bind, FreeM.bind, FreeM.liftM, EStateM.run,
      EStateM.bind] at ih ⊢
    split <;> simp_all

theorem run_readReg {r : Register} {σ : State} {v : SailX86.RegisterType r}
    (h : σ.regs.get? r = some v) : run (readReg r) σ = .ok v σ := by
  simp only [run, interpretSailEffects, readReg, FreeM.liftM, interpretInstructionEffect,
    EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, h]
  rfl

/- `simp` cannot use `run_readReg` for a register that is not yet known, because the type of the
result depends on the register. -/
attribute [sail_run] SailX86.readReg SailX86.writeReg

@[sail_run] theorem run_readReg_rflags {σ : State} {v : BitVec 64}
    (h : σ.regs.get? Register.rflags = some v) :
    run (α := BitVec 64) (readReg Register.rflags) σ = .ok v σ :=
  run_readReg h

@[sail_run] theorem run_readReg_rip {σ : State} {v : BitVec 64}
    (h : σ.regs.get? Register.rip = some v) :
    run (α := BitVec 64) (readReg Register.rip) σ = .ok v σ :=
  run_readReg h

@[sail_run] theorem run_readReg_rsp {σ : State} {v : BitVec 64}
    (h : σ.regs.get? Register.rsp = some v) :
    run (α := BitVec 64) (readReg Register.rsp) σ = .ok v σ :=
  run_readReg h

/-- A second write to a register replaces the first. -/
theorem insert_insert (m : Std.ExtDHashMap Register SailX86.RegisterType) (r : Register)
    (a b : SailX86.RegisterType r) : (m.insert r a).insert r b = m.insert r b := by
  apply Std.ExtDHashMap.ext_get?
  intro k
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> rfl

@[sail_run] theorem run_writeReg (r : Register) (v : SailX86.RegisterType r) (σ : State) :
    run (writeReg r v) σ = .ok ⟨⟩ { σ with regs := σ.regs.insert r v } := rfl

@[sail_run] theorem run_assert (b : Bool) (msg : String) (σ : State) :
    run (SailX86.assert b msg) σ = if b then .ok () σ else .error (.Assertion msg) σ := by
  cases b <;> rfl

@[sail_run] theorem run_throw {α : Type} (e : _root_.Sail.Error SailX86.exception) (σ : State) :
    run (α := α) (throw e) σ = .error e σ := rfl

/-- The index of `r` in the model's table of general-purpose registers. -/
def gprIndex : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- The model's name for the register `r`. -/
def reg {w : Width} : Reg w → SailX86.reg
  | .low r _ => .REG_NORMAL (gprIndex r)
  | .ah => .REG_HIGH_BYTE 0
  | .ch => .REG_HIGH_BYTE 1
  | .dh => .REG_HIGH_BYTE 2
  | .bh => .REG_HIGH_BYTE 3

/-- The model's value of the general-purpose register `r`. -/
def gpr? (σ : State) : Reg64 → Option (BitVec 64)
  | .rax => σ.regs.get? Register.rax | .rcx => σ.regs.get? Register.rcx
  | .rdx => σ.regs.get? Register.rdx | .rbx => σ.regs.get? Register.rbx
  | .rsp => σ.regs.get? Register.rsp | .rbp => σ.regs.get? Register.rbp
  | .rsi => σ.regs.get? Register.rsi | .rdi => σ.regs.get? Register.rdi
  | .r8 => σ.regs.get? Register.r8 | .r9 => σ.regs.get? Register.r9
  | .r10 => σ.regs.get? Register.r10 | .r11 => σ.regs.get? Register.r11
  | .r12 => σ.regs.get? Register.r12 | .r13 => σ.regs.get? Register.r13
  | .r14 => σ.regs.get? Register.r14 | .r15 => σ.regs.get? Register.r15

/-- The model's state after writing `v` to the general-purpose register `r`. -/
def setGpr (σ : State) (r : Reg64) (v : BitVec 64) : State :=
  { σ with regs := match r with
      | .rax => σ.regs.insert Register.rax v | .rcx => σ.regs.insert Register.rcx v
      | .rdx => σ.regs.insert Register.rdx v | .rbx => σ.regs.insert Register.rbx v
      | .rsp => σ.regs.insert Register.rsp v | .rbp => σ.regs.insert Register.rbp v
      | .rsi => σ.regs.insert Register.rsi v | .rdi => σ.regs.insert Register.rdi v
      | .r8 => σ.regs.insert Register.r8 v | .r9 => σ.regs.insert Register.r9 v
      | .r10 => σ.regs.insert Register.r10 v | .r11 => σ.regs.insert Register.r11 v
      | .r12 => σ.regs.insert Register.r12 v | .r13 => σ.regs.insert Register.r13 v
      | .r14 => σ.regs.insert Register.r14 v | .r15 => σ.regs.insert Register.r15 v }

@[sail_run] theorem run_reg_deref_gpr {r : Reg64} {σ : State} {v : BitVec 64}
    (h : gpr? σ r = some v) :
    run (SailX86.reg_deref (GetElem?.getElem! GPRs (gprIndex r))) σ = .ok v σ := by
  cases r <;>
    simp [gprIndex, GPRs, SailX86.reg_deref, Sail.ArchSem.PreSail.reg_deref,
      Sail.ArchSem.PreSail.readRegRef] <;>
    exact run_readReg h

@[sail_run] theorem run_writeRegRef_gpr (r : Reg64) (v : BitVec 64) (σ : State) :
    run (SailX86.writeRegRef (GetElem?.getElem! GPRs (gprIndex r)) v) σ = .ok () (setGpr σ r v) := by
  cases r <;>
    simp [gprIndex, GPRs, SailX86.writeRegRef, Sail.ArchSem.PreSail.writeRegRef, run_writeReg] <;>
    rfl

theorem gpr?_setGpr (σ : State) (r r' : Reg64) (v : BitVec 64) :
    gpr? (setGpr σ r v) r' = if r = r' then some v else gpr? σ r' := by
  cases r <;> cases r' <;> simp [gpr?, setGpr, Std.ExtDHashMap.get?_insert]

/-- `f` and the model's `rflags` agree on PF, ZF, SF and OF, and on CF and AF when `carry` holds. -/
def FlagsRel (carry : Bool) (f : StatusFlags) (fl : BitVec 64) : Prop :=
  f.pf = fl[2] ∧ f.zf = fl[6] ∧ f.sf = fl[7] ∧ f.of = fl[11] ∧
    (carry → f.cf = fl[0] ∧ f.af = fl[4])

/--
`m` and `σ` agree on the general-purpose registers, the flags (see `FlagsRel`), the data memory
and the program counter.

The vector registers and DF, which the model does not have, are left out.
-/
structure Rel (carry : Bool) (m : MachineState) (σ : State) : Prop where
  regs : ∀ r, gpr? σ r = some (m.data.regs.get64 r)
  flags : ∃ fl, σ.regs.get? Register.rflags = some fl ∧ FlagsRel carry m.data.status fl
  mem : ∀ a : BitVec 64, σ.mem.get? a.toNat = (m.data.dmem.get? a).map (·.toBitVec)
  rip : σ.regs.get? Register.rip = some m.pc.toBitVec

private theorem get64_set64 (regs : Reg64s) (r r' : Reg64) (v : BitVec 64) :
    (regs.set64 r v).get64 r' = if r = r' then v else regs.get64 r' := by
  cases r <;> cases r' <;> rfl

/-- Writing a general-purpose register on both sides preserves `Rel`. -/
theorem Rel.write_gpr {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ) (r : Reg64)
    (v : BitVec 64) :
    Rel c ⟨{ m.data with regs := m.data.regs.set64 r v }, m.pc⟩ (setGpr σ r v) where
  regs r' := by rw [gpr?_setGpr, get64_set64, h.regs r']; split <;> rfl
  flags := by
    obtain ⟨fl, hfl, hrel⟩ := h.flags
    exact ⟨fl, by cases r <;> simpa [setGpr, Std.ExtDHashMap.get?_insert] using hfl, hrel⟩
  mem := h.mem
  rip := by cases r <;> simpa [setGpr, Std.ExtDHashMap.get?_insert] using h.rip

/-- The model's state after writing `fl` to `rflags`. -/
def setRflags (σ : State) (fl : BitVec 64) : State :=
  { σ with regs := σ.regs.insert Register.rflags fl }

/-- Writing related flags on both sides preserves `Rel`. -/
theorem Rel.write_rflags {c c' : Bool} {m : MachineState} {σ : State} (h : Rel c m σ)
    {f : StatusFlags} {fl : BitVec 64} (hf : FlagsRel c' f fl) :
    Rel c' ⟨{ m.data with status := f }, m.pc⟩ (setRflags σ fl) where
  regs r := by
    rw [← h.regs r]
    cases r <;> simp [gpr?, setRflags, Std.ExtDHashMap.get?_insert]
  flags := ⟨fl, by simp [setRflags], hf⟩
  mem := h.mem
  rip := by simpa [setRflags, Std.ExtDHashMap.get?_insert] using h.rip

/-- Moving the program counter on both sides preserves `Rel`. -/
theorem Rel.write_rip {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ) (pc : Int64) :
    Rel c ⟨m.data, pc⟩ { σ with regs := σ.regs.insert Register.rip pc.toBitVec } where
  regs r := by
    rw [← h.regs r]
    cases r <;> simp [gpr?, Std.ExtDHashMap.get?_insert]
  flags := by
    obtain ⟨fl, hfl, hrel⟩ := h.flags
    exact ⟨fl, by simpa [Std.ExtDHashMap.get?_insert] using hfl, hrel⟩
  mem := h.mem
  rip := by simp

/-- The model reads the register `r` as Kraken does. -/
theorem run_read_GPR {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ) {w : Width}
    (r : Reg w) : run (read_GPR w.bits (reg r)) σ = .ok (m.data.regs.get r) σ := by
  cases r with
  | low r w =>
    cases w <;>
      simp [read_GPR, reg, sail_run, h.regs r, Reg64s.get, Reg.base, Reg.offset, BitVec.take,
        BitVec.drop, _root_.Sail.BitVec.extractLsb] <;>
      bv_decide
  | ah =>
    have := run_reg_deref_gpr (h.regs .rax)
    simp [gprIndex] at this
    simp [read_GPR, reg, sail_run, this, Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop,
      _root_.Sail.BitVec.extractLsb]
    generalize m.data.regs.get64 _ = x
    change BitVec 64 at x
    bv_decide
  | bh =>
    have := run_reg_deref_gpr (h.regs .rbx)
    simp [gprIndex] at this
    simp [read_GPR, reg, sail_run, this, Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop,
      _root_.Sail.BitVec.extractLsb]
    generalize m.data.regs.get64 _ = x
    change BitVec 64 at x
    bv_decide
  | ch =>
    have := run_reg_deref_gpr (h.regs .rcx)
    simp [gprIndex] at this
    simp [read_GPR, reg, sail_run, this, Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop,
      _root_.Sail.BitVec.extractLsb]
    generalize m.data.regs.get64 _ = x
    change BitVec 64 at x
    bv_decide
  | dh =>
    have := run_reg_deref_gpr (h.regs .rdx)
    simp [gprIndex] at this
    simp [read_GPR, reg, sail_run, this, Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop,
      _root_.Sail.BitVec.extractLsb]
    generalize m.data.regs.get64 _ = x
    change BitVec 64 at x
    bv_decide

private theorem set64_set64 (regs : Reg64s) (r : Reg64) (x y : BitVec 64) :
    (regs.set64 r x).set64 r y = regs.set64 r y := by
  cases r <;> rfl

private theorem updateSubrange_low8 (x : BitVec 64) (v : BitVec 8) :
    _root_.Sail.BitVec.updateSubrange x 7 0 v = x.replaceLow v := by
  simp [_root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange', BitVec.replaceLow,
    BitVec.drop]
  bv_decide

private theorem updateSubrange_low16 (x : BitVec 64) (v : BitVec 16) :
    _root_.Sail.BitVec.updateSubrange x 15 0 v = x.replaceLow v := by
  simp [_root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange', BitVec.replaceLow,
    BitVec.drop]
  bv_decide

private theorem updateSubrange_low32 (x : BitVec 64) (v : BitVec 32) :
    _root_.Sail.BitVec.updateSubrange (_root_.Sail.BitVec.updateSubrange x 63 32 0#32) 31 0 v =
      v.zeroExtend 64 := by
  simp [_root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange']
  bv_decide

private theorem updateSubrange_low64 (x v : BitVec 64) :
    _root_.Sail.BitVec.updateSubrange x 63 0 v = v := by
  simp [_root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange']

private theorem updateSubrange_high (x : BitVec 64) (v : BitVec 8) :
    _root_.Sail.BitVec.updateSubrange x 15 8 v =
      x.replaceLow (BitVec.append v ((x.drop 0).take 8)) := by
  simp [_root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange', BitVec.replaceLow,
    BitVec.drop, BitVec.take]
  bv_decide

/-- The model writes the register `r` as Kraken does. -/
theorem run_write_GPR {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ) {w : Width}
    (r : Reg w) (v : w.type) :
    ∃ σ', run (write_GPR w.bits (reg r) v) σ = .ok () σ' ∧ Rel c ⟨m.data.setReg r v, m.pc⟩ σ' := by
  cases r with
  | low r w =>
    cases w <;> simp [write_GPR, reg, sail_run, h.regs r, gpr?_setGpr]
    · simpa [MachineData.setReg, Reg64s.set, updateSubrange_low8] using h.write_gpr r _
    · simpa [MachineData.setReg, Reg64s.set, updateSubrange_low16] using h.write_gpr r _
    · simpa [MachineData.setReg, Reg64s.set, set64_set64, updateSubrange_low32] using
        (h.write_gpr r (_root_.Sail.BitVec.updateSubrange (m.data.regs.get64 r) 63 32 0#32)).write_gpr
          r (BitVec.zeroExtend 64 v)
    · simpa [MachineData.setReg, Reg64s.set, updateSubrange_low64] using h.write_gpr r v
  | ah =>
    have := run_reg_deref_gpr (h.regs .rax)
    simp [gprIndex] at this
    have hw := run_writeRegRef_gpr .rax (_root_.Sail.BitVec.updateSubrange (m.data.regs.get64 .rax) 15 8 v) σ
    simp [gprIndex] at hw
    simp [write_GPR, reg, sail_run, this, hw]
    simpa [MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, updateSubrange_high]
      using h.write_gpr .rax _
  | bh =>
    have := run_reg_deref_gpr (h.regs .rbx)
    simp [gprIndex] at this
    have hw := run_writeRegRef_gpr .rbx (_root_.Sail.BitVec.updateSubrange (m.data.regs.get64 .rbx) 15 8 v) σ
    simp [gprIndex] at hw
    simp [write_GPR, reg, sail_run, this, hw]
    simpa [MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, updateSubrange_high]
      using h.write_gpr .rbx _
  | ch =>
    have := run_reg_deref_gpr (h.regs .rcx)
    simp [gprIndex] at this
    have hw := run_writeRegRef_gpr .rcx (_root_.Sail.BitVec.updateSubrange (m.data.regs.get64 .rcx) 15 8 v) σ
    simp [gprIndex] at hw
    simp [write_GPR, reg, sail_run, this, hw]
    simpa [MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, updateSubrange_high]
      using h.write_gpr .rcx _
  | dh =>
    have := run_reg_deref_gpr (h.regs .rdx)
    simp [gprIndex] at this
    have hw := run_writeRegRef_gpr .rdx (_root_.Sail.BitVec.updateSubrange (m.data.regs.get64 .rdx) 15 8 v) σ
    simp [gprIndex] at hw
    simp [write_GPR, reg, sail_run, this, hw]
    simpa [MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, updateSubrange_high]
      using h.write_gpr .rdx _

/-- Kraken's operation `op`, located at `p`, run from `s` to a final machine state. -/
def step [Labels] [AddressSize] {w : Width} (op : Operation w) (p : Std.Rco Int64)
    (s : MachineData) : Effects :=
  op.interp p s (fun s' => .done ⟨s', p.upper⟩) (fun t s' => .done ⟨s', t⟩)

/--
Whatever Kraken guarantees of `e` holds of a machine state related, by `Rel c`, to the state in
which the model's `m` ends. In particular, `m` succeeds whenever `e` cannot fail.
-/
def Refines [Labels] (c : Bool) (e : Effects) (m : SailX86.SailM Unit) (σ : State) : Prop :=
  ∀ post, e.All post → ∃ σ' m', run m σ = .ok () σ' ∧ Rel c m' σ' ∧ post m'

/-- Kraken's `e` cannot fail when the model's `m` succeeds. -/
def Safe [Labels] (e : Effects) (m : SailX86.SailM Unit) (σ : State) : Prop :=
  ∀ σ', run m σ = .ok () σ' → e.All fun _ => True

end Kraken.X64.Sail
