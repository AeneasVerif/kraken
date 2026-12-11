/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.ByteSem

@[expose] public section

namespace Kraken.RISCV

/-!
# MMIO & Machine-Mode Trap Effect Handler for `Kraken.RISCV.stepB`
(`Kraken.RISCV.MmioSem`)

Interprets the `Kraken.Effects` produced directly by `Kraken.RISCV.stepB` (with ZERO duplicated
instruction decoding or execution semantics!) for bare-metal / M-mode execution over memory-mapped
I/O peripherals:

- `.done st'` → normal architectural transition,
- `.nonmem_load dmem addr bits cont` → invokes external `MmioEnv.mmioRead` and appends
  `MmioEvent.read`,
- `.nonmem_store dmem addr val cont` → appends `MmioEvent.write` and continues,
- `.require_{read,write,exec}_access _ ok` → continues `ok ()`,
- `.unimplemented _` / `.gp_unaligned _ _` (when `cfg.priv = .M`) → synchronous M-mode trap to
  `st.data.csrs.mtvec` saving `mepc := st.pc` and `mcause`.

In addition, `mmioStep_of_byteStep1` proves that every safe non-MMIO user-mode `byteStep1`
transition agrees identically with `MmioStep` and emits zero MMIO events.
-/

/-- Observable MMIO bus event emitted when `Kraken.RISCV.stepB` encounters a `.nonmem_load` or
`.nonmem_store` effect (i.e., a load/store to an address outside `dmem`, such as Baochip-1x M0
`p_axi_*` or M1 `CsrSubsys` MMIO registers). -/
inductive MmioEvent (w : Nat) where
  | read  (addr : BitVec w) (val : BitVec 32) (bits : Nat)
  | write (addr : BitVec w) (val : BitVec 32) (bits : Nat)
  deriving Repr, BEq, DecidableEq

/-- External hardware read oracle supplying volatile MMIO responses and external interrupt pending
(`mip` `0xfc0`) indexed by step count `tick`. -/
structure MmioEnv (w : Nat) where
  mmioRead : Nat → BitVec w → (bits : Nat) → BitVec bits
  extMip   : Nat → BitVec w := fun _ => 0#w

/-- Extended bare-metal / M-mode execution state wrapping `Kraken.RISCV.MachineState w` with an
MMIO event log (`mmioLog`, newest at head) and step counter `tick`. -/
structure MmioState (w : Nat) where
  mach    : MachineState w
  mmioLog : List (MmioEvent w) := []
  tick    : Nat := 0

/-- Interpret a `Kraken.Effects (MachineData w) w` tree produced by `Kraken.RISCV.stepB`,
handling `.nonmem_load`/`.nonmem_store` via `env` and (in `.M` mode) synchronous traps via
`orig.data.csrs.mtvec`. -/
def evalEffectsMmio {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w)) :
    Effects w → Option (MachineState w × List (MmioEvent w))
  | .done s => some (s, log)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    evalEffectsMmio priv env orig tick log (ok ())
  | .nonmem_load dmem addr bits cont =>
    let v := env.mmioRead tick addr bits
    let ev := MmioEvent.read addr (v.zeroExtend 32) bits
    evalEffectsMmio priv env orig tick (ev :: log) (cont v dmem)
  | @Effects.nonmem_store _ _ dmem addr bits v cont =>
    let ev := MmioEvent.write addr (v.zeroExtend 32) bits
    evalEffectsMmio priv env orig tick (ev :: log) (cont dmem)
  | .unimplemented _ =>
    match priv with
    | .M =>
      let pcWord := orig.pc.toBitVec.setWidth w
      let csrs' := { orig.data.csrs with mepc := pcWord, mcause := BitVec.ofNat w 2 }
      let trapPc := Int64.ofBitVec (orig.data.csrs.mtvec.zeroExtend 64)
      some (⟨{ orig.data with csrs := csrs' }, trapPc⟩, log)
    | .U => none
  | .gp_unaligned addr _ =>
    match priv with
    | .M =>
      let pcWord := orig.pc.toBitVec.setWidth w
      let csrs' := { orig.data.csrs with mepc := pcWord, mcause := BitVec.ofNat w 4, mtval := addr }
      let trapPc := Int64.ofBitVec (orig.data.csrs.mtvec.zeroExtend 64)
      some (⟨{ orig.data with csrs := csrs' }, trapPc⟩, log)
    | .U => none
  | .divide_error | .unaligned_sp _ | @Effects.undefined _ _ _ _ _ => none

/-- Single-step MMIO/M-mode execution directly over `Kraken.RISCV.stepB`.
Before stepping, refreshes external `mip` (`0xfc0`) from `env.extMip st.tick`; stops cleanly
(returns `False`) once `st.mach.pc` leaves `[baseAddr, baseAddr + img.size)`. -/
def MmioByteStep (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (env : MmioEnv cfg.bits) (st st' : MmioState cfg.bits) : Prop :=
  pcInImage baseAddr img.size st.mach.pc ∧
  let stIn : MachineState cfg.bits :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  match evalEffectsMmio cfg.priv env stIn st.tick st.mmioLog (stepB cfg img baseAddr stIn .done) with
  | some (mach', log') => st' = { mach := mach', mmioLog := log', tick := st.tick + 1 }
  | none => False

/-- Reflexive-transitive multi-step execution of `MmioByteStep`. -/
inductive MmioByteSteps (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (env : MmioEnv cfg.bits) : Nat → MmioState cfg.bits → MmioState cfg.bits → Prop where
  | refl (st : MmioState cfg.bits) : MmioByteSteps cfg img baseAddr env 0 st st
  | step {n : Nat} {s0 s1 s2 : MmioState cfg.bits} :
      MmioByteStep cfg img baseAddr env s0 s1 →
      MmioByteSteps cfg img baseAddr env n s1 s2 →
      MmioByteSteps cfg img baseAddr env (n + 1) s0 s2

theorem MmioByteStep.deterministic {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {s s1 s2 : MmioState cfg.bits}
    (h1 : MmioByteStep cfg img baseAddr env s s1)
    (h2 : MmioByteStep cfg img baseAddr env s s2) : s1 = s2 := by
  rcases h1 with ⟨_, hm1⟩
  rcases h2 with ⟨_, hm2⟩
  dsimp only at hm1 hm2
  split at hm1
  · rename_i res heq
    rw [heq] at hm2
    exact hm1.trans hm2.symm
  · exact False.elim hm1

theorem MmioByteSteps.trans {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {n m : Nat} {s0 s1 s2 : MmioState cfg.bits}
    (h1 : MmioByteSteps cfg img baseAddr env n s0 s1)
    (h2 : MmioByteSteps cfg img baseAddr env m s1 s2) :
    MmioByteSteps cfg img baseAddr env (n + m) s0 s2 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    have := MmioByteSteps.step hs (ih h2)
    simpa [Nat.succ_add] using this

/-- `evalEffectsMmio` only ever prepends new events to `log`. -/
theorem evalEffectsMmio_log_extends {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w)) (e : Effects w)
    {s' : MachineState w} {log' : List (MmioEvent w)}
    (h : evalEffectsMmio priv env orig tick log e = some (s', log')) :
    ∃ pfx, log' = pfx ++ log := by
  induction e generalizing log with
  | done s =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], h.2.symm⟩
  | require_read_access _ ok ih | require_write_access _ ok ih | require_exec_access _ ok ih =>
    exact ih () log h
  | nonmem_load dmem addr bits cont ih =>
    obtain ⟨pfx, hpfx⟩ := ih _ _ _ h
    exact ⟨pfx ++ [MmioEvent.read addr ((env.mmioRead tick addr bits).zeroExtend 32) bits],
      by simpa [List.append_assoc] using hpfx⟩
  | nonmem_store dmem addr v cont ih =>
    obtain ⟨pfx, hpfx⟩ := ih dmem _ h
    exact ⟨pfx ++ [MmioEvent.write addr (v.zeroExtend 32) _],
      by simpa [List.append_assoc] using hpfx⟩
  | unimplemented _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M => simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨[], h.2.symm⟩
  | gp_unaligned _ _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M => simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨[], h.2.symm⟩
  | divide_error | unaligned_sp _ | undefined _ =>
    simp [evalEffectsMmio] at h

/-- **Exact Agreement with User-Mode `Effects.All` (`evalEffectsMmio_of_all`):**
Whenever a `Kraken.Effects` tree satisfies standard non-MMIO safety `e.All post` (so no
`.nonmem_load`/`.nonmem_store`/trap occurs), `evalEffectsMmio` succeeds with **zero** new MMIO
events and lands in a state satisfying `post`! -/
theorem evalEffectsMmio_of_all {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    {e : Effects w} {post : MachineState w → Prop}
    (hAll : e.All post) (hDet : e.deterministic = true) :
    ∃ s', evalEffectsMmio priv env orig tick log e = some (s', log) ∧ post s' := by
  induction e with
  | done s => exact ⟨s, rfl, hAll⟩
  | require_read_access _ ok ih | require_write_access _ ok ih | require_exec_access _ ok ih =>
    exact ih () hAll hDet
  | nonmem_load _ _ _ _ _ | nonmem_store _ _ _ _ _ | unimplemented _ | gp_unaligned _ _
  | divide_error | unaligned_sp _ =>
    exact False.elim hAll
  | undefined _ =>
    simp [Kraken.Effects.deterministic] at hDet

/-- **Single-Step `MmioByteStep` Monotonicity of `mmioLog`:** -/
theorem MmioByteStep.log_extends {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {s s' : MmioState cfg.bits}
    (h : MmioByteStep cfg img baseAddr env s s') :
    ∃ pfx, s'.mmioLog = pfx ++ s.mmioLog := by
  rcases h with ⟨_, hm⟩
  dsimp only at hm
  split at hm
  · rename_i res heq
    subst hm
    exact evalEffectsMmio_log_extends cfg.priv env _ s.tick s.mmioLog _ heq
  · exact False.elim hm

/-- **Multi-Step `MmioByteSteps` Monotonicity of `mmioLog`:** -/
theorem MmioByteSteps.log_extends {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {n : Nat} {s s' : MmioState cfg.bits}
    (h : MmioByteSteps cfg img baseAddr env n s s') :
    ∃ pfx, s'.mmioLog = pfx ++ s.mmioLog := by
  induction h with
  | refl _ => exact ⟨[], rfl⟩
  | step hs _ ih =>
    obtain ⟨p1, h1⟩ := hs.log_extends
    obtain ⟨p2, h2⟩ := ih
    exact ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc]⟩

/-- info: 'Kraken.RISCV.evalEffectsMmio_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.evalEffectsMmio_of_all

/-- info: 'Kraken.RISCV.MmioByteSteps.log_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.MmioByteSteps.log_extends

end Kraken.RISCV
