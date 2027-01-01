/-
Copyright (c) 2026 Kraken Contributors. All rights reserved.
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
- `.unimplemented msg` / `.gp_unaligned _ _` (when `cfg.priv = .M`) → synchronous M-mode trap to
  `st.data.csrs.mtvec &&& ~~~3#w` updating `mstatus` (`MPIE := MIE; MIE := 0; MPP := 0b11`),
  `mepc := st.pc`, `mcause`, and `mtval` — except out-of-model privilege drops
  (`"MRET to non-M privilege"`, `MPP ≠ 3`), which return `none` (stuck) rather than fabricating a
  trap.

In addition, `evalEffectsMmio_of_all` proves that every deterministic safe non-MMIO `Effects.All`
transition agrees identically with `evalEffectsMmio` and emits zero MMIO events.
-/

/-- Observable MMIO bus event emitted when `Kraken.RISCV.stepB` encounters a `.nonmem_load` or
`.nonmem_store` effect (i.e., a load/store to an address outside `dmem`, such as memory-mapped
peripheral or interrupt controller registers). -/
inductive MmioEvent (w : Nat) where
  | read  (addr : BitVec w) (val : BitVec w) (bits : Nat)
  | write (addr : BitVec w) (val : BitVec w) (bits : Nat)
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

/-- Construct the post-trap M-mode architectural state per RISC-V Privileged Spec §3.1.6.1:
saves `MPIE := MIE`, clears `MIE := 0`, sets `MPP := 0b11` (M-mode), records `mepc`, `mcause`,
`mtval`, and redirects `pc` to direct-mode `mtvec &&& ~~~3#w`. -/
def mModeTrap {w : Nat} (orig : MachineState w) (cause : Nat) (tval : BitVec w) :
    MachineState w :=
  let pcWord := orig.pc.toBitVec.setWidth w
  let ms := orig.data.csrs.mstatus
  let mie := (ms.ushiftRight 3) &&& 1#w
  let ms' := (ms &&& ~~~(0x1888#w)) ||| (mie <<< 7) ||| 0x1800#w
  let csrs' := { orig.data.csrs with
    mstatus := ms'
    mepc    := pcWord
    mcause  := BitVec.ofNat w cause
    mtval   := tval }
  let trapPc := Int64.ofBitVec ((orig.data.csrs.mtvec &&& ~~~3#w).zeroExtend 64)
  ⟨{ orig.data with csrs := csrs' }, trapPc⟩

/-- Classify the RISC-V exception `mcause` for `.gp_unaligned` from the fetched instruction
(`0` = instruction address misaligned, `4` = load address misaligned, `6` = store/AMO address
misaligned). -/
def unalignedCauseOfStep (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (pc : Int64) : Nat :=
  match fetchDecode cfg img baseAddr pc with
  | some (_, ins) =>
    match ins.op with
    | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _
    | .BLTU _ _ _ | .BGEU _ _ _ | .MRET => 0
    | .SB _ _ | .SH _ _ | .SW _ _ | .SD _ _ | .SC_W _ _ _ | .AMO_W _ _ _ _ => 6
    | _ => 4
  | none => 0

def bytesPrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && bytesPrefix as bs

def bytesInfix (needle : List UInt8) : List UInt8 → Bool
  | [] => needle.isEmpty
  | b :: bs => bytesPrefix needle (b :: bs) || bytesInfix needle bs

def strHasPrefix (pfx s : String) : Bool :=
  bytesPrefix pfx.toByteArray.data.toList s.toByteArray.data.toList

def strHasSuffix (sfx s : String) : Bool :=
  bytesPrefix sfx.toByteArray.data.toList.reverse s.toByteArray.data.toList.reverse

def strContains (needle s : String) : Bool :=
  bytesInfix needle.toByteArray.data.toList s.toByteArray.data.toList

/-- Fail-closed positive allowlist of `.unimplemented msg` tags that correspond to architectural
M-mode synchronous traps (`"ecall"` → `mcause = 11`, `"ebreak"` → `mcause = 3`, or an
illegal-instruction fault from `stepB` / `Operation.interp` → `mcause = 2`).
Out-of-model conditions (`"MRET to non-M privilege"`, `"stepB: truncated ..."`, `Directive.interp`
data-directive execution, and any unrecognized `.unimplemented` message) return `false` (`none`). -/
def isMModeTrapMsg (msg : String) : Bool :=
  if strHasPrefix "stepB: truncated " msg then false
  else
    msg == "ecall" ||
    msg == "ebreak" ||
    strHasPrefix "illegal:" msg ||
    strHasPrefix "stepB: illegal " msg ||
    msg == "compressed instruction with C disabled" ||
    msg == "CSR privilege violation" ||
    msg == "MRET requires M-mode" ||
    msg == "WFI requires M-mode" ||
    strHasSuffix " disabled" msg ||
    strHasSuffix " is RV64-only" msg ||
    msg == "RV64-only 32-bit word instruction on RV32" ||
    strHasSuffix " shift amount out of range" msg ||
    strContains " requires RV" msg

/-- Interpret a `Kraken.Effects (MachineData w) w` tree produced by `Kraken.RISCV.stepB`,
handling `.nonmem_load`/`.nonmem_store` via `env` and (in `.M` mode) synchronous traps matching
`isMModeTrapMsg` via `mModeTrap` (`mcause = 11` for `ecall`, `3` for `ebreak`, `2` for illegal
instruction, and `unalignedCause` ∈ `{0, 4, 6}` for `.gp_unaligned`). Out-of-model conditions
(`"MRET to non-M privilege"`, `"stepB: truncated ..."`, and unrecognized `.unimplemented` strings)
fail closed to `none` (stuck) rather than fabricating an illegal-instruction trap. -/
def evalEffectsMmio {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    (e : Effects w) (unalignedCause : Nat := 4) :
    Option (MachineState w × List (MmioEvent w)) :=
  match e with
  | .done s => some (s, log)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    evalEffectsMmio priv env orig tick log (ok ()) unalignedCause
  | .nonmem_load dmem addr bytes cont =>
    let bits := bytes * 8
    let v := env.mmioRead tick addr bits
    let ev := MmioEvent.read addr (v.zeroExtend w) bits
    evalEffectsMmio priv env orig tick (ev :: log) (cont (v.toBytes bytes) dmem) unalignedCause
  | .nonmem_store dmem addr bs cont =>
    let bits := bs.length * 8
    let v : BitVec w := BitVec.ofBytes w bs
    let ev := MmioEvent.write addr v bits
    evalEffectsMmio priv env orig tick (ev :: log) (cont dmem) unalignedCause
  | .unimplemented msg =>
    match priv with
    | .M =>
      if !isMModeTrapMsg msg then none
      else
        let pcWord := orig.pc.toBitVec.setWidth w
        let (cause, tval) :=
          if msg == "ecall" then (11, 0#w)
          else if msg == "ebreak" then (3, pcWord)
          else (2, 0#w)
        some (mModeTrap orig cause tval, log)
    | .U => none
  | .gp_unaligned addr _ =>
    match priv with
    | .M => some (mModeTrap orig unalignedCause addr, log)
    | .U => none
  | .divide_error | .unaligned_sp _ | .nonmem_rmw .. | @Effects.undefined _ _ _ _ _ => none

/-- Single-step MMIO/M-mode execution directly over `Kraken.RISCV.stepB`.
Before stepping, refreshes external `mip` (`0xfc0`) from `env.extMip st.tick`; stops cleanly
(returns `False`) once `st.mach.pc` leaves `[baseAddr, baseAddr + img.size)`. -/
def MmioByteStep (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (env : MmioEnv cfg.bits) (st st' : MmioState cfg.bits) : Prop :=
  pcInImage baseAddr img.size st.mach.pc ∧
  let stIn : MachineState cfg.bits :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  let uCause := unalignedCauseOfStep cfg img baseAddr stIn.pc
  match evalEffectsMmio cfg.priv env stIn st.tick st.mmioLog
      (stepB cfg img baseAddr stIn .done) uCause with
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
    (uCause : Nat := 4)
    {s' : MachineState w} {log' : List (MmioEvent w)}
    (h : evalEffectsMmio priv env orig tick log e uCause = some (s', log')) :
    ∃ pfx, log' = pfx ++ log := by
  induction e generalizing log with
  | done s =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], h.2.symm⟩
  | require_read_access _ ok ih | require_write_access _ ok ih | require_exec_access _ ok ih =>
    exact ih () log h
  | nonmem_load dmem addr bytes cont ih =>
    obtain ⟨pfx, hpfx⟩ := ih _ _ _ h
    let bits := bytes * 8
    exact ⟨pfx ++ [MmioEvent.read addr ((env.mmioRead tick addr bits).zeroExtend w) bits],
      by simpa [List.append_assoc] using hpfx⟩
  | nonmem_store dmem addr bs cont ih =>
    obtain ⟨pfx, hpfx⟩ := ih dmem _ h
    exact ⟨pfx ++ [MmioEvent.write addr (BitVec.ofBytes w bs) (bs.length * 8)],
      by simpa [List.append_assoc] using hpfx⟩
  | unimplemented _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M =>
      dsimp only [evalEffectsMmio] at h
      split at h
      · cases h
      · injection h with hp; exact ⟨[], (congrArg Prod.snd hp).symm⟩
  | gp_unaligned _ _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M => simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨[], h.2.symm⟩
  | divide_error | unaligned_sp _ | nonmem_rmw _ _ _ _ _ | undefined _ =>
    simp [evalEffectsMmio] at h

/-- **Exact Agreement with User-Mode `Effects.All` (`evalEffectsMmio_of_all`):**
Whenever a `Kraken.Effects` tree satisfies standard non-MMIO safety `e.All post` (so no
`.nonmem_load`/`.nonmem_store`/trap occurs), `evalEffectsMmio` succeeds with **zero** new MMIO
events and lands in a state satisfying `post`! -/
theorem evalEffectsMmio_of_all {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    {e : Effects w} {post : MachineState w → Prop} (uCause : Nat := 4)
    (hAll : e.All post) (hDet : e.deterministic = true) :
    ∃ s', evalEffectsMmio priv env orig tick log e uCause = some (s', log) ∧ post s' := by
  induction e with
  | done s => exact ⟨s, rfl, hAll⟩
  | require_read_access _ ok ih | require_write_access _ ok ih | require_exec_access _ ok ih =>
    exact ih () hAll hDet
  | nonmem_load _ _ _ _ _ | nonmem_store _ _ _ _ _ | nonmem_rmw _ _ _ _ _ _
  | unimplemented _ | gp_unaligned _ _
  | divide_error | unaligned_sp _ =>
    exact False.elim hAll
  | undefined _ =>
    simp [Kraken.Effects.deterministic] at hDet

/-- Out-of-model `MRET` to a non-M privilege (`mstatus.MPP ≠ 3`) is stuck (`none`), never
fabricating an architectural illegal-instruction trap (`mcause = 2`). -/
theorem evalEffectsMmio_mret_nonM_none {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w)) (uCause : Nat) :
    evalEffectsMmio priv env orig tick log (.unimplemented "MRET to non-M privilege") uCause =
      none := by
  cases priv <;> rfl

/-- Out-of-model image-boundary truncation (`"stepB: truncated ..."`) is stuck (`none`), never
fabricating an architectural illegal-instruction trap (`mcause = 2`). -/
theorem evalEffectsMmio_truncated_none {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w)) (uCause : Nat)
    (rest : String) :
    evalEffectsMmio priv env orig tick log
      (.unimplemented ("stepB: truncated " ++ rest)) uCause = none := by
  cases priv <;> rfl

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
    exact evalEffectsMmio_log_extends cfg.priv env _ s.tick s.mmioLog _ _ heq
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
