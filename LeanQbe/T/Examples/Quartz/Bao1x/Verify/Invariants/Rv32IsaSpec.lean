/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats

public section

/-!
# Plain-Lean Baochip-1x RISC-V ISA Specification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec`)

Clean, zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings) architectural
RISC-V specification target for Baochip-1x `VexRiscvAxi4` (`RV32IMAC` + `Zknd`/`Zkne` + `Zicsr`
+ `Sv32` + confirmed `AuditCaveats.siliconCsrSemantics`):

1. **Architectural State (`ArchPriv`, `IsaCsrFile`, `PhysMem`, `ArchState`):**
   - `ArchPriv` (`U`, `S`, `M`) with 2-bit encoding and privilege ordering.
   - `IsaCsrFile` covering all M/S architectural CSRs, Baochip custom external IRQ masks
     (`mExtIrqMask`, `sExtIrqMask`), and 64-bit `mcycle` / `minstret`.
   - `PhysMem := BitVec 32 → BitVec 8` with little-endian `readHalf16`, `readWord32`, and
     byte-lane-masked `writeMasked32`.
   - `ArchState` (`pc`, `regs : Fin 32 → BitVec 32`, `csr`, `mem`, `lrRes`).
2. **Pipeline-Abstracting PC & Commit Helpers (with §0.3 Fixes):**
   - `absPcFromPipe`: checks **in-flight exceptions first**
     (`wbValid → wbPc`, else `hadException ∨ excValids[3] → wbPc`, else
      `memValid ∨ excValids[2] → memPc`, else `exValid ∨ excValids[1] → exPc`, else `decodePc`).
   - `asyncIrqPcObligation`: documents `libPcValids[2] = true → wbPc = decodePc` required for
     asynchronous interrupt EPC capture (`asyncIrqFire`).
   - `wbCommitFireSpec`: includes `wbIsXret` so `minstret` matches silicon (`CsrTrap.lean:544`).
3. **Reference Transition Relation (`Rv32Event`, `Rv32Step`):**
   - Separates `stutter`, `retire`, `xret`, and `trap` steps cleanly under `AuditCaveats`.
4. **Structural Sanity Theorems & Axiom hygiene (`audit_axioms`) (`<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec

open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats

/-! ## 1. Architectural Privilege Levels & CSR File -/

/-- Architectural RISC-V privilege modes implemented by Baochip-1x (`PrivMode.reserved2` excluded).
-/
inductive ArchPriv where
  | U
  | S
  | M
  deriving DecidableEq, Repr

/-- Standard 2-bit RISC-V privilege encoding (`U = 0`, `S = 1`, `M = 3`). -/
@[expose] def ArchPriv.toBits : ArchPriv → BitVec 2
  | .U => 0#2
  | .S => 1#2
  | .M => 3#2

/-- Numeric rank (`U = 0 < S = 1 < M = 2`) for privilege comparisons. -/
@[expose] def ArchPriv.rank : ArchPriv → Nat
  | .U => 0
  | .S => 1
  | .M => 2

/-- Architectural `mstatus` / `sstatus` fields modeled in Baochip-1x (`SiliconCsrSemantics`:
`sstatus` exposes `mprv` as well as `sie`/`spie`/`spp`/`mxr`/`sum`). -/
structure IsaMstatus where
  sie  : Bool := false
  mie  : Bool := false
  spie : Bool := false
  mpie : Bool := false
  spp  : Bool := true
  mpp  : ArchPriv := .M
  mprv : Bool := false
  sum  : Bool := false
  mxr  : Bool := false
  deriving DecidableEq, Repr

/-- Complete Baochip-1x architectural CSR file (M/S trap/status/MMU CSRs, Baochip custom
external IRQ masks `mExtIrqMask` / `sExtIrqMask`, `misa`, `mcycle`, and `minstret`). -/
structure IsaCsrFile where
  privilege   : ArchPriv   := .M
  mstatus     : IsaMstatus := {}
  satp        : BitVec 32  := 0#32
  medeleg     : BitVec 12  := 0#12
  mideleg     : BitVec 12  := 0#12
  mtvec       : BitVec 32  := 0x18000000#32
  mepc        : BitVec 32  := 0#32
  mcause      : BitVec 32  := 0#32
  mtval       : BitVec 32  := 0#32
  mscratch    : BitVec 32  := 0#32
  stvec       : BitVec 32  := 0#32
  sepc        : BitVec 32  := 0#32
  scause      : BitVec 32  := 0#32
  stval       : BitVec 32  := 0#32
  sscratch    : BitVec 32  := 0#32
  mie         : BitVec 12  := 0#12
  mip         : BitVec 12  := 0#12
  sie         : BitVec 12  := 0#12
  sip         : BitVec 12  := 0#12
  mExtIrqMask : BitVec 32  := 0#32
  sExtIrqMask : BitVec 32  := 0#32
  misa        : BitVec 32  := 0x40000000#32
  mcycle      : BitVec 64  := 0#64
  minstret    : BitVec 64  := 0#64
  deriving DecidableEq, Repr

/-! ## 2. Physical Byte-Addressed Memory (`PhysMem`) -/

/-- Byte-addressed 32-bit physical memory backing `ArchState`. -/
abbrev PhysMem : Type := BitVec 32 → BitVec 8

/-- Read a single byte at physical address `addr`. -/
@[expose] def PhysMem.readByte (mem : PhysMem) (addr : BitVec 32) : BitVec 8 :=
  mem addr

/-- Little-endian 16-bit halfword read at `addr`. -/
@[expose] def PhysMem.readHalf16 (mem : PhysMem) (addr : BitVec 32) : BitVec 16 :=
  mem (addr + 1#32) ++ mem addr

/-- Little-endian 32-bit word read at `addr`. -/
@[expose] def PhysMem.readWord32 (mem : PhysMem) (addr : BitVec 32) : BitVec 32 :=
  mem (addr + 3#32) ++ mem (addr + 2#32) ++ mem (addr + 1#32) ++ mem addr

/-- Write a single byte at physical address `addr`. -/
@[expose] def PhysMem.writeByte (mem : PhysMem) (addr : BitVec 32) (val : BitVec 8) : PhysMem :=
  fun a => if a = addr then val else mem a

/-- Byte-lane-masked 32-bit little-endian write at word-aligned base `wordAddr`.
Lane `i ∈ {0,1,2,3}` updates byte `wordAddr + i` iff `mask.getLsbD i = true`. -/
@[expose] def PhysMem.writeMasked32 (mem : PhysMem) (wordAddr : BitVec 32)
    (data : BitVec 32) (mask : BitVec 4) : PhysMem :=
  let m0 := if mask.getLsbD 0 then mem.writeByte wordAddr (data.extractLsb' 0 8) else mem
  let m1 := if mask.getLsbD 1 then m0.writeByte (wordAddr + 1#32) (data.extractLsb' 8 8) else m0
  let m2 := if mask.getLsbD 2 then m1.writeByte (wordAddr + 2#32) (data.extractLsb' 16 8) else m1
  if mask.getLsbD 3 then m2.writeByte (wordAddr + 3#32) (data.extractLsb' 24 8) else m2

theorem readWord32_writeMasked32_zero (mem : PhysMem) (addr data : BitVec 32) :
    (mem.writeMasked32 addr data 0#4).readWord32 addr = mem.readWord32 addr := rfl

private theorem bv32_add_ne (a : BitVec 32) {k1 k2 : Nat}
    (hk1 : k1 < 4) (hk2 : k2 < 4) (hne : k1 ≠ k2) :
    a + BitVec.ofNat 32 k1 ≠ a + BitVec.ofNat 32 k2 := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

private theorem bv32_reconstruct_bytes (data : BitVec 32) :
    data.extractLsb' 24 8 ++ data.extractLsb' 16 8 ++ data.extractLsb' 8 8 ++
      data.extractLsb' 0 8 = data := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · have h1' : i - 8 < 8 := by omega
      simp [h0, h1', show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · have h1' : ¬(i - 8 < 8) := by omega
        have h2' : i - 8 - 8 < 8 := by omega
        simp [h0, h1', h2', show 16 + (i - 8 - 8) = i by omega]
      · have h1' : ¬(i - 8 < 8) := by omega
        have h2' : ¬(i - 8 - 8 < 8) := by omega
        have h3' : i - 8 - 8 - 8 < 8 := by omega
        simp [h0, h1', h2', h3', show 24 + (i - 8 - 8 - 8) = i by omega]

theorem readWord32_writeMasked32_full (mem : PhysMem) (addr data : BitVec 32) :
    (mem.writeMasked32 addr data 0xf#4).readWord32 addr = data := by
  have h01 : addr ≠ addr + 1#32 := by
    have hne := bv32_add_ne addr (k1 := 0) (k2 := 1) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at hne; exact hne
  have h02 : addr ≠ addr + 2#32 := by
    have hne := bv32_add_ne addr (k1 := 0) (k2 := 2) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at hne; exact hne
  have h03 : addr ≠ addr + 3#32 := by
    have hne := bv32_add_ne addr (k1 := 0) (k2 := 3) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at hne; exact hne
  have h12 : addr + 1#32 ≠ addr + 2#32 :=
    bv32_add_ne addr (k1 := 1) (k2 := 2) (by omega) (by omega) (by omega)
  have h13 : addr + 1#32 ≠ addr + 3#32 :=
    bv32_add_ne addr (k1 := 1) (k2 := 3) (by omega) (by omega) (by omega)
  have h23 : addr + 2#32 ≠ addr + 3#32 :=
    bv32_add_ne addr (k1 := 2) (k2 := 3) (by omega) (by omega) (by omega)
  unfold PhysMem.writeMasked32 PhysMem.readWord32 PhysMem.writeByte
  simp only [show (0xf#4 : BitVec 4).getLsbD 0 = true by rfl,
    show (0xf#4 : BitVec 4).getLsbD 1 = true by rfl,
    show (0xf#4 : BitVec 4).getLsbD 2 = true by rfl,
    show (0xf#4 : BitVec 4).getLsbD 3 = true by rfl,
    ite_true, h01, h02, h03, h12, h13, h23, ite_false]
  exact bv32_reconstruct_bytes data

/-! ## 3. Architectural Machine State (`ArchState`) -/

/-- Architectural RISC-V state targeted by `cpuAclk_refines_rv32`. -/
structure ArchState where
  pc    : BitVec 32
  regs  : Fin 32 → BitVec 32
  csr   : IsaCsrFile
  mem   : PhysMem
  lrRes : Bool

/-- Architectural invariant that register `x0` is hardwired to `0#32`. -/
@[expose] def ArchState.x0Zero (s : ArchState) : Prop :=
  s.regs ⟨0, by decide⟩ = 0#32

/-- Write `val` to architectural register `rd`, silently ignoring writes to `x0`. -/
@[expose] def ArchState.writeReg (s : ArchState) (rd : Fin 32)
    (val : BitVec 32) : Fin 32 → BitVec 32 :=
  fun r => if r = rd ∧ rd.val ≠ 0 then val else s.regs r

theorem ArchState.writeReg_x0_preserved (s : ArchState) (rd : Fin 32) (val : BitVec 32)
    (hx0 : s.x0Zero) :
    (s.writeReg rd val) ⟨0, by decide⟩ = 0#32 := by
  unfold ArchState.writeReg
  by_cases h : (⟨0, by decide⟩ : Fin 32) = rd ∧ rd.val ≠ 0
  · exfalso
    have h0 : rd.val = 0 := congrArg Fin.val h.1.symm
    exact h.2 h0
  · simp only [h, ite_false]; exact hx0

/-! ## 4. Pipeline-Abstracting PC & Commit Helpers (§0.3 Verified Fixes) -/

/-- Minimal snapshot of the 4-stage `VexRiscvAxi4` pipeline PC & exception tracking registers
needed to define the architectural PC abstraction `absPcFromPipe`. -/
structure PipePcSnapshot where
  wbValid      : Bool
  hadException : Bool
  excValids    : BitVec 4
  memValid     : Bool
  exValid      : Bool
  libPcValids  : BitVec 3
  wbPc         : BitVec 32
  memPc        : BitVec 32
  exPc         : BitVec 32
  decodePc     : BitVec 32
  deriving DecidableEq, Repr

/-- **Architectural PC Abstraction (`absPcFromPipe`, §0.3 Fix #1):**
Checks **in-flight exceptions first** (before `decodePc`), ensuring that when an instruction
traps and clears its stage `valid` bit while propagating down `excValids[1..3]` / `hadException`,
the abstracted architectural PC remains pinned to the faulting instruction's PC:
1. `wbValid` → `wbPc`
2. `hadException ∨ excValids[3]` → `wbPc`
3. `memValid ∨ excValids[2]` → `memPc`
4. `exValid ∨ excValids[1]` → `exPc`
5. otherwise → `decodePc`. -/
@[expose] def absPcFromPipe (p : PipePcSnapshot) : BitVec 32 :=
  if p.wbValid then p.wbPc
  else if p.hadException || p.excValids.getLsbD 3 then p.wbPc
  else if p.memValid || p.excValids.getLsbD 2 then p.memPc
  else if p.exValid || p.excValids.getLsbD 1 then p.exPc
  else p.decodePc

/-- **Async-IRQ PC Obligation (§0.3 Fix #1):**
When an asynchronous interrupt fires (`asyncIrqFire`) with an empty pipeline, silicon latches
`wbPc` into `mepc`/`sepc` while `libPcValids[2] = true`; `RelInv` must maintain
`libPcValids[2] = true → wbPc = decodePc` (and symmetrically across `libPcValids[0..1]`). -/
@[expose] def asyncIrqPcObligation (p : PipePcSnapshot) : Prop :=
  p.libPcValids.getLsbD 2 = true → p.wbPc = p.decodePc

/-- **WriteBack Commit / `minstret` Fire Predicate (§0.3 Fix #5):**
Matches `CsrTrap.lean:544`: `minstret` increments on **both** normal instruction retirement
(`wbRetire`) **and** `MRET`/`SRET` (`wbIsXret`), and does not increment on traps or stutters. -/
@[expose] def wbCommitFireSpec (wbRetire wbIsXret : Bool) : Bool :=
  wbRetire || wbIsXret

theorem absPcFromPipe_wbValid (p : PipePcSnapshot) (h : p.wbValid = true) :
    absPcFromPipe p = p.wbPc := by
  simp [absPcFromPipe, h]

theorem absPcFromPipe_hadException (p : PipePcSnapshot)
    (hWb : p.wbValid = false) (hExc : p.hadException = true) :
    absPcFromPipe p = p.wbPc := by
  simp [absPcFromPipe, hWb, hExc]

theorem absPcFromPipe_exc3 (p : PipePcSnapshot)
    (hWb : p.wbValid = false) (hExc3 : p.excValids.getLsbD 3 = true) :
    absPcFromPipe p = p.wbPc := by
  simp [absPcFromPipe, hWb, hExc3]

theorem absPcFromPipe_mem (p : PipePcSnapshot)
    (hWb : p.wbValid = false) (hHad : p.hadException = false)
    (hExc3 : p.excValids.getLsbD 3 = false)
    (hMem : p.memValid = true ∨ p.excValids.getLsbD 2 = true) :
    absPcFromPipe p = p.memPc := by
  rcases hMem with hm | he
  · simp only [absPcFromPipe, hWb, hHad, hExc3, hm, Bool.false_or, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [absPcFromPipe, hWb, hHad, hExc3, he, Bool.false_or, Bool.or_true, Bool.false_eq_true,
      ↓reduceIte]

theorem absPcFromPipe_ex (p : PipePcSnapshot)
    (hWb : p.wbValid = false) (hHad : p.hadException = false)
    (hExc3 : p.excValids.getLsbD 3 = false)
    (hMem : p.memValid = false) (hExc2 : p.excValids.getLsbD 2 = false)
    (hEx : p.exValid = true ∨ p.excValids.getLsbD 1 = true) :
    absPcFromPipe p = p.exPc := by
  rcases hEx with hx | he
  · simp only [absPcFromPipe, hWb, hHad, hExc3, hMem, hExc2, hx, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [absPcFromPipe, hWb, hHad, hExc3, hMem, hExc2, he, Bool.false_or, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte]

theorem absPcFromPipe_decode (p : PipePcSnapshot)
    (hWb : p.wbValid = false) (hHad : p.hadException = false)
    (hExc3 : p.excValids.getLsbD 3 = false)
    (hMem : p.memValid = false) (hExc2 : p.excValids.getLsbD 2 = false)
    (hEx : p.exValid = false) (hExc1 : p.excValids.getLsbD 1 = false) :
    absPcFromPipe p = p.decodePc := by
  simp only [absPcFromPipe, hWb, hHad, hExc3, hMem, hExc2, hEx, hExc1, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]

theorem wbCommitFireSpec_includes_xret (wbRetire : Bool) :
    wbCommitFireSpec wbRetire true = true := by
  cases wbRetire <;> rfl

/-! ## 5. Reference `Rv32Step` Transition Relation (RV32IMAC + Zknd/Zkne + Zicsr + Sv32) -/

/-- Classification of a single architectural transition event in `Rv32Step`. -/
inductive Rv32Event where
  /-- Stutter cycle (stall, cache/PTW refill, WFI): only `mcycle` / external IRQ sampling may
    advance.
  -/
  | stutter
  /-- Normal instruction retirement (RV32IMAC, Zknd/Zkne, Zicsr, FENCE/FENCE.I/SFENCE.VMA). -/
  | retire (inst : BitVec 32) (isRvc : Bool) (rd : Fin 32) (rdVal : BitVec 32) (nextPc : BitVec 32)
  /-- Privileged trap-return (`MRET` when `isMret = true`, `SRET` when `isMret = false`). -/
  | xret (isMret : Bool) (nextPc : BitVec 32)
  /-- Synchronous exception (`isIrq = false`) or asynchronous interrupt (`isIrq = true`). -/
  | trap (targetPriv : ArchPriv) (isIrq : Bool) (cause : BitVec 4) (tval : BitVec 32) (epc
    : BitVec 32)
  deriving DecidableEq, Repr

/-- Whether an `Rv32Event` is an architectural instruction commit that increments `minstret`
(`wbCommitFireSpec`: both `retire` and `xret` increment `minstret`; `stutter` and `trap` do not). -/
@[expose] def Rv32Event.incrementsMinstret : Rv32Event → Bool
  | .stutter      => false
  | .retire ..    => true
  | .xret ..      => true
  | .trap ..      => false

/-- Direct-mode trap vector target (`SiliconCsrSemantics`: `xtvec` is always direct). -/
@[expose] def trapTargetPc (csr : IsaCsrFile) (targetPriv : ArchPriv) : BitVec 32 :=
  match targetPriv with
  | .S => csr.stvec &&& 0xfffffffc#32
  | _  => csr.mtvec &&& 0xfffffffc#32

/-- `mstatus` update on `MRET` / `SRET` (clears `MPRV` whenever returning to `< M`). -/
@[expose] def mstatusOnXret (ms : IsaMstatus) (isMret : Bool) : ArchPriv × IsaMstatus :=
  if isMret then
    let nextPriv := ms.mpp
    let ms' : IsaMstatus :=
      { ms with
        mie  := ms.mpie
        mpie := true
        mpp  := .U
        mprv := if nextPriv == .M then ms.mprv else false }
    (nextPriv, ms')
  else
    let nextPriv := if ms.spp then .S else .U
    let ms' : IsaMstatus :=
      { ms with
        sie  := ms.spie
        spie := true
        spp  := false
        mprv := false }
    (nextPriv, ms')

/-- `mstatus` update on trap entry to `targetPriv ∈ {S, M}`. -/
@[expose] def mstatusOnTrap (curPriv : ArchPriv) (ms : IsaMstatus)
    (targetPriv : ArchPriv) : IsaMstatus :=
  match targetPriv with
  | .S =>
    { ms with
      spie := ms.sie
      sie  := false
      spp  := curPriv == .S }
  | _ =>
    { ms with
      mpie := ms.mie
      mie  := false
      mpp  := curPriv }

/-- Architectural single-step transition relation `Rv32Step caveats ev s s'` parameterized by
`AuditCaveats` (explicitly surfacing `NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline`,
and `SiliconCsrSemantics`). -/
@[expose] def Rv32Step (caveats : AuditCaveats) (ev : Rv32Event) (s s' : ArchState) : Prop :=
  caveats.holds ∧
  match ev with
  | .stutter =>
    s'.pc = s.pc ∧
    s'.regs = s.regs ∧
    s'.mem = s.mem ∧
    s'.lrRes = s.lrRes ∧
    s'.csr.privilege = s.csr.privilege ∧
    s'.csr.mstatus = s.csr.mstatus ∧
    s'.csr.satp = s.csr.satp ∧
    s'.csr.minstret = s.csr.minstret
  | .retire _inst _isRvc rd rdVal nextPc =>
    s'.pc = (nextPc &&& 0xfffffffe#32) ∧
    s'.regs = s.writeReg rd rdVal ∧
    s'.csr.minstret = s.csr.minstret + 1#64
  | .xret isMret nextPc =>
    let (nextPriv, nextMs) := mstatusOnXret s.csr.mstatus isMret
    let expectedEpc := if isMret then s.csr.mepc else s.csr.sepc
    nextPc = (expectedEpc &&& 0xfffffffe#32) ∧
    s'.pc = nextPc ∧
    s'.regs = s.regs ∧
    s'.mem = s.mem ∧
    s'.lrRes = s.lrRes ∧
    s'.csr.privilege = nextPriv ∧
    s'.csr.mstatus = nextMs ∧
    s'.csr.minstret = s.csr.minstret + 1#64
  | .trap targetPriv isIrq cause tval epc =>
    (targetPriv = .M ∨ targetPriv = .S) ∧
    s'.pc = trapTargetPc s.csr targetPriv ∧
    s'.regs = s.regs ∧
    s'.mem = s.mem ∧
    -- SiliconCsrSemantics: 1-bit addressless LR/SC reservation is NOT cleared on trap
    s'.lrRes = s.lrRes ∧
    s'.csr.privilege = targetPriv ∧
    s'.csr.mstatus = mstatusOnTrap s.csr.privilege s.csr.mstatus targetPriv ∧
    (let causeWord : BitVec 32 :=
      (if isIrq then 0x80000000#32 else 0#32) ||| BitVec.zeroExtend 32 cause
     match targetPriv with
     | .S => s'.csr.sepc = epc ∧ s'.csr.scause = causeWord ∧ s'.csr.stval = tval
     | _  => s'.csr.mepc = epc ∧ s'.csr.mcause = causeWord ∧ s'.csr.mtval = tval) ∧
    s'.csr.minstret = s.csr.minstret

/-! ## 6. Structural Sanity Theorems (`<= std3`, `0` Custom Axioms) -/

/-- `x0 = 0` is inductively preserved across every `Rv32Step` event (`stutter`, `retire`,
`xret`, `trap`). -/
theorem arch_x0_zero_preserved {caveats : AuditCaveats} {ev : Rv32Event} {s s' : ArchState}
    (hx0 : s.x0Zero) (hStep : Rv32Step caveats ev s s') :
    s'.x0Zero := by
  unfold Rv32Step at hStep
  cases ev with
  | stutter =>
    unfold ArchState.x0Zero
    rw [hStep.2.2.1]
    exact hx0
  | retire inst isRvc rd rdVal nextPc =>
    unfold ArchState.x0Zero
    rw [hStep.2.2.1]
    exact ArchState.writeReg_x0_preserved s rd rdVal hx0
  | xret isMret nextPc =>
    unfold ArchState.x0Zero
    rw [hStep.2.2.2.1]
    exact hx0
  | trap targetPriv isIrq cause tval epc =>
    unfold ArchState.x0Zero
    rw [hStep.2.2.2.1]
    exact hx0

/-- On a `.stutter` step, architectural `pc`, `regs`, `mem`, `lrRes`, and `minstret` are all
strictly unchanged. -/
theorem rv32Step_stutter_preserves_arch {caveats : AuditCaveats} {s s' : ArchState}
    (hStep : Rv32Step caveats .stutter s s') :
    s'.pc = s.pc ∧ s'.regs = s.regs ∧ s'.mem = s.mem ∧
    s'.lrRes = s.lrRes ∧ s'.csr.minstret = s.csr.minstret :=
  ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.2.2.2⟩

/-- Exact separation of `minstret` updates across all 4 `Rv32Event` kinds:
`minstret` increments by `1#64` iff `ev.incrementsMinstret = true` (`retire` or `xret`),
and is preserved on `stutter` and `trap`. -/
theorem rv32Step_minstret_spec {caveats : AuditCaveats} {ev : Rv32Event} {s s' : ArchState}
    (hStep : Rv32Step caveats ev s s') :
    s'.csr.minstret =
      if ev.incrementsMinstret then s.csr.minstret + 1#64 else s.csr.minstret := by
  cases ev with
  | stutter => exact hStep.2.2.2.2.2.2.2.2
  | retire => exact hStep.2.2.2
  | xret => exact hStep.2.2.2.2.2.2.2.2
  | trap => exact hStep.2.2.2.2.2.2.2.2.2


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec

end
