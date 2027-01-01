/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.State
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Memory
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Decode

/-!
# Baochip-1x BIO Single-Core Execution Semantics (`BioIsa.Step`)

Executable single-core transition function `stepCore` that delegates all ordinary RV32I +
Zmmul + RV32C datapath arithmetic, branch, jump, multiply, and aligned load/store semantics
directly to `Kraken.RISCV.Operation.interp .rv32imc` (zero re-definition of RV32!), while
implementing the BIO `x16..x31` device register semantics, blocking rules, BDMA memory
routing, `CATCH_MISALIGN = 0`, and RTL errata E1–E8 (`ERRATA.md`).

Design highlights:
- **Zero-duplication RV32 reuse:** Operands read from `x0..x15` and `x16..x31` are loaded
  into a `Kraken.RISCV.RegFile 32` and evaluated by `Kraken.RISCV.Operation.interp .rv32imc`
  over empty `dmem := ∅`, with `evalBioEffects` interpreting `.nonmem_load`/`.nonmem_store`
  through `BioIsa.Memory`.
- **Two-phase blocking fidelity:**
  - Read-phase stalls (`x16..x19` empty, `x30` event wait, `quanta_rd` on `x20`) return
    `.blocked reason` with **zero state change**.
  - Writeback-phase stalls (`x16..x19` full, `x20` quantum wait) on pure-read instructions
    (e.g. `mv x20, x0`, `mv x16, a0`) likewise return `.blocked reason` with **zero state
    change**.
  - Writeback-phase stalls after a side-effecting or volatile read (e.g. `mv x17, x16` when
    FIFO 1 is full, or `mv x20, x16`) commit the read-phase FIFO pop and latch `PendingWb`,
    matching `picorv32` stalling in `cpu_state_fetch` with `latched_store = 1`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV

/-! ## 1. BIO Register Read & Write Semantics (`picorv32_regs_bio`, `bio_bdma.sv:2086-2263`) -/

/-- Read the 32-bit value presented by `picorv32_regs_bio` for register index `r`
(`bio_bdma.sv:2177-2261`). Does not mutate FIFOs (FIFO pops are performed separately
according to `bioFifoRdMask`). -/
@[expose] def readBioReg (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (r : Reg) : BitVec 32 :=
  match r with
  | .x0  => 0#32
  | .x1  | .x2  | .x3  | .x4  | .x5  | .x6  | .x7
  | .x8  | .x9  | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 => core.regs.get r
  | .x16 => (shared.fifos.get ⟨0, by decide⟩).peek
  | .x17 => (shared.fifos.get ⟨1, by decide⟩).peek
  | .x18 => (shared.fifos.get ⟨2, by decide⟩).peek
  | .x19 => (shared.fifos.get ⟨3, by decide⟩).peek
  | .x20 => 0#32
  | .x21 => shared.gpio.visibleInPins
  | .x22 | .x23 | .x24 | .x25 => 0#32
  | .x26 => core.gpioMask
  | .x27 => core.eventMask
  | .x28 | .x29 => 0#32
  | .x30 => shared.aggregatedEvents
  | .x31 => (BitVec.ofNat 2 cid.val) ++ env.clkCount

/-- Apply a non-blocked writeback of `wdata` to register `rd` (`bio_bdma.sv:2086-2167`).
Precondition for blocking targets: FIFO `rd ∈ x16..x19` is writable (if full, `BioFifo.push`
drops); `x20` quantum wait is checked before calling `applyDeviceWrite`. -/
@[expose] def applyDeviceWrite (core : BioCoreState) (shared : BioSharedState)
    (rd : Reg) (wdata : BitVec 32) : BioCoreState × BioSharedState :=
  match rd with
  | .x0 => (core, shared)
  | .x1  | .x2  | .x3  | .x4  | .x5  | .x6  | .x7
  | .x8  | .x9  | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 =>
    ({ core with regs := core.regs.set rd wdata }, shared)
  | .x16 =>
    let fid : FifoId := ⟨0, by decide⟩
    (core, { shared with fifos := shared.fifos.set fid ((shared.fifos.get fid).push wdata) })
  | .x17 =>
    let fid : FifoId := ⟨1, by decide⟩
    (core, { shared with fifos := shared.fifos.set fid ((shared.fifos.get fid).push wdata) })
  | .x18 =>
    let fid : FifoId := ⟨2, by decide⟩
    (core, { shared with fifos := shared.fifos.set fid ((shared.fifos.get fid).push wdata) })
  | .x19 =>
    let fid : FifoId := ⟨3, by decide⟩
    (core, { shared with fifos := shared.fifos.set fid ((shared.fifos.get fid).push wdata) })
  | .x20 =>
    -- Quantum synchronization has no persistent data target (`bio_bdma.sv:2137-2139`).
    (core, shared)
  | .x21 =>
    -- Masked write: `(gpio_mask & wdata)` sets bits, `(gpio_mask & ~wdata)` clears bits.
    let m := core.gpioMask
    let out' := (shared.gpio.out &&& ~~~m) ||| (wdata &&& m)
    (core, { shared with gpio := shared.gpio.withOut out' })
  | .x22 =>
    -- Masked bit-set: `1` bits in `(gpio_mask & wdata)` set corresponding GPIO outputs.
    let out' := shared.gpio.out ||| (core.gpioMask &&& wdata)
    (core, { shared with gpio := shared.gpio.withOut out' })
  | .x23 =>
    -- Masked bit-clear-on-0 (`bio_bdma.sv:2122`): `0` bits in `wdata` enabled by `gpio_mask` clear.
    let clr := core.gpioMask &&& ~~~wdata
    let out' := shared.gpio.out &&& ~~~clr
    (core, { shared with gpio := shared.gpio.withOut out' })
  | .x24 =>
    -- Masked direction set (`1` = output, `bio_bdma.sv:2123,2150-2152`).
    let dir' := shared.gpio.dir ||| (core.gpioMask &&& wdata)
    (core, { shared with gpio := shared.gpio.withDir dir' })
  | .x25 =>
    -- Masked direction clear (`1` = input, clear-on-1 semantics, `bio_bdma.sv:2124,2153-2155`).
    let dir' := shared.gpio.dir &&& ~~~(core.gpioMask &&& wdata)
    (core, { shared with gpio := shared.gpio.withDir dir' })
  | .x26 =>
    ({ core with gpioMask := wdata }, shared)
  | .x27 =>
    ({ core with eventMask := wdata }, shared)
  | .x28 =>
    -- Set bits `[23:0]` of shared event register; bits `[31:24]` ignored (`bio_bdma.sv:2125`).
    let ev' := shared.eventBits ||| wdata.extractLsb' 0 24
    (core, { shared with eventBits := ev' })
  | .x29 =>
    -- Clear bits `[23:0]` of shared event register; bits `[31:24]` ignored (`bio_bdma.sv:2126`).
    let ev' := shared.eventBits &&& ~~~(wdata.extractLsb' 0 24)
    (core, { shared with eventBits := ev' })
  | .x30 | .x31 =>
    -- Read-only device registers; writes are ignored (`bio_bdma.sv:2164-2165`).
    (core, shared)

/-! ## 2. Read-Phase & Writeback-Phase Blocking Checks -/

/-- Check if any FIFO bit set in `rdMask` is currently empty (in priority order `0..3`). -/
@[expose] def firstEmptyFifo (shared : BioSharedState) (rdMask : BitVec 4) : Option FifoId :=
  if rdMask.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).readable then some ⟨0, by decide⟩
  else if rdMask.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).readable then some ⟨1, by decide⟩
  else if rdMask.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).readable then some ⟨2, by decide⟩
  else if rdMask.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).readable then some ⟨3, by decide⟩
  else none

/-- Check all read-phase blocking conditions for decoded instruction `d` (`bio_bdma.sv:695-702`).
Matches `stall[j]` precedence: quantum (`quanta_rd`), empty FIFO (`regfifo_rd`), event wait
(`stalling_for_event`, E7: only stalls when `eventMask != 0`). -/
@[expose] def checkReadBlock (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) : Option BlockReason :=
  if bioQuantaRd d && !env.quantum then
    some .quantum
  else
    match firstEmptyFifo shared (bioFifoRdMask d) with
    | some fid => some (.fifoEmpty fid)
    | none =>
      if bioEventRd d && core.eventMask != 0#32 &&
          (core.eventMask &&& shared.aggregatedEvents) == 0#32 then
        some .event
      else
        none

/-- Check writeback-phase blocking for destination `rd` (`bio_bdma.sv:695-700,2134-2139`). -/
@[expose] def checkWriteBlock (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) :
    Option BlockReason :=
  let chkFifo (fid : FifoId) : Option BlockReason :=
    if (shared.fifos.get fid).writable then none else some (.fifoFull fid)
  match rd with
  | .x16 => chkFifo ⟨0, by decide⟩
  | .x17 => chkFifo ⟨1, by decide⟩
  | .x18 => chkFifo ⟨2, by decide⟩
  | .x19 => chkFifo ⟨3, by decide⟩
  | .x20 => if env.quantum then none else some .quantum
  | _    => none

/-- Apply all FIFO pops indicated by `rdMask` to `shared.fifos`. -/
@[expose] def popMaskedFifos (shared : BioSharedState) (rdMask : BitVec 4) : BioSharedState :=
  let popOne (fs : Vec4 BioFifo) (fid : FifoId) : Vec4 BioFifo :=
    if rdMask.getLsbD fid.val then fs.set fid (fs.get fid).pop.2 else fs
  let fs0 := popOne shared.fifos ⟨0, by decide⟩
  let fs1 := popOne fs0 ⟨1, by decide⟩
  let fs2 := popOne fs1 ⟨2, by decide⟩
  let fs3 := popOne fs2 ⟨3, by decide⟩
  { shared with fifos := fs3 }

/-! ## 3. Bridging to `Kraken.RISCV.Operation.interp` -/

/-- Build a temporary `Kraken.RISCV.RegFile 32` populated with `core.regs` for `x1..x15` and
with the sampled device-register values at `d.raddr1` and `d.raddr2` (if in `x16..x31`).
Notice that if `d.raddr1 == d.raddr2`, both ports observe the identical combinational value. -/
@[expose] def buildKrakenEvalRegs (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) : RegFile 32 :=
  let base : RegFile 32 := core.regs.toRegFile
  let r1 := if d.raddr1.toNat ≥ 16 then
      base.set d.raddr1 (readBioReg cid core shared env d.raddr1)
    else base
  if d.raddr2.toNat ≥ 16 then
    r1.set d.raddr2 (readBioReg cid core shared env d.raddr2)
  else r1

/-- Interpret a `Kraken.RISCV.Effects 32` tree produced by `Operation.interp .rv32imc`
against BIO memory (`BioIsa.Memory`). Returns `none` on `.gp_unaligned` (handled by
`execMisalignedFallback` per `CATCH_MISALIGN = 0`, E6) or unexpected error effects. -/
@[expose] def evalBioEffects (cid : CoreId) (shared : BioSharedState) :
    Kraken.RISCV.Effects 32 → Option (Kraken.RISCV.MachineState 32 × BioSharedState)
  | .done st => some (st, shared)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    evalBioEffects cid shared (ok ())
  | .nonmem_load dmem addr bytes ret =>
    let raw32 : BitVec 32 :=
      if bytes == 1 then (bioReadByte cid shared addr).zeroExtend 32
      else if bytes == 2 then (bioReadHalf cid shared addr).zeroExtend 32
      else bioReadWord32 cid shared addr
    evalBioEffects cid shared (ret ((raw32.setWidth (bytes * 8)).toBytes bytes) dmem)
  | .nonmem_store dmem addr bs ret =>
    let shared' :=
      if bs.length == 1 then bioWriteByte cid shared addr (BitVec.ofBytes 8 bs)
      else if bs.length == 2 then bioWriteHalf cid shared addr (BitVec.ofBytes 16 bs)
      else bioWriteWord32 cid shared addr (BitVec.ofBytes 32 bs)
    evalBioEffects cid shared' (ret dmem)
  | .gp_unaligned _ _ | .unimplemented _ | .divide_error
  | .unaligned_sp _ | .nonmem_rmw .. | @Kraken.Effects.undefined _ _ _ _ _ => none

theorem ofBytes_toBytes_8 (v : BitVec 8) : BitVec.ofBytes 8 (v.toBytes 1) = v :=
  BitVec.ofInt_ofBytes_toBytes 8 1 rfl v

theorem ofBytes_toBytes_16 (v : BitVec 16) : BitVec.ofBytes 16 (v.toBytes 2) = v :=
  BitVec.ofInt_ofBytes_toBytes 16 2 rfl v

theorem ofBytes_toBytes_32 (v : BitVec 32) : BitVec.ofBytes 32 (v.toBytes 4) = v :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

theorem ofBytes_toBytes_64 (v : BitVec 64) : BitVec.ofBytes 64 (v.toBytes 8) = v :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl v

theorem ofBytes32_toBytes8 (v : BitVec 64) : BitVec.ofBytes 32 (v.toBytes 8) = v.setWidth 32 := by
  unfold BitVec.ofBytes BitVec.toBytes
  rw [ofBytes_toBytes]
  change BitVec.ofInt 32 (v.toInt % (2 : Int) ^ 64) = v.setWidth 32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> have := v.isLt <;> omega

theorem evalBioEffects_nonmem_load_ofBytes (cid : CoreId) (shared : BioSharedState)
    (dmem : _root_.Mem 32) (addr : BitVec 32) (mw : MemWidth)
    (ret : mw.type → _root_.Mem 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (.nonmem_load dmem addr mw.bytes fun bs dmem' => ret (BitVec.ofBytes mw.bits bs) dmem') =
    evalBioEffects cid shared (ret ((
      if mw.bits == 8 then (bioReadByte cid shared addr).zeroExtend 32
      else if mw.bits == 16 then (bioReadHalf cid shared addr).zeroExtend 32
      else bioReadWord32 cid shared addr).setWidth mw.bits) dmem) := by
  dsimp only [evalBioEffects]
  cases mw with
  | W8 =>
    change evalBioEffects cid shared (ret (BitVec.ofBytes 8
      (((bioReadByte cid shared addr).zeroExtend 32 |>.setWidth 8).toBytes 1)) dmem) = _
    rw [ofBytes_toBytes_8]; rfl
  | W16 =>
    change evalBioEffects cid shared (ret (BitVec.ofBytes 16
      (((bioReadHalf cid shared addr).zeroExtend 32 |>.setWidth 16).toBytes 2)) dmem) = _
    rw [ofBytes_toBytes_16]; rfl
  | W32 =>
    change evalBioEffects cid shared (ret (BitVec.ofBytes 32
      (((bioReadWord32 cid shared addr).setWidth 32).toBytes 4)) dmem) = _
    rw [ofBytes_toBytes_32]; rfl
  | W64 =>
    change evalBioEffects cid shared (ret (BitVec.ofBytes 64
      (((bioReadWord32 cid shared addr).setWidth 64).toBytes 8)) dmem) = _
    rw [ofBytes_toBytes_64]; rfl

theorem evalBioEffects_nonmem_store_toBytes (cid : CoreId) (shared : BioSharedState)
    (dmem : _root_.Mem 32) (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    (ret : _root_.Mem 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (.nonmem_store dmem addr (v.toBytes mw.bytes) ret) =
    evalBioEffects cid (
      if mw.bits == 8 then bioWriteByte cid shared addr (v.setWidth 8)
      else if mw.bits == 16 then bioWriteHalf cid shared addr (v.setWidth 16)
      else bioWriteWord32 cid shared addr (v.setWidth 32)) (ret dmem) := by
  dsimp only [evalBioEffects]
  rw [Int.toBytes_length]
  cases mw with
  | W8 =>
    change evalBioEffects cid (bioWriteByte cid shared addr (BitVec.ofBytes 8 (v.toBytes 1))) _ =
      evalBioEffects cid (bioWriteByte cid shared addr (v.setWidth 8)) _
    rw [ofBytes_toBytes_8, BitVec.setWidth_eq]
  | W16 =>
    change evalBioEffects cid (bioWriteHalf cid shared addr (BitVec.ofBytes 16 (v.toBytes 2))) _ =
      evalBioEffects cid (bioWriteHalf cid shared addr (v.setWidth 16)) _
    rw [ofBytes_toBytes_16, BitVec.setWidth_eq]
  | W32 =>
    change evalBioEffects cid (bioWriteWord32 cid shared addr (BitVec.ofBytes 32 (v.toBytes 4))) _ =
      evalBioEffects cid (bioWriteWord32 cid shared addr (v.setWidth 32)) _
    rw [ofBytes_toBytes_32, BitVec.setWidth_eq]
  | W64 =>
    change evalBioEffects cid (bioWriteWord32 cid shared addr (BitVec.ofBytes 32 (v.toBytes 8))) _ =
      evalBioEffects cid (bioWriteWord32 cid shared addr (v.setWidth 32)) _
    rw [ofBytes32_toBytes8]

/-- Fallback for misaligned `LH`/`LHU`/`LW`/`SH`/`SW` when `Kraken.RISCV.Operation.interp`
emits `.gp_unaligned`: executes the exact `CATCH_MISALIGN = 0` address-truncating load or
store performed by `picorv32.v:459-483` (E6). -/
@[expose] def execMisalignedFallback (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (p : Std.Rco Int64) (nextPc32 : BitVec 32) (op : Operation) :
    Option (BitVec 32 × Option (BitVec 32) × BioSharedState) :=
  letI : Kraken.Labels := ⟨fun _ => none⟩
  match op with
  | .LH _ src =>
    let v := (bioReadHalf cid shared (src.eval evalRegs p)).signExtend 32
    some (nextPc32, some v, shared)
  | .LHU _ src =>
    let v := (bioReadHalf cid shared (src.eval evalRegs p)).zeroExtend 32
    some (nextPc32, some v, shared)
  | .LW _ src =>
    let v := bioReadWord32 cid shared (src.eval evalRegs p)
    some (nextPc32, some v, shared)
  | .SH rs2 dst =>
    let shared' := bioWriteHalf cid shared (dst.eval evalRegs p) ((evalRegs.get rs2).setWidth 16)
    some (nextPc32, none, shared')
  | .SW rs2 dst =>
    let shared' := bioWriteWord32 cid shared (dst.eval evalRegs p) (evalRegs.get rs2)
    some (nextPc32, none, shared')
  | _ => none

/-- Execute the compute/memory phase of a supported `Operation` of byte length `sz` and
optional writeback destination `rd?` via `Kraken.RISCV.Operation.interp .rv32imc`,
returning `(nextPc32, wbVal?, sharedAfterMem)`. Shared by both Layer A (`stepCore`) and
Layer B (`stepCoreCleanOp`). -/
@[expose] def execBioDatapathOp (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (op : Operation) (sz : Nat)
    (rd? : Option Reg) : Option (BitVec 32 × Option (BitVec 32) × BioSharedState) :=
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let nextPc32 : BitVec 32 := (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
  let pc64 : Int64 := Int64.ofBitVec (pc32.zeroExtend 64)
  let nextPc64 : Int64 := Int64.ofBitVec (nextPc32.zeroExtend 64)
  let p : Std.Rco Int64 := ⟨pc64, nextPc64⟩
  let s0 : Kraken.RISCV.MachineData 32 := { regs := evalRegs, dmem := ∅, csrs := {} }
  let eff := Operation.interp Config.rv32imc op p s0
    (fun d' => .done ⟨d', nextPc64⟩)
    (fun tgt d' =>
      let tgt32 : BitVec 32 := (tgt.toBitVec.setWidth 32) &&& ~~~1#32
      .done ⟨d', Int64.ofBitVec (tgt32.zeroExtend 64)⟩)
  match evalBioEffects cid shared eff with
  | some (st', shared') =>
    let resPc := (st'.pc.toBitVec.setWidth 32) &&& ~~~1#32
    let wbVal? := rd?.map fun r =>
      if isFenceOp op then 0#32 else st'.data.regs.get r
    some (resPc, wbVal?, shared')
  | none =>
    execMisalignedFallback cid shared evalRegs p nextPc32 op

/-- Execute the compute/memory phase of a decoded BIO instruction via `execBioDatapathOp`. -/
@[expose] def execBioDatapath (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (d : DecodedBioInstr) :
    Option (BitVec 32 × Option (BitVec 32) × BioSharedState) :=
  execBioDatapathOp cid shared evalRegs pc32 d.instr.op d.size d.rd

/-! ## 4. Executable Single-Core Step Function (`stepCore`) -/

/-- Execute one architectural step of BIO core `cid` given `(core, shared, env)`.
Assumes the core is enabled (core enable gating is handled at the `BioSystem` level).

Behaviour:
1. If `core.trapped = true`: stays trapped with zero state change.
2. If `core.pendingWb = some wb`: retries the stalled writeback `wb`. If still blocked,
   returns `.blocked reason` with zero state change; otherwise commits writeback, clears
   `pendingWb`, advances `pc := wb.nextPc`, and returns `.stepped`.
3. Otherwise fetches at `pc32 = core.pc &&& ~~~1#32` and decodes via `bioDecode`:
   - Illegal/unsupported instruction → sets `core.trapped := true`, leaves `pc` and
     `shared` unchanged, returns `.trapped`.
   - Read-phase blocked (`checkReadBlock`) → zero state change, returns `.blocked reason`.
   - Otherwise samples operands, pops FIFOs (`popMaskedFifos`), runs `execBioDatapath`
     (via `Kraken.RISCV.Operation.interp .rv32imc`), and performs writeback:
     - If writeback is unblocked (or `rd = none`): commits writeback, advances `pc`,
       returns `.stepped`.
     - If writeback is blocked on a pure-read instruction (`!hasSideEffectOrVolatileRead`):
       returns `.blocked reason` with **zero state change**.
     - If writeback is blocked after a side-effecting/volatile read: commits the read-phase
       FIFO pop(s) (`sharedAfterRead`), latches `pendingWb`, keeps `pc` unchanged, and
       returns `.blockedWriteback reason`. -/
@[expose] def stepCore (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) : BioCoreState × BioSharedState × StepStatus :=
  if core.trapped then
    (core, shared, .blocked .trapped)
  else
    match core.pendingWb with
    | some wb =>
      match checkWriteBlock shared env wb.rd with
      | some reason => (core, shared, .blocked reason)
      | none =>
        let (core1, shared1) := applyDeviceWrite core shared wb.rd wb.wdata
        ({ core1 with pc := wb.nextPc, pendingWb := none }, shared1, .stepped)
    | none =>
      let pc32 := core.pc &&& ~~~1#32
      let lo16 := bioFetchHalf cid shared pc32
      let full32 := bioFetchWord32 cid shared pc32
      match bioDecode lo16 full32 with
      | none =>
        ({ core with trapped := true }, shared, .trapped)
      | some d =>
        match checkReadBlock core shared env d with
        | some reason =>
          (core, shared, .blocked reason)
        | none =>
          let evalRegs := buildKrakenEvalRegs cid core shared env d
          let sharedAfterRead := popMaskedFifos shared (bioFifoRdMask d)
          match execBioDatapath cid sharedAfterRead evalRegs pc32 d with
          | none =>
            -- Unreachable for `isBioSupportedOp`; fail closed into trap.
            ({ core with trapped := true }, shared, .trapped)
          | some (nextPc, wbVal?, sharedAfterMem) =>
            match d.rd, wbVal? with
            | some rd, some wdata =>
              match checkWriteBlock sharedAfterMem env rd with
              | none =>
                let (core1, shared1) := applyDeviceWrite core sharedAfterMem rd wdata
                ({ core1 with pc := nextPc }, shared1, .stepped)
              | some reason =>
                if hasSideEffectOrVolatileRead d then
                  let core1 := { core with pendingWb := some { rd, wdata, nextPc } }
                  (core1, sharedAfterMem, .blockedWriteback reason)
                else
                  (core, shared, .blocked reason)
            | _, _ =>
              ({ core with pc := nextPc }, sharedAfterMem, .stepped)

/-- Check whether core `cid` is currently waiting on a quantum pulse (`env.quantum = false`
blocks on `.quantum`, either in `pendingWb` or at the current instruction, including
side-effecting/volatile reads targeting `rd = .x20` such as `mv x20, x16` or `lw x20, 0(a0)`). -/
@[expose] def isWaitingQuantum (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) :
    Bool :=
  match (stepCore cid core shared { quantum := false }).2.2 with
  | .blocked .quantum | .blockedWriteback .quantum => true
  | _                                              => false

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
