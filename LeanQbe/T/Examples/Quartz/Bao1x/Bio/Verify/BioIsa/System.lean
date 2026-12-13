/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Step

/-!
# Four-Core BIO System Composition, Host Events, and Quantum Timing (`BioIsa.System`)

Composes four `BioCoreState` instances over a shared `BioSharedState` under the weakest
scheduling assumption satisfied by the independently clock-gated RTL (`bio_bdma.sv`):
**arbitrary nondeterministic interleaving** of atomic `BioEvent` transitions:

- `BioEvent.coreStep cid clkCount`: core `cid` executes one non-quantum step (`quantum = false`).
- `BioEvent.quantumTick mask clkCounts`: one quantum pulse arrives simultaneously for all
  cores in `mask`, advancing `quantumEpoch` for those cores, updating quantum-snapped GPIO
  inputs/outputs if configured (`snapOut`/`snapIn`), and releasing every enabled core in
  `mask` currently waiting on `x20` (consuming that pulse so at most one `x20` wait completes
  per quantum tick per core).
- `BioEvent.pinChange rawPins`: external pad inputs `bio_gpio[0..31].pi` change.
- `BioEvent.dmaReqSet mask`: external `dmareq` hardware event lines assert bits in `eventBits`.
- `BioEvent.host act`: host APB actions (`SFR_CTRL` enable/restart, imem load/write when
  disabled, FIFO push/pop/clear, event set/clear, FIFO-event/filter/GPIO/IRQ config).

Why arbitrary interleaving is the natural scheduling abstraction (and its exact scope):
Each of the four BIO cores runs behind its own ICG clock gate (`core_clk[j]` gated by
`~stall[j]`, `bio_bdma.sv:1867`), has its own fractional quantum divider (`QDIV0..3`) or
external pin clock, takes variable `aclk` counts per instruction (3–5+ cycles, longer for
`MUL*` and BDMA transactions arbitrated across cores), and can stall indefinitely on FIFOs,
events, or quantums. Therefore no fixed round-robin or lockstep ratio holds between
instruction retirements of distinct cores.

**Transfer scope (`ERRATA.md` E9, E10, E15, E16; `BioMachine.lean` §4):**
Safety properties proved under arbitrary `BioEvent` interleaving apply to hardware schedules
satisfying the `BioMachine.lean` §4 preconditions:
1. Executed instructions satisfy Tier-1 `bioRefinableInstr` (and `DeviceSafeIllegal` on traps,
   E16).
2. Single-writer contention freedom per `aclk` edge: no two simultaneous writers to the same
   FIFO (E9.1), no simultaneous multi-core/host read contention on the same FIFO (E9.5), at
   most one `event_set` writer and one `event_clr` writer across `{host_p, core 0..3}` (E10),
   and no simultaneous set/clear tie on the same GPIO or event bit (E10).
3. `HostAction.setCoreCtrl` restarts (`restart[j] = 1`) apply to enabled cores that receive at
   least one un-stalled `core_clk[j]` edge during the `a_restart[j]` pulse (E15).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Four-Core BIO System State -/

/-- Complete architectural state of the four-core Baochip-1x BIO block. -/
structure BioSystem where
  /-- Architectural state of cores 0..3. -/
  cores        : Vec4 BioCoreState := Vec4.replicate {}
  /-- Core enable bits (`en_sync[3:0]`, `SFR_CTRL[3:0]`). -/
  coreEnabled  : Vec4 Bool := Vec4.replicate false
  /-- Per-core count of quantum ticks delivered (used to state quantum timing properties). -/
  quantumEpoch : Vec4 Nat := Vec4.replicate 0
  /-- Shared FIFOs, GPIO, events, private RAMs, external BDMA memory, filter, and IRQ config. -/
  shared       : BioSharedState := {}
  deriving Repr, BEq, DecidableEq

/-- Fresh reset state of the four-core BIO block (`reset_n = 0 → 1`):
all cores disabled (`en_sync = 0`), `pc = 0`, `x2 = 0xFFF`, `gpioMask = 0xFFFF_FFFF`,
`eventMask = 0`, FIFOs empty, filter whitelists empty (all BDMA filtered to gutters). -/
@[expose] def BioSystem.init : BioSystem :=
  let c0 := ({} : BioCoreState).reset
  { cores        := Vec4.replicate c0
    coreEnabled  := Vec4.replicate false
    quantumEpoch := Vec4.replicate 0
    shared       := {} }

/-! ## 2. Host APB Actions (`bio_bdma.sv:458-657,1703-1765`) -/

/-- Specification-level host-side APB actions on the BIO subsystem. -/
inductive HostAction where
  /-- Write `SFR_CTRL` (`0x00`): update enable bits `en[3:0]` and pulse `restart[3:0]`.
  Per `bio_bdma.sv:1969` (E8), `restart[j] = 1` resets BOTH core `j` AND FIFO `j`.
  Note (`ERRATA.md` E15): in silicon `picorv32` reset is synchronous on ICG-gated `core_clk[j]`,
  so full `c.reset` requires `en[j] = 1` and an un-stalled edge during `a_restart[j]`. -/
  | setCoreCtrl (en : BitVec 4) (restart : BitVec 4)
  /-- Write one 32-bit word to core `cid`'s 4 KiB RAM (`apbs_imem[cid]`).
  Ignored when `coreEnabled cid = true` (`bio_bdma.sv:1738`, imem exclusion). -/
  | writeImem (cid : CoreId) (wordAddr : BitVec 10) (data : BitVec 32)
  /-- Bulk-load a sequence of 32-bit words into core `cid`'s RAM starting at `baseWord`.
  Ignored when `coreEnabled cid = true` (`bio_bdma.sv:1738`). -/
  | loadImem (cid : CoreId) (baseWord : BitVec 10) (words : List (BitVec 32))
  /-- Host write to `SFR_TXF{fid}` (or alias page): enqueues `val` if FIFO has space,
  silently drops if full (`bio_bdma.sv:513-516`, `regfifo.v:102`). -/
  | pushFifo (fid : FifoId) (val : BitVec 32)
  /-- Host read from `SFR_RXF{fid}` (or alias page): dequeues head if non-empty,
  updating `lastRead`; no-op if empty (`bio_bdma.sv:517-520`, `regfifo.v:165`). -/
  | popFifo (fid : FifoId)
  /-- Write `SFR_FIFO_CLR` (`0x48`): clears FIFOs selected by `mask[3:0]`. -/
  | clearFifos (mask : BitVec 4)
  /-- Write `SFR_EVENT_SET` (`0x38` or alias): sets bits in `eventBits[23:0]`. -/
  | setEvents (mask : BitVec 24)
  /-- Write `SFR_EVENT_CLR` (`0x3C` or alias): clears bits in `eventBits[23:0]`. -/
  | clearEvents (mask : BitVec 24)
  /-- Configure FIFO-level event triggers (`SFR_ELEVEL` `0x30`, `SFR_ETYPE` `0x34`). -/
  | configFifoEvents (cfg : FifoEventConfig)
  /-- Configure BDMA address whitelist, gutters, and filter disable (`SFR_FILTER_*`,
  `SFR_MEM_GUTTER`, `SFR_PERI_GUTTER`, `SFR_CONFIG[7:6]`). -/
  | configFilter (cfg : FilterConfig)
  /-- Configure GPIO inversion masks and quantum-snap settings (`SFR_IO_*_INV`,
  `SFR_CONFIG[5:0]`). -/
  | configGpio (outInv oeInv inInv : BitVec 32)
      (snapOut : Bool) (snapOutWhich : CoreId)
      (snapIn : Bool) (snapInWhich : CoreId)
  /-- Configure host IRQ masks and edge-detect bits (`SFR_IRQMASK_0..3`, `SFR_IRQ_EDGE`). -/
  | configIrq (cfg : IrqConfig)
  /-- Initialize or modify external BDMA memory (models host/SoC accesses to shared RAM). -/
  | writeExtWord (wordAddr : BitVec 30) (data : BitVec 32)
  deriving Repr, BEq, DecidableEq

/-- Execute one host-side APB action on `BioSystem`. -/
@[expose] def applyHostAction (sys : BioSystem) (act : HostAction) : BioSystem :=
  match act with
  | .setCoreCtrl en restart =>
    let updCore (j : CoreId) : BioCoreState :=
      let c := sys.cores.get j
      if restart.getLsbD j.val then c.reset else c
    let updFifo (j : FifoId) : BioFifo :=
      let f := sys.shared.fifos.get j
      if restart.getLsbD j.val then f.clear else f
    { sys with
      cores := ⟨updCore ⟨0, by decide⟩, updCore ⟨1, by decide⟩,
                updCore ⟨2, by decide⟩, updCore ⟨3, by decide⟩⟩
      coreEnabled := ⟨en.getLsbD 0, en.getLsbD 1, en.getLsbD 2, en.getLsbD 3⟩
      shared := { sys.shared with
        fifos := ⟨updFifo ⟨0, by decide⟩, updFifo ⟨1, by decide⟩,
                  updFifo ⟨2, by decide⟩, updFifo ⟨3, by decide⟩⟩ } }
  | .writeImem cid wordAddr data =>
    if sys.coreEnabled.get cid then
      sys
    else
      let imem' := (sys.shared.imems.get cid).writeWord wordAddr data
      { sys with shared := { sys.shared with imems := sys.shared.imems.set cid imem' } }
  | .loadImem cid baseWord words =>
    if sys.coreEnabled.get cid then
      sys
    else
      let imem' := (sys.shared.imems.get cid).loadWords baseWord words
      { sys with shared := { sys.shared with imems := sys.shared.imems.set cid imem' } }
  | .pushFifo fid val =>
    let f' := (sys.shared.fifos.get fid).push val
    { sys with shared := { sys.shared with fifos := sys.shared.fifos.set fid f' } }
  | .popFifo fid =>
    let f' := (sys.shared.fifos.get fid).pop.2
    { sys with shared := { sys.shared with fifos := sys.shared.fifos.set fid f' } }
  | .clearFifos mask =>
    let clr (j : FifoId) : BioFifo :=
      let f := sys.shared.fifos.get j
      if mask.getLsbD j.val then f.clear else f
    { sys with shared := { sys.shared with
      fifos := ⟨clr ⟨0, by decide⟩, clr ⟨1, by decide⟩,
                clr ⟨2, by decide⟩, clr ⟨3, by decide⟩⟩ } }
  | .setEvents mask =>
    { sys with shared := { sys.shared with eventBits := sys.shared.eventBits ||| mask } }
  | .clearEvents mask =>
    { sys with shared := { sys.shared with eventBits := sys.shared.eventBits &&& ~~~mask } }
  | .configFifoEvents cfg =>
    { sys with shared := { sys.shared with fifoEvents := cfg } }
  | .configFilter cfg =>
    { sys with shared := { sys.shared with filter := cfg } }
  | .configGpio outInv oeInv inInv snapOut snapOutWhich snapIn snapInWhich =>
    let g := sys.shared.gpio
    let g' := { g with
      outSnapped := if !g.snapOut then g.out else g.outSnapped
      dirSnapped := if !g.snapOut then g.dir else g.dirSnapped
      outInvert := outInv, oeInvert := oeInv, inInvert := inInv,
      snapOut := snapOut, snapOutWhich := snapOutWhich,
      snapIn := snapIn, snapInWhich := snapInWhich }
    { sys with shared := { sys.shared with gpio := g' } }
  | .configIrq cfg =>
    { sys with shared := { sys.shared with irqCfg := cfg } }
  | .writeExtWord wordAddr data =>
    let ext' := sys.shared.extMem.writeWord wordAddr data
    { sys with shared := { sys.shared with extMem := ext' } }

/-! ## 3. System-Level Events & Interleaving Transition Function (`stepSystem`) -/

/-- Specification-level event driving the four-core BIO block. -/
inductive BioEvent where
  /-- Core `cid` takes one non-quantum instruction step with clock sample `clkCount`. -/
  | coreStep (cid : CoreId) (clkCount : BitVec 30 := 0#30)
  /-- Quantum pulse arrives for all cores with `mask[j] = 1`.
  Advances `quantumEpoch[j]`, updates quantum-snapped GPIO registers if selected, and
  releases every enabled core in `mask` currently waiting on `x20` (at most one `x20`
  instruction per core per tick). -/
  | quantumTick (mask : BitVec 4) (clkCounts : Vec4 (BitVec 30) := Vec4.replicate 0#30)
  /-- External GPIO input pads change to `rawPins`. -/
  | pinChange (rawPins : BitVec 32)
  /-- External `dmareq` hardware lines assert event bits `mask` (level-sensitive OR into
  `eventBits[23:0]`, `bio_bdma.sv:574-617`). -/
  | dmaReqSet (mask : BitVec 24)
  /-- Host APB operation. -/
  | host (act : HostAction)
  deriving Repr, BEq, DecidableEq

/-- Helper: during `quantumTick`, release core `cid` if its bit in `mask` is set, it is
enabled, and it is currently waiting on a quantum pulse (`isWaitingQuantum`). -/
@[expose] def releaseQuantumCore (sys : BioSystem) (mask : BitVec 4)
    (clkCounts : Vec4 (BitVec 30)) (cid : CoreId) : BioSystem :=
  if !mask.getLsbD cid.val then
    sys
  else
    let ep' := sys.quantumEpoch.set cid (sys.quantumEpoch.get cid + 1)
    let sys1 := { sys with quantumEpoch := ep' }
    if !sys1.coreEnabled.get cid then
      sys1
    else
      let c := sys1.cores.get cid
      if isWaitingQuantum cid c sys1.shared then
        let env : BioCoreEnv := { quantum := true, clkCount := clkCounts.get cid }
        let (c', sh', _) := stepCore cid c sys1.shared env
        { sys1 with cores := sys1.cores.set cid c', shared := sh' }
      else
        sys1

/-- Update quantum-snapped GPIO output/direction/input registers when the corresponding
core's quantum bit fires (`bio_bdma.sv:965-1041`).
Note (`ERRATA.md` E13.4): `quantumTick` models internal fractional-divider pulses
(`use_extclk = 0`, `penable[which]`), which drive both core quantum release and GPIO snap. -/
@[expose] def updateGpioSnap (g : GpioState) (mask : BitVec 4) : GpioState :=
  let g1 :=
    if g.snapOut && mask.getLsbD g.snapOutWhich.val then
      { g with outSnapped := g.out, dirSnapped := g.dir }
    else g
  if mask.getLsbD g1.snapInWhich.val then
    { g1 with inSnapped := g1.rawInPins ^^^ g1.inInvert }
  else g1

/-- Deterministic transition function of the four-core BIO system given an explicit
`BioEvent`. Returns `(sys', status?)`, where `status?` is `some st` for `coreStep` events. -/
@[expose] def stepSystem (sys : BioSystem) (ev : BioEvent) : BioSystem × Option StepStatus :=
  match ev with
  | .coreStep cid clkCount =>
    if !sys.coreEnabled.get cid then
      (sys, some (.blocked .disabled))
    else
      let env : BioCoreEnv := { quantum := false, clkCount := clkCount }
      let (c', sh', st) := stepCore cid (sys.cores.get cid) sys.shared env
      ({ sys with cores := sys.cores.set cid c', shared := sh' }, some st)
  | .quantumTick mask clkCounts =>
    -- Latch snapped GPIO first (`bio_bdma.sv:965-1041`), then release quantum-waiting cores
    -- in fixed hardware priority order 0, 1, 2, 3.
    let gpio' := updateGpioSnap sys.shared.gpio mask
    let sys0 := { sys with shared := { sys.shared with gpio := gpio' } }
    let sys1 := releaseQuantumCore sys0 mask clkCounts ⟨0, by decide⟩
    let sys2 := releaseQuantumCore sys1 mask clkCounts ⟨1, by decide⟩
    let sys3 := releaseQuantumCore sys2 mask clkCounts ⟨2, by decide⟩
    let sys4 := releaseQuantumCore sys3 mask clkCounts ⟨3, by decide⟩
    (sys4, none)
  | .pinChange rawPins =>
    let g := sys.shared.gpio
    ({ sys with shared := { sys.shared with gpio := { g with rawInPins := rawPins } } }, none)
  | .dmaReqSet mask =>
    ({ sys with shared := { sys.shared with eventBits := sys.shared.eventBits ||| mask } }, none)
  | .host act =>
    (applyHostAction sys act, none)

/-- Execute a finite list of `BioEvent`s sequentially from `sys`. -/
@[expose] def runTrace (sys : BioSystem) (evs : List BioEvent) : BioSystem :=
  evs.foldl (fun s ev => (stepSystem s ev).1) sys

/-- Nondeterministic multi-step reachability under arbitrary `BioEvent` schedules. -/
inductive BioSystemSteps : List BioEvent → BioSystem → BioSystem → Prop where
  | nil (s : BioSystem) : BioSystemSteps [] s s
  | cons {ev : BioEvent} {evs : List BioEvent} {s0 s1 s2 : BioSystem} :
      (stepSystem s0 ev).1 = s1 →
      BioSystemSteps evs s1 s2 →
      BioSystemSteps (ev :: evs) s0 s2

/-! ## 4. Host Readback Queries (`SFR_FLEVEL`, `SFR_RXF#`, `SFR_EVENT_STATUS`, `SFR_DBG#`, IRQs) -/

/-- Host read of `SFR_FLEVEL` (`0x0C`): 4 × 4-bit FIFO fill levels (`0..9`). -/
@[expose] def hostReadFlevel (sys : BioSystem) : BitVec 16 :=
  (sys.shared.fifos.get ⟨3, by decide⟩).level ++
  ((sys.shared.fifos.get ⟨2, by decide⟩).level ++
  ((sys.shared.fifos.get ⟨1, by decide⟩).level ++
   (sys.shared.fifos.get ⟨0, by decide⟩).level))

/-- Host peek of `SFR_RXF{fid}` (`0x20..0x2C`): head entry or `lastRead` if empty. -/
@[expose] def hostPeekFifo (sys : BioSystem) (fid : FifoId) : BitVec 32 :=
  (sys.shared.fifos.get fid).peek

/-- Host read of `SFR_EVENT_STATUS` (`0x40`): full 32-bit `aggregated_events`. -/
@[expose] def hostReadEvents (sys : BioSystem) : BitVec 32 :=
  sys.shared.aggregatedEvents

/-- Host read of `SFR_DBG{cid}` (`0x90..0x9C`): `{trapped, dbg_pc[11:0]}` (13 bits). -/
@[expose] def hostReadDbg (sys : BioSystem) (cid : CoreId) : BitVec 13 :=
  let c := sys.cores.get cid
  (if c.trapped then 1#1 else 0#1) ++ c.dbgPc

/-- Host read of core `cid`'s 4 KiB RAM (`apbs_imem[cid]`); well-defined (`some w`) only
when core `cid` is disabled (`!coreEnabled cid`, `bio_bdma.sv:1738`). -/
@[expose] def hostReadImem (sys : BioSystem) (cid : CoreId) (wordAddr : BitVec 10) :
    Option (BitVec 32) :=
  if sys.coreEnabled.get cid then none
  else some ((sys.shared.imems.get cid).readWord wordAddr)

/-- Combinational level-triggered IRQ aggregate `irq_agg[3:0]` (`bio_bdma.sv:1051-1056`).
Edge-triggered IRQ flop state (including the silicon `irq_agg_q[0]` erratum E12.2,
controlled by `irqCfg.edge`) is left to the cycle-accurate Wave-2 `qBioBdma` refinement. -/
@[expose] def hostIrqAgg (sys : BioSystem) : BitVec 4 :=
  let ev := sys.shared.aggregatedEvents
  let cfg := sys.shared.irqCfg
  let b0 : BitVec 1 := if (cfg.mask0 &&& ev) != 0#32 then 1#1 else 0#1
  let b1 : BitVec 1 := if (cfg.mask1 &&& ev) != 0#32 then 1#1 else 0#1
  let b2 : BitVec 1 := if (cfg.mask2 &&& ev) != 0#32 then 1#1 else 0#1
  let b3 : BitVec 1 := if (cfg.mask3 &&& ev) != 0#32 then 1#1 else 0#1
  b3 ++ (b2 ++ (b1 ++ b0))

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
