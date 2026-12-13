/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Semantics

/-!
# Baochip-1x BIO Architectural State (`BioIsa.State`)

Defines the architectural state of a single BIO core (`BioCoreState`) and the shared
four-core BIO block (`BioSharedState`), following the fabricated `bio_bdma.sv` /
`picorv32.v` / `regfifo.v` RTL truth (see `ERRATA.md`).

Key RTL-matched constants and invariants:
- `BioRegs`: 15 architectural registers `X1..X15`; `x0` is structurally absent and always
  reads `0#32` (`picorv32_regs_bio` stores `regs[0:14]`, `bio_bdma.sv:2080`).
- `bioFifoDepth := 9`: each `regfifo` holds 8 circular-buffer entries plus its 1-entry
  output register `storage_dat1` (`regfifo.v:86-108`, `ERRATA.md` E8).
- `bioStackAddr := 0x0000_0FFF#32`: reset `STACKADDR` written to `x2` (`bio_bdma.sv:1901`).
- `bioGpioMaskReset := 0xFFFF_FFFF#32`: reset `gpio_mask` (`bio_bdma.sv:2087`).
- `pc : BitVec 32`: full 32-bit even program counter (`picorv32.v:227,2055`); host
  `SFR_DBG0..3` exposes the low 12 bits (`dbgPc`).
- `PendingWb`: captures a writeback-phase stall (`x16..x19` full or `x20` quantum) after
  a side-effecting or volatile read phase, matching PicoRV32's `latched_store` stall
  in `cpu_state_fetch`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV

/-- BIO core index (`0..3`). -/
abbrev CoreId := Fin 4

/-- BIO shared FIFO index (`0..3`, mapped to `x16..x19`). -/
abbrev FifoId := Fin 4

/-- Effective buffering capacity of `regfifo.v` (8-word RAM + 1-word output register, E8). -/
@[expose] def bioFifoDepth : Nat := 9

/-- Initial `x2` (`sp`) value written on PicoRV32 reset (`bio_bdma.sv:1901`). -/
@[expose] def bioStackAddr : BitVec 32 := 0x0000_0FFF#32

/-- Reset value of per-core `gpio_mask` (`x26`, `bio_bdma.sv:2087`). -/
@[expose] def bioGpioMaskReset : BitVec 32 := 0xFFFF_FFFF#32

/-! ## 1. Per-Core General-Purpose Register File (`x0..x15`) -/

/-- Architectural general-purpose registers `x1..x15` of a BIO RV32E core.
`x0` is omitted structurally so `x0 = 0#32` holds by construction. -/
structure BioRegs where
  X1  : BitVec 32 := 0#32
  X2  : BitVec 32 := bioStackAddr
  X3  : BitVec 32 := 0#32
  X4  : BitVec 32 := 0#32
  X5  : BitVec 32 := 0#32
  X6  : BitVec 32 := 0#32
  X7  : BitVec 32 := 0#32
  X8  : BitVec 32 := 0#32
  X9  : BitVec 32 := 0#32
  X10 : BitVec 32 := 0#32
  X11 : BitVec 32 := 0#32
  X12 : BitVec 32 := 0#32
  X13 : BitVec 32 := 0#32
  X14 : BitVec 32 := 0#32
  X15 : BitVec 32 := 0#32
  deriving Repr, BEq, DecidableEq

/-- Read architectural register `r`; returns `0#32` for `x0` and device indices `x16..x31`. -/
@[expose] def BioRegs.get (regs : BioRegs) (r : Reg) : BitVec 32 :=
  match r with
  | .x0  => 0#32
  | .x1  => regs.X1  | .x2  => regs.X2  | .x3  => regs.X3
  | .x4  => regs.X4  | .x5  => regs.X5  | .x6  => regs.X6  | .x7  => regs.X7
  | .x8  => regs.X8  | .x9  => regs.X9  | .x10 => regs.X10 | .x11 => regs.X11
  | .x12 => regs.X12 | .x13 => regs.X13 | .x14 => regs.X14 | .x15 => regs.X15
  | _    => 0#32

/-- Write an architectural register `r ∈ x1..x15`; writes to `x0` or `x16..x31` are no-ops. -/
@[expose] def BioRegs.set (regs : BioRegs) (r : Reg) (v : BitVec 32) : BioRegs :=
  match r with
  | .x1  => { regs with X1  := v } | .x2  => { regs with X2  := v }
  | .x3  => { regs with X3  := v } | .x4  => { regs with X4  := v }
  | .x5  => { regs with X5  := v } | .x6  => { regs with X6  := v }
  | .x7  => { regs with X7  := v } | .x8  => { regs with X8  := v }
  | .x9  => { regs with X9  := v } | .x10 => { regs with X10 := v }
  | .x11 => { regs with X11 := v } | .x12 => { regs with X12 := v }
  | .x13 => { regs with X13 := v } | .x14 => { regs with X14 := v }
  | .x15 => { regs with X15 := v }
  | _    => regs

/-- Embed `BioRegs` (`x1..x15`) into a `Kraken.RISCV.RegFile 32` (`x16..x31` set to `0#32`). -/
@[expose] def BioRegs.toRegFile (regs : BioRegs) : RegFile 32 :=
  { X1  := regs.X1,  X2  := regs.X2,  X3  := regs.X3,  X4  := regs.X4,
    X5  := regs.X5,  X6  := regs.X6,  X7  := regs.X7,  X8  := regs.X8,
    X9  := regs.X9,  X10 := regs.X10, X11 := regs.X11, X12 := regs.X12,
    X13 := regs.X13, X14 := regs.X14, X15 := regs.X15 }

/-- Project `x1..x15` from a `Kraken.RISCV.RegFile 32` into `BioRegs`. -/
@[expose] def BioRegs.ofRegFile (rf : RegFile 32) : BioRegs :=
  { X1  := rf.X1,  X2  := rf.X2,  X3  := rf.X3,  X4  := rf.X4,
    X5  := rf.X5,  X6  := rf.X6,  X7  := rf.X7,  X8  := rf.X8,
    X9  := rf.X9,  X10 := rf.X10, X11 := rf.X11, X12 := rf.X12,
    X13 := rf.X13, X14 := rf.X14, X15 := rf.X15 }

@[ext]
theorem BioRegs.ext {r₁ r₂ : BioRegs}
    (h : ∀ r : Reg, r.toNat < 16 → r₁.get r = r₂.get r) : r₁ = r₂ := by
  cases r₁; cases r₂; congr
  · exact h .x1  (by decide)
  · exact h .x2  (by decide)
  · exact h .x3  (by decide)
  · exact h .x4  (by decide)
  · exact h .x5  (by decide)
  · exact h .x6  (by decide)
  · exact h .x7  (by decide)
  · exact h .x8  (by decide)
  · exact h .x9  (by decide)
  · exact h .x10 (by decide)
  · exact h .x11 (by decide)
  · exact h .x12 (by decide)
  · exact h .x13 (by decide)
  · exact h .x14 (by decide)
  · exact h .x15 (by decide)

theorem BioRegs.get_x0 (regs : BioRegs) : regs.get .x0 = 0#32 := rfl

theorem BioRegs.set_x0 (regs : BioRegs) (v : BitVec 32) : regs.set .x0 v = regs := rfl

theorem BioRegs.get_of_ge16 (regs : BioRegs) {r : Reg} (hr : 16 ≤ r.toNat) :
    regs.get r = 0#32 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem BioRegs.set_of_ge16 (regs : BioRegs) {r : Reg} (hr : 16 ≤ r.toNat) (v : BitVec 32) :
    regs.set r v = regs := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem BioRegs.get_set_same (regs : BioRegs) {r : Reg} (h0 : r ≠ .x0) (h16 : r.toNat < 16)
    (v : BitVec 32) : (regs.set r v).get r = v := by
  cases r
  · exact absurd rfl h0
  all_goals first | rfl | exact absurd h16 (by decide)

theorem BioRegs.get_set_of_ne (regs : BioRegs) {r₁ r₂ : Reg} (hne : r₁ ≠ r₂) (v : BitVec 32) :
    (regs.set r₁ v).get r₂ = regs.get r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl hne | rfl

theorem BioRegs.toRegFile_get_lt16 (regs : BioRegs) {r : Reg} (hr : r.toNat < 16) :
    regs.toRegFile.get r = regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem BioRegs.ofRegFile_toRegFile (regs : BioRegs) :
    BioRegs.ofRegFile regs.toRegFile = regs := by
  cases regs; rfl

/-! ## 2. Per-Core Architectural State -/

/-- Pending writeback latched when an instruction with a side-effecting or volatile read
phase stalls in the writeback phase (`rd ∈ x16..x19` full or `rd = x20` waiting on quantum).
Corresponds directly to `picorv32` stalling in `cpu_state_fetch` with `latched_store = 1`. -/
structure PendingWb where
  rd     : Reg
  wdata  : BitVec 32
  nextPc : BitVec 32
  deriving Repr, BEq, DecidableEq

/-- Architectural state of a single BIO PicoRV32 core. -/
structure BioCoreState where
  /-- 32-bit even program counter (`picorv32.v:227,2055`); bit 0 is always 0. -/
  pc        : BitVec 32 := 0#32
  /-- General-purpose registers `x1..x15` (`x0` hardwired to 0). -/
  regs      : BioRegs := {}
  /-- Per-core GPIO output/direction action mask (`x26`; resets to `0xFFFF_FFFF`). -/
  gpioMask  : BitVec 32 := bioGpioMaskReset
  /-- Per-core event wait sensitivity mask (`x27`; resets to `0x0000_0000`). -/
  eventMask : BitVec 32 := 0#32
  /-- Core has entered `cpu_state_trap` and halted until reset. -/
  trapped   : Bool := false
  /-- Optional writeback stalled after a side-effecting/volatile read phase. -/
  pendingWb : Option PendingWb := none
  deriving Repr, BEq, DecidableEq

/-- 12-bit debug PC reported in `SFR_DBG0..3[11:0]` (`picorv32.v:1496`). -/
@[expose] def BioCoreState.dbgPc (c : BioCoreState) : BitVec 12 :=
  c.pc.extractLsb' 0 12

/-- Reset a core while preserving unreset `x1, x3..x15` (`bio_bdma.sv:2099`),
initializing `pc := 0`, `x2 := 0xFFF`, `gpioMask := 0xFFFF_FFFF`, `eventMask := 0`. -/
@[expose] def BioCoreState.reset (c : BioCoreState) : BioCoreState :=
  { pc        := 0#32
    regs      := { c.regs with X2 := bioStackAddr }
    gpioMask  := bioGpioMaskReset
    eventMask := 0#32
    trapped   := false
    pendingWb := none }

/-! ## 3. Shared FIFO State (`regfifo.v`) -/

/-- Architectural model of one `regfifo` instance (capacity `bioFifoDepth = 9`, E8).
`entries` stores queued words oldest-first; `lastRead` mirrors `storage_dat1`, which
retains the last dequeued word when the FIFO is empty (`regfifo.v:165`). -/
structure BioFifo where
  entries  : List (BitVec 32) := []
  lastRead : BitVec 32 := 0#32
  deriving Repr, BEq, DecidableEq

/-- Number of entries currently buffered (`0..9`), reported in `SFR_FLEVEL` (4-bit). -/
@[expose] def BioFifo.level (f : BioFifo) : BitVec 4 :=
  BitVec.ofNat 4 f.entries.length

/-- Whether at least one word can be dequeued (`readable` in `regfifo.v`). -/
@[expose] def BioFifo.readable (f : BioFifo) : Bool :=
  !f.entries.isEmpty

/-- Whether there is room to enqueue a word (`writable` in `regfifo.v`, capacity 9). -/
@[expose] def BioFifo.writable (f : BioFifo) : Bool :=
  f.entries.length < bioFifoDepth

/-- Head word visible on `regfifo_rdata` (returns `lastRead` when empty, matching
`storage_dat1` in `regfifo.v:165`). -/
@[expose] def BioFifo.peek (f : BioFifo) : BitVec 32 :=
  match f.entries with
  | x :: _ => x
  | []     => f.lastRead

/-- Enqueue `v` if space is available; silently drops `v` when full (`regfifo.v:102`). -/
@[expose] def BioFifo.push (f : BioFifo) (v : BitVec 32) : BioFifo :=
  if f.writable then
    { f with entries := f.entries ++ [v] }
  else
    f

/-- Dequeue the head word if non-empty, updating `lastRead`; returns `(val, f')`. -/
@[expose] def BioFifo.pop (f : BioFifo) : BitVec 32 × BioFifo :=
  match f.entries with
  | x :: xs => (x, { entries := xs, lastRead := x })
  | []      => (f.lastRead, f)

/-- Reset FIFO pointers to empty while retaining the front output-register word in `lastRead`
(`regfifo.v:91-97,122`: once a pushed entry falls through to `storage_dat1`, `reset` clears
`readable_1`/`level0` without wiping `storage_dat1`). -/
@[expose] def BioFifo.clear (f : BioFifo) : BioFifo :=
  { entries := [], lastRead := f.peek }

/-! ## 4. Sparse Word-Addressed Memory (`Imem` & `ExtMem`) -/

/-- Executable sparse 32-bit word-addressed memory parameterized by word-address width `n`.
Newest writes are prepended; unwritten words read as `0#32`. Compact and fast under
Lean kernel `rfl`/`decide` reduction while supporting clean read/write frame proofs. -/
structure WordMem (n : Nat) where
  entries : List (BitVec n × BitVec 32) := []
  deriving Repr, BEq, DecidableEq

/-- Read the 32-bit word at word index `a` (`0#32` if never written). -/
@[expose] def WordMem.readWord {n : Nat} (m : WordMem n) (a : BitVec n) : BitVec 32 :=
  match List.lookup a m.entries with
  | some v => v
  | none   => 0#32

/-- Write full 32-bit word `v` at word index `a`. -/
@[expose] def WordMem.writeWord {n : Nat} (m : WordMem n) (a : BitVec n) (v : BitVec 32) :
    WordMem n :=
  ⟨(a, v) :: m.entries⟩

theorem WordMem.readWord_writeWord_same {n : Nat} (m : WordMem n) (a : BitVec n)
    (v : BitVec 32) : (m.writeWord a v).readWord a = v := by
  simp [WordMem.readWord, WordMem.writeWord]

theorem WordMem.readWord_writeWord_ne {n : Nat} (m : WordMem n) {a b : BitVec n}
    (hne : a ≠ b) (v : BitVec 32) : (m.writeWord a v).readWord b = m.readWord b := by
  have hb : (b == a) = false := beq_false_of_ne hne.symm
  simp only [WordMem.readWord, WordMem.writeWord, List.lookup, hb]

/-- Merge `wdata` into `old` under a 4-bit byte-enable strobe `wstrb` (little-endian). -/
@[expose] def mergeWordMask (old wdata : BitVec 32) (wstrb : BitVec 4) : BitVec 32 :=
  let b0 := if wstrb.getLsbD 0 then wdata.extractLsb' 0 8  else old.extractLsb' 0 8
  let b1 := if wstrb.getLsbD 1 then wdata.extractLsb' 8 8  else old.extractLsb' 8 8
  let b2 := if wstrb.getLsbD 2 then wdata.extractLsb' 16 8 else old.extractLsb' 16 8
  let b3 := if wstrb.getLsbD 3 then wdata.extractLsb' 24 8 else old.extractLsb' 24 8
  b3 ++ (b2 ++ (b1 ++ b0))

/-- Write bytes selected by `wstrb` into word `a` (`wstrb = 0` leaves memory unchanged). -/
@[expose] def WordMem.writeMasked {n : Nat} (m : WordMem n) (a : BitVec n)
    (wdata : BitVec 32) (wstrb : BitVec 4) : WordMem n :=
  if wstrb == 0#4 then m
  else m.writeWord a (mergeWordMask (m.readWord a) wdata wstrb)

/-- Load a sequential list of 32-bit words starting at `baseWord`. -/
@[expose] def WordMem.loadWords {n : Nat} (m : WordMem n) (baseWord : BitVec n)
    (words : List (BitVec 32)) : WordMem n :=
  let rec go (idx : Nat) (acc : WordMem n) : List (BitVec 32) → WordMem n
    | []      => acc
    | w :: ws => go (idx + 1) (acc.writeWord (baseWord + BitVec.ofNat n idx) w) ws
  go 0 m words

/-- Per-core private 4 KiB RAM (`1024 × 32-bit` words, `bioram1kx32`). -/
abbrev Imem := WordMem 10

/-- Abstract external 32-bit byte-addressed memory accessed via BDMA (`2^30 × 32-bit` words). -/
abbrev ExtMem := WordMem 30

/-! ## 5. BDMA Address Filter, FIFO Event Triggers, GPIO, and IRQ Configuration -/

/-- One 4 KiB-page-granular BDMA whitelist window (`SFR_FILTER_BASE_k`, `SFR_FILTER_BOUNDS_k`). -/
structure FilterRange where
  /-- Base 4 KiB page (`addr[31:12]`). -/
  base   : BitVec 20 := 0#20
  /-- Window length in 4 KiB pages (`SFR_FILTER_BOUNDS_k` is a length, `bio_bdma.sv:2547`). -/
  length : BitVec 20 := 0#20
  deriving Repr, BEq, DecidableEq

/-- Four-slot BDMA address filter and gutter config (`bio_bdma.sv:620-627,1341-1342,1477-1478`).
Note E11: in silicon, `disableFilterMem` disables BOTH `mem_filter` and `peri_filter`;
`disableFilterPeri` is stored in `SFR_CONFIG[6]` but unconnected in the RTL. -/
structure FilterConfig where
  r0                : FilterRange := {}
  r1                : FilterRange := {}
  r2                : FilterRange := {}
  r3                : FilterRange := {}
  memGutter         : BitVec 32 := 0#32
  periGutter        : BitVec 32 := 0#32
  disableFilterMem  : Bool := false
  disableFilterPeri : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Look up filter range `k ∈ 0..3`. -/
@[expose] def FilterConfig.rangeAt (cfg : FilterConfig) (k : Fin 4) : FilterRange :=
  match k.val with
  | 0 => cfg.r0
  | 1 => cfg.r1
  | 2 => cfg.r2
  | _ => cfg.r3

/-- Host-configured FIFO-level event triggers driving `aggregated_events[31:24]`
(`SFR_ELEVEL`, `SFR_ETYPE`, `bio_bdma.sv:787-806`). Slots `2*i` and `2*i+1` monitor FIFO `i`. -/
structure FifoEventConfig where
  level0 : BitVec 4 := 0#4
  level1 : BitVec 4 := 0#4
  level2 : BitVec 4 := 0#4
  level3 : BitVec 4 := 0#4
  level4 : BitVec 4 := 0#4
  level5 : BitVec 4 := 0#4
  level6 : BitVec 4 := 0#4
  level7 : BitVec 4 := 0#4
  ltMask : BitVec 8 := 0#8
  eqMask : BitVec 8 := 0#8
  gtMask : BitVec 8 := 0#8
  deriving Repr, BEq, DecidableEq

/-- Threshold level configured for FIFO event slot `s ∈ 0..7`. -/
@[expose] def FifoEventConfig.levelAt (cfg : FifoEventConfig) (s : Fin 8) : BitVec 4 :=
  match s.val with
  | 0 => cfg.level0 | 1 => cfg.level1 | 2 => cfg.level2 | 3 => cfg.level3
  | 4 => cfg.level4 | 5 => cfg.level5 | 6 => cfg.level6 | _ => cfg.level7

/-- Shared GPIO output, direction, input, inversion, and quantum-snap state
(`bio_bdma.sv:865-1048`). -/
structure GpioState where
  /-- Core-side GPIO output register (`gpio_out_aclk`). -/
  out          : BitVec 32 := 0#32
  /-- Core-side GPIO output-enable / direction register (`gpio_dir_aclk`, `1 = output`). -/
  dir          : BitVec 32 := 0#32
  /-- Snapped output register (`gpio_out`, latched on `snapOutWhich` quantum when `snapOut`). -/
  outSnapped   : BitVec 32 := 0#32
  /-- Snapped direction register (`gpio_dir`, latched on `snapOutWhich` quantum when `snapOut`). -/
  dirSnapped   : BitVec 32 := 0#32
  /-- External pad input pins (`bio_gpio[0..31].pi`, pre-inversion). -/
  rawInPins    : BitVec 32 := 0#32
  /-- Snapped inverted input pins (`gpio_in_snapped`). -/
  inSnapped    : BitVec 32 := 0#32
  /-- `SFR_IO_O_INV` output XOR mask. -/
  outInvert    : BitVec 32 := 0#32
  /-- `SFR_IO_OE_INV` direction XOR mask. -/
  oeInvert     : BitVec 32 := 0#32
  /-- `SFR_IO_I_INV` input XOR mask. -/
  inInvert     : BitVec 32 := 0#32
  /-- `SFR_CONFIG[2]` snap outputs to quantum. -/
  snapOut      : Bool := false
  /-- `SFR_CONFIG[1:0]` core quantum used for output snap. -/
  snapOutWhich : CoreId := ⟨0, by decide⟩
  /-- `SFR_CONFIG[5]` snap inputs to quantum. -/
  snapIn       : Bool := false
  /-- `SFR_CONFIG[4:3]` core quantum used for input snap. -/
  snapInWhich  : CoreId := ⟨0, by decide⟩
  deriving Repr, BEq, DecidableEq

/-- Effective GPIO input pins observed by cores reading `x21` (`gpio_in_maybe_snapped`). -/
@[expose] def GpioState.visibleInPins (g : GpioState) : BitVec 32 :=
  if g.snapIn then g.inSnapped else g.rawInPins ^^^ g.inInvert

/-- Effective pad output driven on `bio_gpio[0..31].po` (`bio_bdma.sv:868`). -/
@[expose] def GpioState.padOut (g : GpioState) : BitVec 32 :=
  (if g.snapOut then g.outSnapped else g.out) ^^^ g.outInvert

/-- Effective pad output-enable driven on `bio_gpio[0..31].oe` (`bio_bdma.sv:869`). -/
@[expose] def GpioState.padOe (g : GpioState) : BitVec 32 :=
  (if g.snapOut then g.dirSnapped else g.dir) ^^^ g.oeInvert

/-- Update `gpio_out_aclk`, keeping `outSnapped` in sync whenever `!snapOut`
(`bio_bdma.sv:1005-1008`). -/
@[expose] def GpioState.withOut (g : GpioState) (out' : BitVec 32) : GpioState :=
  if g.snapOut then { g with out := out' }
  else { g with out := out', outSnapped := out' }

/-- Update `gpio_dir_aclk`, keeping `dirSnapped` in sync whenever `!snapOut`
(`bio_bdma.sv:1005-1008`). -/
@[expose] def GpioState.withDir (g : GpioState) (dir' : BitVec 32) : GpioState :=
  if g.snapOut then { g with dir := dir' }
  else { g with dir := dir', dirSnapped := dir' }

/-- Host interrupt mask and edge-mode configuration (`SFR_IRQMASK_0..3`, `SFR_IRQ_EDGE`).
Note: `BioSystem.hostIrqAgg` models the combinational level-triggered `irq_agg[3:0]` signal;
`edge` stores the host-programmed `SFR_IRQ_EDGE` register for Wave-2 `qBioBdma` refinement
(where the silicon `irq_agg_q[0]` edge-detect erratum E12.2 lives in `Bio/Arch/Glue`). -/
structure IrqConfig where
  mask0 : BitVec 32 := 0#32
  mask1 : BitVec 32 := 0#32
  mask2 : BitVec 32 := 0#32
  mask3 : BitVec 32 := 0#32
  edge  : BitVec 4  := 0#4
  deriving Repr, BEq, DecidableEq

/-- Four-tuple helper for indexed arrays of size 4 with fast kernel reduction and `DecidableEq`. -/
structure Vec4 (α : Type) where
  e0 : α
  e1 : α
  e2 : α
  e3 : α
  deriving Repr, BEq, DecidableEq

/-- Read element `i : Fin 4` of a `Vec4`. -/
@[expose] def Vec4.get {α : Type} (v : Vec4 α) (i : Fin 4) : α :=
  match i.val with
  | 0 => v.e0
  | 1 => v.e1
  | 2 => v.e2
  | _ => v.e3

/-- Update element `i : Fin 4` of a `Vec4`. -/
@[expose] def Vec4.set {α : Type} (v : Vec4 α) (i : Fin 4) (x : α) : Vec4 α :=
  match i.val with
  | 0 => { v with e0 := x }
  | 1 => { v with e1 := x }
  | 2 => { v with e2 := x }
  | _ => { v with e3 := x }

/-- Construct a uniform `Vec4`. -/
@[expose] def Vec4.replicate {α : Type} (x : α) : Vec4 α := ⟨x, x, x, x⟩

theorem Vec4.get_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x : α) :
    (v.set i x).get i = x := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem Vec4.get_set_of_ne {α : Type} (v : Vec4 α) {i j : Fin 4} (hne : i ≠ j) (x : α) :
    (v.set i x).get j = v.get j := by
  rcases i with ⟨ni, hi⟩
  rcases j with ⟨nj, hj⟩
  have hnv : ni ≠ nj := fun h => hne (Fin.ext h)
  match ni, hi, nj, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hnv
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

/-- Shared block state accessed by all four BIO cores and the host APB interface. -/
structure BioSharedState where
  /-- Four shared 9-deep FIFOs (`x16..x19`). -/
  fifos      : Vec4 BioFifo := Vec4.replicate {}
  /-- Shared 32-bit GPIO state (`x21..x25`). -/
  gpio       : GpioState := {}
  /-- Sticky lower 24 bits of the shared event register (`aggregated_events[23:0]`). -/
  eventBits  : BitVec 24 := 0#24
  /-- Dynamic FIFO-level event trigger configuration (`aggregated_events[31:24]`). -/
  fifoEvents : FifoEventConfig := {}
  /-- Four private 4 KiB instruction/data memories (`bioram1kx32`), one per core. -/
  imems      : Vec4 Imem := Vec4.replicate {}
  /-- Abstract external memory backing BDMA AXI/AHB accesses. -/
  extMem     : ExtMem := {}
  /-- BDMA address whitelist and gutter configuration. -/
  filter     : FilterConfig := {}
  /-- Host IRQ mask and edge configuration. -/
  irqCfg     : IrqConfig := {}
  deriving Repr, BEq, DecidableEq

/-- Evaluate the 8 dynamic FIFO-level event bits (`aggregated_events[31:24]`,
`bio_bdma.sv:787-805`). Slot `s` compares FIFO `s / 2` level against `levelAt s`. -/
@[expose] def evalFifoEventBits (fifos : Vec4 BioFifo) (cfg : FifoEventConfig) : BitVec 8 :=
  let bitOf (s : Fin 8) : BitVec 1 :=
    let fid : FifoId := ⟨s.val / 2, by omega⟩
    let lv := (fifos.get fid).level
    let th := cfg.levelAt s
    let fire :=
      (cfg.eqMask.getLsbD s.val && (lv == th)) ||
      (cfg.ltMask.getLsbD s.val && (lv.ult th)) ||
      (cfg.gtMask.getLsbD s.val && (th.ult lv))
    if fire then 1#1 else 0#1
  bitOf ⟨7, by decide⟩ ++ (bitOf ⟨6, by decide⟩ ++ (bitOf ⟨5, by decide⟩ ++
  (bitOf ⟨4, by decide⟩ ++ (bitOf ⟨3, by decide⟩ ++ (bitOf ⟨2, by decide⟩ ++
  (bitOf ⟨1, by decide⟩ ++ bitOf ⟨0, by decide⟩))))))

/-- Full 32-bit `aggregated_events` register visible to cores (`x30`) and host
(`SFR_EVENT_STATUS`): `{fifoEventBits[7:0], eventBits[23:0]}`. -/
@[expose] def BioSharedState.aggregatedEvents (s : BioSharedState) : BitVec 32 :=
  evalFifoEventBits s.fifos s.fifoEvents ++ s.eventBits

/-! ## 6. Single-Core Environment Inputs & Step Outcome Types -/

/-- Environment inputs supplied to a single-core step (`stepCore`).
Does not expose PicoRV32 microarchitectural cycle counts: `clkCount` is an abstract
30-bit clock sample visible only when software reads `x31`, and `quantum` signals
whether a quantum pulse arrives on this step. -/
structure BioCoreEnv where
  /-- True iff a quantum pulse (`quantum[j]`) arrives on this step. -/
  quantum  : Bool := false
  /-- Abstract 30-bit `core_clk_count[j]` value returned in `x31[29:0]`. -/
  clkCount : BitVec 30 := 0#30
  deriving Repr, BEq, DecidableEq

/-- Reason why a BIO core could not retire an instruction on a step. -/
inductive BlockReason where
  | disabled
  | trapped
  | fifoEmpty (fid : FifoId)
  | fifoFull  (fid : FifoId)
  | quantum
  | event
  deriving Repr, BEq, DecidableEq

/-- Outcome of a single `stepCore` invocation. -/
inductive StepStatus where
  /-- Instruction completed and `pc` advanced. -/
  | stepped
  /-- Core could not proceed; zero architectural state change. -/
  | blocked (reason : BlockReason)
  /-- Read phase committed a FIFO pop (or latched a volatile read) and writeback stalled
  into `pendingWb`; `pc` has not advanced. -/
  | blockedWriteback (reason : BlockReason)
  /-- Core fetched an illegal/unsupported instruction and transitioned to `trapped = true`. -/
  | trapped
  deriving Repr, BEq, DecidableEq

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
