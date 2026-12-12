/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x BIO Closed-Loop RAM Composition (`BioBdmaFullState`, `stepBioBdmaClosedLoopOf`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop`)

Composes the `11,849`-FF `qBioBdmaOf` architectural model closed-loop with the four behavioral
`1024 × 32` single-port synchronous instruction-memory macros `bioram1kx32`
(`ImemRam.bioram1kx32Step`), while keeping the redacted third-party AXI→AHB bridge (`peri_axi2ahb`)
explicit as a cut in the top-level I/O signature (`bridge_cut : BridgeCutIn` / `BridgeCutOut`).

Shared canonical top-level step function for downstream L2 (silicon equivalence), L4 (datasheet /
security), L5 (end-to-end BIO programs), and L6 (live ground theorem) workstreams:
- `BioRams4 := Fin 4 → Bioram1kx32State`
- `BioBdmaFullState`: `{ chip : BioBdmaState.qtype.interp, rams : BioRams4 }`
- `BioBdmaClosedLoopIn`: external clocks + functional pins + explicit `bridge_cut` (omits the
  internal `imem_rb_q` wire closed by `BioRams4`)
- `stepBioBdmaClosedLoopOf` & `runBioBdmaClosedLoopOf`: single-cycle and multi-cycle closed-loop
  steppers clocking the 4 `bioram1kx32` macros on functional rising `aclk`
  (`ticks.tick_aclk = 1#1 ∧ cmatpg = 0#1 ∧ cmbist = 0#1`), holding RAMs under `cmatpg`/`cmbist`.
- `stepBioBdmaClosedLoopOf_idle_frame`: when all 4 clock ticks are `0`, `reset_n = 1#1`, and
  `a_restart = 0#4`, BOTH `chip` (`11,849` FF) AND all 4 `bioram1kx32` RAMs are preserved
  identically.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

public section

/-! ## 1. Four-RAM State & Closed-Loop I/O Bundle -/

/-- Behavioral state of all four `1024 × 32` single-port instruction memories (`bioram1kx32`). -/
abbrev BioRams4 : Type := Fin 4 → Bioram1kx32State

/-- All-zeros initial state for a single `bioram1kx32` macro. -/
@[expose] def Bioram1kx32State.zero : Bioram1kx32State where
  mem := fun _ => 0#32
  q   := 0#32

/-- All-zeros initial state for all four `bioram1kx32` instruction memories. -/
@[expose] def BioRams4.zero : BioRams4 := fun _ => Bioram1kx32State.zero

/-- Complete closed-loop state of the Baochip-1x BIO subsystem: the `11,849`-FF logic state
(`BioBdmaState`) coupled with all four `1024 × 32` instruction-memory macros (`BioRams4`). -/
structure BioBdmaFullState where
  chip : BioBdmaState.qtype.interp
  rams : BioRams4

/-- Top-level inputs to closed-loop `bio_bdma`: identical to `BioBdmaIn` except that the four
internal `bioram1kx32` read returns `imem_rb_q[0..3]` are supplied internally by `BioRams4`,
while the redacted `peri_axi2ahb` peripheral bridge cut (`bridge_cut`) remains explicit. -/
structure BioBdmaClosedLoopIn where
  ticks       : BioClockTicks.qtype.interp
  reset_n     : BitVec 1
  cmatpg      : BitVec 1
  cmbist      : BitVec 1
  sramtrm     : BitVec 3
  rbif_ramtrm : (QType.array (.bits 16) 4).interp
  bio_gpio_pi : BitVec 32
  dmareq      : BitVec 192
  apbs        : ApbSlaveIn.qtype.interp
  apbs_imem   : (QType.array ApbSlaveIn.qtype 4).interp
  apbs_fifo   : (QType.array ApbSlaveIn.qtype 4).interp
  axim_rsp    : AxilRsp.qtype.interp
  ahbm        : AhbmSlaveIn.qtype.interp
  bridge_cut  : BridgeCutIn.qtype.interp

/-- Decode a packed denotational `Bioram1kx32Cmd.qtype.interp` tuple into `Bioram1kx32Cmd`. -/
@[expose] def bioramCmdFromInterp (c : Bioram1kx32Cmd.qtype.interp) : Bioram1kx32Cmd where
  cen  := c.1
  gwen := c.2.1
  wen  := c.2.2.1
  a    := c.2.2.2.1
  d    := c.2.2.2.2.1

/-- Feed the four behavioral `bioram1kx32` read outputs (`rams j |>.q`) into `BioBdmaIn`. -/
@[expose] def feedBioRams4 (rams : BioRams4) (inp : BioBdmaClosedLoopIn) :
    BioBdmaIn.qtype.interp :=
  let rbQ : (QType.array (.bits 32) 4).interp :=
    QVec.cons (rams 0).q (QVec.cons (rams 1).q (QVec.cons (rams 2).q (QVec.cons (rams 3).q .nil)))
  let func : BioBdmaFuncIn.qtype.interp :=
    (inp.reset_n, inp.cmatpg, inp.cmbist, inp.sramtrm, inp.rbif_ramtrm, inp.bio_gpio_pi,
     inp.dmareq, inp.apbs, inp.apbs_imem, inp.apbs_fifo, inp.axim_rsp, inp.ahbm,
     rbQ, inp.bridge_cut, ())
  (inp.ticks, func, ())

/-- Step all four behavioral `bioram1kx32` macros on a rising functional `aclk` edge
(`tickAclk = 1#1 ∧ cmatpg = 0#1 ∧ cmbist = 0#1`), leaving all four RAMs unchanged when
`tickAclk = 0#1`, when `cmatpg = 1#1` (`AN2D U36` gates `rb_clk = 0`), or when `cmbist = 1#1`
(`rbspmux` disconnects functional `imem_cmd` in favor of the 306 external BIST pins omitted from
`BioBdmaClosedLoopIn` and tied `0` under functional mode; `FRONTEND_NOTES.md:116-120, 148-151`). -/
@[expose] def stepBioRams4 (tickAclk cmatpg cmbist : BitVec 1) (rams : BioRams4)
    (cmds : (QType.array Bioram1kx32Cmd.qtype 4).interp) : BioRams4 :=
  if tickAclk = 1#1 ∧ cmatpg = 0#1 ∧ cmbist = 0#1 then
    fun j =>
      let cmd := bioramCmdFromInterp (cmds.getD (QType.default Bioram1kx32Cmd.qtype) j.val)
      (bioram1kx32Step (rams j) cmd).1
  else
    rams

/-! ## 2. Closed-Loop Single-Cycle & Multi-Cycle Steppers -/

/-- Single-cycle closed-loop step composing `qBioBdmaOf` (`11,849` FF) with all four `bioram1kx32`
macros while keeping the `peri_axi2ahb` peripheral bridge cut explicit in `BioBdmaClosedLoopIn`
and `BioBdmaOut`. -/
@[expose] def stepBioBdmaClosedLoopOf
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn) :
    BioBdmaFullState × BioBdmaOut.qtype.interp :=
  let (chipNext, out) :=
    (qBioBdmaOf adapterMod crossbarMod).stepFn st.chip (feedBioRams4 st.rams inp)
  let ramsNext :=
    stepBioRams4 qget(inp.ticks.tick_aclk) inp.cmatpg inp.cmbist st.rams qget(out.imem_cmd)
  ({ chip := chipNext, rams := ramsNext }, out)

/-- Multi-cycle closed-loop state trace (`k` cycles from `s0` under input schedule `inputs`). -/
@[expose] def runBioBdmaClosedLoopOf
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (s0 : BioBdmaFullState) (inputs : Nat → BioBdmaClosedLoopIn) : Nat → BioBdmaFullState
  | 0 => s0
  | k + 1 =>
      (stepBioBdmaClosedLoopOf adapterMod crossbarMod
        (runBioBdmaClosedLoopOf adapterMod crossbarMod s0 inputs k) (inputs k)).1

/-! ## 3. Closed-Loop Structural Theorems (`<= std3`) -/

/-- **Closed-Loop Idle-Frame Preservation (`stepBioBdmaClosedLoopOf_idle_frame`, `<= std3`):**
When all four clock ticks are `0` (`BioClockTicks.allZero`), `reset_n = 1#1`, and
`a_restart = 0#4`, BOTH the `11,849`-FF `BioBdmaState` AND all four `bioram1kx32` instruction
memories are preserved identically. -/
theorem stepBioBdmaClosedLoopOf_idle_frame
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (hTicks : inp.ticks = BioClockTicks.allZero)
    (hRstN : inp.reset_n = 1#1)
    (hARst : qget(st.chip.sharedAclkGlue.hostSync.a_restart) = 0#4) :
    (stepBioBdmaClosedLoopOf adapterMod crossbarMod st inp).1 = st := by
  rcases st with ⟨chip, rams⟩
  dsimp only [stepBioBdmaClosedLoopOf, feedBioRams4, stepBioRams4]
  rw [hTicks]
  have hChip := stepBioBdmaOf_idle_frame adapterMod crossbarMod chip
    (inp.reset_n, inp.cmatpg, inp.cmbist, inp.sramtrm, inp.rbif_ramtrm, inp.bio_gpio_pi,
     inp.dmareq, inp.apbs, inp.apbs_imem, inp.apbs_fifo, inp.axim_rsp, inp.ahbm,
     QVec.cons (rams 0).q (QVec.cons (rams 1).q (QVec.cons (rams 2).q
       (QVec.cons (rams 3).q .nil))), inp.bridge_cut, ()) hRstN hARst
  have hTickZero : (let z := BioClockTicks.allZero; qget(z.tick_aclk)) ≠ 1#1 := by decide
  simp only [hTickZero, false_and, ↓reduceIte]
  exact congrArg (fun c => BioBdmaFullState.mk c rams) hChip

/-- **Closed-Loop `sfr_cfginfo` APB Readback (`stepBioBdmaClosedLoopOf_sfr_cfginfo_readback`):**
Reading APB offset `0x004` through the closed-loop stepper returns `0x10000408` with `pready = 1`,
`pslverr = 0`. -/
theorem stepBioBdmaClosedLoopOf_sfr_cfginfo_readback
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (hPsel : qget(inp.apbs.psel) = 1#1)
    (hPaddr : qget(inp.apbs.paddr) = 0x004#12)
    (hPenable : qget(inp.apbs.penable) = 1#1)
    (hPwrite : qget(inp.apbs.pwrite) = 0#1) :
    let out := (stepBioBdmaClosedLoopOf adapterMod crossbarMod st inp).2
    bioOutApbx out = (0x10000408#32, 1#1, 0#1, ()) :=
  stepBioBdmaOf_sfr_cfginfo_readback adapterMod crossbarMod st.chip (feedBioRams4 st.rams inp)
    hPsel hPaddr hPenable hPwrite

private theorem bioram1kx32Step_write_full (ram : Bioram1kx32State)
    (cmd : Bioram1kx32Cmd.qtype.interp) (addr : BitVec 10) (wdata : BitVec 32)
    (hCen : cmdCen cmd = 0#1) (hGwen : cmdGwen cmd = 0#1) (hWen : cmdWen cmd = 0x00000000#32)
    (hA : cmdA cmd = addr) (hD : cmdD cmd = wdata) :
    let ram' := (bioram1kx32Step ram (bioramCmdFromInterp cmd)).1
    ram'.mem addr = wdata ∧ ram'.q = ram.mem addr := by
  rcases cmd with ⟨cen, gwen, wen, a, d, ⟨⟩⟩
  have h1 : cen = 0#1 := hCen
  have h2 : gwen = 0#1 := hGwen
  have h3 : wen = 0x00000000#32 := hWen
  have h4 : a = addr := hA
  have h5 : d = wdata := hD
  subst h1 h2 h3 h4 h5
  dsimp only [bioram1kx32Step, bioramCmdFromInterp]
  have hNot0 : ~~~(0x00000000#32 : BitVec 32) = BitVec.allOnes 32 := rfl
  have hNotF : ~~~(BitVec.allOnes 32) = 0#32 := rfl
  simp only [↓reduceIte, hNot0, hNotF, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero,
    and_self]

/-- **Closed-Loop Host IMEM Write Commits into `bioram1kx32`
(`stepBioBdmaClosedLoopOf_host_imem_write`, `<= std3`):**
In functional mode (`cmatpg = 0#1`, `cmbist = 0#1`), when core `j` is disabled (`en_sync[j] = 0#1`),
`tick_aclk = 1#1`, and the host synchronizer presents a write (`psel_sync1 = 1#1`,
`host_mem_wr_stb = 1#1`), `stepBioBdmaClosedLoopOf` commits the full 32-bit word `host_mem_wdata`
at word address `host_mem_addr_sync1` into `rams' j` and captures the prior word into `(rams' j).q`
(Read-First semantics). -/
theorem stepBioBdmaClosedLoopOf_host_imem_write
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (j : Fin 4)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1)
    (hAtpg : inp.cmatpg = 0#1)
    (hBist : inp.cmbist = 0#1)
    (hEn :
      pcEnSync (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1)
    (hPsel :
      pcPselSync1
        (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1)
    (hWrStb :
      pcWrStb (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1) :
    let pcJ := qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let addr := pcAddrSync1 pcJ
    let wdata := pcWdata pcJ
    let ram' := (stepBioBdmaClosedLoopOf adapterMod crossbarMod st inp).1.rams j
    ram'.mem addr = wdata ∧ ram'.q = (st.rams j).mem addr := by
  have hHost := stepBioBdmaOf_host_imem_access adapterMod crossbarMod st.chip
    (feedBioRams4 st.rams inp) j hEn
  rcases hHost with ⟨hA, hD, hGwen, hWen, hCen, _⟩
  have hOr1 : ∀ x : BitVec 1, ~~~(x ||| 1#1) = 0#1 := by decide
  have hCen0 : cmdCen ((bioOutImemCmd ((qBioBdmaOf adapterMod crossbarMod).stepFn st.chip
      (feedBioRams4 st.rams inp)).2).getD (QType.default Bioram1kx32Cmd.qtype) j.val) = 0#1 := by
    rw [hCen, hPsel]; exact hOr1 _
  have hGwen0 : cmdGwen ((bioOutImemCmd ((qBioBdmaOf adapterMod crossbarMod).stepFn st.chip
      (feedBioRams4 st.rams inp)).2).getD (QType.default Bioram1kx32Cmd.qtype) j.val) = 0#1 := by
    rw [hGwen, hWrStb]; rfl
  dsimp only [stepBioBdmaClosedLoopOf, stepBioRams4]
  simp only [hTkA, hAtpg, hBist, and_self, ↓reduceIte]
  exact bioram1kx32Step_write_full (st.rams j) _ _ _ hCen0 hGwen0 hWen hA hD

/-- **Closed-Loop DFT/BIST Gating (`stepBioBdmaClosedLoopOf_dft_gates_rams`, `<= std3`):**
Whenever `cmatpg = 1#1` (`AN2D U36` gates `rb_clk = 0`) or `cmbist = 1#1` (`rbspmux` disconnects
functional `imem_cmd`), functional closed-loop RAM updates are suppressed identically across all
four `bioram1kx32` macros (closing Audit R98 `P1-12`). -/
theorem stepBioBdmaClosedLoopOf_dft_gates_rams
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (hDft : inp.cmatpg = 1#1 ∨ inp.cmbist = 1#1) :
    (stepBioBdmaClosedLoopOf adapterMod crossbarMod st inp).1.rams = st.rams := by
  dsimp only [stepBioBdmaClosedLoopOf, stepBioRams4]
  rcases hDft with hA | hB
  · have hNe : (1#1 : BitVec 1) ≠ 0#1 := by decide
    simp only [hA, hNe, false_and, and_false, ↓reduceIte]
  · have hNe : (1#1 : BitVec 1) ≠ 0#1 := by decide
    simp only [hB, hNe, and_false, ↓reduceIte]

/-! ## 4. Concrete Closed-Loop Steppers & Theorems (`qBioBdma`, `<= std3`) -/

/-- Concrete single-cycle closed-loop step composing the `11,849`-FF `qBioBdma` architectural
model with all four `bioram1kx32` instruction-memory macros (`BioRams4`), keeping the redacted
`peri_axi2ahb` peripheral bridge cut explicit in `BioBdmaClosedLoopIn` / `BioBdmaOut`. -/
@[expose] def stepBioBdmaClosedLoop
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn) :
    BioBdmaFullState × BioBdmaOut.qtype.interp :=
  stepBioBdmaClosedLoopOf Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar st inp

/-- Concrete multi-cycle closed-loop state trace (`k` cycles from `s0` under `inputs`). -/
@[expose] def runBioBdmaClosedLoop
    (s0 : BioBdmaFullState) (inputs : Nat → BioBdmaClosedLoopIn) : Nat → BioBdmaFullState :=
  runBioBdmaClosedLoopOf Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar s0 inputs

/-- **Concrete Closed-Loop Idle-Frame Preservation (`stepBioBdmaClosedLoop_idle_frame`,
`<= std3`):** When all four clock ticks are `0`, `reset_n = 1#1`, and `a_restart = 0#4`, BOTH all
`11,849` flip-flops of `qBioBdma` AND all four `bioram1kx32` instruction memories are preserved
identically. -/
theorem stepBioBdmaClosedLoop_idle_frame
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (hTicks : inp.ticks = BioClockTicks.allZero)
    (hRstN : inp.reset_n = 1#1)
    (hARst : qget(st.chip.sharedAclkGlue.hostSync.a_restart) = 0#4) :
    (stepBioBdmaClosedLoop st inp).1 = st :=
  stepBioBdmaClosedLoopOf_idle_frame Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp hTicks hRstN hARst

/-- **Concrete Closed-Loop `sfr_cfginfo` APB Readback (`stepBioBdmaClosedLoop_sfr_cfginfo_readback`,
`<= std3`):** Reading APB offset `0x004` returns `0x10000408` with `pready = 1`, `pslverr = 0`. -/
theorem stepBioBdmaClosedLoop_sfr_cfginfo_readback
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (hPsel : qget(inp.apbs.psel) = 1#1)
    (hPaddr : qget(inp.apbs.paddr) = 0x004#12)
    (hPenable : qget(inp.apbs.penable) = 1#1)
    (hPwrite : qget(inp.apbs.pwrite) = 0#1) :
    let out := (stepBioBdmaClosedLoop st inp).2
    bioOutApbx out = (0x10000408#32, 1#1, 0#1, ()) :=
  stepBioBdmaClosedLoopOf_sfr_cfginfo_readback Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp hPsel hPaddr hPenable hPwrite

/-- **Concrete Closed-Loop Host IMEM Write Commits into `bioram1kx32`
(`stepBioBdmaClosedLoop_host_imem_write`, `<= std3`):** Under functional mode
(`cmatpg = 0#1 ∧ cmbist = 0#1`), commits the full 32-bit host write word into `rams' j`. -/
theorem stepBioBdmaClosedLoop_host_imem_write
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (j : Fin 4)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1)
    (hAtpg : inp.cmatpg = 0#1)
    (hBist : inp.cmbist = 0#1)
    (hEn :
      pcEnSync (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1)
    (hPsel :
      pcPselSync1
        (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1)
    (hWrStb :
      pcWrStb (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1) :
    let pcJ := qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let addr := pcAddrSync1 pcJ
    let wdata := pcWdata pcJ
    let ram' := (stepBioBdmaClosedLoop st inp).1.rams j
    ram'.mem addr = wdata ∧ ram'.q = (st.rams j).mem addr :=
  stepBioBdmaClosedLoopOf_host_imem_write Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp j hTkA hAtpg hBist hEn hPsel hWrStb

/-- **Concrete Closed-Loop DFT/BIST Gating (`stepBioBdmaClosedLoop_dft_gates_rams`, `<= std3`):**
Whenever `cmatpg = 1#1` or `cmbist = 1#1`, functional closed-loop RAM updates are suppressed. -/
theorem stepBioBdmaClosedLoop_dft_gates_rams
    (st : BioBdmaFullState)
    (inp : BioBdmaClosedLoopIn)
    (hDft : inp.cmatpg = 1#1 ∨ inp.cmbist = 1#1) :
    (stepBioBdmaClosedLoop st inp).1.rams = st.rams :=
  stepBioBdmaClosedLoopOf_dft_gates_rams Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp hDft

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
