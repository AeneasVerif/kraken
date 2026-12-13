/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesDispatch
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitnessData
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Concrete Live-Bao1x Execution Witnesses (`addMul32`, `sumArray32`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness`)

100% Kraken-free & compiler-free (`0` `Kraken.*` imports, `0` `LeanQbe.T.IL` imports, strictly
`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings) kernel-checked concrete
hardware execution witnesses directly on the live Baochip-1x Quartz RTL (`Core.qVexRiscvCore`,
`4,625` FF, and `qBaochip1xSiliconWrap`, `11,548` FF):

1. **Clean Post-Flush Initial State & Preloaded Cache Constructors (`0x6000_0000..0x7FFF_FFFF`):**
   - `mkCleanCoreState` / `mkCleanChipState`: post-reset, `bootX0Clr = 0`, `regFile[0] = 0`,
     `DebugAclkIdle`, `satp.mode = 0`, `priv = M`, `mie = sie = 0`, empty pipeline, post-flush
     ICache/DCache flags (`flushCounter = 0x80`), idle `DbusAxi` (`forkAddrEn = forkDataEn = 1`).
   - `mkPreloadedCacheRams16` / `mkPreloadedChipRams18`: pre-populates way 0 of ICache/DCache with
     code & stack/data cache lines matching `extMem`, with universal proofs of
     `coreInvConcrete.holds`, `DebugAclkIdle`, `PhysMemHasBytes`, `absPc`, and register setup.
2. **Full 41-Cycle Kernel-Checked `addMul32(6, 7, 0)` Execution Witness
   (`bao1x_core_exec_addMul32_witness`):**
   - Executes `addMul32Bytes` (68 bytes / 17 RV32IM instructions) at `baseAddr = 0x6000_0000#32`,
     `ra = 0x6000_1000#32`, `sp0 = 0x6000_2000#32`, `a0 = 6#32`, `a1 = 7#32`, `a2 = 0#32` on live
     `Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnv` across all `41` cycles (`t = 0..40`),
     verifying every cycle in Lean's C++ kernel via `kernel_rfl` (`<= std3`, zero `native_decide`).
   - Proves `CoreCleanPinSchedule`, `DebugAclkIdle` preservation across all `41` cycles,
     `coreInvConcrete.holds` at entry, `CoreWithRamsStep` + `Bao1xBusEnvStep` + `absPc ≠ ra` at
     every `t < 41`, exact `qVexRiscvCore.stateAt` coupling, and at cycle `41`:
     **`absPc = 0x6000_1000#32` (`ra`)**, **`absReg regA0 = 42#32`**, **`absReg regSp = sp0`**,
     **`s0..s11` preserved**, write-through `extMem[0x6000_1ff0] = 42#32`, and `addMul32Bytes`
     preserved in `extMem`.
3. **Whole-Chip `11,548`-FF `qBaochip1xSiliconWrap` Entry Step (`bao1x_chip_addMul32_entry_step`)
   and `sumArray32([42#32])` Initial-State + Entry-Step Witness
   (`bao1x_core_sumArray32_1elem_entry_witness`):**
   - Proves `Bao1xCleanPins` (`SiliconFunctionalPins`) and live `11,548`-FF `qBaochip1xSiliconWrap`
     entry step matching `addMul32` cycle 0 -> 1 (full 47-cycle whole-chip completion to `a0 = 42`
     verified via VM simulation).
   - Proves clean initial state + `coreInvConcrete.holds` + `PhysMemHasBytes` + `PhysMemHasWords32`
     + live `Core.qVexRiscvCore` entry step for `sumArray32([42#32])` at `arrPtr = 0x6000_3000#32`
     (full 154-cycle completion to `a0 = 42` verified via VM simulation; full 154-cycle kernel
     unrolling omitted to keep file build time under 3 minutes).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesDispatch (feedRamsToVexCore)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq? | throwError "kernel_rfl: expected Eq, got {ty}"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

@[expose] public section

/-! ## 1. Named ABI Register Indices & Clean Post-Flush Initial State Constructors -/

abbrev regZero : Fin 32 := ⟨0, by decide⟩
abbrev regRa   : Fin 32 := ⟨1, by decide⟩
abbrev regSp   : Fin 32 := ⟨2, by decide⟩
abbrev regA0   : Fin 32 := ⟨10, by decide⟩
abbrev regA1   : Fin 32 := ⟨11, by decide⟩
abbrev regA2   : Fin 32 := ⟨12, by decide⟩

/-- RISC-V ILP32 callee-saved registers (`s0..s11` = `x8, x9, x18..x27`). -/
def calleeSavedRegs : List (Fin 32) :=
  [ ⟨8, by decide⟩,  ⟨9, by decide⟩,  ⟨18, by decide⟩, ⟨19, by decide⟩
  , ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩
  , ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩ ]

/-- Project architectural RV32 integer register `r : Fin 32` from live `CpuAclkState`. -/
def absReg (st : CpuAclkState.interp) (r : Fin 32) : BitVec 32 :=
  qvecGet qget(st.regFile.regFile) r

/-- Construct a 32-entry register file with `ra`, `sp0`, `a0`, `a1`, `a2` and `0` elsewhere. -/
def mkRegVec (ra sp0 a0 a1 a2 : BitVec 32) : QVec (BitVec 32) 32 :=
  .cons 0#32 (.cons ra (.cons sp0 (.cons 0#32
  (.cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32
  (.cons 0#32 (.cons 0#32 (.cons a0 (.cons a1
  (.cons a2 (.cons 0#32 (.cons 0#32 (.cons 0#32
  (.cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32
  (.cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32
  (.cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32
  (.cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil)))))))))))))))))))))))))))))))

/-- Clean post-reset, post-flush `4,213`-FF `CpuAclkState` at `pc0` with `ra, sp0, a0, a1, a2`. -/
def mkCleanCpuAclkState (pc0 ra sp0 a0 a1 a2 : BitVec 32) : CpuAclkState.interp :=
  let fetchSt : Fetch.FetchState.interp :=
    Fetch.FetchStateRec.toQ
      { booted := 1#1, inc := 0#1, pcReg := pc0, s1InValid := 0#1, s2Valid := 0#1, s2Pc := pc0 }
  let decompSt : Fetch.DecompState.interp :=
    Fetch.DecompStateRec.toQ
      { decodePc := pc0, bufData := 0#16, bufValid := 0#1, bufValidLatch := 0#1
      , throw2Latch := 0#1, throw2Reg := 0#1 }
  let regFileSt : RegFile.RegFileState.interp :=
    RegFile.RegFileStateRec.toQ
      { bootX0Clr := 0#1
      , wbBuf := { valid := 0#1, address := 0#5, data := 0#32 }
      , regFile := mkRegVec ra sp0 a0 a1 a2 }
  let csrTrapSt : CsrTrap.CsrTrapState.interp :=
    let d := CsrTrap.CsrTrapStateRec.ofQ CsrTrap.CsrTrapState.default
    CsrTrap.CsrTrapStateRec.toQ
      { d with
        file :=
          { d.file with
            privilege := .machine
            mstatus := { d.file.mstatus with mpp := .machine, spp := 1#1 }
            mTrap := { d.file.mTrap with tvecBase := 0x18000000#30 }
            misa := { base := 1#2, ext := 0#26 } } }
  let icacheSt : ICache.ICacheState.interp :=
    let d := ICache.ICacheStateRec.ofQ ICache.ICacheState.default
    ICache.ICacheStateRec.toQ
      { d with
        loader :=
          { d.loader with
            flushPending := 0#1
            flushCounter := 0x80#8
            flushReadyPrev := 1#1 } }
  let dcacheSt : DataCache.DataCacheState.interp :=
    let d := DataCache.DataCacheStateRec.ofQ DataCache.DataCacheState.default
    DataCache.DataCacheStateRec.toQ
      { d with
        ctrl :=
          { d.ctrl with
            flusherCounter := 0x80#8
            loaderWays := 1#4 } }
  let dbusAxiSt : DbusAxi.DbusAxiState.interp :=
    let d := DbusAxi.DbusAxiStateRec.ofQ DbusAxi.DbusAxiState.default
    DbusAxi.DbusAxiStateRec.toQ
      { d with
        forkAddrEn := 1#1
        forkDataEn := 1#1 }
  (fetchSt, decompSt, StageRegs.PipeStagesState.default, regFileSt,
   MulDiv.MulDivState.qtype.default, AesZkn.AesZknState.qtype.default,
   csrTrapSt, Mmu.MmuState.qtype.default, icacheSt, dcacheSt, dbusAxiSt, ())

/-- Clean post-reset, post-flush `4,625`-FF `VexCoreState` with quiescent debug/JTAG domains. -/
def mkCleanCoreState (pc0 ra sp0 a0 a1 a2 : BitVec 32) : VexCoreState.interp :=
  (mkCleanCpuAclkState pc0 ra sp0 a0 a1 a2,
   Debug.DebugAclkState.default,
   Debug.JtagTckPosState.default,
   Debug.JtagTckNegState.default,
   ())

/-- Clean post-reset, post-flush `11,548`-FF `Baochip1xState` embedding `mkCleanCoreState`. -/
def mkCleanChipState (pc0 ra sp0 a0 a1 a2 : BitVec 32) : Baochip1xState.interp :=
  let b := Baochip1xState.default
  (mkCleanCoreState pc0 ra sp0 a0 a1 a2, b.2.1, b.2.2.1, ())

/-- Clean external pin base for `qBaochip1xSiliconWrap` (`rst = 0`, `jtagTrstN = 1`, clocks on). -/
def cleanChipInBase : Baochip1xSiliconWrapIn.interp :=
  let b := Baochip1xIn.default
  let func : Baochip1xIn.interp :=
    (0#1, 1#1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1,
     b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.1,
     b.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.1,
     b.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
  (ClockTicks5.allActive, 0#1, func, ())

/-- Byte-addressed physical memory loaded with `code` at `codeBase` and `0` elsewhere. -/
def mkCodeMem (codeBase : BitVec 32) (code : ByteArray) : PhysMem :=
  fun a =>
    let diff := (a - codeBase).toNat
    if h : diff < code.size then (code[diff]).toBitVec else 0#8

/-- Write a list of 32-bit little-endian words into `mem` starting at `arrPtr`. -/
def writeWords32 (arrPtr : BitVec 32) (words : List (BitVec 32)) (mem : PhysMem) : PhysMem :=
  let rec go (idx : Nat) (ws : List (BitVec 32)) (m : PhysMem) : PhysMem :=
    match ws with
    | [] => m
    | w :: rest => go (idx + 1) rest (m.writeMasked32 (arrPtr + BitVec.ofNat 32 (4 * idx)) w 0xf#4)
  go 0 words mem

/-- Round a 32-bit physical address down to its 32-byte cache line base. -/
def lineAlign32 (a : BitVec 32) : BitVec 32 := a &&& 0xffffffe0#32

/-- List of 32-byte-aligned cache line base addresses covering `[codeBase, codeBase + codeLen)`. -/
def codeLineAddrs (codeBase : BitVec 32) (codeLen : Nat) : List (BitVec 32) :=
  let numLines := (codeLen + 31) / 32
  (List.range numLines).map fun k => lineAlign32 (codeBase + BitVec.ofNat 32 (32 * k))

/-- Find the first line base address matching 7-bit cache set index `set`. -/
def findLineBySet (lines : List (BitVec 32)) (set : BitVec 7) : Option (BitVec 32) :=
  lines.find? fun base => base.extractLsb' 5 7 == set

/-- Pre-populate way 0 of all 16 CPU cache SRAMs (`ICache` with `code` at `codeBase`, `DCache`
with `dataMem` lines at `dataAddrs`, ways 1..3 invalid/zero). -/
def mkPreloadedCacheRams16 (codeBase : BitVec 32) (code : ByteArray)
    (dataMem : PhysMem) (dataAddrs : List (BitVec 32)) : CacheRams16 :=
  let codeMem := mkCodeMem codeBase code
  let cLines := codeLineAddrs codeBase code.size
  let dLines := dataAddrs.map lineAlign32
  let icTags0 : SyncRamState 7 22 :=
    { mem := fun set =>
        match findLineBySet cLines set with
        | some base => (base.extractLsb' 12 20) ++ 0#1 ++ 1#1
        | none => 0#22
    , rdReg := 0#22 }
  let icBanks0 : SyncRamState 9 64 :=
    { mem := fun addr9 =>
        let set := addr9.extractLsb' 2 7
        let beat := addr9.extractLsb' 0 2
        match findLineBySet cLines set with
        | some base => readWord64 codeMem (base + BitVec.ofNat 32 (8 * beat.toNat))
        | none => 0#64
    , rdReg := 0#64 }
  let dcTags0 : SyncRamState 7 22 :=
    { mem := fun set =>
        match findLineBySet dLines set with
        | some base => (base.extractLsb' 12 20) ++ 0#1 ++ 1#1
        | none => 0#22
    , rdReg := 0#22 }
  let dcData0 : SyncRamState 10 32 :=
    { mem := fun addr10 =>
        let set := addr10.extractLsb' 3 7
        let word := addr10.extractLsb' 0 3
        match findLineBySet dLines set with
        | some base => dataMem.readWord32 (base + BitVec.ofNat 32 (4 * word.toNat))
        | none => 0#32
    , rdReg := 0#32 }
  { icacheBanks := fun w =>
      if w.val == 0 then icBanks0 else { mem := fun _ => 0#64, rdReg := 0#64 }
  , icacheTags  := fun w =>
      if w.val == 0 then icTags0  else { mem := fun _ => 0#22, rdReg := 0#22 }
  , dcacheTags  := fun w =>
      if w.val == 0 then dcTags0  else { mem := fun _ => 0#22, rdReg := 0#22 }
  , dcacheData  := fun w =>
      if w.val == 0 then dcData0  else { mem := fun _ => 0#32, rdReg := 0#32 } }

/-- Pre-populate all 18 whole-chip SRAMs (`CacheRams16` + zeroed `2 × 1024×32` mailbox SRAMs). -/
def mkPreloadedChipRams18 (codeBase : BitVec 32) (code : ByteArray)
    (dataMem : PhysMem) (dataAddrs : List (BitVec 32)) : ChipRams18 :=
  { cache := mkPreloadedCacheRams16 codeBase code dataMem dataAddrs
  , mbox  := fun _ => { mem := fun _ => 0#32, rdReg := 0#32 } }

/-! ## 2. Universal Initial-State, Debug/JTAG Decoupling & O(1) SRAM/Bus Step Lemmas -/

theorem mkCodeMem_hasBytes (codeBase : BitVec 32) (code : ByteArray)
    (hSz : code.size < 2 ^ 32) :
    PhysMemHasBytes (mkCodeMem codeBase code) codeBase code := by
  intro i hi
  unfold mkCodeMem
  have hSub : (codeBase + BitVec.ofNat 32 i - codeBase).toNat = i := by
    have h1 : codeBase + BitVec.ofNat 32 i - codeBase = BitVec.ofNat 32 i := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcb := codeBase.isLt
      omega
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hSz)]
  simp only [hSub, hi, ↓reduceDIte]

theorem mkCleanCoreState_debugAclkIdle (pc0 ra sp0 a0 a1 a2 : BitVec 32) :
    let _st := mkCleanCoreState pc0 ra sp0 a0 a1 a2
    DebugAclkIdle qget(_st.debugAclk) :=
  ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem bv1_zero_ne_one : (0#1 : BitVec 1) ≠ 1#1 := by decide

theorem mkCleanCoreState_coreInvConcrete (pc0 ra sp0 a0 a1 a2 : BitVec 32)
    (hPcAlign : pc0.extractLsb' 0 1 = 0#1)
    (codeBase : BitVec 32) (code : ByteArray) (dataMem : PhysMem) (dataAddrs : List (BitVec 32)) :
    coreInvConcrete.holds
      ((mkCleanCoreState pc0 ra sp0 a0 a1 a2).1,
       mkPreloadedCacheRams16 codeBase code dataMem dataAddrs) := by
  refine CoreInvBundle.holds_intro coreInvConcrete _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun _ => hPcAlign, fun ⟨h, _⟩ => bv1_zero_ne_one h⟩
  · exact ⟨fun h => absurd h bv1_zero_ne_one, fun h => absurd h bv1_zero_ne_one,
           fun h => absurd h bv1_zero_ne_one, fun h => absurd h bv1_zero_ne_one,
           fun h => absurd h bv1_zero_ne_one, fun h => absurd h bv1_zero_ne_one⟩
  · exact ⟨fun _ => rfl, fun h => absurd h bv1_zero_ne_one⟩
  · change (0#6 : BitVec 6).toNat ≤ 33; decide
  · intro h; exact absurd h bv1_zero_ne_one
  · refine ⟨?_, ?_, fun h => absurd h bv1_zero_ne_one, Or.inl rfl⟩
    · change Specs.CoreStageSpecs.privBitsIsArch 3#2
      simp [Specs.CoreStageSpecs.privBitsIsArch, PrivMode.ofQ, PrivMode.isArch]
    · change Specs.CoreStageSpecs.privBitsIsArch 3#2
      simp [Specs.CoreStageSpecs.privBitsIsArch, PrivMode.ofQ, PrivMode.isArch]
  · refine ⟨?_, fun h => absurd rfl h⟩
    change (0#3 : BitVec 3).ule 4#3 = true; decide
  · refine ⟨fun h => absurd h bv1_zero_ne_one, fun _ => ⟨rfl, rfl⟩, Or.inl rfl,
            fun _ => ⟨rfl, rfl⟩, fun h => absurd h bv1_zero_ne_one, ?_, ?_⟩
    · intro set _ _ tag w1 w2 hv1 _ hv2 _
      have hw1 : w1.val = 0 := by
        rcases w1 with ⟨w1v, h1lt⟩
        match w1v, h1lt with
        | 0, _ => rfl
        | 1, _ | 2, _ | 3, _ => exact absurd hv1 bv1_zero_ne_one
      have hw2 : w2.val = 0 := by
        rcases w2 with ⟨w2v, h2lt⟩
        match w2v, h2lt with
        | 0, _ => rfl
        | 1, _ | 2, _ | 3, _ => exact absurd hv2 bv1_zero_ne_one
      exact Fin.ext (hw1.trans hw2.symm)
    · intro set _ tag w1 w2 hv1 _ hv2 _
      have hw1 : w1.val = 0 := by
        rcases w1 with ⟨w1v, h1lt⟩
        match w1v, h1lt with
        | 0, _ => rfl
        | 1, _ | 2, _ | 3, _ => exact absurd hv1 bv1_zero_ne_one
      have hw2 : w2.val = 0 := by
        rcases w2 with ⟨w2v, h2lt⟩
        match w2v, h2lt with
        | 0, _ => rfl
        | 1, _ | 2, _ | 3, _ => exact absurd hv2 bv1_zero_ne_one
      exact Fin.ext (hw1.trans hw2.symm)
  · refine ⟨⟨fun h => absurd h bv1_zero_ne_one, Or.inl rfl, ?_⟩,
            ⟨rfl, fun h => absurd h bv1_zero_ne_one, fun h => absurd h bv1_zero_ne_one⟩⟩
    change (0#3 : BitVec 3).toNat ≤ 7; decide
  · intro h; exact absurd h bv1_zero_ne_one

theorem mkCleanCoreState_absPc (pc0 ra sp0 a0 a1 a2 : BitVec 32) :
    absPc (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 = pc0 := by
  have h03 : (0#4 : BitVec 4).getLsbD 3 = false := by decide
  have h02 : (0#4 : BitVec 4).getLsbD 2 = false := by decide
  have h01 : (0#4 : BitVec 4).getLsbD 1 = false := by decide
  exact absPcFromPipe_decode _ rfl rfl h03 rfl h02 rfl h01

theorem mkCleanCoreState_regs (pc0 ra sp0 a0 a1 a2 : BitVec 32) :
    absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 regZero = 0#32 ∧
    absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 regRa = ra ∧
    absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 regSp = sp0 ∧
    absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 regA0 = a0 ∧
    absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 regA1 = a1 ∧
    absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 regA2 = a2 ∧
    ∀ r ∈ calleeSavedRegs, absReg (mkCleanCoreState pc0 ra sp0 a0 a1 a2).1 r = 0#32 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [calleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cleanChipInBase_bao1xCleanPins : Bao1xCleanPins cleanChipInBase := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w => ?_⟩,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases w with ⟨wv, hlt⟩
  match wv, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Stronger quiescent debug invariant ensuring `debugAclkMooreOut` equals default every cycle. -/
def DebugAclkQuiescentZero (st : Debug.DebugAclkState.interp) : Prop :=
  DebugAclkIdle st ∧
  qget(st.plugin.breakpoints) = (QType.array HwBreakpoint 4).default ∧
  qget(st.plugin.busCmdFireReg) = 0#1 ∧
  qget(st.sysDbg) = Debug.SystemDebuggerState.default ∧
  qget(st.jtagAclk) = Debug.JtagBridgeAclkState.default ∧
  qget(st.inject) = Debug.DebugInjectState.default

theorem debugAclkQuiescentZero_default :
    DebugAclkQuiescentZero Debug.DebugAclkState.default :=
  ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
   rfl, rfl, rfl, rfl, rfl⟩

theorem debugAclkMooreOut_of_quiescentZero (st : Debug.DebugAclkState.interp)
    (hQ : DebugAclkQuiescentZero st) :
    combEval Debug.debugAclkMooreOut st = Debug.DebugAclkMooreOut.default := by
  rcases st with ⟨⟨bps, busD, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩,
                  sysDbg, jtagAclk, inj, ⟨⟩⟩
  rcases hQ with ⟨⟨⟨_, hdU, hdEb, hgm, hhIt, _, hrItN, hsIt⟩, _, _, _⟩, hBps, _, hSys, hJtag, hInj⟩
  dsimp only [QPath.get, QType.structGetAt] at hdU hdEb hgm hhIt hrItN hsIt hBps hSys hJtag hInj
  rw [hdU, hdEb, hgm, hhIt, hrItN, hsIt, hBps, hSys, hJtag, hInj]
  have hBus : (combEval Debug.debugAclkMooreOut
    (((HwBreakpoint.array 4).default, busD, 0#1, 0#1, 0#1, 0#1, hBrk, pB, rIt, 0#1, 0#1, cF, rLo,
      ()),
      Debug.SystemDebuggerState.default, Debug.JtagBridgeAclkState.default,
      Debug.DebugInjectState.default, ())).2.2.2.1 = Debug.DebugAclkMooreOut.default.2.2.2.1 := by
    change (BitVec.extractLsb' 2 6 0#67, BitVec.extractLsb' 32 32 0#67,
            BitVec.extractLsb' 64 1 0#67, 0#1 &&& BitVec.ofBool (0#8 == 0#8), ()) =
      (0#6, 0#32, 0#1, 0#1, ())
    decide
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext hBus (Prod.ext rfl (Prod.ext rfl rfl)))))

private theorem stepSystemDebugger_zero (cmdRdy : BitVec 1) :
    (Debug.stepSystemDebuggerBody (var := QType.interp) (fn := QType.interpFn)
      (.const 0#1) (.const (0#1, (0#1, 0#1, ()), ())) (.const cmdRdy)
      (.const Debug.SystemDebuggerState.default)).interp =
    Debug.SystemDebuggerState.default := by
  rcases QType.bool_cases cmdRdy with rfl | rfl <;> kernel_rfl

private theorem dbgWriteOf_default_eq :
    (Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn)
      (.const (Debug.dbgPacketOf (var := QType.interp) (fn := QType.interpFn)
        (.const Debug.SystemDebuggerState.default)).interp)).interp =
    (0#1, 0#1, 0#1, 0#2, 0#32, 0#1, 0#1, 0#1, ()) := by
  kernel_rfl

private theorem stepHwBp_zero_all :
    (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
      (.const 3#2) (.const 0#1) (.const 0#1) (.const 0#2) (.const 0#32)
      (.const (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
        (.const 2#2) (.const 0#1) (.const 0#1) (.const 0#2) (.const 0#32)
        (.const (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
          (.const 1#2) (.const 0#1) (.const 0#1) (.const 0#2) (.const 0#32)
          (.const (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
            (.const 0#2) (.const 0#1) (.const 0#1) (.const 0#2) (.const 0#32)
            (.const (QType.array HwBreakpoint 4).default)).interp)).interp)).interp)).interp =
    (QType.array HwBreakpoint 4).default := by
  kernel_rfl

theorem stepDebugAclk_preserves_quiescentZero
    (st : Debug.DebugAclkState.interp)
    (srcDat : Debug.JtagCmdPayload.interp)
    (core : Debug.DebugCoreTapIn.interp)
    (decStuck decFiring : BitVec 1)
    (hQ : DebugAclkQuiescentZero st)
    (hEb : qget(core.pipe.execEbreak) = 0#1) :
    DebugAclkQuiescentZero
      (combEval Debug.stepDebugAclk
        (st, (0#1, 0#1, (0#1, srcDat, ()), core, decStuck, decFiring, ()))).1 := by
  rcases st with ⟨⟨bps, busD, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩,
                  sysDbg, jtagAclk, inj, ⟨⟩⟩
  have hIdle := hQ.1
  rcases hQ with ⟨⟨⟨_, hdU, hdEb, hgm, hhIt, hrIt, hrItN, hsIt⟩, _, _, _⟩,
                  hBps, hCfr, hSys, hJtag, hInj⟩
  dsimp only [QPath.get, QType.structGetAt] at hBps hCfr hSys hJtag hInj
  have hFcc : ((0#1, 0#1, (0#1, srcDat, ()), core, decStuck, decFiring, ()) :
      Debug.DebugAclkIn.interp).2.2.1.1 =
      (((bps, busD, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ()),
        sysDbg, jtagAclk, inj, ()) : Debug.DebugAclkState.interp).2.2.1.1.1 := by
    change 0#1 = jtagAclk.1.1
    rw [hJtag]; rfl
  have hIdle' := (stepDebugAclk_preserves_debugIdle _
    (0#1, 0#1, (0#1, srcDat, ()), core, decStuck, decFiring, ())
    hIdle hFcc hEb).1
  clear hIdle hFcc
  subst hdU hdEb hgm hhIt hrIt hrItN hsIt hBps hCfr hSys hJtag hInj
  refine ⟨hIdle', ?_, ?_, ?_, ?_, ?_⟩
  · have hProj :
        qget((combEval Debug.stepDebugAclk
          ((((HwBreakpoint.array 4).default, busD, 0#1, 0#1, 0#1, 0#1, hBrk, pB, 0#1, 0#1, 0#1,
            0#1, rLo, ()),
            Debug.SystemDebuggerState.default, Debug.JtagBridgeAclkState.default,
            Debug.DebugInjectState.default, ()),
           (0#1, 0#1, (0#1, srcDat, ()), core, decStuck, decFiring, ()))).1 .plugin.breakpoints) =
        (let wr := (Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn)
          (.const (Debug.dbgPacketOf (var := QType.interp) (fn := QType.interpFn)
            (.const Debug.SystemDebuggerState.default)).interp)).interp
         (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
           (.const 3#2) (.const 0#1) (.const wr.2.2.1) (.const wr.2.2.2.1) (.const wr.2.2.2.2.1)
           (.const (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
             (.const 2#2) (.const 0#1) (.const wr.2.2.1) (.const wr.2.2.2.1) (.const wr.2.2.2.2.1)
             (.const (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
               (.const 1#2) (.const 0#1) (.const wr.2.2.1) (.const wr.2.2.2.1) (.const wr.2.2.2.2.1)
               (.const (Debug.stepHwBp (var := QType.interp) (fn := QType.interpFn)
                 (.const 0#2) (.const 0#1) (.const wr.2.2.1) (.const wr.2.2.2.1)
                 (.const wr.2.2.2.2.1)
                 (.const (QType.array HwBreakpoint 4).default)).interp)).interp)).interp)).interp)
        := by
      kernel_rfl
    rw [hProj]; dsimp only; rw [dbgWriteOf_default_eq]; exact stepHwBp_zero_all
  · change BitVec.ofBool (0#1 == 0#1) &&& ((0#1 &&& BitVec.ofBool (0#8 == 0#8)) &&& _) = 0#1
    simp
  · have hSysEq :
        qget((combEval Debug.stepDebugAclk
          ((((HwBreakpoint.array 4).default, busD, 0#1, 0#1, 0#1, 0#1, hBrk, pB, 0#1, 0#1, 0#1,
            0#1, rLo, ()),
            Debug.SystemDebuggerState.default, Debug.JtagBridgeAclkState.default,
            Debug.DebugInjectState.default, ()),
           (0#1, 0#1, (0#1, srcDat, ()), core, decStuck, decFiring, ()))).1 .sysDbg) =
        (Debug.stepSystemDebuggerBody (var := QType.interp) (fn := QType.interpFn)
          (.const 0#1) (.const (0#1, (0#1, 0#1, ()), ()))
          (.const (BitVec.ofBool ((((0#1 &&& BitVec.ofBool (0#8 == 0#8)) &&&
            BitVec.extractLsb' 64 1 0#67) &&&
            BitVec.ofBool (BitVec.extractLsb' 2 6 0#67 == 1#6)) == 0#1) |||
            BitVec.ofBool (0#3 == 4#3)))
          (.const Debug.SystemDebuggerState.default)).interp := by
      kernel_rfl
    rw [hSysEq]; exact stepSystemDebugger_zero _
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (0#1, 0#1, 0#1,
        BitVec.ofBool (BitVec.ofBool (0#1 == 0#1) == 0#1) &&& BitVec.ofBool (0#1 == 0#1),
        (if BitVec.ofBool (BitVec.ofBool (0#1 == 0#1) == 0#1) != 0#1 then srcDat
         else (0#1, 0#1, ())), ()) =
        (0#1, 0#1, 0#1, 0#1, (0#1, 0#1, ()), ())
      simp; rfl
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
      · change 0#1 ||| (0#1 &&& BitVec.ofBool (0#1 == 0#1)) = 0#1; simp
      · change (if (0#1 : BitVec 1) != 0#1 then 0#1 else 0#1) = 0#1; simp
      · change (if (0#1 : BitVec 1) != 0#1 then
          (BitVec.extractLsb' 5 27 busD ++
            (if rLo != 0#1 then BitVec.extractLsb' 0 5 busD
             else (0#1 ++ (hBrk ++ (pB ++ (0#1 ++ 0#1))))))
          else 0#32) = 0#32
        simp
  · refine Prod.ext hIdle'.2.2.2.1 (Prod.ext hIdle'.2.2.2.2 ?_)
    refine Prod.ext ?_ rfl
    change BitVec.extractLsb' 32 32 0#67 = 0#32; decide

/-- Quiescent JTAG TCK domain invariant under `tms = 0, tdi = 0`. -/
def JtagTckQuiescent (tp : Debug.JtagTckPosState.interp) (tn : Debug.JtagTckNegState.interp) :
    Prop :=
  (tp = Debug.JtagTckPosState.default ∨
   tp = ((1#4, 1#4, 0#4, 0#1, 0#32, 0#34, 0#1, 0#1, ()), (0#1, (0#1, 0#1, ()), ()), ())) ∧
  tn = Debug.JtagTckNegState.default

theorem jtagTckQuiescent_default :
    JtagTckQuiescent Debug.JtagTckPosState.default Debug.JtagTckNegState.default :=
  ⟨Or.inl rfl, rfl⟩

theorem jtagTckQuiescent_step
    (tp : Debug.JtagTckPosState.interp) (tn : Debug.JtagTckNegState.interp)
    (hJ : JtagTckQuiescent tp tn) :
    qget(tp.flowCcSrc.target) = 0#1 ∧
    qget(tn.tdoReg) = 0#1 ∧
    JtagTckQuiescent
      (combEval Debug.stepJtagTckPos
        (tp, (Debug.JtagDataPinsIn.default, Debug.JtagRspChan.default, ())))
      (combEval Debug.stepJtagTckNeg (tn, (qget(tp.tap), ()))) := by
  rcases hJ with ⟨hTp, rfl⟩
  rcases hTp with rfl | rfl
  · exact ⟨rfl, rfl, Or.inr (by kernel_rfl), by kernel_rfl⟩
  · exact ⟨rfl, rfl, Or.inr (by kernel_rfl), by kernel_rfl⟩

/-- Zero-cost single-cycle lift from `stepCpuAclk` to full `4,625`-FF 3-clock-domain
`Core.qVexRiscvCore.stepFn` under quiescent debug & JTAG domains. -/
theorem qVexRiscvCore_step_of_cpuStep
    (st : VexCoreState.interp) (inp : VexCoreIn.interp)
    (cpuNext : CpuAclkState.interp) (coreOut : VexCoreOut.interp)
    (dbgTap : Debug.DebugCoreTapIn.interp) (decStuck decFire : BitVec 1)
    (hQ : DebugAclkQuiescentZero qget(st.debugAclk))
    (hJ : JtagTckQuiescent qget(st.jtagTckPos) qget(st.jtagTckNeg))
    (hTicks : qget(inp.ticks) = (1#1, 1#1, 1#1, ()))
    (hRst : qget(inp.rst) = 0#1)
    (hDbgRst : qget(inp.debugReset) = 0#1)
    (hJtag : qget(inp.jtag) = Debug.JtagDataPinsIn.default)
    (hCpu : combEval stepCpuAclk
      (qget(st.cpuAclk),
        (0#1, qget(inp.externalResetVector), qget(inp.extIrq), qget(inp.ibusRsp),
         qget(inp.dbusAxi), qget(inp.sramRd), Debug.DebugAclkMooreOut.default, 0#1, ())) =
      (cpuNext, coreOut, dbgTap, decStuck, decFire, ()))
    (hEb : qget(dbgTap.pipe.execEbreak) = 0#1) :
    let res := qVexRiscvCore.stepFn st inp
    qget(res.1 .cpuAclk) = cpuNext ∧
    res.2 = coreOut ∧
    DebugAclkQuiescentZero qget(res.1 .debugAclk) ∧
    JtagTckQuiescent qget(res.1 .jtagTckPos) qget(res.1 .jtagTckNeg) := by
  rcases st with ⟨cpuSt, dbgSt, ⟨tap, ⟨tgt, dat, ⟨⟩⟩, ⟨⟩⟩, ⟨tdoReg, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨ticks, rst, dbgRst, rstVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hQ hJ hTicks hRst hDbgRst hJtag hCpu
  subst hTicks hRst hDbgRst hJtag
  have hMoore := debugAclkMooreOut_of_quiescentZero dbgSt hQ
  obtain ⟨hTgt0, hTdo0, hJ'⟩ := jtagTckQuiescent_step (tap, (tgt, dat, ()), ()) (tdoReg, ()) hJ
  dsimp only [QPath.get, QType.structGetAt] at hTgt0 hTdo0 hJ'
  subst hTgt0 hTdo0
  have hStep := qVexRiscvCore_stepFn_eq (cpuSt, dbgSt, (tap, (0#1, dat, ()), ()), (0#1, ()), ())
    ((1#1, 1#1, 1#1, ()), 0#1, 0#1, rstVec, extIrq, Debug.JtagDataPinsIn.default,
     ibusRsp, dbusAxi, sramRd, ())
  dsimp only at hStep
  have hRsp : Debug.DebugAclkMooreOut.default.2.2.2.2.2.1 = Debug.JtagRspChan.default := rfl
  have h1ne0 : ((1#1 : BitVec 1) != 0#1) = true := by decide
  rw [hMoore, hCpu, hRsp] at hStep
  simp only [h1ne0, ↓reduceIte] at hStep
  dsimp only [QPath.get, QType.structGetAt]
  rw [hStep]
  exact ⟨rfl, rfl,
    stepDebugAclk_preserves_quiescentZero dbgSt dat dbgTap decStuck decFire hQ hEb, hJ'⟩

/-- Flat O(1) behavioral `CacheRams16` trace snapshot (way 0 active, ways 1..3 zero). -/
def mkTraceRams (base : CacheRams16) (dcMem0 : BitVec 10 → BitVec 32)
    (icBankRd0 : BitVec 64) (icTagRd0 dcTagRd0 : BitVec 22) (dcDataRd0 : BitVec 32) :
    CacheRams16 :=
  { icacheBanks := fun w =>
      if w.val == 0 then { mem := (base.icacheBanks ⟨0, by decide⟩).mem, rdReg := icBankRd0 }
      else { mem := fun _ => 0#64, rdReg := 0#64 }
  , icacheTags := fun w =>
      if w.val == 0 then { mem := (base.icacheTags ⟨0, by decide⟩).mem, rdReg := icTagRd0 }
      else { mem := fun _ => 0#22, rdReg := 0#22 }
  , dcacheTags := fun w =>
      if w.val == 0 then { mem := (base.dcacheTags ⟨0, by decide⟩).mem, rdReg := dcTagRd0 }
      else { mem := fun _ => 0#22, rdReg := 0#22 }
  , dcacheData := fun w =>
      if w.val == 0 then { mem := dcMem0, rdReg := dcDataRd0 }
      else { mem := fun _ => 0#32, rdReg := 0#32 } }

theorem mkTraceRams_eq_preloaded (codeBase : BitVec 32) (code : ByteArray)
    (dataMem : PhysMem) (dataAddrs : List (BitVec 32)) :
    let base := mkPreloadedCacheRams16 codeBase code dataMem dataAddrs
    mkTraceRams base (base.dcacheData ⟨0, by decide⟩).mem 0#64 0#22 0#22 0#32 = base := by
  dsimp only [mkTraceRams, mkPreloadedCacheRams16]
  congr 1 <;> funext w <;> rcases w with ⟨wv, hlt⟩ <;> match wv, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem syncRamStep_noWr {a d m : Nat} {expand : BitVec m → BitVec d}
    {cmd : (Ram1w1rsCmd a d m).interp} {s s' : SyncRamState a d}
    (hWr : ramWrEn (ramCmdWr cmd) = 0#1)
    (hMem : s'.mem = s.mem)
    (hRd : s'.rdReg =
      if ramRdEn (ramCmdRd cmd) = 1#1 then s.mem (ramRdAddr (ramCmdRd cmd)) else s.rdReg) :
    SyncRamStep expand cmd s s' := by
  refine ⟨fun addr => ?_, ?_, ?_⟩
  · rw [hMem, hWr]; simp
  · intro h0; rw [hRd, h0]; simp
  · intro h1 _; rw [hRd, h1]; simp

theorem syncRamStep_fullWr32
    {cmd : (Ram1w1rsCmd 10 32 4).interp} {s s' : SyncRamState 10 32}
    (hWr : ramWrEn (ramCmdWr cmd) = 1#1)
    (hMask : ramWrMask (ramCmdWr cmd) = 0xf#4)
    (hMem : s'.mem =
      fun addr => if addr == ramWrAddr (ramCmdWr cmd) then ramWrData (ramCmdWr cmd) else s.mem addr)
    (hRd : s'.rdReg =
      if ramRdEn (ramCmdRd cmd) = 1#1 then s.mem (ramRdAddr (ramCmdRd cmd)) else s.rdReg) :
    SyncRamStep expandByteMask4 cmd s s' := by
  refine ⟨fun addr => ?_, ?_, ?_⟩
  · rw [hMem, hWr, hMask, expandByteMask4_all_ones]
    by_cases hEq : addr = ramWrAddr (ramCmdWr cmd)
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, and_self, BitVec.not_not,
        BitVec.and_zero, BitVec.or_zero]
      rw [show (~~~0#32 : BitVec 32) = BitVec.allOnes 32 by rfl, BitVec.and_allOnes]
    · simp [hEq, beq_false_of_ne hEq]
  · intro h0; rw [hRd, h0]; simp
  · intro h1 _; rw [hRd, h1]; simp

def checkNoWrWay4 {a d m : Nat} (cmds : Fin 4 → (Ram1w1rsCmd a d m).interp) : Bool :=
  (ramWrEn (ramCmdWr (cmds ⟨0, by decide⟩)) == 0#1) &&
  (ramWrEn (ramCmdWr (cmds ⟨1, by decide⟩)) == 0#1) &&
  (ramWrEn (ramCmdWr (cmds ⟨2, by decide⟩)) == 0#1) &&
  (ramWrEn (ramCmdWr (cmds ⟨3, by decide⟩)) == 0#1)

theorem checkNoWrWay4_spec {a d m : Nat} {cmds : Fin 4 → (Ram1w1rsCmd a d m).interp}
    (h : checkNoWrWay4 cmds = true) (w : Fin 4) :
    ramWrEn (ramCmdWr (cmds w)) = 0#1 := by
  unfold checkNoWrWay4 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  rcases w with ⟨wv, hw⟩
  match wv, hw with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

def checkNoWrRams (base : CacheRams16) (dcMem0 : BitVec 10 → BitVec 32)
    (icB0 : BitVec 64) (icT0 dcT0 : BitVec 22) (dcD0 : BitVec 32)
    (icB0' : BitVec 64) (icT0' dcT0' : BitVec 22) (dcD0' : BitVec 32)
    (out : VexCoreOut.interp) : Bool :=
  let cmds := projCmdsFromCoreOut out
  let cIcB0 := cmds.icacheBanks ⟨0, by decide⟩
  let cIcT0 := cmds.icacheTags ⟨0, by decide⟩
  let cDcT0 := cmds.dcacheTags ⟨0, by decide⟩
  let cDcD0 := cmds.dcacheData ⟨0, by decide⟩
  checkNoWrWay4 cmds.icacheBanks &&
  checkNoWrWay4 cmds.icacheTags &&
  checkNoWrWay4 cmds.dcacheTags &&
  checkNoWrWay4 cmds.dcacheData &&
  (icB0' == (if ramRdEn (ramCmdRd cIcB0) == 1#1 then
    (base.icacheBanks ⟨0, by decide⟩).mem (ramRdAddr (ramCmdRd cIcB0)) else icB0)) &&
  (icT0' == (if ramRdEn (ramCmdRd cIcT0) == 1#1 then
    (base.icacheTags ⟨0, by decide⟩).mem (ramRdAddr (ramCmdRd cIcT0)) else icT0)) &&
  (dcT0' == (if ramRdEn (ramCmdRd cDcT0) == 1#1 then
    (base.dcacheTags ⟨0, by decide⟩).mem (ramRdAddr (ramCmdRd cDcT0)) else dcT0)) &&
  (dcD0' == (if ramRdEn (ramCmdRd cDcD0) == 1#1 then
    dcMem0 (ramRdAddr (ramCmdRd cDcD0)) else dcD0))

theorem traceRams_step_noWr
    (base : CacheRams16) (dcMem0 : BitVec 10 → BitVec 32)
    (icB0 : BitVec 64) (icT0 dcT0 : BitVec 22) (dcD0 : BitVec 32)
    (icB0' : BitVec 64) (icT0' dcT0' : BitVec 22) (dcD0' : BitVec 32)
    (out : VexCoreOut.interp)
    (hChk : checkNoWrRams base dcMem0 icB0 icT0 dcT0 dcD0 icB0' icT0' dcT0' dcD0' out = true) :
    CacheRams16Step (projCmdsFromCoreOut out)
      (mkTraceRams base dcMem0 icB0 icT0 dcT0 dcD0)
      (mkTraceRams base dcMem0 icB0' icT0' dcT0' dcD0') := by
  unfold checkNoWrRams at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hB, hIT⟩, hDT⟩, hD⟩, hRB⟩, hRIT⟩, hRDT⟩, hRD⟩
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · have hw := checkNoWrWay4_spec hB w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRB
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)
  · have hw := checkNoWrWay4_spec hIT w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRIT
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)
  · have hw := checkNoWrWay4_spec hDT w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRDT
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)
  · have hw := checkNoWrWay4_spec hD w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRD
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)

def updWordMem10 (wAddr : BitVec 10) (wData : BitVec 32) (m : BitVec 10 → BitVec 32) :
    BitVec 10 → BitVec 32 :=
  fun addr => if addr == wAddr then wData else m addr

def checkDcWr0Rams (base : CacheRams16) (dcMem0 : BitVec 10 → BitVec 32)
    (icB0 : BitVec 64) (icT0 dcT0 : BitVec 22) (dcD0 : BitVec 32)
    (wAddr : BitVec 10) (wData : BitVec 32)
    (icB0' : BitVec 64) (icT0' dcT0' : BitVec 22) (dcD0' : BitVec 32)
    (out : VexCoreOut.interp) : Bool :=
  let cmds := projCmdsFromCoreOut out
  let cIcB0 := cmds.icacheBanks ⟨0, by decide⟩
  let cIcT0 := cmds.icacheTags ⟨0, by decide⟩
  let cDcT0 := cmds.dcacheTags ⟨0, by decide⟩
  let cDcD0 := cmds.dcacheData ⟨0, by decide⟩
  checkNoWrWay4 cmds.icacheBanks &&
  checkNoWrWay4 cmds.icacheTags &&
  checkNoWrWay4 cmds.dcacheTags &&
  (ramWrEn (ramCmdWr cDcD0) == 1#1) &&
  (ramWrMask (ramCmdWr cDcD0) == 0xf#4) &&
  (ramWrAddr (ramCmdWr cDcD0) == wAddr) &&
  (ramWrData (ramCmdWr cDcD0) == wData) &&
  (ramWrEn (ramCmdWr (cmds.dcacheData ⟨1, by decide⟩)) == 0#1) &&
  (ramWrEn (ramCmdWr (cmds.dcacheData ⟨2, by decide⟩)) == 0#1) &&
  (ramWrEn (ramCmdWr (cmds.dcacheData ⟨3, by decide⟩)) == 0#1) &&
  (icB0' == (if ramRdEn (ramCmdRd cIcB0) == 1#1 then
    (base.icacheBanks ⟨0, by decide⟩).mem (ramRdAddr (ramCmdRd cIcB0)) else icB0)) &&
  (icT0' == (if ramRdEn (ramCmdRd cIcT0) == 1#1 then
    (base.icacheTags ⟨0, by decide⟩).mem (ramRdAddr (ramCmdRd cIcT0)) else icT0)) &&
  (dcT0' == (if ramRdEn (ramCmdRd cDcT0) == 1#1 then
    (base.dcacheTags ⟨0, by decide⟩).mem (ramRdAddr (ramCmdRd cDcT0)) else dcT0)) &&
  (dcD0' == (if ramRdEn (ramCmdRd cDcD0) == 1#1 then
    dcMem0 (ramRdAddr (ramCmdRd cDcD0)) else dcD0))

theorem traceRams_step_dcWr0
    (base : CacheRams16) (dcMem0 : BitVec 10 → BitVec 32)
    (icB0 : BitVec 64) (icT0 dcT0 : BitVec 22) (dcD0 : BitVec 32)
    (wAddr : BitVec 10) (wData : BitVec 32)
    (icB0' : BitVec 64) (icT0' dcT0' : BitVec 22) (dcD0' : BitVec 32)
    (out : VexCoreOut.interp)
    (hChk : checkDcWr0Rams base dcMem0 icB0 icT0 dcT0 dcD0 wAddr wData
      icB0' icT0' dcT0' dcD0' out = true) :
    CacheRams16Step (projCmdsFromCoreOut out)
      (mkTraceRams base dcMem0 icB0 icT0 dcT0 dcD0)
      (mkTraceRams base (updWordMem10 wAddr wData dcMem0) icB0' icT0' dcT0' dcD0') := by
  unfold checkDcWr0Rams at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hIT⟩, hDT⟩, hD0⟩, hD0m⟩, hD0a⟩, hD0d⟩, hD1⟩, hD2⟩, hD3⟩, hRB⟩, hRIT⟩,
      hRDT⟩, hRD⟩
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · have hw := checkNoWrWay4_spec hB w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRB
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)
  · have hw := checkNoWrWay4_spec hIT w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRIT
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)
  · have hw := checkNoWrWay4_spec hDT w
    rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ => exact syncRamStep_noWr hw rfl hRDT
    | 1, _ | 2, _ | 3, _ => exact syncRamStep_noWr hw rfl (by split <;> rfl)
  · rcases w with ⟨wv, hlt⟩; match wv, hlt with
    | 0, _ =>
      refine syncRamStep_fullWr32 hD0 hD0m ?_ hRD
      funext addr
      change (if addr == wAddr then wData else dcMem0 addr) =
        if addr == ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩))
        then ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩))
        else dcMem0 addr
      rw [hD0a, hD0d]
    | 1, _ => exact syncRamStep_noWr hD1 rfl (by split <;> rfl)
    | 2, _ => exact syncRamStep_noWr hD2 rfl (by split <;> rfl)
    | 3, _ => exact syncRamStep_noWr hD3 rfl (by split <;> rfl)

def mkTraceBusEnv (codeMem extMem : PhysMem) (bValid : BitVec 1) : Bao1xBusEnvState :=
  { codeMem := codeMem, extMem := extMem, bValid := bValid }

def checkBusNoWr (out : VexCoreOut.interp) : Bool :=
  let b := busCmdOfCoreOut out
  (b.ibusCmdValid == 0#1) && (b.awValid == 0#1) && (b.wValid == 0#1) &&
  (b.arValid == 0#1) && (b.bReady == 1#1)

theorem traceBusEnv_step_noWr (codeMem extMem : PhysMem) (bv : BitVec 1)
    (out : VexCoreOut.interp) (hChk : checkBusNoWr out = true) :
    Bao1xBusEnvStep (busCmdOfCoreOut out)
      (mkTraceBusEnv codeMem extMem bv)
      (mkTraceBusEnv codeMem extMem 0#1) := by
  unfold checkBusNoWr at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨hIb, hAw⟩, hW⟩, hAr⟩, hBr⟩
  unfold Bao1xBusEnvStep Bao1xBusEnvState.step mkTraceBusEnv
  simp [hIb, hAw, hW, hAr, hBr]

def checkBusWr (addr data : BitVec 32) (out : VexCoreOut.interp) : Bool :=
  let b := busCmdOfCoreOut out
  (b.ibusCmdValid == 0#1) && (b.awValid == 1#1) && (b.wValid == 1#1) &&
  (b.arValid == 0#1) && (b.awAddr == addr) && (b.wData == data) &&
  (b.wStrb == 0xf#4) && (b.awId == 0#1)

theorem traceBusEnv_step_wr (codeMem extMem : PhysMem) (bv : BitVec 1)
    (addr data : BitVec 32) (out : VexCoreOut.interp)
    (hChk : checkBusWr addr data out = true) :
    Bao1xBusEnvStep (busCmdOfCoreOut out)
      (mkTraceBusEnv codeMem extMem bv)
      (mkTraceBusEnv codeMem (extMem.writeMasked32 (wordAlign32 addr) data 0xf#4) 1#1) := by
  unfold checkBusWr at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hIb, hAw⟩, hW⟩, hAr⟩, hAa⟩, hWd⟩, hWs⟩, hId⟩
  unfold Bao1xBusEnvStep Bao1xBusEnvState.step mkTraceBusEnv
  simp [hIb, hAw, hW, hAr, hAa, hWd, hWs, hId]

def writeAlignedWords32 (m : PhysMem) : List (BitVec 32 × BitVec 32) → PhysMem
  | [] => m
  | (a, d) :: rest => writeAlignedWords32 (m.writeMasked32 (wordAlign32 a) d 0xf#4) rest

/-! ## 3. Concrete `addMul32(6, 7, 0)` 41-Cycle Kernel-Checked Execution Witness -/

abbrev addMulBaseAddr : BitVec 32 := 0x6000_0000#32
abbrev addMulRa       : BitVec 32 := 0x6000_1000#32
abbrev addMulSp0      : BitVec 32 := 0x6000_2000#32
abbrev addMulArgA0    : BitVec 32 := 6#32
abbrev addMulArgA1    : BitVec 32 := 7#32
abbrev addMulArgA2    : BitVec 32 := 0#32
abbrev addMulCycles   : Nat       := 41

def addMulStackLines : List (BitVec 32) := [0x6000_1fe0#32]
def addMulCodeMem    : PhysMem := mkCodeMem addMulBaseAddr addMul32Bytes
def addMulCore0      : VexCoreState.interp :=
  mkCleanCoreState addMulBaseAddr addMulRa addMulSp0 addMulArgA0 addMulArgA1 addMulArgA2
def addMulRams0      : CacheRams16 :=
  mkPreloadedCacheRams16 addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines
def addMulBusEnv0    : Bao1xBusEnvState :=
  Bao1xBusEnvState.init addMulCodeMem addMulCodeMem

def addMulDcMem0_0 : BitVec 10 → BitVec 32 := (addMulRams0.dcacheData ⟨0, by decide⟩).mem
def addMulDcMem0_1 : BitVec 10 → BitVec 32 := updWordMem10 0x3fd#10 0x60001000#32 addMulDcMem0_0
def addMulDcMem0_2 : BitVec 10 → BitVec 32 := updWordMem10 0x3f8#10 0x00000006#32 addMulDcMem0_1
def addMulDcMem0_3 : BitVec 10 → BitVec 32 := updWordMem10 0x3f9#10 0x00000007#32 addMulDcMem0_2
def addMulDcMem0_4 : BitVec 10 → BitVec 32 := updWordMem10 0x3fa#10 0x00000000#32 addMulDcMem0_3
def addMulDcMem0_5 : BitVec 10 → BitVec 32 := updWordMem10 0x3fb#10 0x0000002a#32 addMulDcMem0_4
def addMulDcMem0_6 : BitVec 10 → BitVec 32 := updWordMem10 0x3fc#10 0x0000002a#32 addMulDcMem0_5

def addMulDcMemAt : Nat → (BitVec 10 → BitVec 32)
  | 0 => addMulDcMem0_0 | 1 => addMulDcMem0_1 | 2 => addMulDcMem0_2 | 3 => addMulDcMem0_3
  | 4 => addMulDcMem0_4 | 5 => addMulDcMem0_5 | _ => addMulDcMem0_6

def addMulExtMem_0 : PhysMem := addMulCodeMem
def addMulExtMem_1 : PhysMem :=
  addMulExtMem_0.writeMasked32 (wordAlign32 0x60001ff4#32) 0x60001000#32 0xf#4
def addMulExtMem_2 : PhysMem :=
  addMulExtMem_1.writeMasked32 (wordAlign32 0x60001fe0#32) 0x00000006#32 0xf#4
def addMulExtMem_3 : PhysMem :=
  addMulExtMem_2.writeMasked32 (wordAlign32 0x60001fe4#32) 0x00000007#32 0xf#4
def addMulExtMem_4 : PhysMem :=
  addMulExtMem_3.writeMasked32 (wordAlign32 0x60001fe8#32) 0x00000000#32 0xf#4
def addMulExtMem_5 : PhysMem :=
  addMulExtMem_4.writeMasked32 (wordAlign32 0x60001fec#32) 0x0000002a#32 0xf#4
def addMulExtMem_6 : PhysMem :=
  addMulExtMem_5.writeMasked32 (wordAlign32 0x60001ff0#32) 0x0000002a#32 0xf#4

def addMulExtMemAt : Nat → PhysMem
  | 0 => addMulExtMem_0 | 1 => addMulExtMem_1 | 2 => addMulExtMem_2 | 3 => addMulExtMem_3
  | 4 => addMulExtMem_4 | 5 => addMulExtMem_5 | _ => addMulExtMem_6

def addMulCpuTrace (t : Nat) : CpuAclkState.interp := CpuAclkState.unpack (addMulCpuPacked t)
def addMulAOutTrace (t : Nat) : VexCoreOut.interp := VexCoreOut.unpack (addMulOutPacked t)

def addMulDcIdx (t : Nat) : Nat :=
  if t < 9 then
    if t < 7 then 0 else if t < 8 then 1 else 2
  else
    if t < 10 then 3 else if t < 18 then 4 else if t < 30 then 5 else 6

def addMulIcB (t : Nat) : BitVec 64 :=
  if t < 21 then
    if t < 7 then
      if t < 1 then 0x0000000000000000#64 else if t < 3 then 0x00112a23fe010113#64
      else if t < 5 then 0x00b1222300a12023#64 else 0x0001228300c12423#64
    else
      if t < 9 then 0x026282b300412303#64 else if t < 15 then 0x00c1228300512623#64
      else if t < 17 then 0x006282b300812303#64 else if t < 20 then 0x0101250300512823#64
      else 0x00c1228300512623#64
  else
    if t < 32 then
      if t < 23 then 0x006282b300812303#64 else if t < 27 then 0x0101250300512823#64
      else if t < 29 then 0x0201011301412083#64 else 0x0000000000008067#64
    else
      if t < 33 then 0x0101250300512823#64 else if t < 35 then 0x0201011301412083#64
      else if t < 38 then 0x0000000000008067#64 else if t < 40 then 0x0000000000000000#64
      else 0x00112a23fe010113#64

def addMulIcT (t : Nat) : BitVec 22 :=
  if t < 1 then 0x000000#22 else 0x180001#22

def addMulDcT (t : Nat) : BitVec 22 :=
  if t < 5 then 0x000000#22 else 0x180005#22

def addMulDcRdA (t : Nat) : BitVec 32 :=
  if t < 23 then
    if t < 9 then 0x00000000#32 else if t < 10 then 0x00000006#32
    else if t < 16 then 0x00000007#32 else 0x00000000#32
  else
    if t < 24 then 0x0000002a#32 else if t < 30 then 0x00000000#32
    else if t < 35 then 0x60001000#32 else if t < 36 then 0x0000002a#32 else 0x60001000#32

def addMulEnvIdxBv (t : Nat) : Nat × BitVec 1 :=
  if t < 12 then
    if t < 8 then (0, 0#1) else if t < 9 then (1, 1#1) else if t < 10 then (2, 1#1)
    else if t < 11 then (3, 1#1) else (4, 1#1)
  else
    if t < 19 then (4, 0#1) else if t < 20 then (5, 1#1) else if t < 31 then (5, 0#1)
    else if t < 32 then (6, 1#1) else (6, 0#1)

def addMulRamTrace (t : Nat) : CacheRams16 :=
  mkTraceRams addMulRams0 (addMulDcMemAt (addMulDcIdx t))
    (addMulIcB t) (addMulIcT t) (addMulDcT t) (addMulDcRdA t)

def addMulEnvTrace (t : Nat) : Bao1xBusEnvState :=
  let p := addMulEnvIdxBv t
  mkTraceBusEnv addMulCodeMem (addMulExtMemAt p.1) p.2

def addMulBaseCpuIn : CpuAclkIn.interp :=
  (0#1, addMulBaseAddr, 0#32, IBusMemRspIn.default, DBusAxiRspIn.default,
   CacheSramRdIn.default, Debug.DebugAclkMooreOut.default, 0#1, ())

def addMulCpuInputs (t : Nat) : CpuAclkIn.interp :=
  feedCoreBusEnv (addMulEnvTrace t) addMulBaseCpuIn

def addMulBaseVexIn : VexCoreIn.interp :=
  ((1#1, 1#1, 1#1, ()), 0#1, 0#1, addMulBaseAddr, 0#32, Debug.JtagDataPinsIn.default,
   IBusMemRspIn.default, DBusAxiRspIn.default, CacheSramRdIn.default, ())

def addMulEffVexInputs (t : Nat) : VexCoreIn.interp :=
  feedRamsToVexCore (addMulRamTrace t) (feedVexCoreBusEnv (addMulEnvTrace t) addMulBaseVexIn)

/-- Single-cycle kernel-checkable witness obligation for a concrete `(cpu, ram, env, out)` trace. -/
def CtCycleStepOk (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) (tap : BitVec 79) (ds df : BitVec 1) : Prop :=
  combEval stepCpuAclk
    (cpuTrace t,
      feedRamsToCpuAclk (ramTrace t) (feedCoreBusEnv (envTrace t) addMulBaseCpuIn)) =
    (cpuTrace (t + 1), outTrace t, Debug.DebugCoreTapIn.unpack tap, ds, df, ()) ∧
  qget((Debug.DebugCoreTapIn.unpack tap) .pipe.execEbreak) = 0#1 ∧
  CacheRams16Step (projCmdsFromCoreOut (outTrace t)) (ramTrace t) (ramTrace (t + 1)) ∧
  Bao1xBusEnvStep (busCmdOfCoreOut (outTrace t)) (envTrace t) (envTrace (t + 1)) ∧
  absPc (cpuTrace t) ≠ ra

/-- Existential per-cycle witness obligation (hiding `tap, ds, df`). -/
def CtCycleStep (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) : Prop :=
  ∃ tap ds df, CtCycleStepOk cpuTrace ramTrace envTrace outTrace ra t tap ds df

/-- Reconstruct a `CacheRams16` trace snapshot via `mkTraceRams` from its own fields. -/
def mkTraceRamsSame (r : CacheRams16) : CacheRams16 :=
  mkTraceRams r (r.dcacheData ⟨0, by decide⟩).mem
    (r.icacheBanks ⟨0, by decide⟩).rdReg
    (r.icacheTags ⟨0, by decide⟩).rdReg
    (r.dcacheTags ⟨0, by decide⟩).rdReg
    (r.dcacheData ⟨0, by decide⟩).rdReg

/-- Expected next `CacheRams16` trace snapshot given `r`, `r'`, and `out`. -/
def nextTraceRams (r r' : CacheRams16) (out : VexCoreOut.interp) : CacheRams16 :=
  let cDcD0 := (projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩
  let dcMem' :=
    if ramWrEn (ramCmdWr cDcD0) == 1#1 then
      updWordMem10 (ramWrAddr (ramCmdWr cDcD0)) (ramWrData (ramCmdWr cDcD0))
        (r.dcacheData ⟨0, by decide⟩).mem
    else
      (r.dcacheData ⟨0, by decide⟩).mem
  mkTraceRams r dcMem'
    (r'.icacheBanks ⟨0, by decide⟩).rdReg
    (r'.icacheTags ⟨0, by decide⟩).rdReg
    (r'.dcacheTags ⟨0, by decide⟩).rdReg
    (r'.dcacheData ⟨0, by decide⟩).rdReg

/-- Unified boolean `CacheRams16Step` checker dispatching on `dcacheData[0]` write-enable. -/
def checkCtRamsStep (r r' : CacheRams16) (out : VexCoreOut.interp) : Bool :=
  let cDcD0 := (projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩
  let dcMem0 := (r.dcacheData ⟨0, by decide⟩).mem
  let icB0 := (r.icacheBanks ⟨0, by decide⟩).rdReg
  let icT0 := (r.icacheTags ⟨0, by decide⟩).rdReg
  let dcT0 := (r.dcacheTags ⟨0, by decide⟩).rdReg
  let dcD0 := (r.dcacheData ⟨0, by decide⟩).rdReg
  let icB0' := (r'.icacheBanks ⟨0, by decide⟩).rdReg
  let icT0' := (r'.icacheTags ⟨0, by decide⟩).rdReg
  let dcT0' := (r'.dcacheTags ⟨0, by decide⟩).rdReg
  let dcD0' := (r'.dcacheData ⟨0, by decide⟩).rdReg
  if ramWrEn (ramCmdWr cDcD0) == 1#1 then
    checkDcWr0Rams r dcMem0 icB0 icT0 dcT0 dcD0
      (ramWrAddr (ramCmdWr cDcD0)) (ramWrData (ramCmdWr cDcD0))
      icB0' icT0' dcT0' dcD0' out
  else
    checkNoWrRams r dcMem0 icB0 icT0 dcT0 dcD0 icB0' icT0' dcT0' dcD0' out

/-- Unified boolean `Bao1xBusEnvStep` checker dispatching on `awValid`. -/
def checkCtBusStep (out : VexCoreOut.interp) : Bool :=
  let b := busCmdOfCoreOut out
  if b.awValid == 1#1 then checkBusWr b.awAddr b.wData out else checkBusNoWr out

/-- Expected next `Bao1xBusEnvState` snapshot given `env` and `out`. -/
def nextTraceBusEnv (env : Bao1xBusEnvState) (out : VexCoreOut.interp) : Bao1xBusEnvState :=
  let b := busCmdOfCoreOut out
  if b.awValid == 1#1 then
    mkTraceBusEnv env.codeMem
      (env.extMem.writeMasked32 (wordAlign32 b.awAddr) b.wData 0xf#4) 1#1
  else
    mkTraceBusEnv env.codeMem env.extMem 0#1

/-- Tuple type capturing one cycle of `CtCycleStep` obligations checked by definitional `Eq`. -/
abbrev CtCycleTuple : Type :=
  (CpuAclkState.interp × VexCoreOut.interp × BitVec 1 × Bool) ×
    CacheRams16 × CacheRams16 × Bool × Bao1xBusEnvState × Bao1xBusEnvState × Bool

/-- Combinational CPU step output projection tuple for `CtCycleStep`. -/
def ctCycleCpuTuple
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (ra : BitVec 32) (t : Nat) :
    CpuAclkState.interp × VexCoreOut.interp × BitVec 1 × Bool :=
  let cpu0 := cpuTrace t
  match combEval stepCpuAclk
      (cpu0, feedRamsToCpuAclk (ramTrace t) (feedCoreBusEnv (envTrace t) addMulBaseCpuIn)) with
  | (c', o', tapV, _, _, _) => (c', o', qget(tapV .pipe.execEbreak), absPc cpu0 != ra)

/-- Single-cycle actual computation tuple for `CtCycleStep`. -/
def ctCycleActual
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) : CtCycleTuple :=
  let ram0 := ramTrace t
  let ram1 := ramTrace (t + 1)
  let env0 := envTrace t
  let env1 := envTrace (t + 1)
  let out0 := outTrace t
  (ctCycleCpuTuple cpuTrace ramTrace envTrace ra t,
   ram0, ram1, checkCtRamsStep ram0 ram1 out0,
   env0, env1, checkCtBusStep out0)

/-- Single-cycle expected tuple matched definitionally against `ctCycleActual`. -/
def ctCycleExpected
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (t : Nat) : CtCycleTuple :=
  let ram0 := ramTrace t
  let ram1 := ramTrace (t + 1)
  let env0 := envTrace t
  let out0 := outTrace t
  ((cpuTrace (t + 1), out0, 0#1, true),
   mkTraceRamsSame ram0, nextTraceRams ram0 ram1 out0, true,
   mkTraceBusEnv env0.codeMem env0.extMem env0.bValid, nextTraceBusEnv env0 out0, true)

end

public section

theorem ctWriteMasked32_preserves_bytes_above
    {mem : PhysMem} {base wordAddr data : BitVec 32} {bs : ByteArray}
    (hMem : PhysMemHasBytes mem base bs)
    (hDisj : base.toNat + bs.size ≤ wordAddr.toNat)
    (hNoWrapW : wordAddr.toNat + 4 ≤ 2 ^ 32) :
    PhysMemHasBytes (mem.writeMasked32 wordAddr data 0xf#4) base bs := by
  intro i hi
  rw [PhysMem.writeMasked32_disjoint_byte]
  · exact hMem i hi
  · intro k hk _ heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have h1 : base.toNat + i < 2 ^ 32 := by omega
    have h2 : wordAddr.toNat + k < 2 ^ 32 := by omega
    omega

theorem ctWriteAlignedList_preserves_bytes_above
    {base : BitVec 32} {bs : ByteArray} {sz : Nat} (hSz : bs.size = sz)
    {wrs : List (BitVec 32 × BitVec 32)} {mem : PhysMem}
    (hMem : PhysMemHasBytes mem base bs)
    (hAll : (wrs.all fun p =>
      decide (base.toNat + sz ≤ (wordAlign32 p.1).toNat ∧
        (wordAlign32 p.1).toNat + 4 ≤ 2 ^ 32)) = true) :
    PhysMemHasBytes (writeAlignedWords32 mem wrs) base bs := by
  induction wrs generalizing mem with
  | nil => exact hMem
  | cons p rest ih =>
    rcases p with ⟨a, d⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
    exact ih (ctWriteMasked32_preserves_bytes_above (wordAddr := wordAlign32 a) (data := d)
      hMem (hSz ▸ hAll.1.1) hAll.1.2) hAll.2

theorem traceRams_step_auto (r r' : CacheRams16) (out : VexCoreOut.interp)
    (hR : r = mkTraceRamsSame r)
    (hR' : r' = nextTraceRams r r' out)
    (hChk : checkCtRamsStep r r' out = true) :
    CacheRams16Step (projCmdsFromCoreOut out) r r' := by
  have hEq1 :
      CacheRams16Step (projCmdsFromCoreOut out) r r' =
      CacheRams16Step (projCmdsFromCoreOut out) (mkTraceRamsSame r) (nextTraceRams r r' out) :=
    (congrArg (fun x => CacheRams16Step (projCmdsFromCoreOut out) x r') hR).trans
      (congrArg (fun y => CacheRams16Step (projCmdsFromCoreOut out) (mkTraceRamsSame r) y) hR')
  refine hEq1.mpr ?_
  dsimp only [mkTraceRamsSame]
  cases hWr : ramWrEn (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)) == 1#1
  · have hChk' : checkNoWrRams r (r.dcacheData ⟨0, by decide⟩).mem
        (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
        (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
        out = true := by
      simpa only [checkCtRamsStep, hWr, Bool.false_eq_true, ↓reduceIte] using hChk
    have hNext : nextTraceRams r r' out = mkTraceRams r (r.dcacheData ⟨0, by decide⟩).mem
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg := by
      simp only [nextTraceRams, hWr, Bool.false_eq_true, ↓reduceIte]
    rw [hNext]
    exact traceRams_step_noWr r (r.dcacheData ⟨0, by decide⟩).mem
      (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
      (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
      (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
      (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
      out hChk'
  · have hChk' : checkDcWr0Rams r (r.dcacheData ⟨0, by decide⟩).mem
        (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
        (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
        (ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
        (ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
        out = true := by
      simpa only [checkCtRamsStep, hWr, ↓reduceIte] using hChk
    have hNext : nextTraceRams r r' out = mkTraceRams r
        (updWordMem10
          (ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
          (ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
          (r.dcacheData ⟨0, by decide⟩).mem)
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg := by
      simp only [nextTraceRams, hWr, ↓reduceIte]
    rw [hNext]
    exact traceRams_step_dcWr0 r (r.dcacheData ⟨0, by decide⟩).mem
      (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
      (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
      (ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
      (ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
      (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
      (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
      out hChk'

theorem traceBusEnv_step_auto (env env' : Bao1xBusEnvState) (out : VexCoreOut.interp)
    (hE : env = mkTraceBusEnv env.codeMem env.extMem env.bValid)
    (hE' : env' = nextTraceBusEnv env out)
    (hChk : checkCtBusStep out = true) :
    Bao1xBusEnvStep (busCmdOfCoreOut out) env env' := by
  have hEq1 :
      Bao1xBusEnvStep (busCmdOfCoreOut out) env env' =
      Bao1xBusEnvStep (busCmdOfCoreOut out)
        (mkTraceBusEnv env.codeMem env.extMem env.bValid) (nextTraceBusEnv env out) :=
    (congrArg (fun x => Bao1xBusEnvStep (busCmdOfCoreOut out) x env') hE).trans
      (congrArg (fun y =>
        Bao1xBusEnvStep (busCmdOfCoreOut out)
          (mkTraceBusEnv env.codeMem env.extMem env.bValid) y) hE')
  refine hEq1.mpr ?_
  cases hWr : (busCmdOfCoreOut out).awValid == 1#1
  · have hChk' : checkBusNoWr out = true := by
      simpa only [checkCtBusStep, hWr, Bool.false_eq_true, ↓reduceIte] using hChk
    have hNext : nextTraceBusEnv env out = mkTraceBusEnv env.codeMem env.extMem 0#1 := by
      simp only [nextTraceBusEnv, hWr, Bool.false_eq_true, ↓reduceIte]
    rw [hNext]
    exact traceBusEnv_step_noWr env.codeMem env.extMem env.bValid out hChk'
  · have hChk' :
        checkBusWr (busCmdOfCoreOut out).awAddr (busCmdOfCoreOut out).wData out = true := by
      simpa only [checkCtBusStep, hWr, ↓reduceIte] using hChk
    have hNext : nextTraceBusEnv env out =
        mkTraceBusEnv env.codeMem
          (env.extMem.writeMasked32 (wordAlign32 (busCmdOfCoreOut out).awAddr)
            (busCmdOfCoreOut out).wData 0xf#4) 1#1 := by
      simp only [nextTraceBusEnv, hWr, ↓reduceIte]
    rw [hNext]
    exact traceBusEnv_step_wr env.codeMem env.extMem env.bValid
      (busCmdOfCoreOut out).awAddr (busCmdOfCoreOut out).wData out hChk'

/-- Lift a single-cycle `ctCycleActual = ctCycleExpected` witness to `CtCycleStep`. -/
theorem ctCycleStep_of_eq
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat)
    (h : ctCycleActual cpuTrace ramTrace envTrace outTrace ra t =
         ctCycleExpected cpuTrace ramTrace envTrace outTrace t) :
    CtCycleStep cpuTrace ramTrace envTrace outTrace ra t := by
  dsimp only [ctCycleActual, ctCycleExpected, ctCycleCpuTuple] at h
  have hFst := congrArg Prod.fst h
  have hR0 := congrArg (fun p => p.2.1) h
  have hR1 := congrArg (fun p => p.2.2.1) h
  have hRChk := congrArg (fun p => p.2.2.2.1) h
  have hE0 := congrArg (fun p => p.2.2.2.2.1) h
  have hE1 := congrArg (fun p => p.2.2.2.2.2.1) h
  have hEChk := congrArg (fun p => p.2.2.2.2.2.2) h
  cases hRes : combEval stepCpuAclk
      (cpuTrace t, feedRamsToCpuAclk (ramTrace t)
        (feedCoreBusEnv (envTrace t) addMulBaseCpuIn)) with
  | mk c' rest =>
    rcases rest with ⟨o', tapV, ds, df, ⟨⟩⟩
    rw [hRes] at hFst
    dsimp only at hFst
    have hCpu : c' = cpuTrace (t + 1) := congrArg Prod.fst hFst
    have hOut : o' = outTrace t := congrArg (fun p => p.2.1) hFst
    have hEb : qget(tapV .pipe.execEbreak) = 0#1 := congrArg (fun p => p.2.2.1) hFst
    have hPc : (absPc (cpuTrace t) != ra) = true := congrArg (fun p => p.2.2.2) hFst
    refine ⟨Debug.DebugCoreTapIn.pack tapV, ds, df, ?_, ?_,
      traceRams_step_auto _ _ _ hR0 hR1 hRChk,
      traceBusEnv_step_auto _ _ _ hE0 hE1 hEChk,
      bne_iff_ne.mp hPc⟩
    · rw [QType.unpack_pack, ← hCpu, ← hOut]; exact hRes
    · rw [QType.unpack_pack]; exact hEb

/-- Empty upper-bound base case for cycle-range assembly. -/
theorem ctRange_nil {P : Nat → Prop} (hi : Nat) :
    ∀ t, hi ≤ t → t < hi → P t := by
  intro _ hlo hhi; omega

/-- Prepend one verified cycle `lo` onto a verified `[lo + 1, hi)` range. -/
theorem ctRange_cons {P : Nat → Prop} (lo hi : Nat)
    (hHead : P lo) (hTail : ∀ t, lo + 1 ≤ t → t < hi → P t) :
    ∀ t, lo ≤ t → t < hi → P t := by
  intro t hlo hhi
  by_cases hEq : t = lo
  · subst hEq; exact hHead
  · exact hTail t (by omega) hhi

/-- Shared final-register checker for concrete execution witnesses. -/
theorem ctMemFinalRegs_of_check (st : CpuAclkState.interp) (ra sp a0 : BitVec 32)
    (h : (absPc st == ra && absReg st regA0 == a0 && absReg st regSp == sp &&
          absReg st regZero == 0#32 &&
          calleeSavedRegs.all (fun r => absReg st r == 0#32)) = true) :
    absPc st = ra ∧ absReg st regA0 = a0 ∧ absReg st regSp = sp ∧
    absReg st regZero = 0#32 ∧ ∀ r ∈ calleeSavedRegs, absReg st r = 0#32 := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hPc, hA0⟩, hSp⟩, hZ⟩, hCallee⟩
  exact ⟨hPc, hA0, hSp, hZ, fun r hr => beq_iff_eq.mp (hCallee r hr)⟩

end

meta section
open Lean Meta Elab Tactic

elab "ct_step_single" : tactic => withMainContext do
  let mvar ← getMainGoal
  let gTy := (← instantiateMVars (← mvar.getType)).consumeMData
  unless gTy.isAppOfArity ``CtCycleStep 6 do
    throwError "ct_step_single: expected CtCycleStep, got {gTy}"
  let a := gTy.getAppArgs
  let argsEq := #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!]
  let tExpr := a[5]!
  let mut loFound : Option (FVarId × Nat) := none
  let mut hiFound : Option (FVarId × Nat) := none
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let lty := (← instantiateMVars ldecl.type).consumeMData
    if lty.isAppOfArity ``LE.le 4 then
      let args := lty.getAppArgs
      if (← isDefEq args[3]! tExpr) then
        if let some lo ← getNatValue? (← whnf args[2]!) then
          loFound := some (ldecl.fvarId, lo)
    else if lty.isAppOfArity ``LT.lt 4 then
      let args := lty.getAppArgs
      if (← isDefEq args[2]! tExpr) then
        if let some hi ← getNatValue? (← whnf args[3]!) then
          hiFound := some (ldecl.fvarId, hi)
  let some (hloFVar, lo) := loFound | throwError "ct_step_single: missing lo ≤ t"
  let some (hhiFVar, hi) := hiFound | throwError "ct_step_single: missing t < hi"
  let baseName := (← Term.getDeclName?).getD `ctStep
  let predLam ← withLocalDeclD `t (mkConst ``Nat) fun tv =>
    mkLambdaFVars #[tv] (mkAppN (mkConst ``CtCycleStep) (argsEq.push tv))
  let mut stepNames : Array Name := #[]
  for t in [lo:hi] do
    let tLit := mkNatLit t
    let stepTy := mkAppN (mkConst ``CtCycleStep) (argsEq.push tLit)
    let lhs := mkAppN (mkConst ``ctCycleActual) (argsEq.push tLit)
    let rflPrf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``CtCycleTuple) lhs
    let stepVal := mkAppN (mkConst ``ctCycleStep_of_eq) (argsEq ++ #[tLit, rflPrf])
    let auxName := mkPrivateName (← getEnv) (baseName ++ Name.mkSimple s!"step_{t}")
    withCurrHeartbeats do
      withoutExporting <| addDecl <| .thmDecl {
        name := auxName, levelParams := [], type := stepTy, value := stepVal
      }
    stepNames := stepNames.push auxName
  let mut acc := mkApp2 (mkConst ``ctRange_nil) predLam (mkNatLit hi)
  for off in [:stepNames.size] do
    let idx := stepNames.size - 1 - off
    acc := mkAppN (mkConst ``ctRange_cons)
      #[predLam, mkNatLit (lo + idx), mkNatLit hi, mkConst stepNames[idx]!, acc]
  mvar.assign (mkAppN acc #[tExpr, mkFVar hloFVar, mkFVar hhiFVar])

end

public section

private theorem addMulCpuTrace_0_eq : addMulCpuTrace 0 = qget(addMulCore0.cpuAclk) := by
  kernel_rfl

private theorem addMulRamTrace_0_eq : addMulRamTrace 0 = addMulRams0 :=
  mkTraceRams_eq_preloaded addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines

private theorem addMul_cycle_range (t : Nat) (hlo : 0 ≤ t) (hhi : t < addMulCycles) :
    CtCycleStep addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace addMulRa t := by
  ct_step_single

theorem addMulA_cycle_all_shared (t : Nat) (ht : t < addMulCycles) :
    CtCycleStep addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace addMulRa t :=
  addMul_cycle_range t (Nat.zero_le t) ht

private theorem cpuAclkStepFn_eq_of_combEval {st cpuNext : CpuAclkState.interp}
    {inp : CpuAclkIn.interp} {out : VexCoreOut.interp}
    {tap : Debug.DebugCoreTapIn.interp} {ds df : BitVec 1}
    (h : combEval stepCpuAclk (st, inp) = (cpuNext, out, tap, ds, df, ())) :
    cpuAclkStepFn st inp = (cpuNext, out) := by
  unfold cpuAclkStepFn
  rw [h]
  rfl

private theorem addMulEffVexInputs_cpuIn_eq (k : Nat) :
    (0#1, qget((addMulEffVexInputs k) .externalResetVector),
     qget((addMulEffVexInputs k) .extIrq), qget((addMulEffVexInputs k) .ibusRsp),
     qget((addMulEffVexInputs k) .dbusAxi), qget((addMulEffVexInputs k) .sramRd),
     Debug.DebugAclkMooreOut.default, 0#1, ()) =
    feedRamsToCpuAclk (addMulRamTrace k) (addMulCpuInputs k) := rfl

private theorem addMul_qVexRiscvCore_stateAt (t : Nat) (ht : t ≤ addMulCycles) :
    let _qT := qVexRiscvCore.stateAt addMulCore0 addMulEffVexInputs t
    qget(_qT.cpuAclk) = addMulCpuTrace t ∧
    DebugAclkQuiescentZero qget(_qT.debugAclk) ∧
    JtagTckQuiescent qget(_qT.jtagTckPos) qget(_qT.jtagTckNeg) := by
  induction t with
  | zero =>
    exact ⟨addMulCpuTrace_0_eq.symm, debugAclkQuiescentZero_default, jtagTckQuiescent_default⟩
  | succ k ih =>
    obtain ⟨hCpuK, hQK, hJK⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨tap, ds, df, hStep, hEb, _, _, _⟩ := addMulA_cycle_all_shared k (Nat.lt_of_succ_le ht)
    have hLift := qVexRiscvCore_step_of_cpuStep
      (qVexRiscvCore.stateAt addMulCore0 addMulEffVexInputs k)
      (addMulEffVexInputs k)
      (addMulCpuTrace (k + 1)) (addMulAOutTrace k) (Debug.DebugCoreTapIn.unpack tap) ds df
      hQK hJK rfl rfl rfl rfl (by rw [hCpuK, addMulEffVexInputs_cpuIn_eq k]; exact hStep) hEb
    exact ⟨hLift.1, hLift.2.2.1, hLift.2.2.2⟩

private theorem addMul_final_extMem_hasBytes :
    PhysMemHasBytes (addMulEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes := by
  change PhysMemHasBytes
    (writeAlignedWords32 addMulCodeMem
      [(0x60001ff4#32, 0x60001000#32), (0x60001fe0#32, 0x00000006#32),
       (0x60001fe4#32, 0x00000007#32), (0x60001fe8#32, 0x00000000#32),
       (0x60001fec#32, 0x0000002a#32), (0x60001ff0#32, 0x0000002a#32)])
    addMulBaseAddr addMul32Bytes
  exact ctWriteAlignedList_preserves_bytes_above addMul32Bytes_size
    (mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide)) (by decide)

private theorem addMul_final_extMem_result :
    (addMulEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 42#32 := by
  change (addMulExtMem_5.writeMasked32 (wordAlign32 0x60001ff0#32) 0x0000002a#32 0xf#4).readWord32
    0x6000_1ff0#32 = 42#32
  have hAlign : wordAlign32 0x60001ff0#32 = 0x6000_1ff0#32 := by decide
  rw [hAlign]
  exact readWord32_writeMasked32_full addMulExtMem_5 0x6000_1ff0#32 0x0000002a#32

/-- **Kernel-Checked Concrete Live-Bao1x Execution Witness (`addMul32(6, 7, 0) = 42`):**
Executes the compiled 68-byte RV32IM binary `addMul32Bytes` on live `Core.qVexRiscvCore`
(`4,625` FF) coupled with `CacheRams16` and `Bao1xBusEnvState` for `41` cycles (`t = 0..40`),
proving:
- Clean post-flush initial state (`CoreCleanPinSchedule`, `DebugAclkIdle`, `coreInvConcrete.holds`,
  `PhysMemHasBytes`, `absPc = 0x6000_0000`, `a0 = 6, a1 = 7, a2 = 0, ra = 0x6000_1000`,
  `sp = 0x6000_2000`),
- Every cycle `t < 41` is a valid `CoreWithRamsStep` + `Bao1xBusEnvStep` with `absPc ≠ ra`,
- Exact multi-cycle `qVexRiscvCore.stateAt` coupling with `DebugAclkIdle` preserved for `t ≤ 41`,
- At cycle `41`: **`absPc = ra`**, **`a0 = 42#32`**, **`sp = sp0`**, `x0 = 0`, `s0..s11` preserved,
  write-through `extMem[0x6000_1ff0] = 42#32`, and `addMul32Bytes` preserved in `extMem`. -/
theorem bao1x_core_exec_addMul32_witness :
    addMulCpuTrace 0 = qget(addMulCore0.cpuAclk) ∧
    addMulRamTrace 0 = addMulRams0 ∧
    addMulEnvTrace 0 = addMulBusEnv0 ∧
    CoreCleanPinSchedule addMulCpuInputs addMulCycles ∧
    DebugAclkIdle qget(addMulCore0.debugAclk) ∧
    coreInvConcrete.holds (addMulCpuTrace 0, addMulRamTrace 0) ∧
    PhysMemHasBytes (addMulEnvTrace 0).extMem addMulBaseAddr addMul32Bytes ∧
    absPc (addMulCpuTrace 0) = addMulBaseAddr ∧
    absReg (addMulCpuTrace 0) regA0 = 6#32 ∧
    absReg (addMulCpuTrace 0) regA1 = 7#32 ∧
    absReg (addMulCpuTrace 0) regA2 = 0#32 ∧
    absReg (addMulCpuTrace 0) regRa = addMulRa ∧
    absReg (addMulCpuTrace 0) regSp = addMulSp0 ∧
    (∀ t < addMulCycles,
      Invariants.CoreBridge.CoreWithRamsStep
        (addMulCpuTrace t, addMulRamTrace t) (addMulCpuInputs t)
        (addMulCpuTrace (t + 1), addMulRamTrace (t + 1)) ∧
      Bao1xBusEnvStep
        (busCmdOfCoreOut (cpuAclkStepFn (addMulCpuTrace t)
          (feedRamsToCpuAclk (addMulRamTrace t) (addMulCpuInputs t))).2)
        (addMulEnvTrace t) (addMulEnvTrace (t + 1)) ∧
      absPc (addMulCpuTrace t) ≠ addMulRa) ∧
    (∀ t ≤ addMulCycles,
      let _qT := qVexRiscvCore.stateAt addMulCore0 addMulEffVexInputs t
      qget(_qT.cpuAclk) = addMulCpuTrace t ∧
      DebugAclkIdle qget(_qT.debugAclk)) ∧
    absPc (addMulCpuTrace addMulCycles) = addMulRa ∧
    absReg (addMulCpuTrace addMulCycles) regA0 = 42#32 ∧
    absReg (addMulCpuTrace addMulCycles) regSp = addMulSp0 ∧
    absReg (addMulCpuTrace addMulCycles) regZero = 0#32 ∧
    (∀ r ∈ calleeSavedRegs,
      absReg (addMulCpuTrace addMulCycles) r = absReg (addMulCpuTrace 0) r) ∧
    (addMulEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 42#32 ∧
    PhysMemHasBytes (addMulEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes := by
  have hRegs0 := mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
  have hFin := ctMemFinalRegs_of_check (addMulCpuTrace addMulCycles) addMulRa addMulSp0 42#32
    (by kernel_rfl)
  refine ⟨addMulCpuTrace_0_eq, addMulRamTrace_0_eq, rfl, fun _ _ => ⟨rfl, rfl⟩,
    mkCleanCoreState_debugAclkIdle addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32,
    ?_, mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFin.1, hFin.2.1, hFin.2.2.1,
    hFin.2.2.2.1, ?_, addMul_final_extMem_result, addMul_final_extMem_hasBytes⟩
  · rw [addMulCpuTrace_0_eq, addMulRamTrace_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
      (by decide) addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines
  · rw [addMulCpuTrace_0_eq]
    exact mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
  · rw [addMulCpuTrace_0_eq]; exact hRegs0.2.2.2.1
  · rw [addMulCpuTrace_0_eq]; exact hRegs0.2.2.2.2.1
  · rw [addMulCpuTrace_0_eq]; exact hRegs0.2.2.2.2.2.1
  · rw [addMulCpuTrace_0_eq]; exact hRegs0.2.1
  · rw [addMulCpuTrace_0_eq]; exact hRegs0.2.2.1
  · intro t ht
    obtain ⟨tap, ds, df, hStep, _, hRams, hBus, hNe⟩ := addMulA_cycle_all_shared t ht
    have hFn := cpuAclkStepFn_eq_of_combEval hStep
    refine ⟨⟨?_, ?_⟩, ?_, hNe⟩
    · dsimp only [addMulCpuInputs]; rw [hFn]
    · dsimp only [addMulCpuInputs]; rw [hFn]; exact hRams
    · dsimp only [addMulCpuInputs]; rw [hFn]; exact hBus
  · intro t ht
    obtain ⟨hC, hQ, _⟩ := addMul_qVexRiscvCore_stateAt t ht
    exact ⟨hC, hQ.1⟩
  · intro r hr
    rw [hFin.2.2.2.2 r hr, addMulCpuTrace_0_eq]
    exact (hRegs0.2.2.2.2.2.2 r hr).symm

/-! ## 4. Whole-Chip `11,548`-FF `qBaochip1xSiliconWrap` & `sumArray32([42#32])` Entry Witnesses -/

def addMulChip0 : Baochip1xState.interp :=
  mkCleanChipState addMulBaseAddr addMulRa addMulSp0 addMulArgA0 addMulArgA1 addMulArgA2

def addMulChipIn0 : Baochip1xSiliconWrapIn.interp :=
  feedChipBusEnv addMulBusEnv0 cleanChipInBase

private def addMulChipVexIn0 : VexCoreIn.interp :=
  feedRamsToVexCore addMulRams0
    (mkVexInFromSocOut ClockTicks5.allActive qget(addMulChipIn0.func)
      qget(addMulChipIn0.func.cacheSramExt)
      (Soc.CramAxiSoc.CramAxiSocOut.unpack addMulChipSocOut0))

private def addMulChipCpuIn0 : CpuAclkIn.interp :=
  (0#1, addMulBaseAddr, 0#32, addMulBusEnv0.ibusRsp,
   DBusAxiRspIn.default, CacheSramRdIn.default, Debug.DebugAclkMooreOut.default, 0#1, ())

private theorem addMulChip_cpuIn_eq :
    (0#1, qget(addMulChipVexIn0.externalResetVector), qget(addMulChipVexIn0.extIrq),
     qget(addMulChipVexIn0.ibusRsp), qget(addMulChipVexIn0.dbusAxi),
     qget(addMulChipVexIn0.sramRd), Debug.DebugAclkMooreOut.default, 0#1, ()) =
    addMulChipCpuIn0 := by
  kernel_rfl

private theorem addMulChip_cpuStep :
    combEval stepCpuAclk (addMulCpuTrace 0, addMulChipCpuIn0) =
    (addMulCpuTrace 1, VexCoreOut.unpack addMulOut_0,
     Debug.DebugCoreTapIn.unpack addMulTap_0, 0#1, 0#1, ()) := by
  kernel_rfl

/-- **Live Whole-Chip `11,548`-FF `qBaochip1xSiliconWrap` Entry-Step Witness (`addMul32`):**
Proves that from `addMulChip0` under `Bao1xCleanPins addMulChipIn0` (`SiliconFunctionalPins`),
stepping the full `11,548`-FF `qBaochip1xSiliconWrap` coupled with `addMulRams0` advances
`vexCore.cpuAclk` to the exact `addMulCpuTrace 1` checkpoint, preserves `DebugAclkIdle`, and
emits `CacheRams16` commands satisfying `CacheRams16Step` to `addMulRamTrace 1`. -/
theorem bao1x_chip_addMul32_entry_step :
    Bao1xCleanPins addMulChipIn0 ∧
    let res := qBaochip1xSiliconWrap.stepFn addMulChip0
      (feedRamsToBaochip1x addMulRams0 addMulChipIn0)
    qget(res.1 .vexCore.cpuAclk) = addMulCpuTrace 1 ∧
    DebugAclkIdle qget(res.1 .vexCore.debugAclk) ∧
    CacheRams16Step (projCmdsFromBaochip1xOut res.2) (addMulRamTrace 0) (addMulRamTrace 1) := by
  have hClean : Bao1xCleanPins addMulChipIn0 :=
    bao1xCleanPins_feedChipBusEnv addMulBusEnv0 cleanChipInBase cleanChipInBase_bao1xCleanPins
  have hVexEq :=
    baochip1xSiliconWrap_step_vex_eq addMulChip0 addMulRams0 addMulChipIn0 rfl rfl rfl rfl
  have hSocOut :
      (Soc.CramAxiSoc.qCramAxiSoc.stepFn qget(addMulChip0.soc)
        (socInOfBaochip1x addMulChip0 ClockTicks5.allActive qget(addMulChipIn0.func))).2 =
      Soc.CramAxiSoc.CramAxiSocOut.unpack addMulChipSocOut0 := by
    kernel_rfl
  have hVexIn :
      feedRamsToVexCore addMulRams0 (vexInOfBaochip1x addMulChip0 addMulChipIn0) =
      addMulChipVexIn0 := by
    unfold vexInOfBaochip1x addMulChipVexIn0
    change feedRamsToVexCore addMulRams0
      (mkVexInFromSocOut ClockTicks5.allActive qget(addMulChipIn0.func)
        qget(addMulChipIn0.func.cacheSramExt)
        (Soc.CramAxiSoc.qCramAxiSoc.stepFn qget(addMulChip0.soc)
          (socInOfBaochip1x addMulChip0 ClockTicks5.allActive qget(addMulChipIn0.func))).2) = _
    rw [hSocOut]
  have hCpuChip :
      combEval stepCpuAclk
        (qget(addMulCore0.cpuAclk),
          (0#1, qget(addMulChipVexIn0.externalResetVector), qget(addMulChipVexIn0.extIrq),
           qget(addMulChipVexIn0.ibusRsp), qget(addMulChipVexIn0.dbusAxi),
           qget(addMulChipVexIn0.sramRd), Debug.DebugAclkMooreOut.default, 0#1, ())) =
      (addMulCpuTrace 1, VexCoreOut.unpack addMulOut_0,
       Debug.DebugCoreTapIn.unpack addMulTap_0, 0#1, 0#1, ()) := by
    rw [← addMulCpuTrace_0_eq, addMulChip_cpuIn_eq]
    exact addMulChip_cpuStep
  have hLift := qVexRiscvCore_step_of_cpuStep addMulCore0 addMulChipVexIn0
    (addMulCpuTrace 1) (VexCoreOut.unpack addMulOut_0)
    (Debug.DebugCoreTapIn.unpack addMulTap_0) 0#1 0#1
    debugAclkQuiescentZero_default jtagTckQuiescent_default
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hCpuChip (by kernel_rfl)
  have hChipVex : qget(addMulChip0.vexCore) = addMulCore0 := rfl
  rw [hChipVex, hVexIn] at hVexEq
  refine ⟨hClean, ?_, ?_, ?_⟩
  · exact (congrArg (fun v : VexCoreState.interp => qget(v.cpuAclk)) hVexEq.1).trans hLift.1
  · exact (congrArg (fun v : VexCoreState.interp => qget(v.debugAclk)) hVexEq.1).symm ▸
      hLift.2.2.1.1
  · rw [hVexEq.2, hLift.2.1]
    exact traceRams_step_auto (addMulRamTrace 0) (addMulRamTrace 1)
      (VexCoreOut.unpack addMulOut_0) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

abbrev sumArrPtr : BitVec 32 := 0x6000_3000#32
private def sumArrDataLines : List (BitVec 32) := [0x6000_1fc0#32, 0x6000_1fe0#32, sumArrPtr]
private def sumArrCodeMem : PhysMem := mkCodeMem addMulBaseAddr sumArray32Bytes
private def sumArrExtMem0 : PhysMem := writeWords32 sumArrPtr [42#32] sumArrCodeMem
def sumArrCore0 : VexCoreState.interp :=
  mkCleanCoreState addMulBaseAddr addMulRa addMulSp0 sumArrPtr 1#32 0#32
def sumArrRams0 : CacheRams16 :=
  mkPreloadedCacheRams16 addMulBaseAddr sumArray32Bytes sumArrExtMem0 sumArrDataLines
def sumArrBusEnv0 : Bao1xBusEnvState :=
  Bao1xBusEnvState.init sumArrCodeMem sumArrExtMem0

def sumArrRams1 : CacheRams16 :=
  mkTraceRams sumArrRams0 (sumArrRams0.dcacheData ⟨0, by decide⟩).mem
    0x02112a23fc010113#64 0x180001#22 0x000000#22 0x00000000#32

/-- **Clean Initial-State & Live Entry-Step Witness for `sumArray32([42#32])`:**
Proves that `sumArrCore0`, `sumArrRams0`, `sumArrBusEnv0` satisfy `CoreCleanPins`,
`DebugAclkIdle`, `coreInvConcrete.holds`,
`PhysMemHasBytes sumArrExtMem0 0x6000_0000 sumArray32Bytes`,
`PhysMemHasWords32 sumArrExtMem0 0x6000_3000 [42#32]`, and execute cycle 0 cleanly on live
`Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnv`. (Full 154-cycle VM execution reaches
`absPc = 0x6000_1000` with `a0 = 42#32`, `sp = 0x6000_2000`, and `s0..s11` preserved.) -/
theorem bao1x_core_sumArray32_1elem_entry_witness :
    let inp0 := feedCoreBusEnv sumArrBusEnv0 addMulBaseCpuIn
    let vexIn0 := feedRamsToVexCore sumArrRams0 (feedVexCoreBusEnv sumArrBusEnv0 addMulBaseVexIn)
    CoreCleanPins inp0 ∧
    DebugAclkIdle qget(sumArrCore0.debugAclk) ∧
    coreInvConcrete.holds (qget(sumArrCore0.cpuAclk), sumArrRams0) ∧
    PhysMemHasBytes sumArrBusEnv0.extMem addMulBaseAddr sumArray32Bytes ∧
    PhysMemHasWords32 sumArrBusEnv0.extMem sumArrPtr [42#32] ∧
    absPc qget(sumArrCore0.cpuAclk) = addMulBaseAddr ∧
    absReg qget(sumArrCore0.cpuAclk) regA0 = sumArrPtr ∧
    absReg qget(sumArrCore0.cpuAclk) regA1 = 1#32 ∧
    Invariants.CoreBridge.CoreWithRamsStep (qget(sumArrCore0.cpuAclk), sumArrRams0) inp0
      (CpuAclkState.unpack sumArrCpuSt_1, sumArrRams1) ∧
    Bao1xBusEnvStep
      (busCmdOfCoreOut (cpuAclkStepFn qget(sumArrCore0.cpuAclk)
        (feedRamsToCpuAclk sumArrRams0 inp0)).2)
      sumArrBusEnv0 sumArrBusEnv0 ∧
    qget((qVexRiscvCore.stepFn sumArrCore0 vexIn0).1 .cpuAclk) =
      CpuAclkState.unpack sumArrCpuSt_1 ∧
    DebugAclkIdle qget((qVexRiscvCore.stepFn sumArrCore0 vexIn0).1 .debugAclk) := by
  have hStep : combEval stepCpuAclk
      (qget(sumArrCore0.cpuAclk),
        feedRamsToCpuAclk sumArrRams0 (feedCoreBusEnv sumArrBusEnv0 addMulBaseCpuIn)) =
      (CpuAclkState.unpack sumArrCpuSt_1, VexCoreOut.unpack sumArrOut_0,
       Debug.DebugCoreTapIn.unpack sumArrTap_0, 0#1, 0#1, ()) := by
    kernel_rfl
  have hEb : qget((Debug.DebugCoreTapIn.unpack sumArrTap_0) .pipe.execEbreak) = 0#1 := by
    kernel_rfl
  have hRamsEq :
      mkTraceRams sumArrRams0 (sumArrRams0.dcacheData ⟨0, by decide⟩).mem
        0#64 0#22 0#22 0#32 = sumArrRams0 :=
    mkTraceRams_eq_preloaded addMulBaseAddr sumArray32Bytes sumArrExtMem0 sumArrDataLines
  have hRams :
      CacheRams16Step (projCmdsFromCoreOut (VexCoreOut.unpack sumArrOut_0))
        sumArrRams0 sumArrRams1 := by
    rw [← hRamsEq]
    exact traceRams_step_noWr sumArrRams0 (sumArrRams0.dcacheData ⟨0, by decide⟩).mem
      0#64 0#22 0#22 0#32
      0x02112a23fc010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack sumArrOut_0) (by kernel_rfl)
  have hBus :
      Bao1xBusEnvStep (busCmdOfCoreOut (VexCoreOut.unpack sumArrOut_0))
        sumArrBusEnv0 sumArrBusEnv0 :=
    traceBusEnv_step_noWr sumArrCodeMem sumArrExtMem0 0#1
      (VexCoreOut.unpack sumArrOut_0) (by kernel_rfl)
  let sumArrEffVexIn0 : VexCoreIn.interp :=
    feedRamsToVexCore sumArrRams0 (feedVexCoreBusEnv sumArrBusEnv0 addMulBaseVexIn)
  have hInEq :
      (0#1, qget(sumArrEffVexIn0.externalResetVector),
       qget(sumArrEffVexIn0.extIrq), qget(sumArrEffVexIn0.ibusRsp),
       qget(sumArrEffVexIn0.dbusAxi), qget(sumArrEffVexIn0.sramRd),
       Debug.DebugAclkMooreOut.default, 0#1, ()) =
      feedRamsToCpuAclk sumArrRams0 (feedCoreBusEnv sumArrBusEnv0 addMulBaseCpuIn) := rfl
  have hLift := qVexRiscvCore_step_of_cpuStep sumArrCore0 sumArrEffVexIn0
    (CpuAclkState.unpack sumArrCpuSt_1) (VexCoreOut.unpack sumArrOut_0)
    (Debug.DebugCoreTapIn.unpack sumArrTap_0) 0#1 0#1
    debugAclkQuiescentZero_default jtagTckQuiescent_default
    rfl rfl rfl rfl (by rw [hInEq]; exact hStep) hEb
  have hBytes : PhysMemHasBytes sumArrExtMem0 addMulBaseAddr sumArray32Bytes :=
    ctWriteMasked32_preserves_bytes_above
      (mkCodeMem_hasBytes addMulBaseAddr sumArray32Bytes (by decide))
      (wordAddr := sumArrPtr + BitVec.ofNat 32 0) (data := 42#32) (by decide) (by decide)
  have hWords : PhysMemHasWords32 sumArrExtMem0 sumArrPtr [42#32] := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact readWord32_writeMasked32_full sumArrCodeMem (sumArrPtr + BitVec.ofNat 32 0) 42#32
  have hFn := cpuAclkStepFn_eq_of_combEval hStep
  refine ⟨⟨rfl, rfl⟩,
    mkCleanCoreState_debugAclkIdle addMulBaseAddr addMulRa addMulSp0 sumArrPtr 1#32 0#32,
    mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0 sumArrPtr 1#32 0#32
      (by decide) addMulBaseAddr sumArray32Bytes sumArrExtMem0 sumArrDataLines,
    hBytes, hWords,
    mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 sumArrPtr 1#32 0#32,
    rfl, rfl, ⟨?_, ?_⟩, ?_, hLift.1, hLift.2.2.1.1⟩
  · dsimp only; rw [hFn]
  · dsimp only; rw [hFn]; exact hRams
  · rw [hFn]; exact hBus

end

/-! ## 5. Strict Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.mkCleanCoreState_coreInvConcrete'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mkCleanCoreState_coreInvConcrete

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_core_exec_addMul32_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_core_exec_addMul32_witness

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_chip_addMul32_entry_step'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_chip_addMul32_entry_step

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_core_sumArray32_1elem_entry_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_core_sumArray32_1elem_entry_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
