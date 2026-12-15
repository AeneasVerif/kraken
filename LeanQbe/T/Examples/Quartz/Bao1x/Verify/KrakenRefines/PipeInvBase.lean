/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x Pipeline Hardware Invariant, Cache-Memory Coherence & Stage Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInvBase`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) bare-M-mode pipeline invariant, byte-granular ICache/DCache
coherence, ghost-queue stage-trace correspondence, closed-loop bus transitions, and live
preservation/commit/stutter theorems directly on `Core.stepCpuAclk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep

/-! ## 0. Local BitVec & Extraction Helpers -/

theorem bv32_extract01_of_extract02 (x : BitVec 32) (h : x.extractLsb' 0 2 = 0#2) :
    x.extractLsb' 0 1 = 0#1 ∧ x.extractLsb' 1 1 = 0#1 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    (cases i with
     | succ k => exact absurd hi (fun h' => Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h'))
     | zero => ?_)
  · simpa using congrArg (fun v : BitVec 2 => v.getLsbD 0) h
  · simpa using congrArg (fun v : BitVec 2 => v.getLsbD 1) h

private theorem nat_sub_lt (a b c : Nat) (h1 : b ≤ a) (h2 : a < b + c) : a - b < c := by
  rw [Nat.sub_lt_iff_lt_add h1]; exact Nat.lt_of_lt_of_eq h2 (Nat.add_comm b c)

private theorem bv32_add4_extract02 (x : BitVec 32) (h : x.extractLsb' 0 2 = 0#2) :
    (x + 4#32).extractLsb' 0 2 = 0#2 := by
  have hx : x.toNat % 4 = 0 := by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32), Nat.add_mod, hx]

private theorem bv32_lo2_of_extract02 (x : BitVec 32) (h : x.extractLsb' 0 2 = 0#2) :
    (BitVec.cast (by decide : 31 + 1 = 32)
      (x.extractLsb' 1 31 ++ 0#1)).extractLsb' 0 2 = 0#2 := by
  have h1 : x.getLsbD 1 = false := by
    simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun v : BitVec 2 => v.getLsbD 1) h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero => simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]; simp
  | succ k =>
    cases k with
    | zero =>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simpa [BitVec.getLsbD_eq_getElem] using h1
    | succ m =>
      exact absurd hi (fun h' =>
        Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h')))

theorem bv32_reconstruct_halves (x : BitVec 32) :
    BitVec.cast (by decide : 16 + 16 = 32) (x.extractLsb' 16 16 ++ x.extractLsb' 0 16) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h16 : i < 16
  · simp [h16]
  · have hle : 16 ≤ i := Nat.le_of_not_lt h16
    simp [h16, nat_sub_lt i 16 16 hle hi, Nat.add_sub_of_le hle]

/-! ## 1. Kraken-Free Hardware Operating Mode & Clean Entry States -/

/-- Quiescent Wave-1 debug Moore output (`cpuCtrl = 0`, `injectFsm = idle`, `stepInhibit = 0`),
discharged directly from `DebugSpecs.DebugAclkIdle`. -/
@[expose] def DebugMooreQuiescent (m : Debug.DebugAclkMooreOut.interp) : Prop :=
  qget(m.cpuCtrl) = debugCoreCtrlZero ∧
  qget(m.inject.injectFsm) = Debug.InjectFsm.idle.toQ ∧
  qget(m.inject.stepInhibit) = 0#1

theorem debugMooreQuiescent_of_debugAclkIdle (st : Debug.DebugAclkState.interp)
    (hIdle : DebugAclkIdle st) :
    DebugMooreQuiescent (Debug.debugAclkMooreOut.eval st) := by
  have hq := debugAclkMooreOut_quiescent st hIdle
  rcases st with ⟨plug, sysDbg, jtagAclk, ⟨fsm, stepInh, injInst, ⟨⟩⟩, ⟨⟩⟩
  rcases hIdle with ⟨_, _, _, ⟨hfsm, hinh⟩⟩
  exact ⟨hq.1, hfsm, hinh⟩

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Post-Flush Bare M-Mode Hardware Operating Invariant (`CoreBareMModeInv`):**
100% Kraken-free operational invariant on `CoreBridge.CoreWithRams` bundling `coreInvConcrete`,
`PipeAesCtrlMutex`, bare M-mode CSRs (`priv = M`, `satp.mode = 0`, `mie = sie = 0`), zero
exceptions/IRQs, quiescent 32-bit decompressor, 4-byte PC alignment, completed ICache/DCache flush,
idle MMU PTW, and synchronized `DbusAxi` fork enables. -/
structure CoreBareMModeInv (s : CoreBridge.CoreWithRams) : Prop where
  coreInv              : coreInvConcrete.holds s
  aesMutex             : PipeAesCtrlMutex (cpuStages s.1)
  bootX0ClrZero        : (RegFile.RegFileStateRec.ofQ (cpuRegFile s.1)).bootX0Clr = 0#1
  fetchBooted          : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).booted = 1#1
  privMachine          : qget((cpuCsrTrap s.1) .file.privilege) = PrivMode.machine.toQ
  satpBare             : qget((cpuCsrTrap s.1) .file.satp.mode) = 0#1
  mieZero              : qget((cpuCsrTrap s.1) .file.mstatus.mie) = 0#1
  sieZero              : qget((cpuCsrTrap s.1) .file.mstatus.sie) = 0#1
  hadExcZero           : qget((cpuCsrTrap s.1) .micro.excPipe.hadException) = 0#1
  excValidsZero        : qget((cpuCsrTrap s.1) .micro.excPipe.excValids) = 0#4
  pendingIrqZero       : qget((cpuCsrTrap s.1) .micro.pendingIrq.valid) = 0#1
  decompBufZero        : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).bufValid = 0#1
  decompThrow2Zero     : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).throw2Reg = 0#1
  pcRegAligned         : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 0 2 = 0#2
  s2PcAligned          : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc.extractLsb' 0 2 = 0#2
  decodePcAligned      : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.extractLsb' 0 2 = 0#2
  dcFlushWaitDoneZero  : dcCtrlFlusherWaitDone (dcCtrl (cpuDCache s.1)) = 0#1
  dcFlushStartZero     : dcCtrlFlusherStart (dcCtrl (cpuDCache s.1)) = 0#1
  dcFlushDone          : (dcCtrlFlusherCounter (dcCtrl (cpuDCache s.1))).extractLsb' 7 1 = 1#1
  icFlushPendZero      : icLdrFlushPending (icLoader (cpuICache s.1)) = 0#1
  icFlushDone          : (icLdrFlushCounter (icLoader (cpuICache s.1))).extractLsb' 7 1 = 1#1
  icFlushReadyPrevOne  : icLdrFlushReadyPrv (icLoader (cpuICache s.1)) = 1#1
  ptwIdle              : qget((cpuMmu s.1) .ptw.state) = 0#3
  ptwShareZero         : qget((cpuStages s.1) .ptwShare.mem) = 0#1 ∧
                         qget((cpuStages s.1) .ptwShare.wb) = 0#1
  dbusForkEnOne        : qget((cpuDbusAxi s.1) .forkAddrEn) = 1#1 ∧
                         qget((cpuDbusAxi s.1) .forkDataEn) = 1#1
  icDecTlbBypass       : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
                         qget((cpuICache s.1) .decode.mmu.tlb.isPaging) = 0#1 ∧
                         qget((cpuICache s.1) .decode.mmu.tlb.allowExec) = 1#1 ∧
                         qget((cpuICache s.1) .decode.mmu.tlb.exception) = 0#1 ∧
                         qget((cpuICache s.1) .decode.mmu.tlb.refilling) = 0#1

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Byte-Granular ICache Code Coherence (`ICacheCodeCoherent`):**
Every valid ICache tag/bank 64-bit entry (outside any active refill slot), every filled beat of an
active loader refill, and any valid decode latch hit over `[baseAddr, baseAddr + img.size)` agree
byte-for-byte with `img` (zero bus/tag error). -/
structure ICacheCodeCoherent (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) : Prop where
  validBanksCoherent :
    let ldr := icLoader (cpuICache s.1)
    ∀ (w : Fin 4) (set : BitVec 7) (beat : BitVec 2),
      let tagW := (s.2.icacheTags w).mem set
      let addr64 : BitVec 32 :=
        BitVec.cast (by decide : 20 + 7 + 2 + 3 = 32) (((tagWordAddr tagW ++ set) ++ beat) ++ 0#3)
      let bank64 := (s.2.icacheBanks w).mem (set ++ beat)
      tagWordValid tagW = 1#1 →
      ¬(icLdrValid ldr = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val ∧
        (icLdrLineAddr ldr).extractLsb' 0 7 = set) →
      ∀ (j : Fin 8) (i : Nat) (hi : i < img.size),
        addr64 + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i →
        tagWordError tagW = 0#1 ∧ bank64.extractLsb' (8 * j.val) 8 = img[i].toBitVec
  activeLoaderCoherent :
    let ldr := icLoader (cpuICache s.1)
    icLdrValid ldr = 1#1 →
    icLdrHadError ldr = 0#1 ∧
    ∀ (b : Fin 4), b.val < (icLdrWordIndex ldr).toNat →
      let w : Fin 4 := ⟨(icLdrWayAlloc ldr).toNat, (icLdrWayAlloc ldr).isLt⟩
      let addr64 : BitVec 32 := BitVec.cast (by decide : 27 + 2 + 3 = 32)
        ((icLdrLineAddr ldr ++ BitVec.ofNat 2 b.val) ++ 0#3)
      let bank64 :=
        (s.2.icacheBanks w).mem ((icLdrLineAddr ldr).extractLsb' 0 7 ++ BitVec.ofNat 2 b.val)
      ∀ (j : Fin 8) (i : Nat) (hi : i < img.size),
        addr64 + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i →
        bank64.extractLsb' (8 * j.val) 8 = img[i].toBitVec
  decodeLatchCoherent :
    let _dec := icDecode (cpuICache s.1)
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 → qget(_dec.hitValid) = 1#1 →
    qget(_dec.hitError) = 0#1 ∧
    let decAddr : BitVec 32 :=
      BitVec.cast (by decide : 20 + 12 = 32) (qget(_dec.mmu.tlb.ppn) ++ qget(_dec.mmu.pageOff))
    ∀ (j : Fin 4) (i : Nat) (hi : i < img.size),
      wordAlign32 decAddr + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i →
      qget(_dec.fetchData).extractLsb' (8 * j.val) 8 = img[i].toBitVec

private theorem bv32_eq_bytes_cat (x : BitVec 32) :
    x = x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : j < 8
  · simp [h8]
  · have h8l := Nat.le_of_not_lt h8
    by_cases h16 : j < 16
    · simp [h8, nat_sub_lt j 8 8 h8l h16, Nat.add_sub_of_le h8l]
    · have h16l := Nat.le_of_not_lt h16
      have h8n : ¬(j - 8 < 8) := Nat.not_lt_of_ge (Nat.le_sub_of_add_le h16l)
      by_cases h24 : j < 24
      · simp [h8, h8n, show j - 8 - 8 = j - 16 from Nat.sub_sub j 8 8,
          nat_sub_lt j 16 8 h16l h24, Nat.add_sub_of_le h16l]
      · have h24l := Nat.le_of_not_lt h24
        have h16n : ¬(j - 8 - 8 < 8) := by
          rw [Nat.sub_sub]; exact Nat.not_lt_of_ge (Nat.le_sub_of_add_le h24l)
        have hsub : j - 8 - 8 - 8 = j - 24 := by rw [Nat.sub_sub, Nat.sub_sub]
        simp [h8, h8n, h16n, hsub, nat_sub_lt j 24 8 h24l hj, Nat.add_sub_of_le h24l]

/-- Helper: a valid ICache decode-latch hit over `[baseAddr, baseAddr + img.size)` returns the
exact little-endian 32-bit word `codeMem.readWord32 pc`. -/
theorem icacheCodeCoherent_decodeWord_eq
    {img : ByteArray} {baseAddr pc : BitVec 32} {s : CoreBridge.CoreWithRams} {codeMem : PhysMem}
    (hCoh : ICacheCodeCoherent img baseAddr s) (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hS2V : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1)
    (hHit : qget((icDecode (cpuICache s.1)) .hitValid) = 1#1)
    (hAddr : BitVec.cast (by decide : 20 + 12 = 32)
        (qget((icDecode (cpuICache s.1)) .mmu.tlb.ppn) ++
         qget((icDecode (cpuICache s.1)) .mmu.pageOff)) = pc)
    (hAligned : pc.toNat % 4 = 0)
    (hInImg : ∀ k < 4, ∃ i, ∃ (_ : i < img.size),
      pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 i) :
    qget((icDecode (cpuICache s.1)) .fetchData) = codeMem.readWord32 pc := by
  have hDec := (hCoh.decodeLatchCoherent hS2V hHit).2
  have hByte : ∀ k : Fin 4, qget((icDecode (cpuICache s.1)) .fetchData).extractLsb' (8 * k.val) 8 =
      codeMem (pc + BitVec.ofNat 32 k.val) := fun k => by
    obtain ⟨i, hi, hEq⟩ := hInImg k.val k.isLt
    rw [hDec k i hi (by rw [hAddr, wordAlign32_of_aligned pc hAligned]; exact hEq), hEq, hImg i hi]
  have hb0 := hByte ⟨0, by decide⟩; simp only [Nat.mul_zero, BitVec.add_zero] at hb0
  unfold PhysMem.readWord32
  rw [← hByte ⟨3, by decide⟩, ← hByte ⟨2, by decide⟩, ← hByte ⟨1, by decide⟩, ← hb0]
  exact bv32_eq_bytes_cat _

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Write-Through DCache & Write-Buffer Memory Coherence (`DCacheMemCoherent`):**
Every valid cached M2 word (outside active refills), every already-filled word of an active M2
refill, and every buffered write in `DbusAxi.{s2m, m2s}` agree with `mem` and target `M2`
(with full-word mask `0xF#4` when `allStoresFullWord = true`). -/
structure DCacheMemCoherent (s : CoreBridge.CoreWithRams) (mem : PhysMem)
    (allStoresFullWord : Bool := false) : Prop where
  validDataCoherent :
    let c := dcCtrl (cpuDCache s.1)
    let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
    ∀ (w : Fin 4) (set : BitVec 7) (wordOff : BitVec 3),
      let tagW := (s.2.dcacheTags w).mem set
      let addr32 : BitVec 32 := BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
        (((tagWordAddr tagW ++ set) ++ wordOff) ++ 0#2)
      tagWordValid tagW = 1#1 → InM2Addr addr32 →
      ¬(dcCtrlLoaderValid c = 1#1 ∧ (dcCtrlLoaderWays c).extractLsb' w.val 1 = 1#1 ∧
        sBPhys.extractLsb' 5 7 = set) →
      tagWordError tagW = 0#1 ∧ (s.2.dcacheData w).mem (set ++ wordOff) = mem.readWord32 addr32
  activeLoaderCoherent :
    let c := dcCtrl (cpuDCache s.1)
    let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
    dcCtrlLoaderValid c = 1#1 → InM2Addr sBPhys →
    dcCtrlLoaderError c = 0#1 ∧
    ∀ (w : Fin 4) (b : Fin 8),
      (dcCtrlLoaderWays c).extractLsb' w.val 1 = 1#1 → b.val < (dcCtrlLoaderCounter c).toNat →
      let addr32 : BitVec 32 := BitVec.cast (by decide : 27 + 3 + 2 = 32)
        ((sBPhys.extractLsb' 5 27 ++ BitVec.ofNat 3 b.val) ++ 0#2)
      (s.2.dcacheData w).mem (sBPhys.extractLsb' 5 7 ++ BitVec.ofNat 3 b.val) =
        mem.readWord32 addr32
  s2mWriteInM2 :
    let axi := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
    axi.s2m.valid = 1#1 → axi.s2m.payload.wr = 1#1 →
    InM2Addr axi.s2m.payload.address ∧ (allStoresFullWord = true → axi.s2m.payload.mask = 0xF#4)
  m2sWriteInM2 :
    let axi := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
    axi.m2s.valid = 1#1 → axi.m2s.payload.wr = 1#1 →
    InM2Addr axi.m2s.payload.address ∧ (allStoresFullWord = true → axi.m2s.payload.mask = 0xF#4)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Clean Empty-Pipeline Post-Flush Core Entry State (`Bao1xCleanCoreEntry`):** -/
structure Bao1xCleanCoreEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (pc0 : BitVec 32) : Prop where
  exInvalid      : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1
  memInvalid     : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 0#1
  wbInvalid      : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1
  wbBufInvalid   : (RegFile.RegFileStateRec.ofQ (cpuRegFile s.1)).wbBuf.valid = 0#1
  divIdle        : (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divDone = 0#1 ∧
                   (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).counter = 0#6
  fetchPipeEmpty : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 0#1 ∧
                   (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1
  loadersIdle    : icLdrValid (icLoader (cpuICache s.1)) = 0#1 ∧
                   dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 0#1
  bareMMode      : CoreBareMModeInv s
  icacheCoherent : ICacheCodeCoherent img baseAddr s
  dcacheCoherent : DCacheMemCoherent s (applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem)
  dbusAxiIdle    : let axi := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
                   axi.s2m.valid = 0#1 ∧ axi.m2s.valid = 0#1 ∧
                   axi.pendingWrites = 0#3 ∧ axi.inBurst = 0#1 ∧ axi.rsp.valid = 0#1
  busEnvIdle     : env.burstActive = false ∧ env.awPending = false ∧
                   env.rValid = 0#1 ∧ env.bValid = 0#1
  decodePcEq     : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = pc0
  fetchPcEq      : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg = pc0
  codeMemHasImg  : PhysMemHasBytes env.codeMem baseAddr img

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Clean Entry State for 3-Clock-Domain `Core.qVexRiscvCore` (`Bao1xCleanVexEntry`):** -/
structure Bao1xCleanVexEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreInv.CoreWithRams Core.VexCoreState.interp) (env : Bao1xBusEnvState)
    (pc0 : BitVec 32) : Prop where
  coreClean        : Bao1xCleanCoreEntry img baseAddr (qget(s.1 .cpuAclk), s.2) env pc0
  debugIdle        : DebugAclkIdle qget(s.1 .debugAclk)
  jtagCdcQuiescent :
    qget(s.1 .jtagTckPos.flowCcSrc.target) = qget(s.1 .debugAclk.jtagAclk.flowCcDst.buf0)

/-- Idle predicate for `CramAxiSoc`'s `AxiFabric` crossbar (`754` FF) and `M0`/`M1` adapters. -/
@[expose] def CramAxiSocFabricIdle (soc : CramAxiSocState.interp) : Prop :=
  let _rd := qget(soc.crossbar.rd); let _wr := qget(soc.crossbar.wr)
  let _ad0 := qget(soc.adapter0); let _ad1 := qget(soc.adapter1)
  (qget(_rd.addr.ctrl.state) = 0#1 ∧ qget(_rd.addr.ctrl.sAready) = 0#1 ∧
   qget(_rd.addr.ctrl.mAvalid) = 0#1 ∧ qget(_rd.addr.ctrl.mDecerr) = 0#1 ∧
   qget(_rd.addr.ctrl.mRcValid) = 0#1 ∧ qget(_rd.addr.track.transCount) = 0#5 ∧
   qget(_rd.rArb.grant) = 0#4 ∧ qget(_rd.rArb.grantValid) = 0#1 ∧ qget(_rd.decerr.rvalid) = 0#1 ∧
   ∀ k : Fin 3, let _m := qvecGet qget(_rd.masters) k
     qget(_m.tc) = 0#3 ∧ qget(_m.arb.grant) = 0#1 ∧ qget(_m.arb.grantValid) = 0#1 ∧
     qget(_m.ar.mValid) = 0#1) ∧
  (qget(_wr.addr.ctrl.state) = 0#1 ∧ qget(_wr.addr.ctrl.sAready) = 0#1 ∧
   qget(_wr.addr.ctrl.mAvalid) = 0#1 ∧ qget(_wr.addr.ctrl.mDecerr) = 0#1 ∧
   qget(_wr.addr.ctrl.mRcValid) = 0#1 ∧ qget(_wr.addr.track.transCount) = 0#5 ∧
   qget(_wr.mWcValid) = 0#1 ∧ qget(_wr.bArb.grant) = 0#4 ∧ qget(_wr.bArb.grantValid) = 0#1 ∧
   qget(_wr.s0.wDrop) = 0#1 ∧ qget(_wr.s0.wSelectValid) = 0#1 ∧
   qget(_wr.s0.decerrBvalid) = 0#1 ∧
   ∀ k : Fin 3, let _m := qvecGet qget(_wr.masters) k
     qget(_m.own.transCount) = 0#3 ∧ qget(_m.own.wSelectNew) = 1#1 ∧
     qget(_m.own.wSelectValid) = 0#1 ∧ qget(_m.arb.grant) = 0#1 ∧ qget(_m.arb.grantValid) = 0#1 ∧
     qget(_m.aw.mValid) = 0#1 ∧ qget(_m.w.main.valid) = 0#1 ∧ qget(_m.w.temp.valid) = 0#1) ∧
  (qget(_ad0.rd.state) = 0#1 ∧ qget(_ad0.rd.sR.rvalid) = 0#1 ∧ qget(_ad0.rd.mAr.valid) = 0#1 ∧
   qget(_ad0.wr.state) = AdapterWrFsm.idle.toQ ∧ qget(_ad0.wr.sOut.bvalid) = 0#1 ∧
   qget(_ad0.wr.mAw.valid) = 0#1 ∧ qget(_ad0.wr.mW.valid) = 0#1) ∧
  (qget(_ad1.rd.state) = 0#1 ∧ qget(_ad1.rd.sR.rvalid) = 0#1 ∧ qget(_ad1.rd.mAr.valid) = 0#1 ∧
   qget(_ad1.wr.state) = AdapterWrFsm.idle.toQ ∧ qget(_ad1.wr.sOut.bvalid) = 0#1 ∧
   qget(_ad1.wr.mAw.valid) = 0#1 ∧ qget(_ad1.wr.mW.valid) = 0#1)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Clean Whole-Chip Entry State (`Bao1xCleanChipEntry`):**
Lifts `Bao1xCleanVexEntry` to `Baochip1xState.interp × ChipRams18` (`11,548` FF + `18` SRAMs). -/
structure Bao1xCleanChipEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : Baochip1xState.interp × ChipRams18) (env : Bao1xBusEnvState) (pc0 : BitVec 32) : Prop where
  vexClean           : Bao1xCleanVexEntry img baseAddr (qget(s.1 .vexCore), s.2.cache) env pc0
  socFabricIdle      : CramAxiSocFabricIdle qget(s.1 .soc)
  debugResetSyncIdle : qget(s.1 .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ())

/-! ## 2. Ghost-Queue Pipeline Architecture & Stage-Trace Correspondence -/

/-- Architectural register write updating `rd` with `val` while preserving `x0 = 0#32`. -/
@[expose] def regFileWrite (regs : Fin 32 → BitVec 32) (rd : Fin 32) (val : BitVec 32) :
    Fin 32 → BitVec 32 :=
  fun r => if r = rd ∧ rd.val ≠ 0 then val else regs r

theorem regFileWrite_x0 (regs : Fin 32 → BitVec 32) (val : BitVec 32) :
    regFileWrite regs ⟨0, by decide⟩ val = regs := by
  funext r; simp [regFileWrite]

/-- Pure Kraken-free bare-M-mode non-trapping 32-bit RV32IM instruction predicate on live
`DecodeSpecs.rv32DecodeEval`. -/
@[expose] def IsBareMModeRv32imInst (inst : BitVec 32) : Prop :=
  let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
  let c := d.ctrl
  inst.extractLsb' 0 2 = 3#2 ∧ d.legal = 1#1 ∧ c.isCsr = 0#1 ∧ c.isAes = 0#1 ∧
  (c.memEn = 1#1 → c.memLrsc = 0#1 ∧ c.memAmo = 0#1) ∧ c.memMgmt = 0#1 ∧ c.isSfenceVma = 0#1 ∧
  c.isSfenceVma2 = 0#1 ∧ c.envCtrl = .none ∧ DecodeSpecs.isFenceI inst = 0#1

/-- BTFN Decode-stage speculative next-PC prediction matching `Core.stepCpuAclk`. -/
@[expose] def btfnPredNextPc (pc inst : BitVec 32) : BitVec 32 :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  let instHi := inst.extractLsb' 7 25
  if c.predBranched = 1#1 then
    let immJ := (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp
    let immB := (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp
    pc + (if c.branchCtrl = .jal then immJ else immB)
  else pc + 4#32

/-- **Pure Kraken-Free Live Bao1x Quartz Datapath Execution Relation (`InstExecMatchesDatapath`):**
Relates `(pc, inst, regs, mem)` to `(rd, wbData, nextPc, mem')` purely in terms of Bao1x's live
Quartz datapath (`rv32DecodeEval`, `srcPluginFn`, `intAluFn`, `branchUnitFn`, `shiftStage1Fn`/`2`
via `memResultMuxFn`, `mul3StageEval`, `divRun`, `lsuIsMisalignedMod`, `lsuLoadFormatMod`,
`lsuStoreAlignMod`, `lsuByteMaskMod`) — ZERO `Kraken` imports! -/
@[expose] def InstExecMatchesDatapath (pc inst : BitVec 32)
    (regs : Fin 32 → BitVec 32) (mem : PhysMem)
    (rd : Fin 32) (wbData nextPc : BitVec 32) (mem' : PhysMem) : Prop :=
  IsBareMModeRv32imInst inst ∧
  let c      := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  let rs1    := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
  let rs2    := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
  let rdIdx  : Fin 32 := ⟨(inst.extractLsb' 7 5).toNat, (inst.extractLsb' 7 5).isLt⟩
  let instHi := inst.extractLsb' 7 25
  let f3     := inst.extractLsb' 12 3
  let srcOut := evalQFns AluBranchShift.srcPluginFn
    (0#1, rs1, rs2, pc, instHi, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
     c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let aluOut := evalQFns AluBranchShift.intAluFn (c.aluCtrl.toQ, c.aluBwCtrl.toQ, srcOut, ())
  let brOut  := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
    (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
  let sh1    := evalQFns AluBranchShift.shiftStage1Fn
    (({ shCtrl := c.shiftCtrl, src1 := srcOut.1, shamt := srcOut.2.1.extractLsb' 0 5 } :
        AluBranchShift.ShiftStage1In)).toQ
  let divRes := DatapathIsaSpecs.divRun (inst.extractLsb' 13 1) c.isRs1Signed rs1 rs2
  let memOut := evalQFns AluBranchShift.memResultMuxFn
    (({ memValid := 1#1, shCtrl := c.shiftCtrl, isDiv := c.isDiv, isCsr := 0#1,
        shiftRight := sh1, exRfData := aluOut, divResult := divRes, csrRead := 0#32 } :
        AluBranchShift.MemResultMuxIn)).toQ
  let mulRes := Rv32DatapathRef.mul3StageEval (MulOp.ofQ (inst.extractLsb' 12 2)) rs1 rs2
  if c.memEn = 1#1 then
    let effAddr  := srcOut.2.2.1
    let wordAddr := wordAlign32 effAddr
    let vaLo2    := effAddr.extractLsb' 0 2
    let lsuSize  := f3.extractLsb' 0 2
    Lsu.lsuIsMisalignedMod.eval (vaLo2, lsuSize, ()) = 0#1 ∧ InM2Addr effAddr ∧
    nextPc = pc + 4#32 ∧
    (if c.memWr = 1#1 then
      rd = ⟨0, by decide⟩ ∧
      mem' = mem.writeMasked32 wordAddr
        (Lsu.lsuStoreAlignMod.eval (lsuSize, rs2, ()))
        (Lsu.lsuByteMaskMod.eval (vaLo2, lsuSize, ()))
    else
      rd = (if c.rfWe = 1#1 then rdIdx else ⟨0, by decide⟩) ∧
      wbData = Lsu.lsuLoadFormatMod.eval (mem.readWord32 wordAddr, vaLo2, f3, ()) ∧ mem' = mem)
  else
    rd = (if c.rfWe = 1#1 then rdIdx else ⟨0, by decide⟩) ∧
    wbData = (if c.isMul = 1#1 then mulRes else memOut) ∧
    nextPc = (if brOut.branchDo = 1#1 then (brOut.targetPcHi ++ 0#1).cast (by decide)
              else pc + 4#32) ∧
    mem' = mem

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Ghost entry tracking an in-flight instruction at `ex`, `mem`, or `wb`. -/
structure StageGhostEntry where
  pc : BitVec 32
  inst : BitVec 32
  rs1Val : BitVec 32
  rs2Val : BitVec 32
  wbData : BitVec 32
  nextPc : BitVec 32
  isStore : Bool
  storeAddr : BitVec 32
  storeData : BitVec 32
  deriving DecidableEq, Repr

@[expose] def StageGhostEntry.decoded (e : StageGhostEntry) : Decode.Rv32DecodedRec :=
  Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)
@[expose] def StageGhostEntry.ctrl (e : StageGhostEntry) : Decode.DecodedCtrlRec := e.decoded.ctrl
@[expose] def StageGhostEntry.rd (e : StageGhostEntry) : Fin 32 :=
  if e.ctrl.rfWe = 1#1 then ⟨(e.inst.extractLsb' 7 5).toNat, (e.inst.extractLsb' 7 5).isLt⟩
  else ⟨0, by decide⟩
@[expose] def StageGhostEntry.storeMask (e : StageGhostEntry) : BitVec 4 :=
  Lsu.lsuByteMaskMod.eval (e.storeAddr.extractLsb' 0 2, e.inst.extractLsb' 12 2, ())
@[expose] def StageGhostEntry.applyRegs (e : StageGhostEntry) (regs : Fin 32 → BitVec 32) :
    Fin 32 → BitVec 32 := regFileWrite regs e.rd e.wbData
@[expose] def StageGhostEntry.applyMem (e : StageGhostEntry) (mem : PhysMem) : PhysMem :=
  if e.isStore then mem.writeMasked32 (wordAlign32 e.storeAddr) e.storeData e.storeMask else mem

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Ghost-queue snapshot across `wb`, `mem`, `ex` anchored at `(archReg0, archMem0)`. -/
structure PipeGhost where
  exG : Option StageGhostEntry
  memG : Option StageGhostEntry
  wbG : Option StageGhostEntry
  archReg0 : Fin 32 → BitVec 32
  archMem0 : PhysMem

@[expose] def PipeGhost.archReg1 (g : PipeGhost) : Fin 32 → BitVec 32 :=
  g.wbG.elim g.archReg0 (·.applyRegs g.archReg0)
@[expose] def PipeGhost.archMem1 (g : PipeGhost) : PhysMem :=
  g.wbG.elim g.archMem0 (·.applyMem g.archMem0)
@[expose] def PipeGhost.archReg2 (g : PipeGhost) : Fin 32 → BitVec 32 :=
  g.memG.elim g.archReg1 (·.applyRegs g.archReg1)
@[expose] def PipeGhost.archMem2 (g : PipeGhost) : PhysMem :=
  g.memG.elim g.archMem1 (·.applyMem g.archMem1)
@[expose] def PipeGhost.archReg3 (g : PipeGhost) : Fin 32 → BitVec 32 :=
  g.exG.elim g.archReg2 (·.applyRegs g.archReg2)
@[expose] def PipeGhost.archMem3 (g : PipeGhost) : PhysMem :=
  g.exG.elim g.archMem2 (·.applyMem g.archMem2)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Hardware-to-ghost correspondence for an in-flight instruction at `WriteBack` (`wb`). -/
structure WbStageSpec (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (w : StageGhostEntry) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem) : Prop where
  fetchedCode   : env.codeMem.readWord32 w.pc = w.inst
  pcAligned     : w.pc.extractLsb' 0 2 = 0#2
  nextPcAligned : w.nextPc.extractLsb' 0 2 = 0#2
  rs1Match      : w.rs1Val = regs0 ⟨(w.inst.extractLsb' 15 5).toNat, (w.inst.extractLsb' 15 5).isLt⟩
  rs2Match      : w.rs2Val = regs0 ⟨(w.inst.extractLsb' 20 5).toNat, (w.inst.extractLsb' 20 5).isLt⟩
  isStoreDef    : w.isStore = (w.ctrl.memEn == 1#1 && w.ctrl.memWr == 1#1)
  execMatch     : InstExecMatchesDatapath w.pc w.inst regs0 mem0 w.rd w.wbData w.nextPc
                    (w.applyMem mem0)
  pcMatch       : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.pc = w.pc
  funct3Match   : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.inst.funct3 =
                    w.inst.extractLsb' 12 3
  rdMatch       : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.inst.rd =
                    w.inst.extractLsb' 7 5
  ctrlMatch     : let wc := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl
                  wc.envCtrl = EnvCtrl.none.toQ ∧ wc.isAes = 0#1 ∧ wc.isMul = w.ctrl.isMul ∧
                  wc.memEn = w.ctrl.memEn ∧ (w.ctrl.memEn = 1#1 → wc.memLrsc = 0#1) ∧
                  wc.memWr = w.ctrl.memWr ∧ wc.rfWe = w.ctrl.rfWe
  mulDataMatch  : w.ctrl.isMul = 1#1 → w.ctrl.memEn = 0#1 ∧
                  evalQFns MulDiv.mulWbResultFn (w.inst.extractLsb' 12 2,
                    qget((cpuMulDiv s.1) .mulWb.mulLow),
                    qget((cpuMulDiv s.1) .mulWb.mulHH), ()) = w.wbData
  aluDataMatch  : w.ctrl.memEn = 0#1 → w.ctrl.isMul = 0#1 →
                  (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.rfData = w.wbData
  memStageBMatch :
    w.ctrl.memEn = 1#1 →
    let wb := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb
    let dc := DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, w.rs1Val, w.rs2Val, w.pc, w.inst.extractLsb' 7 25, w.ctrl.src1Ctrl.toQ,
       w.ctrl.src2Ctrl.toQ, w.ctrl.src2ForceZero, w.ctrl.srcLessUns, w.ctrl.srcUseSubLess, ())
    w.ctrl.isMul = 0#1 ∧ w.storeAddr = srcOut.2.2.1 ∧ wb.rfData = w.storeAddr ∧
    dc.stageBMmu.physicalAddress = w.storeAddr ∧ dc.stageBMmu.isIoAccess = 0#1 ∧
    dc.stageBMmu.isPaging = 0#1 ∧ dc.stageBMmu.allowRead = 1#1 ∧ dc.stageBMmu.allowWrite = 1#1 ∧
    dc.stageBMmu.exception = 0#1 ∧ dc.stageBMmu.refilling = 0#1 ∧
    dc.stageB.req.wr = w.ctrl.memWr ∧ dc.stageB.req.size = w.inst.extractLsb' 12 2 ∧
    dc.stageB.req.isLrsc = 0#1 ∧ dc.stageB.req.isAmo = 0#1 ∧ dc.stageB.unaligned = 0#1 ∧
    dc.stageB.mask = w.storeMask ∧ (dc.stageB.waysHits &&& dc.stageB.tagErrs) = 0#4 ∧
    (w.ctrl.memWr = 1#1 → w.ctrl.rfWe = 0#1 ∧
      w.storeData = Lsu.lsuStoreAlignMod.eval (w.inst.extractLsb' 12 2, w.rs2Val, ()) ∧
      wb.storeData = w.storeData ∧ dc.ctrl.loaderValid = 0#1) ∧
    (w.ctrl.memWr = 0#1 → dc.stageB.waysHits ≠ 0#4 →
      (dc.stageB.collisions &&& dc.stageB.waysHits) = 0#4 →
      (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn) (t := .bits 32)
        (.const dc.stageB.waysHits) (.const dc.stageB.ways)).interp =
        mem0.readWord32 (wordAlign32 w.storeAddr))

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Hardware-to-ghost correspondence for an in-flight instruction at `Memory` (`mem`). -/
structure MemStageSpec (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (m : StageGhostEntry) (regs1 : Fin 32 → BitVec 32) (mem1 : PhysMem) : Prop where
  fetchedCode   : env.codeMem.readWord32 m.pc = m.inst
  pcAligned     : m.pc.extractLsb' 0 2 = 0#2
  nextPcAligned : m.nextPc.extractLsb' 0 2 = 0#2
  rs1Match      : m.rs1Val = regs1 ⟨(m.inst.extractLsb' 15 5).toNat, (m.inst.extractLsb' 15 5).isLt⟩
  rs2Match      : m.rs2Val = regs1 ⟨(m.inst.extractLsb' 20 5).toNat, (m.inst.extractLsb' 20 5).isLt⟩
  isStoreDef    : m.isStore = (m.ctrl.memEn == 1#1 && m.ctrl.memWr == 1#1)
  execMatch     : InstExecMatchesDatapath m.pc m.inst regs1 mem1 m.rd m.wbData m.nextPc
                    (m.applyMem mem1)
  stageMatch    :
    let ms := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    let instHi := m.inst.extractLsb' 7 25
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, m.rs1Val, m.rs2Val, m.pc, instHi, m.ctrl.src1Ctrl.toQ, m.ctrl.src2Ctrl.toQ,
       m.ctrl.src2ForceZero, m.ctrl.srcLessUns, m.ctrl.srcUseSubLess, ())
    let aluOut := evalQFns AluBranchShift.intAluFn
      (m.ctrl.aluCtrl.toQ, m.ctrl.aluBwCtrl.toQ, srcOut, ())
    let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (m.ctrl.branchCtrl.toQ, m.ctrl.predBranched, 0#1, m.rs1Val,
       m.pc.extractLsb' 1 31, instHi, srcOut, ()))
    let sh1 := evalQFns AluBranchShift.shiftStage1Fn
      (({ shCtrl := m.ctrl.shiftCtrl, src1 := srcOut.1,
          shamt := srcOut.2.1.extractLsb' 0 5 } : AluBranchShift.ShiftStage1In)).toQ
    ms.pc = m.pc ∧ ms.inst.funct3 = m.inst.extractLsb' 12 3 ∧ ms.inst.rd = m.inst.extractLsb' 7 5 ∧
    ms.ctrl.wb.envCtrl = EnvCtrl.none.toQ ∧ ms.ctrl.wb.isAes = 0#1 ∧
    ms.ctrl.wb.isMul = m.ctrl.isMul ∧ ms.ctrl.wb.memEn = m.ctrl.memEn ∧
    (m.ctrl.memEn = 1#1 → ms.ctrl.wb.memLrsc = 0#1) ∧
    ms.ctrl.wb.memWr = m.ctrl.memWr ∧ ms.ctrl.wb.rfWe = m.ctrl.rfWe ∧
    ms.ctrl.bypMem = m.ctrl.bypMem ∧ ms.ctrl.isCsr = 0#1 ∧ ms.ctrl.isDiv = m.ctrl.isDiv ∧
    ms.ctrl.shiftCtrl = m.ctrl.shiftCtrl.toQ ∧
    ((DecodeSpecs.rv32DecodeEval m.inst).2.1 = 1#1 → ms.rs1 = m.rs1Val) ∧ ms.rfData = aluOut ∧
    ((DecodeSpecs.rv32DecodeEval m.inst).2.2.1 = 1#1 →
      ms.storeData = Lsu.lsuStoreAlignMod.eval (m.inst.extractLsb' 12 2, m.rs2Val, ())) ∧
    ms.shiftRight = sh1 ∧ ms.branchDo = brOut.branchDo ∧ ms.branchCalcHi31 = brOut.targetPcHi ∧
    (ms.branchDo = 1#1 →
      BitVec.cast (by decide : 31 + 1 = 32) (ms.branchCalcHi31 ++ 0#1) = m.nextPc)
  mulStage1Match :
    m.ctrl.isMul = 1#1 → ∃ s1Init : MulDiv.MulStage1State.qtype.interp,
      qget((cpuMulDiv s.1) .mulStage1) = (MulDiv.mulStage1Next (var := QType.interp)
        (fn := QType.interpFn) (.const 0#1) (.const (m.inst.extractLsb' 12 2))
        (.const m.rs1Val) (.const m.rs2Val) (.const s1Init)).interp
  divDoneMatch :
    m.ctrl.isDiv = 1#1 → (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divDone = 1#1 →
    (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divResult = m.wbData

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Hardware-to-ghost correspondence for `Execute` (`ex`), accounting for BTFN speculation. -/
structure ExStageSpec (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (e : StageGhostEntry) (regs2 : Fin 32 → BitVec 32) (mem2 : PhysMem)
    (isSpeculative : Bool) : Prop where
  fetchedCode  : env.codeMem.readWord32 e.pc = e.inst
  pcAligned    : e.pc.extractLsb' 0 2 = 0#2
  stageMatch   :
    let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
    let dec := DecodeSpecs.rv32DecodeEval e.inst
    ex.pc = e.pc ∧ ex.inst = e.inst ∧ ex.isRvc = 0#1 ∧
    ex.ctrl = StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const dec.2.2.2.1)
      (.const 0#1)).interp ∧
    (dec.2.1 = 1#1 → ex.rs1 = e.rs1Val) ∧
    (dec.2.2.1 = 1#1 → ex.rs2 = e.rs2Val)
  nonSpecMatch :
    isSpeculative = false →
    e.nextPc.extractLsb' 0 2 = 0#2 ∧
    e.rs1Val = regs2 ⟨(e.inst.extractLsb' 15 5).toNat, (e.inst.extractLsb' 15 5).isLt⟩ ∧
    e.rs2Val = regs2 ⟨(e.inst.extractLsb' 20 5).toNat, (e.inst.extractLsb' 20 5).isLt⟩ ∧
    e.isStore = (e.ctrl.memEn == 1#1 && e.ctrl.memWr == 1#1) ∧
    InstExecMatchesDatapath e.pc e.inst regs2 mem2 e.rd e.wbData e.nextPc (e.applyMem mem2)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Sequential PC-chain correspondence across `(wbG, memG, exG, decodePc)`. -/
structure PipePcChainInv (s : CoreBridge.CoreWithRams) (g : PipeGhost) : Prop where
  wbToNext :
    ∀ w, g.wbG = some w →
      match g.memG, g.exG with
      | some m, _      => m.pc = w.nextPc
      | none,   some e => e.pc = w.nextPc
      | none,   none   => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = w.nextPc
  memToNext :
    ∀ m, g.memG = some m → (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 →
      match g.exG with
      | some e => e.pc = m.nextPc
      | none   => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = m.nextPc
  exToDec :
    ∀ e, g.exG = some e →
      ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) →
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = btfnPredNextPc e.pc e.inst

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Combined stage-trace specification across `wb`, `mem`, `ex`, and the PC chain. -/
structure PipeStageSpec (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (g : PipeGhost) : Prop where
  wbSpec  : ∀ w, g.wbG = some w → WbStageSpec s env w g.archReg0 g.archMem0
  memSpec : ∀ m, g.memG = some m → MemStageSpec s env m g.archReg1 g.archMem1
  exSpec  : ∀ e, g.exG = some e →
              let isSpec : Bool :=
                ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
                ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)
              ExStageSpec s env e g.archReg2 g.archMem2 isSpec
  pcChain : PipePcChainInv s g

@[expose] def ghostOldestPc (s : CoreBridge.CoreWithRams) (g : PipeGhost) : BitVec 32 :=
  match g.wbG, g.memG, g.exG with
  | some w, _, _ => w.pc | none, some m, _ => m.pc | none, none, some e => e.pc
  | none, none, none => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Full Pipeline Ghost-Queue Invariant (`PipeGhostInv`):** -/
structure PipeGhostInv (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (g : PipeGhost) : Prop where
  bareMMode      : CoreBareMModeInv s
  icacheCoherent : ICacheCodeCoherent img baseAddr s
  dcacheCoherent : DCacheMemCoherent s (applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem)
  codeMemHasImg  : PhysMemHasBytes env.codeMem baseAddr img
  awPendingFalse : env.awPending = false
  archReg0Eq     : g.archReg0 = qvecGet (cpuRegFile s.1).2.2.1
  archMem0Eq     : g.archMem0 = applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem
  wbPresence     : g.wbG.isSome ↔ (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 1#1
  memPresence    : g.memG.isSome ↔
                   (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1
  exPresence     : g.exG.isSome ↔ (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 1#1
  stageSpec      : PipeStageSpec s env g
  absPcEq        : absPc s.1 = ghostOldestPc s g

private theorem absPc_bv1_ite (a b c : BitVec 1) (w m e d : BitVec 32) :
    (if (a != 0#1) = true then w else if (b != 0#1) = true then m
     else if (c != 0#1) = true then e else d) =
    (if a = 1#1 then w else if b = 1#1 then m else if c = 1#1 then e else d) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;>
  rcases bv1_cases c with rfl | rfl <;> rfl

theorem absPc_of_zeroExc (st : CpuAclkState.interp)
    (hHad : qget((cpuCsrTrap st) .micro.excPipe.hadException) = 0#1)
    (hExc : qget((cpuCsrTrap st) .micro.excPipe.excValids) = 0#4) :
    let p := StageRegs.PipeStagesStateRec.ofQ (cpuStages st)
    absPc st =
      if p.wb.valid = 1#1 then p.wb.pc else if p.mem.valid = 1#1 then p.mem.pc
      else if p.ex.valid = 1#1 then p.ex.pc
      else (Fetch.DecompStateRec.ofQ (cpuDecomp st)).decodePc := by
  have h1 : (pipePcSnapshotOf st).hadException = false := by
    change (qget((cpuCsrTrap st) .micro.excPipe.hadException) != 0#1) = false; rw [hHad]; rfl
  have h2 : (pipePcSnapshotOf st).excValids = 0#4 := hExc
  unfold absPc absPcFromPipe; rw [h1, h2]
  simp only [BitVec.getLsbD_zero, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact absPc_bv1_ite _ _ _ _ _ _ _

theorem absPc_of_bareMMode (s : CoreBridge.CoreWithRams) (hBare : CoreBareMModeInv s) :
    let st := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
    absPc s.1 =
      if st.wb.valid = 1#1 then st.wb.pc else if st.mem.valid = 1#1 then st.mem.pc
      else if st.ex.valid = 1#1 then st.ex.pc
      else (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc :=
  absPc_of_zeroExc s.1 hBare.hadExcZero hBare.excValidsZero

/-- **Clean Entry Establishes `PipeGhostInv` (`pipeGhostInv_of_cleanEntry`):** -/
theorem pipeGhostInv_of_cleanEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (pc0 : BitVec 32)
    (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0) :
    ∃ g : PipeGhost, PipeGhostInv img baseAddr s env g ∧
      g.wbG = none ∧ g.memG = none ∧ g.exG = none ∧ absPc s.1 = pc0 := by
  let g : PipeGhost :=
    { exG := none, memG := none, wbG := none,
      archReg0 := qvecGet (cpuRegFile s.1).2.2.1,
      archMem0 := applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem }
  have hAbs : absPc s.1 = pc0 := by
    rw [absPc_of_bareMMode s hClean.bareMMode]
    simp [hClean.wbInvalid, hClean.memInvalid, hClean.exInvalid, hClean.decodePcEq]
  exact ⟨g,
    { bareMMode := hClean.bareMMode, icacheCoherent := hClean.icacheCoherent,
      dcacheCoherent := hClean.dcacheCoherent, codeMemHasImg := hClean.codeMemHasImg,
      awPendingFalse := hClean.busEnvIdle.2.1, archReg0Eq := rfl, archMem0Eq := rfl,
      wbPresence := by simp [g, hClean.wbInvalid],
      memPresence := by simp [g, hClean.memInvalid],
      exPresence := by simp [g, hClean.exInvalid],
      stageSpec :=
        { wbSpec := fun _ h => by simp [g] at h,
          memSpec := fun _ h => by simp [g] at h,
          exSpec := fun _ h => by simp [g] at h,
          pcChain :=
            { wbToNext := fun _ h => by simp [g] at h,
              memToNext := fun _ h => by simp [g] at h,
              exToDec := fun _ h => by simp [g] at h } },
      absPcEq := by rw [hAbs]; simp [ghostOldestPc, g, hClean.decodePcEq] },
    rfl, rfl, rfl, hAbs⟩

/-! ## 3. Closed-Loop Bus Step Relations & Live Unit Preservation Lemmas -/

@[expose] def feedRamsToVexCore (rams : CacheRams16) (inp : Core.VexCoreIn.interp) :
    Core.VexCoreIn.interp :=
  qupd(inp with sramRd :=
    (qvec4OfFn (fun w => (rams.icacheBanks w).rdReg),
     qvec4OfFn (fun w => (rams.icacheTags w).rdReg),
     (qvec4OfFn (fun w => (rams.dcacheData w).rdReg),
      qvec4OfFn (fun w => (rams.dcacheTags w).rdReg), ()), ()))

@[expose] def VexCoreWithRamsStep (s : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (inp : Core.VexCoreIn.interp) (s' : CoreInv.CoreWithRams Core.VexCoreState.interp) : Prop :=
  CoreInv.CoreWithRamsStep Core.qVexRiscvCore.stepFn feedRamsToVexCore
    CoreBridge.projCmdsFromCoreOut s inp s'

/-- Single-cycle closed-loop transition coupling `CoreBridge.CoreWithRamsStep` with
`Bao1xBusEnvStep` on `busCmdOfCoreOut`. -/
@[expose] def CoreBusStep (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (s' : CoreBridge.CoreWithRams) (env' : Bao1xBusEnvState) : Prop :=
  let effIn := feedCoreBusEnv env inp
  CoreBridge.CoreWithRamsStep s effIn s' ∧
  Bao1xBusEnvStep (busCmdOfCoreOut (CoreBridge.cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 effIn)).2)
    env env'

/-- Single-cycle closed-loop transition coupling `Core.qVexRiscvCore ⊗ CacheRams16` with
`Bao1xBusEnvStep` on `busCmdOfCoreOut`. -/
@[expose] def VexCoreBusStep (s : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Bao1xBusEnvState)
    (inp : Core.VexCoreIn.interp) (s' : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env' : Bao1xBusEnvState) : Prop :=
  let effIn := feedVexCoreBusEnv env inp
  VexCoreWithRamsStep s effIn s' ∧
  Bao1xBusEnvStep (busCmdOfCoreOut (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 effIn)).2)
    env env'

theorem CoreBusStep.exists_next (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) : ∃ s' env', CoreBusStep s env inp s' env' := by
  obtain ⟨s', hs'⟩ := coreWithRamsStep_exists_next s (feedCoreBusEnv env inp)
  obtain ⟨env', henv'⟩ := Bao1xBusEnvStep.exists_next
    (busCmdOfCoreOut
      (CoreBridge.cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).2) env
  exact ⟨s', env', hs', henv'⟩

theorem VexCoreBusStep.exists_next (s : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Bao1xBusEnvState) (inp : Core.VexCoreIn.interp) :
    ∃ s' env', VexCoreBusStep s env inp s' env' := by
  obtain ⟨s', hs'⟩ := CoreInv.CoreWithRamsStep.exists_next Core.qVexRiscvCore.stepFn
    feedRamsToVexCore CoreBridge.projCmdsFromCoreOut s (feedVexCoreBusEnv env inp)
  obtain ⟨env', henv'⟩ := Bao1xBusEnvStep.exists_next (busCmdOfCoreOut
    (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 (feedVexCoreBusEnv env inp))).2) env
  exact ⟨s', env', hs', henv'⟩

/-- Decoupling `VexCoreBusStep` down to `CoreBusStep` under `DebugAclkIdle`. -/
theorem vexCoreBusStep_to_coreBusStep_of_debugIdle
    (s s' : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env env' : Bao1xBusEnvState) (inp : Core.VexCoreIn.interp)
    (hIdle : DebugAclkIdle qget(s.1 .debugAclk))
    (hTickAclk : qget(inp.ticks.tickAclkPos) = 1#1)
    (hFccQuiescent :
      qget(s.1 .jtagTckPos.flowCcSrc.target) = qget(s.1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEbreak :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s.1 .debugAclk)
      let effIn := feedRamsToVexCore s.2 (feedVexCoreBusEnv env inp)
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s.1 .cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget(s.1 .jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1)
    (hStep : VexCoreBusStep s env inp s' env') :
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s.1 .debugAclk)
    let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := inp
    let cpuIn : Core.CpuAclkIn.interp :=
      (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore, qget(s.1 .jtagTckNeg.tdoReg), ())
    DebugAclkIdle qget(s'.1 .debugAclk) ∧ DebugMooreQuiescent dbgMoore ∧
    CoreBusStep (qget(s.1 .cpuAclk), s.2) env cpuIn (qget(s'.1 .cpuAclk), s'.2) env' := by
  rcases hStep with ⟨⟨hVexSt, hRams⟩, hEnv⟩
  rcases inp with ⟨ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
  have hDec := qVexRiscvCore_debugIdle_decouples_cpu s.1
    (feedRamsToVexCore s.2 (feedVexCoreBusEnv env
      (ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ())))
    hIdle hTickAclk hFccQuiescent hNoEbreak
  have hOutEq : (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 (feedVexCoreBusEnv env
      (ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ())))).2 =
      (cpuAclkStepFn qget(s.1 .cpuAclk) (feedRamsToCpuAclk s.2 (feedCoreBusEnv env
        (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd,
          Core.combEval Debug.debugAclkMooreOut qget(s.1 .debugAclk),
          qget(s.1 .jtagTckNeg.tdoReg), ())))).2 := hDec.2.2.1
  exact ⟨by rw [hVexSt]; exact hDec.1, debugMooreQuiescent_of_debugAclkIdle _ hIdle,
    ⟨⟨by change qget(s'.1 .cpuAclk) = _; rw [hVexSt]; exact hDec.2.1,
      by rw [← hOutEq]; exact hRams⟩, by rw [← hOutEq]; exact hEnv⟩⟩

/-! ### 3A. Standalone Live Unit Lemmas -/

private theorem bv32_sext_byte_eq_lsu (b : BitVec 8) :
    BitVec.signExtend 32 b = (BitVec.signExtend 16 (b.extractLsb' 7 1) ++
      (BitVec.signExtend 8 (b.extractLsb' 7 1) ++ b)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases h16 : i < 16
  · by_cases h8 : i < 8
    · simp [h16, h8]
    · simp [h16, h8, nat_sub_lt i 8 8 (Nat.le_of_not_lt h8) h16]
      intro h; rw [h]; simp [BitVec.getLsbD_eq_getElem]
  · have h8 : ¬(i < 8) := fun h => h16 (Nat.lt_trans h (by decide))
    simp [h16, h8, nat_sub_lt i 16 16 (Nat.le_of_not_lt h16) hi]
    intro h; rw [h]; simp [BitVec.getLsbD_eq_getElem]

private theorem bv32_zext_byte_eq_lsu (b : BitVec 8) :
    BitVec.zeroExtend 32 b = (BitVec.signExtend 16 0#1 ++ (BitVec.signExtend 8 0#1 ++ b)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_signExtend,
    hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases h16 : i < 16
  · by_cases h8 : i < 8
    · simp [h16, h8]
    · simp [h16, h8, Rv32DatapathRef.bv_getLsbD_of_ge b (k := i) (Nat.le_of_not_lt h8)]
  · have hle : 8 ≤ i := Nat.le_trans (by decide) (Nat.le_of_not_lt h16)
    simp [h16, Rv32DatapathRef.bv_getLsbD_of_ge b (k := i) hle]

private theorem bv32_sext_half_eq_lsu (b1 b0 : BitVec 8) :
    BitVec.signExtend 32 (b1 ++ b0) =
      (BitVec.signExtend 16 (b1.extractLsb' 7 1) ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases h16 : i < 16
  · simp [h16]
  · simp [h16, nat_sub_lt i 16 16 (Nat.le_of_not_lt h16) hi]
    intro h; rw [h]; simp [BitVec.getLsbD_eq_getElem]

private theorem bv32_zext_half_eq_lsu (b1 b0 : BitVec 8) :
    BitVec.zeroExtend 32 (b1 ++ b0) = (BitVec.signExtend 16 0#1 ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_signExtend,
    hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases h16 : i < 16
  · simp [h16]
  · have h8 : ¬(i < 8) := fun h => h16 (Nat.lt_trans h (by decide))
    have hge : 8 ≤ i - 8 := Nat.le_sub_of_add_le (Nat.le_of_not_lt h16)
    simp [h16, h8, Rv32DatapathRef.bv_getLsbD_of_ge b1 (k := i - 8) hge]

private theorem bv32_hi16_cast_eq (b0 b1 : BitVec 8) (hi16 : BitVec 16) :
    BitVec.cast (by decide : 16 + 16 = 32)
      (hi16 ++ BitVec.cast (by decide : 8 + 8 = 16) (b1 ++ b0)) =
    BitVec.cast (by decide : 16 + (8 + 8) = 32)
      (hi16 ++ BitVec.cast (by decide : 8 + 8 = 16) (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]

private theorem wbLoad_core_eq_lsuLoad (b0 b1 : BitVec 8) (hi16 : BitVec 16) (f3 : BitVec 3) :
    let f3Lo2 := f3.extractLsb' 0 2; let isUns := f3.extractLsb' 2 1
    let half0 : BitVec 16 := BitVec.cast (by decide : 8 + 8 = 16) (b1 ++ b0)
    let wbLd :=
      if (BitVec.ofBool (f3Lo2 == 0#2) != 0#1) = true then
        if (isUns != 0#1) = true then BitVec.zeroExtend 32 b0 else BitVec.signExtend 32 b0
      else if (BitVec.ofBool (f3Lo2 == 1#2) != 0#1) = true then
        if (isUns != 0#1) = true then BitVec.zeroExtend 32 half0 else BitVec.signExtend 32 half0
      else BitVec.cast (by decide : 16 + 16 = 32) (hi16 ++ half0)
    let isByte := BitVec.ofBool (f3Lo2 == 0#2)
    let signBit := BitVec.ofBool (isUns == 0#1) &&&
      (if (isByte != 0#1) = true then b0.extractLsb' 7 1 else b1.extractLsb' 7 1)
    let outB1 := if (isByte != 0#1) = true then BitVec.signExtend 8 signBit else b1
    let outHi16 :=
      if (f3.extractLsb' 1 1 != 0#1) = true then hi16 else BitVec.signExtend 16 signBit
    wbLd = BitVec.cast (by decide : 16 + (8 + 8) = 32)
      (outHi16 ++ BitVec.cast (by decide : 8 + 8 = 16) (outB1 ++ b0)) := by
  dsimp only
  rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change BitVec.signExtend 32 b0 =
      BitVec.cast _ (BitVec.signExtend 16 (1#1 &&& b0.extractLsb' 7 1) ++
      BitVec.cast _ (BitVec.signExtend 8 (1#1 &&& b0.extractLsb' 7 1) ++ b0))
    rw [bv1_one_and]; exact bv32_sext_byte_eq_lsu b0
  · change BitVec.signExtend 32 (BitVec.cast _ (b1 ++ b0)) = BitVec.cast _
      (BitVec.signExtend 16 (1#1 &&& b1.extractLsb' 7 1) ++ BitVec.cast _ (b1 ++ b0))
    rw [bv1_one_and]; exact bv32_sext_half_eq_lsu b1 b0
  · exact bv32_hi16_cast_eq b0 b1 hi16
  · exact bv32_hi16_cast_eq b0 b1 hi16
  · change BitVec.zeroExtend 32 b0 =
      BitVec.cast _ (BitVec.signExtend 16 (0#1 &&& b0.extractLsb' 7 1) ++
      BitVec.cast _ (BitVec.signExtend 8 (0#1 &&& b0.extractLsb' 7 1) ++ b0))
    rw [bv1_zero_and]; exact bv32_zext_byte_eq_lsu b0
  · rw [show (5#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide,
        show (5#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
        show (5#3 : BitVec 3).extractLsb' 1 1 = 0#1 by decide,
        show (BitVec.ofBool (1#2 == 0#2) != 0#1) = false by decide,
        show (BitVec.ofBool (1#2 == 1#2) != 0#1) = true by decide,
        show (1#1 != 0#1) = true by decide,
        show (0#1 != 0#1) = false by decide,
        show BitVec.ofBool (1#1 == 0#1) = 0#1 by decide]
    simp only [Bool.false_eq_true, ↓reduceIte, bv1_zero_and, BitVec.cast_eq]
    exact bv32_zext_half_eq_lsu b1 b0
  · exact bv32_hi16_cast_eq b0 b1 hi16
  · exact bv32_hi16_cast_eq b0 b1 hi16

/-- **Live `WbStageComb` Load Formatting Equivalence (`wbStageComb_load_spec`):** -/
theorem wbStageComb_load_spec (wbIn : RegFile.WbStageIn.interp)
    (hV : wbIn.1 = 1#1) (hNoAes : wbIn.2.2.2.1 = 0#1) (hNoMul : wbIn.2.2.2.2.2.1 = 0#1)
    (hMem : wbIn.2.2.2.2.2.2.2.2.1 = 1#1) (hNoLr : wbIn.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (evalQFns RegFile.wbStageCombFn wbIn).1 = Lsu.lsuLoadFormatMod.eval
      (wbIn.2.2.2.2.2.2.2.2.2.2.2.1, wbIn.2.2.1.extractLsb' 0 2, wbIn.2.1, ()) ∧
    (wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 → wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
       wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := by
  rcases wbIn with ⟨wbV, f3, rfD, isAes, aesC, isMul, mLo, mHh, memE, lr, wr, dcD, dcEx,
    dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ⟨⟩⟩
  dsimp only at hV hNoAes hNoMul hMem hNoLr
  subst hV; subst hNoAes; subst hNoMul; subst hMem; subst hNoLr
  have hLoBit : (rfD.extractLsb' 0 2).extractLsb' 1 1 = rfD.extractLsb' 1 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | succ k => exact absurd hi (fun h' => Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h'))
    | zero => simp
  constructor
  · let b0 := (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bits 8)
      (.var (rfD.extractLsb' 0 2)) (.var (dcD.extractLsb' 0 8)) (.var (dcD.extractLsb' 8 8))
      (.var (dcD.extractLsb' 16 8)) (.var (dcD.extractLsb' 24 8))).interp
    have hLhs : (evalQFns RegFile.wbStageCombFn (1#1, f3, rfD, 0#1, aesC, 0#1, mLo, mHh, 1#1,
        0#1, wr, dcD, dcEx, dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ())).1 =
        (let f3Lo2 := f3.extractLsb' 0 2; let isUns := f3.extractLsb' 2 1
         let half0 : BitVec 16 := BitVec.cast (by decide : 8 + 8 = 16)
           ((if (rfD.extractLsb' 1 1 != 0#1) = true then dcD.extractLsb' 24 8
             else dcD.extractLsb' 8 8) ++ b0)
         if (BitVec.ofBool (f3Lo2 == 0#2) != 0#1) = true then
           if (isUns != 0#1) = true then BitVec.zeroExtend 32 b0 else BitVec.signExtend 32 b0
         else if (BitVec.ofBool (f3Lo2 == 1#2) != 0#1) = true then
           if (isUns != 0#1) = true then BitVec.zeroExtend 32 half0 else BitVec.signExtend 32 half0
         else BitVec.cast (by decide : 16 + 16 = 32) (dcD.extractLsb' 16 16 ++ half0)) := by
      dsimp only [evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
        RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut,
        RegFile.WbStageOutRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp, b0]; simp
    rw [hLhs]; change _ = (let b1' := if ((rfD.extractLsb' 0 2).extractLsb' 1 1 != 0#1) = true
        then dcD.extractLsb' 24 8 else dcD.extractLsb' 8 8
      let isByte := BitVec.ofBool (f3.extractLsb' 0 2 == 0#2)
      let signBit := BitVec.ofBool (f3.extractLsb' 2 1 == 0#1) &&&
        (if (isByte != 0#1) = true then b0.extractLsb' 7 1 else b1'.extractLsb' 7 1)
      let outB1 := if (isByte != 0#1) = true then BitVec.signExtend 8 signBit else b1'
      let outHi16 := if (f3.extractLsb' 1 1 != 0#1) = true then dcD.extractLsb' 16 16
                     else BitVec.signExtend 16 signBit
      BitVec.cast (by decide : 16 + (8 + 8) = 32)
        (outHi16 ++ BitVec.cast (by decide : 8 + 8 = 16) (outB1 ++ b0)))
    rw [hLoBit]; exact wbLoad_core_eq_lsuLoad b0 _ (dcD.extractLsb' 16 16) f3
  · intro hR hA hM hU hH; subst hR; subst hA; subst hM; subst hU; subst hH
    dsimp only [evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
      RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut,
      RegFile.WbStageOutRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]; simp [bv1_and_one]

private theorem wbCommit_c1 : ∀ wv r e s : BitVec 1,
    (wv &&& BitVec.ofBool ((r ||| (e ||| s)) == 0#1)) = 1#1 →
    wv = 1#1 ∧ r = 0#1 ∧ e = 0#1 ∧ s = 0#1 := by decide

private theorem wbCommit_c2 : ∀ wv wme wds dcr dch x : BitVec 1, (wv = 0#1 ∨ wme = 0#1) →
    let m := wv &&& wme
    (m &&& dcr) = 0#1 ∧ (m &&& (BitVec.ofBool (dcr == 0#1) &&& x)) = 0#1 ∧
    (wds = 0#1 → (dch &&& (m ||| wds)) = 0#1) := by decide

private theorem wbCommit_c4 : ∀ wds dcr dch : BitVec 1,
    let m := (1#1 : BitVec 1) &&& 1#1
    let r := m &&& dcr
    let e := m &&& (BitVec.ofBool (dcr == 0#1) &&& (0#1 ||| (0#1 ||| 0#1)))
    let s := dch &&& (m ||| wds)
    let f := 1#1 &&& BitVec.ofBool ((r ||| (e ||| s)) == 0#1)
    e = 0#1 ∧ (dcr = 0#1 → dch = 0#1 → f = 1#1) ∧
    (r = 0#1 → dcr = 0#1) ∧ (s = 0#1 → dch = 0#1) := by decide

private theorem wbCommit_c5 : ∀ r e s : BitVec 1,
    (1#1 &&& BitVec.ofBool ((r ||| (e ||| s)) == 0#1)) = 0#1 → e = 0#1 →
    r = 1#1 ∨ s = 1#1 := by decide

/-- Direct algebraic properties of `PipeArb.wbCommitEval` and `RegFile.wbStageCombFn.wbFire`. -/
theorem wbCommit_eval_props (inp : PipeArb.WbCommitIn.interp) :
    let wv := inp.1; let wme := inp.2.1; let wds := inp.2.2.1
    let dcr := inp.2.2.2.2.2.1; let dch := inp.2.2.2.2.2.2.1
    let dca := inp.2.2.2.2.2.2.2.1; let dcm := inp.2.2.2.2.2.2.2.2.1
    let dcu := inp.2.2.2.2.2.2.2.2.2.1
    let o := PipeArb.wbCommitEval.eval inp
    (o.1 = 1#1 → wv = 1#1 ∧ o.2.1 = 0#1 ∧ o.2.2.1 = 0#1 ∧ o.2.2.2.1 = 0#1) ∧
    (wv = 0#1 → o.2.1 = 0#1 ∧ o.2.2.1 = 0#1 ∧ (wds = 0#1 → o.2.2.2.1 = 0#1)) ∧
    (wme = 0#1 → o.2.1 = 0#1 ∧ o.2.2.1 = 0#1 ∧ (wds = 0#1 → o.2.2.2.1 = 0#1)) ∧
    (wv = 1#1 → wme = 1#1 → dca = 0#1 → dcm = 0#1 → dcu = 0#1 →
      o.2.2.1 = 0#1 ∧ (dcr = 0#1 → dch = 0#1 → o.1 = 1#1) ∧
      (o.2.1 = 0#1 → dcr = 0#1) ∧ (o.2.2.2.1 = 0#1 → dch = 0#1)) ∧
    (wv = 1#1 → o.1 = 0#1 → o.2.2.1 = 0#1 → o.2.1 = 1#1 ∨ o.2.2.2.1 = 1#1) := by
  rcases inp with ⟨wv, wme, wds, wrf, wenv, dcr, dch, dca, dcm, dcu, ⟨⟩⟩
  refine ⟨fun h => wbCommit_c1 wv _ _ _ h,
    fun h => wbCommit_c2 wv wme wds dcr dch _ (Or.inl h),
    fun h => wbCommit_c2 wv wme wds dcr dch _ (Or.inr h),
    fun h1 h2 h3 h4 h5 => by
      subst h1; subst h2; subst h3; subst h4; subst h5; exact wbCommit_c4 wds dcr dch,
    fun h1 h2 h3 => by subst h1; exact wbCommit_c5 _ _ _ h2 h3⟩

theorem wbStageComb_fire_eq_rfWe_and_commit
    (wbIn : RegFile.WbStageIn.interp) (wenv : BitVec 3) :
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      (wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 &&&
       (PipeArb.wbCommitEval.eval
         (wbIn.1, wbIn.2.2.2.2.2.2.2.2.1, wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wenv,
          wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())).1) := by
  have hOr : ∀ (wf wv a b c : BitVec 1),
      (wf &&& (wv &&& BitVec.ofBool ((a ||| (b ||| c)) == 0#1))) =
      (wf &&& (wv &&& BitVec.ofBool ((a ||| (c ||| b)) == 0#1))) := by decide
  exact hOr _ _ _ _ _

theorem itlbFault_bypass_zero (hitErr : BitVec 1) :
    let f := (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
      (.var 0#1) (.var 1#1) (.var 0#1) (.var 0#1) (.var hitErr)).interp
    f.2.2.1 = 0#1 ∧ (hitErr = 0#1 → f.2.1 = 0#1) := by
  rcases bv1_cases hitErr with rfl | rfl <;> decide

private theorem dcacheWbComb_m2_bv :
    ∀ hNe0 colNe0 : BitVec 1,
    BitVec.ofBool (hNe0 == 0#1) = 0#1 →
    (hNe0 &&& colNe0) = 0#1 → hNe0 = 1#1 ∧ colNe0 = 0#1 := by decide

/-- **Live `DataCache` Wave-2 Bare-M-Mode M2 Spec (`dcacheWbComb_m2_spec`):** -/
theorem dcacheWbComb_m2_spec (inp : DataCache.DCacheWbCombIn.interp)
    (hWbV : inp.2.1 = 1#1) (hNotIo : inp.1.2.1.2.1 = 0#1) (hNoPage : inp.1.2.1.2.2.1 = 0#1)
    (hAllowR : inp.1.2.1.2.2.2.1 = 1#1) (hAllowW : inp.1.2.1.2.2.2.2.1 = 1#1)
    (hNoExc : inp.1.2.1.2.2.2.2.2.1 = 0#1) (hNoRef : inp.1.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoLrsc : inp.1.2.2.1.2.1.2.2.1 = 0#1) (hNoAmo : inp.1.2.2.1.2.1.2.2.2.1 = 0#1)
    (hAligned : inp.1.2.2.1.2.2.2.2.1 = 0#1)
    (hNoTagErr : (inp.1.2.2.1.2.2.2.2.2.1 &&& inp.1.2.2.1.2.2.1) = 0#4) :
    let out := DataCache.dcacheWbCombMod.eval inp; let cpu := out.1; let mem := out.2.1
    cpu.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.1 = 0#1 ∧
    cpu.2.2.2.2.2.2.2.2.1 = 0#1 ∧ out.2.2.1.2.1 = 0#1 ∧
    (inp.1.2.2.1.2.1.1 = 1#1 →
      mem.1 = 1#1 ∧ mem.2.1 = 1#1 ∧ mem.2.2.2.1 = inp.1.2.1.1 ∧
      mem.2.2.2.2.1 = inp.2.2.1 ∧ mem.2.2.2.2.2.1 = inp.1.2.2.1.2.2.2.2.2.2.1 ∧
      cpu.2.2.2.1 = BitVec.ofBool (inp.2.2.2.1 == 0#1) ∧
      (inp.1.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1)) ∧
    (inp.1.2.2.1.2.1.1 = 0#1 →
      mem.2.1 = 0#1 ∧
      cpu.2.2.2.2.2.1 = (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
        (t := .bits 32) (.const inp.1.2.2.1.2.2.2.2.2.1) (.const inp.1.2.2.1.1)).interp ∧
      (cpu.2.2.2.1 = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
        inp.1.2.2.1.2.2.2.2.2.1 ≠ 0#4 ∧
        (inp.1.2.2.1.2.2.2.1 &&& inp.1.2.2.1.2.2.2.2.2.1) = 0#4)) := by
  have hCore : ∀ (sA : DataCache.DCacheStageA.interp) (phys : BitVec 32)
      (ways : QVec (BitVec 32) 4) (wr : BitVec 1) (sz : BitVec 2) (aSwp : BitVec 1)
      (aAlu : BitVec 3) (tErrs cols wHits mask : BitVec 4) (amoR : BitVec 32)
      (amoV flW : BitVec 1) (flC : BitVec 8) (flS lrRes mcS lVld : BitVec 1)
      (lCnt : BitVec 3) (lWays : BitVec 4) (lErr lVldP : BitVec 1)
      (stData : BitVec 32) (mcRdy mrV : BitVec 1) (mrD : BitVec 32) (mrE : BitVec 1),
      (wHits &&& tErrs) = 0#4 →
      let inp' : DataCache.DCacheWbCombIn.interp :=
        ((sA, (phys, 0#1, 0#1, 1#1, 1#1, 0#1, 0#1, ()),
          (ways, (wr, sz, 0#1, 0#1, aSwp, aAlu, ()), tErrs, cols, 0#1, wHits, mask, ()),
          (amoR, amoV, flW, flC, flS, lrRes, mcS, lVld, lCnt, lWays, lErr, lVldP, ()), ()),
         1#1, stData, mcRdy, mrV, mrD, mrE, ())
      let out := DataCache.dcacheWbCombMod.eval inp'; let cpu := out.1; let mem := out.2.1
      cpu.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.1 = 0#1 ∧
      cpu.2.2.2.2.2.2.2.2.1 = 0#1 ∧ out.2.2.1.2.1 = 0#1 ∧
      (wr = 1#1 → mem.1 = 1#1 ∧ mem.2.1 = 1#1 ∧ mem.2.2.2.1 = phys ∧
        mem.2.2.2.2.1 = stData ∧ mem.2.2.2.2.2.1 = mask ∧
        cpu.2.2.2.1 = BitVec.ofBool (mcRdy == 0#1) ∧
        (lVld = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1)) ∧
      (wr = 0#1 → mem.2.1 = 0#1 ∧
        cpu.2.2.2.2.2.1 = (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
          (t := .bits 32) (.const wHits) (.const ways)).interp ∧
        (cpu.2.2.2.1 = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
          wHits ≠ 0#4 ∧ (cols &&& wHits) = 0#4)) := by
    intro sA phys ways wr sz aSwp aAlu tErrs cols wHits mask amoR amoV flW flC flS lrRes mcS
      lVld lCnt lWays lErr lVldP stData mcRdy mrV mrD mrE hTE
    dsimp (config := { zeta := false }) only [QCombModule.eval, DataCache.dcacheWbCombMod,
      DataCache.dcacheWbCombFn, DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DCacheWbCombIn,
      DataCache.DCacheWbCombInRec.qtype, DataCache.DCacheWbCombOut,
      DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
      DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype, DataCache.DCacheWbInternal,
      DataCache.DCacheWbInternalRec.qtype, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA, DataCache.DCacheStageARec.qtype,
      DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheStageB,
      DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
      Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Mmu.DtlbFaultOut.qtype, QExpr.bfalse, QExpr.btrue,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
    simp only [hTE, show (0#4 == 0#4) = true by decide, show (1#1 == 0#1) = false by decide,
      show (0#1 == 0#1) = true by decide, show (0#1 != 0#1) = false by decide, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one, bv1_zero_or,
      bv1_or_zero, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
    · intro hWr1; subst hWr1
      simp only [show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
        show (1#1 == 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
        bv1_ofBool_true, bv1_ofBool_false, bv1_one_and, bv1_and_one, bv1_zero_and, bv1_zero_or,
        bv1_or_one, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
        fun hLv0 => by rw [hLv0]; exact bv1_zero_and _⟩
    · intro hWr0; subst hWr0
      simp only [show (0#1 == 0#1) = true by decide, bv1_ofBool_true, bv1_and_zero, bv1_one_and,
        bv1_or_zero]
      refine ⟨trivial, rfl, fun hHalt0 hRedo0 => ?_⟩
      rw [bv1_zero_and, bv1_or_zero] at hHalt0
      have hOr0 : ∀ a b : BitVec 1, (a ||| b) = 0#1 → a = 0#1 := by decide
      have ⟨hH1, hC0⟩ := dcacheWbComb_m2_bv _ _ hHalt0 (hOr0 _ _ hRedo0)
      exact ⟨fun h0 => by subst h0; simp at hH1, by
        by_cases hc : (cols &&& wHits) = 0#4; exact hc; simp [beq_false_of_ne hc] at hC0⟩
  rcases inp with ⟨⟨sA, ⟨phys, isIo, isPg, aR, aW, mExc, mRef, ⟨⟩⟩,
    ⟨ways, ⟨wr, sz, lrsc, isAmo, aSwp, aAlu, ⟨⟩⟩, tErrs, cols, unal, wHits, mask, ⟨⟩⟩,
    ⟨amoR, amoV, flW, flC, flS, lrRes, mcS, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩, ⟨⟩⟩,
    wbV, stData, mcRdy, mrV, mrD, mrE, ⟨⟩⟩
  dsimp only at hWbV hNotIo hNoPage hAllowR hAllowW hNoExc hNoRef hNoLrsc hNoAmo hAligned hNoTagErr
  subst hWbV; subst hNotIo; subst hNoPage; subst hAllowR; subst hAllowW
  subst hNoExc; subst hNoRef; subst hNoLrsc; subst hNoAmo; subst hAligned
  exact hCore sA phys ways wr sz aSwp aAlu tErrs cols wHits mask amoR amoV flW flC flS lrRes mcS
    lVld lCnt lWays lErr lVldP stData mcRdy mrV mrD mrE hNoTagErr

theorem dcacheWbComb_invalid_spec (inp : DataCache.DCacheWbCombIn.interp)
    (hWb0 : inp.2.1 = 0#1) :
    let out := DataCache.dcacheWbCombMod.eval inp
    out.2.1.1 = 0#1 ∧ out.1.2.2.2.2.2.2.1 = 0#1 ∧ out.1.2.2.2.2.2.2.2.1 = 0#1 := by
  rcases inp with ⟨st, wbV, stData, mcRdy, mrV, mrD, mrE, ⟨⟩⟩; dsimp only at hWb0; subst hWb0
  exact ⟨by change (0#1 &&& _) = 0#1; simp, by change ((0#1 &&& _) &&& _) = 0#1; simp,
    by change (0#1 &&& _) = 0#1; simp⟩

private theorem dbusAxi_writeBuf_cons {M P : Type} (m0 : M) (wOf : P → BitVec 1) (f : P → M → M)
    (pS pM pC : P) (sV mV sWr mWr cV cW ci : BitVec 1)
    (hwS : wOf pS = sWr) (hwM : wOf pM = mWr) (hwC : wOf pC = cW)
    (hImp : mV = 1#1 → sV = 1#1) (hCi : sV = 0#1 → ci = 0#1) :
    let apply (v : BitVec 1) (p : P) (m : M) : M :=
      if (v == 1#1 && wOf p == 1#1) = true then f p m else m
    let fire := ci &&& sWr
    let m1 := if (fire == 1#1) = true then f pS m0 else m0
    let s2mRdy := BitVec.ofBool (sV == 0#1) ||| ci
    let m2sV' := (cV ||| mV) &&& BitVec.ofBool (s2mRdy == 0#1)
    let m2sP' := if (BitVec.ofBool (mV == 0#1) != 0#1) = true then pC else pM
    let s2mV' := (cV ||| mV) ||| (sV &&& BitVec.ofBool (ci == 0#1))
    let s2mP' := if (s2mRdy != 0#1) = true then (if (mV != 0#1) = true then pM else pC) else pS
    apply m2sV' m2sP' (apply s2mV' s2mP' m1) =
      if BitVec.ofBool (mV == 0#1) = 1#1 ∧ cV = 1#1 ∧ cW = 1#1 then
        f pC (apply mV pM (apply sV pS m0))
      else apply mV pM (apply sV pS m0) := by
  dsimp only
  rcases bv1_cases sV with rfl | rfl
  · have hci0 : ci = 0#1 := hCi rfl; subst hci0
    have hm0 : mV = 0#1 := by
      rcases bv1_cases mV with h | h; exact h; exact absurd (hImp h) (by decide)
    subst hm0
    rcases bv1_cases cV with rfl | rfl <;> rcases bv1_cases cW with rfl | rfl <;>
    rcases bv1_cases sWr with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;>
      simp only [hwS, hwM, hwC, show (0#1 == 0#1) = true by decide,
        show (1#1 == 0#1) = false by decide, show (0#1 != 0#1) = false by decide,
        show (1#1 != 0#1) = true by decide, show (0#1 == 1#1) = false by decide,
        show (1#1 == 1#1) = true by decide, Bool.false_eq_true, Bool.true_and, Bool.false_and,
        Bool.and_false, ↓reduceIte, bv1_ofBool_true, bv1_ofBool_false, bv1_or_zero,
        bv1_and_zero, bv1_and_one, show (0#1 : BitVec 1) ≠ 1#1 by decide,
        false_and, and_false, and_self]
  · rcases bv1_cases ci with rfl | rfl <;> rcases bv1_cases mV with rfl | rfl <;>
    rcases bv1_cases cV with rfl | rfl <;> rcases bv1_cases cW with rfl | rfl <;>
    rcases bv1_cases sWr with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;>
      simp only [hwS, hwM, hwC, show (0#1 == 0#1) = true by decide,
        show (1#1 == 0#1) = false by decide, show (0#1 != 0#1) = false by decide,
        show (1#1 != 0#1) = true by decide, show (0#1 == 1#1) = false by decide,
        show (1#1 == 1#1) = true by decide, Bool.false_eq_true, Bool.true_and, Bool.false_and,
        Bool.and_false, ↓reduceIte, bv1_ofBool_true, bv1_ofBool_false, bv1_or_zero,
        bv1_or_one, bv1_and_zero, bv1_and_one, show (0#1 : BitVec 1) ≠ 1#1 by decide,
        false_and, and_false, and_self]

/-- **Exact Write-Buffer Conservation Law (`dbusAxiNext_applyPendingWrites_exact`):** -/
theorem dbusAxiNext_applyPendingWrites_exact
    (axi : DbusAxi.DbusAxiState.interp) (cmdValid cmdWr : BitVec 1) (cmdAddr cmdData : BitVec 32)
    (cmdMask : BitVec 4) (cmdSize : BitVec 3) (env : Bao1xBusEnvState)
    (ibusV : BitVec 1) (ibusA : BitVec 32)
    (hHw : DbusAxiHwInv (DbusAxi.DbusAxiStateRec.ofQ axi))
    (hSb : DbusAxiSingleBeatInv (DbusAxi.DbusAxiStateRec.ofQ axi))
    (hForkA : qget(axi.forkAddrEn) = 1#1) (hForkD : qget(axi.forkDataEn) = 1#1)
    (hNoPend : env.awPending = false) :
    let _axiOut := DbusAxi.dbusAxiFullOut.eval axi
    let axiIn : DbusAxi.DbusAxiIn.interp :=
      (cmdValid, (cmdWr, cmdAddr, cmdData, cmdMask, cmdSize, 1#1, ()),
       1#1, 1#1, env.bValid, 1#1, env.rValid, 0#2, env.rData, ())
    let axi' := DbusAxi.dbusAxiNext.eval (0#1, (axi, axiIn))
    let busCmd : Bao1xBusCmd :=
      { ibusCmdValid := ibusV, ibusCmdAddr := ibusA, awValid := qget(_axiOut.axiAw.valid)
      , awAddr := qget(_axiOut.axiAw.addr), awId := qget(_axiOut.axiAw.id)
      , wValid := qget(_axiOut.axiW.valid), wData := qget(_axiOut.axiW.payload.data)
      , wStrb := qget(_axiOut.axiW.payload.strb), bReady := qget(_axiOut.axiBReady)
      , arValid := qget(_axiOut.axiAr.valid), arAddr := qget(_axiOut.axiAr.addr)
      , arLen := qget(_axiOut.axiAr.len), arId := qget(_axiOut.axiAr.id)
      , rReady := qget(_axiOut.axiRReady) }
    let env' := env.step busCmd
    qget(axi'.forkAddrEn) = 1#1 ∧ qget(axi'.forkDataEn) = 1#1 ∧ env'.awPending = false ∧
    applyPendingDbusWrites axi' env'.extMem =
      if qget(_axiOut.cmdReady) = 1#1 ∧ cmdValid = 1#1 ∧ cmdWr = 1#1 then
        (applyPendingDbusWrites axi env.extMem).writeMasked32 (wordAlign32 cmdAddr) cmdData cmdMask
      else applyPendingDbusWrites axi env.extMem := by
  rcases axi with ⟨⟨mV, mPay, ⟨⟩⟩, ⟨sV, sPay, ⟨⟩⟩, pw, inB, fA, fD, rsp, ⟨⟩⟩
  have hM2sImp : mV = 1#1 → sV = 1#1 := hHw.1
  have hInB0 : inB = 0#1 := hSb.1; have hfA1 : fA = 1#1 := hForkA
  have hfD1 : fD = 1#1 := hForkD; subst hInB0; subst hfA1; subst hfD1
  rcases mPay with ⟨mWr, mAdr, mDat, mMsk, mSz, mLst, ⟨⟩⟩
  rcases sPay with ⟨sWr, sAdr, sDat, sMsk, sSz, sLst, ⟨⟩⟩
  let ci : BitVec 1 := sV &&&
    BitVec.ofBool ((if (sWr != 0#1) = true then BitVec.ofBool (pw == 7#3)
                    else BitVec.ofBool (BitVec.ofBool (pw == 0#3) == 0#1)) == 0#1)
  have hCi0 : sV = 0#1 → ci = 0#1 := fun h0 => by dsimp only [ci]; rw [h0]; exact bv1_zero_and _
  have hAwPend : ∀ x : BitVec 1,
      (if ((x == 1#1) && ((x == 1#1) || false)) = true then false && (x == 1#1)
       else false || (x == 1#1)) = false := by decide
  have hExt : ∀ (x : BitVec 1) (m : PhysMem),
      (if ((x == 1#1) && ((x == 1#1) || false)) = true then
        m.writeMasked32 (wordAlign32 sAdr) sDat sMsk else m) =
      (if (x == 1#1) = true then m.writeMasked32 (wordAlign32 sAdr) sDat sMsk else m) := by
    intro x m; rcases bv1_cases x with rfl | rfl <;> rfl
  have hStep :
      let m2sPay : DbusAxi.DbusCmdPayload.interp := (mWr, mAdr, mDat, mMsk, mSz, mLst, ())
      let s2mPay : DbusAxi.DbusCmdPayload.interp := (sWr, sAdr, sDat, sMsk, sSz, sLst, ())
      let cPay : DbusAxi.DbusCmdPayload.interp :=
        (cmdWr, cmdAddr, cmdData, cmdMask, cmdSize, 1#1, ())
      let st0 : DbusAxi.DbusAxiState.interp :=
        ((mV, m2sPay, ()), (sV, s2mPay, ()), pw, 0#1, 1#1, 1#1, rsp, ())
      let axiOut := DbusAxi.dbusAxiFullOut.eval st0
      let axi' := DbusAxi.dbusAxiNext.eval (0#1, (st0,
        (cmdValid, cPay, 1#1, 1#1, env.bValid, 1#1, env.rValid, 0#2, env.rData, ())))
      let s2mRdy := BitVec.ofBool (sV == 0#1) ||| ci
      let m2sNext : DbusAxi.DbusCmdStage.interp :=
        ((cmdValid ||| mV) &&& BitVec.ofBool (s2mRdy == 0#1),
         if (BitVec.ofBool (mV == 0#1) != 0#1) = true then cPay else m2sPay, ())
      let s2mNext : DbusAxi.DbusCmdStage.interp :=
        ((cmdValid ||| mV) ||| (sV &&& BitVec.ofBool (ci == 0#1)),
         if (s2mRdy != 0#1) = true then (if (mV != 0#1) = true then m2sPay else cPay) else s2mPay,
         ())
      qget(axi'.forkAddrEn) = 1#1 ∧ qget(axi'.forkDataEn) = 1#1 ∧
      qget(axi'.m2s) = m2sNext ∧ qget(axi'.s2m) = s2mNext ∧
      qget(axiOut.cmdReady) = BitVec.ofBool (mV == 0#1) ∧
      qget(axiOut.axiAw.valid) = (ci &&& sWr) ∧ qget(axiOut.axiW.valid) = (ci &&& sWr) ∧
      qget(axiOut.axiAw.addr) = sAdr ∧ qget(axiOut.axiW.payload.data) = sDat ∧
      qget(axiOut.axiW.payload.strb) = sMsk := by
    dsimp only [QCombModule.eval, DbusAxi.dbusAxiFullOut, DbusAxi.dbusAxiNext, mkCombE,
      DbusAxi.dbusAxiFullOutBody, DbusAxi.dbusAxiNextBody, DbusAxi.haltWhen, DbusAxi.stepFork2,
      DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
      DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdPayload,
      DbusAxi.DbusCmdPayloadRec.qtype, DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype,
      Soc.AxiTypes.AxiSlaveAddrChan.qtype, Soc.AxiTypes.AxiWChan.qtype,
      Soc.AxiTypes.AxiWPayload.qtype, DbusAxi.DbusAxiIn, DbusAxi.DbusAxiInRec.qtype,
      DbusAxi.Fork2StepOut, DbusAxi.Fork2StepOutRec.qtype, DbusAxi.DbusRsp,
      DbusAxi.DbusRspRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, QType.interp, ci]
    rcases bv1_cases sWr with rfl | rfl <;>
    · simp only [show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
        show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, bv1_ofBool_true, bv1_ofBool_false,
        bv1_or_one, bv1_one_or, bv1_one_and, bv1_and_one]
      exact ⟨trivial, trivial, rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hFA, hFD, hM2s, hS2m, hCR, hAwV, hWV, hAwA, hWD, hWS⟩ := hStep
  refine ⟨hFA, hFD, ?_, ?_⟩
  · dsimp only [Bao1xBusEnvState.step]; rw [hNoPend, hAwV, hWV]; exact hAwPend (ci &&& sWr)
  · unfold applyPendingDbusWrites; dsimp only [Bao1xBusEnvState.step]
    rw [hM2s, hS2m, hNoPend, hAwV, hWV, hAwA, hWD, hWS, hCR]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hExt (ci &&& sWr) env.extMem]
    exact dbusAxi_writeBuf_cons env.extMem (fun p : DbusAxi.DbusCmdPayload.interp => p.1)
      (fun p m => m.writeMasked32 (wordAlign32 p.2.1) p.2.2.1 p.2.2.2.1)
      (sWr, sAdr, sDat, sMsk, sSz, sLst, ()) (mWr, mAdr, mDat, mMsk, mSz, mLst, ())
      (cmdWr, cmdAddr, cmdData, cmdMask, cmdSize, 1#1, ())
      sV mV sWr mWr cmdValid cmdWr ci rfl rfl rfl hM2sImp hCi0

/-- **Live `CsrTrap` Bare-M-Mode Preservation (`csrTrapNext_bareMMode_preserve`):** -/
theorem csrTrapNext_bareMMode_preserve
    (arg : CsrTrap.CsrTrapNextIn.interp) (eIn : CsrTrap.CsrTrapEarlyIn.interp)
    (hNoRst : arg.1 = 0#1) (hEarly : arg.2.2.1 = CsrTrap.csrTrapEarlyMod.eval eIn)
    (hEInSt : eIn.1 = arg.2.1) (hPrivM : arg.2.1.1.1 = PrivMode.machine.toQ)
    (hSatp0 : arg.2.1.1.2.2.1.1 = 0#1) (hMie0 : arg.2.1.1.2.1.2.2.1 = 0#1)
    (hSie0 : arg.2.1.1.2.1.2.2.2.2.1 = 0#1) (hHad0 : arg.2.1.2.1.2.2.1.2.2.2.1 = 0#1)
    (hExc0 : arg.2.1.2.1.2.2.1.1 = 0#4) (hPi0 : arg.2.1.2.1.1.1 = 0#1)
    (hNoXretWb : eIn.2.2.2.2.1.1 = 0#1 ∨ eIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ)
    (hNoWbDcExc : (CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf arg = 0#1)
    (hNoDecExc : arg.2.2.2.2.1.2.1 = 0#1 →
      let dec := arg.2.2.2.2.2.2.1
      (dec.2.2.2.1 &&& (BitVec.ofBool (dec.2.2.2.2.2.1 == 0#1) &&&
        (dec.2.2.2.2.2.2.1 |||
          (dec.2.2.2.2.2.2.2.1 &&& BitVec.ofBool (dec.2.2.2.2.1 == 0#1))))) = 0#1 ∧
      dec.2.2.1 = 1#1)
    (hNoExeExc : arg.2.2.2.2.1.2.2.2.2.2.1 = 0#1 →
      arg.2.2.2.2.2.2.2.1.1 = 0#1 ∨
      (arg.2.2.2.2.2.2.2.1.2.1 = 0#1 ∧ arg.2.2.2.2.2.2.2.1.2.2.2.2.1 = EnvCtrl.none.toQ)) :
    let nxt := CsrTrap.csrTrapNextMod.eval arg
    nxt.1.1 = PrivMode.machine.toQ ∧ nxt.1.2.2.1.1 = 0#1 ∧ nxt.1.2.1.2.2.1 = 0#1 ∧
    nxt.1.2.1.2.2.2.2.1 = 0#1 ∧ nxt.2.1.2.2.1.2.2.2.1 = 0#1 ∧
    nxt.2.1.2.2.1.1 = 0#4 ∧ nxt.2.1.1.1 = 0#1 := by
  have hPrivE : eIn.1.1.1 = 3#2 := by rw [hEInSt]; exact hPrivM
  have hHadE : eIn.1.2.1.2.2.1.2.2.2.1 = 0#1 := by rw [hEInSt]; exact hHad0
  have hExcE : eIn.1.2.1.2.2.1.1 = 0#4 := by rw [hEInSt]; exact hExc0
  have hPiE : eIn.1.2.1.1.1 = 0#1 := by rw [hEInSt]; exact hPi0
  have hEff : (CsrTrap.csrTrapEarlyMod.eval eIn).1 = 3#2 := by
    change (if (eIn.2.1.2.2.1 != 0#1) = true then 3#2 else eIn.1.1.1) = 3#2
    rw [hPrivE]; rcases bv1_cases eIn.2.1.2.2.1 with h | h <;> simp [h]
  have hWbExcOut : (CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.1 = 0#1 := by
    change (BitVec.ofBool (eIn.2.1.2.2.1 == 0#1) &&&
      ((CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.1 |||
        (eIn.1.2.1.2.2.1.1.extractLsb' 3 1 &&& _))) = 0#1
    rw [hNoWbDcExc, hExcE]; simp
  have hAnyTrap : (CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.2.1.2.2.1 = 0#1 := by
    change (eIn.1.2.1.2.2.1.2.2.2.1 ||| ((eIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
    rw [hHadE, hPiE]; simp
  have hWbIsXret : (CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 := by
    change (eIn.2.2.2.2.1.1 &&&
      BitVec.ofBool ((asBv3 eIn.2.2.2.2.1.2.2.2.1) == EnvCtrl.xret.toQ)) = 0#1
    rcases hNoXretWb with h0 | hNone
    · rw [h0]; simp
    · have hN : asBv3 eIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ := hNone
      rw [hN]; simp [EnvCtrl.toQ]
  have hFile := csrTrapNext_file_noEvent arg hNoRst hNoCsrWr
    (by rw [hEarly]; change (((CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.2.1.2.2.2.2.2.1 &&&
          _) &&& _) = 0#1; rw [hWbIsXret]; simp)
    (by rw [hEarly]; change (((CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.2.1.2.2.2.2.2.1 &&&
          _) &&& _) = 0#1; rw [hWbIsXret]; simp)
    (by rw [hEarly]; change ((CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.2.1.2.2.1 &&&
          _) = 0#1; rw [hAnyTrap]; simp)
    (by rw [hEarly]; change ((CsrTrap.csrTrapEarlyMod.eval eIn).2.2.2.2.2.2.2.1.2.2.1 &&&
          _) = 0#1; rw [hAnyTrap]; simp)
  refine ⟨hFile.1.trans hPrivM, by rw [hFile.2.2.1]; exact hSatp0,
    by rw [hFile.2.1]; exact hMie0, by rw [hFile.2.1]; exact hSie0,
    by change (BitVec.ofBool (arg.1 == 0#1) &&& arg.2.2.1.2.2.2.2.2.1) = 0#1
       rw [hEarly, hWbExcOut]; simp, ?_, ?_⟩
  · let rst := arg.1; let ep := arg.2.1.2.1.2.2.1; let ctrl := arg.2.2.2.2.1
    let dec := arg.2.2.2.2.2.2.1; let exe := arg.2.2.2.2.2.2.2.1
    let wt := arg.2.2.1.2.2.2.2.2.2.2.1; let wbDcExc := arg.2.2.1.2.2.2.2.2.2.1
    let decIbusExc := dec.2.2.2.1 &&& (BitVec.ofBool (dec.2.2.2.2.2.1 == 0#1) &&&
      (dec.2.2.2.2.2.2.1 ||| (dec.2.2.2.2.2.2.2.1 &&& BitVec.ofBool (dec.2.2.2.2.1 == 0#1))))
    let decPendEff := (ep.1.extractLsb' 0 1 |||
      (decIbusExc ||| BitVec.ofBool (dec.2.2.1 == 0#1))) &&& BitVec.ofBool (ctrl.2.1 == 0#1)
    let effP := asBv2 arg.2.2.1.1
    let csrPrivOk := BitVec.ofBool (BitVec.ule (exe.2.2.2.2.2.1.extractLsb' 28 2) effP)
    let oh := arg.2.1.2.1.2.2.2.1
    let csrIllegal := BitVec.ofBool (csrPrivOk == 0#1) |||
      BitVec.ofBool ((BitVec.ofBool (BitVec.ofBool (oh.extractLsb' 0 26 == 0#26) == 0#1) |||
        (exe.2.2.1 &&&
          BitVec.ofBool (BitVec.ofBool (oh.extractLsb' 26 11 == 0#11) == 0#1))) == 0#1)
    let exeExcNew := exe.1 &&& ((exe.2.1 &&& csrIllegal) |||
      ((BitVec.ofBool (asBv3 exe.2.2.2.2.1 == EnvCtrl.xret.toQ) &&&
          BitVec.ofBool (csrPrivOk == 0#1)) |||
       (BitVec.ofBool (asBv3 exe.2.2.2.2.1 == EnvCtrl.ecall.toQ) |||
        (BitVec.ofBool (asBv3 exe.2.2.2.2.1 == EnvCtrl.ebreak.toQ) &&&
          BitVec.ofBool ((arg.2.2.2.2.2.2.2.2.2.1.1 &&&
            BitVec.ofBool (arg.2.2.2.2.2.2.2.2.2.1.2.1 == 0#1)) == 0#1)))))
    let wbFlushPipe := wt.2.2.1 ||| (wt.2.2.2.2.2.1 ||| wt.2.2.2.2.2.2.2.2.1)
    let exePendEff := (ep.1.extractLsb' 1 1 ||| exeExcNew) &&&
      BitVec.ofBool ((wbFlushPipe |||
        (ctrl.2.2.2.2.2.1 ||| (ctrl.2.2.2.2.2.2.1 ||| wbDcExc))) == 0#1)
    let memPendEff := ep.1.extractLsb' 2 1 &&&
      (BitVec.ofBool (wbFlushPipe == 0#1) &&& BitVec.ofBool (wbDcExc == 0#1))
    have hDecP0 : decPendEff = 0#1 := by
      dsimp only [decPendEff, decIbusExc, ep, ctrl, dec]; rw [hExc0]
      rcases bv1_cases arg.2.2.2.2.1.2.1 with hF0 | hF1
      · obtain ⟨hIb0, hLeg1⟩ := hNoDecExc hF0; rw [hIb0, hLeg1]; simp
      · rw [hF1]; simp
    have hExeP0 : exePendEff = 0#1 := by
      dsimp only [exePendEff, exeExcNew, ep, exe, ctrl]; rw [hExc0]
      rcases bv1_cases arg.2.2.2.2.1.2.2.2.2.2.1 with hBr0 | hBr1
      · rcases hNoExeExc hBr0 with hEx0 | ⟨hCsr0, hEnv0⟩
        · rw [hEx0]; simp
        · have hEnv0' : asBv3 arg.2.2.2.2.2.2.2.1.2.2.2.2.1 = EnvCtrl.none.toQ := hEnv0
          rw [hCsr0, hEnv0']; simp [EnvCtrl.toQ]
      · rw [hBr1]; simp [bv1_one_or, bv1_or_one]
    have hMemP0 : memPendEff = 0#1 := by dsimp only [memPendEff, ep]; rw [hExc0]; simp
    have hDef : (CsrTrap.csrTrapNextMod.eval arg).2.1.2.2.1.1 =
        if (rst != 0#1) = true then 0#4
        else BitVec.cast (by decide : 1 + (1 + (1 + 1)) = 4)
          ((BitVec.ofBool (ctrl.2.2.2.2.1 == 0#1) &&&
              (BitVec.ofBool (ctrl.2.2.2.1 == 0#1) &&& memPendEff)) ++
           BitVec.cast (by decide : 1 + (1 + 1) = 3)
             ((if (BitVec.ofBool (ctrl.2.2.2.1 == 0#1) != 0#1) = true then
                (BitVec.ofBool (ctrl.2.2.1 == 0#1) &&& exePendEff) else memPendEff) ++
              BitVec.cast (by decide : 1 + 1 = 2)
                (((BitVec.ofBool (BitVec.ofBool (ctrl.2.2.1 == 0#1) == 0#1) &&& exePendEff) |||
                  (BitVec.ofBool (ctrl.1 == 0#1) &&& decPendEff)) ++
                 (ctrl.1 &&& decPendEff)))) := rfl
    rw [hDef, hDecP0, hExeP0, hMemP0, show rst = 0#1 from hNoRst]; simp
  · let arbV := (CsrTrap.irqArbBody (var := QType.interp) (fn := QType.interpFn)
      (arg.2.2.1.1, arg.2.1.1.2.1.2.2.1, arg.2.1.1.2.1.2.2.2.2.1,
       arg.2.1.1.2.2.2.2.2.2.1.2.2.2.1, arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.1,
       arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.1, arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.2.1,
       arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1, ())).interp.1
    have hDefPi : (CsrTrap.csrTrapNextMod.eval arg).2.1.1.1 =
        (BitVec.ofBool (arg.1 == 0#1) &&& (BitVec.ofBool ((arg.2.2.1.2.2.2.2.2.2.2.1.2.1 &&&
          BitVec.ofBool (arg.2.1.2.1.2.2.1.2.2.2.1 == 0#1)) == 0#1) &&& arbV)) := rfl
    have hArb0 : arbV = 0#1 := by
      dsimp only [arbV]; rw [show arg.2.2.1.1 = 3#2 by rw [hEarly]; exact hEff, hMie0]
      dsimp only [CsrTrap.irqArbBody, PrivMode.toQ, CsrTrap.PendingIrqState,
        CsrTrap.PendingIrqStateRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
        QType.defaultStruct, QType.interp]; simp
    rw [hDefPi, hArb0]; simp

/-- **Live `Mmu` Bare-M-Mode Bypass & Idle PTW Preservation:** -/
theorem mmu_bareMMode_bypass_and_ptwIdle
    (rst : BitVec 1) (mmuSt : Mmu.MmuState.qtype.interp)
    (lIn : Mmu.MmuLookupIn.qtype.interp) (late : Mmu.MmuLateIn.qtype.interp)
    (hLInSt : lIn.1 = mmuSt) (hSatp0 : lIn.2.1.1 = 0#1) (hPtw0 : mmuSt.2.2.1.1 = 0#3) :
    let comb := Mmu.mmuLookup.eval lIn
    comb.1.1 = 1#1 ∧ comb.1.2.1 = 0#1 ∧ comb.1.2.2.1 = 0#1 ∧ comb.1.2.2.2.1 = 0#1 ∧
    comb.2.1.2.1 = 0#1 ∧ comb.2.1.2.2.2.2.1 = 0#1 ∧ comb.2.1.2.2.2.2.2.1 = 0#1 ∧
    comb.2.2.2.1 = 0#1 ∧ (Mmu.mmuNext.eval (rst, (mmuSt, (comb, late)))).2.2.1.1 = 0#3 := by
  rcases mmuSt with ⟨itlb, dtlb, ⟨pSt, pOh, pV1, pV0, pP1, pP0, pRsp, ⟨⟩⟩, ⟨⟩⟩
  rcases lIn with ⟨st', ⟨sm, sp, mxr, sum, mprv, ⟨⟩⟩, priv, mpp, god, iv, db, dw, dv, ⟨⟩⟩
  dsimp only at hLInSt hSatp0 hPtw0; subst hLInSt; subst hSatp0; subst hPtw0
  let comb := Mmu.mmuLookup.eval
    ((itlb, dtlb, (0#3, pOh, pV1, pV0, pP1, pP0, pRsp, ()), ()),
     (0#1, sp, mxr, sum, mprv, ()), priv, mpp, god, iv, db, dw, dv, ())
  have hItlbRef : comb.1.2.2.2.1 = 0#1 := by change ((0#1 &&& _) &&& _) = 0#1; simp
  have hDtlbRef : comb.2.1.2.2.2.2.2.1 = 0#1 := by change ((_ &&& (0#1 &&& _)) &&& _) = 0#1; simp
  refine ⟨by change (BitVec.ofBool ((0#1 &&& _) == 0#1) ||| _) = 1#1; simp [bv1_one_or],
    by change (0#1 &&& _) = 0#1; simp, by change ((0#1 &&& _) &&& _) = 0#1; simp, hItlbRef,
    by change (_ &&& (0#1 &&& _)) = 0#1; simp, by change ((_ &&& (0#1 &&& _)) &&& _) = 0#1; simp,
    hDtlbRef, by change (BitVec.ofBool (0#3 == 1#3) ||| BitVec.ofBool (0#3 == 3#3)) = 0#1; decide,
    ?_⟩
  have hPtwDef : (Mmu.mmuNext.eval (rst,
      ((itlb, dtlb, (0#3, pOh, pV1, pV0, pP1, pP0, pRsp, ()), ()), (comb, late)))).2.2.1.1 =
      (Mmu.stepPtwBody (var := QType.interp) (fn := QType.interpFn)
        (.var (rst, (0#3, pOh, pV1, pV0, pP1, pP0, pRsp, ()), late,
          (late.2.2.2.2.2.2.2.2.2.1 &&& comb.1.2.2.2.1),
          (late.2.2.2.2.2.1 &&& (late.2.2.2.2.2.2.1 &&& comb.2.1.2.2.2.2.2.1)),
          ()))).interp.1.1 := rfl
  rw [hPtwDef, hItlbRef, hDtlbRef]; simp only [bv1_and_zero]
  rcases bv1_cases rst with rfl | rfl
  · dsimp only [Mmu.stepPtwBody, Mmu.sv32PtwArb, Mmu.StepPtwIn.qtype, Mmu.StepPtwOut.qtype,
      Mmu.PtwStateRec.qtype, PtwState.toQ, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, QType.interp]; simp; rfl
  · rfl

/-- **Live `Fetch` Bare-M-Mode Preservation (`fetchNext_bareMMode_preserve`):** -/
theorem fetchNext_bareMMode_preserve
    (st : Fetch.FetchState.interp) (resetVec : BitVec 32) (fIn : Fetch.FetchStepIn.interp)
    (hPcAl : (Fetch.FetchStateRec.ofQ st).pcReg.extractLsb' 0 2 = 0#2)
    (hS2Al : (Fetch.FetchStateRec.ofQ st).s2Pc.extractLsb' 0 2 = 0#2)
    (hT2Zero : fIn.2.1 = 0#1)
    (hJmpAl : fIn.2.2.2.2.2.2.2.2.2.2.1 = 1#1 →
      fIn.2.2.2.2.2.2.2.2.2.2.2.1.extractLsb' 0 2 = 0#2) :
    let f' := Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn st (0#1, resetVec, fIn, ())).1
    f'.booted = 1#1 ∧ f'.pcReg.extractLsb' 0 2 = 0#2 ∧ f'.s2Pc.extractLsb' 0 2 = 0#2 := by
  rcases st with ⟨bt, inc, pc, s1v, s2v, s2pc, ⟨⟩⟩
  rcases fIn with ⟨icH, t2, dS, dF, nT2, s2H, mB, fH, iF, rF, jV, jP, ⟨⟩⟩
  dsimp only [Fetch.FetchStateRec.ofQ] at hPcAl hS2Al; dsimp only at hT2Zero hJmpAl; subst hT2Zero
  dsimp only [QSeqModule.stepFn, Fetch.qFetchStep, mkSeq, Fetch.fetchNext, Fetch.nextPc,
    Fetch.FetchStateRec.ofQ, Fetch.FetchState, Fetch.FetchStateRec.qtype, Fetch.FetchModIn,
    Fetch.FetchModInRec.qtype, Fetch.FetchStepIn, Fetch.FetchStepInRec.qtype, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [show (0#1 == 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
    bv1_ofBool_true, Bool.false_eq_true, ↓reduceIte]
  have hS2B := bv32_extract01_of_extract02 s2pc hS2Al
  let pcStep := if (inc != 0#1) = true then
      BitVec.cast (by decide : 30 + (1 + 1) = 32)
        ((pc + BitVec.cast (by decide : 29 + (1 + 2) = 32)
            (0#29 ++ BitVec.cast (by decide : 1 + 2 = 3) (inc ++ 0#2))).extractLsb' 2 30 ++
          BitVec.cast (by decide : 1 + 1 = 2)
            (0#1 ++ (pc + BitVec.cast (by decide : 29 + (1 + 2) = 32)
              (0#29 ++ BitVec.cast (by decide : 1 + 2 = 3) (inc ++ 0#2))).extractLsb' 0 1))
    else pc + BitVec.cast (by decide : 29 + (1 + 2) = 32)
           (0#29 ++ BitVec.cast (by decide : 1 + 2 = 3) (inc ++ 0#2))
  let redoPc := BitVec.cast (by decide : 30 + (1 + 1) = 32) (s2pc.extractLsb' 2 30 ++
    BitVec.cast (by decide : 1 + 1 = 2) ((s2pc.extractLsb' 1 1 ||| 0#1) ++ s2pc.extractLsb' 0 1))
  have hCat0 : ∀ (hi : BitVec 30),
      (BitVec.cast (by decide : 30 + (1 + 1) = 32)
        (hi ++ BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ 0#1))).extractLsb' 0 2 = 0#2 := by
    intro hi; rw [BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_right]; rfl
  have hSelAl : (if (jV != 0#1) = true then jP else if (rF != 0#1) = true then redoPc
      else pcStep).extractLsb' 0 2 = 0#2 := by
    rcases bv1_cases jV with rfl | rfl
    · rcases bv1_cases rF with rfl | rfl
      · dsimp only [pcStep]; rcases bv1_cases inc with rfl | rfl
        · simpa using hPcAl
        · have h0 := (bv32_extract01_of_extract02 (pc + 4#32) (bv32_add4_extract02 pc hPcAl)).1
          change (BitVec.cast (by decide : 30 + (1 + 1) = 32)
            ((pc + 4#32).extractLsb' 2 30 ++
              BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ (pc + 4#32).extractLsb' 0 1))).extractLsb'
                0 2 = 0#2
          rw [h0]; exact hCat0 _
      · dsimp only [redoPc]; rw [hS2B.2, hS2B.1, bv1_zero_or]; exact hCat0 _
    · simpa using hJmpAl rfl
  refine ⟨trivial, ?_, ?_⟩
  · have hI1 : ∀ (c : Bool) (x : BitVec 32), x.extractLsb' 0 2 = 0#2 →
        (if c then BitVec.cast (by decide : 31 + 1 = 32) (x.extractLsb' 1 31 ++ 0#1)
         else pc).extractLsb' 0 2 = 0#2 := by
      intro c x hx; cases c; exact hPcAl; exact bv32_lo2_of_extract02 x hx
    exact hI1 _ _ hSelAl
  · have hI2 : ∀ c : Bool, (if c then pc else s2pc).extractLsb' 0 2 = 0#2 := by
      intro c; cases c <;> assumption
    exact hI2 _

theorem rvcStitcher_bareMMode_eval (st : Fetch.DecompState.interp)
    (decompInV : BitVec 1) (icData injInst : BitVec 32)
    (hBuf0 : st.2.2.1 = 0#1) (hT2_0 : st.2.2.2.2.2.1 = 0#1) :
    let sw := (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
      (.var st) (.var 0#1) (.var decompInV) (.var icData)
      (.var 0#3) (.var injInst) (.var 0#1)).interp
    sw.2.2.2.2.2.1 = decompInV ∧ (decompInV = 0#1 → sw.1 = 0#1) ∧
    (decompInV = 1#1 → icData.extractLsb' 0 2 = 3#2 →
      sw.2.2.1 = 0#1 ∧ sw.2.2.2.1 = 0#1 ∧ sw.2.2.2.2.2.2.1 = 0#1 ∧
      sw.2.2.2.2.2.2.2.1 = icData) := by
  rcases st with ⟨dPc, bData, bV, bVL, t2L, t2R, ⟨⟩⟩
  dsimp only at hBuf0 hT2_0; subst hBuf0; subst hT2_0
  dsimp only [Fetch.rvcStitcher, Fetch.RvcStitchOut, Fetch.RvcStitchOutRec.qtype,
    Fetch.DecompState, Fetch.DecompStateRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp]
  refine ⟨by simp [bv1_and_one, bv1_one_and], fun h0 => by subst h0; simp, fun h1 h32 => ?_⟩
  subst h1
  simp only [show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
    show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
    show (0#3 == 0#3) = true by decide, bv1_ofBool_true, bv1_ofBool_false, bv1_or_zero,
    bv1_one_and, bv1_zero_and, Bool.false_eq_true, ↓reduceIte, bv32_reconstruct_halves, h32,
    show (3#2 == 3#2) = true by decide]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- **Live `Decomp` & `rvcStitcher` Bare-M-Mode Preservation (`decompNext_bareMMode_preserve`):** -/
theorem decompNext_bareMMode_preserve
    (st : Fetch.DecompState.interp) (resetVec : BitVec 32)
    (dIn : Fetch.DecompStepIn.interp) (stitch : Fetch.RvcStitchOut.interp)
    (s2PcB1 decompInV : BitVec 1) (icData injInst : BitVec 32)
    (hBuf0 : (Fetch.DecompStateRec.ofQ st).bufValid = 0#1)
    (hT2_0 : (Fetch.DecompStateRec.ofQ st).throw2Reg = 0#1)
    (hPcAl : (Fetch.DecompStateRec.ofQ st).decodePc.extractLsb' 0 2 = 0#2)
    (hS2B1 : s2PcB1 = 0#1)
    (hStitch : stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
      (.var st) (.var s2PcB1) (.var decompInV) (.var icData)
      (.var 0#3) (.var injInst) (.var 0#1)).interp)
    (hDIn : dIn.1 = icData ∧ dIn.2.2.2.2.2.2.2.1 = decompInV ∧
            dIn.2.2.2.2.2.2.2.2.1 = stitch.1 ∧ dIn.2.2.2.2.2.2.2.2.2.1 = stitch.2.1 ∧
            dIn.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.1 ∧
            dIn.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.1 ∧
            dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.1 ∧
            dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.2.2.1)
    (hNonRvc : decompInV = 1#1 → icData.extractLsb' 0 2 = 3#2)
    (hFireImpliesInV : dIn.2.2.2.2.1 = 1#1 → decompInV = 1#1)
    (hJmpAl : dIn.2.2.2.2.2.1 = 1#1 → dIn.2.2.2.2.2.2.1.extractLsb' 0 2 = 0#2) :
    let d' := Fetch.DecompStateRec.ofQ (Fetch.qDecompStep.stepFn st (0#1, resetVec, dIn, ())).1
    d'.bufValid = 0#1 ∧ d'.throw2Reg = 0#1 ∧ d'.decodePc.extractLsb' 0 2 = 0#2 ∧
    stitch.2.2.2.2.2.1 = decompInV := by
  rcases st with ⟨dPc, bData, bV, bVL, t2L, t2R, ⟨⟩⟩
  rcases dIn with ⟨icD, dStk, dRem, dFln, dFire, jV, jP, dInV, dOutV, th2, bFill, nTh2, injD,
    isRvc, ⟨⟩⟩
  dsimp only [Fetch.DecompStateRec.ofQ] at hBuf0 hT2_0 hPcAl
  dsimp only at hS2B1 hDIn hFireImpliesInV hJmpAl
  subst hBuf0; subst hT2_0; subst hS2B1
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hDIn
  subst icD; subst dInV; subst dOutV; subst th2; subst bFill; subst nTh2; subst injD; subst isRvc
  subst hStitch
  have hSw := rvcStitcher_bareMMode_eval (dPc, bData, 0#1, bVL, t2L, 0#1, ())
    decompInV icData injInst rfl rfl
  refine ⟨?_, ?_, ?_, hSw.1⟩
  · change (if (0#1 ||| (dRem ||| (dFln &&& BitVec.ofBool (dStk == 0#1))) != 0#1) = true then 0#1
      else if ((BitVec.ofBool (dStk == 0#1) &&& decompInV) != 0#1) = true then _ else 0#1) = 0#1
    split; rfl
    · split
      · rename_i hAct; rcases bv1_cases decompInV with rfl | rfl
        · simp at hAct
        · exact (hSw.2.2 rfl (hNonRvc rfl)).1
      · rfl
  · change (if (0#1 ||| (dRem ||| (dFln &&& BitVec.ofBool (dStk == 0#1))) != 0#1) = true then 0#1
      else if ((_ &&& BitVec.ofBool (dStk == 0#1)) != 0#1) = true then _ else 0#1) = 0#1
    split; rfl
    · split
      · rename_i hAct; rcases bv1_cases decompInV with rfl | rfl
        · dsimp only [QExpr.interp, QPath.get, QType.structGetAt] at hAct
          rw [hSw.2.1 rfl] at hAct; simp at hAct
        · exact (hSw.2.2 rfl (hNonRvc rfl)).2.1
      · rfl
  · change (if (0#1 != 0#1) = true then resetVec
      else if ((jV &&& (BitVec.ofBool (dStk == 0#1) ||| dRem)) != 0#1) = true then jP
      else if ((dFire &&& BitVec.ofBool (_ == 0#1)) != 0#1) = true then
        dPc + (if (_ != 0#1) = true then 2#32 else 4#32) else dPc).extractLsb' 0 2 = 0#2
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hOut : ∀ (c1 c2 : Bool) (c3 : BitVec 1), (c1 = true → jP.extractLsb' 0 2 = 0#2) →
        (c2 = true → c3 = 0#1) → (if c1 then jP else if c2 then
          dPc + (if (c3 != 0#1) = true then 2#32 else 4#32) else dPc).extractLsb' 0 2 = 0#2 := by
      intro c1 c2 c3 hc1 hc2; cases c1
      · cases c2; exact hPcAl
        · rw [hc2 rfl]
          simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv32_add4_extract02 dPc hPcAl
      · exact hc1 rfl
    refine hOut _ _ _ (fun hJ => hJmpAl (by rcases bv1_cases jV with rfl | rfl; simp at hJ; rfl))
      (fun hF =>
        let hIn1 := hFireImpliesInV (by rcases bv1_cases dFire with rfl | rfl; simp at hF; rfl)
        (hSw.2.2 hIn1 (hNonRvc hIn1)).2.2.1)

/-- **Live `ICache` Bare-M-Mode Post-Flush & ITLB-Bypass Preservation:** -/
theorem icacheNext_bareMMode_preserve
    (inp : ICache.ICacheNextModIn.interp)
    (hNoRst : inp.1 = 0#1) (hFp0 : icLdrFlushPending (icLoader inp.2.1) = 0#1)
    (hFcDone : (icLdrFlushCounter (icLoader inp.2.1)).extractLsb' 7 1 = 1#1)
    (hNoFlush : inp.2.2.2.2.1.1 = 0#1)
    (hMmuBypass : inp.2.2.2.1.1.2.1 = 0#1 ∧ inp.2.2.2.1.1.2.2.1 = 1#1 ∧
      inp.2.2.2.1.1.2.2.2.1 = 0#1 ∧ inp.2.2.2.1.1.2.2.2.2.1 = 0#1) :
    let ic' := (evalQFns ICache.icacheNextFn inp).1
    icLdrFlushPending (icLoader ic') = 0#1 ∧
    (icLdrFlushCounter (icLoader ic')).extractLsb' 7 1 = 1#1 ∧
    icLdrFlushReadyPrv (icLoader ic') = 1#1 ∧
    ((inp.2.2.2.2.1.2.2.2.2.1 = 0#1 ∨
      (qget((icDecode inp.2.1) .mmu.tlb.isPaging) = 0#1 ∧
       qget((icDecode inp.2.1) .mmu.tlb.allowExec) = 1#1 ∧
       qget((icDecode inp.2.1) .mmu.tlb.exception) = 0#1 ∧
       qget((icDecode inp.2.1) .mmu.tlb.refilling) = 0#1)) →
      qget((icDecode ic') .mmu.tlb.isPaging) = 0#1 ∧
      qget((icDecode ic') .mmu.tlb.allowExec) = 1#1 ∧
      qget((icDecode ic') .mmu.tlb.exception) = 0#1 ∧
      qget((icDecode ic') .mmu.tlb.refilling) = 0#1) := by
  let fcnt := icLdrFlushCounter (icLoader inp.2.1)
  let startFl := icLdrFlushPending (icLoader inp.2.1) &&&
    BitVec.ofBool ((icLdrValid (icLoader inp.2.1) ||| inp.2.2.2.2.1.2.2.1) == 0#1)
  let flDone := fcnt.extractLsb' 7 1
  have hDefFp : icLdrFlushPending (icLoader (evalQFns ICache.icacheNextFn inp).1) =
      (inp.1 ||| (BitVec.ofBool (startFl == 0#1) &&&
        (inp.2.2.2.2.1.1 ||| icLdrFlushPending (icLoader inp.2.1)))) := rfl
  have hDefCnt : icLdrFlushCounter (icLoader (evalQFns ICache.icacheNextFn inp).1) =
      if (startFl != 0#1) = true then 0#8
      else if (BitVec.ofBool (flDone == 0#1) != 0#1) = true then fcnt + 1#8 else fcnt := rfl
  have hStart0 : startFl = 0#1 := by dsimp only [startFl]; rw [hFp0]; simp
  refine ⟨by rw [hDefFp, hNoRst, hStart0, hNoFlush, hFp0]; decide,
    by rw [hDefCnt, hStart0, show flDone = 1#1 from hFcDone]; simpa using hFcDone, hFcDone, ?_⟩
  intro hOr
  have hDefDec : icDecode (evalQFns ICache.icacheNextFn inp).1 =
      if (inp.2.2.2.2.1.2.2.2.2.1 != 0#1) = true then icDecode inp.2.1
      else (inp.2.2.1.2.2.1, inp.2.2.2.1, inp.2.2.1.1, inp.2.2.1.2.1, ()) := rfl
  rcases bv1_cases inp.2.2.2.2.1.2.2.2.2.1 with hDst0 | hDst1
  · have hEq : icDecode (evalQFns ICache.icacheNextFn inp).1 =
        (inp.2.2.1.2.2.1, inp.2.2.2.1, inp.2.2.1.1, inp.2.2.1.2.1, ()) := by
      rw [hDefDec, hDst0]; rfl
    rw [hEq]; exact hMmuBypass
  · rcases hOr with h0 | hOld
    · exact absurd (hDst1.symm.trans h0) (by decide)
    · have hEq : icDecode (evalQFns ICache.icacheNextFn inp).1 = icDecode inp.2.1 := by
        rw [hDefDec, hDst1]; rfl
      rw [hEq]; exact hOld

/-- **Live `DataCache` Bare-M-Mode Post-Flush Preservation (`dcacheNext_bareMMode_preserve`):** -/
theorem dcacheNext_bareMMode_preserve (inp : DataCache.DCacheNextIn.interp)
    (hNoRst : inp.1 = 0#1) (hFw0 : dcCtrlFlusherWaitDone (dcCtrl inp.2.1) = 0#1)
    (hFs0 : dcCtrlFlusherStart (dcCtrl inp.2.1) = 0#1)
    (hFcDone : (dcCtrlFlusherCounter (dcCtrl inp.2.1)).extractLsb' 7 1 = 1#1)
    (hNoFl : inp.2.2.2.2.2.2.1.1 = 0#1) :
    let dc' := (DataCache.dcacheNextMod.eval inp).1
    dcCtrlFlusherWaitDone (dcCtrl dc') = 0#1 ∧ dcCtrlFlusherStart (dcCtrl dc') = 0#1 ∧
    (dcCtrlFlusherCounter (dcCtrl dc')).extractLsb' 7 1 = 1#1 := by
  let r := inp.1; let flW := dcCtrlFlusherWaitDone (dcCtrl inp.2.1)
  let flS := dcCtrlFlusherStart (dcCtrl inp.2.1); let flC := dcCtrlFlusherCounter (dcCtrl inp.2.1)
  let flV := inp.2.2.2.2.2.2.1.1
  have hDefW : dcCtrlFlusherWaitDone (dcCtrl (DataCache.dcacheNextMod.eval inp).1) =
      (BitVec.ofBool (r == 0#1) &&&
        (flS ||| (BitVec.ofBool ((flW &&& flC.extractLsb' 7 1) == 0#1) &&& flW))) := rfl
  have hDefS : dcCtrlFlusherStart (dcCtrl (DataCache.dcacheNextMod.eval inp).1) =
      (r ||| (BitVec.ofBool (flW == 0#1) &&& (BitVec.ofBool (flS == 0#1) &&& (flV &&& _)))) := rfl
  have hDefC : dcCtrlFlusherCounter (dcCtrl (DataCache.dcacheNextMod.eval inp).1) =
      if (r != 0#1) = true then 0#8 else if (flS != 0#1) = true then _
      else if (BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) != 0#1) = true then _ else flC := rfl
  refine ⟨by rw [hDefW, show r = 0#1 from hNoRst, show flW = 0#1 from hFw0,
               show flS = 0#1 from hFs0]; simp,
    by rw [hDefS, show r = 0#1 from hNoRst, show flW = 0#1 from hFw0,
           show flS = 0#1 from hFs0, show flV = 0#1 from hNoFl]; simp,
    by rw [hDefC, show r = 0#1 from hNoRst, show flS = 0#1 from hFs0,
           show flC.extractLsb' 7 1 = 1#1 from hFcDone]; simpa using hFcDone⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
