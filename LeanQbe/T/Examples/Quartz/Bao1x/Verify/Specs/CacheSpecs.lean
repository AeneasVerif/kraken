/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache

public section

/-!
# Cache Verification Invariants & Local Specifications
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs`)

Defines the hardware/relational invariants (`ResetState`, `HwInv`, `RelInv`) and proves local
combinational & reset specifications (`<= std3`, `0` `sorry`, `0` `native_decide`) for:
1. **`CacheCommon` (`oneHotSelect4_spec`):** Exact 4-way selection via the OR-of-indices encoder
   `(hits[2] || hits[3]) ++ (hits[1] || hits[3])` on `.array t 4`.
2. **`ICache` (`114` FF + 8 `SyncRam1w1rs`):** `ICacheResetState`, `ICacheHwInv`, `ICacheRelInv`
   - Parameterizes tag uniqueness & Zifencei coherence over **flushed sets**
     (`flushCounter[7] = 1 ∨ s < flushCounter`) during the 128-cycle post-reset tag sweep,
     bridging `ICacheResetState → CoreInv` once `flushCounter[7] = 1`.
   - Gates read-port alignment by `s1InValid ∧ ¬prefetchHalt` (since `sramRdEn := !fetchStuck`
     is not gated by `!prefetchHalt`, any SRAM RDW collision during flush/refill is discarded by
     `fetchOutRdy`).
3. **`DataCache` (`264` FF + 8 `SyncRam1w1rs`):** `DataCacheResetState`, `DataCacheHwInv`,
   `DataCacheRelInv`
   - Parameterizes tag uniqueness & write-through coherence over **flushed sets** during the
     128-cycle post-reset tag sweep, bridging `DataCacheResetState → CoreInv` once
     `flusherCounter[7] = 1`.
     - Captures the tag-SRAM RDW discard invariant (`flActive → exHaltIt = 1 → exIsStuck = 1 →
     exFire = 0`)
     alongside data-SRAM `collisions` RDW shielding and 2-phase AMO collision safety.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache

/-! ## 1. Lightweight Behavioral Synchronous 1W1RS SRAM View & Tag Helpers -/

/-- Behavioral 1W1RS synchronous SRAM array + registered read output. -/
structure SyncRamState (addrW dataW : Nat) where
  mem   : BitVec addrW → BitVec dataW
  rdReg : BitVec dataW

/-- Extract `valid` bit `[0]` from a 22-bit `rdram128x22` tag word `{tag[19:0], error, valid}`. -/
abbrev tagWordValid (w : BitVec 22) : BitVec 1 := w.extractLsb' 0 1

/-- Extract `error` bit `[1]` from a 22-bit `rdram128x22` tag word. -/
abbrev tagWordError (w : BitVec 22) : BitVec 1 := w.extractLsb' 1 1

/-- Extract 20-bit physical tag `[21:2]` from a 22-bit `rdram128x22` tag word. -/
abbrev tagWordAddr (w : BitVec 22) : BitVec 20 := w.extractLsb' 2 20

/-- 4-bit one-hot predicate (`0001`, `0010`, `0100`, `1000`). -/
@[expose] def isOneHot4 (x : BitVec 4) : Prop :=
  x = 1#4 ∨ x = 2#4 ∨ x = 4#4 ∨ x = 8#4

/-- One-hot 4-bit encoding of `k : Fin 4`. -/
@[expose] def oneHot4 (k : Fin 4) : BitVec 4 :=
  match k with
  | ⟨0, _⟩ => 1#4
  | ⟨1, _⟩ => 2#4
  | ⟨2, _⟩ => 4#4
  | ⟨3, _⟩ => 8#4

/-- **Theorem 1 (`oneHotSelect4_spec`):** When `hits = oneHot4 k`, `CacheCommon.oneHotSelect4`
selects `QVec.getD t.default ways k.val` from any 4-way array `ways : (QType.array t 4).interp`. -/
theorem oneHotSelect4_spec {t : QType} (k : Fin 4) (ways : (QType.array t 4).interp) :
    (oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
      (.const (oneHot4 k)) (.const ways)).interp = QVec.getD t.default ways k.val := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 | 1 | 2 | 3 =>
    dsimp only [oneHotSelect4, oneHot4, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get]
    simp; rfl
  | _ + 4 => omega

/-! ## 2. `ICache` (`114` FF + 8 SRAMs) Invariants & Reset/Flush Specs -/

/-- Named projections on `ICacheLoaderState.interp` (`qget`). -/
abbrev icLdrValid         (l : ICacheLoaderState.interp) : BitVec 1  := qget(l.valid)
abbrev icLdrLineAddr      (l : ICacheLoaderState.interp) : BitVec 27 := qget(l.lineAddr)
abbrev icLdrHadError      (l : ICacheLoaderState.interp) : BitVec 1  := qget(l.hadError)
abbrev icLdrFlushPending  (l : ICacheLoaderState.interp) : BitVec 1  := qget(l.flushPending)
abbrev icLdrFlushCounter  (l : ICacheLoaderState.interp) : BitVec 8  := qget(l.flushCounter)
abbrev icLdrFlushReadyPrv (l : ICacheLoaderState.interp) : BitVec 1  := qget(l.flushReadyPrev)
abbrev icLdrCmdSent       (l : ICacheLoaderState.interp) : BitVec 1  := qget(l.cmdSent)
abbrev icLdrWayAlloc      (l : ICacheLoaderState.interp) : BitVec 2  := qget(l.wayToAllocate)
abbrev icLdrWordIndex     (l : ICacheLoaderState.interp) : BitVec 2  := qget(l.wordIndex)

/-- Named projections on `ICacheState.interp` (`qget`). -/
abbrev icDecode (st : ICacheState.interp) : ICacheDecodeState.interp := qget(st.decode)
abbrev icLoader (st : ICacheState.interp) : ICacheLoaderState.interp := qget(st.loader)

/-- `ICache` 1-cycle synchronous reset state (`ResetState`). Tag sweep completes 128 cycles
after `startFlush` resets `flushCounter := 0`. -/
@[expose] def ICacheResetState (st : ICacheState.interp) : Prop :=
  let l := icLoader st
  icLdrFlushPending l = 1#1 ∧
  icLdrValid l = 0#1 ∧
  icLdrHadError l = 0#1 ∧
  icLdrCmdSent l = 0#1 ∧
  icLdrWayAlloc l = 0#2 ∧
  icLdrWordIndex l = 0#2

/-- `ICache` pure hardware inductive invariant (`HwInv`, under IBus 4-beat discipline). -/
@[expose] def ICacheHwInv (st : ICacheState.interp) (prevFlushDone : BitVec 1) : Prop :=
  let l := icLoader st
  (icLdrCmdSent l = 1#1 → icLdrValid l = 1#1) ∧
  icLdrFlushReadyPrv l = prevFlushDone ∧
  (icLdrValid l = 0#1 → icLdrWordIndex l = 0#2 ∧ icLdrHadError l = 0#1)

/-- Whether set `s : BitVec 7` has been cleared by the 128-cycle hardware tag flusher
(either flush is complete `flushCounter[7] = 1`, or `s < flushCounter`). -/
@[expose] def icacheSetFlushed (st : ICacheState.interp) (s : BitVec 7) : Prop :=
  let fc := icLdrFlushCounter (icLoader st)
  fc.extractLsb' 7 1 = 1#1 ∨ s.toNat < fc.toNat

/-- `ICache ⊗ 8 SyncRam1w1rs` relational invariant (`RelInv`) incorporating:
1. 128-cycle post-reset flush parameterization (`icacheSetFlushed`) bridging `ResetState → CoreInv`;
2. SRAM RDW discard gate (`s1InValid = 1 ∧ prefetchHalt = 0`) on read-port alignment. -/
structure ICacheRelInv
    (st : ICacheState.interp)
    (tagRams : Fin 4 → SyncRamState 7 22)
    (bankRams : Fin 4 → SyncRamState 9 64)
    (fetchMem64 : BitVec 29 → BitVec 64)
    (fetchPc s2Pc : BitVec 32)
    (s1InValid prefetchHalt : BitVec 1) : Prop where
  /-- While flushing (`flushCounter[7] = 0`), every already-swept set `< flushCounter` is invalid.
  -/
  flushProgress :
    (icLdrFlushCounter (icLoader st)).extractLsb' 7 1 = 0#1 →
    ∀ (w : Fin 4) (s : BitVec 7),
      s.toNat < (icLdrFlushCounter (icLoader st)).toNat →
      tagWordValid ((tagRams w).mem s) = 0#1
  /-- Tag uniqueness across all 4 ways for every flushed set. -/
  tagUnique :
    ∀ (s : BitVec 7), icacheSetFlushed st s →
    ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((tagRams w1).mem s) = 1#1 → tagWordAddr ((tagRams w1).mem s) = tag →
      tagWordValid ((tagRams w2).mem s) = 1#1 → tagWordAddr ((tagRams w2).mem s) = tag →
      w1 = w2
  /-- Zifencei coherence for every flushed set (excluding the line currently being refilled). -/
  coherent :
    ∀ (w : Fin 4) (s : BitVec 7), icacheSetFlushed st s →
      ¬(icLdrValid (icLoader st) = 1#1 ∧
        icLdrWayAlloc (icLoader st) = BitVec.ofNat 2 w.val ∧
        (icLdrLineAddr (icLoader st)).extractLsb' 0 7 = s) →
      tagWordValid ((tagRams w).mem s) = 1#1 →
      tagWordError ((tagRams w).mem s) = 0#1 →
      ∀ (b : BitVec 2),
        (bankRams w).mem (s ++ b) =
          fetchMem64 ((tagWordAddr ((tagRams w).mem s) ++ s) ++ b)
  /-- Read-port alignment gated by `s1InValid = 1 ∧ prefetchHalt = 0`:
      because `sramRdEn := !fetchStuck` is not gated by `!prefetchHalt`, any SRAM RDW collision
      during tag-flush or line-refill occurs while `prefetchHalt = 1` and is discarded by
      `fetchOutRdy`. -/
  rdPortAligned :
    s1InValid = 1#1 → prefetchHalt = 0#1 →
    ∀ (w : Fin 4),
      (tagRams w).rdReg = (tagRams w).mem (fetchPc.extractLsb' 5 7) ∧
      (bankRams w).rdReg = (bankRams w).mem (fetchPc.extractLsb' 3 9)
  /-- Decode physical page-offset shadow matches `s2Pc[11:0]`. -/
  decodePageOff :
    qget(st.decode.mmu.pageOff) = s2Pc.extractLsb' 0 12

/-- **Bridge Lemma (`icache_flush_done_bridges_coreInv`):** Once `flushCounter[7] = 1`,
every set `s : BitVec 7` satisfies `icacheSetFlushed st s`, recovering unguarded `CoreInv`. -/
theorem icache_flush_done_bridges_coreInv (st : ICacheState.interp)
    (hDone : (icLdrFlushCounter (icLoader st)).extractLsb' 7 1 = 1#1) :
    ∀ s : BitVec 7, icacheSetFlushed st s :=
  fun _ => Or.inl hDone

/-- **Theorem 2 (`icache_reset_establishes`):** Holding `inp.rst = 1#1` for 1 cycle on
`icacheNextFn` establishes `ICacheResetState st'` from any arbitrary state `st`. -/
theorem icache_reset_establishes (inp : ICacheNextModIn.interp)
    (hRst : inp.1 = 1#1) :
    ICacheResetState (evalQFns icacheNextFn inp).1 := by
  rcases inp with ⟨rst, ⟨dec, ⟨vld, laddr, herr, fpend, fcnt, frdy, cmdS, wayA, widx, ⟨⟩⟩, ⟨⟩⟩,
                   hit, mmu, ⟨fl, ppc, fv, fst, dst, fvl, mcr, mrv, mrd, mre, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hRst; subst hRst
  have hNot1 : BitVec.ofBool ((1#1 : BitVec 1) == 0#1) = 0#1 := by decide
  have h0And : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hOr1L : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · change (1#1 ||| _) = 1#1; rw [hOr1L]
  · change (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& _) = 0#1; rw [hNot1, h0And]
  · change (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& _) = 0#1; rw [hNot1, h0And]
  · change (BitVec.ofBool ((1#1 ||| _) == 0#1) &&& _) = 0#1; rw [hOr1L, hNot1, h0And]

/-- **Theorem 3 (`icache_flushing_halts_prefetch`):** Whenever `flushCounter[7] = 0#1`
(`flushingTags`), Wave-2 `icacheLookupFn` forces `prefetchHalt = 1#1`, discharging the
`ICache` SRAM RDW discard invariant. -/
theorem icache_flushing_halts_prefetch (inp : ICacheLookupIn.interp)
    (hFlushing : (icLdrFlushCounter (icLoader inp.1)).extractLsb' 7 1 = 0#1) :
    (evalQFns icacheLookupFn inp).1 = 1#1 := by
  rcases inp with ⟨⟨dec, ⟨vld, laddr, herr, fpend, fcnt, frdy, cmdS, wayA, widx, ⟨⟩⟩, ⟨⟩⟩,
                   fl, fpc, mmu, brd, trd, ⟨⟩⟩
  dsimp only [icLoader, icLdrFlushCounter, QPath.get, QType.structGetAt] at hFlushing
  have hIz0  : BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 := by decide
  have hOr5R : ∀ a b c d : BitVec 1, (a ||| (b ||| (1#1 ||| (c ||| d)))) = 1#1 := by decide
  change (vld ||| (fpend ||| (BitVec.ofBool (fcnt.extractLsb' 7 1 == 0#1) |||
           (BitVec.ofBool (frdy == 0#1) ||| fl)))) = 1#1
  rw [hFlushing, hIz0, hOr5R]

/-! ## 3. `DataCache` (`264` FF + 8 SRAMs) Invariants & Reset/Flush/AMO Specs -/

/-- Named projections on `DCacheCtrl.interp` (`qget`). -/
abbrev dcCtrlAmoReg          (c : DCacheCtrl.interp) : BitVec 32 := qget(c.amoResultReg)
abbrev dcCtrlAmoValid        (c : DCacheCtrl.interp) : BitVec 1  := qget(c.amoResultValid)
abbrev dcCtrlFlusherWaitDone (c : DCacheCtrl.interp) : BitVec 1  := qget(c.flusherWaitDone)
abbrev dcCtrlFlusherCounter  (c : DCacheCtrl.interp) : BitVec 8  := qget(c.flusherCounter)
abbrev dcCtrlFlusherStart    (c : DCacheCtrl.interp) : BitVec 1  := qget(c.flusherStart)
abbrev dcCtrlLrScReserved    (c : DCacheCtrl.interp) : BitVec 1  := qget(c.lrScReserved)
abbrev dcCtrlMemCmdSent      (c : DCacheCtrl.interp) : BitVec 1  := qget(c.memCmdSent)
abbrev dcCtrlLoaderValid     (c : DCacheCtrl.interp) : BitVec 1  := qget(c.loaderValid)
abbrev dcCtrlLoaderCounter   (c : DCacheCtrl.interp) : BitVec 3  := qget(c.loaderCounter)
abbrev dcCtrlLoaderWays      (c : DCacheCtrl.interp) : BitVec 4  := qget(c.loaderWays)
abbrev dcCtrlLoaderError     (c : DCacheCtrl.interp) : BitVec 1  := qget(c.loaderError)
abbrev dcCtrlLoaderValidPrev (c : DCacheCtrl.interp) : BitVec 1  := qget(c.loaderValidPrev)

/-- Named projections on `DataCacheState.interp` (`qget`). -/
abbrev dcStageA    (st : DataCacheState.interp) : DCacheStageA.interp := qget(st.stageA)
abbrev dcStageBMmu (st : DataCacheState.interp) : DCacheMmuRsp.interp := qget(st.stageBMmu)
abbrev dcStageB    (st : DataCacheState.interp) : DCacheStageB.interp := qget(st.stageB)
abbrev dcCtrl      (st : DataCacheState.interp) : DCacheCtrl.interp   := qget(st.ctrl)

/-- `DataCache` 1-cycle synchronous reset state (`ResetState`). Tag sweep completes 128 cycles
after `flusherStart` runs through `flusherCounter = 0..127`. -/
@[expose] def DataCacheResetState (st : DataCacheState.interp) : Prop :=
  let c := dcCtrl st
  dcCtrlFlusherWaitDone c = 0#1 ∧
  dcCtrlFlusherCounter c = 0#8 ∧
  dcCtrlFlusherStart c = 1#1 ∧
  dcCtrlLrScReserved c = 0#1 ∧
  dcCtrlMemCmdSent c = 0#1 ∧
  dcCtrlLoaderValid c = 0#1 ∧
  dcCtrlLoaderCounter c = 0#3 ∧
  dcCtrlLoaderWays c = 1#4 ∧
  dcCtrlLoaderError c = 0#1

/-- `DataCache` pure hardware inductive invariant (`HwInv`). -/
@[expose] def DataCacheHwInv (st : DataCacheState.interp) (prevLoaderValid prevWbStuck : BitVec 1) :
    Prop :=
  let c := dcCtrl st
  isOneHot4 (dcCtrlLoaderWays c) ∧
  dcCtrlLoaderValidPrev c = prevLoaderValid ∧
  (dcCtrlLoaderValid c = 0#1 → dcCtrlLoaderCounter c = 0#3 ∧ dcCtrlLoaderError c = 0#1) ∧
  (dcCtrlFlusherStart c = 1#1 → dcCtrlFlusherWaitDone c = 0#1) ∧
  dcCtrlAmoValid c = prevWbStuck

/-- Whether set `s : BitVec 7` has been cleared by the 128-cycle hardware tag flusher
(either flush is complete `flusherCounter[7] = 1`, or `s < flusherCounter`). -/
@[expose] def dcacheSetFlushed (st : DataCacheState.interp) (s : BitVec 7) : Prop :=
  let fc := dcCtrlFlusherCounter (dcCtrl st)
  fc.extractLsb' 7 1 = 1#1 ∨ s.toNat < fc.toNat

/-- `DataCache ⊗ 8 SyncRam1w1rs ⊗ DbusAxi` relational invariant (`RelInv`) incorporating:
1. 128-cycle post-reset flush parameterization (`dcacheSetFlushed`) bridging `ResetState → CoreInv`;
2. Tag-SRAM RDW discard invariant (`flActive → exHaltIt = 1 → exIsStuck = 1 ∧ exFire = 0`);
3. Data-SRAM `collisions` RDW shielding and 2-phase AMO collision safety. -/
structure DataCacheRelInv
    (st : DataCacheState.interp)
    (tagRams : Fin 4 → SyncRamState 7 22)
    (dataRams : Fin 4 → SyncRamState 10 32)
    (mem32 : BitVec 30 → BitVec 32)
    (flSingle : Bool)
    (exHaltIt exIsStuck exFire wbValid : BitVec 1) : Prop where
  /-- While full-cache flushing (`flusherCounter[7] = 0 ∧ ¬flSingle`), every swept set is invalid.
  -/
  flushProgress :
    (dcCtrlFlusherCounter (dcCtrl st)).extractLsb' 7 1 = 0#1 →
    flSingle = false →
    ∀ (w : Fin 4) (s : BitVec 7),
      s.toNat < (dcCtrlFlusherCounter (dcCtrl st)).toNat →
      tagWordValid ((tagRams w).mem s) = 0#1
  /-- Tag uniqueness across all 4 ways for every flushed set. -/
  tagUnique :
    ∀ (s : BitVec 7), dcacheSetFlushed st s →
    ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((tagRams w1).mem s) = 1#1 → tagWordAddr ((tagRams w1).mem s) = tag →
      tagWordValid ((tagRams w2).mem s) = 1#1 → tagWordAddr ((tagRams w2).mem s) = tag →
      w1 = w2
  /-- Write-through coherence for every flushed set (excluding the line currently being refilled).
  -/
  coherent :
    ∀ (w : Fin 4) (s : BitVec 7), dcacheSetFlushed st s →
      ¬(dcCtrlLoaderValid (dcCtrl st) = 1#1 ∧
        (dcCtrlLoaderWays (dcCtrl st)).extractLsb' w.val 1 = 1#1 ∧
        (dcStageBMmu st).1.extractLsb' 5 7 = s) →
      tagWordValid ((tagRams w).mem s) = 1#1 →
      tagWordError ((tagRams w).mem s) = 0#1 →
      ∀ (off : BitVec 3),
        (dataRams w).mem (s ++ off) =
          mem32 ((tagWordAddr ((tagRams w).mem s) ++ s) ++ off)
  /-- Tag-SRAM RDW discard invariant: whenever `flActive` (`flusherCounter[7] = 0`),
      `DataCache` asserts `exHaltIt = 1`, which forces `exIsStuck = 1 → exFire = 0`,
      discarding any collided tag-SRAM read until the flush completes. -/
  tagRdwDiscarded :
    (dcCtrlFlusherCounter (dcCtrl st)).extractLsb' 7 1 = 0#1 →
    exHaltIt = 1#1 ∧ exIsStuck = 1#1 ∧ exFire = 0#1
  /-- Data-SRAM collision / RDW safety: uncollided hitting ways in `stageB` match `dataRams`. -/
  dataRdwSafe :
    ∀ (w : Fin 4),
      (dcStageB st).2.2.2.2.2.1.extractLsb' w.val 1 = 1#1 →
      (dcStageB st).2.2.2.1.extractLsb' w.val 1 = 0#1 →
      QVec.getD 0#32 (dcStageB st).1 w.val = (dataRams w).mem ((dcStageBMmu st).1.extractLsb' 2 10)
  /-- 2-phase AMO collision safety: by cycle 2 (`amoResultValid = 1`), any RAW collision was
      already caught and replayed on cycle 1 (`cpuRedo`), so `rawCol = 0`. -/
  amoNoRawCol :
    wbValid = 1#1 →
    (dcStageB st).2.1.2.2.2.1 = 1#1 →
    dcCtrlAmoValid (dcCtrl st) = 1#1 →
    ((dcStageB st).2.2.2.1 &&& (dcStageB st).2.2.2.2.2.1) = 0#4

/-- **Bridge Lemma (`dcache_flush_done_bridges_coreInv`):** Once `flusherCounter[7] = 1`,
every set `s : BitVec 7` satisfies `dcacheSetFlushed st s`, recovering unguarded `CoreInv`. -/
theorem dcache_flush_done_bridges_coreInv (st : DataCacheState.interp)
    (hDone : (dcCtrlFlusherCounter (dcCtrl st)).extractLsb' 7 1 = 1#1) :
    ∀ s : BitVec 7, dcacheSetFlushed st s :=
  fun _ => Or.inl hDone

/-- **Theorem 4 (`dcache_reset_establishes`):** Holding `inp.rst = 1#1` for 1 cycle on
`dcacheNextMod` establishes `DataCacheResetState st'` from any arbitrary state `st`. -/
theorem dcache_reset_establishes (inp : DCacheNextIn.interp)
    (hRst : inp.1 = 1#1) :
    DataCacheResetState (dcacheNextMod.eval inp).1 := by
  rcases inp with ⟨rst,
                   ⟨sA, sBMmu, sB,
                    ⟨amoR, amoV, flW, flC, flS, lrsc, mSent, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩,
                      ⟨⟩⟩,
                   wbC, ex, ms, wb, fm, rd, ⟨⟩⟩
  dsimp only at hRst; subst hRst
  have hNot1 : BitVec.ofBool ((1#1 : BitVec 1) == 0#1) = 0#1 := by decide
  have h0And : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hOr1L : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · change (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& _) = 0#1; rw [hNot1, h0And]
  · change (1#1 ||| _) = 1#1; rw [hOr1L]
  · change (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& _) = 0#1; rw [hNot1, h0And]
  · change (BitVec.ofBool ((1#1 ||| _) == 0#1) &&& _) = 0#1; rw [hOr1L, hNot1, h0And]
  · change (BitVec.ofBool ((1#1 ||| _) == 0#1) &&& _) = 0#1; rw [hOr1L, hNot1, h0And]
  · change (BitVec.ofBool ((1#1 ||| _) == 0#1) &&& _) = 0#1; rw [hOr1L, hNot1, h0And]

/-- **Theorem 5 (`dcache_flushing_halts_execute`):** Whenever `flusherCounter[7] = 0#1`
(`flActive`), Wave-2 `dcacheWbCombMod` forces `cpu.execHaltIt = 1#1`, discharging the
`DataCache` tag-SRAM RDW discard invariant. -/
theorem dcache_flushing_halts_execute (inp : DCacheWbCombIn.interp)
    (hFlushing : (dcCtrlFlusherCounter (dcCtrl inp.1)).extractLsb' 7 1 = 0#1) :
    (dcacheWbCombMod.eval inp).1.1 = 1#1 := by
  rcases inp with ⟨⟨sA, sBMmu, sB,
                    ⟨amoR, amoV, flW, flC, flS, lrsc, mSent, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩,
                      ⟨⟩⟩,
                   wbV, wbSd, mRdy, mRspV, mRspD, mRspE, ⟨⟩⟩
  dsimp only [dcCtrl, dcCtrlFlusherCounter, QPath.get, QType.structGetAt] at hFlushing
  change BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) = 1#1
  rw [hFlushing]; decide

/-- **Theorem 6 (`dcache_amoResultValid_prev_wbStuck`):** On every step of `dcacheNextMod`,
`st'.ctrl.amoResultValid` equals `inp.wb.isStuck` (establishing the `HwInv` clause
`amoResultValid = prev(wbStuck)`). -/
theorem dcache_amoResultValid_prev_wbStuck (inp : DCacheNextIn.interp) :
    dcCtrlAmoValid (dcCtrl (dcacheNextMod.eval inp).1) = inp.2.2.2.2.2.1.2.1 := by
  rcases inp with ⟨rst, st, wbC, ex, ms, ⟨wbV, wbStuck, wbFire, wbSd, ⟨⟩⟩, fm, rd, ⟨⟩⟩
  rfl

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs

end
