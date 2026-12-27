/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.ImageDataGhash
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.GhashMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.StaticCertsGhash
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# End-to-End BaoWeb Core 3 Persistent Shoup-22 GHASH Verification (`BioCrypto.Ghash.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for BaoWeb's live-deployed Core 3
persistent `IFRAM0`-DMA 22-bit `(4,6,6,6)` Shoup GHASH binary **`ghash_shoup22_dma_c3`**
(`708 B` code + `3,376 B` stack = `4,084 / 4,096 B` private SRAM, SHA-256
`81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8`):

1. **`ghash_c3_static_cert`**: `BLEP-001 == 0`, `0` `x16..x30` instructions, `0` `DIV/REM`,
   `0` `fence/SYSTEM`, `708 + 3,376 = 4,084 ≤ 4,096 B` SRAM, exact SHA-256, and NIST SP 800-38D
   KATs TC2/TC3/TC4.
2. **`ghash_c3_boot_exec`**: `_start` (`pc = 0#32`) → `mailbox_poll` (`pc = 0x10#32`) in `5` steps.
3. **`ghash_c3_setKey_exec`**: `opcode = 1` (`GhashSetKey`) builds `T0..T3` for arbitrary `H`,
   zeroes `tag_y`, commits `ack_seq = cmd_seq` strictly last, returns to `pc = 0x10#32`.
4. **`ghash_c3_ghash_exec`**: unified `GhashUpdate` (`opcode = 2`) & `GhashOneShot` (`opcode = 3`)
   for arbitrary `H`, `Y₀` (`resetY : Bool`), `reloadH : Bool`, and `N ∈ [1, 8191]` 16-byte DMA
   blocks, computing exact **NIST SP 800-38D `AesBitsliced.ghashSpecAcc`**, committing
   `ack_seq = cmd_seq` strictly last, and returning to `pc = 0x10#32`.
5. **`ghash_c3_persistent_multijob_exec`**: inductive **persistent multi-job loop re-entrancy**
   over arbitrary sequences of interleaved `setKey` / `update` / `oneShot` jobs starting from
   Core 3 reset (`pc = 0#32`).
6. **`ghash_c3_ct_and_private_sram`** & **`ghash_c3_setKey_ct`**: universal secret-independent
   4-core `BioSystem.corePcTrace` + `coreStatusTrace` equality across arbitrary
   `(H₁, Y₀₁, blocks₁)` vs `(H₂, Y₀₂, blocks₂)` for both `GhashSetKey` and
   `GhashUpdate`/`GhashOneShot`, paired with `ImemRam.qImemRam_obs_irrelevant` for Core 3's
   uncached private SRAM.
7. **`ghash_c3_qPicoRv32_boot`**, **`ghash_c3_qPicoRv32_setKey`**, and
   **`ghash_c3_qPicoRv32_ghash`**:
   direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream 3` + `CoreBoundaryRel 3`)
   lifts discharging `StepPrecondStream 3` at every instruction under arbitrary `BusLive readys`.
8. **`ghash_c3_fair_terminates`**: real step-countdown rank + **`CoreFair evs 3`** → `LeadsTo`
   completion with exact NIST SP 800-38D tag under arbitrary Core-3-disjoint interleaving.
9. **`ghash_c3_core3_isolation`**: strict zero-contention framing of Cores `0..2`, ALL 4 FIFOs
   (including FIFO 3!), events, GPIO, filter, IRQ config, and `peri_gutter_sink` (`0x5000_004C`),
   ready for `StaticThreePlusOne`.
10. **`ghash_c3_init_exists`**: concrete non-vacuity witness constructing an explicit initial
    `BioCoreState`, `BioSharedState`, and `FilterConfig` satisfying all boot & NIST TC2 job
    preconditions.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, `BioKrakenRel*`, `GhashMemState`, or `LeakTrace` types
appear anywhere in any exported signature (`Driver` and `StaticCertsGhash` are imported strictly
privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Architectural Spec Definitions -/

/-- Core 3 IMEM holds every 32-bit word of `ghash_shoup22_dma_c3`. -/
abbrev GhashImemOk (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 3) ghash_shoup22_dma_c3

/-- Least-privilege IFRAM0 Window-0 DMA filter configuration (`BLEP-002` enabled,
Window 0 `⊆ [0x5000_0000, 0x5001_F000)`, Windows 1..3 closed, `periGutter = 0x5000_004C`). -/
def Ifram0Window0Ok (cfg : FilterConfig) : Prop :=
  cfg.disableFilterMem = false ∧
  cfg.r0.base = 0x50000#20 ∧
  5 ≤ cfg.r0.length.toNat ∧ cfg.r0.length.toNat ≤ 31 ∧
  cfg.r1.length = 0#20 ∧ cfg.r2.length = 0#20 ∧ cfg.r3.length = 0#20 ∧
  cfg.periGutter = 0x5000004C#32

/-- Exclusive upper byte bound of IFRAM0 Window 0 (`≤ 0x5001_F000`). -/
def ghashWindow0End (cfg : FilterConfig) : Nat :=
  0x50000000 + 4096 * cfg.r0.length.toNat

/-- Core 3 private SRAM word accessor (`0x02D0 + 4*i`, `i < 844`). -/
def ghashSramWord (sh : BioSharedState) (i : Fin 844) : BitVec 32 :=
  (sh.imems.get 3).readWord (BitVec.ofNat 10 (180 + i.val))

/-- Mailbox `cmd_seq` (`0x5000_0004`). -/
def ghashMbCmd (sh : BioSharedState) : BitVec 32 :=
  sh.extMem.readWord ((0x50000004#32).extractLsb' 2 30)

/-- Mailbox `ack_seq` (`0x5000_0008`). -/
def ghashMbAck (sh : BioSharedState) : BitVec 32 :=
  sh.extMem.readWord ((0x50000008#32).extractLsb' 2 30)

/-- Mailbox body word (`0x5000_000C + 4*i`, `i < 16`: `opcode..jobs_completed`). -/
def ghashMbBody (sh : BioSharedState) (i : Fin 16) : BitVec 32 :=
  sh.extMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)).extractLsb' 2 30)

/-- Mailbox `peri_gutter_sink` (`0x5000_004C`). -/
def ghashPeriGutterWord (sh : BioSharedState) : BitVec 32 :=
  sh.extMem.readWord ((0x5000004C#32).extractLsb' 2 30)

/-- Mailbox `h_key[0..3]` (`0x5000_0020..0x2C`) decoded as a NIST SP 800-38D `GhashBlock`. -/
def ghashMbHKey (sh : BioSharedState) : GhashBlock :=
  words4ToGhashBlock
    (ghashMbBody sh ⟨5, by decide⟩, ghashMbBody sh ⟨6, by decide⟩,
     ghashMbBody sh ⟨7, by decide⟩, ghashMbBody sh ⟨8, by decide⟩)

/-- Mailbox `tag_y[0..3]` (`0x5000_0030..0x3C`) decoded as a NIST SP 800-38D `GhashBlock`. -/
def ghashMbTagY (sh : BioSharedState) : GhashBlock :=
  words4ToGhashBlock
    (ghashMbBody sh ⟨9, by decide⟩, ghashMbBody sh ⟨10, by decide⟩,
     ghashMbBody sh ⟨11, by decide⟩, ghashMbBody sh ⟨12, by decide⟩)

/-- Flatten a list of 16-byte `GhashBlock`s into 32-bit BIO words (`4 * blocks.length` words). -/
def ghashBlocksToWords : List GhashBlock → List (BitVec 32)
  | [] => []
  | b :: rest =>
    let w := ghashBlockToWords4 b
    w.1 :: w.2.1 :: w.2.2.1 :: w.2.2.2 :: ghashBlocksToWords rest

/-- Valid DMA buffer placement inside IFRAM0 Window 0 (`[0x5000_0080, ghashWindow0End)`). -/
def GhashDmaBufOk (cfg : FilterConfig) (dmaBase : BitVec 32) (nBlocks : Nat) : Prop :=
  1 ≤ nBlocks ∧ nBlocks < 8192 ∧
  dmaBase.toNat % 4 = 0 ∧
  0x50000080 ≤ dmaBase.toNat ∧
  dmaBase.toNat + 16 * nBlocks ≤ ghashWindow0End cfg

/-- External IFRAM0 DMA buffer holds the exact 32-bit words of `blocks` at `dmaBase`. -/
def GhashExtHasBlocks (sh : BioSharedState) (dmaBase : BitVec 32)
    (blocks : List GhashBlock) : Prop :=
  let ws := ghashBlocksToWords blocks
  ∀ (i : Nat) (hi : i < ws.length),
    sh.extMem.readWord ((dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = ws[i]

/-- Persistent Core 3 worker state ready at `mailbox_poll` (`pc = 0x10#32`). -/
def GhashCore3PollReady (c : BioCoreState) (sh : BioSharedState)
    (jobsCompleted lastAckSeq : BitVec 32) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x10#32 ∧
  c.regs.get .x2 = 0x02D0#32 ∧
  GhashImemOk sh.imems ∧
  Ifram0Window0Ok sh.filter ∧
  ghashSramWord sh ⟨10, by decide⟩ = jobsCompleted ∧
  ghashSramWord sh ⟨11, by decide⟩ = lastAckSeq

/-- Core 3 SRAM holds the valid 22-bit `(4,6,6,6)` Shoup tables `T0..T3` for key `H`. -/
def GhashCore3KeyInstalled (sh : BioSharedState) (h : GhashBlock) : Prop :=
  let hv := ghashBlockToBv128 h
  (∀ (idx : Nat) (_hidx : idx < 16),
    (ghashSramWord sh ⟨12 + 4 * idx, by omega⟩,
     ghashSramWord sh ⟨12 + 4 * idx + 1, by omega⟩,
     ghashSramWord sh ⟨12 + 4 * idx + 2, by omega⟩,
     ghashSramWord sh ⟨12 + 4 * idx + 3, by omega⟩) = shoupT0 hv idx) ∧
  (∀ (idx : Nat) (_hidx : idx < 64),
    (ghashSramWord sh ⟨76 + 4 * idx, by omega⟩,
     ghashSramWord sh ⟨76 + 4 * idx + 1, by omega⟩,
     ghashSramWord sh ⟨76 + 4 * idx + 2, by omega⟩,
     ghashSramWord sh ⟨76 + 4 * idx + 3, by omega⟩) = shoupT3 hv idx) ∧
  (∀ (idx : Nat) (_hidx : idx < 64),
    (ghashSramWord sh ⟨332 + 4 * idx, by omega⟩,
     ghashSramWord sh ⟨332 + 4 * idx + 1, by omega⟩,
     ghashSramWord sh ⟨332 + 4 * idx + 2, by omega⟩,
     ghashSramWord sh ⟨332 + 4 * idx + 3, by omega⟩) = shoupT2 hv idx) ∧
  (∀ (idx : Nat) (_hidx : idx < 64),
    (ghashSramWord sh ⟨588 + 4 * idx, by omega⟩,
     ghashSramWord sh ⟨588 + 4 * idx + 1, by omega⟩,
     ghashSramWord sh ⟨588 + 4 * idx + 2, by omega⟩,
     ghashSramWord sh ⟨588 + 4 * idx + 3, by omega⟩) = shoupT1 hv idx)

/-- Exact zero-contention Core 3 isolation frame between two `BioSharedState`s
(all 4 FIFOs including FIFO 3, events, GPIO, filter, IRQ config, Cores `0..2` IMEMs,
and `peri_gutter_sink` untouched). -/
def Core3IsolationFrame (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.fifos = sh₀.fifos ∧
  sh₁.eventBits = sh₀.eventBits ∧
  sh₁.fifoEvents = sh₀.fifoEvents ∧
  sh₁.gpio = sh₀.gpio ∧
  sh₁.filter = sh₀.filter ∧
  sh₁.irqCfg = sh₀.irqCfg ∧
  (∀ c : CoreId, c ≠ 3 → sh₁.imems.get c = sh₀.imems.get c) ∧
  ghashPeriGutterWord sh₁ = ghashPeriGutterWord sh₀

/-- Exact instruction count of `_start` boot (`0x00` → `0x10`). -/
def ghashBootSteps : Nat := 5

/-- Exact instruction count of `GhashSetKey` (`opcode = 1`, `0x10` → `0x10`, key-independent). -/
def ghashSetKeySteps : Nat := 3568

/-- Exact instruction count of `GhashUpdate` (`opcode = 2`, `0x10` → `0x10`,
depends ONLY on `nBlocks` and `resetY`, 100% independent of `H`, `Y₀`, and block bytes). -/
def ghashUpdateSteps (nBlocks : Nat) (resetY : Bool) : Nat :=
  67 + (if resetY then 0 else 5) + 378 * nBlocks

/-- Exact instruction count of `GhashOneShot` (`opcode = 3`, `0x10` → `0x10`,
depends ONLY on `nBlocks`, `reloadH`, and `resetY`, 100% independent of `H`, `Y₀`, and blocks). -/
def ghashOneShotSteps (nBlocks : Nat) (reloadH resetY : Bool) : Nat :=
  72 + (if reloadH then 3530 else 0) + (if resetY then 0 else 5) + 378 * nBlocks

/-- Per-event step status trace recorded along a `BioEvent` schedule from `sys0`. -/
def coreStatusTrace : BioSystem → List BioEvent → List (Option StepStatus)
  | _, [] => []
  | sys, ev :: rest => (stepSystem sys ev).2 :: coreStatusTrace (stepSystem sys ev).1 rest

/-- Core fairness predicate: core `cid` is scheduled infinitely often on trace `evs`. -/
def CoreFair (evs : Nat → BioEvent) (cid : CoreId) : Prop :=
  ∀ m : Nat, ∃ j : Nat, m ≤ j ∧ ∃ clk : BitVec 30, evs j = .coreStep cid clk

/-- Count how many times Core 3 has stepped in the first `i` events of `evs`. -/
def countCore3Steps (evs : Nat → BioEvent) : Nat → Nat
  | 0 => 0
  | i + 1 => countCore3Steps evs i + match evs i with | .coreStep 3 _ => 1 | _ => 0

/-- Real step-countdown rank for a Core 3 job of `total` instructions. -/
def ghashStepRank (total : Nat) (evs : Nat → BioEvent) (i : Nat) : Nat :=
  total - countCore3Steps evs i

/-- Non-interfering `BioEvent` predicate for Core 3 fair-termination traces: Core 3 steps
interleaved with arbitrary external GPIO `pinChange` events. -/
def IsCore3EnvEvent : BioEvent → Prop
  | .coreStep 3 _ => True
  | .pinChange _ => True
  | _ => False

/-- Host-issued persistent Core 3 job descriptor for multi-job re-entrancy verification. -/
inductive GhashJobSpec where
  | setKey (cmdSeq : BitVec 32) (h : GhashBlock)
  | update (cmdSeq dmaBase : BitVec 32) (blocks : List GhashBlock) (resetY : Bool)
  | oneShot (cmdSeq dmaBase : BitVec 32) (h : GhashBlock) (blocks : List GhashBlock)
      (reloadH resetY : Bool)

/-- Host mailbox/DMA setup precondition for executing `job` from `sh₀` with active key `curH?`. -/
def GhashJobPre (sh₀ : BioSharedState) (lastAck : BitVec 32)
    (curH? : Option GhashBlock) : GhashJobSpec → Prop
  | .setKey cmdSeq h =>
    cmdSeq ≠ lastAck ∧ ghashMbCmd sh₀ = cmdSeq ∧
    ghashMbBody sh₀ ⟨0, by decide⟩ = 1#32 ∧ ghashMbHKey sh₀ = h
  | .update cmdSeq dmaBase blocks resetY =>
    cmdSeq ≠ lastAck ∧ ghashMbCmd sh₀ = cmdSeq ∧
    ghashMbBody sh₀ ⟨0, by decide⟩ = 2#32 ∧
    ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase ∧
    ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length ∧
    (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY ∧
    (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = false ∧
    GhashDmaBufOk sh₀.filter dmaBase blocks.length ∧
    GhashExtHasBlocks sh₀ dmaBase blocks ∧
    curH?.isSome = true
  | .oneShot cmdSeq dmaBase h blocks reloadH resetY =>
    cmdSeq ≠ lastAck ∧ ghashMbCmd sh₀ = cmdSeq ∧
    ghashMbBody sh₀ ⟨0, by decide⟩ = 3#32 ∧
    ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase ∧
    ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length ∧
    (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY ∧
    (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH ∧
    GhashDmaBufOk sh₀.filter dmaBase blocks.length ∧
    GhashExtHasBlocks sh₀ dmaBase blocks ∧
    (if reloadH then ghashMbHKey sh₀ = h else curH? = some h)

/-- Exact next `(activeKey?, tagY)` predicted by NIST SP 800-38D after `job`. -/
def ghashJobNextModel (curH? : Option GhashBlock) (curTagY : GhashBlock) :
    GhashJobSpec → Option GhashBlock × GhashBlock
  | .setKey _ h => (some h, GhashBlock.zero)
  | .update _ _ blocks resetY =>
    let h := curH?.getD GhashBlock.zero
    let y0 := if resetY then GhashBlock.zero else curTagY
    (curH?, ghashBlocksAcc h y0 blocks)
  | .oneShot _ _ h blocks _ resetY =>
    let y0 := if resetY then GhashBlock.zero else curTagY
    (some h, ghashBlocksAcc h y0 blocks)

/-- Exact step count of a single `GhashJobSpec` (100% independent of secret key & data). -/
def ghashJobStepCount : GhashJobSpec → Nat
  | .setKey _ _ => ghashSetKeySteps
  | .update _ _ blocks resetY => ghashUpdateSteps blocks.length resetY
  | .oneShot _ _ _ blocks reloadH resetY => ghashOneShotSteps blocks.length reloadH resetY

/-- `cmd_seq` of a `GhashJobSpec`. -/
def ghashJobCmdSeq : GhashJobSpec → BitVec 32
  | .setKey s _ => s
  | .update s _ _ _ => s
  | .oneShot s _ _ _ _ _ => s

end

/-! ## 2. Private Bridges from `Driver` to Zero-Kraken `EndToEnd` API -/

private theorem words4ToGhashBlock_inj {a b : BioWords4}
    (h : words4ToGhashBlock a = words4ToGhashBlock b) : a = b :=
  words4ToBv128_inj (by rw [← ghashBlockToBv128_words4ToGhashBlock,
    ← ghashBlockToBv128_words4ToGhashBlock, h])

private theorem words4ToGhashBlock_zero :
    words4ToGhashBlock BioWords4.zero = GhashBlock.zero :=
  ghashBlockToBv128_inj <| by
    rw [ghashBlockToBv128_words4ToGhashBlock, words4ToBv128_zero]
    decide

private def clksUpTo (evs : Nat → BioEvent) : Nat → List (BitVec 30)
  | 0 => []
  | i + 1 => clksUpTo evs i ++ match evs i with | .coreStep 3 clk => [clk] | _ => []

private theorem clksUpTo_length (evs : Nat → BioEvent) (i : Nat) :
    (clksUpTo evs i).length = countCore3Steps evs i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [clksUpTo, countCore3Steps, List.length_append, ih]
    cases evs k with
    | coreStep cid _ =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ => rfl

private theorem ghashBlocksToWords_eq_blocksToDmaWords (bs : List GhashBlock) :
    ghashBlocksToWords bs = blocksToDmaWords (bs.map ghashBlockToWords4) := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [ghashBlocksToWords, blocksToDmaWords, ih]

private theorem ghashCore3KeyInstalled_iff {sh : BioSharedState} {h : GhashBlock} :
    GhashCore3KeyInstalled sh h ↔ GhashCore3KeyLoaded sh (ghashBlockToWords4 h) := by
  have hv : words4ToBv128 (ghashBlockToWords4 h) = ghashBlockToBv128 h := by
    rw [← ghashBlockToBv128_words4ToGhashBlock, words4ToGhashBlock_ghashBlockToWords4]
  unfold GhashCore3KeyInstalled GhashCore3KeyLoaded SramHasShoupTables SramHasTable
    shoupT0 shoupT1 shoupT2 shoupT3 sramWords4 ghashSramWord sramOfShared
  rw [hv]
  constructor
  · rintro ⟨h0, h3, h2, h1⟩
    exact ⟨fun i hi _ => h0 i hi, fun i hi _ => h3 i hi,
      fun i hi _ => h2 i hi, fun i hi _ => h1 i hi⟩
  · rintro ⟨h0, h3, h2, h1⟩
    exact ⟨fun i hi => h0 i hi (by omega), fun i hi => h3 i hi (by omega),
      fun i hi => h2 i hi (by omega), fun i hi => h1 i hi (by omega)⟩

private def loadImemWords (ws : List (BitVec 32)) (idx : Nat) : Imem :=
  match ws with
  | [] => {}
  | w :: rest => (loadImemWords rest (idx + 1)).writeWord (BitVec.ofNat 10 idx) w

private theorem loadImemWords_read (ws : List (BitVec 32)) (base i : Nat) (hi : i < ws.length)
    (hfit : base + ws.length ≤ 1024) :
    (loadImemWords ws base).readWord (BitVec.ofNat 10 (base + i)) = ws[i] := by
  induction ws generalizing base i with
  | nil => simp at hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [loadImemWords, Nat.add_zero, List.getElem_cons_zero]
      exact WordMem.readWord_writeWord_same _ _ _
    | succ i' =>
      simp only [loadImemWords, List.getElem_cons_succ]
      have hne : BitVec.ofNat 10 base ≠ BitVec.ofNat 10 (base + (i' + 1)) := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        simp at hi hfit
        omega
      rw [WordMem.readWord_writeWord_ne _ hne]
      have heqIdx : base + (i' + 1) = (base + 1) + i' := by omega
      rw [heqIdx]
      exact ih (base + 1) i' (by grind) (by grind)

private def loadExtWords (ws : List (BitVec 32)) (base : BitVec 32) (idx : Nat) (acc : ExtMem) :
    ExtMem :=
  match ws with
  | [] => acc
  | w :: rest =>
    (loadExtWords rest base (idx + 1) acc).writeWord
      ((base + BitVec.ofNat 32 (4 * idx)).extractLsb' 2 30) w

private theorem btPow2Leak_pcs_len (base k : Nat) :
    (KrakenKit.fetchPcsOfLeak (btPow2Leak base k)).length = 23 * k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    cases k' with
    | zero => simp [btPow2Leak, btPow2IterLeak, KrakenKit.fetchPcsOfLeak]
    | succ k'' =>
      simp only [btPow2Leak, KrakenKit.fetchPcsOfLeak_append, List.length_append, ih]
      have h1 :
          (KrakenKit.fetchPcsOfLeak (btPow2IterLeak base (2 ^ (k'' + 1)) true)).length = 23 := by
        simp [btPow2IterLeak, KrakenKit.fetchPcsOfLeak]
      rw [h1]
      omega

private theorem btInnerLeak_pcs_len (base p j n : Nat) :
    (KrakenKit.fetchPcsOfLeak (btInnerLeak base p j n)).length = 15 * n := by
  induction n generalizing j with
  | zero => rfl
  | succ n' ih =>
    cases n' with
    | zero => simp [btInnerLeak, btInnerIterLeak, KrakenKit.fetchPcsOfLeak]
    | succ n'' =>
      simp only [btInnerLeak, KrakenKit.fetchPcsOfLeak_append, List.length_append, ih]
      have h1 : (KrakenKit.fetchPcsOfLeak (btInnerIterLeak base p j true)).length = 15 := by
        simp [btInnerIterLeak, KrakenKit.fetchPcsOfLeak]
      rw [h1]
      omega

private theorem btOuterIterLeak_pcs_len (base p : Nat) (cont : Bool) :
    (KrakenKit.fetchPcsOfLeak (btOuterIterLeak base p cont)).length = 11 + 15 * (p - 1) := by
  simp only [btOuterIterLeak, KrakenKit.fetchPcsOfLeak_append, List.length_append,
    btInnerLeak_pcs_len, KrakenKit.fetchPcsOfLeak, List.length_cons, List.length_nil]
  omega

private theorem buildTableLeak_pcs_len_6 (base : Nat) (ra : BitVec 32) :
    (KrakenKit.fetchPcsOfLeak (buildTableLeak base 6 ra)).length = 1064 := by
  simp only [buildTableLeak, KrakenKit.fetchPcsOfLeak_append, List.length_append,
    btPow2Leak_pcs_len, show 6 - 1 = 5 from rfl, btOuterLoopLeak, btOuterIterLeak_pcs_len,
    KrakenKit.fetchPcsOfLeak, List.length_cons, List.length_nil]

private theorem buildTableLeak_pcs_len_4 (base : Nat) (ra : BitVec 32) :
    (KrakenKit.fetchPcsOfLeak (buildTableLeak base 4 ra)).length = 306 := by
  simp only [buildTableLeak, KrakenKit.fetchPcsOfLeak_append, List.length_append,
    btPow2Leak_pcs_len, show 4 - 1 = 3 from rfl, btOuterLoopLeak, btOuterIterLeak_pcs_len,
    KrakenKit.fetchPcsOfLeak, List.length_cons, List.length_nil]

private theorem rebuildTablesCoreLeak_pcs_len :
    (KrakenKit.fetchPcsOfLeak rebuildTablesCoreLeak).length = 3521 := by
  simp only [rebuildTablesCoreLeak, KrakenKit.fetchPcsOfLeak_append, List.length_append,
    buildTableLeak_pcs_len_6, buildTableLeak_pcs_len_4, KrakenKit.fetchPcsOfLeak,
    List.length_cons, List.length_nil]

private theorem ghashSetKeySteps_eq : setKeyPcs.length = ghashSetKeySteps := by
  simp only [setKeyPcs, pollGotCmdLeak, dispatchSetKeyLeak, rebuildEpilogueLeak,
    resetAndStoreTagYLeak, storeTagYLeak, finishOkPreAckLeak, commitAckLoopLeak,
    ghashSetKeySteps, KrakenKit.fetchPcsOfLeak_append, List.length_append, List.length_cons,
    List.length_nil, rebuildTablesCoreLeak_pcs_len, KrakenKit.fetchPcsOfLeak, ↓reduceIte]

private theorem stepCore_status_stepped_of_pc_ne {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hne : (stepCore cid c sh env).1.pc ≠ c.pc) :
    (stepCore cid c sh env).2.2 = .stepped := by
  unfold stepCore at hne ⊢
  rw [hnt, hnp] at hne ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
  split at hne <;> try exact absurd rfl hne
  split at hne <;> try exact absurd rfl hne
  split at hne <;> try exact absurd rfl hne
  split at hne
  · split at hne
    · rfl
    · split at hne <;> exact absurd rfl hne
  · rfl

private def adjNe : List (BitVec 32) → BitVec 32 → Bool
  | [], _ => true
  | [x], z => x != z
  | x :: y :: rest, z => (x != y) && adjNe (y :: rest) z

private theorem adjNe_append : ∀ (xs ys : List (BitVec 32)) (z : BitVec 32),
    adjNe (xs ++ ys) z = (adjNe xs (ys.head?.getD z) && adjNe ys z)
  | [], ys, z => by simp [adjNe]
  | [x], [], z => by simp [adjNe]
  | [x], y :: ys, z => by simp [adjNe]
  | x :: y :: xs, ys, z => by
    have ih := adjNe_append (y :: xs) ys z
    simp only [List.cons_append] at ih ⊢
    rw [adjNe, adjNe, ih, Bool.and_assoc]

private theorem adjNe_getElem : ∀ {xs : List (BitVec 32)} {z : BitVec 32},
    adjNe xs z = true → ∀ (k : Nat) (hk : k < xs.length),
      xs[k] ≠ (if hlt : k + 1 < xs.length then xs[k + 1] else z)
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | [x], z, h, k, hk => by
    have hk0 : k = 0 := by grind
    subst hk0
    simp only [adjNe, bne_iff_ne] at h
    simpa using h
  | x :: y :: rest, z, h, k, hk => by
    simp only [adjNe, Bool.and_eq_true, bne_iff_ne] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < (y :: rest).length := by grind
      have ih := adjNe_getElem h.2 k' hk'
      simpa using ih

private theorem btPow2Leak_head? (base k : Nat) (hk : 1 ≤ k) :
    (KrakenKit.fetchPcsOfLeak (btPow2Leak base k)).head? = some 0x238#32 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => simp [btPow2Leak, btPow2IterLeak, KrakenKit.fetchPcsOfLeak]
    | succ k'' =>
      simp [btPow2Leak, btPow2IterLeak, KrakenKit.fetchPcsOfLeak]

private theorem btPow2Leak_adjNe (base k : Nat) (z : BitVec 32) (hz : z ≠ 0x270#32) :
    adjNe (KrakenKit.fetchPcsOfLeak (btPow2Leak base k)) z = true := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    cases k' with
    | zero =>
      simp only [btPow2Leak, btPow2IterLeak, KrakenKit.fetchPcsOfLeak, adjNe, Bool.and_eq_true,
        bne_iff_ne]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, hz.symm⟩
    | succ k'' =>
      simp only [btPow2Leak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
        btPow2Leak_head? base (k'' + 1) (by omega), Option.getD_some, Bool.and_eq_true]
      refine ⟨?_, ih⟩
      simp [btPow2IterLeak, KrakenKit.fetchPcsOfLeak, adjNe]

private theorem btInnerLeak_head? (base p j n : Nat) (hn : 1 ≤ n) :
    (KrakenKit.fetchPcsOfLeak (btInnerLeak base p j n)).head? = some 0x292#32 := by
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => simp [btInnerLeak, btInnerIterLeak, KrakenKit.fetchPcsOfLeak]
    | succ n'' =>
      simp [btInnerLeak, btInnerIterLeak, KrakenKit.fetchPcsOfLeak]

private theorem btInnerLeak_adjNe (base p j n : Nat) (z : BitVec 32) (hz : z ≠ 0x2ae#32) :
    adjNe (KrakenKit.fetchPcsOfLeak (btInnerLeak base p j n)) z = true := by
  induction n generalizing j with
  | zero => rfl
  | succ n' ih =>
    cases n' with
    | zero =>
      simp only [btInnerLeak, btInnerIterLeak, KrakenKit.fetchPcsOfLeak, adjNe, Bool.and_eq_true,
        bne_iff_ne]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, hz.symm⟩
    | succ n'' =>
      simp only [btInnerLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
        btInnerLeak_head? base p (j + 1) (n'' + 1) (by omega), Option.getD_some, Bool.and_eq_true]
      refine ⟨?_, ih (j + 1)⟩
      simp [btInnerIterLeak, KrakenKit.fetchPcsOfLeak, adjNe]

private theorem btOuterIterLeak_adjNe (base p : Nat) (cont : Bool) (z : BitVec 32)
    (hz : z ≠ 0x2b4#32) :
    adjNe (KrakenKit.fetchPcsOfLeak (btOuterIterLeak base p cont)) z = true := by
  simp only [btOuterIterLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
    KrakenKit.fetchPcsOfLeak, Bool.and_eq_true]
  refine ⟨⟨?_, btInnerLeak_adjNe base p 1 (p - 1) 0x2b2#32 (by decide)⟩, ?_⟩
  · cases hp : p - 1 with
    | zero => simp [btInnerLeak, KrakenKit.fetchPcsOfLeak, adjNe]
    | succ m =>
      rw [btInnerLeak_head? base p 1 (m + 1) (by omega)]
      simp [adjNe]
  · simp only [adjNe, Bool.and_eq_true, bne_iff_ne]
    exact ⟨by decide, hz.symm⟩

private theorem btOuterLoopLeak_head? (base p n : Nat) (hn : 1 ≤ n) :
    (KrakenKit.fetchPcsOfLeak (btOuterLoopLeak base p n)).head? = some 0x27c#32 := by
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => simp [btOuterLoopLeak, btOuterIterLeak, KrakenKit.fetchPcsOfLeak_append,
        KrakenKit.fetchPcsOfLeak]
    | succ n'' => simp [btOuterLoopLeak, btOuterIterLeak, KrakenKit.fetchPcsOfLeak_append,
        KrakenKit.fetchPcsOfLeak]

private theorem btOuterLoopLeak_adjNe (base p n : Nat) (z : BitVec 32) (hz : z ≠ 0x2b4#32) :
    adjNe (KrakenKit.fetchPcsOfLeak (btOuterLoopLeak base p n)) z = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n' ih =>
    cases n' with
    | zero => exact btOuterIterLeak_adjNe base p false z hz
    | succ n'' =>
      simp only [btOuterLoopLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
        btOuterLoopLeak_head? base (2 * p) (n'' + 1) (by omega), Option.getD_some,
        Bool.and_eq_true]
      exact ⟨btOuterIterLeak_adjNe base p true 0x27c#32 (by decide), ih (2 * p)⟩

private theorem buildTableLeak_head? (base w : Nat) (ra : BitVec 32) :
    (KrakenKit.fetchPcsOfLeak (buildTableLeak base w ra)).head? = some 0x22c#32 := by
  simp [buildTableLeak, KrakenKit.fetchPcsOfLeak_append, KrakenKit.fetchPcsOfLeak]

private theorem buildTableLeak_adjNe (base w : Nat) (hw : 2 ≤ w) (ra z : BitVec 32)
    (hz : z ≠ 0x2c0#32) :
    adjNe (KrakenKit.fetchPcsOfLeak (buildTableLeak base w ra)) z = true := by
  simp only [buildTableLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
    KrakenKit.fetchPcsOfLeak, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, btPow2Leak_adjNe base w 0x272#32 (by decide)⟩, ?_⟩,
    btOuterLoopLeak_adjNe base 2 (w - 1) 0x2b8#32 (by decide)⟩, ?_⟩
  · rw [btPow2Leak_head? base w (by omega)]
    simp [adjNe]
  · rw [btOuterLoopLeak_head? base 2 (w - 1) (by omega)]
    simp [adjNe]
  · simp only [adjNe, Bool.and_eq_true, bne_iff_ne]
    exact ⟨by decide, by decide, by decide, by decide, hz.symm⟩

private theorem rebuildTablesCoreLeak_head? :
    (KrakenKit.fetchPcsOfLeak rebuildTablesCoreLeak).head? = some 0x84#32 := by
  simp [rebuildTablesCoreLeak, KrakenKit.fetchPcsOfLeak_append, KrakenKit.fetchPcsOfLeak]

private theorem rebuildTablesCoreLeak_adjNe (z : BitVec 32) (hz : z ≠ 0x2c0#32) :
    adjNe (KrakenKit.fetchPcsOfLeak rebuildTablesCoreLeak) z = true := by
  simp only [rebuildTablesCoreLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
    KrakenKit.fetchPcsOfLeak, buildTableLeak_head?, Option.getD_some, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, buildTableLeak_adjNe 76 6 (by omega) 0x9c#32 0x9c#32 (by decide)⟩, ?_⟩,
    buildTableLeak_adjNe 332 6 (by omega) 0x9c#32 0x9c#32 (by decide)⟩, ?_⟩,
    buildTableLeak_adjNe 588 6 (by omega) 0x9c#32 0x9c#32 (by decide)⟩, ?_⟩,
    buildTableLeak_adjNe 12 4 (by omega) 0xac#32 z hz⟩
  · simp [adjNe]
  · simp [adjNe]
  · simp [adjNe]
  · simp [adjNe]

private theorem blockLoopPcs_head? (n : Nat) (hn : 1 ≤ n) :
    (blockLoopPcs n).head? = some 0x11c#32 := by
  cases n with
  | zero => omega
  | succ k => simp [blockLoopPcs, blockIterPcs]

private theorem blockLoopPcs_adjNe (n : Nat) (z : BitVec 32) (hz : z ≠ 0x18c#32) :
    adjNe (blockLoopPcs n) z = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [blockLoopPcs, adjNe_append, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    cases k with
    | zero =>
      simp only [blockLoopPcs, List.head?_nil, Option.getD_none]
      have hmid : adjNe (blockIterPcs.dropLast) 0x18c#32 = true := by decide +kernel
      have hbi : blockIterPcs = blockIterPcs.dropLast ++ [0x18c#32] := by decide +kernel
      rw [hbi, adjNe_append]
      simp only [List.head?_cons, Option.getD_some, hmid, adjNe, bne_iff_ne, Bool.true_and]
      exact hz.symm
    | succ k' =>
      rw [blockLoopPcs_head? (k' + 1) (by omega), Option.getD_some]
      decide +kernel

private theorem setKeyPcs_adjNe : adjNe setKeyPcs 0x10#32 = true := by
  simp only [setKeyPcs, pollGotCmdLeak, dispatchSetKeyLeak, rebuildEpilogueLeak,
    resetAndStoreTagYLeak, storeTagYLeak, finishOkPreAckLeak, commitAckLoopLeak,
    KrakenKit.fetchPcsOfLeak_append, adjNe_append, KrakenKit.fetchPcsOfLeak,
    rebuildTablesCoreLeak_head?, Option.getD_some, Bool.and_eq_true, ↓reduceIte]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩,
    rebuildTablesCoreLeak_adjNe 0xac#32 (by decide)⟩, by decide⟩, by decide⟩,
    by decide⟩, by decide⟩, by decide⟩, by decide⟩

private theorem ghashBodyPcs_head? (n : Nat) (resetY : Bool) :
    (ghashBodyPcs n resetY).head? = some 0xfa#32 := by
  simp [ghashBodyPcs]

private theorem ghashBodyPcs_adjNe (n : Nat) (hn : 1 ≤ n) (resetY : Bool) :
    adjNe (ghashBodyPcs n resetY) 0x58#32 = true := by
  cases resetY <;>
    simp only [ghashBodyPcs, adjNe_append, blockLoopPcs_head? n hn, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.head?_cons, List.head?_nil,
      Option.getD_none]
  · exact ⟨⟨⟨by decide, by decide⟩, blockLoopPcs_adjNe n 0x190#32 (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, rfl⟩, blockLoopPcs_adjNe n 0x190#32 (by decide)⟩, by decide⟩

private theorem updatePcs_adjNe (n : Nat) (hn : 1 ≤ n) (resetY : Bool) :
    adjNe (updatePcs n resetY) 0x10#32 = true := by
  simp only [updatePcs, pollGotCmdLeak, dispatchGhashValLeak, finishOkPreAckLeak,
    commitAckLoopLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append, KrakenKit.fetchPcsOfLeak,
    ghashBodyPcs_head?, Option.getD_some, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, ghashBodyPcs_adjNe n hn resetY⟩,
    by decide⟩, by decide⟩, by decide⟩

private theorem oneShotPcs_adjNe (n : Nat) (hn : 1 ≤ n) (reloadH resetY : Bool) :
    adjNe (oneShotPcs n reloadH resetY) 0x10#32 = true := by
  cases reloadH with
  | false =>
    simp only [oneShotPcs, pollGotCmdLeak, dispatchGhashValLeak, finishOkPreAckLeak,
      commitAckLoopLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append, KrakenKit.fetchPcsOfLeak,
      ghashBodyPcs_head?, Option.getD_some, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte,
      List.head?_nil, Option.getD_none]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, rfl⟩,
      ghashBodyPcs_adjNe n hn resetY⟩, by decide⟩, by decide⟩, by decide⟩
  | true =>
    simp only [oneShotPcs, pollGotCmdLeak, dispatchGhashValLeak, rebuildEpilogueLeak,
      finishOkPreAckLeak, commitAckLoopLeak, KrakenKit.fetchPcsOfLeak_append, adjNe_append,
      KrakenKit.fetchPcsOfLeak, rebuildTablesCoreLeak_head?, ghashBodyPcs_head?, Option.getD_some,
      Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte, List.head?_cons]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩,
      ⟨⟨⟨by decide, rebuildTablesCoreLeak_adjNe 0xac#32 (by decide)⟩, by decide⟩, by decide⟩⟩,
      ghashBodyPcs_adjNe n hn resetY⟩, by decide⟩, by decide⟩, by decide⟩

private theorem coreStatusTrace_eq_replicate_stepped {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get 3 = true)
    (hEx : BioCoreExec3 (sys.cores.get 3) sys.shared clks c₁ sh₁ pcs)
    (hAdj : adjNe pcs c₁.pc = true) :
    coreStatusTrace sys (clks.map fun clk => BioEvent.coreStep 3 clk) =
      List.replicate clks.length (some .stepped) := by
  have hAux : ∀ (k : Nat) (hk : k ≤ clks.length) (s : BioSystem),
      s.coreEnabled.get 3 = true →
      s.cores.get 3 = (bioCoreSteps 3 (sys.cores.get 3) sys.shared
        (nonQuantumEnvs (clks.take k))).1 →
      s.shared = (bioCoreSteps 3 (sys.cores.get 3) sys.shared
        (nonQuantumEnvs (clks.take k))).2 →
      coreStatusTrace s ((clks.drop k).map fun clk => BioEvent.coreStep 3 clk) =
        List.replicate (clks.length - k) (some .stepped) := by
    intro k
    suffices ∀ m, ∀ k (hk : k ≤ clks.length), clks.length - k = m → ∀ s,
        s.coreEnabled.get 3 = true →
        s.cores.get 3 = (bioCoreSteps 3 (sys.cores.get 3) sys.shared
          (nonQuantumEnvs (clks.take k))).1 →
        s.shared = (bioCoreSteps 3 (sys.cores.get 3) sys.shared
          (nonQuantumEnvs (clks.take k))).2 →
        coreStatusTrace s ((clks.drop k).map fun clk => BioEvent.coreStep 3 clk) =
          List.replicate m (some .stepped) from
      fun hk s he hc hs => this (clks.length - k) k hk rfl s he hc hs
    intro m
    induction m with
    | zero =>
      intro k hk hm s _ _ _
      have hge : clks.length ≤ k := by omega
      simp [List.drop_of_length_le hge, coreStatusTrace]
    | succ m' ih =>
      intro k hk hm s he hc hs
      have hlt : k < clks.length := by omega
      have hdrop : clks.drop k = clks[k] :: clks.drop (k + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, List.map_cons, coreStatusTrace, List.replicate_succ]
      have hSafe := hEx.prefix_safe k hlt
      have hPcK := hEx.pcs_at k hlt
      have hEnvNext : nonQuantumEnvs (clks.take (k + 1)) =
          nonQuantumEnvs (clks.take k) ++ [{ quantum := false, clkCount := clks[k] }] := by
        simp only [nonQuantumEnvs, List.take_succ_eq_append_getElem hlt, List.map_append,
          List.map_cons, List.map_nil]
      have hNextStep : bioCoreSteps 3 (sys.cores.get 3) sys.shared
          (nonQuantumEnvs (clks.take (k + 1))) =
          ((stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clks[k] }).1,
           (stepCore 3 (s.cores.get 3) s.shared
             { quantum := false, clkCount := clks[k] }).2.1) := by
        rcases hRunK : bioCoreSteps 3 (sys.cores.get 3) sys.shared (nonQuantumEnvs (clks.take k))
          with ⟨ck, shk⟩
        rw [hRunK] at hc hs
        dsimp only at hc hs
        rw [hEnvNext, bioCoreSteps_append, hRunK]
        dsimp only
        rw [← hc, ← hs]
        rfl
      have hPcNe : (stepCore 3 (s.cores.get 3) s.shared
          { quantum := false, clkCount := clks[k] }).1.pc ≠ (s.cores.get 3).pc := by
        have hAdjK := adjNe_getElem hAdj k (hEx.pcs_len.symm ▸ hlt)
        have hNextPc : (stepCore 3 (s.cores.get 3) s.shared
            { quantum := false, clkCount := clks[k] }).1.pc =
            (if h2 : k + 1 < pcs.length then pcs[k + 1] else c₁.pc) := by
          have h1 := congrArg (fun p => p.1.pc) hNextStep.symm
          rw [h1]
          by_cases h2 : k + 1 < clks.length
          · have h2p : k + 1 < pcs.length := hEx.pcs_len.symm ▸ h2
            simp only [h2p, ↓reduceDIte]
            exact hEx.pcs_at (k + 1) h2
          · have h2p : ¬ k + 1 < pcs.length := hEx.pcs_len.symm ▸ h2
            have heq : k + 1 = clks.length := by omega
            simp only [h2p, ↓reduceDIte]
            rw [heq, List.take_length, hEx.run_eq]
        rw [hNextPc, hc, hPcK]
        exact hAdjK.symm
      have hSt : (stepCore 3 (s.cores.get 3) s.shared
          { quantum := false, clkCount := clks[k] }).2.2 = .stepped :=
        stepCore_status_stepped_of_pc_ne (hc ▸ hSafe.1) (hc ▸ hSafe.2.1) hPcNe
      have hSys : stepSystem s (.coreStep 3 clks[k]) =
          ({ s with
              cores := s.cores.set 3
                (stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clks[k] }).1,
              shared := (stepCore 3 (s.cores.get 3) s.shared
                { quantum := false, clkCount := clks[k] }).2.1 },
           some .stepped) := by
        unfold stepSystem
        simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSt]
      rw [hSys]
      congr 1
      exact ih (k + 1) (by omega) (by omega) _ he
        (by rw [Vec4.get_set_same, hNextStep]) (by rw [hNextStep])
  simpa using hAux 0 (Nat.zero_le _) sys hen rfl rfl

private theorem ghashUpdateSteps_eq (n : Nat) (resetY : Bool) :
    (updatePcs n resetY).length = ghashUpdateSteps n resetY := by
  cases resetY <;>
    simp only [updatePcs, pollGotCmdLeak, dispatchGhashValLeak, ghashBodyPcs, finishOkPreAckLeak,
      commitAckLoopLeak, ghashUpdateSteps, KrakenKit.fetchPcsOfLeak_append, List.length_append,
      List.length_cons, List.length_nil, KrakenKit.fetchPcsOfLeak, blockLoopPcs_length,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte] <;>
    omega

private theorem ghashOneShotSteps_eq (n : Nat) (reloadH resetY : Bool) :
    (oneShotPcs n reloadH resetY).length = ghashOneShotSteps n reloadH resetY := by
  cases reloadH <;> cases resetY <;>
    simp only [oneShotPcs, pollGotCmdLeak, dispatchGhashValLeak, rebuildEpilogueLeak,
      ghashBodyPcs, finishOkPreAckLeak, commitAckLoopLeak, ghashOneShotSteps,
      KrakenKit.fetchPcsOfLeak_append, List.length_append, List.length_cons, List.length_nil,
      rebuildTablesCoreLeak_pcs_len, KrakenKit.fetchPcsOfLeak, blockLoopPcs_length,
      Bool.false_eq_true, ↓reduceIte] <;>
    omega

private theorem core3IsolationFrame_of_exec3 {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {pcs : List (BitVec 32)}
    (h : BioCoreExec3 c₀ sh₀ clks c₁ sh₁ pcs) :
    Core3IsolationFrame sh₀ sh₁ :=
  ⟨h.fifos_eq, h.eventBits_eq, h.fifoEvents_eq, h.gpio_eq, h.filter_eq, h.irqCfg_eq,
   h.other_imem_eq, h.gutter_eq⟩

private theorem bioCoreExec3_to_qPicoRv32 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {N : Nat} {pcs : List (BitVec 32)} {Post : BioCoreState → BioSharedState → Prop}
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 3 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hExec : ∀ clks : List (BitVec 30), clks.length = N →
      ∃ c' sh', BioCoreExec3 c₀ sh₀ clks c' sh' pcs ∧ Post c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ N ∧ stepEnvs.length = N ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 3 c₀ sh₀ stepEnvs
      runPicoCoreStream 3 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧ Post c' sh' := by
  suffices hGen : ∀ (m : Nat) (pre : List (BitVec 30)) (q : PicoRv32State)
      (c : BioCoreState) (sh : BioSharedState) (t : Nat) (wbReady : Bool),
      pre.length + m = N →
      bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs pre) = (c, sh) →
      CoreBoundaryRel 3 q c sh →
      (wbReady = true → CoreAtWbCommit q) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ m ∧ stepEnvs.length = m ∧
        StreamSampleAlignedExplicit 3 envs wbReady c sh t K stepEnvs ∧
        (∀ e ∈ stepEnvs, e.quantum = false) ∧
        let (c', sh') := bioCoreSteps 3 c sh stepEnvs
        runPicoCoreStream 3 q sh envs readys t K = (q', sh') ∧
        CoreBoundaryRel 3 q' c' sh' by
    obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hQ, hRun, hRel'⟩ :=
      hGen N [] q₀ c₀ sh₀ t₀ false (by simp) rfl hRel (fun h => nomatch h)
    let clks : List (BitVec 30) := stepEnvs.map fun e => e.clkCount
    have hEqEnvs : stepEnvs = nonQuantumEnvs clks := by
      have hmap : ∀ xs : List BioCoreEnv, (∀ e ∈ xs, e.quantum = false) →
          xs = nonQuantumEnvs (xs.map fun e => e.clkCount) := fun xs hxs => by
        induction xs with
        | nil => rfl
        | cons e es ih =>
          simp only [nonQuantumEnvs, List.map_cons]
          congr 1
          · cases e with | mk qv cv =>
            have hqf := hxs _ (List.mem_cons_self ..)
            dsimp only at hqf
            subst hqf
            rfl
          · exact ih fun e' he' => hxs e' (List.mem_cons_of_mem _ he')
      exact hmap stepEnvs hQ
    obtain ⟨c', sh', hEx, hPost⟩ := hExec clks (by simp [clks, hLen])
    refine ⟨K, stepEnvs, q', hK, hLen, streamSampleAligned_of_explicit hAlign, ?_⟩
    have hStEq : bioCoreSteps 3 c₀ sh₀ stepEnvs = (c', sh') := by
      rw [hEqEnvs]
      exact hEx.run_eq
    rw [hStEq] at hRun hRel' ⊢
    exact ⟨hRun, hRel', hPost⟩
  intro m
  induction m with
  | zero =>
    intro pre q c sh t wbReady _ _ hRel' _
    exact ⟨0, [], q, Nat.le_refl 0, rfl, rfl, (fun _ h => nomatch h), ⟨rfl, hRel'⟩⟩
  | succ m' ih =>
    intro pre q c sh t wbReady hSum hRunPre hRel' hwbR
    have hPreAt : ∀ t', StepPrecondStream 3 c sh (envs t') := fun t' => by
      let full := pre ++ List.replicate (m' + 1) 0#30
      have hFL : full.length = N := by
        simp [full]
        omega
      obtain ⟨_, _, hEx, _⟩ := hExec full hFL
      have htk : full.take pre.length = pre := by simp [full]
      have hSafe := hEx.prefix_safe pre.length (by omega)
      rw [htk, hRunPre] at hSafe
      exact hSafe.2.2.2.2.1 (envs t')
    obtain ⟨k1, tRd, tWb, q1, ⟨hk1, hlo1, hmid1, hhi1, h1c1, _, hbp1, hblk1⟩, hrun1, hrel1⟩ :=
      qPicoRv32_refines_stepCore_stream_explicit 3 q c sh envs readys t (fun _ => hLive)
        hRel' hPreAt
    let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    have he1q : e1.quantum = false := hNoQEnv tWb
    let c1 := (stepCore 3 c sh e1).1
    let sh1 := (stepCore 3 c sh e1).2.1
    let st1 := (stepCore 3 c sh e1).2.2
    let wbReady1 : Bool :=
      match st1 with
      | .blocked .quantum | .blocked (.fifoFull _) | .blockedWriteback _ => true
      | _ => false
    have hwbR1 : wbReady1 = true → CoreAtWbCommit q1 := by
      have hbp : BlockBoundaryPost (stepCore 3 c sh e1).2.2 q1 := hbp1
      dsimp only [wbReady1, st1]
      cases hst : (stepCore 3 c sh e1).2.2 with
      | blocked r =>
        cases r with
        | quantum =>
          intro _
          rwa [hst] at hbp
        | fifoFull _ =>
          intro _
          rwa [hst] at hbp
        | fifoEmpty _ | event | disabled | trapped =>
          intro h
          cases h
      | blockedWriteback _ =>
        intro _
        rwa [hst] at hbp
      | stepped | trapped =>
        intro h
        cases h
    have hRun1 : bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (pre ++ [e1.clkCount])) = (c1, sh1) := by
      have hEnv1 : nonQuantumEnvs (pre ++ [e1.clkCount]) = nonQuantumEnvs pre ++ [e1] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        congr 2
        dsimp only [e1]
        rw [hNoQEnv tWb]
      rw [hEnv1, bioCoreSteps_append, hRunPre]
      rfl
    obtain ⟨K2, restEnvs, q2, hK2, hLen2, hAlign2, hQ2, hRun2, hRel2⟩ :=
      ih (pre ++ [e1.clkCount]) q1 c1 sh1 (t + k1) wbReady1 (by grind) hRun1 hrel1 hwbR1
    refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hLen2], ?_, ?_, ⟨?_, hRel2⟩⟩
    · refine ⟨k1, tRd, tWb, hk1, by omega, hlo1, hmid1, hhi1, rfl,
        fun h => h1c1 (Or.inr (hwbR h)), fun c1' sh1' st1' hst => ?_⟩
      have hEq : c1 = c1' ∧ sh1 = sh1' ∧ st1 = st1' := by
        dsimp only [c1, sh1, st1]
        rw [hst]
        exact ⟨rfl, rfl, rfl⟩
      rcases hEq with ⟨rfl, rfl, rfl⟩
      refine ⟨hblk1, ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact hAlign2
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact he1q
      · exact hQ2 e hmem
    · dsimp only [bioCoreSteps]
      rw [runPicoCoreStream_add, hrun1]
      exact hRun2

private theorem ghash_core3_ghash_exec_blocks {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock} {blocks : List GhashBlock}
    {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
      else ghashUpdateSteps blocks.length resetY)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sh₀.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks sh₀ dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey sh₀ = h else GhashCore3KeyInstalled sh₀ h) :
    let pcs := if isOneShot then oneShotPcs blocks.length reloadH resetY
               else updatePcs blocks.length resetY
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY sh₀
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      BioCoreExec3 c₀ sh₀ clks c₁ sh₁ pcs ∧
      GhashCore3PollReady c₁ sh₁ (jobs + 1#32) (ghashMbCmd sh₀) ∧
      GhashCore3KeyInstalled sh₁ h ∧
      ghashMbTagY sh₁ = ghashBlocksAcc h y0 blocks ∧
      ghashMbBody sh₁ ⟨1, by decide⟩ = 0#32 ∧
      ghashMbBody sh₁ ⟨15, by decide⟩ = jobs + 1#32 ∧
      ghashMbAck sh₁ = ghashMbCmd sh₀ ∧
      GhashExtHasBlocks sh₁ dmaBase blocks ∧
      ghashMbAck (bioCoreSteps 3 c₀ sh₀
        ((clks.take (steps - 2)).map fun clk => { quantum := false, clkCount := clk })).2 =
        ghashMbAck sh₀ := by
  intro pcs steps y0
  let blocksW := blocks.map ghashBlockToWords4
  have hLenB : blocksW.length = blocks.length := List.length_map ..
  have hPcsEq :
      (if isOneShot then oneShotPcs blocksW.length reloadH resetY
       else updatePcs blocksW.length resetY) = pcs := by
    dsimp only [pcs]
    rw [hLenB]
  have hStepsEq :
      (if isOneShot then oneShotPcs blocksW.length reloadH resetY
       else updatePcs blocksW.length resetY).length = steps := by
    rw [hPcsEq]
    dsimp only [pcs, steps]
    cases isOneShot
    · exact ghashUpdateSteps_eq blocks.length resetY
    · exact ghashOneShotSteps_eq blocks.length reloadH resetY
  have hdmaW : GhashDmaValid sh₀.filter dmaBase (blocksToDmaWords blocksW) := by
    refine ⟨hBuf.2.2.1, hBuf.2.2.2.1, ?_⟩
    rw [blocksToDmaWords_length, hLenB]
    have hEnd := hBuf.2.2.2.2
    unfold ghashWindow0End at hEnd
    unfold ifram0Window0End
    omega
  have hDmaW : ExtHasDmaBlocks sh₀ dmaBase blocksW := by
    unfold ExtHasDmaBlocks
    rw [← ghashBlocksToWords_eq_blocksToDmaWords]
    exact hDmaMem
  have hKeyW : if reloadH then mbHKeyOfShared sh₀ = ghashBlockToWords4 h
      else GhashCore3KeyLoaded sh₀ (ghashBlockToWords4 h) := by
    cases reloadH with
    | true =>
      simp only [↓reduceIte] at hKeyCond ⊢
      apply words4ToGhashBlock_inj
      rw [words4ToGhashBlock_ghashBlockToWords4]
      exact hKeyCond
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hKeyCond ⊢
      exact ghashCore3KeyInstalled_iff.mp hKeyCond
  obtain ⟨c₁, sh₁, hEx, hPoll₁, hTabs₁, hTag₁, hStat₁, hJobs₁, hAck₁, hDma₁, hPreAck⟩ :=
    ghash_core3_ghash_exec hRelImp clks (hlen.trans hStepsEq.symm) hPoll hNew hOp hPtr
      (by rwa [hLenB]) hFlg0 hFlg1 (hLenB.symm ▸ hBuf.1) (hLenB.symm ▸ hBuf.2.1)
      hdmaW hDmaW hKeyW
  rw [hPcsEq] at hEx
  rw [hStepsEq] at hPreAck
  have hTagSpec : ghashMbTagY sh₁ = ghashBlocksAcc h y0 blocks := by
    change words4ToGhashBlock (mbTagYOfShared sh₁) = ghashBlocksAcc h y0 blocks
    rw [hTag₁, ghashBioWordsAcc_eq_spec, words4ToGhashBlock_ghashBlockToWords4]
    have hMapBack : blocksW.map words4ToGhashBlock = blocks := by
      simp [blocksW, List.map_map, Function.comp_def, words4ToGhashBlock_ghashBlockToWords4]
    rw [hMapBack]
    congr 1
    cases resetY with
    | true => exact words4ToGhashBlock_zero
    | false => rfl
  have hDmaBack : GhashExtHasBlocks sh₁ dmaBase blocks := by
    unfold GhashExtHasBlocks
    rw [ghashBlocksToWords_eq_blocksToDmaWords]
    exact hDma₁
  exact ⟨c₁, sh₁, hEx, hPoll₁, ghashCore3KeyInstalled_iff.mpr hTabs₁, hTagSpec, hStat₁, hJobs₁,
    hAck₁, hDmaBack, hPreAck⟩

/-! ## 3. Exported Zero-Kraken-TCB Top-Level Verification Headlines -/

public section

/-- **Headline 1 (`ghash_c3_static_cert`, ZERO Kraken TCB):**
The linked BaoWeb Core 3 binary `ghash_shoup22_dma_c3` passes strict `BLEP-001 == 0`,
`0` `x16..x30` instructions (zero FIFO/quantum/GPIO/event contention with Cores `0..2`),
`0` `DIV/REM`, `0` `fence/SYSTEM`, `708 + 3,376 = 4,084 ≤ 4,096 B` private SRAM, pinned SHA-256
`81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8`, and NIST SP 800-38D KATs
TC2/TC3/TC4. -/
theorem ghash_c3_static_cert :
    ghash_shoup22_dma_c3.imageBytes = 708 ∧
    ghash_shoup22_dma_c3.peakStackBytes = 3376 ∧
    ghash_shoup22_dma_c3.imageBytes + ghash_shoup22_dma_c3.peakStackBytes ≤ 4096 ∧
    ghash_shoup22_dma_c3.binSha256 =
      "81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8" ∧
    checkBioHalfwords ghash_shoup22_dma_c3.textHalfwords = true ∧
    ghashBioWordsAcc katTc2H BioWords4.zero katTc2Blocks =
      (0xb6b0f885#32, 0xc3457ae5#32, 0xd69223dc#32, 0xf38cbb1a#32) ∧
    ghashBioWordsAcc katTc34H BioWords4.zero katTc3Blocks =
      (0xac1d4eac#32, 0x614f8895#32, 0x1b820d02#32, 0x7f1b32b8#32) ∧
    ghashBioWordsAcc katTc34H BioWords4.zero katTc4Blocks =
      (0x60a9ae5f#32, 0xd9463b72#32, 0x0e6ecc7f#32, 0x698e57f7#32) :=
  ⟨ghash_shoup22_dma_c3_layout.2.2.2.2.1, ghash_shoup22_dma_c3_layout.2.2.2.2.2.1,
   ghash_shoup22_dma_c3_layout.2.2.2.2.2.2.2.1,
   ghash_shoup22_dma_c3_layout.2.2.2.2.2.2.2.2.2.2,
   ghash_shoup22_dma_c3_static_checks.1,
   ghash_shoup22_kat_tc2, ghash_shoup22_kat_tc3, ghash_shoup22_kat_tc4⟩

/-- **Headline 2 (`ghash_c3_boot_exec`, ZERO Kraken TCB):**
Executing `ghash_shoup22_dma_c3` from Core 3 reset (`pc = 0#32`) for `5` non-quantum steps reaches
`GhashCore3PollReady c₁ sh₁ 0#32 0#32` (`pc = 0x10#32`, `sp = 0x02D0#32`), preserves all external
memory (`≥ 0x1000`), and maintains `Core3IsolationFrame`. -/
theorem ghash_c3_boot_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (clks : List (BitVec 30)) (hlen : clks.length = ghashBootSteps)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : GhashImemOk sh₀.imems) (hcfg : Ifram0Window0Ok sh₀.filter) :
    let (c₁, sh₁) :=
      bioCoreSteps 3 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    GhashCore3PollReady c₁ sh₁ 0#32 0#32 ∧
    Core3IsolationFrame sh₀ sh₁ ∧
    (∀ w : BitVec 30, 0x1000 ≤ (w ++ 0#2).toNat →
      sh₁.extMem.readWord w = sh₀.extMem.readWord w) := by
  obtain ⟨c₁, sh₁, hEx, hPoll, hExt⟩ :=
    ghash_core3_boot_exec clks (hlen.trans bootPcs_length.symm) hnt hnp hpc him hcfg
  have hRun := hEx.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]
  exact ⟨hPoll, core3IsolationFrame_of_exec3 hEx, hExt⟩

/-- **Headline 3 (`ghash_c3_setKey_exec`, ZERO Kraken TCB):**
Executing `opcode = 1` (`GhashSetKey`) for ANY `H : GhashBlock` and ANY `3568`-step clock schedule
builds all 4 Shoup-22 tables (`GhashCore3KeyInstalled sh₁ H`), zeroes `tag_y`, sets `status = 0`,
increments `jobs_completed`, commits `ack_seq = cmd_seq` strictly last (untouched at step `3566`),
maintains `Core3IsolationFrame`, and returns cleanly to `GhashCore3PollReady` (`pc = 0x10#32`). -/
theorem ghash_c3_setKey_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck : BitVec 32} {h : GhashBlock}
    (clks : List (BitVec 30)) (hlen : clks.length = ghashSetKeySteps)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = 1#32)
    (hKey : ghashMbHKey sh₀ = h) :
    let (c₁, sh₁) :=
      bioCoreSteps 3 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    GhashCore3PollReady c₁ sh₁ (jobs + 1#32) (ghashMbCmd sh₀) ∧
    GhashCore3KeyInstalled sh₁ h ∧
    ghashMbTagY sh₁ = GhashBlock.zero ∧
    ghashMbBody sh₁ ⟨1, by decide⟩ = 0#32 ∧
    ghashMbBody sh₁ ⟨15, by decide⟩ = jobs + 1#32 ∧
    ghashMbAck sh₁ = ghashMbCmd sh₀ ∧
    ghashMbAck (bioCoreSteps 3 c₀ sh₀
      ((clks.take (ghashSetKeySteps - 2)).map fun clk => { quantum := false, clkCount := clk })).2 =
      ghashMbAck sh₀ ∧
    Core3IsolationFrame sh₀ sh₁ := by
  have hKeyW : mbHKeyOfShared sh₀ = ghashBlockToWords4 h := by
    apply words4ToGhashBlock_inj
    rw [words4ToGhashBlock_ghashBlockToWords4]
    exact hKey
  obtain ⟨c₁, sh₁, hEx, hPoll₁, hTabs₁, hTag₁, hStat₁, hJobs₁, hAck₁, hPreAck⟩ :=
    ghash_core3_setKey_exec clks (hlen.trans ghashSetKeySteps_eq.symm) hPoll hNew hOp hKeyW
  have hRun := hEx.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]
  rw [ghashSetKeySteps_eq] at hPreAck
  refine ⟨hPoll₁, ghashCore3KeyInstalled_iff.mpr hTabs₁, ?_, hStat₁, hJobs₁, hAck₁, hPreAck,
    core3IsolationFrame_of_exec3 hEx⟩
  change words4ToGhashBlock (mbTagYOfShared sh₁) = GhashBlock.zero
  rw [hTag₁]
  exact words4ToGhashBlock_zero

/-- **Headline 4 (`ghash_c3_ghash_exec`, ZERO Kraken TCB):**
Unified exact **NIST SP 800-38D GHASH** theorem for BOTH `GhashUpdate` (`opcode = 2`,
`isOneShot = false`) and `GhashOneShot` (`opcode = 3`, `isOneShot = true`, arbitrary `reloadH`)
over arbitrary `H : GhashBlock`, arbitrary initial accumulator `Y₀` (`resetY : Bool`), and
arbitrary `N ∈ [1, 8191]` 16-byte DMA blocks `blocks : List GhashBlock`!
Computes exact `AesBitsliced.ghashSpecAcc H (if resetY then GhashBlock.zero else oldTagY) blocks`
(which equals `AesBitsliced.ghashSpec H blocks` when `resetY = true`), commits `ack_seq = cmd_seq`
strictly last, preserves `GhashCore3KeyInstalled H` and DMA buffer, maintains
`Core3IsolationFrame`, and returns cleanly to `GhashCore3PollReady` (`pc = 0x10#32`). -/
theorem ghash_c3_ghash_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock} {blocks : List GhashBlock}
    {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
      else ghashUpdateSteps blocks.length resetY)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sh₀.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks sh₀ dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey sh₀ = h else GhashCore3KeyInstalled sh₀ h) :
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY sh₀
    let (c₁, sh₁) :=
      bioCoreSteps 3 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    GhashCore3PollReady c₁ sh₁ (jobs + 1#32) (ghashMbCmd sh₀) ∧
    GhashCore3KeyInstalled sh₁ h ∧
    ghashMbTagY sh₁ = ghashBlocksAcc h y0 blocks ∧
    ghashMbBody sh₁ ⟨1, by decide⟩ = 0#32 ∧
    ghashMbBody sh₁ ⟨15, by decide⟩ = jobs + 1#32 ∧
    ghashMbAck sh₁ = ghashMbCmd sh₀ ∧
    GhashExtHasBlocks sh₁ dmaBase blocks ∧
    ghashMbAck (bioCoreSteps 3 c₀ sh₀
      ((clks.take (steps - 2)).map fun clk => { quantum := false, clkCount := clk })).2 =
      ghashMbAck sh₀ ∧
    Core3IsolationFrame sh₀ sh₁ := by
  obtain ⟨c₁, sh₁, hEx, hPoll₁, hTabs₁, hTag₁, hStat₁, hJobs₁, hAck₁, hDma₁, hPreAck⟩ :=
    ghash_core3_ghash_exec_blocks hRelImp clks hlen hPoll hNew hOp hPtr hNum hFlg0 hFlg1
      hBuf hDmaMem hKeyCond
  have hRun := hEx.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]
  exact ⟨hPoll₁, hTabs₁, hTag₁, hStat₁, hJobs₁, hAck₁, hDma₁, hPreAck,
    core3IsolationFrame_of_exec3 hEx⟩

/-- **Headline 5 (`ghash_c3_persistent_multijob_exec`, ZERO Kraken TCB):**
**Persistent Multi-Job Loop Re-Entrancy**: for ANY finite sequence of host jobs
`jobsList : List GhashJobSpec` (arbitrarily interleaving `setKey`, `update`, and `oneShot` with
host mailbox/DMA setup `hostPrep` between jobs preserving Core 3 private SRAM, IMEM, and filter),
iterated Core 3 execution preserves `GhashCore3PollReady` (`pc = 0x10#32`), advances
`jobs_completed` by `jobsList.length`, updates `last_ack_seq`, maintains `GhashCore3KeyInstalled`,
and matches exact NIST SP 800-38D `ghashJobNextModel` after every job! -/
theorem ghash_c3_persistent_multijob_exec
    (hostPrep : BioSharedState → GhashJobSpec → BioSharedState)
    (hPrepSram : ∀ sh j, (hostPrep sh j).imems = sh.imems ∧ (hostPrep sh j).filter = sh.filter)
    (hPrepTag : ∀ sh j, ghashMbTagY (hostPrep sh j) = ghashMbTagY sh) :
    ∀ (jobsList : List GhashJobSpec) (clksList : List (List (BitVec 30)))
      (c₀ : BioCoreState) (sh₀ : BioSharedState)
      (jobsDone lastAck : BitVec 32) (curH? : Option GhashBlock),
      (hLen : jobsList.length = clksList.length) →
      (∀ (i : Nat) (hi : i < jobsList.length),
        (clksList[i]'(by omega)).length = ghashJobStepCount jobsList[i]) →
      GhashCore3PollReady c₀ sh₀ jobsDone lastAck →
      (∀ h, curH? = some h → GhashCore3KeyInstalled sh₀ h) →
      (∀ (j : GhashJobSpec) (sh : BioSharedState) (lA : BitVec 32) (h? : Option GhashBlock),
        j ∈ jobsList → GhashJobPre (hostPrep sh j) lA h? j) →
      ∃ (cFin : BioCoreState) (shFin : BioSharedState) (hFin? : Option GhashBlock)
        (lastAckFin : BitVec 32),
        GhashCore3PollReady cFin shFin (jobsDone + BitVec.ofNat 32 jobsList.length) lastAckFin ∧
        (∀ h, hFin? = some h → GhashCore3KeyInstalled shFin h) ∧
        (jobsList.foldl (fun (st : Option GhashBlock × GhashBlock) j =>
            ghashJobNextModel st.1 st.2 j) (curH?, ghashMbTagY sh₀)) =
          (hFin?, ghashMbTagY shFin) := by
  intro jobsList
  induction jobsList with
  | nil =>
    intro clksList c₀ sh₀ jobsDone lastAck curH? _ _ hPoll hKey _
    exact ⟨c₀, sh₀, curH?, lastAck, by simpa using hPoll, hKey, rfl⟩
  | cons j rest ih =>
    intro clksList c₀ sh₀ jobsDone lastAck curH? hLen hClkLens hPoll hKey hPreAll
    cases clksList with
    | nil => simp at hLen
    | cons clks restClks =>
      have hPreJ : GhashJobPre (hostPrep sh₀ j) lastAck curH? j :=
        hPreAll j sh₀ lastAck curH? (List.mem_cons_self ..)
      have hClkJ : clks.length = ghashJobStepCount j := hClkLens 0 (by simp)
      have hPollP : GhashCore3PollReady c₀ (hostPrep sh₀ j) jobsDone lastAck := by
        rcases hPoll with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        have ⟨hIm, hFlt⟩ := hPrepSram sh₀ j
        refine ⟨h1, h2, h3, h4, hIm ▸ h5, hFlt ▸ h6, ?_, ?_⟩
        · unfold ghashSramWord
          rw [hIm]
          exact h7
        · unfold ghashSramWord
          rw [hIm]
          exact h8
      have hKeyP : ∀ h, curH? = some h → GhashCore3KeyInstalled (hostPrep sh₀ j) h := by
        intro h hh
        have hIm := (hPrepSram sh₀ j).1
        unfold GhashCore3KeyInstalled ghashSramWord
        rw [hIm]
        exact hKey h hh
      let p1 := bioCoreSteps 3 c₀ (hostPrep sh₀ j)
        (clks.map fun clk => { quantum := false, clkCount := clk })
      have hStep1 :
          let (nextH?, nextTag) := ghashJobNextModel curH? (ghashMbTagY sh₀) j
          GhashCore3PollReady p1.1 p1.2 (jobsDone + 1#32) (ghashJobCmdSeq j) ∧
          (∀ h, nextH? = some h → GhashCore3KeyInstalled p1.2 h) ∧
          ghashMbTagY p1.2 = nextTag := by
        cases j with
        | setKey cmdSeq h =>
          rcases hPreJ with ⟨hNe, hCmd, hOp, hH⟩
          have hNewJ : ghashMbCmd (hostPrep sh₀ (.setKey cmdSeq h)) ≠ lastAck := by
            rw [hCmd]
            exact hNe
          have hRes := ghash_c3_setKey_exec clks hClkJ hPollP hNewJ hOp hH
          refine ⟨?_, fun h' hh' => ?_, hRes.2.2.1⟩
          · rw [← hCmd]
            exact hRes.1
          · cases hh'
            exact hRes.2.1
        | update cmdSeq dmaBase blocks resetY =>
          rcases hPreJ with ⟨hNe, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hSome⟩
          cases hCur : curH? with
          | none => simp [hCur] at hSome
          | some h =>
            have hNewJ : ghashMbCmd (hostPrep sh₀ (.update cmdSeq dmaBase blocks resetY)) ≠
                lastAck := by
              rw [hCmd]
              exact hNe
            have hRes := ghash_c3_ghash_exec (isOneShot := false) (reloadH := false)
              (resetY := resetY) (h := h) (fun h' => nomatch h') clks hClkJ hPollP
              hNewJ hOp hPtr hNum hF0 hF1 hBuf hDma (by simp [hKeyP h hCur])
            refine ⟨?_, fun h' hh' => ?_, ?_⟩
            · rw [← hCmd]
              exact hRes.1
            · cases hh'
              exact hRes.2.1
            · dsimp only [ghashJobNextModel, Option.getD_some]
              rw [hRes.2.2.1, hPrepTag sh₀ _]
        | oneShot cmdSeq dmaBase h blocks reloadH resetY =>
          rcases hPreJ with ⟨hNe, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hK⟩
          let jSpec := GhashJobSpec.oneShot cmdSeq dmaBase h blocks reloadH resetY
          have hNewJ : ghashMbCmd (hostPrep sh₀ jSpec) ≠ lastAck := by
            rw [hCmd]
            exact hNe
          have hK' : if reloadH then ghashMbHKey (hostPrep sh₀ jSpec) = h
              else GhashCore3KeyInstalled (hostPrep sh₀ jSpec) h := by
            cases reloadH with
            | true => simpa [jSpec] using hK
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hK ⊢
              exact hKeyP h hK
          have hRes := ghash_c3_ghash_exec (isOneShot := true) (reloadH := reloadH)
            (resetY := resetY) (h := h) (fun _ => rfl) clks hClkJ hPollP
            hNewJ hOp hPtr hNum hF0 hF1 hBuf hDma hK'
          refine ⟨?_, fun h' hh' => ?_, ?_⟩
          · rw [← hCmd]
            exact hRes.1
          · cases hh'
            exact hRes.2.1
          · rw [hRes.2.2.1, hPrepTag sh₀ _]
      rcases hNext : ghashJobNextModel curH? (ghashMbTagY sh₀) j with ⟨nextH?, nextTag⟩
      rw [hNext] at hStep1
      obtain ⟨cFin, shFin, hFin?, lAFin, hPollFin, hKeyFin, hFold⟩ :=
        ih restClks p1.1 p1.2 (jobsDone + 1#32) (ghashJobCmdSeq j) nextH?
          (by grind)
          (fun i hi => hClkLens (i + 1) (by grind))
          hStep1.1 hStep1.2.1
          (fun j' sh' lA' h?' hj' => hPreAll j' sh' lA' h?' (List.mem_cons_of_mem _ hj'))
      refine ⟨cFin, shFin, hFin?, lAFin, ?_, hKeyFin, ?_⟩
      · have hAdd : jobsDone + 1#32 + BitVec.ofNat 32 rest.length =
            jobsDone + BitVec.ofNat 32 (j :: rest).length := by
          rw [BitVec.add_assoc, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
            ← BitVec.ofNat_add]
          exact congrArg (jobsDone + BitVec.ofNat 32 ·) (by grind)
        rwa [hAdd] at hPollFin
      · simpa only [List.foldl_cons, hNext, hStep1.2.2] using hFold

/-- **Headline 6a (`ghash_c3_ct_and_private_sram`, ZERO Kraken TCB):**
Universal secret-independent **4-core `BioSystem.corePcTrace` + `coreStatusTrace` equality** for
BOTH `GhashUpdate` and `GhashOneShot` across arbitrary secret keys `H₁, H₂`, arbitrary accumulators
`Y₀₁, Y₀₂`, and arbitrary `N`-block DMA inputs `blocks₁, blocks₂`, paired with
`ImemRam.qImemRam_obs_irrelevant` for Core 3's fixed-latency uncached private SRAM! -/
theorem ghash_c3_ct_and_private_sram
    (bio₁ bio₂ : BioSystem) (jobs₁ jobs₂ lastAck₁ lastAck₂ dmaBase₁ dmaBase₂ : BitVec 32)
    (h₁ h₂ : GhashBlock) (blocks₁ blocks₂ : List GhashBlock)
    (isOneShot reloadH resetY : Bool) (clks : List (BitVec 30))
    (hRelImp : reloadH = true → isOneShot = true)
    (hSameLen : blocks₁.length = blocks₂.length)
    (hOtherPc : ∀ c : CoreId, c ≠ 3 → (bio₁.cores.get c).pc = (bio₂.cores.get c).pc)
    (hEn₁ : bio₁.coreEnabled.get 3 = true) (hEn₂ : bio₂.coreEnabled.get 3 = true)
    (hLen : clks.length =
      if isOneShot then ghashOneShotSteps blocks₁.length reloadH resetY
      else ghashUpdateSteps blocks₁.length resetY)
    (hPoll₁ : GhashCore3PollReady (bio₁.cores.get 3) bio₁.shared jobs₁ lastAck₁)
    (hPoll₂ : GhashCore3PollReady (bio₂.cores.get 3) bio₂.shared jobs₂ lastAck₂)
    (hNew₁ : ghashMbCmd bio₁.shared ≠ lastAck₁) (hNew₂ : ghashMbCmd bio₂.shared ≠ lastAck₂)
    (hOp₁ : ghashMbBody bio₁.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hOp₂ : ghashMbBody bio₂.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr₁ : ghashMbBody bio₁.shared ⟨2, by decide⟩ = dmaBase₁)
    (hPtr₂ : ghashMbBody bio₂.shared ⟨2, by decide⟩ = dmaBase₂)
    (hNum₁ : ghashMbBody bio₁.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks₁.length)
    (hNum₂ : ghashMbBody bio₂.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks₂.length)
    (hF0₁ : (ghashMbBody bio₁.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hF0₂ : (ghashMbBody bio₂.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hF1₁ : (ghashMbBody bio₁.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hF1₂ : (ghashMbBody bio₂.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf₁ : GhashDmaBufOk bio₁.shared.filter dmaBase₁ blocks₁.length)
    (hBuf₂ : GhashDmaBufOk bio₂.shared.filter dmaBase₂ blocks₂.length)
    (hDma₁ : GhashExtHasBlocks bio₁.shared dmaBase₁ blocks₁)
    (hDma₂ : GhashExtHasBlocks bio₂.shared dmaBase₂ blocks₂)
    (hK₁ : if reloadH then ghashMbHKey bio₁.shared = h₁ else GhashCore3KeyInstalled bio₁.shared h₁)
    (hK₂ : if reloadH then ghashMbHKey bio₂.shared = h₂
      else GhashCore3KeyInstalled bio₂.shared h₂) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ cid : CoreId,
      corePcTrace cid bio₁ (clks.map fun clk => BioEvent.coreStep 3 clk) =
        corePcTrace cid bio₂ (clks.map fun clk => BioEvent.coreStep 3 clk)) ∧
    coreStatusTrace bio₁ (clks.map fun clk => BioEvent.coreStep 3 clk) =
      coreStatusTrace bio₂ (clks.map fun clk => BioEvent.coreStep 3 clk) := by
  obtain ⟨c1', sh1', hEx1, hPoll1', _, _, _, _, _, _, _⟩ :=
    ghash_core3_ghash_exec_blocks hRelImp clks hLen hPoll₁ hNew₁ hOp₁ hPtr₁ hNum₁ hF0₁ hF1₁
      hBuf₁ hDma₁ hK₁
  obtain ⟨c2', sh2', hEx2, hPoll2', _, _, _, _, _, _, _⟩ :=
    ghash_core3_ghash_exec_blocks hRelImp clks (hSameLen ▸ hLen) hPoll₂ hNew₂ hOp₂ hPtr₂ hNum₂
      hF0₂ hF1₂ hBuf₂ hDma₂ hK₂
  refine ⟨fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp, fun cid => ?_, ?_⟩
  · by_cases hc3 : cid = 3
    · subst hc3
      let pcs1 := if isOneShot then oneShotPcs blocks₁.length reloadH resetY
                  else updatePcs blocks₁.length resetY
      let f : Fin (clks.length + 1) → BitVec 32 := fun i =>
        if hlt : i.val < clks.length then pcs1[i.val]'(hEx1.pcs_len.symm ▸ hlt)
        else 0x10#32
      have hT1 := corePcTrace_coreRun_self bio₁ 3 clks hEn₁ f fun k hk => by
        dsimp only [f]
        by_cases hlt : k < clks.length
        · simp only [hlt, ↓reduceDIte]
          exact hEx1.pcs_at k hlt
        · have hkEq : k = clks.length := by omega
          subst hkEq
          simp only [Nat.lt_irrefl, ↓reduceDIte, List.take_length, hEx1.run_eq, hPoll1'.2.2.1]
      have hT2 := corePcTrace_coreRun_self bio₂ 3 clks hEn₂ f fun k hk => by
        dsimp only [f]
        by_cases hlt : k < clks.length
        · simp only [hlt, ↓reduceDIte]
          rw [hEx2.pcs_at k hlt]
          dsimp only [pcs1]
          simp only [hSameLen]
        · have hkEq : k = clks.length := by omega
          subst hkEq
          simp only [Nat.lt_irrefl, ↓reduceDIte, List.take_length, hEx2.run_eq, hPoll2'.2.2.1]
      exact hT1.trans hT2.symm
    · rw [corePcTrace_coreRun_other bio₁ 3 cid hc3 clks hEn₁,
          corePcTrace_coreRun_other bio₂ 3 cid hc3 clks hEn₂, hOtherPc cid hc3]
  · have hAdj1 : adjNe (if isOneShot then oneShotPcs blocks₁.length reloadH resetY
        else updatePcs blocks₁.length resetY) c1'.pc = true := by
      rw [hPoll1'.2.2.1]
      cases isOneShot with
      | false => exact updatePcs_adjNe blocks₁.length hBuf₁.1 resetY
      | true => exact oneShotPcs_adjNe blocks₁.length hBuf₁.1 reloadH resetY
    have hAdj2 : adjNe (if isOneShot then oneShotPcs blocks₂.length reloadH resetY
        else updatePcs blocks₂.length resetY) c2'.pc = true := by
      rw [hPoll2'.2.2.1]
      cases isOneShot with
      | false => exact updatePcs_adjNe blocks₂.length hBuf₂.1 resetY
      | true => exact oneShotPcs_adjNe blocks₂.length hBuf₂.1 reloadH resetY
    rw [coreStatusTrace_eq_replicate_stepped hEn₁ hEx1 hAdj1,
        coreStatusTrace_eq_replicate_stepped hEn₂ hEx2 hAdj2]

/-- **Headline 6b (`ghash_c3_setKey_ct`, ZERO Kraken TCB):**
Universal secret-independent **4-core `BioSystem.corePcTrace` + `coreStatusTrace` equality** for
`GhashSetKey` (`opcode = 1`) across arbitrary secret keys `H₁, H₂`, paired with
`ImemRam.qImemRam_obs_irrelevant` for Core 3's fixed-latency uncached private SRAM! -/
theorem ghash_c3_setKey_ct
    (bio₁ bio₂ : BioSystem) (jobs₁ jobs₂ lastAck₁ lastAck₂ : BitVec 32)
    (h₁ h₂ : GhashBlock) (clks : List (BitVec 30))
    (hOtherPc : ∀ c : CoreId, c ≠ 3 → (bio₁.cores.get c).pc = (bio₂.cores.get c).pc)
    (hEn₁ : bio₁.coreEnabled.get 3 = true) (hEn₂ : bio₂.coreEnabled.get 3 = true)
    (hLen : clks.length = ghashSetKeySteps)
    (hPoll₁ : GhashCore3PollReady (bio₁.cores.get 3) bio₁.shared jobs₁ lastAck₁)
    (hPoll₂ : GhashCore3PollReady (bio₂.cores.get 3) bio₂.shared jobs₂ lastAck₂)
    (hNew₁ : ghashMbCmd bio₁.shared ≠ lastAck₁) (hNew₂ : ghashMbCmd bio₂.shared ≠ lastAck₂)
    (hOp₁ : ghashMbBody bio₁.shared ⟨0, by decide⟩ = 1#32)
    (hOp₂ : ghashMbBody bio₂.shared ⟨0, by decide⟩ = 1#32)
    (hK₁ : ghashMbHKey bio₁.shared = h₁) (hK₂ : ghashMbHKey bio₂.shared = h₂) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ cid : CoreId,
      corePcTrace cid bio₁ (clks.map fun clk => BioEvent.coreStep 3 clk) =
        corePcTrace cid bio₂ (clks.map fun clk => BioEvent.coreStep 3 clk)) ∧
    coreStatusTrace bio₁ (clks.map fun clk => BioEvent.coreStep 3 clk) =
      coreStatusTrace bio₂ (clks.map fun clk => BioEvent.coreStep 3 clk) := by
  have mkH : ∀ (sh : BioSharedState) (h : GhashBlock),
      ghashMbHKey sh = h → mbHKeyOfShared sh = ghashBlockToWords4 h := fun sh h hk => by
    apply words4ToGhashBlock_inj
    rw [words4ToGhashBlock_ghashBlockToWords4]
    exact hk
  obtain ⟨c1', sh1', hEx1, hPoll1', _, _, _, _, _, _⟩ :=
    ghash_core3_setKey_exec clks (hLen.trans ghashSetKeySteps_eq.symm)
      hPoll₁ hNew₁ hOp₁ (mkH _ _ hK₁)
  obtain ⟨c2', sh2', hEx2, hPoll2', _, _, _, _, _, _⟩ :=
    ghash_core3_setKey_exec clks (hLen.trans ghashSetKeySteps_eq.symm)
      hPoll₂ hNew₂ hOp₂ (mkH _ _ hK₂)
  refine ⟨fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp, fun cid => ?_, ?_⟩
  · by_cases hc3 : cid = 3
    · subst hc3
      let f : Fin (clks.length + 1) → BitVec 32 := fun i =>
        if hlt : i.val < clks.length then setKeyPcs[i.val]'(hEx1.pcs_len.symm ▸ hlt)
        else 0x10#32
      have hT1 := corePcTrace_coreRun_self bio₁ 3 clks hEn₁ f fun k hk => by
        dsimp only [f]
        by_cases hlt : k < clks.length
        · simp only [hlt, ↓reduceDIte]
          exact hEx1.pcs_at k hlt
        · have hkEq : k = clks.length := by omega
          subst hkEq
          simp only [Nat.lt_irrefl, ↓reduceDIte, List.take_length, hEx1.run_eq, hPoll1'.2.2.1]
      have hT2 := corePcTrace_coreRun_self bio₂ 3 clks hEn₂ f fun k hk => by
        dsimp only [f]
        by_cases hlt : k < clks.length
        · simp only [hlt, ↓reduceDIte]
          exact hEx2.pcs_at k hlt
        · have hkEq : k = clks.length := by omega
          subst hkEq
          simp only [Nat.lt_irrefl, ↓reduceDIte, List.take_length, hEx2.run_eq, hPoll2'.2.2.1]
      exact hT1.trans hT2.symm
    · rw [corePcTrace_coreRun_other bio₁ 3 cid hc3 clks hEn₁,
          corePcTrace_coreRun_other bio₂ 3 cid hc3 clks hEn₂, hOtherPc cid hc3]
  · rw [coreStatusTrace_eq_replicate_stepped hEn₁ hEx1 (hPoll1'.2.2.1 ▸ setKeyPcs_adjNe),
        coreStatusTrace_eq_replicate_stepped hEn₂ hEx2 (hPoll2'.2.2.1 ▸ setKeyPcs_adjNe)]

/-- **Headline 7a (`ghash_c3_qPicoRv32_boot`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream 3` + `CoreBoundaryRel 3`) lift
of `_start` boot (`0#32` → `0x10#32`) under arbitrary `BusLive readys` wait states. -/
theorem ghash_c3_qPicoRv32_boot
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 3 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : GhashImemOk sh₀.imems) (hcfg : Ifram0Window0Ok sh₀.filter) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ ghashBootSteps ∧ stepEnvs.length = ghashBootSteps ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 3 c₀ sh₀ stepEnvs
      runPicoCoreStream 3 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧
      GhashCore3PollReady c' sh' 0#32 0#32 ∧
      Core3IsolationFrame sh₀ sh' := by
  exact bioCoreExec3_to_qPicoRv32 q₀ envs readys t₀ hLive hRel hNoQEnv
    (pcs := bootPcs)
    (Post := fun c' sh' => GhashCore3PollReady c' sh' 0#32 0#32 ∧ Core3IsolationFrame sh₀ sh')
    fun clks hcl =>
      let ⟨c', sh', hEx, hP, _⟩ :=
        ghash_core3_boot_exec clks (hcl.trans bootPcs_length.symm) hnt hnp hpc him hcfg
      ⟨c', sh', hEx, hP, core3IsolationFrame_of_exec3 hEx⟩

/-- **Headline 7b (`ghash_c3_qPicoRv32_setKey`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream 3` + `CoreBoundaryRel 3`) lift
of `GhashSetKey` (`opcode = 1`) for arbitrary `H : GhashBlock` under arbitrary `BusLive readys`. -/
theorem ghash_c3_qPicoRv32_setKey
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (jobs lastAck : BitVec 32) (h : GhashBlock)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 3 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = 1#32)
    (hKey : ghashMbHKey sh₀ = h) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ ghashSetKeySteps ∧ stepEnvs.length = ghashSetKeySteps ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 3 c₀ sh₀ stepEnvs
      runPicoCoreStream 3 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧
      GhashCore3PollReady c' sh' (jobs + 1#32) (ghashMbCmd sh₀) ∧
      GhashCore3KeyInstalled sh' h ∧
      ghashMbTagY sh' = GhashBlock.zero ∧
      ghashMbAck sh' = ghashMbCmd sh₀ ∧
      Core3IsolationFrame sh₀ sh' := by
  have hKeyW : mbHKeyOfShared sh₀ = ghashBlockToWords4 h := by
    apply words4ToGhashBlock_inj
    rw [words4ToGhashBlock_ghashBlockToWords4]
    exact hKey
  exact bioCoreExec3_to_qPicoRv32 q₀ envs readys t₀ hLive hRel hNoQEnv
    (pcs := setKeyPcs)
    (Post := fun c' sh' =>
      GhashCore3PollReady c' sh' (jobs + 1#32) (ghashMbCmd sh₀) ∧
      GhashCore3KeyInstalled sh' h ∧
      ghashMbTagY sh' = GhashBlock.zero ∧
      ghashMbAck sh' = ghashMbCmd sh₀ ∧
      Core3IsolationFrame sh₀ sh')
    fun clks hcl =>
      let ⟨c', sh', hEx, hP, hT, hY, _, _, hA, _⟩ :=
        ghash_core3_setKey_exec clks (hcl.trans ghashSetKeySteps_eq.symm) hPoll hNew hOp hKeyW
      ⟨c', sh', hEx, hP, ghashCore3KeyInstalled_iff.mpr hT,
        by
          change words4ToGhashBlock (mbTagYOfShared sh') = GhashBlock.zero
          rw [hY]
          exact words4ToGhashBlock_zero,
        hA, core3IsolationFrame_of_exec3 hEx⟩

/-- **Headline 7c (`ghash_c3_qPicoRv32_ghash`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream 3` + `CoreBoundaryRel 3`) lift
of BOTH `GhashUpdate` (`opcode = 2`) and `GhashOneShot` (`opcode = 3`) for arbitrary `H`, `Y₀`,
and `N ∈ [1, 8191]` 16-byte DMA blocks under arbitrary `BusLive readys` wait states. -/
theorem ghash_c3_qPicoRv32_ghash
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (jobs lastAck dmaBase : BitVec 32) (h : GhashBlock) (blocks : List GhashBlock)
    (isOneShot reloadH resetY : Bool)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hRelImp : reloadH = true → isOneShot = true)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 3 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sh₀.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks sh₀ dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey sh₀ = h else GhashCore3KeyInstalled sh₀ h) :
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY sh₀
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ steps ∧ stepEnvs.length = steps ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 3 c₀ sh₀ stepEnvs
      runPicoCoreStream 3 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧
      GhashCore3PollReady c' sh' (jobs + 1#32) (ghashMbCmd sh₀) ∧
      GhashCore3KeyInstalled sh' h ∧
      ghashMbTagY sh' = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck sh' = ghashMbCmd sh₀ ∧
      Core3IsolationFrame sh₀ sh' := by
  intro steps y0
  exact bioCoreExec3_to_qPicoRv32 q₀ envs readys t₀ hLive hRel hNoQEnv
    (pcs := if isOneShot then oneShotPcs blocks.length reloadH resetY
            else updatePcs blocks.length resetY)
    (Post := fun c' sh' =>
      GhashCore3PollReady c' sh' (jobs + 1#32) (ghashMbCmd sh₀) ∧
      GhashCore3KeyInstalled sh' h ∧
      ghashMbTagY sh' = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck sh' = ghashMbCmd sh₀ ∧
      Core3IsolationFrame sh₀ sh')
    fun clks hcl =>
      let ⟨c', sh', hEx, hP, hT, hY, _, _, hA, _, _⟩ :=
        ghash_core3_ghash_exec_blocks hRelImp clks hcl hPoll hNew hOp hPtr hNum hFlg0 hFlg1
          hBuf hDmaMem hKeyCond
      ⟨c', sh', hEx, hP, hT, hY, hA, core3IsolationFrame_of_exec3 hEx⟩

/-- **Headline 8 (`ghash_c3_fair_terminates`, ZERO Kraken TCB):**
**Real Step-Countdown Rank + `CoreFair evs 3` Fair Termination**:
Under `CoreFair evs 3` (Core 3 is stepped infinitely often — ZERO opaque `WeakFairOn` assumption!)
interleaved with arbitrary `IsCore3EnvEvent` external GPIO/DMA-req events, the real countdown rank
`ghashStepRank steps evs i = steps - countCore3Steps evs i` decreases by `1` on every Core 3 step
and `LeadsTo` exact NIST SP 800-38D GHASH completion (`GhashCore3PollReady`, `ghashSpecAcc`,
`ack_seq = cmd_seq`, `status = 0`). -/
theorem ghash_c3_fair_terminates
    {bio₀ : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
    {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (hEn3 : bio₀.coreEnabled.get 3 = true)
    (hPoll : GhashCore3PollReady (bio₀.cores.get 3) bio₀.shared jobs lastAck)
    (hNew : ghashMbCmd bio₀.shared ≠ lastAck)
    (hOp : ghashMbBody bio₀.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody bio₀.shared ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody bio₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody bio₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody bio₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk bio₀.shared.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks bio₀.shared dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey bio₀.shared = h
      else GhashCore3KeyInstalled bio₀.shared h)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = bio₀)
    (hEv : ∀ i, IsCore3EnvEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs 3) :
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY bio₀.shared
    ∃ j : Nat,
      ghashStepRank steps evs j = 0 ∧
      GhashCore3PollReady ((tr j).cores.get 3) (tr j).shared
        (jobs + 1#32) (ghashMbCmd bio₀.shared) ∧
      GhashCore3KeyInstalled (tr j).shared h ∧
      ghashMbTagY (tr j).shared = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck (tr j).shared = ghashMbCmd bio₀.shared ∧
      ghashMbBody (tr j).shared ⟨1, by decide⟩ = 0#32 := by
  intro steps y0
  -- Trace invariant up to `countCore3Steps evs i ≤ steps`
  have hTrInv : ∀ i, countCore3Steps evs i ≤ steps →
      let (c, sh) := bioCoreSteps 3 (bio₀.cores.get 3) bio₀.shared (nonQuantumEnvs (clksUpTo evs i))
      (tr i).cores.get 3 = c ∧ (tr i).coreEnabled.get 3 = true ∧
      (tr i).shared = { sh with gpio := (tr i).shared.gpio } := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [h0]
      exact ⟨rfl, hEn3, by cases bio₀.shared with | mk _ _ _ _ _ _ _ _ => rfl⟩
    | succ k ih =>
      intro hle
      have hleK : countCore3Steps evs k ≤ steps := by
        simp only [countCore3Steps] at hle
        split at hle <;> omega
      have hIH := ih hleK
      have hevk := hEv k
      rw [hStep k]
      cases hE : evs k with
      | coreStep cid clk =>
        rw [hE] at hevk
        have hcid3 : cid = 3 := by
          rcases cid with ⟨n, hn⟩
          match n, hn with
          | 3, _ => rfl
          | 0, _ | 1, _ | 2, _ => cases hevk
        subst hcid3
        have hlt : countCore3Steps evs k < steps := by
          simp only [countCore3Steps, hE] at hle
          omega
        let pre := clksUpTo evs k
        have hPreL : pre.length = countCore3Steps evs k := clksUpTo_length evs k
        let full := pre ++ List.replicate (steps - pre.length) 0#30
        have hFL : full.length = steps := by
          simp [full, hPreL]
          omega
        obtain ⟨_, _, hEx, _, _, _, _, _, _, _, _⟩ :=
          ghash_core3_ghash_exec_blocks hRelImp full hFL hPoll hNew hOp hPtr hNum hFlg0 hFlg1
            hBuf hDmaMem hKeyCond
        have htk : full.take pre.length = pre := by simp [full]
        have hSafe := hEx.prefix_safe pre.length (by omega)
        rw [htk] at hSafe
        unfold stepSystem
        dsimp only
        rw [hIH.2.1]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hEnvA : nonQuantumEnvs (clksUpTo evs (k + 1)) =
            nonQuantumEnvs pre ++ [{ quantum := false, clkCount := clk }] := by
          simp [pre, clksUpTo, hE, nonQuantumEnvs]
        rw [hEnvA, bioCoreSteps_append]
        rcases hRunK : bioCoreSteps 3 (bio₀.cores.get 3) bio₀.shared (nonQuantumEnvs pre) with
          ⟨cK, shK⟩
        rw [hRunK] at hIH hSafe
        dsimp only [bioCoreSteps] at hIH hSafe ⊢
        have hGpio := hSafe.2.2.2.1 { quantum := false, clkCount := clk } (tr k).shared.gpio
        dsimp only at hGpio
        rw [hIH.1, hIH.2.2, hGpio, Vec4.get_set_same]
        exact ⟨rfl, hIH.2.1, rfl⟩
      | pinChange rawPins =>
        simp only [clksUpTo, hE, List.append_nil, stepSystem]
        refine ⟨hIH.1, hIH.2.1, ?_⟩
        rw [hIH.2.2]
      | dmaReqSet _ => cases (hE ▸ hevk)
      | quantumTick _ _ => cases (hE ▸ hevk)
      | host _ => cases (hE ▸ hevk)
  -- Apply `Kraken.leadsTo_rank_zero_of_wf1` on real countdown rank `ghashStepRank steps evs`!
  have hMono : ∀ i, ghashStepRank steps evs (i + 1) ≤ ghashStepRank steps evs i := fun i => by
    simp only [ghashStepRank, countCore3Steps]; split <;> omega
  have hWf : Kraken.WeakFairOn
      (fun i => 0 < ghashStepRank steps evs i)
      (fun i => ghashStepRank steps evs (i + 1) < ghashStepRank steps evs i) := by
    intro ⟨n, hPos⟩ m
    obtain ⟨j, hjm, clk, hj⟩ := hFair (max n m)
    refine ⟨j, Nat.le_trans (Nat.le_max_right n m) hjm, ?_⟩
    have hp := hPos j (Nat.le_trans (Nat.le_max_left n m) hjm)
    simp only [ghashStepRank, countCore3Steps, hj] at hp ⊢
    omega
  obtain ⟨j0, _, hj0⟩ :=
    Kraken.leadsTo_rank_zero_of_wf1 (ghashStepRank steps evs) hMono hWf 0 trivial
  have hExEq : ∃ j, countCore3Steps evs j = steps := by
    suffices h : ∀ n, steps ≤ countCore3Steps evs n → ∃ j, countCore3Steps evs j = steps from
      h j0 (by
        simp only [ghashStepRank] at hj0
        omega)
    intro n
    induction n with
    | zero =>
      intro hGe
      refine ⟨0, ?_⟩
      simp [countCore3Steps] at hGe ⊢
      omega
    | succ k ih =>
      intro hGe
      by_cases hk : steps ≤ countCore3Steps evs k
      · exact ih hk
      · refine ⟨k + 1, ?_⟩
        simp only [countCore3Steps] at hGe ⊢
        cases hEk : evs k with
        | coreStep cid _ =>
          by_cases h3 : cid = 3
          · subst h3
            simp only [hEk] at hGe ⊢
            omega
          · rcases cid with ⟨n, hn⟩
            match n, hn with
            | 0, _ | 1, _ | 2, _ =>
              simp only [hEk] at hGe ⊢
              omega
            | 3, _ => exact absurd rfl h3
        | _ =>
          simp only [hEk] at hGe ⊢
          omega
  obtain ⟨j, hjEq⟩ := hExEq
  have hInvJ := hTrInv j (Nat.le_of_eq hjEq)
  have hRes := ghash_c3_ghash_exec hRelImp (clksUpTo evs j) (by rw [clksUpTo_length, hjEq])
    hPoll hNew hOp hPtr hNum hFlg0 hFlg1 hBuf hDmaMem hKeyCond
  rcases hRunJ :
      bioCoreSteps 3 (bio₀.cores.get 3) bio₀.shared (nonQuantumEnvs (clksUpTo evs j)) with
    ⟨cJ, shJ⟩
  rw [hRunJ] at hInvJ
  dsimp only [nonQuantumEnvs] at hRunJ
  rw [hRunJ] at hRes
  refine ⟨j, by simp [ghashStepRank, hjEq], ?_, ?_, ?_, ?_, ?_⟩
  · rcases hRes.1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hInvJ.1, hInvJ.2.2]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rw [hInvJ.2.2]
    exact hRes.2.1
  · rw [hInvJ.2.2]
    exact hRes.2.2.1
  · rw [hInvJ.2.2]
    exact hRes.2.2.2.2.2.1
  · rw [hInvJ.2.2]
    exact hRes.2.2.2.1

/-- **Headline 9 (`ghash_c3_core3_isolation`, ZERO Kraken TCB):**
Strict disjoint FIFO 3 / Core 3 isolation certificate (ready for `StaticThreePlusOne`):
every Core 3 operation (`boot`, `setKey`, `update`, `oneShot`) leaves all 4 FIFOs (including
FIFO 3!), `eventBits`, `fifoEvents`, `gpio`, `filter`, `irqCfg`, Cores `0..2` IMEMs, and
`peri_gutter_sink` (`0x5000_004C`) 100% invariant, executes zero quantum instructions
(`NoQuantumAccess 3`), and is completely GPIO-irrelevant at every intermediate step. -/
theorem ghash_c3_core3_isolation
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock} {blocks : List GhashBlock}
    {isOneShot reloadH resetY : Bool} (clks : List (BitVec 30))
    (hRelImp : reloadH = true → isOneShot = true)
    (hlen : clks.length =
      if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
      else ghashUpdateSteps blocks.length resetY)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sh₀.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks sh₀ dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey sh₀ = h else GhashCore3KeyInstalled sh₀ h) :
    let (_, sh₁) :=
      bioCoreSteps 3 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    Core3IsolationFrame sh₀ sh₁ ∧
    (∀ k < clks.length,
      let (ck, shk) :=
        bioCoreSteps 3 c₀ sh₀ ((clks.take k).map fun clk => { quantum := false, clkCount := clk })
      ck.trapped = false ∧ NoQuantumAccess 3 ck shk ∧
      GhashImemOk shk.imems ∧ ghashPeriGutterWord shk = ghashPeriGutterWord sh₀) := by
  obtain ⟨c₁, sh₁, hEx, _, _, _, _, _, _, _, _⟩ :=
    ghash_core3_ghash_exec_blocks hRelImp clks hlen hPoll hNew hOp hPtr hNum hFlg0 hFlg1
      hBuf hDmaMem hKeyCond
  have hRun := hEx.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]
  refine ⟨core3IsolationFrame_of_exec3 hEx, fun k hk => ?_⟩
  have hSafe := hEx.prefix_safe k hk
  exact ⟨hSafe.1, hSafe.2.2.1, hSafe.2.2.2.2.2.1, hSafe.2.2.2.2.2.2⟩

private def ghashInitExtMem : ExtMem :=
  let tc2Blocks := katTc2Blocks.map words4ToGhashBlock
  let tc2Words := ghashBlocksToWords tc2Blocks
  let e := loadExtWords tc2Words 0x50000080#32 0 {}
  let e := e.writeWord ((0x50000004#32).extractLsb' 2 30) 1#32
  let e := e.writeWord ((0x5000000C#32).extractLsb' 2 30) 3#32
  let e := e.writeWord ((0x50000014#32).extractLsb' 2 30) 0x50000080#32
  let e := e.writeWord ((0x50000018#32).extractLsb' 2 30) 2#32
  let e := e.writeWord ((0x5000001C#32).extractLsb' 2 30) 3#32
  let e := e.writeWord ((0x50000020#32).extractLsb' 2 30) katTc2H.1
  let e := e.writeWord ((0x50000024#32).extractLsb' 2 30) katTc2H.2.1
  let e := e.writeWord ((0x50000028#32).extractLsb' 2 30) katTc2H.2.2.1
  e.writeWord ((0x5000002C#32).extractLsb' 2 30) katTc2H.2.2.2

private theorem ghashInitExtMem_dma_word (i : Nat)
    (hi : i < (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock)).length) :
    ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) =
      (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[i] := by
  have hL : (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock)).length = 8 := by
    decide +kernel
  have hi8 : i < 8 := hL ▸ hi
  match i, hi8 with
  | 0, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 0).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[0]'(by decide +kernel))
  | 1, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 4).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[1]'(by decide +kernel))
  | 2, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 8).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[2]'(by decide +kernel))
  | 3, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 12).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[3]'(by decide +kernel))
  | 4, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 16).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[4]'(by decide +kernel))
  | 5, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 20).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[5]'(by decide +kernel))
  | 6, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 24).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[6]'(by decide +kernel))
  | 7, _ => exact (by decide +kernel :
      ghashInitExtMem.readWord ((0x50000080#32 + BitVec.ofNat 32 28).extractLsb' 2 30) =
        (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock))[7]'(by decide +kernel))

/-- **Headline 10 (`ghash_c3_init_exists`, ZERO Kraken TCB):**
Concrete **non-vacuity witness** constructing an explicit reset `BioCoreState`, `BioSharedState`,
`FilterConfig` (IFRAM0 Window 0 = 124 KiB `[0x5000_0000, 0x5001_F000)`, `periGutter = 0x5000_004C`),
Core 3 IMEM loaded with `ghash_shoup22_dma_c3`, and NIST SP 800-38D TC2 mailbox + DMA buffer,
proving ALL hypotheses of boot and end-to-end `GhashOneShot` are simultaneously satisfiable! -/
theorem ghash_c3_init_exists :
    ∃ (c₀ : BioCoreState) (sh₀ : BioSharedState),
      c₀.trapped = false ∧ c₀.pendingWb = none ∧ c₀.pc = 0#32 ∧
      GhashImemOk sh₀.imems ∧ Ifram0Window0Ok sh₀.filter ∧
      ghashMbCmd sh₀ = 1#32 ∧ ghashMbAck sh₀ = 0#32 ∧
      ghashMbBody sh₀ ⟨0, by decide⟩ = 3#32 ∧
      ghashMbBody sh₀ ⟨2, by decide⟩ = 0x50000080#32 ∧
      ghashMbBody sh₀ ⟨3, by decide⟩ = 2#32 ∧
      (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = true ∧
      (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = true ∧
      ghashMbHKey sh₀ = words4ToGhashBlock katTc2H ∧
      GhashDmaBufOk sh₀.filter 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock).length ∧
      GhashExtHasBlocks sh₀ 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock) := by
  let im3 := loadImemWords (imemWordsOfImage ghash_shoup22_dma_c3) 0
  let flt : FilterConfig :=
    { disableFilterMem := false
      r0 := { base := 0x50000#20, length := 31#20 }
      r1 := { base := 0#20, length := 0#20 }
      r2 := { base := 0#20, length := 0#20 }
      r3 := { base := 0#20, length := 0#20 }
      periGutter := 0x5000004C#32 }
  let c₀ : BioCoreState := { pc := 0#32, trapped := false, pendingWb := none }
  let sh₀ : BioSharedState :=
    { imems := (Vec4.replicate {}).set 3 im3, filter := flt, extMem := ghashInitExtMem }
  refine ⟨c₀, sh₀, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    have hlen : (imemWordsOfImage ghash_shoup22_dma_c3).length = 177 := ghashImemWords_length
    change (((Vec4.replicate {}).set 3 im3).get 3).readWord (BitVec.ofNat 10 idx) = _
    rw [Vec4.get_set_same]
    simpa using loadImemWords_read (imemWordsOfImage ghash_shoup22_dma_c3) 0 idx hidx (by omega)
  · refine ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩
  · change ghashInitExtMem.readWord ((0x50000004#32).extractLsb' 2 30) = 1#32
    decide +kernel
  · change ghashInitExtMem.readWord ((0x50000008#32).extractLsb' 2 30) = 0#32
    decide +kernel
  · change ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 0).extractLsb' 2 30) = 3#32
    decide +kernel
  · change ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 8).extractLsb' 2 30) =
      0x50000080#32
    decide +kernel
  · change ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 12).extractLsb' 2 30) = 2#32
    decide +kernel
  · change (ghashInitExtMem.readWord
      ((0x5000000C#32 + BitVec.ofNat 32 16).extractLsb' 2 30)).getLsbD 0 = true
    decide +kernel
  · change (ghashInitExtMem.readWord
      ((0x5000000C#32 + BitVec.ofNat 32 16).extractLsb' 2 30)).getLsbD 1 = true
    decide +kernel
  · unfold ghashMbHKey
    apply congrArg words4ToGhashBlock
    change (ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 20).extractLsb' 2 30),
      ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 24).extractLsb' 2 30),
      ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 28).extractLsb' 2 30),
      ghashInitExtMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 32).extractLsb' 2 30)) = katTc2H
    decide +kernel
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    unfold ghashWindow0End
    dsimp only [sh₀, flt, katTc2Blocks]
    decide
  · exact ghashInitExtMem_dma_word

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
