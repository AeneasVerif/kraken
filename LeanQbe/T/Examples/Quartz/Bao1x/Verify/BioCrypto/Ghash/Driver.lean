/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Subr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Table
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb Core 3 Persistent Shoup-22 GHASH Driver (`BioCrypto.Ghash.Driver`)

Full control-flow, mailbox protocol, persistent loop re-entrancy, and `BioCoreExec3` lift for
BaoWeb's live-deployed Core 3 persistent `IFRAM0`-DMA Shoup-22 GHASH worker
(`ghash_shoup22_dma_c3`):

1. **Boot (`0x00` → `0x10`, `5` steps)**: initializes `sp = 0x02D0`, `jobs_completed = 0`,
   `last_ack_seq = 0`, landing at `mailbox_poll` (`0x10`).
2. **Shoup Table Rebuild (`0x82` → `0x44` / `0xfa`)**: composes `build_table_spec` 4×
   (`T3@0x0400`, `T2@0x0800`, `T1@0x0C00`, `T0@0x0300`) to establish `SramHasShoupTables H` with
   full address+PC `LeakTrace` 100% independent of `H`.
3. **All Persistent Mailbox Opcodes** (`0x10` → `0x10`, returning to `mailbox_poll`):
   - `opcode = 1` (`GhashSetKey`): builds `T0..T3` for `H`, zeroes `tag_y`, commits `ack_seq` last.
   - `opcode = 2` (`GhashUpdate`): validates DMA buffer, runs `block_loop_spec` (`N ∈ [1, 8191]`),
     writes exact NIST SP 800-38D GHASH into `tag_y`, preserves `T0..T3`, commits `ack_seq` last.
   - `opcode = 3` (`GhashOneShot`): optional `RELOAD_H_KEY` + optional `RESET_ACC_Y` + `N` blocks.
   - `opcode = 4` (`GhashResetState`) & `opcode = 0` (`Nop`): preserves `T0..T3`, commits `ack_seq`.
4. **Commit-Last Doorbell Invariant**: `ack_seq` (`0x5000_0008`) stays off-`dmem` (`mbAck? = none`)
   until `0x7c`, guaranteeing `ack_seq` is NEVER modified before `tag_y`, counters, and `status`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure Architectural State Predicates & Mailbox Accessors -/

/-- Core 3 private SRAM word accessor (`0x02D0 + 4*i`, `i < 844`). -/
def sramOfShared (sh : BioSharedState) (i : Fin 844) : BitVec 32 :=
  (sh.imems.get 3).readWord (BitVec.ofNat 10 (180 + i.val))

/-- Mailbox `cmd_seq` word (`0x5000_0004`). -/
def mbCmdOfShared (sh : BioSharedState) : BitVec 32 :=
  sh.extMem.readWord ((0x50000004#32).extractLsb' 2 30)

/-- Mailbox `ack_seq` word (`0x5000_0008`). -/
def mbAckOfShared (sh : BioSharedState) : BitVec 32 :=
  sh.extMem.readWord ((0x50000008#32).extractLsb' 2 30)

/-- Mailbox body word (`0x5000_000C + 4*i`, `i < 16`: `opcode..jobs_completed`). -/
def mbBodyOfShared (sh : BioSharedState) (i : Fin 16) : BitVec 32 :=
  sh.extMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)).extractLsb' 2 30)

/-- Mailbox `h_key[0..3]` (`0x5000_0020..0x2C`). -/
def mbHKeyOfShared (sh : BioSharedState) : BioWords4 :=
  (mbBodyOfShared sh ⟨5, by decide⟩, mbBodyOfShared sh ⟨6, by decide⟩,
   mbBodyOfShared sh ⟨7, by decide⟩, mbBodyOfShared sh ⟨8, by decide⟩)

/-- Mailbox `tag_y[0..3]` (`0x5000_0030..0x3C`). -/
def mbTagYOfShared (sh : BioSharedState) : BioWords4 :=
  (mbBodyOfShared sh ⟨9, by decide⟩, mbBodyOfShared sh ⟨10, by decide⟩,
   mbBodyOfShared sh ⟨11, by decide⟩, mbBodyOfShared sh ⟨12, by decide⟩)

/-- External DMA buffer word agreement for a list of 16-byte blocks `blocks`. -/
def ExtHasDmaBlocks (sh : BioSharedState) (dmaBase : BitVec 32)
    (blocks : List BioWords4) : Prop :=
  let ws := blocksToDmaWords blocks
  ∀ (i : Nat) (hi : i < ws.length),
    sh.extMem.readWord ((dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = ws[i]

/-- Persistent Core 3 worker invariant at `mailbox_poll` (`pc = 0x10#32`). -/
def GhashCore3AtPoll (c : BioCoreState) (sh : BioSharedState)
    (jobsCompleted lastAckSeq : BitVec 32) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x10#32 ∧
  c.regs.get .x2 = 0x02D0#32 ∧
  GhashCore3ImemLoaded sh.imems ∧
  Ifram0Window0Config sh.filter ∧
  sramOfShared sh ⟨10, by decide⟩ = jobsCompleted ∧
  sramOfShared sh ⟨11, by decide⟩ = lastAckSeq

/-- Core 3 SRAM holds valid Shoup-22 tables `T0..T3` for `h : BioWords4`. -/
def GhashCore3KeyLoaded (sh : BioSharedState) (h : BioWords4) : Prop :=
  SramHasShoupTables (sramOfShared sh) (words4ToBv128 h)

/-! ## 2. `BioKrakenRelScratch` Snapshot & Readback Bridges -/

private noncomputable def mkRegsOfCore (c : BioCoreState) : RegFile 32 :=
  { X1 := c.regs.get .x1, X2 := c.regs.get .x2, X3 := c.regs.get .x3, X4 := c.regs.get .x4,
    X5 := c.regs.get .x5, X6 := c.regs.get .x6, X7 := c.regs.get .x7, X8 := c.regs.get .x8,
    X9 := c.regs.get .x9, X10 := c.regs.get .x10, X11 := c.regs.get .x11, X12 := c.regs.get .x12,
    X13 := c.regs.get .x13, X14 := c.regs.get .x14, X15 := c.regs.get .x15,
    X26 := c.gpioMask, X27 := c.eventMask }

private theorem mkRegsOfCore_lt16 (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    (mkRegsOfCore c).get r = c.regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private noncomputable def mkSnapshotMem (sh : BioSharedState)
    (dmaBase : BitVec 32) (dmaWords : List (BitVec 32)) (ack? : Option (BitVec 32)) :
    GhashMemState where
  sram := sramOfShared sh
  mbCmd := mbCmdOfShared sh
  mbAck? := ack?
  mbBody := mbBodyOfShared sh
  dmaBase := dmaBase
  dmaWords := dmaWords

private theorem mkGhashRel_of_snapshot {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {dmaBase : BitVec 32} {dmaWords : List (BitVec 32)}
    {ack? : Option (BitVec 32)}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpcLt : pc < 2 ^ 32) (hpcEv : pc % 2 = 0)
    (him : GhashCore3ImemLoaded sh.imems) (hcfg : Ifram0Window0Config sh.filter)
    (hdma : GhashDmaValid sh.filter dmaBase dmaWords)
    (hack : ∀ v, ack? = some v → mbAckOfShared sh = v)
    (hdmaAg : ∀ (i : Nat) (hi : i < dmaWords.length),
      sh.extMem.readWord ((dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = dmaWords[i]) :
    let m := mkSnapshotMem sh dmaBase dmaWords ack?
    BioKrakenRelScratch 3 ghashImg 0#32 c sh
      ⟨⟨mkRegsOfCore c, mkGhashMem m, {}⟩, Int64.ofNat pc⟩ := by
  intro m
  have hinv := mkGhashMem_invariants hcfg m hdma
  refine ⟨⟨hnt, hnp, ?_, ?_, fun r hr => mkRegsOfCore_lt16 c r hr, ?_, hinv.1,
    ghashCodeMatchesImage him, ?_⟩, rfl, rfl⟩
  · rw [hpc]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt,
      Nat.testBit_zero, decide_eq_false_iff_not]; omega
  · rw [hpc]; exact (int64_ofNat_zx pc hpcLt).symm
  · exact bioMemAgrees_mkGhashMem hcfg m hdma (fun _ => rfl) rfl hack (fun _ => rfl) hdmaAg
  · intro a ha; simpa [ghashImg_size] using hinv.2.1 a ha

private theorem readback_sram {sh : BioSharedState} {c : BioCoreState}
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {pc : Int64}
    (hcfg : Ifram0Window0Config sh.filter) (hdma : GhashDmaValid sh.filter m.dmaBase m.dmaWords)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨⟨regs, mkGhashMem m, csrs⟩, pc⟩)
    (i : Fin 844) :
    sramOfShared sh i = m.sram i :=
  bioMemAgrees_sramWord hrel.memEq (loadInt_mkGhashMem_sram hcfg m hdma i)

private theorem readback_mbBody {sh : BioSharedState} {c : BioCoreState}
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {pc : Int64}
    (hcfg : Ifram0Window0Config sh.filter) (hdma : GhashDmaValid sh.filter m.dmaBase m.dmaWords)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨⟨regs, mkGhashMem m, csrs⟩, pc⟩)
    (i : Fin 16) :
    mbBodyOfShared sh i = m.mbBody i := by
  have h5 : 0x50005000 ≤ ifram0Window0End sh.filter := by
    unfold ifram0Window0End; have := hcfg.2.2.1; omega
  have hi := i.isLt
  exact bioMemAgrees_extWord hcfg hrel.memEq
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (loadInt_mkGhashMem_mbBody hcfg m hdma i)

private theorem readback_mbCmd {sh : BioSharedState} {c : BioCoreState}
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {pc : Int64}
    (hcfg : Ifram0Window0Config sh.filter) (hdma : GhashDmaValid sh.filter m.dmaBase m.dmaWords)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨⟨regs, mkGhashMem m, csrs⟩, pc⟩) :
    mbCmdOfShared sh = m.mbCmd := by
  have h5 : 0x50005000 ≤ ifram0Window0End sh.filter := by
    unfold ifram0Window0End; have := hcfg.2.2.1; omega
  exact bioMemAgrees_extWord hcfg hrel.memEq (by decide) (by decide)
    (by simp only [BitVec.toNat_ofNat]; omega)
    (loadInt_mkGhashMem_mbCmd hcfg m hdma)

private theorem readback_mbAck {sh : BioSharedState} {c : BioCoreState}
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {pc : Int64} {v : BitVec 32}
    (hcfg : Ifram0Window0Config sh.filter) (hdma : GhashDmaValid sh.filter m.dmaBase m.dmaWords)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨⟨regs, mkGhashMem m, csrs⟩, pc⟩)
    (hack : m.mbAck? = some v) :
    mbAckOfShared sh = v := by
  have h5 : 0x50005000 ≤ ifram0Window0End sh.filter := by
    unfold ifram0Window0End; have := hcfg.2.2.1; omega
  exact bioMemAgrees_extWord hcfg hrel.memEq (by decide) (by decide)
    (by simp only [BitVec.toNat_ofNat]; omega)
    (loadInt_mkGhashMem_mbAck hcfg m hdma v hack)

private theorem readback_dma {sh : BioSharedState} {c : BioCoreState}
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {pc : Int64}
    (hcfg : Ifram0Window0Config sh.filter) (hdma : GhashDmaValid sh.filter m.dmaBase m.dmaWords)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨⟨regs, mkGhashMem m, csrs⟩, pc⟩)
    (i : Nat) (hi : i < m.dmaWords.length) :
    sh.extMem.readWord ((m.dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) =
      m.dmaWords[i] := by
  have hlo := hdma.2.1; have hhi := hdma.2.2; have hal := hdma.1
  have hend : ifram0Window0End sh.filter ≤ 0x5001F000 := by
    unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
  exact bioMemAgrees_extWord hcfg hrel.memEq
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (loadInt_mkGhashMem_dma hcfg m hdma hi)

private theorem readback_pc {c : BioCoreState} {sh : BioSharedState}
    {d : MachineData 32} {pc : Nat} (hpcLt : pc < 2 ^ 32)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨d, Int64.ofNat pc⟩) :
    c.pc = BitVec.ofNat 32 pc := by
  have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel.pcEq
  dsimp only at h
  have hl : (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc :=
    int64_ofNat_sw32 pc hpcLt
  have hr : (Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec.setWidth 32 = c.pc := by wnf_omega
  rw [hl, hr] at h; exact h.symm

private theorem mbAck_preserved_of_offDmem {sh₀ sh₁ : BioSharedState} {m : GhashMemState}
    (hcfg : Ifram0Window0Config sh₀.filter) (hdma : GhashDmaValid sh₀.filter m.dmaBase m.dmaWords)
    (hnone : m.mbAck? = none) (hoff : bioOffDmemPreserved 3 (mkGhashMem m) sh₀ sh₁) :
    mbAckOfShared sh₁ = mbAckOfShared sh₀ := by
  refine hoff.2.2 ((0x50000008#32).extractLsb' 2 30) fun k hk => ?_
  have heq : ((0x50000008#32).extractLsb' 2 30 ++ 0#2) + BitVec.ofNat 32 k =
      0x50000008#32 + BitVec.ofNat 32 k := by wnf_omega
  rw [heq]; exact (mkGhashMem_invariants hcfg m hdma).2.2.2.2 hnone k hk

/-! ## 3. The 4 `c.mv rd, x31` Cycle-Counter `bioDecode` Facts -/

private theorem bioDec_0x26 :
    bioDecode (readU16LE ghashImg 0x26) (readU32LE ghashImg 0x26) =
      some ⟨⟨.ADD .x12 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x12⟩ :=
  ghashClkBioDecode_all.1

private theorem bioDec_0x58 :
    bioDecode (readU16LE ghashImg 0x58) (readU32LE ghashImg 0x58) =
      some ⟨⟨.ADD .x14 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x14⟩ :=
  ghashClkBioDecode_all.2.1

private theorem bioDec_0x82 :
    bioDecode (readU16LE ghashImg 0x82) (readU32LE ghashImg 0x82) =
      some ⟨⟨.ADD .x15 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x15⟩ :=
  ghashClkBioDecode_all.2.2.1

private theorem bioDec_0xac :
    bioDecode (readU16LE ghashImg 0xac) (readU32LE ghashImg 0xac) =
      some ⟨⟨.ADD .x15 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x15⟩ :=
  ghashClkBioDecode_all.2.2.2

private theorem ctReach_eq_leak {s1 s2 : MachineState 32} {L1 L2 : LeakTrace 32}
    (h : CtReach s1 s2 L1) (heq : L1 = L2) : CtReach s1 s2 L2 := heq ▸ h

private theorem ghashPureLeak_eq {L1 L2 : LeakTrace 32}
    (h : GhashPureLeak L1) (heq : L1 = L2) : GhashPureLeak L2 := heq ▸ h

private theorem bv32_and_bit0 (x : BitVec 32) : ((x &&& 1#32) != 0#32) = x.getLsbD 0 := by
  have h1 : (x &&& 1#32).toNat = x.toNat % 2 := by wnf_omega
  have h2 : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_zero]
  rw [h2]; cases h : x.toNat % 2 with
  | zero =>
    have hz : x &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl)
    rw [hz]; rfl
  | succ k =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hne : x &&& 1#32 ≠ 0#32 := fun heq => by
      have := congrArg BitVec.toNat heq; rw [h1, h] at this; exact absurd this (by decide)
    rw [bne_iff_ne.mpr hne]; rfl

private theorem bv32_and_bit1 (x : BitVec 32) : ((x &&& 2#32) != 0#32) = x.getLsbD 1 := by
  have h1 : x &&& 2#32 = if x.getLsbD 1 then 2#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i with
    | 0 => cases x.getLsbD 1 <;> simp
    | 1 =>
      cases h : x.getLsbD 1 <;> (simp only [BitVec.getLsbD_and, h]; decide)
    | k + 2 =>
      have h2 : (2#32 : BitVec 32).getLsbD (k + 2) = false := by
        have hpow : 2 ^ 2 ≤ 2 ^ (k + 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 2 by omega)
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (show 2 < 2 ^ (k + 2) by omega)]
      cases x.getLsbD 1 <;> simp [BitVec.getLsbD_and, h2]
  rw [h1]; cases x.getLsbD 1 <;> decide

/-! ## 4. Pure `CtReach` Driver Segments & Exact Leak Traces -/

/-- Exact `LeakTrace` of `_start` boot (`0x00` → `0x10`, `5` instructions). -/
noncomputable def bootLeak : LeakTrace 32 :=
  [ .fetch 0x0#32 4, .fetch 0x4#32 4, .fetch 0x8#32 4,
    .fetch 0xc#32 2, .store 0x02F8#32 .W32,
    .fetch 0xe#32 2, .store 0x02FC#32 .W32 ]

theorem boot_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) :
    let regs' := regs.set .x2 0x02D0#32
    let sram' := wordArrSet (wordArrSet m.sram ⟨10, by decide⟩ 0#32) ⟨11, by decide⟩ 0#32
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x0⟩
      ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0x10⟩ bootLeak ∧
    GhashPureLeak bootLeak := by
  let r1 := regs.set .x2 0x1000#32
  let r2 := r1.set .x2 0x0800#32
  let r3 := r2.set .x2 0x02D0#32
  have hr3 : r3 = regs.set .x2 0x02D0#32 := by
    simp [r3, r2, r1, RegFile.set_set_same]
  let m1 := { m with sram := wordArrSet m.sram ⟨10, by decide⟩ 0#32 }
  have i0 := ct_lui_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x1000#32) dec_0x0.1 (by decide)
  have i1 := ct_addi_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0x0800#32)
    dec_0x4.1 (by simp [r1])
  have i2 := ct_addi_v (d := ⟨r2, mkGhashMem m, csrs⟩) (v := 0x02D0#32)
    dec_0x8.1 (by simp [r2])
  have i3 := ct_sw_sram_f (idx := ⟨10, by decide⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma dec_0xc.1 (by simp [r3])
  have i4 := ct_sw_sram_f (idx := ⟨11, by decide⟩) (regs := r3) (m := m1) (csrs := csrs)
    hcfg hdma dec_0xe.1 (by simp [r3])
  have hall := i0.trans (i1.trans (i2.trans (i3.trans i4)))
  refine ⟨by simpa [bootLeak, hr3, m1] using hall, ?_⟩
  intro e he
  simp only [bootLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dec_0x0.2, by decide⟩
  · exact ⟨dec_0x4.2, by decide⟩
  · exact ⟨dec_0x8.2, by decide⟩
  · exact ⟨dec_0xc.2, by decide⟩
  · decide
  · exact ⟨dec_0xe.2, by decide⟩
  · decide

/-- Exact `LeakTrace` of `mailbox_poll` detecting a new command (`0x10` → `0x26`, `5` steps). -/
noncomputable def pollGotCmdLeak : LeakTrace 32 :=
  [ .fetch 0x10#32 4, .fetch 0x14#32 2, .load 0x02FC#32 .W32,
    .fetch 0x16#32 2, .load 0x50000004#32 .W32,
    .fetch 0x18#32 4, .branch true,
    .fetch 0x24#32 2, .store 0x02E0#32 .W32 ]

private theorem poll_got_cmd_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32)
    (hnew : m.mbCmd ≠ m.sram ⟨11, by decide⟩) :
    let r1 := regs.set .x13 0x50000000#32
    let r2 := r1.set .x15 (m.sram ⟨11, by decide⟩)
    let r3 := r2.set .x14 m.mbCmd
    let m' := { m with sram := wordArrSet m.sram ⟨4, by decide⟩ m.mbCmd }
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x10⟩
      ⟨⟨r3, mkGhashMem m', csrs⟩, Int64.ofNat 0x26⟩ pollGotCmdLeak ∧
    GhashPureLeak pollGotCmdLeak := by
  let r1 := regs.set .x13 0x50000000#32
  let r2 := r1.set .x15 (m.sram ⟨11, by decide⟩)
  let r3 := r2.set .x14 m.mbCmd
  have i0 := ct_lui_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x50000000#32)
    dec_0x10.1 (by decide)
  have i1 := ct_lw_sram_f (idx := ⟨11, by decide⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma dec_0x14.1 (by simp [r1, hsp])
  have i2 := ct_lw_mbCmd_f (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0x16.1 (by simp [r2, r1])
  have hne : (r3.get .x14 != r3.get .x15) = true := by
    simp only [r3, r2, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, bne_iff_ne]
    exact hnew
  have i3 := ct_branch (d := ⟨r3, mkGhashMem m, csrs⟩) (pc := 0x18) (sz := 4) (tgt := 0x24)
    (taken := true) (by decide) (by decide) (by decide) dec_0x18.1
    (Or.inr (Or.inl ⟨.x14, .x15, 12, rfl, hne, by decide⟩))
  have i4 := ct_sw_sram_f (idx := ⟨4, by decide⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma dec_0x24.1 (by simp [r3, r2, r1, hsp])
  have hi4m : r3.get .x14 = m.mbCmd := by simp [r3]
  rw [hi4m] at i4
  have hall := i0.trans (i1.trans (i2.trans (i3.trans i4)))
  refine ⟨ctReach_eq_leak hall rfl, ?_⟩
  intro e he
  simp only [pollGotCmdLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dec_0x10.2, by decide⟩
  · exact ⟨dec_0x14.2, by decide⟩
  · trivial
  · exact ⟨dec_0x16.2, by decide⟩
  · trivial
  · exact ⟨dec_0x18.2, by decide⟩
  · trivial
  · exact ⟨dec_0x24.2, by decide⟩
  · decide

/-- Exact deterministic `LeakTrace` of `rebuild_tables_from_mb` core (`0x84` → `0xac`),
**100% independent of secret key `H`**. -/
noncomputable def rebuildTablesCoreLeak : LeakTrace 32 :=
  [ .fetch 0x84#32 2, .store 0x02DC#32 .W32,
    .fetch 0x86#32 2, .load 0x50000020#32 .W32,
    .fetch 0x88#32 2, .load 0x50000024#32 .W32,
    .fetch 0x8a#32 2, .load 0x50000028#32 .W32,
    .fetch 0x8c#32 2, .load 0x5000002C#32 .W32,
    .fetch 0x8e#32 4, .fetch 0x92#32 4, .fetch 0x96#32 4,
    .fetch 0x9a#32 2, .jump ] ++
  buildTableLeak 76 6 0x9c#32 ++
  [ .fetch 0x9c#32 4, .fetch 0xa0#32 4, .fetch 0xa4#32 2, .branch true,
    .fetch 0x9a#32 2, .jump ] ++
  buildTableLeak 332 6 0x9c#32 ++
  [ .fetch 0x9c#32 4, .fetch 0xa0#32 4, .fetch 0xa4#32 2, .branch true,
    .fetch 0x9a#32 2, .jump ] ++
  buildTableLeak 588 6 0x9c#32 ++
  [ .fetch 0x9c#32 4, .fetch 0xa0#32 4, .fetch 0xa4#32 2, .branch false,
    .fetch 0xa6#32 2, .fetch 0xa8#32 2, .fetch 0xaa#32 2, .jump ] ++
  buildTableLeak 12 4 0xac#32

private theorem rebuild_tables_core_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {h : BitVec 128}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hH : (m.mbBody ⟨5, by decide⟩, m.mbBody ⟨6, by decide⟩,
           m.mbBody ⟨7, by decide⟩, m.mbBody ⟨8, by decide⟩) = bv128ToWords4 h) :
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x84⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0xac⟩
        rebuildTablesCoreLeak ∧
      SramHasShoupTables sram' h ∧
      regs'.get .x2 = 0x02D0#32 ∧
      sram' ⟨3, by decide⟩ = regs.get .x15 ∧
      (∀ i : Fin 844, (i.val < 6 ∧ i.val ≠ 3) ∨ i.val = 10 ∨ i.val = 11 → sram' i = m.sram i) ∧
      GhashPureLeak rebuildTablesCoreLeak := by
  let s0 := wordArrSet m.sram ⟨3, by decide⟩ (regs.get .x15)
  let m0 := { m with sram := s0 }
  let r1 := regs.set .x8 (m.mbBody ⟨5, by decide⟩)
  let r2 := r1.set .x9 (m.mbBody ⟨6, by decide⟩)
  let r3 := r2.set .x10 (m.mbBody ⟨7, by decide⟩)
  let r4 := r3.set .x11 (m.mbBody ⟨8, by decide⟩)
  let r5 := r4.set .x3 0xE1000000#32
  let r6 := r5.set .x12 0x0400#32
  let r7 := r6.set .x4 32#32
  let r8 := r7.set .x1 0x9c#32
  have i0 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x84.1 (by rw [hsp]; decide)
  have i1 := ct_lw_mbBody_f (idx := ⟨5, by decide⟩) (regs := regs) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x86.1 (by rw [ha3]; decide)
  have i2 := ct_lw_mbBody_f (idx := ⟨6, by decide⟩) (regs := r1) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x88.1 (by simp [r1, ha3])
  have i3 := ct_lw_mbBody_f (idx := ⟨7, by decide⟩) (regs := r2) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x8a.1 (by simp [r2, r1, ha3])
  have i4 := ct_lw_mbBody_f (idx := ⟨8, by decide⟩) (regs := r3) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x8c.1 (by simp [r3, r2, r1, ha3])
  have i5 := ct_lui_v (d := ⟨r4, mkGhashMem m0, csrs⟩) (v := 0xE1000000#32)
    dec_0x8e.1 (by decide)
  have i6 := ct_addi_v (d := ⟨r5, mkGhashMem m0, csrs⟩) (v := 0x0400#32)
    dec_0x92.1 (by simp)
  have i7 := ct_addi_v (d := ⟨r6, mkGhashMem m0, csrs⟩) (v := 32#32)
    dec_0x96.1 (by simp)
  have i8 := ct_jal (d := ⟨r7, mkGhashMem m0, csrs⟩) (pc := 0x9a) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0x9a.1 (by decide)
  obtain ⟨rT3, sT3, hT3, hVT3, hTab3, hFrST3, hFrRT3, hPT3⟩ :=
    build_table_spec hcfg (regs := r8) (m := m0) (csrs := csrs) hdma
      (base := 76) (w := 6) (v := h) (ra := 0x9c#32)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp])
      (by simp [r8, r7, r6, r5]) (by simp [r8, r7]) (by simp [r8, r7, r6]) (by simp [r8])
      (by simp only [r8, r7, r6, r5, r4, r3, r2, r1, RegFile.get_set_same, RegFile.get_set_of_ne,
            ne_eq, reduceCtorEq, not_false_eq_true]; exact hH)
  have hsp3 : rT3.get .x2 = 0x02D0#32 := by
    rw [hFrRT3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp]
  have hgp3 : rT3.get .x3 = 0xE1000000#32 := by
    rw [hFrRT3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r8, r7, r6, r5]
  have htp3 : rT3.get .x4 = 32#32 := by
    rw [hFrRT3 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r8, r7]
  have ha2_3 : rT3.get .x12 = 0x0400#32 := by
    rw [hFrRT3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r8, r7, r6]
  let mT3 := { m0 with sram := sT3 }
  let r9 := rT3.set .x12 0x0800#32
  let r10 := r9.set .x14 0#32
  let r11 := r10.set .x1 0x9c#32
  have j0 := ct_addi_v (d := ⟨rT3, mkGhashMem mT3, csrs⟩) (v := 0x0800#32)
    dec_0x9c.1 (by rw [ha2_3]; decide)
  have j1 := ct_srli_v (d := ⟨r9, mkGhashMem mT3, csrs⟩) (v := 0#32)
    dec_0xa0.1 (by simp [r9])
  have j2 := ct_branch (d := ⟨r10, mkGhashMem mT3, csrs⟩) (pc := 0xa4) (sz := 2) (tgt := 0x9a)
    (taken := true) (by decide) (by decide) (by decide) dec_0xa4.1
    (Or.inl ⟨.x14, .x0, -10, rfl, by simp [r10], by decide⟩)
  have j3 := ct_jal (d := ⟨r10, mkGhashMem mT3, csrs⟩) (pc := 0x9a) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0x9a.1 (by decide)
  obtain ⟨rT2, sT2, hT2, hVT2, hTab2, hFrST2, hFrRT2, hPT2⟩ :=
    build_table_spec hcfg (regs := r11) (m := mT3) (csrs := csrs) hdma
      (base := 332) (w := 6) (v := mulXIter 6 h) (ra := 0x9c#32)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [r11, r10, r9, hsp3]) (by simp [r11, r10, r9, hgp3])
      (by simp [r11, r10, r9, htp3]) (by simp [r11, r10, r9]) (by simp [r11])
      (by simp [r11, r10, r9, hVT3])
  have hsp2 : rT2.get .x2 = 0x02D0#32 := by
    rw [hFrRT2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r11, r10, r9, hsp3]
  have hgp2 : rT2.get .x3 = 0xE1000000#32 := by
    rw [hFrRT2 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r11, r10, r9, hgp3]
  have htp2 : rT2.get .x4 = 32#32 := by
    rw [hFrRT2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r11, r10, r9, htp3]
  have ha2_2 : rT2.get .x12 = 0x0800#32 := by
    rw [hFrRT2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r11, r10, r9]
  let mT2 := { mT3 with sram := sT2 }
  let r12 := rT2.set .x12 0x0C00#32
  let r13 := r12.set .x14 0#32
  let r14 := r13.set .x1 0x9c#32
  have k0 := ct_addi_v (d := ⟨rT2, mkGhashMem mT2, csrs⟩) (v := 0x0C00#32)
    dec_0x9c.1 (by rw [ha2_2]; decide)
  have k1 := ct_srli_v (d := ⟨r12, mkGhashMem mT2, csrs⟩) (v := 0#32)
    dec_0xa0.1 (by simp [r12])
  have k2 := ct_branch (d := ⟨r13, mkGhashMem mT2, csrs⟩) (pc := 0xa4) (sz := 2) (tgt := 0x9a)
    (taken := true) (by decide) (by decide) (by decide) dec_0xa4.1
    (Or.inl ⟨.x14, .x0, -10, rfl, by simp [r13], by decide⟩)
  have k3 := ct_jal (d := ⟨r13, mkGhashMem mT2, csrs⟩) (pc := 0x9a) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0x9a.1 (by decide)
  have hVT2' : (r14.get .x8, r14.get .x9, r14.get .x10, r14.get .x11) =
      bv128ToWords4 (mulXIter 12 h) := by
    simp only [r14, r13, r12, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hVT2, ← mulXIter_add]
  obtain ⟨rT1, sT1, hT1, hVT1, hTab1, hFrST1, hFrRT1, hPT1⟩ :=
    build_table_spec hcfg (regs := r14) (m := mT2) (csrs := csrs) hdma
      (base := 588) (w := 6) (v := mulXIter 12 h) (ra := 0x9c#32)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [r14, r13, r12, hsp2]) (by simp [r14, r13, r12, hgp2])
      (by simp [r14, r13, r12, htp2]) (by simp [r14, r13, r12]) (by simp [r14]) hVT2'
  have hsp1 : rT1.get .x2 = 0x02D0#32 := by
    rw [hFrRT1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r14, r13, r12, hsp2]
  have hgp1 : rT1.get .x3 = 0xE1000000#32 := by
    rw [hFrRT1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r14, r13, r12, hgp2]
  have ha2_1 : rT1.get .x12 = 0x0C00#32 := by
    rw [hFrRT1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r14, r13, r12]
  let mT1 := { mT2 with sram := sT1 }
  let r15 := rT1.set .x12 0x1000#32
  let r16 := r15.set .x14 1#32
  let r17 := r16.set .x12 0x0300#32
  let r18 := r17.set .x4 8#32
  let r19 := r18.set .x1 0xac#32
  have l0 := ct_addi_v (d := ⟨rT1, mkGhashMem mT1, csrs⟩) (v := 0x1000#32)
    dec_0x9c.1 (by rw [ha2_1]; decide)
  have l1 := ct_srli_v (d := ⟨r15, mkGhashMem mT1, csrs⟩) (v := 1#32)
    dec_0xa0.1 (by simp [r15])
  have l2 := ct_branch (d := ⟨r16, mkGhashMem mT1, csrs⟩) (pc := 0xa4) (sz := 2) (tgt := 0x9a)
    (taken := false) (by decide) (by decide) (by decide) dec_0xa4.1
    (Or.inl ⟨.x14, .x0, -10, rfl, by simp [r16], by decide⟩)
  have l3 := ct_addi_v (d := ⟨r16, mkGhashMem mT1, csrs⟩) (v := 0x0300#32)
    dec_0xa6.1 (by simp [r16, r15, hsp1])
  have l4 := ct_addi_v (d := ⟨r17, mkGhashMem mT1, csrs⟩) (v := 8#32)
    dec_0xa8.1 (by simp)
  have l5 := ct_jal (d := ⟨r18, mkGhashMem mT1, csrs⟩) (pc := 0xaa) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0xaa.1 (by decide)
  have hVT1' : (r19.get .x8, r19.get .x9, r19.get .x10, r19.get .x11) =
      bv128ToWords4 (mulXIter 18 h) := by
    simp only [r19, r18, r17, r16, r15, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [hVT1, ← mulXIter_add]
  obtain ⟨rT0, sT0, hT0, _, hTab0, hFrST0, hFrRT0, hPT0⟩ :=
    build_table_spec hcfg (regs := r19) (m := mT1) (csrs := csrs) hdma
      (base := 12) (w := 4) (v := mulXIter 18 h) (ra := 0xac#32)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [r19, r18, r17, r16, r15, hsp1]) (by simp [r19, r18, r17, r16, r15, hgp1])
      (by simp [r19, r18]) (by simp [r19, r18, r17]) (by simp [r19]) hVT1'
  rw [int64_ofNat_zx 0x9c (by decide)] at hT3 hT2 hT1
  rw [int64_ofNat_zx 0xac (by decide)] at hT0
  have hall : CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x84⟩
      ⟨⟨rT0, mkGhashMem { m with sram := sT0 }, csrs⟩, Int64.ofNat 0xac⟩
      rebuildTablesCoreLeak := by
    have h0 := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans (i7.trans
      (i8.trans (hT3.trans (j0.trans (j1.trans (j2.trans (j3.trans (hT2.trans
        (k0.trans (k1.trans (k2.trans (k3.trans (hT1.trans
          (l0.trans (l1.trans (l2.trans (l3.trans (l4.trans (l5.trans hT0)))))))))))))))))))))))))
    exact ctReach_eq_leak h0 (by simp only [rebuildTablesCoreLeak, List.cons_append,
      List.nil_append, List.append_assoc]; rfl)
  have hsp0 : rT0.get .x2 = 0x02D0#32 := by
    rw [hFrRT0 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; simp [r19, r18, r17, r16, r15, hsp1]
  have hKeepS : ∀ i : Fin 844, (i.val < 6 ∨ i.val = 10 ∨ i.val = 11) → sT0 i = s0 i :=
    fun i hi => by
    rw [hFrST0 i (by omega)]; dsimp only [mT1]
    rw [hFrST1 i (by omega)]; dsimp only [mT2]
    rw [hFrST2 i (by omega)]; dsimp only [mT3]
    exact hFrST3 i (by omega)
  have hTabs : SramHasShoupTables sT0 h := by
    refine ⟨hTab0, ?_, ?_, ?_⟩
    · exact sramHasTable_congr hTab3 fun i h1 h2 => by
        rw [hFrST0 i (by omega)]; dsimp only [mT1]
        rw [hFrST1 i (by omega)]; dsimp only [mT2]
        exact hFrST2 i (by omega)
    · exact sramHasTable_congr hTab2 fun i h1 h2 => by
        rw [hFrST0 i (by omega)]; dsimp only [mT1]
        exact hFrST1 i (by omega)
    · exact sramHasTable_congr hTab1 fun i h1 h2 => hFrST0 i (by omega)
  have hPure : GhashPureLeak rebuildTablesCoreLeak := by
    unfold rebuildTablesCoreLeak
    repeat apply ghashPureLeak_append
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact ⟨dec_0x84.2, by decide⟩
      · decide
      · exact ⟨dec_0x86.2, by decide⟩
      · trivial
      · exact ⟨dec_0x88.2, by decide⟩
      · trivial
      · exact ⟨dec_0x8a.2, by decide⟩
      · trivial
      · exact ⟨dec_0x8c.2, by decide⟩
      · trivial
      · exact ⟨dec_0x8e.2, by decide⟩
      · exact ⟨dec_0x92.2, by decide⟩
      · exact ⟨dec_0x96.2, by decide⟩
      · exact ⟨dec_0x9a.2, by decide⟩
      · trivial
    · exact hPT3
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨dec_0x9c.2, by decide⟩
      · exact ⟨dec_0xa0.2, by decide⟩
      · exact ⟨dec_0xa4.2, by decide⟩
      · trivial
      · exact ⟨dec_0x9a.2, by decide⟩
      · trivial
    · exact hPT2
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨dec_0x9c.2, by decide⟩
      · exact ⟨dec_0xa0.2, by decide⟩
      · exact ⟨dec_0xa4.2, by decide⟩
      · trivial
      · exact ⟨dec_0x9a.2, by decide⟩
      · trivial
    · exact hPT1
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨dec_0x9c.2, by decide⟩
      · exact ⟨dec_0xa0.2, by decide⟩
      · exact ⟨dec_0xa4.2, by decide⟩
      · trivial
      · exact ⟨dec_0xa6.2, by decide⟩
      · exact ⟨dec_0xa8.2, by decide⟩
      · exact ⟨dec_0xaa.2, by decide⟩
      · trivial
    · exact hPT0
  refine ⟨rT0, sT0, hall, hTabs, hsp0, by rw [hKeepS ⟨3, by decide⟩ (by decide)]; simp [s0],
    fun i hi => by
      rw [hKeepS i (by omega)]
      exact wordArrSet_ne m.sram
        (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) _,
    hPure⟩

/-- Exact `LeakTrace` of `rebuild_tables_from_mb` epilogue (`0xae` → `0x44` or `0xfa`). -/
noncomputable def rebuildEpilogueLeak (toReset : Bool) : LeakTrace 32 :=
  [ .fetch 0xae#32 2, .load 0x02DC#32 .W32, .fetch 0xb0#32 2,
    .fetch 0xb2#32 2, .store 0x02DC#32 .W32, .fetch 0xb4#32 4,
    .fetch 0xb8#32 2, .load 0x02D0#32 .W32, .fetch 0xba#32 2, .branch toReset ] ++
  if toReset then [] else [.fetch 0xbc#32 2, .jump]

private theorem rebuild_epilogue_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) :
    let toReset : Bool := m.sram ⟨0, by decide⟩ == 0#32
    let precomp := regs.get .x15 - m.sram ⟨3, by decide⟩
    let sram' := wordArrSet m.sram ⟨3, by decide⟩ precomp
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xae⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩,
          Int64.ofNat (if toReset then 0x44 else 0xfa)⟩
        (rebuildEpilogueLeak toReset) ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak (rebuildEpilogueLeak toReset) := by
  let toReset : Bool := m.sram ⟨0, by decide⟩ == 0#32
  let precomp := regs.get .x15 - m.sram ⟨3, by decide⟩
  let r1 := regs.set .x14 (m.sram ⟨3, by decide⟩)
  let r2 := r1.set .x15 precomp
  let m1 := { m with sram := wordArrSet m.sram ⟨3, by decide⟩ precomp }
  let r3 := r2.set .x13 0x50000000#32
  let r4 := r3.set .x12 (m.sram ⟨0, by decide⟩)
  have i0 := ct_lw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0xae.1 (by rw [hsp]; decide)
  have i1 := ct_sub_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := precomp)
    dec_0xb0.1 (by simp [r1, precomp])
  have i2 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0xb2.1 (by simp [r2, r1, hsp])
  have hi2m : wordArrSet m.sram ⟨3, by decide⟩ (r2.get .x15) = m1.sram := by simp [m1, r2]
  rw [hi2m] at i2
  have i3 := ct_lui_v (d := ⟨r2, mkGhashMem m1, csrs⟩) (v := 0x50000000#32)
    dec_0xb4.1 (by decide)
  have i4 := ct_lw_sram_f (idx := ⟨0, by decide⟩) (regs := r3) (m := m1) (csrs := csrs)
    hcfg hdma dec_0xb8.1 (by simp [r3, r2, r1, hsp])
  have hm1_0 : m1.sram ⟨0, by decide⟩ = m.sram ⟨0, by decide⟩ := by
    simp [m1]
  rw [hm1_0] at i4
  have i5 := ct_branch (d := ⟨r4, mkGhashMem m1, csrs⟩) (pc := 0xba) (sz := 2) (tgt := 0x44)
    (taken := toReset) (by decide) (by decide) (by decide) dec_0xba.1
    (Or.inl ⟨.x12, .x0, -118, rfl, by simp [r4, toReset], by decide⟩)
  have hPBase : GhashPureLeak
      [ .fetch 0xae#32 2, .load 0x02DC#32 .W32, .fetch 0xb0#32 2,
        .fetch 0xb2#32 2, .store 0x02DC#32 .W32, .fetch 0xb4#32 4,
        .fetch 0xb8#32 2, .load 0x02D0#32 .W32, .fetch 0xba#32 2, .branch toReset ] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨dec_0xae.2, by decide⟩
    · trivial
    · exact ⟨dec_0xb0.2, by decide⟩
    · exact ⟨dec_0xb2.2, by decide⟩
    · decide
    · exact ⟨dec_0xb4.2, by decide⟩
    · exact ⟨dec_0xb8.2, by decide⟩
    · trivial
    · exact ⟨dec_0xba.2, by decide⟩
    · trivial
  cases htr : toReset with
  | true =>
    simp only [htr, ↓reduceIte] at i5 hPBase
    have htr' : (m.sram ⟨0, by decide⟩ == 0#32) = true := htr
    simp only [htr', ↓reduceIte]
    have hall := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans i5))))
    refine ⟨r4, ?_, by simp [r4, r3, r2, r1, hsp], by simp [r4, r3],
      ghashPureLeak_eq hPBase (by simp only [rebuildEpilogueLeak, ↓reduceIte, List.append_nil])⟩
    exact ctReach_eq_leak hall (by simp only [rebuildEpilogueLeak, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_nil]; rfl)
  | false =>
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at i5 hPBase
    have htr' : (m.sram ⟨0, by decide⟩ == 0#32) = false := htr
    simp only [htr', Bool.false_eq_true, ↓reduceIte]
    have i6 := ct_jal (d := ⟨r4, mkGhashMem m1, csrs⟩) (pc := 0xbc) (sz := 2) (tgt := 0xfa)
      (by decide) (by decide) (by decide) dec_0xbc.1 (by decide)
    have hP2 : GhashPureLeak [.fetch 0xbc#32 2, .jump] := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨dec_0xbc.2, by decide⟩
      · trivial
    have hall := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans i6)))))
    refine ⟨r4, ?_, by simp [r4, r3, r2, r1, hsp], by simp [r4, r3],
      ghashPureLeak_eq (ghashPureLeak_append hPBase hP2)
        (by simp only [rebuildEpilogueLeak, Bool.false_eq_true, ↓reduceIte])⟩
    exact ctReach_eq_leak hall (by simp only [rebuildEpilogueLeak, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append]; rfl)

/-- Exact `LeakTrace` of `.Lstore_tag_y` (`0x4c` → `0x58`, `5` steps). -/
noncomputable def storeTagYLeak : LeakTrace 32 :=
  [ .fetch 0x4c#32 4,
    .fetch 0x50#32 2, .store 0x50000030#32 .W32,
    .fetch 0x52#32 2, .store 0x50000034#32 .W32,
    .fetch 0x54#32 2, .store 0x50000038#32 .W32,
    .fetch 0x56#32 2, .store 0x5000003C#32 .W32 ]

private theorem store_tag_y_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (ha3 : regs.get .x13 = 0x50000000#32) :
    let b1 := wordArrSet m.mbBody ⟨9, by decide⟩ (regs.get .x8)
    let b2 := wordArrSet b1 ⟨10, by decide⟩ (regs.get .x9)
    let b3 := wordArrSet b2 ⟨11, by decide⟩ (regs.get .x10)
    let b4 := wordArrSet b3 ⟨12, by decide⟩ (regs.get .x11)
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x4c⟩
      ⟨⟨regs.set .x12 0x50000030#32, mkGhashMem { m with mbBody := b4 }, csrs⟩,
        Int64.ofNat 0x58⟩ storeTagYLeak ∧
    GhashPureLeak storeTagYLeak := by
  let r1 := regs.set .x12 0x50000030#32
  let m1 := { m with mbBody := wordArrSet m.mbBody ⟨9, by decide⟩ (r1.get .x8) }
  let m2 := { m1 with mbBody := wordArrSet m1.mbBody ⟨10, by decide⟩ (r1.get .x9) }
  let m3 := { m2 with mbBody := wordArrSet m2.mbBody ⟨11, by decide⟩ (r1.get .x10) }
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x50000030#32)
    dec_0x4c.1 (by rw [ha3]; decide)
  have i1 := ct_sw_mbBody_f (idx := ⟨9, by decide⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma dec_0x50.1 (by simp [r1])
  have i2 := ct_sw_mbBody_f (idx := ⟨10, by decide⟩) (regs := r1) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x52.1 (by simp [r1])
  have i3 := ct_sw_mbBody_f (idx := ⟨11, by decide⟩) (regs := r1) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x54.1 (by simp [r1])
  have i4 := ct_sw_mbBody_f (idx := ⟨12, by decide⟩) (regs := r1) (m := m3) (csrs := csrs)
    hcfg hdma dec_0x56.1 (by simp [r1])
  have hall := i0.trans (i1.trans (i2.trans (i3.trans i4)))
  refine ⟨by simpa [storeTagYLeak, m3, m2, m1, r1] using hall, ?_⟩
  intro e he
  simp only [storeTagYLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dec_0x4c.2, by decide⟩
  · exact ⟨dec_0x50.2, by decide⟩
  · decide
  · exact ⟨dec_0x52.2, by decide⟩
  · decide
  · exact ⟨dec_0x54.2, by decide⟩
  · decide
  · exact ⟨dec_0x56.2, by decide⟩
  · decide

/-- Exact `LeakTrace` of `.Lop_reset_state` + `.Lstore_tag_y` (`0x44` → `0x58`, `9` steps). -/
noncomputable def resetAndStoreTagYLeak : LeakTrace 32 :=
  [.fetch 0x44#32 2, .fetch 0x46#32 2, .fetch 0x48#32 2, .fetch 0x4a#32 2] ++ storeTagYLeak

private theorem reset_and_store_tag_y_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32) :
    let b1 := wordArrSet m.mbBody ⟨9, by decide⟩ 0#32
    let b2 := wordArrSet b1 ⟨10, by decide⟩ 0#32
    let b3 := wordArrSet b2 ⟨11, by decide⟩ 0#32
    let b4 := wordArrSet b3 ⟨12, by decide⟩ 0#32
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x44⟩
        ⟨⟨regs', mkGhashMem { m with mbBody := b4 }, csrs⟩, Int64.ofNat 0x58⟩
        resetAndStoreTagYLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak resetAndStoreTagYLeak := by
  let r1 := regs.set .x8 0#32
  let r2 := r1.set .x9 0#32
  let r3 := r2.set .x10 0#32
  let r4 := r3.set .x11 0#32
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x44.1 (by simp)
  have i1 := ct_addi_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x46.1 (by simp)
  have i2 := ct_addi_v (d := ⟨r2, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x48.1 (by simp)
  have i3 := ct_addi_v (d := ⟨r3, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x4a.1 (by simp)
  obtain ⟨hSt, hPSt⟩ := store_tag_y_ct_spec hcfg (regs := r4) (m := m) (csrs := csrs) hdma
    (by simp [r4, r3, r2, r1, ha3])
  have hP0 : GhashPureLeak
      [.fetch 0x44#32 2, .fetch 0x46#32 2, .fetch 0x48#32 2, .fetch 0x4a#32 2] := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨dec_0x44.2, by decide⟩
    · exact ⟨dec_0x46.2, by decide⟩
    · exact ⟨dec_0x48.2, by decide⟩
    · exact ⟨dec_0x4a.2, by decide⟩
  refine ⟨r4.set .x12 0x50000030#32,
    by simpa [resetAndStoreTagYLeak, r4, r3, r2, r1] using
      i0.trans (i1.trans (i2.trans (i3.trans hSt))),
    by simp [r4, r3, r2, r1, hsp], by simp [r4, r3, r2, r1, ha3],
    ghashPureLeak_append hP0 hPSt⟩

/-- Exact `LeakTrace` of `.Lfinish_ok` body up to `0x7c` (`0x5a` → `0x7c`, `13` steps,
strictly BEFORE `ack_seq` write). -/
noncomputable def finishOkPreAckLeak : LeakTrace 32 :=
  [ .fetch 0x5a#32 2, .load 0x02D8#32 .W32, .fetch 0x5c#32 2,
    .fetch 0x5e#32 2, .load 0x02DC#32 .W32,
    .fetch 0x60#32 2, .load 0x02F8#32 .W32, .fetch 0x62#32 2,
    .fetch 0x64#32 2, .store 0x02F8#32 .W32,
    .fetch 0x66#32 2, .store 0x50000040#32 .W32,
    .fetch 0x68#32 2, .store 0x50000044#32 .W32,
    .fetch 0x6a#32 2, .store 0x50000048#32 .W32,
    .fetch 0x6c#32 2, .fetch 0x6e#32 2, .jump,
    .fetch 0x76#32 2, .store 0x50000010#32 .W32,
    .fetch 0x78#32 2, .load 0x02E0#32 .W32,
    .fetch 0x7a#32 2, .store 0x02FC#32 .W32 ]

private theorem finish_ok_pre_ack_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32) :
    let elapsed := regs.get .x14 - m.sram ⟨2, by decide⟩
    let precomp := m.sram ⟨3, by decide⟩
    let jobs' := m.sram ⟨10, by decide⟩ + 1#32
    let cmdSeq := m.sram ⟨4, by decide⟩
    let sram' := wordArrSet (wordArrSet m.sram ⟨10, by decide⟩ jobs') ⟨11, by decide⟩ cmdSeq
    let b1 := wordArrSet m.mbBody ⟨13, by decide⟩ elapsed
    let b2 := wordArrSet b1 ⟨14, by decide⟩ precomp
    let b3 := wordArrSet b2 ⟨15, by decide⟩ jobs'
    let b4 := wordArrSet b3 ⟨1, by decide⟩ 0#32
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x5a⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram', mbBody := b4 }, csrs⟩, Int64.ofNat 0x7c⟩
        finishOkPreAckLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧ regs'.get .x15 = cmdSeq ∧
      GhashPureLeak finishOkPreAckLeak := by
  let elapsed := regs.get .x14 - m.sram ⟨2, by decide⟩
  let precomp := m.sram ⟨3, by decide⟩
  let jobs' := m.sram ⟨10, by decide⟩ + 1#32
  let cmdSeq := m.sram ⟨4, by decide⟩
  let r1 := regs.set .x15 (m.sram ⟨2, by decide⟩)
  let r2 := r1.set .x14 elapsed
  let r3 := r2.set .x15 precomp
  let r4 := r3.set .x12 (m.sram ⟨10, by decide⟩)
  let r5 := r4.set .x12 jobs'
  let m1 := { m with sram := wordArrSet m.sram ⟨10, by decide⟩ jobs' }
  let m2 := { m1 with mbBody := wordArrSet m1.mbBody ⟨13, by decide⟩ elapsed }
  let m3 := { m2 with mbBody := wordArrSet m2.mbBody ⟨14, by decide⟩ precomp }
  let m4 := { m3 with mbBody := wordArrSet m3.mbBody ⟨15, by decide⟩ jobs' }
  let r6 := r5.set .x12 0#32
  let r7 := r6.set .x0 0x70#32
  let m5 := { m4 with mbBody := wordArrSet m4.mbBody ⟨1, by decide⟩ 0#32 }
  let r8 := r7.set .x15 cmdSeq
  have i0 := ct_lw_sram_f (idx := ⟨2, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x5a.1 (by rw [hsp]; decide)
  have i1 := ct_sub_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := elapsed)
    dec_0x5c.1 (by simp [r1, elapsed])
  have i2 := ct_lw_sram_f (idx := ⟨3, by decide⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0x5e.1 (by simp [r2, r1, hsp])
  have i3 := ct_lw_sram_f (idx := ⟨10, by decide⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma dec_0x60.1 (by simp [r3, r2, r1, hsp])
  have i4 := ct_addi_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := jobs')
    dec_0x62.1 (by simp [r4, jobs'])
  have i5 := ct_sw_sram_f (idx := ⟨10, by decide⟩) (regs := r5) (m := m) (csrs := csrs)
    hcfg hdma dec_0x64.1 (by simp [r5, r4, r3, r2, r1, hsp])
  have hi5 : { m with sram := wordArrSet m.sram ⟨10, by decide⟩ (r5.get .x12) } = m1 := by
    simp [m1, r5]
  rw [hi5] at i5
  have i6 := ct_sw_mbBody_f (idx := ⟨13, by decide⟩) (regs := r5) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x66.1 (by simp [r5, r4, r3, r2, r1, ha3])
  have hi6 : { m1 with mbBody := wordArrSet m1.mbBody ⟨13, by decide⟩ (r5.get .x14) } = m2 := by
    simp [m2, r5, r4, r3, r2]
  rw [hi6] at i6
  have i7 := ct_sw_mbBody_f (idx := ⟨14, by decide⟩) (regs := r5) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x68.1 (by simp [r5, r4, r3, r2, r1, ha3])
  have hi7 : { m2 with mbBody := wordArrSet m2.mbBody ⟨14, by decide⟩ (r5.get .x15) } = m3 := by
    simp [m3, r5, r4, r3]
  rw [hi7] at i7
  have i8 := ct_sw_mbBody_f (idx := ⟨15, by decide⟩) (regs := r5) (m := m3) (csrs := csrs)
    hcfg hdma dec_0x6a.1 (by simp [r5, r4, r3, r2, r1, ha3])
  have hi8 : { m3 with mbBody := wordArrSet m3.mbBody ⟨15, by decide⟩ (r5.get .x12) } = m4 := by
    simp [m4, r5]
  rw [hi8] at i8
  have i9 := ct_addi_v (d := ⟨r5, mkGhashMem m4, csrs⟩) (v := 0#32) dec_0x6c.1 (by simp)
  have i10 := ct_jal (d := ⟨r6, mkGhashMem m4, csrs⟩) (pc := 0x6e) (sz := 2) (tgt := 0x76)
    (by decide) (by decide) (by decide) dec_0x6e.1 (by decide)
  have i11 := ct_sw_mbBody_f (idx := ⟨1, by decide⟩) (regs := r7) (m := m4) (csrs := csrs)
    hcfg hdma dec_0x76.1 (by simp [r7, r6, r5, r4, r3, r2, r1, ha3])
  have hi11 : { m4 with mbBody := wordArrSet m4.mbBody ⟨1, by decide⟩ (r7.get .x12) } = m5 := by
    simp [m5, r7, r6]
  rw [hi11] at i11
  have i12 := ct_lw_sram_f (idx := ⟨4, by decide⟩) (regs := r7) (m := m5) (csrs := csrs)
    hcfg hdma dec_0x78.1 (by simp [r7, r6, r5, r4, r3, r2, r1, hsp])
  have hm5_4 : m5.sram ⟨4, by decide⟩ = cmdSeq := by simp [m5, m4, m3, m2, m1, cmdSeq]
  rw [hm5_4] at i12
  have i13 := ct_sw_sram_f (idx := ⟨11, by decide⟩) (regs := r8) (m := m5) (csrs := csrs)
    hcfg hdma dec_0x7a.1 (by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp])
  have hm6 : { m5 with sram := wordArrSet m5.sram ⟨11, by decide⟩ (r8.get .x15) } =
      { m with
        sram := wordArrSet (wordArrSet m.sram ⟨10, by decide⟩ jobs') ⟨11, by decide⟩ cmdSeq,
        mbBody := wordArrSet (wordArrSet (wordArrSet (wordArrSet m.mbBody
          ⟨13, by decide⟩ elapsed) ⟨14, by decide⟩ precomp) ⟨15, by decide⟩ jobs')
          ⟨1, by decide⟩ 0#32 } := by
    simp [m5, m4, m3, m2, m1, r8]
  rw [hm6] at i13
  have hall := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans
    (i7.trans (i8.trans (i9.trans (i10.trans (i11.trans (i12.trans i13))))))))))))
  refine ⟨r8, ctReach_eq_leak hall rfl,
    by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp],
    by simp [r8, r7, r6, r5, r4, r3, r2, r1, ha3], by simp [r8, cmdSeq], ?_⟩
  intro e he
  simp only [finishOkPreAckLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dec_0x5a.2, by decide⟩
  · trivial
  · exact ⟨dec_0x5c.2, by decide⟩
  · exact ⟨dec_0x5e.2, by decide⟩
  · trivial
  · exact ⟨dec_0x60.2, by decide⟩
  · trivial
  · exact ⟨dec_0x62.2, by decide⟩
  · exact ⟨dec_0x64.2, by decide⟩
  · decide
  · exact ⟨dec_0x66.2, by decide⟩
  · decide
  · exact ⟨dec_0x68.2, by decide⟩
  · decide
  · exact ⟨dec_0x6a.2, by decide⟩
  · decide
  · exact ⟨dec_0x6c.2, by decide⟩
  · exact ⟨dec_0x6e.2, by decide⟩
  · trivial
  · exact ⟨dec_0x76.2, by decide⟩
  · decide
  · exact ⟨dec_0x78.2, by decide⟩
  · trivial
  · exact ⟨dec_0x7a.2, by decide⟩
  · decide

/-- Exact `LeakTrace` of final doorbell commit (`ack_seq = cmd_seq`) + loop back to `0x10`
(`0x7c` → `0x10`, `2` steps). -/
noncomputable def commitAckLoopLeak : LeakTrace 32 :=
  [.fetch 0x7c#32 2, .store 0x50000008#32 .W32, .fetch 0x7e#32 2, .jump]

private theorem commit_ack_and_loop_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {oldAck : BitVec 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hack : m.mbAck? = some oldAck)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32) :
    let m' := { m with mbAck? := some (regs.get .x15) }
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x7c⟩
        ⟨⟨regs', mkGhashMem m', csrs⟩, Int64.ofNat 0x10⟩ commitAckLoopLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ GhashPureLeak commitAckLoopLeak := by
  have i0 := ct_sw_mbAck_f (regs := regs) (m := m) (csrs := csrs) hcfg hdma hack
    dec_0x7c.1 (by rw [ha3]; decide)
  have i1 := ct_jal (d := ⟨regs, mkGhashMem { m with mbAck? := some (regs.get .x15) }, csrs⟩)
    (pc := 0x7e) (sz := 2) (tgt := 0x10) (by decide) (by decide) (by decide) dec_0x7e.1 (by decide)
  refine ⟨regs.set .x0 0x80#32, by simpa [commitAckLoopLeak] using i0.trans i1,
    by simp [hsp], ?_⟩
  intro e he
  simp only [commitAckLoopLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨dec_0x7c.2, by decide⟩
  · decide
  · exact ⟨dec_0x7e.2, by decide⟩
  · trivial

/-! ## 5. Opcode Dispatch, DMA Validation, and GHASH Body `CtReach` Specs -/

/-- Exact `LeakTrace` of `0x28` → `0x82` for `opcode = 1` (`GhashSetKey`). -/
noncomputable def dispatchSetKeyLeak : LeakTrace 32 :=
  [ .fetch 0x28#32 2, .store 0x02D8#32 .W32, .fetch 0x2a#32 2, .store 0x02DC#32 .W32,
    .fetch 0x2c#32 2, .load 0x5000000C#32 .W32,
    .fetch 0x2e#32 2, .branch false, .fetch 0x30#32 2,
    .fetch 0x32#32 2, .branch true, .fetch 0x80#32 2, .store 0x02D0#32 .W32 ]

private theorem dispatch_set_key_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hop : m.mbBody ⟨0, by decide⟩ = 1#32) :
    let s1 := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12)
    let s2 := wordArrSet s1 ⟨3, by decide⟩ 0#32
    let s3 := wordArrSet s2 ⟨0, by decide⟩ 0#32
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩
        ⟨⟨regs', mkGhashMem { m with sram := s3 }, csrs⟩, Int64.ofNat 0x82⟩
        dispatchSetKeyLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak dispatchSetKeyLeak := by
  let m1 := { m with sram := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12) }
  let m2 := { m1 with sram := wordArrSet m1.sram ⟨3, by decide⟩ 0#32 }
  let r1 := regs.set .x11 1#32
  let r2 := r1.set .x11 0#32
  have i0 := ct_sw_sram_f (idx := ⟨2, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x28.1 (by rw [hsp]; decide)
  have i1 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x2a.1 (by rw [hsp]; decide)
  have i2 := ct_lw_mbBody_f (idx := ⟨0, by decide⟩) (regs := regs) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x2c.1 (by rw [ha3]; decide)
  rw [show m2.mbBody ⟨0, by decide⟩ = 1#32 from hop] at i2
  have i3 := ct_branch (d := ⟨r1, mkGhashMem m2, csrs⟩) (pc := 0x2e) (sz := 2) (tgt := 0x58)
    (taken := false) (by decide) (by decide) (by decide) dec_0x2e.1
    (Or.inl ⟨.x11, .x0, 42, rfl, by simp [r1], by decide⟩)
  have i4 := ct_addi_v (d := ⟨r1, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0x30.1 (by simp [r1])
  have i5 := ct_branch (d := ⟨r2, mkGhashMem m2, csrs⟩) (pc := 0x32) (sz := 2) (tgt := 0x80)
    (taken := true) (by decide) (by decide) (by decide) dec_0x32.1
    (Or.inl ⟨.x11, .x0, 78, rfl, by simp [r2], by decide⟩)
  have i6 := ct_sw_sram_f (idx := ⟨0, by decide⟩) (regs := r2) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x80.1 (by simp [r2, r1, hsp])
  have hall := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans i6)))))
  refine ⟨r2, by simpa [dispatchSetKeyLeak, m2, m1] using hall,
    by simp [r2, r1, hsp], by simp [r2, r1, ha3], ?_⟩
  intro e he
  simp only [dispatchSetKeyLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dec_0x28.2, by decide⟩
  · decide
  · exact ⟨dec_0x2a.2, by decide⟩
  · decide
  · exact ⟨dec_0x2c.2, by decide⟩
  · trivial
  · exact ⟨dec_0x2e.2, by decide⟩
  · trivial
  · exact ⟨dec_0x30.2, by decide⟩
  · exact ⟨dec_0x32.2, by decide⟩
  · trivial
  · exact ⟨dec_0x80.2, by decide⟩
  · decide

/-- Exact `LeakTrace` of `0x28` → `0x82` / `0xfa` for `GhashUpdate` (`isOneShot = false`) and
`GhashOneShot` (`isOneShot = true`, `reloadH : Bool`). -/
noncomputable def dispatchGhashValLeak (isOneShot reloadH : Bool) : LeakTrace 32 :=
  [ .fetch 0x28#32 2, .store 0x02D8#32 .W32, .fetch 0x2a#32 2, .store 0x02DC#32 .W32,
    .fetch 0x2c#32 2, .load 0x5000000C#32 .W32,
    .fetch 0x2e#32 2, .branch false, .fetch 0x30#32 2,
    .fetch 0x32#32 2, .branch false, .fetch 0x34#32 2,
    .fetch 0x36#32 2, .branch (!isOneShot) ] ++
  (if isOneShot then
    [.fetch 0x38#32 2, .fetch 0x3a#32 2, .branch true, .fetch 0xbe#32 2]
   else []) ++
  [ .fetch 0xc0#32 4,
    .fetch 0xc4#32 2, .load 0x50000014#32 .W32,
    .fetch 0xc6#32 2, .load 0x50000018#32 .W32,
    .fetch 0xc8#32 2, .load 0x5000001C#32 .W32,
    .fetch 0xca#32 4, .fetch 0xce#32 2, .branch false,
    .fetch 0xd0#32 4, .fetch 0xd4#32 4, .branch false,
    .fetch 0xd8#32 4, .fetch 0xdc#32 4, .branch false,
    .fetch 0xe0#32 2, .branch false,
    .fetch 0xe2#32 4, .fetch 0xe6#32 2, .branch false,
    .fetch 0xe8#32 2, .store 0x02D0#32 .W32,
    .fetch 0xea#32 2, .fetch 0xec#32 2,
    .fetch 0xee#32 4, .branch false,
    .fetch 0xf2#32 2, .store 0x02D4#32 .W32,
    .fetch 0xf4#32 2, .branch (!isOneShot) ] ++
  (if isOneShot then [.fetch 0xf6#32 2, .fetch 0xf8#32 2, .branch reloadH] else [])

private theorem dispatch_ghash_val_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {isOneShot reloadH : Bool} {n : Nat}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hop : m.mbBody ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hptr : m.mbBody ⟨2, by decide⟩ = m.dmaBase)
    (hnum : m.mbBody ⟨3, by decide⟩ = BitVec.ofNat 32 n)
    (hnPos : 1 ≤ n) (hnLt : n < 8192)
    (hfit : m.dmaBase.toNat + 16 * n ≤ 0x5001F000)
    (hflg : (m.mbBody ⟨4, by decide⟩).getLsbD 1 = reloadH) :
    let s1 := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12)
    let s2 := wordArrSet s1 ⟨3, by decide⟩ 0#32
    let s3 := wordArrSet s2 ⟨0, by decide⟩ (BitVec.ofNat 32 n)
    let s4 := wordArrSet s3 ⟨1, by decide⟩ m.dmaBase
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩
        ⟨⟨regs', mkGhashMem { m with sram := s4 }, csrs⟩,
          Int64.ofNat (if isOneShot && reloadH then 0x82 else 0xfa)⟩
        (dispatchGhashValLeak isOneShot reloadH) ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak (dispatchGhashValLeak isOneShot reloadH) := by
  let m1 := { m with sram := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12) }
  let m2 := { m1 with sram := wordArrSet m1.sram ⟨3, by decide⟩ 0#32 }
  have i0 := ct_sw_sram_f (idx := ⟨2, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x28.1 (by rw [hsp]; decide)
  have i1 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x2a.1 (by rw [hsp]; decide)
  have i2 := ct_lw_mbBody_f (idx := ⟨0, by decide⟩) (regs := regs) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x2c.1 (by rw [ha3]; decide)
  rw [show m2.mbBody ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32 from hop] at i2
  have hdisp : ∃ rC : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩
        ⟨⟨rC, mkGhashMem m2, csrs⟩, Int64.ofNat 0xc0⟩
        ([ .fetch 0x28#32 2, .store 0x02D8#32 .W32, .fetch 0x2a#32 2, .store 0x02DC#32 .W32,
           .fetch 0x2c#32 2, .load 0x5000000C#32 .W32,
           .fetch 0x2e#32 2, .branch false, .fetch 0x30#32 2,
           .fetch 0x32#32 2, .branch false, .fetch 0x34#32 2,
           .fetch 0x36#32 2, .branch (!isOneShot) ] ++
          if isOneShot then [.fetch 0x38#32 2, .fetch 0x3a#32 2, .branch true, .fetch 0xbe#32 2]
          else []) ∧
      rC.get .x2 = 0x02D0#32 ∧ rC.get .x13 = 0x50000000#32 ∧
      rC.get .x11 = if isOneShot then 1#32 else 0#32 := by
    cases isOneShot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at i2 ⊢
      let r1 := regs.set .x11 2#32
      let r2 := r1.set .x11 1#32
      let r3 := r2.set .x11 0#32
      have d0 := ct_branch (d := ⟨r1, mkGhashMem m2, csrs⟩) (pc := 0x2e) (sz := 2) (tgt := 0x58)
        (taken := false) (by decide) (by decide) (by decide) dec_0x2e.1
        (Or.inl ⟨.x11, .x0, 42, rfl, by simp [r1], by decide⟩)
      have d1 := ct_addi_v (d := ⟨r1, mkGhashMem m2, csrs⟩) (v := 1#32) dec_0x30.1 (by simp [r1])
      have d2 := ct_branch (d := ⟨r2, mkGhashMem m2, csrs⟩) (pc := 0x32) (sz := 2) (tgt := 0x80)
        (taken := false) (by decide) (by decide) (by decide) dec_0x32.1
        (Or.inl ⟨.x11, .x0, 78, rfl, by simp [r2], by decide⟩)
      have d3 := ct_addi_v (d := ⟨r2, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0x34.1 (by simp [r2])
      have d4 := ct_branch (d := ⟨r3, mkGhashMem m2, csrs⟩) (pc := 0x36) (sz := 2) (tgt := 0xc0)
        (taken := true) (by decide) (by decide) (by decide) dec_0x36.1
        (Or.inl ⟨.x11, .x0, 138, rfl, by simp [r3], by decide⟩)
      refine ⟨r3, by simpa using i0.trans (i1.trans (i2.trans (d0.trans (d1.trans (d2.trans
        (d3.trans d4)))))), by simp [r3, r2, r1, hsp], by simp [r3, r2, r1, ha3], by simp [r3]⟩
    | true =>
      simp only [↓reduceIte] at i2 ⊢
      let r1 := regs.set .x11 3#32
      let r2 := r1.set .x11 2#32
      let r3 := r2.set .x11 1#32
      let r4 := r3.set .x11 0#32
      let r5 := r4.set .x11 1#32
      have d0 := ct_branch (d := ⟨r1, mkGhashMem m2, csrs⟩) (pc := 0x2e) (sz := 2) (tgt := 0x58)
        (taken := false) (by decide) (by decide) (by decide) dec_0x2e.1
        (Or.inl ⟨.x11, .x0, 42, rfl, by simp [r1], by decide⟩)
      have d1 := ct_addi_v (d := ⟨r1, mkGhashMem m2, csrs⟩) (v := 2#32) dec_0x30.1 (by simp [r1])
      have d2 := ct_branch (d := ⟨r2, mkGhashMem m2, csrs⟩) (pc := 0x32) (sz := 2) (tgt := 0x80)
        (taken := false) (by decide) (by decide) (by decide) dec_0x32.1
        (Or.inl ⟨.x11, .x0, 78, rfl, by simp [r2], by decide⟩)
      have d3 := ct_addi_v (d := ⟨r2, mkGhashMem m2, csrs⟩) (v := 1#32) dec_0x34.1 (by simp [r2])
      have d4 := ct_branch (d := ⟨r3, mkGhashMem m2, csrs⟩) (pc := 0x36) (sz := 2) (tgt := 0xc0)
        (taken := false) (by decide) (by decide) (by decide) dec_0x36.1
        (Or.inl ⟨.x11, .x0, 138, rfl, by simp [r3], by decide⟩)
      have d5 := ct_addi_v (d := ⟨r3, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0x38.1 (by simp [r3])
      have d6 := ct_branch (d := ⟨r4, mkGhashMem m2, csrs⟩) (pc := 0x3a) (sz := 2) (tgt := 0xbe)
        (taken := true) (by decide) (by decide) (by decide) dec_0x3a.1
        (Or.inl ⟨.x11, .x0, 132, rfl, by simp [r4], by decide⟩)
      have d7 := ct_addi_v (d := ⟨r4, mkGhashMem m2, csrs⟩) (v := 1#32) dec_0xbe.1 (by simp)
      refine ⟨r5, by simpa using i0.trans (i1.trans (i2.trans (d0.trans (d1.trans (d2.trans
        (d3.trans (d4.trans (d5.trans (d6.trans d7))))))))),
        by simp [r5, r4, r3, r2, r1, hsp], by simp [r5, r4, r3, r2, r1, ha3], by simp [r5]⟩
  obtain ⟨rC, hDisp, hspC, ha3C, ha1C⟩ := hdisp
  have hal := hdma.1; have hlo := hdma.2.1
  let flg := m.mbBody ⟨4, by decide⟩
  let v0 := rC.set .x12 0x50000010#32
  let v1 := v0.set .x8 m.dmaBase
  let v2 := v1.set .x9 (BitVec.ofNat 32 n)
  let v3 := v2.set .x10 flg
  let v4 := v3.set .x14 0#32
  let v5 := v4.set .x14 0x50000080#32
  let v6 := v5.set .x15 0x5001F000#32
  let v7 := v6.set .x14 0#32
  let m3 := { m2 with sram := wordArrSet m2.sram ⟨0, by decide⟩ (BitVec.ofNat 32 n) }
  let v8 := v7.set .x9 (BitVec.ofNat 32 (16 * n))
  let v9 := v8.set .x9 (BitVec.ofNat 32 (16 * n) + m.dmaBase)
  let m4 := { m3 with sram := wordArrSet m3.sram ⟨1, by decide⟩ m.dmaBase }
  have c0 := ct_addi_v (d := ⟨rC, mkGhashMem m2, csrs⟩) (v := 0x50000010#32)
    dec_0xc0.1 (by rw [ha3C]; decide)
  have c1 := ct_lw_mbBody_f (idx := ⟨2, by decide⟩) (regs := v0) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc4.1 (by simp [v0])
  rw [show m2.mbBody ⟨2, by decide⟩ = m.dmaBase from hptr] at c1
  have c2 := ct_lw_mbBody_f (idx := ⟨3, by decide⟩) (regs := v1) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc6.1 (by simp [v1, v0])
  rw [show m2.mbBody ⟨3, by decide⟩ = BitVec.ofNat 32 n from hnum] at c2
  have c3 := ct_lw_mbBody_f (idx := ⟨4, by decide⟩) (regs := v2) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc8.1 (by simp [v2, v1, v0])
  have hand3 : m.dmaBase &&& 3#32 = 0#32 := by wnf_omega
  have c4 := ct_andi_v (d := ⟨v3, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0xca.1
    (by simp [v3, v2, v1, hand3])
  have c5 := ct_branch (d := ⟨v4, mkGhashMem m2, csrs⟩) (pc := 0xce) (sz := 2) (tgt := 0x70)
    (taken := false) (by decide) (by decide) (by decide) dec_0xce.1
    (Or.inr (Or.inl ⟨.x14, .x0, -94, rfl, by simp [v4], by decide⟩))
  have c6 := ct_addi_v (d := ⟨v4, mkGhashMem m2, csrs⟩) (v := 0x50000080#32)
    dec_0xd0.1 (by simp [v4, v3, v2, v1, v0, ha3C])
  have hult1 : m.dmaBase.ult 0x50000080#32 = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have c7 := ct_branch (d := ⟨v5, mkGhashMem m2, csrs⟩) (pc := 0xd4) (sz := 4) (tgt := 0x70)
    (taken := false) (by decide) (by decide) (by decide) dec_0xd4.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x14, -100, rfl,
      by simp [v5, v4, v3, v2, v1, hult1], by decide⟩)))))
  have c8 := ct_lui_v (d := ⟨v5, mkGhashMem m2, csrs⟩) (v := 0x5001F000#32)
    dec_0xd8.1 (by decide)
  have hult2 : m.dmaBase.ult 0x5001F000#32 = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  have c9 := ct_branch (d := ⟨v6, mkGhashMem m2, csrs⟩) (pc := 0xdc) (sz := 4) (tgt := 0x70)
    (taken := false) (by decide) (by decide) (by decide) dec_0xdc.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x8, .x15, -108, rfl,
      by simp [v6, v5, v4, v3, v2, v1, hult2], by decide⟩)))))
  have hnNe0 : (BitVec.ofNat 32 n == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
  have c10 := ct_branch (d := ⟨v6, mkGhashMem m2, csrs⟩) (pc := 0xe0) (sz := 2) (tgt := 0x74)
    (taken := false) (by decide) (by decide) (by decide) dec_0xe0.1
    (Or.inl ⟨.x9, .x0, -108, rfl, by simp [v6, v5, v4, v3, v2, hnNe0], by decide⟩)
  have hsrl13 : BitVec.ofNat 32 n >>> 13 = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
  have c11 := ct_srli_v (d := ⟨v6, mkGhashMem m2, csrs⟩) (v := 0#32)
    dec_0xe2.1 (by simp [v6, v5, v4, v3, v2, hsrl13])
  have c12 := ct_branch (d := ⟨v7, mkGhashMem m2, csrs⟩) (pc := 0xe6) (sz := 2) (tgt := 0x74)
    (taken := false) (by decide) (by decide) (by decide) dec_0xe6.1
    (Or.inr (Or.inl ⟨.x14, .x0, -114, rfl, by simp [v7], by decide⟩))
  have c13 := ct_sw_sram_f (idx := ⟨0, by decide⟩) (regs := v7) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xe8.1 (by simp [v7, v6, v5, v4, v3, v2, v1, v0, hspC])
  have hc13 : { m2 with sram := wordArrSet m2.sram ⟨0, by decide⟩ (v7.get .x9) } = m3 := by
    simp [m3, v7, v6, v5, v4, v3, v2]
  rw [hc13] at c13
  have hsll4 : BitVec.ofNat 32 n <<< 4 = BitVec.ofNat 32 (16 * n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have c14 := ct_slli_v (d := ⟨v7, mkGhashMem m3, csrs⟩) (v := BitVec.ofNat 32 (16 * n))
    dec_0xea.1 (by simp [v7, v6, v5, v4, v3, v2, hsll4])
  have c15 := ct_add_v (d := ⟨v8, mkGhashMem m3, csrs⟩) (v := BitVec.ofNat 32 (16 * n) + m.dmaBase)
    dec_0xec.1 (by simp [v8, v7, v6, v5, v4, v3, v2, v1])
  have hult3 : (0x5001F000#32 : BitVec 32).ult (BitVec.ofNat 32 (16 * n) + m.dmaBase) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have c16 := ct_branch (d := ⟨v9, mkGhashMem m3, csrs⟩) (pc := 0xee) (sz := 4) (tgt := 0x74)
    (taken := false) (by decide) (by decide) (by decide) dec_0xee.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x9, -122, rfl,
      by simp [v9, v8, v7, v6, hult3], by decide⟩)))))
  have c17 := ct_sw_sram_f (idx := ⟨1, by decide⟩) (regs := v9) (m := m3) (csrs := csrs)
    hcfg hdma dec_0xf2.1 (by simp [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hspC])
  have hc17 : { m3 with sram := wordArrSet m3.sram ⟨1, by decide⟩ (v9.get .x8) } = m4 := by
    simp [m4, v9, v8, v7, v6, v5, v4, v3, v2, v1]
  rw [hc17] at c17
  have c18 := ct_branch (d := ⟨v9, mkGhashMem m4, csrs⟩) (pc := 0xf4) (sz := 2) (tgt := 0xfa)
    (taken := !isOneShot) (by decide) (by decide) (by decide) dec_0xf4.1
    (Or.inl ⟨.x11, .x0, 6, rfl, by
      simp only [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, RegFile.get_set_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, ha1C]; cases isOneShot <;> rfl, by decide⟩)
  have hVal := hDisp.trans (c0.trans (c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans
    (c7.trans (c8.trans (c9.trans (c10.trans (c11.trans (c12.trans (c13.trans (c14.trans
      (c15.trans (c16.trans (c17.trans c18))))))))))))))))))
  have hPVal : GhashPureLeak (dispatchGhashValLeak isOneShot reloadH) := by
    unfold dispatchGhashValLeak
    repeat apply ghashPureLeak_append
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · exact ⟨dec_0x28.2, by decide⟩
      · decide
      · exact ⟨dec_0x2a.2, by decide⟩
      · decide
      · exact ⟨dec_0x2c.2, by decide⟩
      · trivial
      · exact ⟨dec_0x2e.2, by decide⟩
      · trivial
      · exact ⟨dec_0x30.2, by decide⟩
      · exact ⟨dec_0x32.2, by decide⟩
      · trivial
      · exact ⟨dec_0x34.2, by decide⟩
      · exact ⟨dec_0x36.2, by decide⟩
      · trivial
    · cases isOneShot
      · exact ghashPureLeak_nil
      · intro e he; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨dec_0x38.2, by decide⟩
        · exact ⟨dec_0x3a.2, by decide⟩
        · trivial
        · exact ⟨dec_0xbe.2, by decide⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨dec_0xc0.2, by decide⟩
      · exact ⟨dec_0xc4.2, by decide⟩
      · trivial
      · exact ⟨dec_0xc6.2, by decide⟩
      · trivial
      · exact ⟨dec_0xc8.2, by decide⟩
      · trivial
      · exact ⟨dec_0xca.2, by decide⟩
      · exact ⟨dec_0xce.2, by decide⟩
      · trivial
      · exact ⟨dec_0xd0.2, by decide⟩
      · exact ⟨dec_0xd4.2, by decide⟩
      · trivial
      · exact ⟨dec_0xd8.2, by decide⟩
      · exact ⟨dec_0xdc.2, by decide⟩
      · trivial
      · exact ⟨dec_0xe0.2, by decide⟩
      · trivial
      · exact ⟨dec_0xe2.2, by decide⟩
      · exact ⟨dec_0xe6.2, by decide⟩
      · trivial
      · exact ⟨dec_0xe8.2, by decide⟩
      · decide
      · exact ⟨dec_0xea.2, by decide⟩
      · exact ⟨dec_0xec.2, by decide⟩
      · exact ⟨dec_0xee.2, by decide⟩
      · trivial
      · exact ⟨dec_0xf2.2, by decide⟩
      · decide
      · exact ⟨dec_0xf4.2, by decide⟩
      · trivial
    · cases isOneShot
      · exact ghashPureLeak_nil
      · intro e he; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨dec_0xf6.2, by decide⟩
        · exact ⟨dec_0xf8.2, by decide⟩
        · trivial
  cases isOneShot with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hVal ⊢
    refine ⟨v9, ?_,
      by simp [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hspC],
      by simp [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, ha3C], hPVal⟩
    exact ctReach_eq_leak hVal (by simp only [dispatchGhashValLeak, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, List.cons_append, List.nil_append, List.append_nil]; rfl)
  | true =>
    simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal ⊢
    let v10 := v9.set .x10 (flg &&& 2#32)
    have c19 := ct_andi_v (d := ⟨v9, mkGhashMem m4, csrs⟩) (v := flg &&& 2#32)
      dec_0xf6.1 (by simp [v9, v8, v7, v6, v5, v4, v3, flg])
    have hfl2 : ((flg &&& 2#32) != 0#32) = reloadH := (bv32_and_bit1 flg).trans hflg
    have c20 := ct_branch (d := ⟨v10, mkGhashMem m4, csrs⟩) (pc := 0xf8) (sz := 2) (tgt := 0x82)
      (taken := reloadH) (by decide) (by decide) (by decide) dec_0xf8.1
      (Or.inr (Or.inl ⟨.x10, .x0, -118, rfl, by simp [v10, hfl2], by decide⟩))
    have hall := hVal.trans (c19.trans c20)
    refine ⟨v10, ?_,
      by simp [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hspC],
      by simp [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, ha3C], hPVal⟩
    exact ctReach_eq_leak hall (by simp only [dispatchGhashValLeak,
      ↓reduceIte, List.cons_append, List.nil_append]; rfl)

/-- Exact PC list of `.Lskip_reload` → `block_loop_hot` → `.Lstore_tag_y` (`0xfa` → `0x58`). -/
def ghashBodyPcs (n : Nat) (resetY : Bool) : List (BitVec 32) :=
  [ 0xfa#32, 0xfc#32, 0xfe#32, 0x102#32, 0x104#32, 0x106#32, 0x108#32,
    0x10a#32, 0x10c#32, 0x10e#32 ] ++
  (if resetY then [] else [0x110#32, 0x114#32, 0x116#32, 0x118#32, 0x11a#32]) ++
  blockLoopPcs n ++ [0x190#32, 0x194#32, 0x4c#32, 0x50#32, 0x52#32, 0x54#32, 0x56#32]

/-- Exact external bus trace of `.Lskip_reload` → `block_loop_hot` → `.Lstore_tag_y`,
**100% independent of `H`, `Y₀`, and DMA plaintext/ciphertext blocks**. -/
noncomputable def ghashBodyExtLeak (dmaBase : BitVec 32) (n : Nat) (resetY : Bool) :
    LeakTrace 32 :=
  [ .fetch 0xfa#32 2, .fetch 0xfc#32 2, .fetch 0xfe#32 4,
    .fetch 0x102#32 2, .fetch 0x104#32 2, .fetch 0x106#32 2, .fetch 0x108#32 2,
    .fetch 0x10a#32 2, .load 0x5000001C#32 .W32, .fetch 0x10c#32 2,
    .fetch 0x10e#32 2, .branch resetY ] ++
  (if resetY then [] else
    [ .fetch 0x110#32 4,
      .fetch 0x114#32 2, .load 0x50000030#32 .W32,
      .fetch 0x116#32 2, .load 0x50000034#32 .W32,
      .fetch 0x118#32 2, .load 0x50000038#32 .W32,
      .fetch 0x11a#32 2, .load 0x5000003C#32 .W32 ]) ++
  blockLoopExtLeak dmaBase n ++
  [.fetch 0x190#32 4, .fetch 0x194#32 2, .jump] ++ storeTagYLeak

private theorem ghash_body_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {h : BitVec 128} {n : Nat} {resetY : Bool}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hnPos : 1 ≤ n) (hnLt : n < 8192) (hlen : 4 * n ≤ m.dmaWords.length)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hNum : m.sram ⟨0, by decide⟩ = BitVec.ofNat 32 n)
    (hPtr : m.sram ⟨1, by decide⟩ = m.dmaBase)
    (hTabs : SramHasShoupTables m.sram h)
    (hflg : (m.mbBody ⟨4, by decide⟩).getLsbD 0 = resetY) :
    let y0 : BioWords4 := if resetY then BioWords4.zero else
      (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
       m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩)
    let yOut := ghashBioWordsAcc (bv128ToWords4 h) y0 (dmaBlocksFrom m.dmaWords 0 n)
    let b1 := wordArrSet m.mbBody ⟨9, by decide⟩ yOut.1
    let b2 := wordArrSet b1 ⟨10, by decide⟩ yOut.2.1
    let b3 := wordArrSet b2 ⟨11, by decide⟩ yOut.2.2.1
    let b4 := wordArrSet b3 ⟨12, by decide⟩ yOut.2.2.2
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32) (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xfa⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram', mbBody := b4 }, csrs⟩, Int64.ofNat 0x58⟩ Δ ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      SramHasShoupTables sram' h ∧
      (∀ i : Fin 844, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ 6 → sram' i = m.sram i) ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ = ghashBodyPcs n resetY ∧
      extBusLeak Δ = ghashBodyExtLeak m.dmaBase n resetY := by
  let r1 := regs.set .x5 2#32
  let r2 := r1.set .x5 0x0800#32
  let r3 := r2.set .x4 0x0C00#32
  let r4 := r3.set .x8 0#32
  let r5 := r4.set .x9 0#32
  let r6 := r5.set .x10 0#32
  let r7 := r6.set .x11 0#32
  let r8 := r7.set .x14 (m.mbBody ⟨4, by decide⟩)
  let r9 := r8.set .x14 (m.mbBody ⟨4, by decide⟩ &&& 1#32)
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 2#32) dec_0xfa.1 (by simp)
  have i1 := ct_slli_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0x0800#32) dec_0xfc.1 (by simp [r1])
  have i2 := ct_addi_v (d := ⟨r2, mkGhashMem m, csrs⟩) (v := 0x0C00#32) dec_0xfe.1 (by simp [r2])
  have i3 := ct_addi_v (d := ⟨r3, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x102.1 (by simp)
  have i4 := ct_addi_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x104.1 (by simp)
  have i5 := ct_addi_v (d := ⟨r5, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x106.1 (by simp)
  have i6 := ct_addi_v (d := ⟨r6, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x108.1 (by simp)
  have i7 := ct_lw_mbBody_f (idx := ⟨4, by decide⟩) (regs := r7) (m := m) (csrs := csrs)
    hcfg hdma dec_0x10a.1 (by simp [r7, r6, r5, r4, r3, r2, r1, ha3])
  have i8 := ct_andi_v (d := ⟨r8, mkGhashMem m, csrs⟩) (v := m.mbBody ⟨4, by decide⟩ &&& 1#32)
    dec_0x10c.1 (by simp [r8])
  have hfl0 : ((m.mbBody ⟨4, by decide⟩ &&& 1#32) != 0#32) = resetY :=
    (bv32_and_bit0 (m.mbBody ⟨4, by decide⟩)).trans hflg
  have i9 := ct_branch (d := ⟨r9, mkGhashMem m, csrs⟩) (pc := 0x10e) (sz := 2) (tgt := 0x11c)
    (taken := resetY) (by decide) (by decide) (by decide) dec_0x10e.1
    (Or.inr (Or.inl ⟨.x14, .x0, 14, rfl,
      by simp only [r9, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true]; exact hfl0, by decide⟩))
  have hPre := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans
    (i7.trans (i8.trans i9))))))))
  have hY0 : ∃ (rL : RegFile 32) (Δpre : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xfa⟩
        ⟨⟨rL, mkGhashMem m, csrs⟩, Int64.ofNat 0x11c⟩ Δpre ∧
      rL.get .x2 = 0x02D0#32 ∧ rL.get .x4 = 0x0C00#32 ∧ rL.get .x5 = 0x0800#32 ∧
      (rL.get .x8, rL.get .x9, rL.get .x10, rL.get .x11) =
        (if resetY then BioWords4.zero else
          (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
           m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩)) ∧
      GhashPureLeak Δpre ∧
      fetchPcsOfLeak Δpre =
        [ 0xfa#32, 0xfc#32, 0xfe#32, 0x102#32, 0x104#32, 0x106#32, 0x108#32,
          0x10a#32, 0x10c#32, 0x10e#32 ] ++
        (if resetY then [] else [0x110#32, 0x114#32, 0x116#32, 0x118#32, 0x11a#32]) ∧
      extBusLeak Δpre =
        [ .fetch 0xfa#32 2, .fetch 0xfc#32 2, .fetch 0xfe#32 4,
          .fetch 0x102#32 2, .fetch 0x104#32 2, .fetch 0x106#32 2, .fetch 0x108#32 2,
          .fetch 0x10a#32 2, .load 0x5000001C#32 .W32, .fetch 0x10c#32 2,
          .fetch 0x10e#32 2, .branch resetY ] ++
        (if resetY then [] else
          [ .fetch 0x110#32 4,
            .fetch 0x114#32 2, .load 0x50000030#32 .W32,
            .fetch 0x116#32 2, .load 0x50000034#32 .W32,
            .fetch 0x118#32 2, .load 0x50000038#32 .W32,
            .fetch 0x11a#32 2, .load 0x5000003C#32 .W32 ]) := by
    have hPP : GhashPureLeak
        [ .fetch 0xfa#32 2, .fetch 0xfc#32 2, .fetch 0xfe#32 4,
          .fetch 0x102#32 2, .fetch 0x104#32 2, .fetch 0x106#32 2, .fetch 0x108#32 2,
          .fetch 0x10a#32 2, .load 0x5000001C#32 .W32, .fetch 0x10c#32 2,
          .fetch 0x10e#32 2, .branch resetY ] := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨dec_0xfa.2, by decide⟩
      · exact ⟨dec_0xfc.2, by decide⟩
      · exact ⟨dec_0xfe.2, by decide⟩
      · exact ⟨dec_0x102.2, by decide⟩
      · exact ⟨dec_0x104.2, by decide⟩
      · exact ⟨dec_0x106.2, by decide⟩
      · exact ⟨dec_0x108.2, by decide⟩
      · exact ⟨dec_0x10a.2, by decide⟩
      · trivial
      · exact ⟨dec_0x10c.2, by decide⟩
      · exact ⟨dec_0x10e.2, by decide⟩
      · trivial
    cases resetY with
    | true =>
      simp only [↓reduceIte] at hPre ⊢
      refine ⟨r9, _, by simpa using hPre,
        by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1, hsp],
        by simp [r9, r8, r7, r6, r5, r4, r3], by simp [r9, r8, r7, r6, r5, r4, r3, r2],
        by simp [r9, r8, r7, r6, r5, r4, BioWords4.zero], by simpa using hPP,
        by simp [fetchPcsOfLeak], by simp [extBusLeak]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPre ⊢
      let l0 := r9.set .x12 0x50000030#32
      let l1 := l0.set .x8 (m.mbBody ⟨9, by decide⟩)
      let l2 := l1.set .x9 (m.mbBody ⟨10, by decide⟩)
      let l3 := l2.set .x10 (m.mbBody ⟨11, by decide⟩)
      let l4 := l3.set .x11 (m.mbBody ⟨12, by decide⟩)
      have y0 := ct_addi_v (d := ⟨r9, mkGhashMem m, csrs⟩) (v := 0x50000030#32)
        dec_0x110.1 (by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1, ha3])
      have y1 := ct_lw_mbBody_f (idx := ⟨9, by decide⟩) (regs := l0) (m := m) (csrs := csrs)
        hcfg hdma dec_0x114.1 (by simp [l0])
      have y2 := ct_lw_mbBody_f (idx := ⟨10, by decide⟩) (regs := l1) (m := m) (csrs := csrs)
        hcfg hdma dec_0x116.1 (by simp [l1, l0])
      have y3 := ct_lw_mbBody_f (idx := ⟨11, by decide⟩) (regs := l2) (m := m) (csrs := csrs)
        hcfg hdma dec_0x118.1 (by simp [l2, l1, l0])
      have y4 := ct_lw_mbBody_f (idx := ⟨12, by decide⟩) (regs := l3) (m := m) (csrs := csrs)
        hcfg hdma dec_0x11a.1 (by simp [l3, l2, l1, l0])
      have hPL : GhashPureLeak
          [ .fetch 0x110#32 4, .fetch 0x114#32 2, .load 0x50000030#32 .W32,
            .fetch 0x116#32 2, .load 0x50000034#32 .W32,
            .fetch 0x118#32 2, .load 0x50000038#32 .W32,
            .fetch 0x11a#32 2, .load 0x5000003C#32 .W32 ] := by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨dec_0x110.2, by decide⟩
        · exact ⟨dec_0x114.2, by decide⟩
        · trivial
        · exact ⟨dec_0x116.2, by decide⟩
        · trivial
        · exact ⟨dec_0x118.2, by decide⟩
        · trivial
        · exact ⟨dec_0x11a.2, by decide⟩
        · trivial
      have hAllL := hPre.trans (y0.trans (y1.trans (y2.trans (y3.trans y4))))
      refine ⟨l4, _, hAllL,
        by simp [l4, l3, l2, l1, l0, r9, r8, r7, r6, r5, r4, r3, r2, r1, hsp],
        by simp [l4, l3, l2, l1, l0, r9, r8, r7, r6, r5, r4, r3],
        by simp [l4, l3, l2, l1, l0, r9, r8, r7, r6, r5, r4, r3, r2],
        by simp [l4, l3, l2, l1],
        ghashPureLeak_eq (ghashPureLeak_append hPP hPL) rfl,
        by simp [fetchPcsOfLeak], by simp [extBusLeak]⟩
  obtain ⟨rL, Δpre, hPreR, hspL, htpL, ht0L, hYL, hPPre, hPcPre, hExtPre⟩ := hY0
  obtain ⟨rB, sramB, Δblk, hBlk, hAcc, hspB, _, _, hFrB, hPBlk, hPcBlk, hExtBlk⟩ :=
    block_loop_spec hcfg n 0 hnPos hnLt rL m csrs hdma (by simpa using hlen)
      hspL htpL ht0L hNum (by simpa using hPtr) hTabs
  rw [hYL] at hAcc
  let mB := { m with sram := sramB }
  let rA3 := rB.set .x13 0x50000000#32
  let rJ := rA3.set .x0 0x196#32
  have j0 := ct_lui_v (d := ⟨rB, mkGhashMem mB, csrs⟩) (v := 0x50000000#32)
    dec_0x190.1 (by decide)
  have j1 := ct_jal (d := ⟨rA3, mkGhashMem mB, csrs⟩) (pc := 0x194) (sz := 2) (tgt := 0x4c)
    (by decide) (by decide) (by decide) dec_0x194.1 (by decide)
  obtain ⟨hSt, hPSt⟩ := store_tag_y_ct_spec hcfg (regs := rJ) (m := mB) (csrs := csrs) hdma
    (by simp [rJ, rA3])
  have hYOut : (rJ.get .x8, rJ.get .x9, rJ.get .x10, rJ.get .x11) =
      ghashBioWordsAcc (bv128ToWords4 h)
        (if resetY then BioWords4.zero else
          (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
           m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩))
        (dmaBlocksFrom m.dmaWords 0 n) := by
    simpa [rJ, rA3] using hAcc
  rw [show rJ.get .x8 = (ghashBioWordsAcc (bv128ToWords4 h)
        (if resetY then BioWords4.zero else
          (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
           m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩))
        (dmaBlocksFrom m.dmaWords 0 n)).1 from congrArg Prod.fst hYOut,
      show rJ.get .x9 = (ghashBioWordsAcc (bv128ToWords4 h)
        (if resetY then BioWords4.zero else
          (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
           m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩))
        (dmaBlocksFrom m.dmaWords 0 n)).2.1 from congrArg (fun x => x.2.1) hYOut,
      show rJ.get .x10 = (ghashBioWordsAcc (bv128ToWords4 h)
        (if resetY then BioWords4.zero else
          (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
           m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩))
        (dmaBlocksFrom m.dmaWords 0 n)).2.2.1 from congrArg (fun x => x.2.2.1) hYOut,
      show rJ.get .x11 = (ghashBioWordsAcc (bv128ToWords4 h)
        (if resetY then BioWords4.zero else
          (m.mbBody ⟨9, by decide⟩, m.mbBody ⟨10, by decide⟩,
           m.mbBody ⟨11, by decide⟩, m.mbBody ⟨12, by decide⟩))
        (dmaBlocksFrom m.dmaWords 0 n)).2.2.2 from congrArg (fun x => x.2.2.2) hYOut] at hSt
  have hPJ0 : GhashPureLeak [.fetch 0x190#32 4] := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl; exact ⟨dec_0x190.2, by decide⟩
  have hPJ1 : GhashPureLeak [.fetch 0x194#32 2, .jump] := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨dec_0x194.2, by decide⟩
    · trivial
  refine ⟨rJ.set .x12 0x50000030#32, sramB, _,
    hPreR.trans (hBlk.trans (j0.trans (j1.trans hSt))),
    by simp [rJ, rA3, hspB], by simp [rJ, rA3],
    sramHasShoupTables_of_ge12 hTabs (fun i hi => hFrB i (by omega) (by omega) (by omega)),
    hFrB,
    ghashPureLeak_append hPPre (ghashPureLeak_append hPBlk
      (ghashPureLeak_append hPJ0 (ghashPureLeak_append hPJ1 hPSt))),
    ?_, ?_⟩
  · simp [fetchPcsOfLeak_append, hPcPre, hPcBlk, ghashBodyPcs, storeTagYLeak, fetchPcsOfLeak,
      List.append_assoc]
  · simp only [extBusLeak_append, hExtPre, hExtBlk, ghashBodyExtLeak, List.append_assoc,
      Nat.mul_zero, BitVec.add_zero]
    congr 1

/-! ## 6. Composed `BioCoreExec3` Drivers (Boot, SetKey, Update, OneShot, Reset, Nop) -/

/-- Exact PC sequence of `_start` boot (`5` steps). -/
noncomputable def bootPcs : List (BitVec 32) := fetchPcsOfLeak bootLeak

theorem bootPcs_length : bootPcs.length = 5 := by simp [bootPcs, bootLeak, fetchPcsOfLeak]

/-- **Boot Driver (`ghash_core3_boot_exec`):**
Executes Core 3 `_start` (`0x00` → `0x10`, `5` steps), establishing `GhashCore3AtPoll 0 0`
while preserving all external memory and framing Cores `0..2`, FIFOs, events, and GPIO. -/
theorem ghash_core3_boot_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (clks : List (BitVec 30)) (hlen : clks.length = bootPcs.length)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : GhashCore3ImemLoaded sh₀.imems) (hcfg : Ifram0Window0Config sh₀.filter) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      BioCoreExec3 c₀ sh₀ clks c₁ sh₁ bootPcs ∧
      GhashCore3AtPoll c₁ sh₁ 0#32 0#32 ∧
      ∀ w : BitVec 30, 0x1000 ≤ (w ++ 0#2).toNat →
        sh₁.extMem.readWord w = sh₀.extMem.readWord w := by
  have hdma0 : GhashDmaValid sh₀.filter 0x50000080#32 [] := by
    refine ⟨by decide, by decide, ?_⟩
    have := hcfg.2.2.1; unfold ifram0Window0End; simp; omega
  let m0 := mkSnapshotMem sh₀ 0x50000080#32 [] none
  have hrel0 := mkGhashRel_of_snapshot (ack? := none) hnt hnp hpc (by decide) (by decide)
    him hcfg hdma0 (fun _ h => nomatch h) (fun _ h => absurd h (by simp))
  obtain ⟨hCt, hPure⟩ := boot_ct_spec hcfg (regs := mkRegsOfCore c₀) (m := m0)
    (csrs := ({})) hdma0
  obtain ⟨c₁, sh₁, hEx, hrel₁, _, hoff⟩ :=
    bioCoreExec3_of_ctReach him hrel0 (mkGhashMem_invariants hcfg m0 hdma0).2.2.1 hCt hPure
  have hEx1 := hEx clks hlen
  have hcfg1 : Ifram0Window0Config sh₁.filter := hEx1.filter_eq ▸ hcfg
  have hdma1 : GhashDmaValid sh₁.filter 0x50000080#32 [] := hEx1.filter_eq ▸ hdma0
  refine ⟨c₁, sh₁, hEx1, ⟨hrel₁.notTrapped, hrel₁.noPending,
    readback_pc (by decide) hrel₁,
    by rw [← hrel₁.regsEq .x2 (by decide)]; simp,
    hEx1.imem3_ok, hcfg1,
    by rw [readback_sram hcfg1 hdma1 hrel₁ ⟨10, by decide⟩]; simp [wordArrSet],
    by rw [readback_sram hcfg1 hdma1 hrel₁ ⟨11, by decide⟩]; simp [wordArrSet]⟩, ?_⟩
  intro w hwGe
  by_cases hmem : ∀ k < 4, (w ++ 0#2) + BitVec.ofNat 32 k ∉ mkGhashMem m0
  · exact hoff.2.2 w hmem
  · have ha : (w ++ 0#2).toNat % 4 = 0 := by wnf_omega
    have hcases := Classical.not_forall.mp hmem
    rcases hcases with ⟨k, hk⟩
    have hk4 : k < 4 := Classical.byContradiction fun h => hk (fun h' => absurd h' h)
    have hin : (w ++ 0#2) + BitVec.ofNat 32 k ∈ mkGhashMem m0 :=
      Classical.not_not.mp (fun h => hk (fun _ => h))
    unfold mkGhashMem at hin
    simp only [m0, mkSnapshotMem, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      words32ToBytes] at hin
    rcases hin with (((hs | hc) | hack) | hb) | hd
    · rw [_root_.mem_At_iff, words32ToBytes_length, List.length_ofFn] at hs
      rcases hs with ⟨j, hj, heq⟩
      have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
      have hwLt := (w ++ 0#2).isLt; omega
    · rw [_root_.mem_At_iff] at hc
      rcases hc with ⟨j, hj, heq⟩
      have hwEq : w = (0x50000004#32).extractLsb' 2 30 := by
        have hj4 : j < 4 := hj
        have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
        wnf_omega
      rw [hwEq]; exact readback_mbCmd hcfg1 hdma1 hrel₁
    · simp at hack
    · rw [_root_.mem_At_iff, words32ToBytes_length, List.length_ofFn] at hb
      rcases hb with ⟨j, hj, heq⟩
      let idx : Fin 16 := ⟨j / 4, by omega⟩
      have hwEq : w = (0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)).extractLsb' 2 30 := by
        have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
        dsimp only [idx]; wnf_omega
      rw [hwEq]; exact readback_mbBody hcfg1 hdma1 hrel₁ idx
    · rw [_root_.mem_At_iff] at hd
      rcases hd with ⟨j, hj, _⟩
      exact absurd hj (by simp)

/-- Helper: complete the final `0x58` → `0x10` epilogue (`x31` #4 + `finish_ok` + commit-last
`ack_seq` + loop to `0x10`) from any `BioKrakenRelScratch` at `0x58` with `mbAck? = none`. -/
private theorem exec3_finish_ok_and_ack {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs₀ : RegFile 32} {m₀ : GhashMemState} {csrs : CsrFile 32}
    (him₀ : GhashCore3ImemLoaded sh₀.imems) (hcfg₀ : Ifram0Window0Config sh₀.filter)
    (hdma₀ : GhashDmaValid sh₀.filter m₀.dmaBase m₀.dmaWords)
    (hnone : m₀.mbAck? = none)
    (hsp : regs₀.get .x2 = 0x02D0#32) (ha3 : regs₀.get .x13 = 0x50000000#32)
    (hrel₀ : BioKrakenRelScratch 3 ghashImg 0#32 c₀ sh₀
      ⟨⟨regs₀, mkGhashMem m₀, csrs⟩, Int64.ofNat 0x58⟩)
    (clks : List (BitVec 30))
    (hlen : clks.length = 1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
      (fetchPcsOfLeak commitAckLoopLeak).length) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      BioCoreExec3 c₀ sh₀ clks c₁ sh₁
        ([0x58#32] ++ fetchPcsOfLeak finishOkPreAckLeak ++ fetchPcsOfLeak commitAckLoopLeak) ∧
      GhashCore3AtPoll c₁ sh₁ (m₀.sram ⟨10, by decide⟩ + 1#32) (m₀.sram ⟨4, by decide⟩) ∧
      mbBodyOfShared sh₁ ⟨1, by decide⟩ = 0#32 ∧
      mbBodyOfShared sh₁ ⟨15, by decide⟩ = m₀.sram ⟨10, by decide⟩ + 1#32 ∧
      mbAckOfShared sh₁ = m₀.sram ⟨4, by decide⟩ ∧
      (∀ i : Fin 16, i.val ≠ 1 → i.val < 13 → mbBodyOfShared sh₁ i = m₀.mbBody i) ∧
      (∀ i : Fin 844, i.val ≠ 10 → i.val ≠ 11 → sramOfShared sh₁ i = m₀.sram i) ∧
      (∀ (i : Nat) (hi : i < m₀.dmaWords.length),
        sh₁.extMem.readWord ((m₀.dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) =
          m₀.dmaWords[i]) ∧
      (mbAckOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs
        (clks.take (1 + (fetchPcsOfLeak finishOkPreAckLeak).length)))).2 =
          mbAckOfShared sh₀) := by
  let clk0 := clks.head (by intro h; rw [h] at hlen; simp at hlen; omega)
  let rest1 := clks.tail
  have hclks1 : clks = [clk0] ++ rest1 := by
    cases clks with
    | nil => simp at hlen; omega
    | cons a tl => rfl
  let mid1 := rest1.take (fetchPcsOfLeak finishOkPreAckLeak).length
  let tail2 := rest1.drop (fetchPcsOfLeak finishOkPreAckLeak).length
  have hrest1 : rest1 = mid1 ++ tail2 := (List.take_append_drop _ _).symm
  have hmid1L : mid1.length = (fetchPcsOfLeak finishOkPreAckLeak).length := by
    rw [List.length_take]; simp only [rest1, List.length_tail]; omega
  have htail2L : tail2.length = (fetchPcsOfLeak commitAckLoopLeak).length := by
    rw [List.length_drop]; simp only [rest1, List.length_tail]; omega
  obtain ⟨hEx0, hrel1⟩ := bioCoreExec3_cmv_x31 clk0 (readback_pc (by decide) hrel₀)
    dec_0x58.2 (by decide) (by decide) (by decide) (by decide) him₀ hrel₀ bioDec_0x58
  let regs1 := regs₀.set .x14 (3#2 ++ clk0)
  obtain ⟨regs2, hCt2, hsp2, ha3_2, ha5_2, hP2⟩ :=
    finish_ok_pre_ack_ct_spec hcfg₀ (regs := regs1) (m := m₀) (csrs := csrs) hdma₀
      (by simp [regs1, hsp]) (by simp [regs1, ha3])
  obtain ⟨c2, sh2, hEx2All, hrel2, _, hoff2⟩ :=
    bioCoreExec3_of_ctReach him₀ hrel1 (mkGhashMem_invariants hcfg₀ m₀ hdma₀).2.2.1 hCt2 hP2
  have hEx2 := hEx2All mid1 hmid1L
  have hcfg2 : Ifram0Window0Config sh2.filter := hEx2.filter_eq ▸ hcfg₀
  have hdma2 : GhashDmaValid sh2.filter m₀.dmaBase m₀.dmaWords := hEx2.filter_eq ▸ hdma₀
  let sram2 := wordArrSet (wordArrSet m₀.sram ⟨10, by decide⟩ (m₀.sram ⟨10, by decide⟩ + 1#32))
    ⟨11, by decide⟩ (m₀.sram ⟨4, by decide⟩)
  let body2 := wordArrSet (wordArrSet (wordArrSet (wordArrSet m₀.mbBody
    ⟨13, by decide⟩ (regs1.get .x14 - m₀.sram ⟨2, by decide⟩))
    ⟨14, by decide⟩ (m₀.sram ⟨3, by decide⟩))
    ⟨15, by decide⟩ (m₀.sram ⟨10, by decide⟩ + 1#32))
    ⟨1, by decide⟩ 0#32
  let m2pre : GhashMemState := { m₀ with sram := sram2, mbBody := body2 }
  have hrel2pre : BioKrakenRelScratch 3 ghashImg 0#32 c2 sh2
      ⟨⟨regs2, mkGhashMem m2pre, csrs⟩, Int64.ofNat 0x7c⟩ := hrel2
  have hdma2pre : GhashDmaValid sh2.filter m2pre.dmaBase m2pre.dmaWords := hdma2
  let m2a : GhashMemState :=
    { m₀ with sram := sram2, mbBody := body2, mbAck? := some (mbAckOfShared sh2) }
  have hrel2a : BioKrakenRelScratch 3 ghashImg 0#32 c2 sh2
      ⟨⟨regs2, mkGhashMem m2a, csrs⟩, Int64.ofNat 0x7c⟩ := by
    have hinv := mkGhashMem_invariants hcfg2 m2a hdma2
    refine ⟨⟨hrel2.notTrapped, hrel2.noPending, hrel2.pcEven, hrel2.pcEq, hrel2.regsEq,
      bioMemAgrees_mkGhashMem hcfg2 m2a hdma2
        (fun i => readback_sram (m := m2pre) hcfg2 hdma2pre hrel2pre i)
        (readback_mbCmd (m := m2pre) hcfg2 hdma2pre hrel2pre)
        (fun v hv => by cases hv; rfl)
        (fun i => readback_mbBody (m := m2pre) hcfg2 hdma2pre hrel2pre i)
        (fun i hi => readback_dma (m := m2pre) hcfg2 hdma2pre hrel2pre i hi),
      hinv.1, hrel2.codeEq,
      fun a ha => by simpa [ghashImg_size] using hinv.2.1 a ha⟩, hrel2.x26Eq, hrel2.x27Eq⟩
  obtain ⟨regs3, hCt3, hsp3, hP3⟩ :=
    commit_ack_and_loop_ct_spec hcfg2 (regs := regs2) (m := m2a) (csrs := csrs)
      hdma2 rfl hsp2 ha3_2
  obtain ⟨c3, sh3, hEx3All, hrel3, _, _⟩ :=
    bioCoreExec3_of_ctReach hEx2.imem3_ok hrel2a (mkGhashMem_invariants hcfg2 m2a hdma2).2.2.1
      hCt3 hP3
  have hEx3 := hEx3All tail2 htail2L
  have hcfg3 : Ifram0Window0Config sh3.filter := hEx3.filter_eq ▸ hcfg2
  let m3 : GhashMemState := { m2a with mbAck? := some (regs2.get .x15) }
  have hrel3m : BioKrakenRelScratch 3 ghashImg 0#32 c3 sh3
      ⟨⟨regs3, mkGhashMem m3, csrs⟩, Int64.ofNat 0x10⟩ := hrel3
  have hdma3 : GhashDmaValid sh3.filter m3.dmaBase m3.dmaWords := hEx3.filter_eq ▸ hdma2
  have hExAll : BioCoreExec3 c₀ sh₀ clks c3 sh3
      ([0x58#32] ++ fetchPcsOfLeak finishOkPreAckLeak ++ fetchPcsOfLeak commitAckLoopLeak) := by
    rw [hclks1, hrest1, ← List.append_assoc]
    exact (hEx0.trans hEx2).trans hEx3
  refine ⟨c3, sh3, hExAll,
    ⟨hrel3.notTrapped, hrel3.noPending, readback_pc (by decide) hrel3,
     by rw [← hrel3.regsEq .x2 (by decide)]; exact hsp3,
     hEx3.imem3_ok, hcfg3,
     by rw [readback_sram hcfg3 hdma3 hrel3m ⟨10, by decide⟩]; simp [m3, m2a, sram2],
     by rw [readback_sram hcfg3 hdma3 hrel3m ⟨11, by decide⟩]; simp [m3, m2a, sram2]⟩,
    by rw [readback_mbBody hcfg3 hdma3 hrel3m ⟨1, by decide⟩]; simp [m3, m2a, body2],
    by rw [readback_mbBody hcfg3 hdma3 hrel3m ⟨15, by decide⟩]; simp [m3, m2a, body2],
    by rw [readback_mbAck hcfg3 hdma3 hrel3m rfl, ha5_2],
    fun i hne1 hlt13 => by
      rw [readback_mbBody hcfg3 hdma3 hrel3m i]
      dsimp only [m3, m2a, body2]
      rw [wordArrSet_ne _ (fun h => hne1 (congrArg Fin.val h)),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)],
    fun i h10 h11 => by
      rw [readback_sram hcfg3 hdma3 hrel3m i]
      dsimp only [m3, m2a, sram2]
      rw [wordArrSet_ne _ (fun h => h11 (congrArg Fin.val h)),
          wordArrSet_ne _ (fun h => h10 (congrArg Fin.val h))],
    fun i hi => readback_dma hcfg3 hdma3 hrel3m i hi, ?_⟩
  have htk : clks.take (1 + (fetchPcsOfLeak finishOkPreAckLeak).length) = [clk0] ++ mid1 := by
    rw [hclks1, hrest1, List.take_append, List.take_of_length_le (by simp)]
    simp [mid1, hmid1L]
  have hEnvApp : nonQuantumEnvs ([clk0] ++ mid1) =
      nonQuantumEnvs [clk0] ++ nonQuantumEnvs mid1 := by
    simp [nonQuantumEnvs]
  rw [htk, hEnvApp, bioCoreSteps_append, hEx0.run_eq]; dsimp only; rw [hEx2.run_eq]
  exact mbAck_preserved_of_offDmem hcfg₀ hdma₀ hnone hoff2

/-- Exact PC sequence of `GhashSetKey` (`opcode = 1`, `0x10` → `0x10`, independent of `H`). -/
noncomputable def setKeyPcs : List (BitVec 32) :=
  fetchPcsOfLeak pollGotCmdLeak ++ [0x26#32] ++
  fetchPcsOfLeak dispatchSetKeyLeak ++ [0x82#32] ++
  fetchPcsOfLeak rebuildTablesCoreLeak ++ [0xac#32] ++
  fetchPcsOfLeak (rebuildEpilogueLeak true) ++
  fetchPcsOfLeak resetAndStoreTagYLeak ++ [0x58#32] ++
  fetchPcsOfLeak finishOkPreAckLeak ++
  fetchPcsOfLeak commitAckLoopLeak

/-- Exact full `LeakTrace` (address + PC + branch) of `GhashSetKey`, **100% independent of `H`**. -/
noncomputable def setKeyFullLeak : LeakTrace 32 :=
  pollGotCmdLeak ++ [.fetch 0x26#32 2] ++
  dispatchSetKeyLeak ++ [.fetch 0x82#32 2] ++
  rebuildTablesCoreLeak ++ [.fetch 0xac#32 2] ++
  rebuildEpilogueLeak true ++
  resetAndStoreTagYLeak ++ [.fetch 0x58#32 2] ++
  finishOkPreAckLeak ++ commitAckLoopLeak

/-- Exact PC sequence of `GhashUpdate` (`opcode = 2`, `0x10` → `0x10`),
**100% independent of `H`, `Y₀`, and DMA blocks**. -/
noncomputable def updatePcs (n : Nat) (resetY : Bool) : List (BitVec 32) :=
  fetchPcsOfLeak pollGotCmdLeak ++ [0x26#32] ++
  fetchPcsOfLeak (dispatchGhashValLeak false false) ++
  ghashBodyPcs n resetY ++ [0x58#32] ++
  fetchPcsOfLeak finishOkPreAckLeak ++
  fetchPcsOfLeak commitAckLoopLeak

/-- Exact PC sequence of `GhashOneShot` (`opcode = 3`, `0x10` → `0x10`),
**100% independent of `H`, `Y₀`, and DMA blocks**. -/
noncomputable def oneShotPcs (n : Nat) (reloadH resetY : Bool) : List (BitVec 32) :=
  fetchPcsOfLeak pollGotCmdLeak ++ [0x26#32] ++
  fetchPcsOfLeak (dispatchGhashValLeak true reloadH) ++
  (if reloadH then
    [0x82#32] ++ fetchPcsOfLeak rebuildTablesCoreLeak ++ [0xac#32] ++
    fetchPcsOfLeak (rebuildEpilogueLeak false)
   else []) ++
  ghashBodyPcs n resetY ++ [0x58#32] ++
  fetchPcsOfLeak finishOkPreAckLeak ++
  fetchPcsOfLeak commitAckLoopLeak

/-- Exact external bus trace of `GhashUpdate` (`opcode = 2`),
**100% independent of `H`, `Y₀`, and DMA blocks**. -/
noncomputable def updateExtLeak (dmaBase : BitVec 32) (n : Nat) (resetY : Bool) :
    LeakTrace 32 :=
  extBusLeak pollGotCmdLeak ++ [.fetch 0x26#32 2] ++
  extBusLeak (dispatchGhashValLeak false false) ++
  ghashBodyExtLeak dmaBase n resetY ++ [.fetch 0x58#32 2] ++
  extBusLeak finishOkPreAckLeak ++ extBusLeak commitAckLoopLeak

private theorem list_split3 {α : Type} (xs : List α) (a b c : Nat) (hlen : xs.length = a + b + c) :
    ∃ x1 x2 x3, xs = x1 ++ x2 ++ x3 ∧ x1.length = a ∧ x2.length = b ∧ x3.length = c := by
  refine ⟨xs.take a, (xs.drop a).take b, xs.drop (a + b), ?_, by simp; omega,
    by simp; omega, by simp; omega⟩
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- **`GhashSetKey` (`opcode = 1`) Persistent Loop Driver (`ghash_core3_setKey_exec`):**
Builds all 4 Shoup tables `T0..T3` in Core 3 SRAM for arbitrary `h : BioWords4`, zeroes `tag_y`,
increments `jobs_completed`, sets `status = 0`, commits `ack_seq = cmd_seq` last, and returns
cleanly to `GhashCore3AtPoll` (`pc = 0x10#32`) with secret-independent `setKeyPcs`. -/
theorem ghash_core3_setKey_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck : BitVec 32} {h : BioWords4}
    (clks : List (BitVec 30)) (hlen : clks.length = setKeyPcs.length)
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck)
    (hNew : mbCmdOfShared sh₀ ≠ lastAck)
    (hOp : mbBodyOfShared sh₀ ⟨0, by decide⟩ = 1#32)
    (hKey : mbHKeyOfShared sh₀ = h) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      BioCoreExec3 c₀ sh₀ clks c₁ sh₁ setKeyPcs ∧
      GhashCore3AtPoll c₁ sh₁ (jobs + 1#32) (mbCmdOfShared sh₀) ∧
      GhashCore3KeyLoaded sh₁ h ∧
      mbTagYOfShared sh₁ = BioWords4.zero ∧
      mbBodyOfShared sh₁ ⟨1, by decide⟩ = 0#32 ∧
      mbBodyOfShared sh₁ ⟨15, by decide⟩ = jobs + 1#32 ∧
      mbAckOfShared sh₁ = mbCmdOfShared sh₀ ∧
      mbAckOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs
        (clks.take (setKeyPcs.length - 2)))).2 = mbAckOfShared sh₀ := by
  rcases hPoll with ⟨hnt, hnp, hpc, hsp, him, hcfg, hjobs, hlack⟩
  have hdma0 : GhashDmaValid sh₀.filter 0x50000080#32 [] := by
    refine ⟨by decide, by decide, ?_⟩
    have := hcfg.2.2.1; unfold ifram0Window0End; simp; omega
  let m0 := mkSnapshotMem sh₀ 0x50000080#32 [] none
  have hrel0 := mkGhashRel_of_snapshot (ack? := none) hnt hnp hpc (by decide) (by decide)
    him hcfg hdma0 (fun _ h => nomatch h) (fun _ h => absurd h (by simp))
  -- Split clks across the 4 x31 boundaries:
  -- A = poll(5), B = x31(1), C = disp(7), D = x31(1), E = rebuild(L), F = x31(1),
  -- G = epil+reset(6+9), H = finish_and_ack(1+13+2)
  let nA := (fetchPcsOfLeak pollGotCmdLeak).length
  let nC := (fetchPcsOfLeak dispatchSetKeyLeak).length
  let nE := (fetchPcsOfLeak rebuildTablesCoreLeak).length
  let nG := (fetchPcsOfLeak (rebuildEpilogueLeak true)).length +
    (fetchPcsOfLeak resetAndStoreTagYLeak).length
  let nH := 1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
    (fetchPcsOfLeak commitAckLoopLeak).length
  have hlenS : clks.length = (nA + 1 + nC) + (1 + nE + 1) + (nG + nH) := by
    rw [hlen]; simp only [setKeyPcs, nA, nC, nE, nG, nH, List.length_append,
      List.length_cons, List.length_nil]; omega
  obtain ⟨c123, c456, c78, hsp1, hl123, hl456, hl78⟩ := list_split3 clks _ _ _ hlenS
  obtain ⟨cA, cB, cC, hspA, hlA, hlB, hlC⟩ := list_split3 c123 nA 1 nC hl123
  obtain ⟨cD, cE, cF, hspD, hlD, hlE, hlF⟩ := list_split3 c456 1 nE 1 hl456
  let cG := c78.take nG
  let cH := c78.drop nG
  have hspG : c78 = cG ++ cH := (List.take_append_drop nG c78).symm
  have hlG : cG.length = nG := by simp [cG, hl78]
  have hlH : cH.length = nH := by simp [cH, hl78]
  cases cB with
  | nil => simp at hlB
  | cons clkB cB' =>
  have hcB' : cB' = [] :=
    List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlB; omega)
  subst hcB'
  cases cD with
  | nil => simp at hlD
  | cons clkD cD' =>
  have hcD' : cD' = [] :=
    List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlD; omega)
  subst hcD'
  cases cF with
  | nil => simp at hlF
  | cons clkF cF' =>
  have hcF' : cF' = [] :=
    List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlF; omega)
  subst hcF'
  -- Span A: poll_got_cmd (0x10 -> 0x26)
  obtain ⟨hCtA, hPA⟩ := poll_got_cmd_ct_spec hcfg (regs := mkRegsOfCore c₀) (m := m0)
    (csrs := ({})) hdma0 (by rw [mkRegsOfCore_lt16 _ .x2 (by decide), hsp])
    (by change mbCmdOfShared sh₀ ≠ sramOfShared sh₀ ⟨11, by decide⟩; rw [hlack]; exact hNew)
  obtain ⟨cA1, shA1, hExAAll, hrelA1, _, hoffA⟩ :=
    bioCoreExec3_of_ctReach him hrel0 (mkGhashMem_invariants hcfg m0 hdma0).2.2.1 hCtA hPA
  have hExA := hExAAll cA hlA
  have hcfgA : Ifram0Window0Config shA1.filter := hExA.filter_eq ▸ hcfg
  have hdmaA : GhashDmaValid shA1.filter 0x50000080#32 [] := hExA.filter_eq ▸ hdma0
  -- Span B: 0x26 c.mv a2, x31
  obtain ⟨hExB, hrelB⟩ := bioCoreExec3_cmv_x31 clkB (readback_pc (by decide) hrelA1)
    dec_0x26.2 (by decide) (by decide) (by decide) (by decide) hExA.imem3_ok hrelA1 bioDec_0x26
  -- Span C: dispatch_set_key (0x28 -> 0x82)
  let rA := (((mkRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11, by decide⟩)).set
    .x14 m0.mbCmd
  let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
  obtain ⟨regsC, hCtC, hspC, ha3C, hPC⟩ :=
    dispatch_set_key_ct_spec hcfgA (regs := rA.set .x12 (3#2 ++ clkB)) (m := mA) (csrs := ({}))
      hdmaA (by simp only [rA, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        mkRegsOfCore_lt16 _ .x2 (by decide), hsp])
      (by simp [rA])
      (by exact hOp)
  obtain ⟨cC1, shC1, hExCAll, hrelC1, _, hoffC⟩ :=
    bioCoreExec3_of_ctReach hExB.imem3_ok hrelB (mkGhashMem_invariants hcfgA mA hdmaA).2.2.1
      hCtC hPC
  have hExC := hExCAll cC hlC
  have hcfgC : Ifram0Window0Config shC1.filter := hExC.filter_eq ▸ hcfgA
  have hdmaC : GhashDmaValid shC1.filter 0x50000080#32 [] := hExC.filter_eq ▸ hdmaA
  -- Span D: 0x82 c.mv a5, x31
  obtain ⟨hExD, hrelD⟩ := bioCoreExec3_cmv_x31 clkD (readback_pc (by decide) hrelC1)
    dec_0x82.2 (by decide) (by decide) (by decide) (by decide) hExC.imem3_ok hrelC1 bioDec_0x82
  -- Span E: rebuild_tables_core (0x84 -> 0xac)
  let mC := { mA with sram := wordArrSet (wordArrSet (wordArrSet mA.sram
    ⟨2, by decide⟩ (3#2 ++ clkB)) ⟨3, by decide⟩ 0#32) ⟨0, by decide⟩ 0#32 }
  have hHEq : (mC.mbBody ⟨5, by decide⟩, mC.mbBody ⟨6, by decide⟩,
      mC.mbBody ⟨7, by decide⟩, mC.mbBody ⟨8, by decide⟩) = bv128ToWords4 (words4ToBv128 h) := by
    rw [bv128ToWords4_words4ToBv128]; exact hKey
  obtain ⟨regsE, sramE, hCtE, hTabsE, hspE, _, hFrSE, hPE⟩ :=
    rebuild_tables_core_ct_spec hcfgC (regs := regsC.set .x15 (3#2 ++ clkD)) (m := mC)
      (csrs := ({})) hdmaC (by simp [hspC]) (by simp [ha3C]) hHEq
  obtain ⟨cE1, shE1, hExEAll, hrelE1, _, hoffE⟩ :=
    bioCoreExec3_of_ctReach hExD.imem3_ok hrelD (mkGhashMem_invariants hcfgC mC hdmaC).2.2.1
      hCtE hPE
  have hExE := hExEAll cE hlE
  have hcfgE : Ifram0Window0Config shE1.filter := hExE.filter_eq ▸ hcfgC
  have hdmaE : GhashDmaValid shE1.filter 0x50000080#32 [] := hExE.filter_eq ▸ hdmaC
  -- Span F: 0xac c.mv a5, x31
  obtain ⟨hExF, hrelF⟩ := bioCoreExec3_cmv_x31 clkF (readback_pc (by decide) hrelE1)
    dec_0xac.2 (by decide) (by decide) (by decide) (by decide) hExE.imem3_ok hrelE1 bioDec_0xac
  -- Span G: rebuild_epilogue (0xae -> 0x44) + reset_and_store_tag_y (0x44 -> 0x58)
  let mE := { mC with sram := sramE }
  have hS0 : mE.sram ⟨0, by decide⟩ = 0#32 := by
    change sramE ⟨0, by decide⟩ = 0#32
    rw [hFrSE ⟨0, by decide⟩ (by decide)]; simp [mC]
  obtain ⟨regsG1, hCtG1, hspG1, ha3G1, hPG1⟩ :=
    rebuild_epilogue_ct_spec hcfgE (regs := regsE.set .x15 (3#2 ++ clkF)) (m := mE)
      (csrs := ({})) hdmaE (by simp [hspE])
  simp only [hS0, beq_self_eq_true, ↓reduceIte] at hCtG1 hPG1
  let vG1 := (regsE.set .x15 (3#2 ++ clkF)).get .x15 - sramE ⟨3, by decide⟩
  let mG1 := { mE with sram := wordArrSet sramE ⟨3, by decide⟩ vG1 }
  obtain ⟨regsG2, hCtG2, hspG2, ha3G2, hPG2⟩ :=
    reset_and_store_tag_y_ct_spec hcfgE (regs := regsG1) (m := mG1) (csrs := ({}))
      hdmaE hspG1 ha3G1
  have hCtG := hCtG1.trans hCtG2
  have hPG := ghashPureLeak_append hPG1 hPG2
  obtain ⟨cG1, shG1, hExGAll, hrelG1, _, hoffG⟩ :=
    bioCoreExec3_of_ctReach hExF.imem3_ok hrelF (mkGhashMem_invariants hcfgE mE hdmaE).2.2.1
      hCtG hPG
  have hExG := hExGAll cG (by rw [hlG, fetchPcsOfLeak_append, List.length_append])
  have hcfgG : Ifram0Window0Config shG1.filter := hExG.filter_eq ▸ hcfgE
  have hdmaG : GhashDmaValid shG1.filter 0x50000080#32 [] := hExG.filter_eq ▸ hdmaE
  -- Span H: 0x58 -> 0x10 (finish_ok + commit-last ack_seq)
  let bG2 := wordArrSet (wordArrSet (wordArrSet (wordArrSet mG1.mbBody
    ⟨9, by decide⟩ 0#32) ⟨10, by decide⟩ 0#32) ⟨11, by decide⟩ 0#32) ⟨12, by decide⟩ 0#32
  let mG2 := { mG1 with mbBody := bG2 }
  obtain ⟨cFin, shFin, hExH, hPollFin, hStatFin, hJobsFin, hAckFin,
      hBodyFin, hSramFin, _, hPreAck⟩ :=
    exec3_finish_ok_and_ack hExG.imem3_ok hcfgG hdmaG rfl hspG2 ha3G2 hrelG1 cH hlH
  have hJobsEq : mG2.sram ⟨10, by decide⟩ = jobs := by
    change wordArrSet sramE ⟨3, by decide⟩ vG1 ⟨10, by decide⟩ = jobs
    rw [wordArrSet_ne sramE (by decide) vG1, hFrSE ⟨10, by decide⟩ (by decide)]
    simpa [mC, mA, m0, mkSnapshotMem] using hjobs
  have hCmdEq : mG2.sram ⟨4, by decide⟩ = mbCmdOfShared sh₀ := by
    change wordArrSet sramE ⟨3, by decide⟩ vG1 ⟨4, by decide⟩ = mbCmdOfShared sh₀
    rw [wordArrSet_ne sramE (by decide) vG1, hFrSE ⟨4, by decide⟩ (by decide)]
    simp [mC, mA, m0, mkSnapshotMem]
  rw [hJobsEq] at hPollFin hJobsFin
  rw [hCmdEq] at hPollFin hAckFin
  have hExAll : BioCoreExec3 c₀ sh₀ clks cFin shFin setKeyPcs := by
    rw [hsp1, hspA, hspD, hspG]
    have h1 :=
      ((((((hExA.trans hExB).trans hExC).trans hExD).trans hExE).trans hExF).trans hExG).trans hExH
    simpa only [setKeyPcs, fetchPcsOfLeak_append, List.append_assoc] using h1
  have hTabsFin : GhashCore3KeyLoaded shFin h := by
    refine sramHasShoupTables_of_ge12 hTabsE fun i hi => ?_
    rw [hSramFin i (by omega) (by omega)]
    exact wordArrSet_ne sramE
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) vG1
  have hTagFin : mbTagYOfShared shFin = BioWords4.zero := by
    unfold mbTagYOfShared BioWords4.zero
    rw [hBodyFin ⟨9, by decide⟩ (by decide) (by decide),
        hBodyFin ⟨10, by decide⟩ (by decide) (by decide),
        hBodyFin ⟨11, by decide⟩ (by decide) (by decide),
        hBodyFin ⟨12, by decide⟩ (by decide) (by decide)]
    rfl
  -- Commit-last ack_seq proof
  have hAckG : mbAckOfShared shG1 = mbAckOfShared sh₀ := by
    rw [mbAck_preserved_of_offDmem hcfgE hdmaE rfl hoffG,
        mbAck_preserved_of_offDmem hcfgC hdmaC rfl hoffE,
        mbAck_preserved_of_offDmem hcfgA hdmaA rfl hoffC,
        mbAck_preserved_of_offDmem hcfg hdma0 rfl hoffA]
  have hPrePrefix : clks.take (setKeyPcs.length - 2) =
      (cA ++ [clkB] ++ cC ++ ([clkD] ++ cE ++ [clkF]) ++ cG) ++
      cH.take (1 + (fetchPcsOfLeak finishOkPreAckLeak).length) := by
    have hPreLen : (cA ++ [clkB] ++ cC ++ ([clkD] ++ cE ++ [clkF]) ++ cG).length =
        nA + 1 + nC + 1 + nE + 1 + nG := by
      simp [hlA, hlC, hlE, hlG]; omega
    have hLenTot : setKeyPcs.length - 2 =
        (nA + 1 + nC + 1 + nE + 1 + nG) + (1 + (fetchPcsOfLeak finishOkPreAckLeak).length) := by
      have hC2 : (fetchPcsOfLeak commitAckLoopLeak).length = 2 := by decide
      simp only [setKeyPcs, nA, nC, nE, nG, List.length_append, List.length_cons,
        List.length_nil, hC2]; omega
    rw [hLenTot, hsp1, hspA, hspD, hspG]
    have hAssoc : (cA ++ [clkB] ++ cC) ++ ([clkD] ++ cE ++ [clkF]) ++ (cG ++ cH) =
        (cA ++ [clkB] ++ cC ++ ([clkD] ++ cE ++ [clkF]) ++ cG) ++ cH := by
      simp [List.append_assoc]
    rw [hAssoc, List.take_append, List.take_of_length_le (by omega), hPreLen,
      Nat.add_sub_cancel_left]
  have hPreEx := (((((hExA.trans hExB).trans hExC).trans hExD).trans hExE).trans hExF).trans hExG
  have hPreRun : bioCoreSteps 3 c₀ sh₀
      (nonQuantumEnvs (cA ++ [clkB] ++ cC ++ ([clkD] ++ cE ++ [clkF]) ++ cG)) = (cG1, shG1) := by
    simpa only [List.append_assoc] using hPreEx.run_eq
  refine ⟨cFin, shFin, hExAll, hPollFin, hTabsFin, hTagFin, hStatFin, hJobsFin, hAckFin, ?_⟩
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun _ _ => by
    simp [nonQuantumEnvs]
  rw [hPrePrefix, hEnvApp, bioCoreSteps_append, hPreRun, hPreAck, hAckG]

/-- **`GhashUpdate` (`opcode = 2`) & `GhashOneShot` (`opcode = 3`) Unified Persistent Driver
(`ghash_core3_ghash_exec`):**
Handles BOTH `GhashUpdate` (`isOneShot = false`, `reloadH = false`) and `GhashOneShot`
(`isOneShot = true`, arbitrary `reloadH : Bool`), arbitrary `resetY : Bool`, arbitrary `H`, `Y₀`,
and arbitrary `N ∈ [1, 8191]` 16-byte DMA blocks!
Proves exact NIST SP 800-38D GHASH output (`ghashBioWordsAcc h y0 blocks`), Shoup table
preservation/establishment, DMA preservation, commit-last `ack_seq`, and clean return to
`GhashCore3AtPoll` (`pc = 0x10#32`). -/
theorem ghash_core3_ghash_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : BioWords4} {blocks : List BioWords4}
    {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      (if isOneShot then oneShotPcs blocks.length reloadH resetY
       else updatePcs blocks.length resetY).length)
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck)
    (hNew : mbCmdOfShared sh₀ ≠ lastAck)
    (hOp : mbBodyOfShared sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : mbBodyOfShared sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : mbBodyOfShared sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (mbBodyOfShared sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (mbBodyOfShared sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hnPos : 1 ≤ blocks.length) (hnLt : blocks.length < 8192)
    (hdma : GhashDmaValid sh₀.filter dmaBase (blocksToDmaWords blocks))
    (hDmaMem : ExtHasDmaBlocks sh₀ dmaBase blocks)
    (hKeyCond : if reloadH then mbHKeyOfShared sh₀ = h else GhashCore3KeyLoaded sh₀ h) :
    let pcs := if isOneShot then oneShotPcs blocks.length reloadH resetY
               else updatePcs blocks.length resetY
    let y0 := if resetY then BioWords4.zero else mbTagYOfShared sh₀
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      BioCoreExec3 c₀ sh₀ clks c₁ sh₁ pcs ∧
      GhashCore3AtPoll c₁ sh₁ (jobs + 1#32) (mbCmdOfShared sh₀) ∧
      GhashCore3KeyLoaded sh₁ h ∧
      mbTagYOfShared sh₁ = ghashBioWordsAcc h y0 blocks ∧
      mbBodyOfShared sh₁ ⟨1, by decide⟩ = 0#32 ∧
      mbBodyOfShared sh₁ ⟨15, by decide⟩ = jobs + 1#32 ∧
      mbAckOfShared sh₁ = mbCmdOfShared sh₀ ∧
      ExtHasDmaBlocks sh₁ dmaBase blocks ∧
      mbAckOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs
        (clks.take (pcs.length - 2)))).2 = mbAckOfShared sh₀ := by
  intro pcs y0
  rcases hPoll with ⟨hnt, hnp, hpc, hsp, him, hcfg, hjobs, hlack⟩
  let ws := blocksToDmaWords blocks
  have hwsLen : ws.length = 4 * blocks.length := blocksToDmaWords_length blocks
  have hend : ifram0Window0End sh₀.filter ≤ 0x5001F000 := by
    unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
  have hfit : dmaBase.toNat + 16 * blocks.length ≤ 0x5001F000 := by
    have := hdma.2.2; rw [hwsLen] at this; omega
  let m0 := mkSnapshotMem sh₀ dmaBase ws none
  have hrel0 := mkGhashRel_of_snapshot (ack? := none) hnt hnp hpc (by decide) (by decide)
    him hcfg hdma (fun _ h => nomatch h) hDmaMem
  have hDmaBlocks : dmaBlocksFrom ws 0 blocks.length = blocks :=
    dmaBlocksFrom_blocksToDmaWords blocks
  -- Split clks: A = poll, B = x31#1, C = val, R = optional rebuild, D = body, H = finish+ack
  let nA := (fetchPcsOfLeak pollGotCmdLeak).length
  let nC := (fetchPcsOfLeak (dispatchGhashValLeak isOneShot reloadH)).length
  let nR := if reloadH then
      1 + (fetchPcsOfLeak rebuildTablesCoreLeak).length + 1 +
      (fetchPcsOfLeak (rebuildEpilogueLeak false)).length
    else 0
  let nD := (ghashBodyPcs blocks.length resetY).length
  let nH := 1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
    (fetchPcsOfLeak commitAckLoopLeak).length
  have hPcsDef : pcs =
      fetchPcsOfLeak pollGotCmdLeak ++ [0x26#32] ++
      fetchPcsOfLeak (dispatchGhashValLeak isOneShot reloadH) ++
      (if reloadH then
        [0x82#32] ++ fetchPcsOfLeak rebuildTablesCoreLeak ++ [0xac#32] ++
        fetchPcsOfLeak (rebuildEpilogueLeak false)
       else []) ++
      ghashBodyPcs blocks.length resetY ++ [0x58#32] ++
      fetchPcsOfLeak finishOkPreAckLeak ++
      fetchPcsOfLeak commitAckLoopLeak := by
    cases isOneShot with
    | true => rfl
    | false =>
      have hrF : reloadH = false := by
        cases h : reloadH
        · rfl
        · exact absurd (hRelImp h) (by decide)
      subst hrF; simp only [pcs, updatePcs, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hlenS : clks.length = (nA + 1 + nC) + nR + (nD + nH) := by
    change clks.length = pcs.length at hlen
    rw [hlen, hPcsDef]
    cases reloadH <;> simp only [nA, nC, nR, nD, nH, List.length_append, List.length_cons,
      List.length_nil, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨c123, cR, cDH, hsp1, hl123, hlR, hlDH⟩ := list_split3 clks _ _ _ hlenS
  obtain ⟨cA, cB, cC, hspA, hlA, hlB, hlC⟩ := list_split3 c123 nA 1 nC hl123
  let cD := cDH.take nD
  let cH := cDH.drop nD
  have hspD : cDH = cD ++ cH := (List.take_append_drop nD cDH).symm
  have hlD : cD.length = nD := by simp [cD, hlDH]
  have hlH : cH.length = nH := by simp [cH, hlDH]
  cases cB with
  | nil => simp at hlB
  | cons clkB cB' =>
  have hcB' : cB' = [] :=
    List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlB; omega)
  subst hcB'
  -- Span A: poll_got_cmd (0x10 -> 0x26)
  obtain ⟨hCtA, hPA⟩ := poll_got_cmd_ct_spec hcfg (regs := mkRegsOfCore c₀) (m := m0)
    (csrs := ({})) hdma (by rw [mkRegsOfCore_lt16 _ .x2 (by decide), hsp])
    (by change mbCmdOfShared sh₀ ≠ sramOfShared sh₀ ⟨11, by decide⟩; rw [hlack]; exact hNew)
  obtain ⟨cA1, shA1, hExAAll, hrelA1, _, hoffA⟩ :=
    bioCoreExec3_of_ctReach him hrel0 (mkGhashMem_invariants hcfg m0 hdma).2.2.1 hCtA hPA
  have hExA := hExAAll cA hlA
  have hcfgA : Ifram0Window0Config shA1.filter := hExA.filter_eq ▸ hcfg
  have hdmaA : GhashDmaValid shA1.filter dmaBase ws := hExA.filter_eq ▸ hdma
  -- Span B: 0x26 c.mv a2, x31
  obtain ⟨hExB, hrelB⟩ := bioCoreExec3_cmv_x31 clkB (readback_pc (by decide) hrelA1)
    dec_0x26.2 (by decide) (by decide) (by decide) (by decide) hExA.imem3_ok hrelA1 bioDec_0x26
  -- Span C: dispatch_ghash_val (0x28 -> 0x82 if isOneShot && reloadH else 0xfa)
  let rA := (((mkRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11, by decide⟩)).set
    .x14 m0.mbCmd
  let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
  obtain ⟨regsC, hCtC, hspC, ha3C, hPC⟩ :=
    dispatch_ghash_val_ct_spec hcfgA (regs := rA.set .x12 (3#2 ++ clkB)) (m := mA) (csrs := ({}))
      (isOneShot := isOneShot) (reloadH := reloadH) (n := blocks.length) hdmaA
      (by simp only [rA, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        mkRegsOfCore_lt16 _ .x2 (by decide), hsp]) (by simp [rA])
      hOp hPtr hNum hnPos hnLt hfit hFlg1
  have hRelEq : (isOneShot && reloadH) = reloadH := by
    cases hr : reloadH
    · simp
    · rw [hRelImp hr]; rfl
  rw [hRelEq] at hCtC
  obtain ⟨cC1, shC1, hExCAll, hrelC1, _, hoffC⟩ :=
    bioCoreExec3_of_ctReach hExB.imem3_ok hrelB (mkGhashMem_invariants hcfgA mA hdmaA).2.2.1
      hCtC hPC
  have hExC := hExCAll cC hlC
  have hcfgC : Ifram0Window0Config shC1.filter := hExC.filter_eq ▸ hcfgA
  have hdmaC : GhashDmaValid shC1.filter dmaBase ws := hExC.filter_eq ▸ hdmaA
  let mC := { mA with sram := wordArrSet (wordArrSet (wordArrSet (wordArrSet mA.sram
    ⟨2, by decide⟩ (3#2 ++ clkB)) ⟨3, by decide⟩ 0#32)
    ⟨0, by decide⟩ (BitVec.ofNat 32 blocks.length)) ⟨1, by decide⟩ dmaBase }
  -- Optional Span R: rebuild tables if reloadH = true, else identity at 0xfa!
  have hAtFa : ∃ (cF : BioCoreState) (shF : BioSharedState) (regsF : RegFile 32)
      (sramF : Fin 844 → BitVec 32),
      BioCoreExec3 cC1 shC1 cR cF shF
        (if reloadH then
          [0x82#32] ++ fetchPcsOfLeak rebuildTablesCoreLeak ++ [0xac#32] ++
          fetchPcsOfLeak (rebuildEpilogueLeak false)
         else []) ∧
      BioKrakenRelScratch 3 ghashImg 0#32 cF shF
        ⟨⟨regsF, mkGhashMem { mC with sram := sramF }, ({})⟩, Int64.ofNat 0xfa⟩ ∧
      regsF.get .x2 = 0x02D0#32 ∧ regsF.get .x13 = 0x50000000#32 ∧
      SramHasShoupTables sramF (words4ToBv128 h) ∧
      sramF ⟨0, by decide⟩ = BitVec.ofNat 32 blocks.length ∧
      sramF ⟨1, by decide⟩ = dmaBase ∧
      sramF ⟨4, by decide⟩ = mbCmdOfShared sh₀ ∧
      sramF ⟨10, by decide⟩ = jobs ∧
      mbAckOfShared shF = mbAckOfShared shC1 := by
    cases hr : reloadH with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrelC1 hKeyCond ⊢
      have hcR0 : cR = [] := List.eq_nil_of_length_eq_zero (by simpa [nR, hr] using hlR)
      subst hcR0
      refine ⟨cC1, shC1, regsC, mC.sram, BioCoreExec3.refl _ _ hExC.imem3_ok, hrelC1,
        hspC, ha3C, ?_, by simp [mC], by simp [mC], by simp [mC, mA, m0, mkSnapshotMem],
        by simpa [mC, mA, m0, mkSnapshotMem] using hjobs, rfl⟩
      refine sramHasShoupTables_of_ge12 hKeyCond fun i hi => ?_
      dsimp only [mC, mA, m0, mkSnapshotMem]
      rw [wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          wordArrSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
    | true =>
      simp only [hr, ↓reduceIte] at hrelC1 hKeyCond ⊢
      let nE := (fetchPcsOfLeak rebuildTablesCoreLeak).length
      let nEp := (fetchPcsOfLeak (rebuildEpilogueLeak false)).length
      have hlR' : cR.length = 1 + nE + (1 + nEp) := by
        simp only [nR, hr, ↓reduceIte] at hlR; omega
      obtain ⟨cR1, cRE, cR23, hspR1, hlR1, hlRE, hlR23⟩ := list_split3 cR 1 nE (1 + nEp) hlR'
      cases cR1 with
      | nil => simp at hlR1
      | cons clkR1 cR1' =>
      have hcR1' : cR1' = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlR1; omega)
      subst hcR1'
      cases cR23 with
      | nil => simp at hlR23; omega
      | cons clkR2 cREp =>
      have hlREp : cREp.length = nEp := by simp only [List.length_cons] at hlR23; omega
      obtain ⟨hExR1, hrelR1⟩ := bioCoreExec3_cmv_x31 clkR1 (readback_pc (by decide) hrelC1)
        dec_0x82.2 (by decide) (by decide) (by decide) (by decide) hExC.imem3_ok hrelC1 bioDec_0x82
      have hHEq : (mC.mbBody ⟨5, by decide⟩, mC.mbBody ⟨6, by decide⟩,
          mC.mbBody ⟨7, by decide⟩, mC.mbBody ⟨8, by decide⟩) =
            bv128ToWords4 (words4ToBv128 h) := by
        rw [bv128ToWords4_words4ToBv128]; exact hKeyCond
      obtain ⟨regsE, sramE, hCtE, hTabsE, hspE, _, hFrSE, hPE⟩ :=
        rebuild_tables_core_ct_spec hcfgC (regs := regsC.set .x15 (3#2 ++ clkR1)) (m := mC)
          (csrs := ({})) hdmaC (by simp [hspC]) (by simp [ha3C]) hHEq
      obtain ⟨cE1, shE1, hExEAll, hrelE1, _, hoffE⟩ :=
        bioCoreExec3_of_ctReach hExR1.imem3_ok hrelR1 (mkGhashMem_invariants hcfgC mC hdmaC).2.2.1
          hCtE hPE
      have hExE := hExEAll cRE hlRE
      have hcfgE : Ifram0Window0Config shE1.filter := hExE.filter_eq ▸ hcfgC
      have hdmaE : GhashDmaValid shE1.filter dmaBase ws := hExE.filter_eq ▸ hdmaC
      obtain ⟨hExR2, hrelR2⟩ := bioCoreExec3_cmv_x31 clkR2 (readback_pc (by decide) hrelE1)
        dec_0xac.2 (by decide) (by decide) (by decide) (by decide) hExE.imem3_ok hrelE1 bioDec_0xac
      let mE := { mC with sram := sramE }
      have hS0 : mE.sram ⟨0, by decide⟩ = BitVec.ofNat 32 blocks.length := by
        change sramE ⟨0, by decide⟩ = _; rw [hFrSE ⟨0, by decide⟩ (by decide)]; simp [mC]
      have hS0Ne : (mE.sram ⟨0, by decide⟩ == 0#32) = false := by
        rw [hS0]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      obtain ⟨regsEp, hCtEp, hspEp, ha3Ep, hPEp⟩ :=
        rebuild_epilogue_ct_spec hcfgE (regs := regsE.set .x15 (3#2 ++ clkR2)) (m := mE)
          (csrs := ({})) hdmaE (by simp [hspE])
      simp only [hS0Ne, Bool.false_eq_true, ↓reduceIte] at hCtEp hPEp
      obtain ⟨cEp1, shEp1, hExEpAll, hrelEp1, _, hoffEp⟩ :=
        bioCoreExec3_of_ctReach hExR2.imem3_ok hrelR2 (mkGhashMem_invariants hcfgE mE hdmaE).2.2.1
          hCtEp hPEp
      have hExEp := hExEpAll cREp hlREp
      let sramF := wordArrSet sramE ⟨3, by decide⟩
        ((regsE.set .x15 (3#2 ++ clkR2)).get .x15 - sramE ⟨3, by decide⟩)
      refine ⟨cEp1, shEp1, regsEp, sramF, ?_, hrelEp1, hspEp, ha3Ep,
        sramHasShoupTables_of_ge12 hTabsE (fun i hi =>
          wordArrSet_ne sramE
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _),
        by dsimp only [sramF]; rw [wordArrSet_ne sramE (by decide)]; exact hS0,
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide), hFrSE ⟨1, by decide⟩ (by decide)]; simp [mC],
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide), hFrSE ⟨4, by decide⟩ (by decide)]
          simp [mC, mA, m0, mkSnapshotMem],
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide), hFrSE ⟨10, by decide⟩ (by decide)]
          simpa [mC, mA, m0, mkSnapshotMem] using hjobs,
        by rw [mbAck_preserved_of_offDmem hcfgE hdmaE rfl hoffEp,
               mbAck_preserved_of_offDmem hcfgC hdmaC rfl hoffE]⟩
      rw [hspR1, show [clkR1] ++ cRE ++ (clkR2 :: cREp) =
        (([clkR1] ++ cRE) ++ [clkR2]) ++ cREp by simp [List.append_assoc]]
      have h := ((hExR1.trans hExE).trans hExR2).trans hExEp
      simpa only [List.append_assoc] using h
  obtain ⟨cF, shF, regsF, sramF, hExR, hrelF, hspF, ha3F, hTabsF,
    hS0F, hS1F, hS4F, hS10F, hAckF⟩ := hAtFa
  have hcfgF : Ifram0Window0Config shF.filter := hExR.filter_eq ▸ hcfgC
  have hdmaF : GhashDmaValid shF.filter dmaBase ws := hExR.filter_eq ▸ hdmaC
  let mF := { mC with sram := sramF }
  -- Span D: ghash_body_ct_spec (0xfa -> 0x58)
  obtain ⟨regsD, sramD, ΔD, hCtD, hspD', ha3D, hTabsD, hFrSD, hPD, hPcD, _⟩ :=
    ghash_body_ct_spec hcfgF (regs := regsF) (m := mF) (csrs := ({}))
      (h := words4ToBv128 h) (n := blocks.length) (resetY := resetY)
      hdmaF hnPos hnLt
        (by dsimp only [mF, mC, mA, m0, mkSnapshotMem]; rw [hwsLen]; exact Nat.le_refl _)
      hspF ha3F hS0F hS1F hTabsF hFlg0
  obtain ⟨cD1, shD1, hExDAll, hrelD1, _, hoffD⟩ :=
    bioCoreExec3_of_ctReach hExR.imem3_ok hrelF (mkGhashMem_invariants hcfgF mF hdmaF).2.2.1
      hCtD hPD
  have hExD : BioCoreExec3 cF shF cD cD1 shD1 (ghashBodyPcs blocks.length resetY) := by
    rw [← hPcD]; exact hExDAll cD (by rw [hPcD]; exact hlD)
  have hcfgD : Ifram0Window0Config shD1.filter := hExD.filter_eq ▸ hcfgF
  have hdmaD : GhashDmaValid shD1.filter dmaBase ws := hExD.filter_eq ▸ hdmaF
  -- Span H: 0x58 -> 0x10 (finish_ok + commit-last ack_seq)
  let yOut :=
    ghashBioWordsAcc (bv128ToWords4 (words4ToBv128 h)) y0 (dmaBlocksFrom ws 0 blocks.length)
  have hyOutEq : yOut = ghashBioWordsAcc h y0 blocks := by
    dsimp only [yOut]; rw [bv128ToWords4_words4ToBv128, hDmaBlocks]
  let bD := wordArrSet (wordArrSet (wordArrSet (wordArrSet mF.mbBody
    ⟨9, by decide⟩ yOut.1) ⟨10, by decide⟩ yOut.2.1)
    ⟨11, by decide⟩ yOut.2.2.1) ⟨12, by decide⟩ yOut.2.2.2
  let mD := { mF with sram := sramD, mbBody := bD }
  obtain ⟨cFin, shFin, hExH, hPollFin, hStatFin, hJobsFin, hAckFin, hBodyFin, hSramFin,
    hDmaFin, hPreAck⟩ :=
    exec3_finish_ok_and_ack hExD.imem3_ok hcfgD hdmaD rfl hspD' ha3D hrelD1 cH hlH
  have hS10D : mD.sram ⟨10, by decide⟩ = jobs := by
    change sramD ⟨10, by decide⟩ = jobs
    rw [hFrSD ⟨10, by decide⟩ (by decide) (by decide) (by decide)]; exact hS10F
  have hS4D : mD.sram ⟨4, by decide⟩ = mbCmdOfShared sh₀ := by
    change sramD ⟨4, by decide⟩ = mbCmdOfShared sh₀
    rw [hFrSD ⟨4, by decide⟩ (by decide) (by decide) (by decide)]; exact hS4F
  rw [hS10D] at hPollFin hJobsFin
  rw [hS4D] at hPollFin hAckFin
  have hExAll : BioCoreExec3 c₀ sh₀ clks cFin shFin pcs := by
    rw [hsp1, hspA, hspD, hPcsDef]
    have h := ((((hExA.trans hExB).trans hExC).trans hExR).trans hExD).trans hExH
    simpa only [List.append_assoc] using h
  have hTabsFin : GhashCore3KeyLoaded shFin h :=
    sramHasShoupTables_of_ge12 hTabsD fun i hi => hSramFin i (by omega) (by omega)
  have hTagFin : mbTagYOfShared shFin = ghashBioWordsAcc h y0 blocks := by
    rw [← hyOutEq]; unfold mbTagYOfShared
    rw [hBodyFin ⟨9, by decide⟩ (by decide) (by decide),
        hBodyFin ⟨10, by decide⟩ (by decide) (by decide),
        hBodyFin ⟨11, by decide⟩ (by decide) (by decide),
        hBodyFin ⟨12, by decide⟩ (by decide) (by decide)]
    rfl
  have hAckD : mbAckOfShared shD1 = mbAckOfShared sh₀ := by
    rw [mbAck_preserved_of_offDmem hcfgF hdmaF rfl hoffD, hAckF,
        mbAck_preserved_of_offDmem hcfgA hdmaA rfl hoffC,
        mbAck_preserved_of_offDmem hcfg hdma rfl hoffA]
  have hPrePrefix : clks.take (pcs.length - 2) =
      (cA ++ [clkB] ++ cC ++ cR ++ cD) ++
      cH.take (1 + (fetchPcsOfLeak finishOkPreAckLeak).length) := by
    have hPreLen : (cA ++ [clkB] ++ cC ++ cR ++ cD).length = nA + 1 + nC + nR + nD := by
      simp [hlA, hlC, hlR, hlD]; omega
    have hLenTot : pcs.length - 2 =
        (nA + 1 + nC + nR + nD) + (1 + (fetchPcsOfLeak finishOkPreAckLeak).length) := by
      have hC2 : (fetchPcsOfLeak commitAckLoopLeak).length = 2 := by decide
      rw [hPcsDef]
      cases reloadH <;> simp only [nA, nC, nR, nD, List.length_append, List.length_cons,
        List.length_nil, hC2, ↓reduceIte, Bool.false_eq_true] <;> omega
    rw [hLenTot, hsp1, hspA, hspD]
    have hAssoc : (cA ++ [clkB] ++ cC) ++ cR ++ (cD ++ cH) =
        (cA ++ [clkB] ++ cC ++ cR ++ cD) ++ cH := by simp [List.append_assoc]
    rw [hAssoc, List.take_append, List.take_of_length_le (by omega), hPreLen,
      Nat.add_sub_cancel_left]
  have hPreEx := (((hExA.trans hExB).trans hExC).trans hExR).trans hExD
  have hPreRun : bioCoreSteps 3 c₀ sh₀
      (nonQuantumEnvs (cA ++ [clkB] ++ cC ++ cR ++ cD)) = (cD1, shD1) := by
    simpa only [List.append_assoc] using hPreEx.run_eq
  refine ⟨cFin, shFin, hExAll, hPollFin, hTabsFin, hTagFin,
    hStatFin, hJobsFin, hAckFin, hDmaFin, ?_⟩
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun _ _ => by
    simp [nonQuantumEnvs]
  rw [hPrePrefix, hEnvApp, bioCoreSteps_append, hPreRun, hPreAck, hAckD]

/-- **Full Address+PC Constant-Time Certificate for Shoup Table Build (`rebuild_tables_ct_leak`):**
For ANY two secret keys `h₁, h₂ : BitVec 128`, `rebuild_tables_from_mb` executes the **exact same
full `LeakTrace` (`rebuildTablesCoreLeak`: every fetch PC, branch outcome, and SRAM/mailbox
load/store address)** with zero secret dependence. -/
theorem rebuild_tables_ct_leak {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs₁ regs₂ : RegFile 32} {m₁ m₂ : GhashMemState} {csrs₁ csrs₂ : CsrFile 32}
    {h₁ h₂ : BitVec 128}
    (hdma₁ : GhashDmaValid cfg m₁.dmaBase m₁.dmaWords)
    (hdma₂ : GhashDmaValid cfg m₂.dmaBase m₂.dmaWords)
    (hsp₁ : regs₁.get .x2 = 0x02D0#32) (ha3₁ : regs₁.get .x13 = 0x50000000#32)
    (hsp₂ : regs₂.get .x2 = 0x02D0#32) (ha3₂ : regs₂.get .x13 = 0x50000000#32)
    (hH₁ : (m₁.mbBody ⟨5, by decide⟩, m₁.mbBody ⟨6, by decide⟩,
            m₁.mbBody ⟨7, by decide⟩, m₁.mbBody ⟨8, by decide⟩) = bv128ToWords4 h₁)
    (hH₂ : (m₂.mbBody ⟨5, by decide⟩, m₂.mbBody ⟨6, by decide⟩,
            m₂.mbBody ⟨7, by decide⟩, m₂.mbBody ⟨8, by decide⟩) = bv128ToWords4 h₂) :
    ∃ (r₁' r₂' : RegFile 32) (s₁' s₂' : Fin 844 → BitVec 32),
      CtReach ⟨⟨regs₁, mkGhashMem m₁, csrs₁⟩, Int64.ofNat 0x84⟩
        ⟨⟨r₁', mkGhashMem { m₁ with sram := s₁' }, csrs₁⟩, Int64.ofNat 0xac⟩
        rebuildTablesCoreLeak ∧
      CtReach ⟨⟨regs₂, mkGhashMem m₂, csrs₂⟩, Int64.ofNat 0x84⟩
        ⟨⟨r₂', mkGhashMem { m₂ with sram := s₂' }, csrs₂⟩, Int64.ofNat 0xac⟩
        rebuildTablesCoreLeak ∧
      SramHasShoupTables s₁' h₁ ∧ SramHasShoupTables s₂' h₂ := by
  obtain ⟨r₁', s₁', h1, hT1, _, _, _, _⟩ :=
    rebuild_tables_core_ct_spec hcfg hdma₁ hsp₁ ha3₁ hH₁
  obtain ⟨r₂', s₂', h2, hT2, _, _, _, _⟩ :=
    rebuild_tables_core_ct_spec hcfg hdma₂ hsp₂ ha3₂ hH₂
  exact ⟨r₁', r₂', s₁', s₂', h1, h2, hT1, hT2⟩

/-- **Universal External-Bus + PC Constant-Time Certificate for Multi-Block GHASH
(`ghash_body_ext_ct_leak`):**
For ANY two secret keys `h₁, h₂`, ANY two accumulators `Y₀₁, Y₀₂`, and ANY two `N`-block DMA
inputs at the same `dmaBase`, the GHASH body (`0xfa` → `0x58`) produces **identical PC traces
(`ghashBodyPcs n resetY`) AND identical external AHB bus traces
(`ghashBodyExtLeak dmaBase n resetY`)**;
all table loads lie strictly inside Core 3's fixed-latency private SRAM (`0x0300..0x0FFC`). -/
theorem ghash_body_ext_ct_leak {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs₁ regs₂ : RegFile 32} {m₁ m₂ : GhashMemState} {csrs₁ csrs₂ : CsrFile 32}
    {h₁ h₂ : BitVec 128} {n : Nat} {resetY : Bool}
    (hSameBase : m₁.dmaBase = m₂.dmaBase)
    (hdma₁ : GhashDmaValid cfg m₁.dmaBase m₁.dmaWords)
    (hdma₂ : GhashDmaValid cfg m₂.dmaBase m₂.dmaWords)
    (hnPos : 1 ≤ n) (hnLt : n < 8192)
    (hlen₁ : 4 * n ≤ m₁.dmaWords.length) (hlen₂ : 4 * n ≤ m₂.dmaWords.length)
    (hsp₁ : regs₁.get .x2 = 0x02D0#32) (ha3₁ : regs₁.get .x13 = 0x50000000#32)
    (hsp₂ : regs₂.get .x2 = 0x02D0#32) (ha3₂ : regs₂.get .x13 = 0x50000000#32)
    (hNum₁ : m₁.sram ⟨0, by decide⟩ = BitVec.ofNat 32 n)
    (hNum₂ : m₂.sram ⟨0, by decide⟩ = BitVec.ofNat 32 n)
    (hPtr₁ : m₁.sram ⟨1, by decide⟩ = m₁.dmaBase)
    (hPtr₂ : m₂.sram ⟨1, by decide⟩ = m₂.dmaBase)
    (hTabs₁ : SramHasShoupTables m₁.sram h₁) (hTabs₂ : SramHasShoupTables m₂.sram h₂)
    (hFlg₁ : (m₁.mbBody ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg₂ : (m₂.mbBody ⟨4, by decide⟩).getLsbD 0 = resetY) :
    ∃ (r₁' r₂' : RegFile 32) (s₁' s₂' : Fin 844 → BitVec 32) (Δ₁ Δ₂ : LeakTrace 32),
      (∃ b₁', CtReach ⟨⟨regs₁, mkGhashMem m₁, csrs₁⟩, Int64.ofNat 0xfa⟩
        ⟨⟨r₁', mkGhashMem { m₁ with sram := s₁', mbBody := b₁' }, csrs₁⟩, Int64.ofNat 0x58⟩ Δ₁) ∧
      (∃ b₂', CtReach ⟨⟨regs₂, mkGhashMem m₂, csrs₂⟩, Int64.ofNat 0xfa⟩
        ⟨⟨r₂', mkGhashMem { m₂ with sram := s₂', mbBody := b₂' }, csrs₂⟩, Int64.ofNat 0x58⟩ Δ₂) ∧
      fetchPcsOfLeak Δ₁ = fetchPcsOfLeak Δ₂ ∧
      extBusLeak Δ₁ = extBusLeak Δ₂ := by
  obtain ⟨r₁', s₁', Δ₁, h1, _, _, _, _, _, hPc1, hExt1⟩ :=
    ghash_body_ct_spec hcfg hdma₁ hnPos hnLt hlen₁ hsp₁ ha3₁ hNum₁ hPtr₁ hTabs₁ hFlg₁
  obtain ⟨r₂', s₂', Δ₂, h2, _, _, _, _, _, hPc2, hExt2⟩ :=
    ghash_body_ct_spec hcfg hdma₂ hnPos hnLt hlen₂ hsp₂ ha3₂ hNum₂ hPtr₂ hTabs₂ hFlg₂
  exact ⟨r₁', r₂', s₁', s₂', Δ₁, Δ₂, ⟨_, h1⟩, ⟨_, h2⟩, hPc1.trans hPc2.symm,
    by rw [hExt1, hExt2, hSameBase]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
