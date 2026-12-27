/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakPreAbsorbExec
import Kraken.OmniSemantics

/-!
# Output Flush, FIFO-Empty Event Wait & Cycle-Counter Command (`KeccakFlushCycExec`)

Proves the pure-`BioIsa` (`KeccakStreamExec`) transitions for:
- `keccak_waitEmpty_exec`: `.Lwait_fifo_empty` (`kcWaitEmptyPc isC1` → `0x000c#32`).
- `keccak_finishFlush_exec`: `.Lfinish_flush` (`kcFlushBase isC1` → `0x000c#32`), computing
  30-bit cycle delta `last_cyc`, updating `total_cyc`, flushing `outWords` from
  `OUT_BUF[0..outWords)` to `kcFifo isC1`, and synchronizing on FIFO-empty event.
- `keccak_getCyc_exec`: `.Lop_get_cyc` (`kcGetCycPc isC1` → `0x000c#32`), pushing
  `[last_cyc, total_cyc, cur_cyc]`, optionally resetting `total_cyc`, and waiting FIFO-empty.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Fast Flush-Segment Decode & Lifted `kcFlushImg` CT Helpers -/

theorem kcFlushImg_size (isC1 : Bool) : (kcFlushImg isC1).size = 84 := by
  cases isC1 <;> simp [kcFlushImg, c0FlushImg_size, c1FlushImg_size]

theorem kcFlushImg_fit (isC1 : Bool) :
    (kcFlushBase isC1).toNat + (kcFlushImg isC1).size ≤ 0x1000 := by
  rw [kcFlushImg_size]; cases isC1 <;> decide

theorem kcTextWords_getD_flush {isC1 : Bool} {k : Nat} (hk : k < 21) :
    (kcTextWords isC1).getD ((kcFlushBase isC1).toNat / 4 + k) 0#32 =
      (if isC1 then c1FlushCycWords else c0FlushCycWords).getD k 0#32 := by
  cases isC1
  · unfold kcTextWords c0TextWords kcFlushBase
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD,
      BitVec.toNat_ofNat]
    rw [List.getElem?_append_right (by rw [c0HeadWords_len]; omega), c0HeadWords_len,
      List.getElem?_append_right (by rw [sharedAuxWords_len]; omega), sharedAuxWords_len,
      List.getElem?_append_left (by rw [c0FlushCycWords_len]; omega),
      show 880 / 4 + k - 130 - 90 = k by omega]
  · unfold kcTextWords c1TextWords kcFlushBase
    simp only [↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD, BitVec.toNat_ofNat]
    rw [List.getElem?_append_right (by rw [c1HeadWords_len]; omega), c1HeadWords_len,
      List.getElem?_append_right (by rw [sharedAuxWords_len]; omega), sharedAuxWords_len,
      List.getElem?_append_left (by rw [c1FlushCycWords_len]; omega),
      show 740 / 4 + k - 95 - 90 = k by omega]

theorem bioDecode_at_kcFlush {isC1 : Bool} {sh : BioSharedState} {off : Nat}
    {d? : Option DecodedBioInstr} (him : KeccakImemLoaded isC1 sh.imems)
    (hlt : off < 84) (hev : off % 2 = 0)
    (h16 : off % 4 = 2 →
      (((if isC1 then c1FlushCycWords else c0FlushCycWords).getD (off / 4) 0#32).extractLsb' 16
        16).extractLsb' 0 2 ≠ 3#2)
    (hdec :
      let w := (if isC1 then c1FlushCycWords else c0FlushCycWords).getD (off / 4) 0#32
      let lo := if off % 4 == 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16
      let full := if off % 4 == 0 then w else 0#16 ++ lo
      bioDecode lo full = d?) :
    bioDecode (bioFetchHalf (kcCid isC1) sh ((kcFlushBase isC1 + BitVec.ofNat 32 off) &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh ((kcFlushBase isC1 + BitVec.ofNat 32 off) &&& ~~~1#32)) =
        d? := by
  have hnat : (kcFlushBase isC1 + BitVec.ofNat 32 off).toNat = (kcFlushBase isC1).toNat + off := by
    cases isC1 <;> simp only [kcFlushBase, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hdiv : ((kcFlushBase isC1).toNat + off) / 4 = (kcFlushBase isC1).toNat / 4 + off / 4 := by
    cases isC1 <;> simp only [kcFlushBase, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat] <;> omega
  have hmod4 : ((kcFlushBase isC1).toNat + off) % 4 = off % 4 := by
    cases isC1 <;> simp only [kcFlushBase, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat] <;> omega
  have hltT : (kcFlushBase isC1 + BitVec.ofNat 32 off).toNat < kcTextBytes isC1 := by
    rw [hnat]; cases isC1 <;> simp only [kcFlushBase, kcTextBytes, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat] <;> omega
  refine bioDecode_at_kcPc him hltT (by rw [hnat]; omega) ?_ ?_
  · rw [hnat, hdiv, hmod4, kcTextWords_getD_flush (by omega)]; exact h16
  · dsimp only; rw [hnat, hdiv, hmod4, kcTextWords_getD_flush (by omega)]; exact hdec

theorem keccakLeakSafe_cons_fl {isC1 : Bool} {off sz : Nat} {tl : LeakTrace 32}
    (h : checkKcPureOff isC1 ((kcFlushBase isC1).toNat + off) = true)
    (htl : KeccakLeakSafe isC1 tl) :
    KeccakLeakSafe isC1 (.fetch (kcFlushBase isC1 + BitVec.ofNat 32 off) sz :: tl) := by
  have hadd : kcFlushBase isC1 + BitVec.ofNat 32 off =
      BitVec.ofNat 32 ((kcFlushBase isC1).toNat + off) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    cases isC1 <;> simp only [kcFlushBase, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] <;>
      omega
  rw [hadd]
  exact keccakLeakSafe_cons_off h htl

/-! ## 2. FIFO-Empty Event Wait (`.Lwait_fifo_empty`: `kcWaitEmptyPc` → `0x000c`) -/

/-- Execute `.Lwait_fifo_empty` (`kcWaitEmptyPc isC1` → `0x000c#32`): 2 nops, sets
`eventMask := kcEvMask isC1`, waits on `t5` (`keccakStream_evWait`), and jumps back to
`.Lcmd_loop` (`0x000c#32`). -/
theorem keccak_waitEmpty_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} (hlen : stk.length = 244)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcWaitEmptyPc isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x000c#32 ∧
      core₁.regs.get .sp = kStkBase ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  -- Phase 1: `+0x2c..+0x38` (`nop; nop; lui a4, mask; addi x27, a4, 0` → `+0x3c`)
  let evPc : BitVec 32 := kcFlushBase isC1 + 0x3c#32
  obtain ⟨c1, sh1, rf1, stk1, pcs1, hSet, hnt1, hnp1, hpc1, hregs1, _, hevm1, him1, hstk1, _,
      ⟨hsp1, hmask1, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := evPc)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧ rf'.get .x27 = kcEvMask isC1 ∧ stk' = stk)
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hf18 : fetchAtOff (kcFlushImg isC1) 0x2c = some (4, ⟨.ADDI .x0 .x0 (.int64 0)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 18 (by decide)
          · exact fetchAtOff_c1Flush 18 (by decide)
        have hf19 : fetchAtOff (kcFlushImg isC1) 0x30 = some (4, ⟨.ADDI .x0 .x0 (.int64 0)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 19 (by decide)
          · exact fetchAtOff_c1Flush 19 (by decide)
        have hf20 : fetchAtOff (kcFlushImg isC1) 0x34 =
            some (4, ⟨.LUI .a4 (.int64 (if isC1 then 16384 else 4096))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 20 (by decide)
          · exact fetchAtOff_c1Flush 20 (by decide)
        have hf21 : fetchAtOff (kcFlushImg isC1) 0x38 = some (4, ⟨.ADDI .x27 .a4 (.int64 0)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 21 (by decide)
          · exact fetchAtOff_c1Flush 21 (by decide)
        let r1 := rf0.set .a4 (kcEvMask isC1)
        let r2 := r1.set .x27 (kcEvMask isC1)
        have hE : evalAluBlock (kcFlushImg isC1) (kcFlushBase isC1) 4 0x2c rf0 =
            some (0x3c, r2,
              [.fetch (kcFlushBase isC1 + 0x2c#32) 4, .fetch (kcFlushBase isC1 + 0x30#32) 4,
               .fetch (kcFlushBase isC1 + 0x34#32) 4, .fetch (kcFlushBase isC1 + 0x38#32) 4]) := by
          have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
          have hmaskEq : (if isC1 then (16384 : Int64) else 4096).toBitVec.setWidth 32 <<< 12 =
              kcEvMask isC1 := by cases isC1 <;> decide
          have ha41 : r1.get .a4 = kcEvMask isC1 := RegFile.get_set_same rf0 (by decide) _
          simp only [evalAluBlock, kcFlushImg_size, show (0x2c : Nat) < 84 by decide,
            show (0x2c + 4 : Nat) < 84 by decide, show (0x2c + 4 + 4 : Nat) < 84 by decide,
            show (0x2c + 4 + 4 + 4 : Nat) < 84 by decide, ↓reduceIte, hf18, hf19, hf20, hf21,
            stepFlatOp, ConstExpr.interp!, hi0, hmaskEq, RegFile.get_x0,
            BitVec.add_zero, RegFile.set_x0, show rf0.set .a4 (kcEvMask isC1) = r1 from rfl,
            ha41, List.cons_append, List.nil_append, r2]
        refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
        rw [show kcWaitEmptyPc isC1 =
          kcFlushBase isC1 + BitVec.ofNat 32 0x2c by cases isC1 <;> decide]
        refine evalAluBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) hE ?_
        refine .done _ ⟨r2, stk, dm, _, rfl, rfl, ?_, hlen,
          ⟨(RegFile.get_set_of_ne r1 (by decide) _).trans
             ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0),
           RegFile.get_set_same r1 (by decide) _, rfl⟩, hdm⟩
        exact keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_fl (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1))
  -- Phase 2: `+0x3c` (`c.mv a4, t5` via `keccakStream_evWait` → `+0x3e`)
  have hdecEv : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) sh1 (evPc &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) sh1 (evPc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a4 .x0 .x30 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0x3c) him1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0x3c) him1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
  obtain ⟨dEv, hdEv, hwfEv, hszEv, hopEv⟩ := hdecEv
  have ⟨hEv, hntE, hnpE, hpcE⟩ :=
    keccakStream_evWait hnt1 hnp1 hpc1 (hevm1.trans hmask1) (by rw [hfev1]; exact hcfg)
      (by rw [hfif1]; exact hempty) hdEv hwfEv hopEv
  let cE : BioCoreState := { c1 with
    pc := ((evPc &&& ~~~1#32) + BitVec.ofNat 32 dEv.size) &&& ~~~1#32,
    regs := c1.regs.set .a4 sh1.aggregatedEvents }
  have hpcE' : cE.pc = kcFlushBase isC1 + 0x3e#32 := by
    rw [hpcE, hszEv]; cases isC1 <;> decide
  have hspE : cE.regs.get .sp = kStkBase := by
    simpa [cE, BioRegs.get, BioRegs.set] using (hregs1 .sp (by decide)).trans hsp1
  -- Phase 3: `+0x3e` (`c.j 0x000c`)
  obtain ⟨c2, sh2, rf2, stk2, pcs2, hJmp, hnt2, hnp2, hpc2, hregs2, _, _, him2, hstk2, _,
      ⟨hsp2, hst2⟩, hfif2, hev2, hfev2⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := 0x000c#32)
      (Post := fun rf' stk' => rf'.get .sp = kStkBase ∧ stk' = stk)
      hlen (by cases isC1 <;> decide) hntE hnpE hpcE' him1 (by rw [hstk1, hst1]) (fun dm R hdm => by
        have hf23 : fetchAtOff (kcFlushImg isC1) 0x3e =
            some (2, ⟨.JAL .x0 (.int64 (if isC1 then (-790) else (-930)))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 23 (by decide)
          · exact fetchAtOff_c1Flush 23 (by decide)
        refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
        refine stepReloc_jal (by cases isC1 <;> decide) (kcFlushImg_fit isC1)
          (by rw [kcFlushImg_size]; decide) hf23 (by cases isC1 <;> decide) ?_
        rw [RegFile.set_x0, show (kcFlushBase isC1 + BitVec.ofNat 32 0x3e +
            (if isC1 then (-790 : Int64) else (-930)).toBitVec.setWidth 32 : BitVec 32) = 0x000c#32
            by cases isC1 <;> decide]
        refine .done _ ⟨cE.toScratchRegFile, stk, dm, _, rfl, rfl, ?_, hlen,
          ⟨(cE.toScratchRegFile_get_lt16 (by decide)).trans hspE, rfl⟩, hdm⟩
        exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
          (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
  have htr := (hSet.trans hEv).trans hJmp
  simp only [List.append_nil, List.nil_append] at htr
  exact ⟨c2, sh2, _, _, htr, hnt2, hnp2, hpc2, (hregs2 .sp (by decide)).trans hsp2,
    by rw [hfif2, hfif1]; exact hempty, him2, by rw [hstk2, hst2],
    hfif2.trans hfif1, hev2.trans hev1, hfev2.trans hfev1⟩

/-! ## 3. Output Flush & Cycle Update (`.Lfinish_flush`: `kcFlushBase` → `0x000c`) -/

private theorem keccak_flushWords_loop {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {k outWords : Nat}
    (hlen : stk.length = 244) (hpos : k < outWords) (hfit : outWords ≤ 128)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcFlushBase isC1 + 0x20#32)
    (hsp : core₀.regs.get .sp = kStkBase)
    (ha4 : core₀.regs.get .a4 = kStkBase + BitVec.ofNat 32 (4 * (115 + k)))
    (ha2 : core₀.regs.get .a2 = kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)))
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let remOut := (stk.drop (115 + k)).take (outWords - k)
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] remOut ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcWaitEmptyPc isC1 ∧
      core₁.regs.get .sp = kStkBase ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  have hgo : ∀ rem : Nat, 1 ≤ rem → rem ≤ outWords →
      ∀ (c : BioCoreState) (sh : BioSharedState),
        c.trapped = false → c.pendingWb = none → c.pc = kcFlushBase isC1 + 0x20#32 →
        c.regs.get .sp = kStkBase →
        c.regs.get .a4 = kStkBase + BitVec.ofNat 32 (4 * (115 + (outWords - rem))) →
        c.regs.get .a2 = kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)) →
        KeccakImemLoaded isC1 sh.imems →
        (sh.fifos.get (kcFifo isC1)).entries = [] →
        readBioWords (kcCid isC1) sh kStkBase 244 = stk →
        ∃ c₁ sh₁ ops pcs,
          KeccakStreamExec isC1 c sh c₁ sh₁ [] ((stk.drop (115 + (outWords - rem))).take rem)
            ops pcs ∧
          c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = kcWaitEmptyPc isC1 ∧
          c₁.regs.get .sp = kStkBase ∧ (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
          KeccakImemLoaded isC1 sh₁.imems ∧
          readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
          sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hle c sh hntC hnpC hpcC hspC ha4C ha2C himC hempC hstkC
      let idx := outWords - (r + 1)
      let w := stk[115 + idx]'(by rw [hlen]; dsimp only [idx]; omega)
      -- Step 1: `+0x20` (`lw a5, 0(a4)` → `+0x24`)
      obtain ⟨cL, shL, rfL, stkL, pcsL, hLw, hntL, hnpL, hpcL, hregsL, _, _, himL, hstkL, _,
          ⟨hspL, ha4L, ha2L, ha5L, hstL⟩, hfifL, hevL, hfevL⟩ :=
        keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcFlushBase isC1 + 0x24#32)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧
            rf'.get .a4 = kStkBase + BitVec.ofNat 32 (4 * (115 + idx)) ∧
            rf'.get .a2 = kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)) ∧
            rf'.get .a5 = w ∧ stk' = stk)
          hlen (by cases isC1 <;> decide) hntC hnpC hpcC himC hstkC (fun dm R hdm => by
            have hf14 : fetchAtOff (kcFlushImg isC1) 0x20 = some (4, ⟨.LW .a5 ⟨.a4, .int64 0⟩⟩) :=
              by
              cases isC1
              · exact fetchAtOff_c0Flush 14 (by decide)
              · exact fetchAtOff_c1Flush 14 (by decide)
            let rf0 := c.toScratchRegFile
            have ha40 : rf0.get .a4 = kStkBase + BitVec.ofNat 32 (4 * (115 + idx)) :=
              (c.toScratchRegFile_get_lt16 (by decide)).trans ha4C
            have hE : evalAutoBlock (kcFlushImg isC1) (kcFlushBase isC1) kStkBase (kcRoBase isC1)
                (fun _ _ => .stk (115 + idx)) 1 0 0x20 rf0 stk sharedRodataWords =
                some (0x24, rf0.set .a5 w, stk,
                  [.fetch (kcFlushBase isC1 + 0x20#32) 4,
                   .load (kStkBase + BitVec.ofNat 32 (4 * (115 + idx))) .W32]) := by
              have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
              simp only [evalAutoBlock, kcFlushImg_size, show (0x20 : Nat) < 84 by decide,
                show 115 + idx < 244 by dsimp [idx]; omega, hf14, stepFlatOp, MemExpr.eval,
                ConstExpr.interp!, hi0, ha40, BitVec.add_zero, beq_self_eq_true, hlen,
                ↓reduceIte, ↓reduceDIte, List.append_nil, w]
            refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
            refine evalAutoBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) (by decide)
              (by rw [hlen]; decide) (by cases isC1 <;> decide)
              (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide) hdm hE fun dm1 hdm1 =>
              .done _ ⟨rf0.set .a5 w, stk, dm1, _, rfl, rfl,
                keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1),
                hlen,
                ⟨(RegFile.get_set_of_ne rf0 (by decide) _).trans
                   ((c.toScratchRegFile_get_lt16 (by decide)).trans hspC),
                 (RegFile.get_set_of_ne rf0 (by decide) _).trans ha40,
                 (RegFile.get_set_of_ne rf0 (by decide) _).trans
                   ((c.toScratchRegFile_get_lt16 (by decide)).trans ha2C),
                 RegFile.get_set_same rf0 (by decide) _, rfl⟩, hdm1⟩)
      -- Step 2: `+0x24` (`c.mv fifo, a5` via `keccakStream_push_hostDrain` → `+0x26`)
      have hdecP : ∃ d,
          bioDecode (bioFetchHalf (kcCid isC1) shL ((kcFlushBase isC1 + 0x24#32) &&& ~~~1#32))
            (bioFetchWord32 (kcCid isC1) shL ((kcFlushBase isC1 + 0x24#32) &&& ~~~1#32)) = some d ∧
          bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD (kcFifoReg isC1) .x0 .a5 :=
            by
        cases isC1
        · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0x24) himL (by decide) (by decide)
            (by decide) rfl, by decide, by decide, by decide⟩
        · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0x24) himL (by decide) (by decide)
            (by decide) rfl, by decide, by decide, by decide⟩
      obtain ⟨dP, hdP, hwfP, hszP, hopP⟩ := hdecP
      have ⟨hPush, hntP, hnpP, hpcP, hregsP, hempP, himP, hstkP, hevP, hfevP⟩ :=
        keccakStream_push_hostDrain hntL hnpL hpcL himL (by rw [hfifL]; exact hempC) hdP hwfP hopP
          (by decide)
      have ha5Eq : cL.regs.get .a5 = w := (hregsL .a5 (by decide)).trans ha5L
      let cP : BioCoreState :=
        { cL with pc := (((kcFlushBase isC1 + 0x24#32) &&& ~~~1#32) + BitVec.ofNat 32 dP.size) &&&
            ~~~1#32 }
      let fP := shL.fifos.set (kcFifo isC1)
        (((shL.fifos.get (kcFifo isC1)).push (cL.regs.get .a5)).pop.2)
      let shP : BioSharedState := { shL with fifos := fP }
      have hpcP' : cP.pc = kcFlushBase isC1 + 0x26#32 := by
        rw [hpcP, hszP]; cases isC1 <;> decide
      -- Step 3: `+0x26..+0x28` (`addi a4, 4; bne a4, a2, -8`)
      let nextPc : BitVec 32 := if r = 0 then kcWaitEmptyPc isC1 else kcFlushBase isC1 + 0x20#32
      obtain ⟨cN, shN, rfN, stkN, pcsN, hN, hntN, hnpN, hpcN, hregsN, _, _, himN, hstkN, _,
          ⟨hspN, ha4N, ha2N, hstN⟩, hfifN, hevN, hfevN⟩ :=
        keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := nextPc)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧
            rf'.get .a4 = kStkBase + BitVec.ofNat 32 (4 * (115 + (outWords - r))) ∧
            rf'.get .a2 = kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)) ∧ stk' = stk)
          hlen (by cases isC1 <;> decide) hntP hnpP hpcP' himP
          ((hstkP 244).trans (by rw [hstkL, hstL])) (fun dm R hdm => by
            have hf16 : fetchAtOff (kcFlushImg isC1) 0x26 = some (2, ⟨.ADDI .a4 .a4 (.int64 4)⟩) :=
              by
              cases isC1
              · exact fetchAtOff_c0Flush 16 (by decide)
              · exact fetchAtOff_c1Flush 16 (by decide)
            have hf17 : fetchAtOff (kcFlushImg isC1) 0x28 = some (4,
              ⟨.BNE .a4 .a2 (.int64 (-8))⟩) := by
              cases isC1
              · exact fetchAtOff_c0Flush 17 (by decide)
              · exact fetchAtOff_c1Flush 17 (by decide)
            let rfP := cP.toScratchRegFile
            have ha4P : rfP.get .a4 = kStkBase + BitVec.ofNat 32 (4 * (115 + idx)) :=
              (cP.toScratchRegFile_get_lt16 (by decide)).trans
                (by rw [hregsP]; exact (hregsL .a4 (by decide)).trans ha4L)
            have ha2P : rfP.get .a2 = kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)) :=
              (cP.toScratchRegFile_get_lt16 (by decide)).trans
                (by rw [hregsP]; exact (hregsL .a2 (by decide)).trans ha2L)
            have hspP : rfP.get .sp = kStkBase :=
              (cP.toScratchRegFile_get_lt16 (by decide)).trans
                (by rw [hregsP]; exact (hregsL .sp (by decide)).trans hspL)
            let rf1 := rfP.set .a4 (kStkBase + BitVec.ofNat 32 (4 * (115 + (outWords - r))))
            have hE : evalAluBlock (kcFlushImg isC1) (kcFlushBase isC1) 1 0x26 rfP =
                some (0x28, rf1, [.fetch (kcFlushBase isC1 + 0x26#32) 2]) := by
              have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
              have hadd : kStkBase + BitVec.ofNat 32 (4 * (115 + idx)) + 4#32 =
                  kStkBase + BitVec.ofNat 32 (4 * (115 + (outWords - r))) := by
                dsimp only [idx]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              simp only [evalAluBlock, kcFlushImg_size, show (0x26 : Nat) < 84 by decide,
                ↓reduceIte, hf16, stepFlatOp, ConstExpr.interp!, hi4, ha4P, hadd,
                List.cons_append, List.nil_append, rf1]
            refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
            refine evalAluBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) hE ?_
            refine stepReloc_bne (by cases isC1 <;> decide) (kcFlushImg_fit isC1)
              (by rw [kcFlushImg_size]; decide) hf17 (fun _ => by cases isC1 <;> decide) ?_
            dsimp only
            have hne : (rf1.get .a4 != rf1.get .a2) = !(r == 0) := by
              rw [RegFile.get_set_same rfP (by decide),
                (RegFile.get_set_of_ne rfP (by decide) _).trans ha2P]
              cases r with
              | zero => simp
              | succ r' =>
                rw [show (r' + 1 == 0) = false from rfl, Bool.not_false, bne_iff_ne]
                intro h; have hn := congrArg BitVec.toNat h
                simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
            have hpcOut : (if (!(r == 0)) = true then
                kcFlushBase isC1 + BitVec.ofNat 32 0x28 + (-8 : Int64).toBitVec.setWidth 32
                else kcFlushBase isC1 + BitVec.ofNat 32 0x28 + 4#32) = nextPc := by
              dsimp only [nextPc]; cases r <;> simp <;> cases isC1 <;> decide
            rw [hne, hpcOut]
            refine .done _ ⟨rf1, stk, dm, _, rfl, rfl, ?_, hlen,
              ⟨(RegFile.get_set_of_ne rfP (by decide) _).trans hspP,
               RegFile.get_set_same rfP (by decide) _,
               (RegFile.get_set_of_ne rfP (by decide) _).trans ha2P, rfl⟩, hdm⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil isC1)
              (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
      have htake : (stk.drop (115 + idx)).take (r + 1) =
          w :: (stk.drop (115 + (outWords - r))).take r := by
        have hlt1 : 115 + idx < stk.length := by rw [hlen]; dsimp only [idx]; omega
        rw [List.drop_eq_getElem_cons hlt1, List.take_succ_cons,
          show 115 + idx + 1 = 115 + (outWords - r) by dsimp only [idx]; omega]
      cases r with
      | zero =>
        have htr := (hLw.trans hPush).trans hN
        simp only [List.append_nil, List.nil_append, ha5Eq] at htr
        rw [htake, List.take_zero]
        exact ⟨cN, shN, _, _, htr, hntN, hnpN, by simpa [nextPc] using hpcN,
          (hregsN .sp (by decide)).trans hspN, by rw [hfifN]; exact hempP, himN,
          by rw [hstkN, hstN], hevN.trans (hevP.trans hevL), hfevN.trans (hfevP.trans hfevL)⟩
      | succ r' =>
        obtain ⟨cF, shF, opsF, pcsF, hRest, hntF, hnpF, hpcF, hspF, hempF, himF, hstkF,
            hevF, hfevF⟩ :=
          ih (by omega) (by omega) cN shN hntN hnpN (by simpa [nextPc] using hpcN)
            ((hregsN .sp (by decide)).trans hspN) ((hregsN .a4 (by decide)).trans ha4N)
            ((hregsN .a2 (by decide)).trans ha2N) himN (by rw [hfifN]; exact hempP)
            (by rw [hstkN, hstN])
        have htr := ((hLw.trans hPush).trans hN).trans hRest
        simp only [List.append_nil, List.nil_append, List.cons_append, ha5Eq] at htr
        rw [htake]
        exact ⟨cF, shF, _, _, htr, hntF, hnpF, hpcF, hspF, hempF, himF, hstkF,
          hevF.trans (hevN.trans (hevP.trans hevL)),
          hfevF.trans (hfevN.trans (hfevP.trans hfevL))⟩
  have hsub : outWords - (outWords - k) = k := by omega
  simpa only [hsub] using
    hgo (outWords - k) (by omega) (by omega) core₀ sh₀ hnt hnp hpc hsp
      (by rw [hsub]; exact ha4) ha2 him₀ hempty hstk

/-- Execute `.Lfinish_flush` (`kcFlushBase isC1` → `0x000c#32`): reads `clkEnd`, updates
`last_cyc` (`stk[6]`) and `total_cyc` (`stk[7]`), flushes `outWords` from `OUT_BUF` to
`kcFifo isC1`, waits FIFO-empty, and returns to `.Lcmd_loop`. -/
theorem keccak_finishFlush_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {outWords : Nat} (clkEnd : BitVec 30)
    (hlen : stk.length = 244) (hfit : outWords ≤ 128)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcFlushBase isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (hstk4 : stk[4]'(by rw [hlen]; omega) = BitVec.ofNat 32 outWords)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let delta : BitVec 32 := (((kcCidBits isC1 ++
      clkEnd) - stk[0]'(by rw [hlen]; decide)) <<< 2) >>> 2
    let stk' := (stk.set 6 delta).set 7 (stk[7]'(by rw [hlen]; decide) + delta)
    let outSlice := (stk.drop 115).take outWords
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] outSlice ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x000c#32 ∧
      core₁.regs.get .sp = kStkBase ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro delta stk' outSlice
  -- Step 1: `+0x00` (`c.mv a0, t6` via `keccakStream_clkRead clkEnd` → `+0x02`)
  have hdecClk : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) sh₀ (kcFlushBase isC1 &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) sh₀ (kcFlushBase isC1 &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a0 .x0 .x31 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0) him₀ (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0) him₀ (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
  obtain ⟨dC, hdC, hwfC, hszC, hopC⟩ := hdecClk
  have ⟨hClk, hntC, hnpC, hpcC⟩ :=
    keccakStream_clkRead clkEnd hnt hnp hpc hdC hwfC hopC (by decide) (by decide)
  let clkVal := kcCidBits isC1 ++ clkEnd
  let cC : BioCoreState := { core₀ with
    pc := ((kcFlushBase isC1 &&& ~~~1#32) + BitVec.ofNat 32 dC.size) &&& ~~~1#32,
    regs := core₀.regs.set .a0 clkVal }
  have hpcC' : cC.pc = kcFlushBase isC1 + 2#32 := by rw [hpcC, hszC]; cases isC1 <;> decide
  have hspC : cC.regs.get .sp = kStkBase := by simpa [cC, BioRegs.get, BioRegs.set] using hsp
  have ha0C : cC.regs.get .a0 = clkVal := by simp [cC, BioRegs.get, BioRegs.set]
  -- Step 2: `+0x02..+0x14`: update `stk[6], stk[7]`, load `outWords`, branch on `outWords == 0`
  let rfC := cC.toScratchRegFile
  have hspCr : rfC.get .sp = kStkBase := (cC.toScratchRegFile_get_lt16 (by decide)).trans hspC
  have ha0Cr : rfC.get .a0 = clkVal := (cC.toScratchRegFile_get_lt16 (by decide)).trans ha0C
  have hlen' : stk'.length = 244 := by simp [stk', hlen]
  have hf1 : fetchAtOff (kcFlushImg isC1) 0x02 = some (2, ⟨.LW .a1 ⟨.sp, .int64 0⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 1 (by decide)
    · exact fetchAtOff_c1Flush 1 (by decide)
  have hf2 : fetchAtOff (kcFlushImg isC1) 0x04 = some (2, ⟨.SUB .a0 .a0 .a1⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 2 (by decide)
    · exact fetchAtOff_c1Flush 2 (by decide)
  have hf3 : fetchAtOff (kcFlushImg isC1) 0x06 = some (2, ⟨.SLLI .a0 .a0 2⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 3 (by decide)
    · exact fetchAtOff_c1Flush 3 (by decide)
  have hf4 : fetchAtOff (kcFlushImg isC1) 0x08 = some (2, ⟨.SRLI .a0 .a0 2⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 4 (by decide)
    · exact fetchAtOff_c1Flush 4 (by decide)
  have hf5 : fetchAtOff (kcFlushImg isC1) 0x0a = some (2, ⟨.SW .a0 ⟨.sp, .int64 24⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 5 (by decide)
    · exact fetchAtOff_c1Flush 5 (by decide)
  have hf6 : fetchAtOff (kcFlushImg isC1) 0x0c = some (2, ⟨.LW .a1 ⟨.sp, .int64 28⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 6 (by decide)
    · exact fetchAtOff_c1Flush 6 (by decide)
  have hf7 : fetchAtOff (kcFlushImg isC1) 0x0e = some (2, ⟨.ADD .a1 .a1 .a0⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 7 (by decide)
    · exact fetchAtOff_c1Flush 7 (by decide)
  have hf8 : fetchAtOff (kcFlushImg isC1) 0x10 = some (2, ⟨.SW .a1 ⟨.sp, .int64 28⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 8 (by decide)
    · exact fetchAtOff_c1Flush 8 (by decide)
  have hf9 : fetchAtOff (kcFlushImg isC1) 0x12 = some (2, ⟨.LW .a1 ⟨.sp, .int64 16⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 9 (by decide)
    · exact fetchAtOff_c1Flush 9 (by decide)
  have hf10 : fetchAtOff (kcFlushImg isC1) 0x14 =
      some (4, ⟨.BEQ .a1 .x0 (.int64 (if isC1 then (-748) else (-888)))⟩) := by
    cases isC1
    · exact fetchAtOff_c0Flush 10 (by decide)
    · exact fetchAtOff_c1Flush 10 (by decide)
  let w0 := stk[0]'(by rw [hlen]; decide)
  let w7 := stk[7]'(by rw [hlen]; decide)
  let r1 := rfC.set .a1 w0
  let r2 := r1.set .a0 (clkVal - w0)
  let r3 := r2.set .a0 ((clkVal - w0) <<< 2)
  let r4 := r3.set .a0 delta
  let r5 := r4.set .a1 w7
  let r6 := r5.set .a1 (w7 + delta)
  let r7 := r6.set .a1 (BitVec.ofNat 32 outWords)
  let trCyc : LeakTrace 32 :=
    [.fetch (kcFlushBase isC1 + 0x02#32) 2, .load kStkBase .W32,
     .fetch (kcFlushBase isC1 + 0x04#32) 2, .fetch (kcFlushBase isC1 + 0x06#32) 2,
     .fetch (kcFlushBase isC1 + 0x08#32) 2, .fetch (kcFlushBase isC1 + 0x0a#32) 2,
     .store (kStkBase + 24#32) .W32, .fetch (kcFlushBase isC1 + 0x0c#32) 2,
     .load (kStkBase + 28#32) .W32, .fetch (kcFlushBase isC1 + 0x0e#32) 2,
     .fetch (kcFlushBase isC1 + 0x10#32) 2, .store (kStkBase + 28#32) .W32,
     .fetch (kcFlushBase isC1 + 0x12#32) 2, .load (kStkBase + 16#32) .W32]
  have hECyc : evalAutoBlock (kcFlushImg isC1) (kcFlushBase isC1) kStkBase (kcRoBase isC1)
      (fun i _ => match i with
        | 0 => .stk 0 | 4 => .stk 6 | 5 => .stk 7 | 7 => .stk 7 | 8 => .stk 4 | _ => .none)
      9 0 0x02 rfC stk sharedRodataWords = some (0x14, r7, stk', trCyc) := by
    have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
    have hi28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
    have hi16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
    have ha0 : (kStkBase == kStkBase + BitVec.ofNat 32 (4 * 0)) = true := by decide
    have ha24 : (kStkBase + 24#32 == kStkBase + BitVec.ofNat 32 (4 * 6)) = true := by decide
    have ha28 : (kStkBase + 28#32 == kStkBase + BitVec.ofNat 32 (4 * 7)) = true := by decide
    have ha16 : (kStkBase + 16#32 == kStkBase + BitVec.ofNat 32 (4 * 4)) = true := by decide
    have ha01 : r1.get .a0 = clkVal := (RegFile.get_set_of_ne rfC (by decide) _).trans ha0Cr
    have ha11 : r1.get .a1 = w0 := RegFile.get_set_same rfC (by decide) _
    have ha02 : r2.get .a0 = clkVal - w0 := RegFile.get_set_same r1 (by decide) _
    have ha03 : r3.get .a0 = (clkVal - w0) <<< 2 := RegFile.get_set_same r2 (by decide) _
    have ha04 : r4.get .a0 = delta := RegFile.get_set_same r3 (by decide) _
    have hsp4 : r4.get .sp = kStkBase := by
      dsimp only [r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hspCr
    have ha15 : r5.get .a1 = w7 := RegFile.get_set_same r4 (by decide) _
    have ha05 : r5.get .a0 = delta := (RegFile.get_set_of_ne r4 (by decide) _).trans ha04
    have hsp6 : r6.get .sp = kStkBase :=
      (RegFile.get_set_of_ne r5 (by decide) _).trans ((RegFile.get_set_of_ne r4 (by decide) _).trans
        hsp4)
    have ha16' : r6.get .a1 = w7 + delta := RegFile.get_set_same r5 (by decide) _
    have h7s6 : (stk.set 6 delta)[7]'(by simp [hlen]) = w7 := by
      rw [List.getElem_set_ne (by decide)]
    have h4s' : stk'[4]'(by rw [hlen']; decide) = BitVec.ofNat 32 outWords := by
      dsimp only [stk']; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide)]
      exact hstk4
    simp only [evalAutoBlock, kcFlushImg_size, show (0x02 : Nat) < 84 by decide,
      show (0x02 + 2 : Nat) < 84 by decide, show (0x02 + 2 + 2 : Nat) < 84 by decide,
      show (0x02 + 2 + 2 + 2 : Nat) < 84 by decide,
      show (0x02 + 2 + 2 + 2 + 2 : Nat) < 84 by decide,
      show (0x02 + 2 + 2 + 2 + 2 + 2 : Nat) < 84 by decide,
      show (0x02 + 2 + 2 + 2 + 2 + 2 + 2 : Nat) < 84 by decide,
      show (0x02 + 2 + 2 + 2 + 2 + 2 + 2 + 2 : Nat) < 84 by decide,
      show (0x02 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 : Nat) < 84 by decide,
      show (0 : Nat) < 244 by decide, show (4 : Nat) < 244 by decide,
      show (6 : Nat) < 244 by decide, show (7 : Nat) < 244 by decide,
      show (2 : Nat) < 32 by decide, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, stepFlatOp,
      MemExpr.eval, ConstExpr.interp!, hi0, hi24, hi28, hi16, hspCr, ha0, ha24, ha28, ha16, hlen,
      List.length_set, show rfC.set .a1 w0 = r1 from rfl, ha01, ha11,
      show r1.set .a0 (clkVal - w0) = r2 from rfl, ha02,
      show r2.set .a0 ((clkVal - w0) <<< 2) = r3 from rfl, ha03,
      show r3.set .a0 delta = r4 from rfl, hsp4, ha04, h7s6,
      show r4.set .a1 w7 = r5 from rfl, ha15, ha05,
      show r5.set .a1 (w7 + delta) = r6 from rfl, hsp6, ha16', h4s',
      BitVec.add_zero, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, r7, stk', trCyc,
      w0, w7, delta, clkVal]
  have hsfCyc : KeccakLeakSafe isC1 trCyc :=
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_other (by simp) (by simp) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_store (by decide) (by decide) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_other (by simp) (by simp) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_store (by decide) (by decide) <|
    keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)
  have hsp7 : r7.get .sp = kStkBase := by
    dsimp only [r7, r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hspCr
  have ha17 : r7.get .a1 = BitVec.ofNat 32 outWords := RegFile.get_set_same r6 (by decide) _
  by_cases hzero : outWords = 0
  · obtain ⟨c1, sh1, rf1, stk1, pcs1, hDone, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
        ⟨hsp1, hst1⟩, hfif1, hev1, hfev1⟩ :=
      keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := 0x000c#32)
        (Post := fun rf' stkOut => rf'.get .sp = kStkBase ∧ stkOut = stk')
        hlen (by cases isC1 <;> decide) hntC hnpC hpcC' him₀ hstk (fun dm R hdm => by
          refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
          refine evalAutoBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) (by decide)
            (by rw [hlen]; decide) (by cases isC1 <;> decide)
            (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide) hdm hECyc fun dm1 hdm1 => ?_
          refine stepReloc_beq (by cases isC1 <;> decide) (kcFlushImg_fit isC1)
            (by rw [kcFlushImg_size]; decide) hf10 (fun _ => by cases isC1 <;> decide) ?_
          dsimp only
          have hbeq : (r7.get .a1 == r7.get .x0) = true := by
            rw [ha17, RegFile.get_x0, hzero]; rfl
          rw [hbeq]; simp only [↓reduceIte]
          rw [show (kcFlushBase isC1 + BitVec.ofNat 32 0x14 +
              (if isC1 then (-748 : Int64) else (-888)).toBitVec.setWidth 32 : BitVec 32) =
              0x000c#32 by cases isC1 <;> decide]
          refine .done _ ⟨r7, stk', dm1, _, rfl, rfl, ?_, hlen', ⟨hsp7, rfl⟩, hdm1⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil isC1) hsfCyc)
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
    have htr := hClk.trans hDone
    simp only [List.append_nil] at htr
    have houtNil : outSlice = [] := by simp [outSlice, hzero]
    rw [houtNil]
    exact ⟨c1, sh1, _, _, htr, hnt1, hnp1, hpc1, (hregs1 .sp (by decide)).trans hsp1,
      by rw [hfif1]; exact hempty, him1, by rw [hstk1, hst1], hev1, hfev1⟩
  · -- `outWords > 0`: setup `a4 = kStkBase + 460`, `a2 = kStkBase + 4*(115 + outWords)` → loop
    obtain ⟨c1, sh1, rf1, stk1, pcs1, hPrep, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
        ⟨hsp1, ha41, ha21, hst1⟩, hfif1, hev1, hfev1⟩ :=
      keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcFlushBase isC1 + 0x20#32)
        (Post := fun rf' stkOut =>
          rf'.get .sp = kStkBase ∧ rf'.get .a4 = kStkBase + 460#32 ∧
          rf'.get .a2 = kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)) ∧ stkOut = stk')
        hlen (by cases isC1 <;> decide) hntC hnpC hpcC' him₀ hstk (fun dm R hdm => by
          refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
          refine evalAutoBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) (by decide)
            (by rw [hlen]; decide) (by cases isC1 <;> decide)
            (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide) hdm hECyc fun dm1 hdm1 => ?_
          refine stepReloc_beq (by cases isC1 <;> decide) (kcFlushImg_fit isC1)
            (by rw [kcFlushImg_size]; decide) hf10 (fun _ => by cases isC1 <;> decide) ?_
          dsimp only
          have hbeqF : (r7.get .a1 == r7.get .x0) = false := by
            rw [ha17, RegFile.get_x0, beq_eq_false_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at hn; omega
          rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (kcFlushBase isC1 + BitVec.ofNat 32 0x14 + 4#32 : BitVec 32) =
              kcFlushBase isC1 + BitVec.ofNat 32 0x18 by cases isC1 <;> decide]
          have hf11 : fetchAtOff (kcFlushImg isC1) 0x18 = some (2, ⟨.SLLI .a1 .a1 2⟩) := by
            cases isC1
            · exact fetchAtOff_c0Flush 11 (by decide)
            · exact fetchAtOff_c1Flush 11 (by decide)
          have hf12 : fetchAtOff (kcFlushImg isC1) 0x1a = some (2, ⟨.ADDI .a4 .sp (.int64 460)⟩) :=
            by
            cases isC1
            · exact fetchAtOff_c0Flush 12 (by decide)
            · exact fetchAtOff_c1Flush 12 (by decide)
          have hf13 : fetchAtOff (kcFlushImg isC1) 0x1c = some (4, ⟨.ADD .a2 .a4 .a1⟩) := by
            cases isC1
            · exact fetchAtOff_c0Flush 13 (by decide)
            · exact fetchAtOff_c1Flush 13 (by decide)
          let r8 := r7.set .a1 (BitVec.ofNat 32 (4 * outWords))
          let r9 := r8.set .a4 (kStkBase + 460#32)
          let r10 := r9.set .a2 (kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)))
          have hE3 : evalAluBlock (kcFlushImg isC1) (kcFlushBase isC1) 3 0x18 r7 =
              some (0x20, r10,
                [.fetch (kcFlushBase isC1 + 0x18#32) 2, .fetch (kcFlushBase isC1 + 0x1a#32) 2,
                 .fetch (kcFlushBase isC1 + 0x1c#32) 4]) := by
            have hi460 : (460 : Int64).toBitVec.setWidth 32 = 460#32 := by decide
            have hsh : BitVec.ofNat 32 outWords <<< 2 = BitVec.ofNat 32 (4 * outWords) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
              omega
            have hsp8 : r8.get .sp = kStkBase := (RegFile.get_set_of_ne r7 (by decide) _).trans hsp7
            have ha49 : r9.get .a4 = kStkBase + 460#32 := RegFile.get_set_same r8 (by decide) _
            have ha19 : r9.get .a1 = BitVec.ofNat 32 (4 * outWords) :=
              (RegFile.get_set_of_ne r8 (by decide) _).trans (RegFile.get_set_same r7 (by decide) _)
            have hadd : kStkBase + 460#32 + BitVec.ofNat 32 (4 * outWords) =
                kStkBase + BitVec.ofNat 32 (4 * (115 + outWords)) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            simp only [evalAluBlock, kcFlushImg_size, show (0x18 : Nat) < 84 by decide,
              show (0x18 + 2 : Nat) < 84 by decide, show (0x18 + 2 + 2 : Nat) < 84 by decide,
              show (2 : Nat) < 32 by decide, ↓reduceIte, hf11, hf12, hf13, stepFlatOp,
              ConstExpr.interp!, hi460, ha17, hsh,
              show r7.set .a1 (BitVec.ofNat 32 (4 * outWords)) = r8 from rfl, hsp8,
              show r8.set .a4 (kStkBase + 460#32) = r9 from rfl, ha49, ha19, hadd,
              List.cons_append, List.nil_append, r10]
          refine evalAluBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) hE3 ?_
          refine .done _ ⟨r10, stk', dm1, _, rfl, rfl, ?_, hlen',
            ⟨(RegFile.get_set_of_ne r9 (by decide) _).trans
               ((RegFile.get_set_of_ne r8 (by decide) _).trans
                 ((RegFile.get_set_of_ne r7 (by decide) _).trans hsp7)),
             (RegFile.get_set_of_ne r9 (by decide) _).trans (RegFile.get_set_same r8 (by decide) _),
             RegFile.get_set_same r9 (by decide) _, rfl⟩, hdm1⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
            (keccakLeakSafe_nil isC1) hsfCyc)
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
             keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
             keccakLeakSafe_cons_fl (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
    obtain ⟨c2, sh2, ops2, pcs2, hLoop, hnt2, hnp2, hpc2, hsp2, hemp2, him2, hstk2, hev2, hfev2⟩ :=
      keccak_flushWords_loop (k := 0) (outWords := outWords) hlen' (by omega) hfit hnt1 hnp1 hpc1
        ((hregs1 .sp (by decide)).trans hsp1) ((hregs1 .a4 (by decide)).trans ha41)
        ((hregs1 .a2 (by decide)).trans ha21) him1 (by rw [hfif1]; exact hempty)
        (by rw [hstk1, hst1])
    obtain ⟨c3, sh3, ops3, pcs3, hWait, hnt3, hnp3, hpc3, hsp3, hemp3, him3, hstk3,
        _, hev3, hfev3⟩ :=
      keccak_waitEmpty_exec hlen' hnt2 hnp2 hpc2 hsp2 him2
        (by rw [hfev2, hfev1]; exact hcfg) hemp2 hstk2
    have htr := ((hClk.trans hPrep).trans hLoop).trans hWait
    simp only [List.append_nil, List.nil_append] at htr
    have hdropEq : (stk'.drop (115 + 0)).take (outWords - 0) = outSlice := by
      simp only [Nat.add_zero, Nat.sub_zero, outSlice]
      apply List.ext_getElem
      · simp [hlen', hlen]
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_drop]
        dsimp only [stk']
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hdropEq] at htr
    exact ⟨c3, sh3, _, _, htr, hnt3, hnp3, hpc3, hsp3, hemp3, him3, hstk3,
      hev3.trans (hev2.trans hev1), hfev3.trans (hfev2.trans hfev1)⟩

/-! ## 4. Cycle-Counter Command (`.Lop_get_cyc`: `kcGetCycPc` → `0x000c`) -/

/-- Execute `.Lop_get_cyc` (`kcGetCycPc isC1` → `0x000c#32`): pushes `[last_cyc, total_cyc,
cur_cyc]` to `kcFifo isC1`, resets `total_cyc` (`stk[7]`) to `0` iff `inLen ≠ 0`, waits
FIFO-empty, and returns to `.Lcmd_loop`. -/
theorem keccak_getCyc_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {inLen : Nat} (curClk : BitVec 30)
    (hlen : stk.length = 244) (hin : inLen < 16384)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcGetCycPc isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (ha2 : core₀.regs.get .a2 = BitVec.ofNat 32 inLen)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let lastCyc := stk[6]'(by rw [hlen]; decide)
    let totalCyc := stk[7]'(by rw [hlen]; decide)
    let curVal := kcCidBits isC1 ++ curClk
    let stk' := if inLen = 0 then stk else stk.set 7 0#32
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [lastCyc, totalCyc, curVal] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x000c#32 ∧
      core₁.regs.get .sp = kStkBase ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro lastCyc totalCyc curVal stk'
  -- Phase 1: `+0x40..+0x44` (`lw a0, 24(sp); lw a1, 28(sp)` → `+0x46`)
  obtain ⟨c1, sh1, rf1, stk1, pcs1, hLw, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hsp1, ha01, ha11, ha21, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcFlushBase isC1 + 0x46#32)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧ rf'.get .a0 = lastCyc ∧ rf'.get .a1 = totalCyc ∧
        rf'.get .a2 = BitVec.ofNat 32 inLen ∧ stk' = stk)
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hf24 : fetchAtOff (kcFlushImg isC1) 0x40 = some (4, ⟨.LW .a0 ⟨.sp, .int64 24⟩⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 24 (by decide)
          · exact fetchAtOff_c1Flush 24 (by decide)
        have hf25 : fetchAtOff (kcFlushImg isC1) 0x44 = some (2, ⟨.LW .a1 ⟨.sp, .int64 28⟩⟩) := by
          cases isC1
          · exact fetchAtOff_c0Flush 25 (by decide)
          · exact fetchAtOff_c1Flush 25 (by decide)
        let rf0 := core₀.toScratchRegFile
        have hsp0 : rf0.get .sp = kStkBase :=
          (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
        let r1 := rf0.set .a0 lastCyc
        let r2 := r1.set .a1 totalCyc
        have hE : evalAutoBlock (kcFlushImg isC1) (kcFlushBase isC1) kStkBase (kcRoBase isC1)
            (fun i _ => match i with | 0 => .stk 6 | _ => .stk 7) 2 0 0x40 rf0 stk
            sharedRodataWords = some (0x46, r2, stk,
              [.fetch (kcFlushBase isC1 + 0x40#32) 4, .load (kStkBase + 24#32) .W32,
               .fetch (kcFlushBase isC1 + 0x44#32) 2, .load (kStkBase + 28#32) .W32]) := by
          have hi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
          have hi28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
          have ha24 : (kStkBase + 24#32 == kStkBase + BitVec.ofNat 32 (4 * 6)) = true := by decide
          have ha28 : (kStkBase + 28#32 == kStkBase + BitVec.ofNat 32 (4 * 7)) = true := by decide
          have hsp1' : r1.get .sp = kStkBase := (RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0
          simp only [evalAutoBlock, kcFlushImg_size, show (0x40 : Nat) < 84 by decide,
            show (0x40 + 4 : Nat) < 84 by decide, show (6 : Nat) < 244 by decide,
            show (7 : Nat) < 244 by decide, hf24, hf25, stepFlatOp, MemExpr.eval, ConstExpr.interp!,
            hi24, hi28, hsp0, ha24, ha28, hlen, show rf0.set .a0 lastCyc = r1 from rfl, hsp1',
            ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, r2, lastCyc, totalCyc]
        refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
        rw [show kcGetCycPc isC1 = kcFlushBase isC1 + BitVec.ofNat 32 0x40 by cases isC1 <;> decide]
        refine evalAutoBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) (by decide)
          (by rw [hlen]; decide) (by cases isC1 <;> decide)
          (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide) hdm hE fun dm1 hdm1 =>
          .done _ ⟨r2, stk, dm1, _, rfl, rfl,
            keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) <|
            keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1),
            hlen,
            ⟨(RegFile.get_set_of_ne r1 (by decide) _).trans
               ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0),
             (RegFile.get_set_of_ne r1 (by decide) _).trans (RegFile.get_set_same rf0 (by decide)
               _),
             RegFile.get_set_same r1 (by decide) _,
             (RegFile.get_set_of_ne r1 (by decide) _).trans
               ((RegFile.get_set_of_ne rf0 (by decide) _).trans
                 ((core₀.toScratchRegFile_get_lt16 (by decide)).trans ha2)), rfl⟩, hdm1⟩)
  -- Phase 2: `+0x46` (`c.mv a3, t6`) + `+0x48..+0x4c` (3× push `a0, a1, a3`) → `+0x4e`
  have hdecClk : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) sh1 ((kcFlushBase isC1 + 0x46#32) &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) sh1 ((kcFlushBase isC1 + 0x46#32) &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a3 .x0 .x31 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0x46) him1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0x46) him1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
  obtain ⟨dC, hdC, hwfC, hszC, hopC⟩ := hdecClk
  have ⟨hClk, hntC, hnpC, hpcC⟩ :=
    keccakStream_clkRead curClk hnt1 hnp1 hpc1 hdC hwfC hopC (by decide) (by decide)
  let cC : BioCoreState := { c1 with
    pc := (((kcFlushBase isC1 + 0x46#32) &&& ~~~1#32) + BitVec.ofNat 32 dC.size) &&& ~~~1#32,
    regs := c1.regs.set .a3 curVal }
  have hpcC' : cC.pc = kcFlushBase isC1 + 0x48#32 := by rw [hpcC, hszC]; cases isC1 <;> decide
  have hdecP0 : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) sh1 ((kcFlushBase isC1 + 0x48#32) &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) sh1 ((kcFlushBase isC1 + 0x48#32) &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD (kcFifoReg isC1) .x0 .a0 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0x48) him1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0x48) him1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
  obtain ⟨d0, hd0, hwf0, hsz0, hop0⟩ := hdecP0
  have ⟨hP0, hntP0, hnpP0, hpcP0, hregsP0, hempP0, himP0, hstkP0, hevP0, hfevP0⟩ :=
    keccakStream_push_hostDrain hntC hnpC hpcC' him1 (by rw [hfif1]; exact hempty) hd0 hwf0 hop0
      (by decide)
  have ha0C : cC.regs.get .a0 = lastCyc := by
    simpa [cC, BioRegs.get, BioRegs.set] using (hregs1 .a0 (by decide)).trans ha01
  let cP0 : BioCoreState :=
    { cC with pc :=
      (((kcFlushBase isC1 + 0x48#32) &&& ~~~1#32) + BitVec.ofNat 32 d0.size) &&& ~~~1#32 }
  let fP0 := sh1.fifos.set (kcFifo isC1)
    (((sh1.fifos.get (kcFifo isC1)).push (cC.regs.get .a0)).pop.2)
  let shP0 : BioSharedState := { sh1 with fifos := fP0 }
  have hpcP0' : cP0.pc = kcFlushBase isC1 + 0x4a#32 := by rw [hpcP0, hsz0]; cases isC1 <;> decide
  have hdecP1 : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) shP0 ((kcFlushBase isC1 + 0x4a#32) &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) shP0 ((kcFlushBase isC1 + 0x4a#32) &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD (kcFifoReg isC1) .x0 .a1 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0x4a) himP0 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0x4a) himP0 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
  obtain ⟨d1, hd1, hwf1, hsz1, hop1⟩ := hdecP1
  have ⟨hP1, hntP1, hnpP1, hpcP1, hregsP1, hempP1, himP1, hstkP1, hevP1, hfevP1⟩ :=
    keccakStream_push_hostDrain hntP0 hnpP0 hpcP0' himP0 hempP0 hd1 hwf1 hop1 (by decide)
  have ha1P0 : cP0.regs.get .a1 = totalCyc := by
    rw [hregsP0]; simpa [cC, BioRegs.get, BioRegs.set] using (hregs1 .a1 (by decide)).trans ha11
  let cP1 : BioCoreState :=
    { cP0 with pc :=
      (((kcFlushBase isC1 + 0x4a#32) &&& ~~~1#32) + BitVec.ofNat 32 d1.size) &&& ~~~1#32 }
  let fP1 := shP0.fifos.set (kcFifo isC1)
    (((shP0.fifos.get (kcFifo isC1)).push (cP0.regs.get .a1)).pop.2)
  let shP1 : BioSharedState := { shP0 with fifos := fP1 }
  have hpcP1' : cP1.pc = kcFlushBase isC1 + 0x4c#32 := by rw [hpcP1, hsz1]; cases isC1 <;> decide
  have hdecP2 : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) shP1 ((kcFlushBase isC1 + 0x4c#32) &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) shP1 ((kcFlushBase isC1 + 0x4c#32) &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD (kcFifoReg isC1) .x0 .a3 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := false) (off := 0x4c) himP1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcFlush (isC1 := true) (off := 0x4c) himP1 (by decide) (by decide)
        (by decide) rfl, by decide, by decide, by decide⟩
  obtain ⟨d2, hd2, hwf2, hsz2, hop2⟩ := hdecP2
  have ⟨hP2, hntP2, hnpP2, hpcP2, hregsP2, hempP2, himP2, hstkP2, hevP2, hfevP2⟩ :=
    keccakStream_push_hostDrain hntP1 hnpP1 hpcP1' himP1 hempP1 hd2 hwf2 hop2 (by decide)
  have ha3P1 : cP1.regs.get .a3 = curVal := by
    rw [hregsP1, hregsP0]; dsimp only [cC]; simp [BioRegs.get, BioRegs.set, curVal]
  let cP2 : BioCoreState :=
    { cP1 with pc :=
      (((kcFlushBase isC1 + 0x4c#32) &&& ~~~1#32) + BitVec.ofNat 32 d2.size) &&& ~~~1#32 }
  let fP2 := shP1.fifos.set (kcFifo isC1)
    (((shP1.fifos.get (kcFifo isC1)).push (cP1.regs.get .a3)).pop.2)
  let shP2 : BioSharedState := { shP1 with fifos := fP2 }
  have hpcP2' : cP2.pc = kcFlushBase isC1 + 0x4e#32 := by rw [hpcP2, hsz2]; cases isC1 <;> decide
  have hstkP2' : readBioWords (kcCid isC1) shP2 kStkBase 244 = stk :=
    (hstkP2 244).trans ((hstkP1 244).trans ((hstkP0 244).trans (by rw [hstk1, hst1])))
  -- Phase 3: `+0x4e..+0x52` (`beq a2, x0, -34`; optional `sw x0, 28(sp); j -38`) → `kcWaitEmptyPc`
  obtain ⟨cB, shB, rfB, stkB, pcsB, hBr, hntB, hnpB, hpcB, hregsB, _, _, himB, hstkB, _,
      ⟨hspB, hstB⟩, hfifB, hevB, hfevB⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcWaitEmptyPc isC1)
      (Post := fun rf' stkOut => rf'.get .sp = kStkBase ∧ stkOut = stk')
      hlen (by cases isC1 <;> decide) hntP2 hnpP2 hpcP2' himP2 hstkP2' (fun dm R hdm => by
        have hf30 : fetchAtOff (kcFlushImg isC1) 0x4e = some (2, ⟨.BEQ .a2 .x0 (.int64 (-34))⟩) :=
          by
          cases isC1
          · exact fetchAtOff_c0Flush 30 (by decide)
          · exact fetchAtOff_c1Flush 30 (by decide)
        let rfP := cP2.toScratchRegFile
        have hspP : rfP.get .sp = kStkBase := by
          rw [cP2.toScratchRegFile_get_lt16 (by decide), hregsP2, hregsP1, hregsP0]
          simpa [cC, BioRegs.get, BioRegs.set] using (hregs1 .sp (by decide)).trans hsp1
        have ha2P : rfP.get .a2 = BitVec.ofNat 32 inLen := by
          rw [cP2.toScratchRegFile_get_lt16 (by decide), hregsP2, hregsP1, hregsP0]
          simpa [cC, BioRegs.get, BioRegs.set] using (hregs1 .a2 (by decide)).trans ha21
        refine eventually_byteStepCT_subimage (kc_subImage_flush isC1) ?_
        refine stepReloc_beq (by cases isC1 <;> decide) (kcFlushImg_fit isC1)
          (by rw [kcFlushImg_size]; decide) hf30 (fun _ => by cases isC1 <;> decide) ?_
        dsimp only
        by_cases h0 : inLen = 0
        · have hbeqT : (rfP.get .a2 == rfP.get .x0) = true := by
            rw [ha2P, RegFile.get_x0, h0]; rfl
          rw [hbeqT]; simp only [↓reduceIte]
          rw [show (kcFlushBase isC1 + BitVec.ofNat 32 0x4e +
              (-34 : Int64).toBitVec.setWidth 32 : BitVec 32) = kcWaitEmptyPc isC1 by
              cases isC1 <;> decide]
          refine .done _ ⟨rfP, stk, dm, _, rfl, rfl, ?_, hlen, ⟨hspP, by simp [stk', h0]⟩, hdm⟩
          exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
        · have hbeqF : (rfP.get .a2 == rfP.get .x0) = false := by
            rw [ha2P, RegFile.get_x0, beq_eq_false_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at hn; omega
          rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (kcFlushBase isC1 + BitVec.ofNat 32 0x4e + 2#32 : BitVec 32) =
              kcFlushBase isC1 + BitVec.ofNat 32 0x50 by cases isC1 <;> decide]
          have hf31 : fetchAtOff (kcFlushImg isC1) 0x50 = some (2, ⟨.SW .x0 ⟨.sp, .int64 28⟩⟩) := by
            cases isC1
            · exact fetchAtOff_c0Flush 31 (by decide)
            · exact fetchAtOff_c1Flush 31 (by decide)
          have hf32 : fetchAtOff (kcFlushImg isC1) 0x52 = some (2, ⟨.JAL .x0 (.int64 (-38))⟩) := by
            cases isC1
            · exact fetchAtOff_c0Flush 32 (by decide)
            · exact fetchAtOff_c1Flush 32 (by decide)
          have hESw : evalAutoBlock (kcFlushImg isC1) (kcFlushBase isC1) kStkBase (kcRoBase isC1)
              (fun _ _ => .stk 7) 1 0 0x50 rfP stk sharedRodataWords =
              some (0x52, rfP, stk.set 7 0#32,
                [.fetch (kcFlushBase isC1 + 0x50#32) 2, .store (kStkBase + 28#32) .W32]) := by
            have hi28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
            have ha28 : (kStkBase + 28#32 == kStkBase + BitVec.ofNat 32 (4 * 7)) = true := by decide
            simp only [evalAutoBlock, kcFlushImg_size, show (0x50 : Nat) < 84 by decide,
              show (7 : Nat) < 244 by decide, hf31, stepFlatOp, MemExpr.eval, ConstExpr.interp!,
              hi28, hspP, RegFile.get_x0, ha28, hlen, ↓reduceIte, List.append_nil]
          refine evalAutoBlock_sound (by cases isC1 <;> decide) (kcFlushImg_fit isC1) (by decide)
            (by rw [hlen]; decide) (by cases isC1 <;> decide)
            (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide) hdm hESw fun dm1 hdm1 => ?_
          refine stepReloc_jal (by cases isC1 <;> decide) (kcFlushImg_fit isC1)
            (by rw [kcFlushImg_size]; decide) hf32 (by cases isC1 <;> decide) ?_
          rw [RegFile.set_x0, show (kcFlushBase isC1 + BitVec.ofNat 32 0x52 +
              (-38 : Int64).toBitVec.setWidth 32 : BitVec 32) = kcWaitEmptyPc isC1 by
              cases isC1 <;> decide]
          refine .done _ ⟨rfP, stk.set 7 0#32, dm1, _, rfl, rfl, ?_, by simp [hlen],
            ⟨hspP, by simp [stk', h0]⟩, hdm1⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
            (keccakLeakSafe_nil isC1)
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil isC1)))
            (keccakLeakSafe_cons_fl (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
  have hlen' : stk'.length = 244 := by dsimp only [stk']; split <;> simp [hlen]
  obtain ⟨cW, shW, opsW, pcsW, hW, hntW, hnpW, hpcW, hspW, hempW, himW, hstkW, _, hevW, hfevW⟩ :=
    keccak_waitEmpty_exec hlen' hntB hnpB hpcB ((hregsB .sp (by decide)).trans hspB) himB
      (by rw [hfevB, hfevP2, hfevP1, hfevP0, hfev1]; exact hcfg)
      (by rw [hfifB]; exact hempP2) (by rw [hstkB, hstB])
  have htr := (((((hLw.trans hClk).trans hP0).trans hP1).trans hP2).trans hBr).trans hW
  simp only [List.append_nil, List.nil_append, List.cons_append] at htr
  have h1 : (c1.regs.set .a3 (kcCidBits isC1 ++ curClk)).get .a0 = lastCyc := ha0C
  have h2 : (c1.regs.set .a3 (kcCidBits isC1 ++ curClk)).get .a1 = totalCyc := ha1P0
  have h3 : (c1.regs.set .a3 (kcCidBits isC1 ++ curClk)).get .a3 = curVal := ha3P1
  rw [h1, h2, h3] at htr
  exact ⟨cW, shW, _, _, htr, hntW, hnpW, hpcW, hspW, hempW, himW, hstkW,
    hevW.trans (hevB.trans (hevP2.trans (hevP1.trans (hevP0.trans hev1)))),
    hfevW.trans (hfevB.trans (hfevP2.trans (hfevP1.trans (hfevP0.trans hfev1))))⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
