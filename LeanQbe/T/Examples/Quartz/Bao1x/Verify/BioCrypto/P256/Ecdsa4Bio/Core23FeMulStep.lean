/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FeMulMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23IoKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldAdd
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 `fe_mul` Pass-Multiply (`Ecdsa4Bio.Core23FeMulStep`)

Parameterized `C1C_STEP` (`c1cStep_io`, 104 B) and full 4×8 pass-multiply (`c1cPassMul_io`,
`0x01dc .. 0x03e8`) for BOTH Core 2 (`fid = 2`, `x18`) and Core 3 (`fid = 3`, `x19`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem rf_ne (rf : RegFile 32) {rd rs : Reg} {v : BitVec 32} (h : rs ≠ rd) :
    (rf.set rd v).get rs = rf.get rs :=
  RegFile.get_set_of_ne rf h.symm v

/-! ## 1. Parameterized `C1C_STEP` (`104 B`, Shared Core 2 & Core 3) -/

noncomputable def c1cStepPre (bOff : Int64) : List (Nat × Instr) :=
  [ (4, ⟨.LW .x27 ⟨.a2, bOff⟩⟩)
  , (4, ⟨.MUL .a3 .s0 .x27⟩)
  , (4, ⟨.MULHU .ra .s0 .x27⟩) ]

noncomputable def c1cStepMid (w0 : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a5 .a4 .a3⟩)
  , (2, ⟨.ADD .a4 .a4 w0⟩) ]

noncomputable def c1cWmacBody (ai wDst cIn cOut : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.MUL .a3 ai .x27⟩)
  , (4, ⟨.MULHU cOut ai .x27⟩)
  , (2, ⟨.ADD .a3 .a3 cIn⟩)
  , (2, ⟨.ADD wDst wDst .a3⟩)
  , (4, ⟨.SLTU .a5 .a3 cIn⟩)
  , (4, ⟨.SLTU .a3 wDst .a3⟩)
  , (2, ⟨.ADD cOut cOut .a5⟩)
  , (2, ⟨.ADD cOut cOut .a3⟩) ]

noncomputable def c1cStepPost (w0 w1 w2 w3 : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a3 .a4 w0⟩)
  , (2, ⟨.ADD .ra .ra .a5⟩)
  , (2, ⟨.ADD .ra .ra .a3⟩) ] ++
  c1cWmacBody .s1 w1 .ra .a4 ++
  c1cWmacBody .gp w2 .a4 .ra ++
  c1cWmacBody .tp w3 .ra w0

noncomputable def c1cStepPcs (h0 : Nat) : List (BitVec 32) :=
  blockPcs 0#32 (2 * h0) (c1cStepPre 0) ++
  [BitVec.ofNat 32 (2 * (h0 + 6))] ++
  blockPcs 0#32 (2 * (h0 + 8)) (c1cStepMid .t0) ++
  [BitVec.ofNat 32 (2 * (h0 + 11))] ++
  blockPcs 0#32 (2 * (h0 + 12)) (c1cStepPost .t0 .t1 .t2 .x26)

/-- Helper: execute one `c1cWmacBody` inside `execStraightLineCT`. -/
private theorem exec_c1cWmacBody {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off : Nat} {tr : LeakTrace 32} {ai wDst cIn cOut : Reg} {rest : List (Nat × Instr)}
    {Q : MachineStateCT 32 → Prop}
    {va vb vw vc : BitVec 32}
    (haiNe : ai ≠ .a3)
    (hwNe : wDst ≠ .x0 ∧ wDst ≠ .a3 ∧ wDst ≠ .a5 ∧ wDst ≠ cOut ∧ wDst ≠ cIn)
    (hcOutNe : cOut ≠ .x0 ∧ cOut ≠ .a3 ∧ cOut ≠ .a5 ∧ cOut ≠ cIn ∧ cOut ≠ .x27)
    (hcInNe : cIn ≠ .a3 ∧ cIn ≠ .a5)
    (hai : rf.get ai = va) (hbj : rf.get .x27 = vb) (hw : rf.get wDst = vw) (hc : rf.get cIn = vc)
    (hcont : ∀ rf' : RegFile 32,
      rf'.get wDst = (c1cWmac va vb vw vc).1 ∧
      rf'.get cOut = (c1cWmac va vb vw vc).2 ∧
      (∀ r : Reg, r ≠ .a3 → r ≠ .a5 → r ≠ wDst → r ≠ cOut → rf'.get r = rf.get r) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt (BitVec.ofNat 32 base) (off + 24)⟩,
          tr ++
          [ .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 off) 4
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4)) 4
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 8)) 2
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 10)) 2
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 12)) 4
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 16)) 4
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 20)) 2
          , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 22)) 2 ]⟩
        rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt (BitVec.ofNat 32 base) off⟩, tr⟩
      (c1cWmacBody ai wDst cIn cOut ++ rest) Q := by
  unfold c1cWmacBody
  simp only [List.cons_append, List.nil_append]
  let lo := va * vb
  let hi := rvMulhu va vb
  let a3v := lo + vc
  let w' := vw + a3v
  let a5v : BitVec 32 := if a3v.ult vc then 1#32 else 0#32
  let c2v : BitVec 32 := if w'.ult a3v then 1#32 else 0#32
  refine sl_mul (v := lo) (by rw [hai, hbj]) fun r1 hr1 => ?_
  refine sl_mulhu (v := hi) (by
    rw [hr1, rf_ne _ haiNe, rf_ne _ (by decide), hai, hbj]) fun r2 hr2 => ?_
  refine sl_add (v := a3v) (by
    rw [hr2, rf_ne _ hcOutNe.2.1.symm, rf_ne _ hcOutNe.2.2.2.1.symm,
      hr1, RegFile.get_set_same _ (by decide), rf_ne _ hcInNe.1, hc]) fun r3 hr3 => ?_
  refine sl_add (v := w') (by
    rw [hr3, rf_ne _ hwNe.2.1, RegFile.get_set_same _ (by decide),
      hr2, rf_ne _ hwNe.2.2.2.1, hr1, rf_ne _ hwNe.2.1, hw]) fun r4 hr4 => ?_
  refine sl_sltu (v := a5v) (by
    rw [hr4, rf_ne _ hwNe.2.1.symm, rf_ne _ hwNe.2.2.2.2.symm,
      hr3, RegFile.get_set_same _ (by decide), rf_ne _ hcInNe.1,
      hr2, rf_ne _ hcOutNe.2.2.2.1.symm, hr1, rf_ne _ hcInNe.1, hc]) fun r5 hr5 => ?_
  refine sl_sltu (v := c2v) (by
    rw [hr5, rf_ne _ hwNe.2.2.1, rf_ne _ (by decide),
      hr4, RegFile.get_set_same _ hwNe.1, rf_ne _ hwNe.2.1.symm,
      hr3, RegFile.get_set_same _ (by decide)]) fun r6 hr6 => ?_
  refine sl_add (v := hi + a5v) (by
    rw [hr6, rf_ne _ hcOutNe.2.1, rf_ne _ (by decide),
      hr5, rf_ne _ hcOutNe.2.2.1, RegFile.get_set_same _ (by decide),
      hr4, rf_ne _ hwNe.2.2.2.1.symm, hr3, rf_ne _ hcOutNe.2.1,
      hr2, RegFile.get_set_same _ hcOutNe.1]) fun r7 hr7 => ?_
  refine sl_add (v := (hi + a5v) + c2v) (by
    rw [hr7, RegFile.get_set_same _ hcOutNe.1, rf_ne _ hcOutNe.2.1.symm,
      hr6, RegFile.get_set_same _ (by decide)]) fun r8 hr8 => ?_
  have htr : (((((((tr ++ [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 off) 4]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4)) 4]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4 + 4)) 2]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4 + 4 + 2)) 2]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4 + 4 + 2 + 2)) 4]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4 + 4 + 2 + 2 + 4)) 4]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4 + 4 + 2 + 2 + 4 + 4)) 2]) ++
      [.fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4 + 4 + 2 + 2 + 4 + 4 + 2)) 2] =
      tr ++
      [ .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 off) 4
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 4)) 4
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 8)) 2
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 10)) 2
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 12)) 4
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 16)) 4
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 20)) 2
      , .fetch (BitVec.ofNat 32 base + BitVec.ofNat 32 (off + 22)) 2 ] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc]
  rw [htr, show off + 4 + 4 + 2 + 2 + 4 + 4 + 2 + 2 = off + 24 by omega]
  refine hcont r8 ⟨?_, ?_, ?_⟩
  · rw [hr8, rf_ne _ hwNe.2.2.2.1, hr7, rf_ne _ hwNe.2.2.2.1,
      hr6, rf_ne _ hwNe.2.1, hr5, rf_ne _ hwNe.2.2.1, hr4, RegFile.get_set_same _ hwNe.1]
    rfl
  · rw [hr8, RegFile.get_set_same _ hcOutNe.1]
    rfl
  · intro r ha3 ha5 hwd hco
    rw [hr8, rf_ne _ hco, hr7, rf_ne _ hco, hr6, rf_ne _ ha3, hr5, rf_ne _ ha5,
      hr4, rf_ne _ hwd, hr3, rf_ne _ ha3, hr2, rf_ne _ hco, hr1, rf_ne _ ha3]

/-- **Generic `C1C_STEP` `CoreIoExec` Lemma (`104 B`, both Core 2 & Core 3).** -/
theorem c1cStep_io {cid : CoreId} {h0 bOffNat : Nat} {w0 w1 w2 w3 : Reg}
    {a0 a1 a2 a3 bPtr bj wj v0 v1 v2 v3 : BitVec 32} {fRest : List (BitVec 32)}
    {Rb : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hwPerm : (w0 = .t1 ∧ w1 = .t2 ∧ w2 = .x26 ∧ w3 = .t0) ∨
              (w0 = .t2 ∧ w1 = .x26 ∧ w2 = .t0 ∧ w3 = .t1) ∨
              (w0 = .x26 ∧ w1 = .t0 ∧ w2 = .t1 ∧ w3 = .t2) ∨
              (w0 = .t0 ∧ w1 = .t1 ∧ w2 = .t2 ∧ w3 = .x26))
    (hbOffAl : isAligned .W32 (bPtr + BitVec.ofNat 32 bOffNat) = true)
    (hbOffEq : (Int64.ofNat bOffNat).toBitVec.setWidth 32 = BitVec.ofNat 32 bOffNat)
    (hPreChk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      (c1cStepPre (Int64.ofNat bOffNat)) = true)
    (hPopChk : checkBioInsnAt (c23TextWords cid) (h0 + 6) 4 (.ADD .a4 .a3 (fifoReg cid)) = true)
    (hMidChk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 8))
      (c1cStepMid w0) = true)
    (hPushChk : checkBioInsnAt (c23TextWords cid) (h0 + 11) 2 (.ADD (fifoReg cid) .x0 .a4) = true)
    (hPostChk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 12))
      (c1cStepPost w0 w1 w2 w3) = true)
    (hs0 : ks₀.data.regs.get .s0 = a0) (hs1 : ks₀.data.regs.get .s1 = a1)
    (hgp : ks₀.data.regs.get .gp = a2) (htp : ks₀.data.regs.get .tp = a3)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hw0 : ks₀.data.regs.get w0 = v0) (hw1 : ks₀.data.regs.get w1 = v1)
    (hw2 : ks₀.data.regs.get w2 = v2) (hw3 : ks₀.data.regs.get w3 = v3)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec bj).At (bPtr + BitVec.ofNat 32 bOffNat)) ⋆ Rb)
    (hfifo : (shared₀.fifos.get cid).entries = wj :: fRest)
    (hfLen : fRest.length < 8) :
    let (sj, v1', v2', v3', v0') := c1cStep a0 a1 a2 a3 bj wj v0 v1 v2 v3
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c1cStepPcs h0).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPop cid wj, .fifoPush cid sj] (c1cStepPcs h0)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (h0 + 52)) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .s0 = a0 ∧ ks'.data.regs.get .s1 = a1 ∧
      ks'.data.regs.get .gp = a2 ∧ ks'.data.regs.get .tp = a3 ∧
      ks'.data.regs.get .a2 = bPtr ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks'.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧
      ks'.data.regs.get .a1 = ks₀.data.regs.get .a1 ∧
      ks'.data.regs.get w1 = v1' ∧ ks'.data.regs.get w2 = v2' ∧
      ks'.data.regs.get w3 = v3' ∧ ks'.data.regs.get w0 = v0' ∧
      (shared'.fifos.get cid).entries = fRest ++ [sj] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  let lo0 := a0 * bj
  let hi0 := rvMulhu a0 bj
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ hPreChk (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 6)) ∧
      ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ((ks₀.data.regs.set .x27 bj).set .a3 lo0).set .ra hi0) (by
      unfold c1cStepPre
      refine sl_lw (v := bj) (by rw [ha2, hbOffEq]; exact hmem)
        (by rw [ha2, hbOffEq]; exact hbOffAl) fun r1 hr1 => ?_
      refine sl_mul (v := lo0) (by rw [hr1]; rget_simp; rw [hs0]) fun r2 hr2 => ?_
      refine sl_mulhu (v := hi0) (by rw [hr2, hr1]; rget_simp; rw [hs0]) fun r3 hr3 => ?_
      refine execStraightLineCT_nil ⟨⟨by rw [show 2 * h0 + 4 + 4 + 4 = 2 * (h0 + 6) by omega],
        rfl, by rw [hr3, hr2, hr1]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hpc1c : c1.pc = BitVec.ofNat 32 (2 * (h0 + 6)) := corePc_of_rel_pcAt hR1 hpc1
  rcases step_popFifo_add hR1 hpc1c (Or.inr rfl) hPopChk (by decide) (by decide) (by decide)
    (by rw [hsh1f]; exact hfifo) with ⟨hE2', hR2⟩
  have hE2 := coreIoExec_single_of_forall hE2'
  let sh2 := { sh1 with fifos := sh1.fifos.set cid (sh1.fifos.get cid).pop.2 }
  let ks2 : MachineState 32 :=
    { data := { ks1.data with regs := ks1.data.regs.set .a4 (ks1.data.regs.get .a3 + wj) }
    , pc := pcAt 0#32 (2 * (h0 + 6) + 4) }
  have ha3_1 : ks1.data.regs.get .a3 = lo0 := by rw [hr1]; rget_simp
  let s0a := lo0 + wj
  let c0a : BitVec 32 := if s0a.ult lo0 then 1#32 else 0#32
  let sj := s0a + v0
  have hpc2 : ks2.pc = pcAt 0#32 (2 * (h0 + 8)) := by
    dsimp only [ks2]; rw [show 2 * (h0 + 6) + 4 = 2 * (h0 + 8) by omega]
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; dsimp only [ks2]; rw [hdm1])
  have hw0Ne : w0 ≠ .x0 ∧ w0 ≠ .a3 ∧ w0 ≠ .a4 ∧ w0 ≠ .a5 ∧ w0 ≠ .ra ∧ w0 ≠ .x27 := by
    rcases hwPerm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hr3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 hMidChk (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 11)) ∧
      ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks2.data.regs.set .a5 c0a).set .a4 sj) (by
      unfold c1cStepMid
      have ha4_2 : ks2.data.regs.get .a4 = s0a := by dsimp only [ks2]; rget_simp; rw [ha3_1]
      have ha3_2 : ks2.data.regs.get .a3 = lo0 := by dsimp only [ks2]; rget_simp; exact ha3_1
      have hw0_2 : ks2.data.regs.get w0 = v0 := by
        dsimp only [ks2]
        rw [rf_ne _ hw0Ne.2.2.1, hr1, rf_ne _ hw0Ne.2.2.2.2.1,
          rf_ne _ hw0Ne.2.1, rf_ne _ hw0Ne.2.2.2.2.2, hw0]
      refine sl_sltu (v := c0a) (by rw [ha4_2, ha3_2]) fun r1 hr1' => ?_
      refine sl_add (v := sj) (by
        rw [hr1', rf_ne _ (by decide), rf_ne _ hw0Ne.2.2.2.1, ha4_2, hw0_2]) fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨by rw [show 2 * (h0 + 8) + 4 + 2 = 2 * (h0 + 11) by omega],
        by dsimp only [ks2]; exact hdm1, by rw [hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hpc3c : c3.pc = BitVec.ofNat 32 (2 * (h0 + 11)) := corePc_of_rel_pcAt hR3 hpc3
  have hf3ent : (sh3.fifos.get cid).entries = fRest := by
    rw [hsh3f]; dsimp only [sh2]; rw [Vec4.get_set_same, hsh1f]; exact bioFifo_entries_pop hfifo
  rcases step_pushFifo hR3 hpc3c (Or.inl rfl) hPushChk (by decide)
    (bioFifo_writable_of_len_lt8 (by rw [hf3ent]; exact hfLen)) with ⟨hE4', hR4⟩
  have ha4_3 : ks3.data.regs.get .a4 = sj := by rw [hr3]; rget_simp
  have hE4 := coreIoExec_single_of_forall hE4'
  let sh4 :=
    { sh3 with
      fifos := sh3.fifos.set cid ((sh3.fifos.get cid).push (ks3.data.regs.get .a4)) }
  let ks4 : MachineState 32 := { ks3 with pc := pcAt 0#32 (2 * (h0 + 11) + 2) }
  have hpc4 : ks4.pc = pcAt 0#32 (2 * (h0 + 12)) := by
    dsimp only [ks4]; rw [show 2 * (h0 + 11) + 2 = 2 * (h0 + 12) by omega]
  have hloc4 : BioLocalSramDom ks4.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; dsimp only [ks4]; rw [hdm3])
  let c0b : BitVec 32 := if sj.ult v0 then 1#32 else 0#32
  let c0 := (hi0 + c0a) + c0b
  let v1' := (c1cWmac a1 bj v1 c0).1
  let c1v := (c1cWmac a1 bj v1 c0).2
  let v2' := (c1cWmac a2 bj v2 c1v).1
  let c2v := (c1cWmac a2 bj v2 c1v).2
  let v3' := (c1cWmac a3 bj v3 c2v).1
  let v0' := (c1cWmac a3 bj v3 c2v).2
  have hRegInv : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
      ks4.data.regs.get r = ks₀.data.regs.get r := fun r h1 h2 h3 h4 h5 => by
    dsimp only [ks4]
    rw [hr3, rf_ne _ h2, rf_ne _ h3]
    dsimp only [ks2]
    rw [rf_ne _ h2, hr1, rf_ne _ h4, rf_ne _ h1, rf_ne _ h5]
  obtain ⟨c5, sh5, ks5, hE5, hR5,
    ⟨hpc5, hdm5, hs0', hs1', hgp', htp', ha2', hsp', ha0', ha1', hw1', hw2', hw3', hw0'⟩,
    _, hoff5⟩ :=
    step_pureSL hR4 hloc4 hpc4 hPostChk (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 52)) ∧
      ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .s0 = a0 ∧ ms.data.regs.get .s1 = a1 ∧
      ms.data.regs.get .gp = a2 ∧ ms.data.regs.get .tp = a3 ∧
      ms.data.regs.get .a2 = bPtr ∧
      ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ms.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧
      ms.data.regs.get .a1 = ks₀.data.regs.get .a1 ∧
      ms.data.regs.get w1 = v1' ∧ ms.data.regs.get w2 = v2' ∧
      ms.data.regs.get w3 = v3' ∧ ms.data.regs.get w0 = v0') (by
      unfold c1cStepPost
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      have ha4_4 : ks4.data.regs.get .a4 = sj := ha4_3
      have ha5_4 : ks4.data.regs.get .a5 = c0a := by dsimp only [ks4]; rw [hr3]; rget_simp
      have hra_4 : ks4.data.regs.get .ra = hi0 := by
        dsimp only [ks4]; rw [hr3]; rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp
      have hx27_4 : ks4.data.regs.get .x27 = bj := by
        dsimp only [ks4]; rw [hr3]; rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp
      have hw0_4 : ks4.data.regs.get w0 = v0 := by
        rw [hRegInv w0 hw0Ne.2.1 hw0Ne.2.2.1 hw0Ne.2.2.2.1 hw0Ne.2.2.2.2.1 hw0Ne.2.2.2.2.2, hw0]
      refine sl_sltu (v := c0b) (by rw [ha4_4, hw0_4]) fun r1 hr1' => ?_
      refine sl_add (v := hi0 + c0a) (by rw [hr1']; rget_simp; rw [hra_4, ha5_4]) fun r2 hr2' => ?_
      refine sl_add (v := c0) (by rw [hr2', hr1']; rget_simp; rfl) fun r3 hr3' => ?_
      have hr3Inv : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
          r3.get r = ks₀.data.regs.get r := fun r h1 h2 h3 h4 h5 => by
        rw [hr3', rf_ne _ h4, hr2', rf_ne _ h4, hr1', rf_ne _ h1]
        exact hRegInv r h1 h2 h3 h4 h5
      have hr3x27 : r3.get .x27 = bj := by rw [hr3', hr2', hr1']; rget_simp; exact hx27_4
      have hr3ra : r3.get .ra = c0 := by rw [hr3']; rget_simp
      have hDisj :
          (w1 ≠ .x0 ∧ w1 ≠ .a3 ∧ w1 ≠ .a5 ∧ w1 ≠ .a4 ∧ w1 ≠ .ra ∧ w1 ≠ .x27) ∧
          (w2 ≠ .x0 ∧ w2 ≠ .a3 ∧ w2 ≠ .a5 ∧ w2 ≠ .ra ∧ w2 ≠ .a4 ∧ w2 ≠ .x27) ∧
          (w3 ≠ .x0 ∧ w3 ≠ .a3 ∧ w3 ≠ .a5 ∧ w3 ≠ w0 ∧ w3 ≠ .ra ∧ w3 ≠ .a4 ∧ w3 ≠ .x27) ∧
          (w0 ≠ .x0 ∧ w0 ≠ .a3 ∧ w0 ≠ .a5 ∧ w0 ≠ .ra ∧ w0 ≠ .x27) ∧
          (w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ w0 ∧ w2 ≠ w3 ∧ w2 ≠ w0 ∧ w3 ≠ w0) ∧
          (w1 ≠ .s0 ∧ w1 ≠ .s1 ∧ w1 ≠ .gp ∧ w1 ≠ .tp ∧ w1 ≠ .a2 ∧ w1 ≠ .sp ∧ w1 ≠ .a0 ∧ w1 ≠ .a1) ∧
          (w2 ≠ .s0 ∧ w2 ≠ .s1 ∧ w2 ≠ .gp ∧ w2 ≠ .tp ∧ w2 ≠ .a2 ∧ w2 ≠ .sp ∧ w2 ≠ .a0 ∧ w2 ≠ .a1) ∧
          (w3 ≠ .s0 ∧ w3 ≠ .s1 ∧ w3 ≠ .gp ∧ w3 ≠ .tp ∧ w3 ≠ .a2 ∧ w3 ≠ .sp ∧ w3 ≠ .a0 ∧ w3 ≠ .a1) ∧
          (w0 ≠ .s0 ∧ w0 ≠ .s1 ∧ w0 ≠ .gp ∧ w0 ≠ .tp ∧ w0 ≠ .a2 ∧ w0 ≠ .sp ∧ w0 ≠ .a0 ∧
            w0 ≠ .a1) := by
        rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
      have ⟨hW1, hW2, hW3, hW0, hPair, hN1, hN2, hN3, hN0⟩ := hDisj
      refine exec_c1cWmacBody (base := 0) (off := 2 * (h0 + 12) + 4 + 2 + 2)
        (va := a1) (vb := bj) (vw := v1) (vc := c0)
        (by decide) ⟨hW1.1, hW1.2.1, hW1.2.2.1, hW1.2.2.2.1, hW1.2.2.2.2.1⟩
        (by decide) (by decide)
        (by rw [hr3Inv .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hs1])
        hr3x27
        (by rw [hr3Inv w1 hW1.2.1 hW1.2.2.2.1 hW1.2.2.1 hW1.2.2.2.2.1 hW1.2.2.2.2.2, hw1])
        hr3ra fun r4 ⟨hr4w1, hr4a4, hr4Oth⟩ => ?_
      refine exec_c1cWmacBody (base := 0) (off := 2 * (h0 + 12) + 4 + 2 + 2 + 24)
        (va := a2) (vb := bj) (vw := v2) (vc := c1v)
        (by decide) ⟨hW2.1, hW2.2.1, hW2.2.2.1, hW2.2.2.2.1, hW2.2.2.2.2.1⟩
        (by decide) (by decide)
        (by rw [hr4Oth .gp (by decide) (by decide) hN1.2.2.1.symm (by decide),
                hr3Inv .gp (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
        (by rw [hr4Oth .x27 (by decide) (by decide) hW1.2.2.2.2.2.symm (by decide), hr3x27])
        (by rw [hr4Oth w2 hW2.2.1 hW2.2.2.1 hPair.1.symm hW2.2.2.2.2.1,
                hr3Inv w2 hW2.2.1 hW2.2.2.2.2.1 hW2.2.2.1 hW2.2.2.2.1 hW2.2.2.2.2.2, hw2])
        hr4a4 fun r5 ⟨hr5w2, hr5ra, hr5Oth⟩ => ?_
      refine exec_c1cWmacBody (base := 0) (off := 2 * (h0 + 12) + 4 + 2 + 2 + 24 + 24)
        (va := a3) (vb := bj) (vw := v3) (vc := c2v)
        (by decide) ⟨hW3.1, hW3.2.1, hW3.2.2.1, hW3.2.2.2.1, hW3.2.2.2.2.1⟩
        hW0 (by decide)
        (by rw [hr5Oth .tp (by decide) (by decide) hN2.2.2.2.1.symm (by decide),
                hr4Oth .tp (by decide) (by decide) hN1.2.2.2.1.symm (by decide),
                hr3Inv .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp])
        (by rw [hr5Oth .x27 (by decide) (by decide) hW2.2.2.2.2.2.symm (by decide),
                hr4Oth .x27 (by decide) (by decide) hW1.2.2.2.2.2.symm (by decide), hr3x27])
        (by rw [hr5Oth w3 hW3.2.1 hW3.2.2.1 hPair.2.2.2.1.symm hW3.2.2.2.2.1,
                hr4Oth w3 hW3.2.1 hW3.2.2.1 hPair.2.1.symm hW3.2.2.2.2.2.1,
                hr3Inv w3 hW3.2.1 hW3.2.2.2.2.2.1 hW3.2.2.1 hW3.2.2.2.2.1 hW3.2.2.2.2.2.2, hw3])
        hr5ra fun r6 ⟨hr6w3, hr6w0, hr6Oth⟩ => ?_
      have hKeep : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
          r ≠ w0 → r ≠ w1 → r ≠ w2 → r ≠ w3 → r6.get r = ks₀.data.regs.get r :=
        fun r ha3 ha4 ha5 hra hx27 nw0 nw1 nw2 nw3 => by
          rw [hr6Oth r ha3 ha5 nw3 nw0, hr5Oth r ha3 ha5 nw2 hra,
              hr4Oth r ha3 ha5 nw1 ha4, hr3Inv r ha3 ha4 ha5 hra hx27]
      refine execStraightLineCT_nil ⟨⟨
        by rw [show 2 * (h0 + 12) + 4 + 2 + 2 + 24 + 24 + 24 = 2 * (h0 + 52) by omega],
        by dsimp only [ks4]; exact hdm3,
        by rw [hKeep .s0 (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.1.symm hN1.1.symm hN2.1.symm hN3.1.symm, hs0],
        by rw [hKeep .s1 (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.1.symm hN1.2.1.symm hN2.2.1.symm hN3.2.1.symm, hs1],
        by rw [hKeep .gp (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.2.1.symm hN1.2.2.1.symm hN2.2.2.1.symm hN3.2.2.1.symm, hgp],
        by rw [hKeep .tp (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.2.2.1.symm hN1.2.2.2.1.symm hN2.2.2.2.1.symm hN3.2.2.2.1.symm, htp],
        by rw [hKeep .a2 (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.2.2.2.1.symm hN1.2.2.2.2.1.symm hN2.2.2.2.2.1.symm hN3.2.2.2.2.1.symm, ha2],
        hKeep .sp (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.2.2.2.2.1.symm hN1.2.2.2.2.2.1.symm hN2.2.2.2.2.2.1.symm hN3.2.2.2.2.2.1.symm,
        hKeep .a0 (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.2.2.2.2.2.1.symm hN1.2.2.2.2.2.2.1.symm hN2.2.2.2.2.2.2.1.symm
            hN3.2.2.2.2.2.2.1.symm,
        hKeep .a1 (by decide) (by decide) (by decide) (by decide) (by decide)
          hN0.2.2.2.2.2.2.2.symm hN1.2.2.2.2.2.2.2.symm hN2.2.2.2.2.2.2.2.symm
            hN3.2.2.2.2.2.2.2.symm,
        by rw [hr6Oth w1 hW1.2.1 hW1.2.2.1 hPair.2.1 hPair.2.2.1,
               hr5Oth w1 hW1.2.1 hW1.2.2.1 hPair.1 hW1.2.2.2.2.1, hr4w1],
        by rw [hr6Oth w2 hW2.2.1 hW2.2.2.1 hPair.2.2.2.1 hPair.2.2.2.2.1, hr5w2],
        hr6w3, hr6w0⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, c1cWmacBody,
        List.cons_append, List.nil_append, Nat.add_assoc])
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hPcsEq :
      blockPcs 0#32 (2 * h0) (c1cStepPre (Int64.ofNat bOffNat)) ++
      [BitVec.ofNat 32 (2 * (h0 + 6))] ++
      blockPcs 0#32 (2 * (h0 + 8)) (c1cStepMid w0) ++
      [BitVec.ofNat 32 (2 * (h0 + 11))] ++
      blockPcs 0#32 (2 * (h0 + 12)) (c1cStepPost w0 w1 w2 w3) = c1cStepPcs h0 := by
    simp only [c1cStepPcs, c1cStepPre, c1cStepMid, c1cStepPost, c1cWmacBody, blockPcs,
      List.append_assoc, List.cons_append]
    rfl
  have hExecAll : ∀ clks : List (BitVec 30), clks.length = (c1cStepPcs h0).length →
      CoreIoExec cid core₀ shared₀ clks c5 sh5 [.fifoPop cid wj,
        .fifoPush cid sj] (c1cStepPcs h0) := by
    have h12 := coreIoExec_chain_nilL hE1 hE2
    have h13 := coreIoExec_chain_nilR h12 hE3
    have h14 := coreIoExec_chain h13 hE4
    have h15 := coreIoExec_chain_nilR h14 hE5
    rw [ha4_3] at h15
    intro clks hlen
    exact coreIoExec_castPcs (h15 clks (by rw [hPcsEq]; exact hlen)) hPcsEq
  refine ⟨c5, sh5, ks5, hExecAll, hR5, hpc5, hdm5, hs0', hs1', hgp', htp', ha2', hsp', ha0', ha1',
    hw1', hw2', hw3', hw0', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsh5f]; dsimp only [sh4]
    rw [Vec4.get_set_same, ha4_3, bioFifo_entries_push (by rw [hf3ent]; exact hfLen), hf3ent]
  · intro f hf
    rw [hsh5f]; dsimp only [sh4]; rw [Vec4.get_set_of_ne _ hf.symm, hsh3f]
    dsimp only [sh2]; rw [Vec4.get_set_of_ne _ hf.symm, hsh1f]
  · rw [hsh5e]; dsimp only [sh4]; rw [hsh3e]; dsimp only [sh2]; exact hsh1e
  · rw [hsh5fl]; dsimp only [sh4]; rw [hsh3fl]; dsimp only [sh2]; exact hsh1fl
  · intro a; rw [hdm5]
  · refine bioOffDmemPreserved_trans'' (dm₁ := ks4.data.dmem)
      (by
        intro a; dsimp only [ks4]; rw [hdm3])
          (by dsimp only [sh4]; rw [hsh3fl]; dsimp only [sh2]; exact hsh1fl)
      ?_ hoff5
    refine bioOffDmemPreserved_trans'' (dm₁ := ks3.data.dmem)
      (by intro a; rw [hdm3]) (by rw [hsh3fl]; dsimp only [sh2]; exact hsh1fl)
      (bioOffDmemPreserved_trans'' (dm₁ := ks2.data.dmem)
        (by intro a; dsimp only [ks2]; rw [hdm1]) (by dsimp only [sh2]; exact hsh1fl)
        (bioOffDmemPreserved_trans'' (dm₁ := ks1.data.dmem)
          (by intro a; rw [hdm1]) hsh1fl
          hoff1 (bioOffDmemPreserved_setFifo cid _ sh1 cid _))
        hoff3)
      (bioOffDmemPreserved_setFifo cid _ sh3 cid _)

/-! ## 2. Full 4×8 Pass-Multiply (`c1cPassMul_io`, `0x01dc .. 0x03e8`) -/

noncomputable def feMulJ0Pre : List (Nat × Instr) :=
  [ (2, ⟨.LW .s0 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .s1 ⟨.a1, .int64 4⟩⟩)
  , (4, ⟨.LW .gp ⟨.a1, .int64 8⟩⟩), (4, ⟨.LW .tp ⟨.a1, .int64 12⟩⟩)
  , (4, ⟨.LW .x27 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.MUL .a3 .s0 .x27⟩), (4, ⟨.MULHU .ra .s0 .x27⟩) ]

noncomputable def feMulJ0Post : List (Nat × Instr) :=
  [ (2, ⟨.ADD .ra .ra .a5⟩)
  , (4, ⟨.MUL .t1 .s1 .x27⟩), (4, ⟨.MULHU .a4 .s1 .x27⟩)
  , (4, ⟨.ADD .t1 .t1 .ra⟩), (4, ⟨.SLTU .a5 .t1 .ra⟩)
  , (4, ⟨.MUL .t2 .gp .x27⟩), (4, ⟨.MULHU .ra .gp .x27⟩)
  , (2, ⟨.ADD .a4 .a4 .a5⟩), (2, ⟨.ADD .t2 .t2 .a4⟩), (4, ⟨.SLTU .a5 .t2 .a4⟩)
  , (4, ⟨.MUL .x26 .tp .x27⟩), (4, ⟨.MULHU .t0 .tp .x27⟩)
  , (2, ⟨.ADD .ra .ra .a5⟩), (2, ⟨.ADD .x26 .x26 .ra⟩), (4, ⟨.SLTU .a5 .x26 .ra⟩)
  , (4, ⟨.ADD .t0 .t0 .a5⟩), (2, ⟨.ADDI .a1 .x0 (.int64 2)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def c1cPassMulPcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 238) feMulJ0Pre ++
  [BitVec.ofNat 32 (2 * 250), BitVec.ofNat 32 (2 * 252), BitVec.ofNat 32 (2 * 254)] ++
  blockPcs 0#32 (2 * 255) feMulJ0Post ++
  c1cStepPcs 284 ++ c1cStepPcs 336 ++ c1cStepPcs 388 ++
  [BitVec.ofNat 32 (2 * 440), BitVec.ofNat 32 (2 * 442)] ++
  c1cStepPcs 444 ++
  [BitVec.ofNat 32 (2 * 496), BitVec.ofNat 32 (2 * 497)] ++
  c1cStepPcs 284 ++ c1cStepPcs 336 ++ c1cStepPcs 388 ++
  [BitVec.ofNat 32 (2 * 440), BitVec.ofNat 32 (2 * 442), BitVec.ofNat 32 (2 * 498)]

noncomputable def c1cPassMulOps (fid : FifoId) (ws s8 : List (BitVec 32)) : List BioIoOp :=
  [ .fifoPop fid (ws.getD 0 0#32), .fifoPush fid (s8.getD 0 0#32)
  , .fifoPop fid (ws.getD 1 0#32), .fifoPush fid (s8.getD 1 0#32)
  , .fifoPop fid (ws.getD 2 0#32), .fifoPush fid (s8.getD 2 0#32)
  , .fifoPop fid (ws.getD 3 0#32), .fifoPush fid (s8.getD 3 0#32)
  , .fifoPop fid (ws.getD 4 0#32), .fifoPush fid (s8.getD 4 0#32)
  , .fifoPop fid (ws.getD 5 0#32), .fifoPush fid (s8.getD 5 0#32)
  , .fifoPop fid (ws.getD 6 0#32), .fifoPush fid (s8.getD 6 0#32)
  , .fifoPop fid (ws.getD 7 0#32), .fifoPush fid (s8.getD 7 0#32) ]

private theorem c23_feMulPass_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 238) feMulJ0Pre = true ∧
    checkBioInsnAt (c23TextWords cid) 250 4 (.ADD .a4 .a3 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 252)
      [(4, ⟨.SLTU .a5 .a4 .a3⟩)] = true ∧
    checkBioInsnAt (c23TextWords cid) 254 2 (.ADD (fifoReg cid) .x0 .a4) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 255) feMulJ0Post = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 284)
      (c1cStepPre (Int64.ofNat 4)) = true ∧
    checkBioInsnAt (c23TextWords cid) 290 4 (.ADD .a4 .a3 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 292)
      (c1cStepMid .t1) = true ∧
    checkBioInsnAt (c23TextWords cid) 295 2 (.ADD (fifoReg cid) .x0 .a4) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 296)
      (c1cStepPost .t1 .t2 .x26 .t0) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 336)
      (c1cStepPre (Int64.ofNat 8)) = true ∧
    checkBioInsnAt (c23TextWords cid) 342 4 (.ADD .a4 .a3 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 344)
      (c1cStepMid .t2) = true ∧
    checkBioInsnAt (c23TextWords cid) 347 2 (.ADD (fifoReg cid) .x0 .a4) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 348)
      (c1cStepPost .t2 .x26 .t0 .t1) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 388)
      (c1cStepPre (Int64.ofNat 12)) = true ∧
    checkBioInsnAt (c23TextWords cid) 394 4 (.ADD .a4 .a3 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 396)
      (c1cStepMid .x26) = true ∧
    checkBioInsnAt (c23TextWords cid) 399 2 (.ADD (fifoReg cid) .x0 .a4) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 400)
      (c1cStepPost .x26 .t0 .t1 .t2) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 440)
      [(4, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 442)
      [(4, ⟨.BEQ .a1 .x0 (.int64 112)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 444)
      (c1cStepPre (Int64.ofNat 16)) = true ∧
    checkBioInsnAt (c23TextWords cid) 450 4 (.ADD .a4 .a3 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 452)
      (c1cStepMid .t0) = true ∧
    checkBioInsnAt (c23TextWords cid) 455 2 (.ADD (fifoReg cid) .x0 .a4) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 456)
      (c1cStepPost .t0 .t1 .t2 .x26) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 496)
      [(2, ⟨.ADDI .a2 .a2 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 497)
      [(2, ⟨.JAL .x0 (.int64 (-426))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 498)
      [(4, ⟨.ADDI .a2 .a2 (.int64 (-16))⟩)] = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

private theorem wordsAt4_in_of {dm : Mem 32} {p : BitVec 32} {x0 x1 x2 x3 : BitVec 32}
    {R : Mem 32 → Prop} (h : dm =⋆ WordsAt p [x0, x1, x2, x3] ⋆ R) :
    (∃ R0, dm =⋆ Eq ((UInt32.ofBitVec x0).At p) ⋆ R0) ∧
    (∃ R1, dm =⋆ Eq ((UInt32.ofBitVec x1).At (p + 4#32)) ⋆ R1) ∧
    (∃ R2, dm =⋆ Eq ((UInt32.ofBitVec x2).At (p + 8#32)) ⋆ R2) ∧
    (∃ R3, dm =⋆ Eq ((UInt32.ofBitVec x3).At (p + 12#32)) ⋆ R3) := by
  have hU : WordsAt p [x0, x1, x2, x3] =
      Eq ((UInt32.ofBitVec x0).At p) ⋆
      (Eq ((UInt32.ofBitVec x1).At (p + 4#32)) ⋆
      (Eq ((UInt32.ofBitVec x2).At (p + 8#32)) ⋆
      (Eq ((UInt32.ofBitVec x3).At (p + 12#32)) ⋆ Eq (([] : List UInt8).At (p + 16#32))))) := by
    simp only [WordsAt, BitVec.add_assoc]; rfl
  rw [hU] at h
  exact ⟨⟨(Eq ((UInt32.ofBitVec x1).At (p + 4#32)) ⋆ Eq ((UInt32.ofBitVec x2).At (p + 8#32)) ⋆
      Eq ((UInt32.ofBitVec x3).At (p + 12#32)) ⋆ Eq (([] : List UInt8).At (p + 16#32))) ⋆ R,
      (congrFun (by ac_rfl) dm).mp h⟩,
    ⟨(Eq ((UInt32.ofBitVec x0).At p) ⋆ Eq ((UInt32.ofBitVec x2).At (p + 8#32)) ⋆
      Eq ((UInt32.ofBitVec x3).At (p + 12#32)) ⋆ Eq (([] : List UInt8).At (p + 16#32))) ⋆ R,
      (congrFun (by ac_rfl) dm).mp h⟩,
    ⟨(Eq ((UInt32.ofBitVec x0).At p) ⋆ Eq ((UInt32.ofBitVec x1).At (p + 4#32)) ⋆
      Eq ((UInt32.ofBitVec x3).At (p + 12#32)) ⋆ Eq (([] : List UInt8).At (p + 16#32))) ⋆ R,
      (congrFun (by ac_rfl) dm).mp h⟩,
    ⟨(Eq ((UInt32.ofBitVec x0).At p) ⋆ Eq ((UInt32.ofBitVec x1).At (p + 4#32)) ⋆
      Eq ((UInt32.ofBitVec x2).At (p + 8#32)) ⋆ Eq (([] : List UInt8).At (p + 16#32))) ⋆ R,
      (congrFun (by ac_rfl) dm).mp h⟩⟩

private theorem words8_read_at {dm : Mem 32} {p : BitVec 32}
    {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32}
    (h : Words8In dm p [b0, b1, b2, b3, b4, b5, b6, b7]) :
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b0).At p) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b1).At (p + 4#32)) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b2).At (p + 8#32)) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b3).At (p + 12#32)) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b4).At (p + 16#32)) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b5).At (p + 20#32)) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b6).At (p + 24#32)) ⋆ R) ∧
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec b7).At (p + 28#32)) ⋆ R) := by
  exact ⟨by simpa using h.2 0 (by decide), by simpa using h.2 1 (by decide),
    by simpa using h.2 2 (by decide), by simpa using h.2 3 (by decide),
    by simpa using h.2 4 (by decide), by simpa using h.2 5 (by decide),
    by simpa using h.2 6 (by decide), by simpa using h.2 7 (by decide)⟩

/-- **Full 4×8 Pass-Multiply `CoreIoExec` Lemma (`0x01dc .. 0x03e8`, both Core 2 & Core 3).** -/
private theorem c1cPassMul_j0_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {aPtr bPtr a0 a1 a2 a3 b0 w0 : BitVec 32} {wRest : List (BitVec 32)}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 238))
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (hwRL : wRest.length = 7)
    (ha1 : ks₀.data.regs.get .a1 = aPtr) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hAmem : ∃ Ra, ks₀.data.dmem =⋆ WordsAt aPtr [a0, a1, a2, a3] ⋆ Ra)
    (hB0 : ∃ Rb0, ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Rb0)
    (hfifo : (shared₀.fifos.get cid).entries = w0 :: wRest) :
    let (s0, t1_0, t2_0, x26_0, t0_0) := c1cStep0 a0 a1 a2 a3 b0 w0
    let pcs := ((((blockPcs 0#32 (2 * 238) feMulJ0Pre ++ [BitVec.ofNat 32 (2 * 250)]) ++
      blockPcs 0#32 (2 * 252) [(4, ⟨.SLTU .a5 .a4 .a3⟩)]) ++ [BitVec.ofNat 32 (2 * 254)]) ++
      blockPcs 0#32 (2 * 255) feMulJ0Post)
    ∃ (c5 : BioCoreState) (sh5 : BioSharedState) (ks5 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks c5 sh5 ([.fifoPop cid w0] ++ [.fifoPush cid s0]) pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c5 sh5 ks5 ∧
      ks5.pc = pcAt 0#32 (2 * 284) ∧ ks5.data.dmem = ks₀.data.dmem ∧
      ks5.data.regs.get .s0 = a0 ∧ ks5.data.regs.get .s1 = a1 ∧
      ks5.data.regs.get .gp = a2 ∧ ks5.data.regs.get .tp = a3 ∧
      ks5.data.regs.get .a2 = bPtr ∧ ks5.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks5.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧ ks5.data.regs.get .a1 = 2#32 ∧
      ks5.data.regs.get .t1 = t1_0 ∧ ks5.data.regs.get .t2 = t2_0 ∧
      ks5.data.regs.get .x26 = x26_0 ∧ ks5.data.regs.get .t0 = t0_0 ∧
      (sh5.fifos.get cid).entries = wRest ++ [s0] ∧
      (∀ f : FifoId, f ≠ cid → sh5.fifos.get f = shared₀.fifos.get f) ∧
      sh5.eventBits = shared₀.eventBits ∧ sh5.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh5 := by
  obtain ⟨cJ0Pre, cJ0Pop, cJ0Sltu, cJ0Push, cJ0Post, _⟩ := c23_feMulPass_chks cid hcid
  rcases hAmem with ⟨Ra, hAm⟩
  have ⟨⟨Ra0, hA0⟩, ⟨Ra1, hA1⟩, ⟨Ra2, hA2⟩, ⟨Ra3, hA3⟩⟩ := wordsAt4_in_of hAm
  rcases hB0 with ⟨Rb0, hB0⟩
  have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
    change x + 0#32 = x; exact BitVec.add_zero x
  have h4Eq : ∀ x : BitVec 32, x + (4 : Int64).toBitVec.setWidth 32 = x + 4#32 := fun _ => rfl
  have h8Eq : ∀ x : BitVec 32, x + (8 : Int64).toBitVec.setWidth 32 = x + 8#32 := fun _ => rfl
  have h12Eq : ∀ x : BitVec 32, x + (12 : Int64).toBitVec.setWidth 32 = x + 12#32 := fun _ => rfl
  rcases hp0 : c1cStep0 a0 a1 a2 a3 b0 w0 with ⟨s0, t1_0, t2_0, x26_0, t0_0⟩
  dsimp only
  let lo0 := a0 * b0
  let hi0 := rvMulhu a0 b0
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cJ0Pre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 250) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs =
        ((((((ks₀.data.regs.set .s0 a0).set .s1 a1).set .gp a2).set .tp a3).set .x27 b0).set
          .a3 lo0).set .ra hi0) (by
      unfold feMulJ0Pre
      refine sl_lw (v := a0) (by rw [ha1, h0Eq]; exact hA0) (by rw [ha1, h0Eq]; exact haAl)
        fun r1 hr1 => ?_
      refine sl_lw (v := a1) (by rw [hr1]; rget_simp; rw [ha1, h4Eq]; exact hA1)
        (by rw [hr1]; rget_simp; rw [ha1, h4Eq]; exact isAligned_w32_add haAl 4 (by decide))
        fun r2 hr2 => ?_
      refine sl_lw (v := a2) (by rw [hr2, hr1]; rget_simp; rw [ha1, h8Eq]; exact hA2)
        (by rw [hr2, hr1]; rget_simp; rw [ha1, h8Eq]; exact isAligned_w32_add haAl 8 (by decide))
        fun r3 hr3 => ?_
      refine sl_lw (v := a3) (by rw [hr3, hr2, hr1]; rget_simp; rw [ha1, h12Eq]; exact hA3)
        (by
          rw [hr3, hr2, hr1]; rget_simp; rw [ha1, h12Eq]; exact isAligned_w32_add haAl 12
            (by decide))
        fun r4 hr4 => ?_
      refine sl_lw (v := b0) (by rw [hr4, hr3, hr2, hr1]; rget_simp; rw [ha2, h0Eq]; exact hB0)
        (by rw [hr4, hr3, hr2, hr1]; rget_simp; rw [ha2, h0Eq]; exact hbAl) fun r5 hr5 => ?_
      refine sl_mul (v := lo0) (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r6 hr6 => ?_
      refine sl_mulhu (v := hi0)
        (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r7 hr7 => ?_
      refine execStraightLineCT_nil ⟨⟨rfl, rfl, by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hpc1c : c1.pc = BitVec.ofNat 32 (2 * 250) := corePc_of_rel_pcAt hR1 hpc1
  rcases step_popFifo_add hR1 hpc1c (Or.inr rfl) cJ0Pop (by decide) (by decide) (by decide)
    (by rw [hsh1f]; exact hfifo) with ⟨hE2', hR2⟩
  have hE2 := coreIoExec_single_of_forall hE2'
  let sh2 := { sh1 with fifos := sh1.fifos.set cid (sh1.fifos.get cid).pop.2 }
  let ks2 : MachineState 32 :=
    { data := { ks1.data with regs := ks1.data.regs.set .a4 (ks1.data.regs.get .a3 + w0) }
    , pc := pcAt 0#32 (2 * 250 + 4) }
  have ha3_1 : ks1.data.regs.get .a3 = lo0 := by rw [hr1]; rget_simp
  let s0v := lo0 + w0
  let c0a : BitVec 32 := if s0v.ult lo0 then 1#32 else 0#32
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; dsimp only [ks2]; rw [hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hr3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 rfl cJ0Sltu (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 254) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks2.data.regs.set .a5 c0a) (by
      refine sl_sltu (v := c0a) (by rget_simp; rw [ha3_1]) fun r1 hr1' => ?_
      refine execStraightLineCT_nil ⟨⟨rfl, by dsimp only [ks2]; exact hdm1, hr1'⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hpc3c : c3.pc = BitVec.ofNat 32 (2 * 254) := corePc_of_rel_pcAt hR3 hpc3
  have hf3ent : (sh3.fifos.get cid).entries = wRest := by
    rw [hsh3f]; dsimp only [sh2]; rw [Vec4.get_set_same, hsh1f]
    exact bioFifo_entries_pop hfifo
  rcases step_pushFifo hR3 hpc3c (Or.inl rfl) cJ0Push (by decide)
    (bioFifo_writable_of_len_lt8 (by rw [hf3ent, hwRL]; decide)) with ⟨hE4', hR4⟩
  have hE4 := coreIoExec_single_of_forall hE4'
  have ha4_3 : ks3.data.regs.get .a4 = s0v := by
    rw [hr3]; rget_simp; dsimp only [ks2]; rget_simp; rw [ha3_1]
  let sh4 :=
    { sh3 with
      fifos := sh3.fifos.set cid ((sh3.fifos.get cid).push (ks3.data.regs.get .a4)) }
  let ks4 : MachineState 32 := { ks3 with pc := pcAt 0#32 (2 * 254 + 2) }
  have hloc4 : BioLocalSramDom ks4.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; dsimp only [ks4]; rw [hdm3])
  have hp0E : s0 = s0v ∧ t1_0 = (c1cStep0 a0 a1 a2 a3 b0 w0).2.1 ∧
      t2_0 = (c1cStep0 a0 a1 a2 a3 b0 w0).2.2.1 ∧
      x26_0 = (c1cStep0 a0 a1 a2 a3 b0 w0).2.2.2.1 ∧
      t0_0 = (c1cStep0 a0 a1 a2 a3 b0 w0).2.2.2.2 := by
    rw [hp0];
      exact ⟨by dsimp only [c1cStep0] at hp0; exact (Prod.mk.inj hp0).1.symm, rfl, rfl, rfl, rfl⟩
  obtain ⟨c5, sh5, ks5, hE5, hR5,
    ⟨hpc5, hdm5, hs0_5, hs1_5, hgp_5, htp_5, ha2_5, hsp_5, ha0_5, ha1_5,
      ht1_5, ht2_5, hx26_5, ht0_5⟩, _, hoff5⟩ :=
    step_pureSL hR4 hloc4 rfl cJ0Post (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 284) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .s0 = a0 ∧ ms.data.regs.get .s1 = a1 ∧
      ms.data.regs.get .gp = a2 ∧ ms.data.regs.get .tp = a3 ∧
      ms.data.regs.get .a2 = bPtr ∧ ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ms.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧ ms.data.regs.get .a1 = 2#32 ∧
      ms.data.regs.get .t1 = t1_0 ∧ ms.data.regs.get .t2 = t2_0 ∧
      ms.data.regs.get .x26 = x26_0 ∧ ms.data.regs.get .t0 = t0_0) (by
      unfold feMulJ0Post
      have hbase4 : ks4.data.regs.get .ra = hi0 ∧ ks4.data.regs.get .a5 = c0a ∧
          ks4.data.regs.get .s0 = a0 ∧ ks4.data.regs.get .s1 = a1 ∧
          ks4.data.regs.get .gp = a2 ∧ ks4.data.regs.get .tp = a3 ∧
          ks4.data.regs.get .x27 = b0 ∧ ks4.data.regs.get .a2 = bPtr ∧
          ks4.data.regs.get .sp = ks₀.data.regs.get .sp ∧
          ks4.data.regs.get .a0 = ks₀.data.regs.get .a0 := by
        dsimp only [ks4]; rw [hr3]
        refine ⟨by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp; exact ha2,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp,
          by rget_simp; dsimp only [ks2]; rget_simp; rw [hr1]; rget_simp⟩
      let c0 := hi0 + c0a
      let t1a := a1 * b0; let h1 := rvMulhu a1 b0
      let c1a : BitVec 32 := if (t1a + c0).ult c0 then 1#32 else 0#32
      let t2a := a2 * b0; let h2 := rvMulhu a2 b0; let c1 := h1 + c1a
      let c2a : BitVec 32 := if (t2a + c1).ult c1 then 1#32 else 0#32
      let x26a := a3 * b0; let h3 := rvMulhu a3 b0; let c2 := h2 + c2a
      let c3a : BitVec 32 := if (x26a + c2).ult c2 then 1#32 else 0#32
      refine sl_add (v := c0) (by rw [hbase4.1, hbase4.2.1]) fun r1 hr1' => ?_
      refine sl_mul (v := t1a) (by rw [hr1']; rget_simp; rw [hbase4.2.2.2.1, hbase4.2.2.2.2.2.2.1])
        fun r2 hr2' => ?_
      refine sl_mulhu (v := h1)
        (by rw [hr2', hr1']; rget_simp; rw [hbase4.2.2.2.1, hbase4.2.2.2.2.2.2.1])
        fun r3 hr3' => ?_
      refine sl_add (v := t1_0)
        (by rw [hr3', hr2', hr1']; rget_simp; exact hp0E.2.1.symm) fun r4 hr4' => ?_
      refine sl_sltu (v := c1a)
        (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [hp0E.2.1]; rfl) fun r5 hr5' => ?_
      refine sl_mul (v := t2a) (by
        rw [hr5', hr4', hr3', hr2', hr1']
        rget_simp
        rw [hbase4.2.2.2.2.1, hbase4.2.2.2.2.2.2.1]) fun r6 hr6' => ?_
      refine sl_mulhu (v := h2) (by
        rw [hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp
        rw [hbase4.2.2.2.2.1, hbase4.2.2.2.2.2.2.1]) fun r7 hr7' => ?_
      refine sl_add (v := c1) (by rw [hr7', hr6', hr5', hr4', hr3']; rget_simp; rfl) fun r8 hr8' =>
        ?_
      refine sl_add (v := t2_0)
        (by rw [hr8', hr7', hr6']; rget_simp; exact hp0E.2.2.1.symm) fun r9 hr9' => ?_
      refine sl_sltu (v := c2a)
        (by rw [hr9', hr8']; rget_simp; rw [hp0E.2.2.1]; rfl) fun r10 hr10' => ?_
      refine sl_mul (v := x26a) (by
        rw [hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp; rw [hbase4.2.2.2.2.2.1, hbase4.2.2.2.2.2.2.1]) fun r11 hr11' => ?_
      refine sl_mulhu (v := h3) (by
        rw [hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp; rw [hbase4.2.2.2.2.2.1, hbase4.2.2.2.2.2.2.1]) fun r12 hr12' => ?_
      refine sl_add (v := c2)
        (by rw [hr12', hr11', hr10', hr9', hr8', hr7']; rget_simp; rfl) fun r13 hr13' => ?_
      refine sl_add (v := x26_0)
        (by rw [hr13', hr12', hr11']; rget_simp; exact hp0E.2.2.2.1.symm) fun r14 hr14' => ?_
      refine sl_sltu (v := c3a)
        (by rw [hr14', hr13']; rget_simp; rw [hp0E.2.2.2.1]; rfl) fun r15 hr15' => ?_
      refine sl_add (v := t0_0)
        (by rw [hr15', hr14', hr13', hr12']; rget_simp; exact hp0E.2.2.2.2.symm) fun r16 hr16' => ?_
      refine sl_addi (v := 2#32) (by rw [hr16', hr15', hr14', hr13', hr12', hr11', hr10', hr9',
        hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rfl) fun r17 hr17' => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun r18 hr18' => ?_
      have hKeep : ∀ r : Reg, r ≠ .ra → r ≠ .t1 → r ≠ .a4 → r ≠ .a5 → r ≠ .t2 →
          r ≠ .x26 → r ≠ .t0 → r ≠ .a1 → r ≠ .x0 → r18.get r = ks4.data.regs.get r :=
        fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
          rw [hr18', rf_ne _ h9, hr17', rf_ne _ h8, hr16', rf_ne _ h7, hr15', rf_ne _ h4,
            hr14', rf_ne _ h6, hr13', rf_ne _ h1, hr12', rf_ne _ h7, hr11', rf_ne _ h6,
            hr10', rf_ne _ h4, hr9', rf_ne _ h5, hr8', rf_ne _ h3, hr7', rf_ne _ h1,
            hr6', rf_ne _ h5, hr5', rf_ne _ h4, hr4', rf_ne _ h2, hr3', rf_ne _ h3,
            hr2', rf_ne _ h2, hr1', rf_ne _ h1]
      refine execStraightLineCT_nil ⟨⟨rfl, by dsimp only [ks4]; exact hdm3,
        by rw [hKeep .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.1],
        by rw [hKeep .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.2.1],
        by rw [hKeep .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.2.2.1],
        by rw [hKeep .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.2.2.2.1],
        by rw [hKeep .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.2.2.2.2.2.1],
        by rw [hKeep .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.2.2.2.2.2.2.1],
        by rw [hKeep .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hbase4.2.2.2.2.2.2.2.2.2],
        by rw [hr18', hr17']; rget_simp,
        by rw [hr18', hr17', hr16', hr15', hr14', hr13', hr12', hr11', hr10', hr9', hr8', hr7',
          hr6', hr5', hr4']; rget_simp,
        by rw [hr18', hr17', hr16', hr15', hr14', hr13', hr12', hr11', hr10', hr9']; rget_simp,
        by rw [hr18', hr17', hr16', hr15', hr14']; rget_simp,
        by rw [hr18', hr17', hr16']; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hc0 := coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL hE1 hE2) hE3) hE4) hE5
  rw [ha4_3, ← hp0E.1] at hc0
  have hoff05 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh5 := by
    refine bioOffDmemPreserved_trans'' (dm₁ := ks4.data.dmem)
      (by intro a; dsimp only [ks4]; rw [hdm3])
      (by dsimp only [sh4]; rw [hsh3fl]; dsimp only [sh2]; exact hsh1fl) ?_ hoff5
    refine bioOffDmemPreserved_trans'' (dm₁ := ks3.data.dmem)
      (by intro a; rw [hdm3]) (by rw [hsh3fl]; dsimp only [sh2]; exact hsh1fl) ?_
      (bioOffDmemPreserved_setFifo cid _ sh3 cid _)
    refine bioOffDmemPreserved_trans'' (dm₁ := ks2.data.dmem)
      (by intro a; dsimp only [ks2]; rw [hdm1]) (by dsimp only [sh2]; exact hsh1fl) ?_ hoff3
    exact bioOffDmemPreserved_trans'' (dm₁ := ks1.data.dmem)
      (by intro a; rw [hdm1]) hsh1fl hoff1 (bioOffDmemPreserved_setFifo cid _ sh1 cid _)
  exact ⟨c5, sh5, ks5, hc0, hR5, hpc5, hdm5, hs0_5, hs1_5, hgp_5, htp_5, ha2_5, hsp_5, ha0_5,
    ha1_5, ht1_5, ht2_5, hx26_5, ht0_5,
    by rw [hsh5f]; dsimp only [sh4]
       rw [Vec4.get_set_same, ha4_3, bioFifo_entries_push
         (by rw [hf3ent, hwRL]; decide), hf3ent, hp0E.1],
    fun f hf => by rw [hsh5f]; dsimp only [sh4]; rw [Vec4.get_set_of_ne _ hf.symm, hsh3f]
                   dsimp only [sh2]; rw [Vec4.get_set_of_ne _ hf.symm, hsh1f],
    by rw [hsh5e]; dsimp only [sh4]; rw [hsh3e]; dsimp only [sh2]; exact hsh1e,
    by rw [hsh5fl]; dsimp only [sh4]; rw [hsh3fl]; dsimp only [sh2]; exact hsh1fl, hoff05⟩

theorem c1cPassMul_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {aPtr bPtr a0 a1 a2 a3 : BitVec 32} {bs ws : List (BitVec 32)}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 238))
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (hbL : bs.length = 8) (hwL : ws.length = 8)
    (ha1 : ks₀.data.regs.get .a1 = aPtr) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hAmem : ∃ Ra, ks₀.data.dmem =⋆ WordsAt aPtr [a0, a1, a2, a3] ⋆ Ra)
    (hBmem : Words8In ks₀.data.dmem bPtr bs)
    (hfifo : (shared₀.fifos.get cid).entries = ws) :
    let (s8, c4) := c1cPassMul a0 a1 a2 a3 bs ws
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1cPassMulPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          (c1cPassMulOps cid ws s8) c1cPassMulPcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 500) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks'.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧
      ks'.data.regs.get .a2 = bPtr ∧
      ks'.data.regs.get .t0 = c4.getD 0 0#32 ∧
      ks'.data.regs.get .t1 = c4.getD 1 0#32 ∧
      ks'.data.regs.get .t2 = c4.getD 2 0#32 ∧
      ks'.data.regs.get .x26 = c4.getD 3 0#32 ∧
      (shared'.fifos.get cid).entries = s8 ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  match bs, hbL, ws, hwL with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _, [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    obtain ⟨_, _, _, _, _,
      cS1Pre, cS1Pop, cS1Mid, cS1Push, cS1Post,
      cS2Pre, cS2Pop, cS2Mid, cS2Push, cS2Post,
      cS3Pre, cS3Pop, cS3Mid, cS3Push, cS3Post,
      cDec, cBeq,
      cS4Pre, cS4Pop, cS4Mid, cS4Push, cS4Post,
      cAdd16, cJmp, cSub16⟩ := c23_feMulPass_chks cid hcid
    have ⟨⟨Rb0, hB0⟩, ⟨Rb1, hB1⟩, ⟨Rb2, hB2⟩, ⟨Rb3, hB3⟩,
          ⟨Rb4, hB4⟩, ⟨Rb5, hB5⟩, ⟨Rb6, hB6⟩, ⟨Rb7, hB7⟩⟩ := words8_read_at hBmem
    rcases hp0 : c1cStep0 a0 a1 a2 a3 b0 w0 with ⟨s0, t1_0, t2_0, x26_0, t0_0⟩
    rcases hp1 : c1cStep a0 a1 a2 a3 b1 w1 t1_0 t2_0 x26_0 t0_0 with ⟨s1, t2_1, x26_1, t0_1, t1_1⟩
    rcases hp2 : c1cStep a0 a1 a2 a3 b2 w2 t2_1 x26_1 t0_1 t1_1 with ⟨s2, x26_2, t0_2, t1_2, t2_2⟩
    rcases hp3 : c1cStep a0 a1 a2 a3 b3 w3 x26_2 t0_2 t1_2 t2_2 with ⟨s3, t0_3, t1_3, t2_3, x26_3⟩
    rcases hp4 : c1cStep a0 a1 a2 a3 b4 w4 t0_3 t1_3 t2_3 x26_3 with ⟨s4, t1_4, t2_4, x26_4, t0_4⟩
    rcases hp5 : c1cStep a0 a1 a2 a3 b5 w5 t1_4 t2_4 x26_4 t0_4 with ⟨s5, t2_5, x26_5, t0_5, t1_5⟩
    rcases hp6 : c1cStep a0 a1 a2 a3 b6 w6 t2_5 x26_5 t0_5 t1_5 with ⟨s6, x26_6, t0_6, t1_6, t2_6⟩
    rcases hp7 : c1cStep a0 a1 a2 a3 b7 w7 x26_6 t0_6 t1_6 t2_6 with ⟨s7, t0_7, t1_7, t2_7, x26_7⟩
    have hPM : c1cPassMul a0 a1 a2 a3 [b0, b1, b2, b3, b4, b5, b6, b7]
        [w0, w1, w2, w3, w4, w5, w6, w7] =
        ([s0, s1, s2, s3, s4, s5, s6, s7], [t0_7, t1_7, t2_7, x26_7]) := by
      simp only [c1cPassMul, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    rw [hPM]
    dsimp only
    have hj0 :=
      c1cPassMul_j0_io hcid hrel₀ hlocal₀ hpc₀ haAl hbAl rfl ha1 ha2 hAmem ⟨Rb0, hB0⟩ hfifo
    rw [hp0] at hj0
    obtain ⟨c5, sh5, ks5, hc0, hR5, hpc5, hdm5, hs0_5, hs1_5, hgp_5, htp_5, ha2_5, hsp_5, ha0_5,
      ha1_5, ht1_5, ht2_5, hx26_5, ht0_5, hf5ent, hsh5fo, hsh5e, hsh5fl, hoff05⟩ := hj0
    have hloc5 : BioLocalSramDom ks5.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm5])
    -- j = 1, 2, 3 (iter 1)
    have hst1 := c1cStep_io hR5 hloc5 hpc5 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (isAligned_w32_add hbAl 4 (by decide)) (by decide)
      cS1Pre cS1Pop cS1Mid cS1Push cS1Post
      hs0_5 hs1_5 hgp_5 htp_5 ha2_5 ht1_5 ht2_5 hx26_5 ht0_5 (hdm5 ▸ hB1) hf5ent (by simp)
    rw [hp1] at hst1
    obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hdm6, hs0_6, hs1_6, hgp_6, htp_6, ha2_6, hsp_6, ha0_6,
      ha1_6, ht2_6, hx26_6, ht0_6, ht1_6, hf6, hf6o, hev6, hfl6, _, hoff6⟩ := hst1
    have hloc6 : BioLocalSramDom ks6.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm6, hdm5])
    have hst2 := c1cStep_io hR6 hloc6 hpc6 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (isAligned_w32_add hbAl 8 (by decide)) (by decide)
      cS2Pre cS2Pop cS2Mid cS2Push cS2Post
      hs0_6 hs1_6 hgp_6 htp_6 ha2_6 ht2_6 hx26_6 ht0_6 ht1_6
      (by rw [hdm6, hdm5]; exact hB2) hf6 (by simp)
    rw [hp2] at hst2
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hdm7, hs0_7, hs1_7, hgp_7, htp_7, ha2_7, hsp_7, ha0_7,
      ha1_7, hx26_7, ht0_7, ht1_7, ht2_7, hf7, hf7o, hev7, hfl7, _, hoff7⟩ := hst2
    have hloc7 : BioLocalSramDom ks7.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm7, hdm6, hdm5])
    have hst3 := c1cStep_io hR7 hloc7 hpc7 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      (isAligned_w32_add hbAl 12 (by decide)) (by decide)
      cS3Pre cS3Pop cS3Mid cS3Push cS3Post
      hs0_7 hs1_7 hgp_7 htp_7 ha2_7 hx26_7 ht0_7 ht1_7 ht2_7
      (by rw [hdm7, hdm6, hdm5]; exact hB3) hf7 (by simp)
    rw [hp3] at hst3
    obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hdm8, hs0_8, hs1_8, hgp_8, htp_8, ha2_8, hsp_8, ha0_8,
      ha1_8, ht0_8, ht1_8, ht2_8, hx26_8, hf8, hf8o, hev8, hfl8, _, hoff8⟩ := hst3
    have hloc8 : BioLocalSramDom ks8.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm8, hdm7, hdm6, hdm5])
    obtain ⟨c8a, sh8a, ks8a, hE8a, hR8a, ⟨hpc8a, hdm8a, hr8a⟩, _, hoff8a⟩ :=
      step_pureSL hR8 hloc8 hpc8 cDec (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 442) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = ks8.data.regs.set .a1 1#32) (by
        refine sl_addi (v := 1#32) (by rw [ha1_8, ha1_7, ha1_6, ha1_5]; decide) fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨rfl, by rw [hdm8, hdm7, hdm6, hdm5], hr1'⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh8af, hsh8ae, hsh8afl⟩ := coreIoExec_comm_nil hE8a
    have hloc8a : BioLocalSramDom ks8a.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm8a])
    obtain ⟨c8b, sh8b, ks8b, hE8b, hR8b, hpc8b, hd8b, _, hoff8b⟩ :=
      step_pureBeq hR8a hloc8a hpc8a cBeq (tgtOff := 2 * 498) (by decide) (by decide)
    have ⟨hsh8bf, hsh8be, hsh8bfl⟩ := coreIoExec_comm_nil hE8b
    have hpc8b' : ks8b.pc = pcAt 0#32 (2 * 444) := by
      rw [hpc8b, hr8a]; rget_simp; rfl
    have hloc8b : BioLocalSramDom ks8b.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd8b, hdm8a])
    have hst4 := c1cStep_io (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (bPtr := bPtr)
      (v0 := t0_3) (v1 := t1_3) (v2 := t2_3) (v3 := x26_3)
      hR8b hloc8b hpc8b' (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
      (isAligned_w32_add hbAl 16 (by decide)) (by decide)
      cS4Pre cS4Pop cS4Mid cS4Push cS4Post
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact hs0_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact hs1_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact hgp_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact htp_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact ha2_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact ht0_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact ht1_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact ht2_8)
      (by rw [hd8b, hr8a, rf_ne _ (by decide)]; exact hx26_8)
      (by rw [hd8b, hdm8a]; exact hB4) (by rw [hsh8bf, hsh8af]; exact hf8) (by simp)
    rw [hp4] at hst4
    obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hdm9, hs0_9, hs1_9, hgp_9, htp_9, ha2_9, hsp_9, ha0_9,
      ha1_9, ht1_9, ht2_9, hx26_9, ht0_9, hf9, hf9o, hev9, hfl9, _, hoff9⟩ := hst4
    have hloc9 : BioLocalSramDom ks9.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm9, hd8b, hdm8a])
    obtain ⟨c9a, sh9a, ks9a, hE9a, hR9a, ⟨hpc9a, hdm9a, hr9a⟩, _, hoff9a⟩ :=
      step_pureSL hR9 hloc9 hpc9 cAdd16 (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 497) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = ks9.data.regs.set .a2 (bPtr + 16#32)) (by
        refine sl_addi (v := bPtr + 16#32) (by rw [ha2_9]; rfl) fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨rfl, by rw [hdm9, hd8b, hdm8a], hr1'⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh9af, hsh9ae, hsh9afl⟩ := coreIoExec_comm_nil hE9a
    have hloc9a : BioLocalSramDom ks9a.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm9a])
    obtain ⟨c9b, sh9b, ks9b, hE9b, hR9b, hpc9b, hr9b, hdm9b, _, hoff9b⟩ :=
      step_pureJal hR9a hloc9a hpc9a cJmp (tgtOff := 2 * 284) (by decide) (by decide)
    have ⟨hsh9bf, hsh9be, hsh9bfl⟩ := coreIoExec_comm_nil hE9b
    rw [RegFile.set_x0] at hr9b
    have hloc9b : BioLocalSramDom ks9b.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm9b, hdm9a])
    have hb16Al : isAligned .W32 (bPtr + 16#32) = true := isAligned_w32_add hbAl 16 (by decide)
    have hst5 := c1cStep_io (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (bPtr := bPtr + 16#32)
      (v0 := t1_4) (v1 := t2_4) (v2 := x26_4) (v3 := t0_4)
      hR9b hloc9b hpc9b (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (isAligned_w32_add hb16Al 4 (by decide)) (by decide)
      cS1Pre cS1Pop cS1Mid cS1Push cS1Post
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact hs0_9)
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact hs1_9)
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact hgp_9)
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact htp_9)
      (by rw [hr9b, hr9a, RegFile.get_set_same _ (by decide)])
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact ht1_9)
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact ht2_9)
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact hx26_9)
      (by rw [hr9b, hr9a, rf_ne _ (by decide)]; exact ht0_9)
      (by rw [hdm9b, hdm9a, BitVec.add_assoc]; exact hB5)
      (by rw [hsh9bf, hsh9af]; exact hf9) (by simp)
    rw [hp5] at hst5
    obtain ⟨c10, sh10, ks10, hE10, hR10, hpc10, hdm10, hs0_10, hs1_10, hgp_10, htp_10, ha2_10,
      hsp_10, ha0_10, ha1_10, ht2_10, hx26_10, ht0_10, ht1_10, hf10, hf10o, hev10, hfl10, _,
        hoff10⟩ := hst5
    have hloc10 : BioLocalSramDom ks10.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm10, hdm9b, hdm9a])
    have hst6 := c1cStep_io hR10 hloc10 hpc10 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (isAligned_w32_add hb16Al 8 (by decide)) (by decide)
      cS2Pre cS2Pop cS2Mid cS2Push cS2Post
      hs0_10 hs1_10 hgp_10 htp_10 ha2_10 ht2_10 hx26_10 ht0_10 ht1_10
      (by rw [hdm10, hdm9b, hdm9a, BitVec.add_assoc]; exact hB6) hf10 (by simp)
    rw [hp6] at hst6
    obtain ⟨c11, sh11, ks11, hE11, hR11, hpc11, hdm11, hs0_11, hs1_11, hgp_11, htp_11, ha2_11,
      hsp_11, ha0_11, ha1_11, hx26_11, ht0_11, ht1_11, ht2_11, hf11, hf11o, hev11, hfl11, _,
        hoff11⟩ := hst6
    have hloc11 : BioLocalSramDom ks11.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm11, hdm10, hdm9b, hdm9a])
    have hst7 := c1cStep_io hR11 hloc11 hpc11 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      (isAligned_w32_add hb16Al 12 (by decide)) (by decide)
      cS3Pre cS3Pop cS3Mid cS3Push cS3Post
      hs0_11 hs1_11 hgp_11 htp_11 ha2_11 hx26_11 ht0_11 ht1_11 ht2_11
      (by rw [hdm11, hdm10, hdm9b, hdm9a, BitVec.add_assoc]; exact hB7) hf11 (by simp)
    rw [hp7] at hst7
    obtain ⟨c12, sh12, ks12, hE12, hR12, hpc12, hdm12, hs0_12, hs1_12, hgp_12, htp_12, ha2_12,
      hsp_12, ha0_12, ha1_12, ht0_12, ht1_12, ht2_12, hx26_12, hf12, hf12o, hev12, hfl12, _,
        hoff12⟩ := hst7
    have hloc12 : BioLocalSramDom ks12.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm12, hdm11, hdm10, hdm9b, hdm9a])
    have ha1_12eq : ks12.data.regs.get .a1 = 1#32 := by
      rw [ha1_12, ha1_11, ha1_10, hr9b, hr9a]; rget_simp; rw [ha1_9, hd8b, hr8a]; rget_simp
    obtain ⟨c13, sh13, ks13, hE13, hR13, ⟨hpc13, hdm13, hr13⟩, _, hoff13⟩ :=
      step_pureSL hR12 hloc12 hpc12 cDec (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 442) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = ks12.data.regs.set .a1 0#32) (by
        refine sl_addi (v := 0#32) (by rw [ha1_12eq]; decide) fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨rfl, by rw [hdm12, hdm11, hdm10, hdm9b, hdm9a], hr1'⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
    have hloc13 : BioLocalSramDom ks13.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm13])
    obtain ⟨c14, sh14, ks14, hE14, hR14, hpc14, hd14, _, hoff14⟩ :=
      step_pureBeq hR13 hloc13 hpc13 cBeq (tgtOff := 2 * 498) (by decide) (by decide)
    have ⟨hsh14f, hsh14e, hsh14fl⟩ := coreIoExec_comm_nil hE14
    have hpc14' : ks14.pc = pcAt 0#32 (2 * 498) := by rw [hpc14, hr13]; rget_simp; rfl
    have hloc14 : BioLocalSramDom ks14.data.dmem :=
      bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd14, hdm13])
    obtain ⟨c15, sh15, ks15, hE15, hR15, ⟨hpc15, hdm15, hr15⟩, _, hoff15⟩ :=
      step_pureSL hR14 hloc14 hpc14' cSub16 (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 500) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = ks14.data.regs.set .a2 bPtr) (by
        refine sl_addi (v := bPtr) (by
          change ks14.data.regs.get .a2 + _ = bPtr
          rw [hd14, hr13, rf_ne _ (by decide), ha2_12, BitVec.add_assoc]
          have : (16#32 + (-16 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0#32 := by decide
          rw [this, BitVec.add_zero]) fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨rfl, by change ks14.data.dmem = _; rw [hd14, hdm13], hr1'⟩,
          ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh15f, hsh15e, hsh15fl⟩ := coreIoExec_comm_nil hE15
    have hExec : ∀ clks : List (BitVec 30), clks.length = c1cPassMulPcs.length →
        CoreIoExec cid core₀ shared₀ clks c15 sh15
          (c1cPassMulOps cid [w0, w1, w2, w3, w4, w5, w6, w7] [s0, s1, s2, s3, s4, s5, s6, s7])
          c1cPassMulPcs := by
      have hc1 := coreIoExec_chain hc0 hE6
      have hc2 := coreIoExec_chain hc1 hE7
      have hc3 := coreIoExec_chain hc2 hE8
      have hc4 := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR hc3 hE8a) hE8b) hE9
      have hc5 :=
        coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR hc4 hE9a) hE9b) hE10
      have hc6 := coreIoExec_chain hc5 hE11
      have hc7 := coreIoExec_chain hc6 hE12
      have hc8 :=
        coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hc7 hE13) hE14) hE15
      have hPcs : ((((blockPcs 0#32 (2 * 238) feMulJ0Pre ++ [BitVec.ofNat 32 (2 * 250)]) ++
          blockPcs 0#32 (2 * 252) [(4, ⟨.SLTU .a5 .a4 .a3⟩)]) ++ [BitVec.ofNat 32 (2 * 254)]) ++
          blockPcs 0#32 (2 * 255) feMulJ0Post) ++
          c1cStepPcs 284 ++ c1cStepPcs 336 ++ c1cStepPcs 388 ++
          blockPcs 0#32 (2 * 440) [(4, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩)] ++
            [BitVec.ofNat 32 (2 * 442)] ++
          c1cStepPcs 444 ++
          blockPcs 0#32 (2 * 496) [(2, ⟨.ADDI .a2 .a2 (.int64 16)⟩)] ++
            [BitVec.ofNat 32 (2 * 497)] ++
          c1cStepPcs 284 ++ c1cStepPcs 336 ++ c1cStepPcs 388 ++
          blockPcs 0#32 (2 * 440) [(4, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩)] ++
            [BitVec.ofNat 32 (2 * 442)] ++
          blockPcs 0#32 (2 * 498) [(4, ⟨.ADDI .a2 .a2 (.int64 (-16))⟩)] = c1cPassMulPcs := by
        simp only [c1cPassMulPcs, blockPcs, List.append_assoc, List.cons_append, List.nil_append,
          BitVec.zero_add]
      have hOps : (((((((([.fifoPop cid w0] ++ [.fifoPush cid s0]) ++
          [.fifoPop cid w1, .fifoPush cid s1]) ++ [.fifoPop cid w2, .fifoPush cid s2]) ++
          [.fifoPop cid w3, .fifoPush cid s3]) ++ [.fifoPop cid w4, .fifoPush cid s4]) ++
          [.fifoPop cid w5, .fifoPush cid s5]) ++ [.fifoPop cid w6, .fifoPush cid s6]) ++
          [.fifoPop cid w7, .fifoPush cid s7]) =
          c1cPassMulOps cid [w0, w1, w2, w3, w4, w5, w6, w7]
            [s0, s1, s2, s3, s4, s5, s6, s7] := rfl
      intro clks hlen
      rw [← hOps]
      exact coreIoExec_castPcs (hc8 clks (by rw [hPcs]; exact hlen)) hPcs
    have hfl_chain : sh5.filter = shared₀.filter ∧ sh8b.filter = shared₀.filter ∧
        sh9b.filter = shared₀.filter ∧ sh14.filter = shared₀.filter := by
      have h2 : sh8b.filter = shared₀.filter := by
        rw [hsh8bfl, hsh8afl, hfl8, hfl7, hfl6, hsh5fl]
      have h3 : sh9b.filter = shared₀.filter := by rw [hsh9bfl, hsh9afl, hfl9, h2]
      have h4 : sh14.filter = shared₀.filter := by rw [hsh14fl, hsh13fl, hfl12, hfl11, hfl10, h3]
      exact ⟨hsh5fl, h2, h3, h4⟩
    refine ⟨c15, sh15, ks15, hExec, hR15, hpc15, hdm15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, (fun _ => by rw [hdm15]), ?_⟩
    · rw [hr15]; rget_simp; rw [hd14, hr13]; rget_simp
      rw [hsp_12, hsp_11, hsp_10, hr9b, hr9a]; rget_simp
      rw [hsp_9, hd8b, hr8a]; rget_simp; rw [hsp_8, hsp_7, hsp_6, hsp_5]
    · rw [hr15]; rget_simp; rw [hd14, hr13]; rget_simp
      rw [ha0_12, ha0_11, ha0_10, hr9b, hr9a]; rget_simp
      rw [ha0_9, hd8b, hr8a]; rget_simp; rw [ha0_8, ha0_7, ha0_6, ha0_5]
    · rw [hr15]; rget_simp
    · rw [hr15]; rget_simp; rw [hd14, hr13]; rget_simp; exact ht0_12
    · rw [hr15]; rget_simp; rw [hd14, hr13]; rget_simp; exact ht1_12
    · rw [hr15]; rget_simp; rw [hd14, hr13]; rget_simp; exact ht2_12
    · rw [hr15]; rget_simp; rw [hd14, hr13]; rget_simp; exact hx26_12
    · rw [hsh15f, hsh14f, hsh13f, hf12]; rfl
    · intro f hf
      rw [hsh15f, hsh14f, hsh13f, hf12o f hf, hf11o f hf, hf10o f hf, hsh9bf, hsh9af,
        hf9o f hf, hsh8bf, hsh8af, hf8o f hf, hf7o f hf, hf6o f hf, hsh5fo f hf]
    · rw [hsh15e, hsh14e, hsh13e, hev12, hev11, hev10, hsh9be, hsh9ae, hev9,
        hsh8be, hsh8ae, hev8, hev7, hev6, hsh5e]
    · rw [hsh15fl, hfl_chain.2.2.2]
    · refine bioOffDmemPreserved_trans'' (dm₁ := ks14.data.dmem)
        (by intro a; rw [hd14, hdm13]) hfl_chain.2.2.2 ?_ hoff15
      refine bioOffDmemPreserved_trans'' (dm₁ := ks13.data.dmem)
        (by intro a; rw [hdm13]) (by rw [hsh13fl, hfl12, hfl11, hfl10, hfl_chain.2.2.1]) ?_ hoff14
      refine bioOffDmemPreserved_trans'' (dm₁ := ks12.data.dmem)
        (by intro a; rw [hdm12, hdm11, hdm10, hdm9b, hdm9a])
        (by rw [hfl12, hfl11, hfl10, hfl_chain.2.2.1]) ?_ hoff13
      refine bioOffDmemPreserved_trans'' (dm₁ := ks11.data.dmem)
        (by intro a; rw [hdm11, hdm10, hdm9b, hdm9a])
        (by rw [hfl11, hfl10, hfl_chain.2.2.1]) ?_ hoff12
      refine bioOffDmemPreserved_trans'' (dm₁ := ks10.data.dmem)
        (by intro a; rw [hdm10, hdm9b, hdm9a]) (by rw [hfl10, hfl_chain.2.2.1]) ?_ hoff11
      refine bioOffDmemPreserved_trans'' (dm₁ := ks9b.data.dmem)
        (by intro a; rw [hdm9b, hdm9a]) hfl_chain.2.2.1 ?_ hoff10
      refine bioOffDmemPreserved_trans'' (dm₁ := ks9a.data.dmem)
        (by intro a; rw [hdm9a]) (by rw [hsh9afl, hfl9, hfl_chain.2.1]) ?_ hoff9b
      refine bioOffDmemPreserved_trans'' (dm₁ := ks9.data.dmem)
        (by intro a; rw [hdm9, hd8b, hdm8a]) (by rw [hfl9, hfl_chain.2.1]) ?_ hoff9a
      refine bioOffDmemPreserved_trans'' (dm₁ := ks8b.data.dmem)
        (by intro a; rw [hd8b, hdm8a]) hfl_chain.2.1 ?_ hoff9
      refine bioOffDmemPreserved_trans'' (dm₁ := ks8a.data.dmem)
        (by intro a; rw [hdm8a]) (by rw [hsh8afl, hfl8, hfl7, hfl6, hfl_chain.1]) ?_ hoff8b
      refine bioOffDmemPreserved_trans'' (dm₁ := ks8.data.dmem)
        (by intro a; rw [hdm8, hdm7, hdm6, hdm5]) (by rw [hfl8, hfl7, hfl6, hfl_chain.1]) ?_ hoff8a
      refine bioOffDmemPreserved_trans'' (dm₁ := ks7.data.dmem)
        (by intro a; rw [hdm7, hdm6, hdm5]) (by rw [hfl7, hfl6, hfl_chain.1]) ?_ hoff8
      refine bioOffDmemPreserved_trans'' (dm₁ := ks6.data.dmem)
        (by intro a; rw [hdm6, hdm5]) (by rw [hfl6, hfl_chain.1]) ?_ hoff7
      exact bioOffDmemPreserved_trans'' (dm₁ := ks5.data.dmem)
        (by intro a; rw [hdm5]) hfl_chain.1 hoff05 hoff6

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
