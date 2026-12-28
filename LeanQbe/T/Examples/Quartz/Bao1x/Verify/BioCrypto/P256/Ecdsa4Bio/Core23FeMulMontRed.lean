/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FeMulStep
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 4-Limb P-256 MontRed (`Ecdsa4Bio.Core23FeMulMontRed`)

1-to-1 `CoreIoExec` proof of `.Lc1c_jdone` (`0x03e8 .. 0x04f0`, 4-limb P-256 Montgomery reduction)
for BOTH Core 2 (`fid = 2`, `x18`) and Core 3 (`fid = 3`, `x19`), factored into low (`L0..L7`) and
high (`L8..L11`) halves matching `Core23FeMulMath.montRed4Words`.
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

private theorem rf_ne'' (rf : RegFile 32) {rd rs : Reg} {v : BitVec 32} (h : rs ≠ rd) :
    (rf.set rd v).get rs = rf.get rs :=
  RegFile.get_set_of_ne rf h.symm v

private theorem pcAt_eq {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

noncomputable def mr4L4Mid (qReg : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a4 .a3 qReg⟩), (2, ⟨.ADD .a3 .a3 .ra⟩) ]

noncomputable def mr4L4Post : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .ra .a3 .ra⟩), (4, ⟨.ADD .ra .ra .a4⟩) ]

noncomputable def mr4L6Mid : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a4 .a3 .tp⟩), (4, ⟨.ADD .a3 .a3 .s0⟩), (4, ⟨.SLTU .a5 .a3 .s0⟩)
  , (2, ⟨.ADD .a4 .a4 .a5⟩), (2, ⟨.ADD .a3 .a3 .ra⟩), (4, ⟨.SLTU .ra .a3 .ra⟩) ]

noncomputable def mr4L7Body : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x27 .a3 .s0⟩), (4, ⟨.SLTU .a5 .a3 .s0⟩), (4, ⟨.XORI .a5 .a5 (.int64 1)⟩)
  , (4, ⟨.ADD .x27 .x27 .s1⟩), (4, ⟨.SLTU .a4 .x27 .s1⟩), (2, ⟨.ADD .a5 .a5 .a4⟩)
  , (2, ⟨.ADD .x27 .x27 .ra⟩), (4, ⟨.SLTU .ra .x27 .ra⟩), (4, ⟨.XORI .a3 .s1 (.int64 (-1))⟩) ]

noncomputable def mr4L8Body : List (Nat × Instr) :=
  [ (2, ⟨.ADD .ra .ra .a5⟩), (2, ⟨.ADD .ra .ra .a0⟩), (2, ⟨.ADD .t0 .t0 .ra⟩)
  , (4, ⟨.SLTU .ra .t0 .ra⟩), (4, ⟨.ADD .t0 .t0 .a3⟩), (4, ⟨.SLTU .a4 .t0 .a3⟩)
  , (2, ⟨.ADD .ra .ra .a4⟩), (2, ⟨.ADD .t0 .t0 .gp⟩), (4, ⟨.SLTU .a4 .t0 .gp⟩)
  , (2, ⟨.ADD .ra .ra .a4⟩), (2, ⟨.ADD .t0 .t0 .s0⟩), (4, ⟨.SLTU .a4 .t0 .s0⟩)
  , (4, ⟨.XORI .a3 .gp (.int64 (-1))⟩) ]

noncomputable def mr4L9Body : List (Nat × Instr) :=
  [ (2, ⟨.ADD .ra .ra .a4⟩), (4, ⟨.ADD .t1 .t1 .ra⟩), (4, ⟨.SLTU .ra .t1 .ra⟩)
  , (4, ⟨.ADD .t1 .t1 .a3⟩), (4, ⟨.SLTU .a4 .t1 .a3⟩), (2, ⟨.ADD .ra .ra .a4⟩)
  , (2, ⟨.ADD .t1 .t1 .tp⟩), (4, ⟨.SLTU .a4 .t1 .tp⟩), (2, ⟨.ADD .ra .ra .a4⟩)
  , (2, ⟨.ADD .t1 .t1 .s1⟩), (4, ⟨.SLTU .a4 .t1 .s1⟩), (4, ⟨.XORI .a3 .tp (.int64 (-1))⟩) ]

noncomputable def mr4L10Body : List (Nat × Instr) :=
  [ (2, ⟨.ADD .ra .ra .a4⟩), (4, ⟨.ADD .t2 .t2 .ra⟩), (4, ⟨.SLTU .ra .t2 .ra⟩)
  , (4, ⟨.ADD .t2 .t2 .a3⟩), (4, ⟨.SLTU .a4 .t2 .a3⟩), (2, ⟨.ADD .ra .ra .a4⟩)
  , (2, ⟨.ADD .t2 .t2 .gp⟩), (4, ⟨.SLTU .a4 .t2 .gp⟩) ]

noncomputable def mr4L11Pre : List (Nat × Instr) :=
  [ (2, ⟨.ADD .ra .ra .a4⟩), (4, ⟨.ADD .x26 .x26 .ra⟩), (4, ⟨.SLTU .ra .x26 .ra⟩)
  , (4, ⟨.ADD .x26 .x26 .tp⟩), (4, ⟨.SLTU .a4 .x26 .tp⟩), (4, ⟨.SLTIU .a5 .x26 (.int64 1)⟩)
  , (2, ⟨.ADD .ra .ra .a4⟩), (2, ⟨.ADDI .x26 .x26 (.int64 (-1))⟩) ]

noncomputable def mr4L11Post : List (Nat × Instr) :=
  [ (2, ⟨.LW .a1 ⟨.sp, .int64 8⟩⟩), (4, ⟨.SUB .a0 .ra .a5⟩) ]

noncomputable def montRed4L05Pcs : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * 500), BitVec.ofNat 32 (2 * 501), BitVec.ofNat 32 (2 * 502)
  , BitVec.ofNat 32 (2 * 504), BitVec.ofNat 32 (2 * 506)
  , BitVec.ofNat 32 (2 * 508) ] ++ blockPcs 0#32 (2 * 510) (mr4L4Mid .s1) ++
  [ BitVec.ofNat 32 (2 * 513) ] ++ blockPcs 0#32 (2 * 514) mr4L4Post ++
  [ BitVec.ofNat 32 (2 * 518) ] ++ blockPcs 0#32 (2 * 520) (mr4L4Mid .gp) ++
  [ BitVec.ofNat 32 (2 * 523) ] ++ blockPcs 0#32 (2 * 524) mr4L4Post

noncomputable def montRed4L67Pcs : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * 528) ] ++ blockPcs 0#32 (2 * 530) mr4L6Mid ++
  [ BitVec.ofNat 32 (2 * 540), BitVec.ofNat 32 (2 * 541), BitVec.ofNat 32 (2 * 542) ] ++
  blockPcs 0#32 (2 * 544) mr4L7Body ++ [ BitVec.ofNat 32 (2 * 560) ]

noncomputable def montRed4LoPcs : List (BitVec 32) := montRed4L05Pcs ++ montRed4L67Pcs

noncomputable def montRed4HiPcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 561) mr4L8Body ++ [ BitVec.ofNat 32 (2 * 580) ] ++
  blockPcs 0#32 (2 * 581) mr4L9Body ++ [ BitVec.ofNat 32 (2 * 600) ] ++
  blockPcs 0#32 (2 * 601) mr4L10Body ++ [ BitVec.ofNat 32 (2 * 614) ] ++
  blockPcs 0#32 (2 * 615) mr4L11Pre ++ [ BitVec.ofNat 32 (2 * 628) ] ++
  blockPcs 0#32 (2 * 629) mr4L11Post

noncomputable def montRed4Pcs : List (BitVec 32) := montRed4LoPcs ++ montRed4HiPcs

noncomputable def montRed4Ops (fid : FifoId) (s8 w8 : List (BitVec 32)) : List BioIoOp :=
  [ .fifoPop fid (s8.getD 0 0#32), .fifoPop fid (s8.getD 1 0#32)
  , .fifoPop fid (s8.getD 2 0#32), .fifoPop fid (s8.getD 3 0#32)
  , .fifoPop fid (s8.getD 4 0#32), .fifoPush fid (w8.getD 0 0#32)
  , .fifoPop fid (s8.getD 5 0#32), .fifoPush fid (w8.getD 1 0#32)
  , .fifoPop fid (s8.getD 6 0#32), .fifoPush fid (w8.getD 2 0#32)
  , .fifoPop fid (s8.getD 7 0#32), .fifoPush fid (w8.getD 3 0#32)
  , .fifoPush fid (w8.getD 4 0#32), .fifoPush fid (w8.getD 5 0#32)
  , .fifoPush fid (w8.getD 6 0#32), .fifoPush fid (w8.getD 7 0#32) ]

private theorem c23_mr4_lo_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkBioInsnAt (c23TextWords cid) 500 2 (.ADD .s0 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 501 2 (.ADD .s1 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 502 4 (.ADDI .gp (fifoReg cid) (.int64 0)) = true ∧
    checkBioInsnAt (c23TextWords cid) 504 4 (.ADD .tp .s0 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 506)
      [(4, ⟨.SLTU .ra .tp .s0⟩)] = true ∧
    checkBioInsnAt (c23TextWords cid) 508 4 (.ADD .a3 .s1 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 510) (mr4L4Mid .s1) = true ∧
    checkBioInsnAt (c23TextWords cid) 513 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 514) mr4L4Post = true ∧
    checkBioInsnAt (c23TextWords cid) 518 4 (.ADD .a3 .gp (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 520) (mr4L4Mid .gp) = true ∧
    checkBioInsnAt (c23TextWords cid) 523 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 524) mr4L4Post = true ∧
    checkBioInsnAt (c23TextWords cid) 528 4 (.ADD .a3 .tp (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 530) mr4L6Mid = true ∧
    checkBioInsnAt (c23TextWords cid) 540 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 541)
      [(2, ⟨.ADD .ra .ra .a4⟩)] = true ∧
    checkBioInsnAt (c23TextWords cid) 542 4 (.ADDI .a3 (fifoReg cid) (.int64 0)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 544) mr4L7Body = true ∧
    checkBioInsnAt (c23TextWords cid) 560 2 (.ADD (fifoReg cid) .x0 .x27) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem c23_mr4_hi_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 561) mr4L8Body = true ∧
    checkBioInsnAt (c23TextWords cid) 580 2 (.ADD (fifoReg cid) .x0 .t0) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 581) mr4L9Body = true ∧
    checkBioInsnAt (c23TextWords cid) 600 2 (.ADD (fifoReg cid) .x0 .t1) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 601) mr4L10Body = true ∧
    checkBioInsnAt (c23TextWords cid) 614 2 (.ADD (fifoReg cid) .x0 .t2) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 615) mr4L11Pre = true ∧
    checkBioInsnAt (c23TextWords cid) 628 2 (.ADD (fifoReg cid) .x0 .x26) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 629) mr4L11Post = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem mr4Add2_limb_io {cid : CoreId} {h0 : Nat} {qReg : Reg}
    {qv sv rv : BitVec 32} {fRest : List (BitVec 32)}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hqReg : qReg = .s1 ∨ qReg = .gp)
    (hPopChk : checkBioInsnAt (c23TextWords cid) h0 4 (.ADD .a3 qReg (fifoReg cid)) = true)
    (hMidChk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 2))
      (mr4L4Mid qReg) = true)
    (hPushChk : checkBioInsnAt (c23TextWords cid) (h0 + 5) 2 (.ADD (fifoReg cid) .x0 .a3) = true)
    (hPostChk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 6))
      mr4L4Post = true)
    (hq : ks₀.data.regs.get qReg = qv) (hra : ks₀.data.regs.get .ra = rv)
    (hfifo : (shared₀.fifos.get cid).entries = sv :: fRest)
    (hfLen : fRest.length < 8) :
    let (wv, ra') := mr4Add2 qv sv rv
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length =
          ([BitVec.ofNat 32 (2 * h0)] ++ blockPcs 0#32 (2 * (h0 + 2)) (mr4L4Mid qReg) ++
           [BitVec.ofNat 32 (2 * (h0 + 5))] ++ blockPcs 0#32 (2 * (h0 + 6)) mr4L4Post).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPop cid sv, .fifoPush cid wv]
          ([BitVec.ofNat 32 (2 * h0)] ++ blockPcs 0#32 (2 * (h0 + 2)) (mr4L4Mid qReg) ++
           [BitVec.ofNat 32 (2 * (h0 + 5))] ++ blockPcs 0#32 (2 * (h0 + 6)) mr4L4Post)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (h0 + 10)) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .ra = ra' ∧
      (∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .ra → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (shared'.fifos.get cid).entries = fRest ++ [wv] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hqLt : qReg.toNat < 16 := by rcases hqReg with rfl | rfl <;> decide
  have hqNe : qReg ≠ .a3 ∧ qReg ≠ .a4 := by rcases hqReg with rfl | rfl <;> decide
  have hpc0c : core₀.pc = BitVec.ofNat 32 (2 * h0) := corePc_of_rel_pcAt hrel₀ hpc₀
  rcases step_popFifo_add hrel₀ hpc0c (Or.inr rfl) hPopChk hqLt (by decide) (by decide) hfifo
    with ⟨hE1', hR1⟩
  have hE1 := coreIoExec_single_of_forall hE1'
  let sh1 := { shared₀ with fifos := shared₀.fifos.set cid (shared₀.fifos.get cid).pop.2 }
  let ks1 : MachineState 32 :=
    { data := { ks₀.data with regs := ks₀.data.regs.set .a3 (ks₀.data.regs.get qReg + sv) }
    , pc := pcAt 0#32 (2 * h0 + 4) }
  have hpc1 : ks1.pc = pcAt 0#32 (2 * (h0 + 2)) := by
    dsimp only [ks1]; rw [show 2 * h0 + 4 = 2 * (h0 + 2) by omega]
  let s1v := qv + sv
  let c1v : BitVec 32 := if s1v.ult qv then 1#32 else 0#32
  let wv := s1v + rv
  let c2v : BitVec 32 := if wv.ult rv then 1#32 else 0#32
  let ra' := c2v + c1v
  obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, hr2⟩, _, hoff2⟩ :=
    step_pureSL hR1 hlocal₀ hpc1 hMidChk (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 5)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks1.data.regs.set .a4 c1v).set .a3 wv) (by
      unfold mr4L4Mid
      have ha3_1 : ks1.data.regs.get .a3 = s1v := by dsimp only [ks1]; rget_simp; rw [hq]
      have hq_1 : ks1.data.regs.get qReg = qv := by dsimp only [ks1]; rw [rf_ne'' _ hqNe.1, hq]
      have hra_1 : ks1.data.regs.get .ra = rv := by dsimp only [ks1]; rget_simp; exact hra
      refine sl_sltu (v := c1v) (by rw [ha3_1, hq_1]) fun r1 hr1' => ?_
      refine sl_add (v := wv) (by rw [hr1']; rget_simp; rw [hq, hra]) fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨by rw [show 2 * (h0 + 2) + 4 + 2 = 2 * (h0 + 5) by omega],
        rfl, by rw [hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hpc2c : c2.pc = BitVec.ofNat 32 (2 * (h0 + 5)) := corePc_of_rel_pcAt hR2 hpc2
  have hf2ent : (sh2.fifos.get cid).entries = fRest := by
    rw [hsh2f]; dsimp only [sh1]; rw [Vec4.get_set_same]; exact bioFifo_entries_pop hfifo
  rcases step_pushFifo hR2 hpc2c (Or.inl rfl) hPushChk (by decide)
    (bioFifo_writable_of_len_lt8 (by rw [hf2ent]; exact hfLen)) with ⟨hE3', hR3⟩
  have hE3 := coreIoExec_single_of_forall hE3'
  have ha3_2 : ks2.data.regs.get .a3 = wv := by rw [hr2]; rget_simp
  let sh3 :=
    { sh2 with
      fifos := sh2.fifos.set cid ((sh2.fifos.get cid).push (ks2.data.regs.get .a3)) }
  let ks3 : MachineState 32 := { ks2 with pc := pcAt 0#32 (2 * (h0 + 5) + 2) }
  have hpc3 : ks3.pc = pcAt 0#32 (2 * (h0 + 6)) := by
    dsimp only [ks3]; rw [show 2 * (h0 + 5) + 2 = 2 * (h0 + 6) by omega]
  have hloc3 : BioLocalSramDom ks3.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; dsimp only [ks3]; rw [hdm2])
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hr4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 hpc3 hPostChk (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (h0 + 10)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks3.data.regs.set .ra c2v).set .ra ra') (by
      unfold mr4L4Post
      have ha3_3 : ks3.data.regs.get .a3 = wv := ha3_2
      have ha4_3 : ks3.data.regs.get .a4 = c1v := by dsimp only [ks3]; rw [hr2]; rget_simp
      have hra_3 : ks3.data.regs.get .ra = rv := by
        dsimp only [ks3]; rw [hr2]; rget_simp; dsimp only [ks1]; rget_simp; exact hra
      refine sl_sltu (v := c2v) (by rw [ha3_3, hra_3]) fun r1 hr1' => ?_
      refine sl_add (v := ra') (by rw [hr1']; rget_simp; rw [ha4_3]) fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨by rw [show 2 * (h0 + 6) + 4 + 4 = 2 * (h0 + 10) by omega],
        by dsimp only [ks3]; exact hdm2, by rw [hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hExec := coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain_nilR hE1 hE2) hE3) hE4
  rw [ha3_2] at hExec
  refine ⟨c4, sh4, ks4, fun clks hlen => by
      simpa [List.append_assoc] using hExec clks (by simpa [List.append_assoc] using hlen),
    hR4, hpc4, hdm4, by rw [hr4]; rget_simp; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r ha3 ha4 hra'
    rw [hr4, rf_ne'' _ hra', rf_ne'' _ hra']; dsimp only [ks3]
    rw [hr2, rf_ne'' _ ha3, rf_ne'' _ ha4]; dsimp only [ks1]; rw [rf_ne'' _ ha3]
  · rw [hsh4f]; dsimp only [sh3]
    rw [Vec4.get_set_same, ha3_2, bioFifo_entries_push (by rw [hf2ent]; exact hfLen), hf2ent]
  · intro f hf
    rw [hsh4f]; dsimp only [sh3]; rw [Vec4.get_set_of_ne _ hf.symm, hsh2f]
    dsimp only [sh1]; rw [Vec4.get_set_of_ne _ hf.symm]
  · rw [hsh4e]; dsimp only [sh3]; exact hsh2e
  · rw [hsh4fl]; dsimp only [sh3]; exact hsh2fl
  · refine bioOffDmemPreserved_trans'' (dm₁ := ks3.data.dmem)
      (by intro a; dsimp only [ks3]; rw [hdm2]) (by dsimp only [sh3]; exact hsh2fl) ?_ hoff4
    refine bioOffDmemPreserved_trans'' (dm₁ := ks2.data.dmem)
      (by intro a; rw [hdm2]) hsh2fl
      (bioOffDmemPreserved_trans'' (dm₁ := ks1.data.dmem) (by intro a; rfl) rfl
        (bioOffDmemPreserved_setFifo cid _ shared₀ cid ((shared₀.fifos.get cid).pop.2)) hoff2)
      (bioOffDmemPreserved_setFifo cid _ sh2 cid ((sh2.fifos.get cid).push (ks2.data.regs.get .a3)))

/-- Low L0..L5 (`0x03e8 .. 0x0420`) of 4-limb P-256 MontRed. -/
private theorem montRed4_l05_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 500))
    (hfifo : (shared₀.fifos.get cid).entries = [s0, s1, s2, s3, s4, s5, s6, s7]) :
    let q3 := s0 + s3
    let ra3 : BitVec 32 := if q3.ult s0 then 1#32 else 0#32
    let (w0, ra4) := mr4Add2 s1 s4 ra3
    let (w1, ra5) := mr4Add2 s2 s5 ra4
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = montRed4L05Pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [ .fifoPop cid s0, .fifoPop cid s1, .fifoPop cid s2, .fifoPop cid s3
          , .fifoPop cid s4, .fifoPush cid w0, .fifoPop cid s5, .fifoPush cid w1 ] montRed4L05Pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 528) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .s0 = s0 ∧ ks'.data.regs.get .s1 = s1 ∧
      ks'.data.regs.get .gp = s2 ∧ ks'.data.regs.get .tp = q3 ∧
      ks'.data.regs.get .ra = ra5 ∧
      (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .tp → r ≠ .a3 → r ≠ .a4 → r ≠ .ra →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (shared'.fifos.get cid).entries = [s6, s7, w0, w1] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  let q3 := s0 + s3
  let ra3 : BitVec 32 := if q3.ult s0 then 1#32 else 0#32
  rcases hmr4 : mr4Add2 s1 s4 ra3 with ⟨w0, ra4⟩
  rcases hmr5 : mr4Add2 s2 s5 ra4 with ⟨w1, ra5⟩
  dsimp only
  rw [hmr4, hmr5]
  dsimp only
  obtain ⟨cP0, cP1, cP2, cP3, cSltu3, cL4Pop, cL4Mid, cL4Push, cL4Post,
    cL5Pop, cL5Mid, cL5Push, cL5Post, _, _, _, _, _, _, _⟩ := c23_mr4_lo_chks cid hcid
  obtain ⟨c1, sh1, ks1, hE0, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hoff1⟩ :=
    step_popFifo_add_ex hrel₀ hpc₀ (Or.inl rfl) cP0 (by decide) (by decide) (by decide) hfifo
  obtain ⟨c2, sh2, ks2, hE1, hR2, hpc2, hr2, hdm2, hf2, _, hf2o, hev2, hfl2, hoff2⟩ :=
    step_popFifo_add_ex hR1 (hpc1.trans (pcAt_eq rfl)) (Or.inl rfl) cP1 (by decide) (by decide)
      (by decide) hf1
  obtain ⟨c3, sh3, ks3, hE2, hR3, hpc3, hr3, hdm3, hf3, _, hf3o, hev3, hfl3, hoff3⟩ :=
    step_popFifo_addi_ex hR2 (hpc2.trans (pcAt_eq rfl)) cP2 (by decide) (by decide) hf2
  obtain ⟨c4, sh4, ks4, hE3, hR4, hpc4, hr4, hdm4, hf4, _, hf4o, hev4, hfl4, hoff4⟩ :=
    step_popFifo_add_ex hR3 (hpc3.trans (pcAt_eq rfl)) (Or.inr rfl) cP3 (by decide) (by decide)
      (by decide) hf3
  have hs0_3 : ks3.data.regs.get .s0 = s0 := by rw [hr3, hr2, hr1]; rget_simp
  have hs1_3 : ks3.data.regs.get .s1 = s1 := by rw [hr3, hr2]; rget_simp
  have hgp_3 : ks3.data.regs.get .gp = s2 := by rw [hr3]; rget_simp
  have hloc4 : BioLocalSramDom ks4.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm4, hdm3, hdm2, hdm1])
  obtain ⟨c5, sh5, ks5, hE4, hR5, ⟨hpc5, hdm5, hr5⟩, _, hoff5⟩ :=
    step_pureSL hR4 hloc4 (hpc4.trans (pcAt_eq rfl)) cSltu3 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 508) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks4.data.regs.set .ra ra3) (by
      refine sl_sltu (v := ra3) (by rw [hr4]; rget_simp; rw [hs0_3]) fun r1 hr1' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, by rw [hdm4, hdm3, hdm2, hdm1], hr1'⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE4
  have hf5 : (sh5.fifos.get cid).entries = [s4, s5, s6, s7] := by rw [hsh5f]; exact hf4
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm5])
  have hst4 := mr4Add2_limb_io (qv := s1) (rv := ra3) hR5 hloc5 hpc5 (Or.inl rfl)
    cL4Pop cL4Mid cL4Push cL4Post
    (by rw [hr5]; rget_simp; rw [hr4]; rget_simp; exact hs1_3)
    (by rw [hr5]; rget_simp) hf5 (by simp)
  rw [hmr4] at hst4
  obtain ⟨c6, sh6, ks6, hE5, hR6, hpc6, hdm6, hra6, h6Oth, hf6, hf6o, hev6, hfl6, hoff6⟩ := hst4
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm6, hdm5])
  have hst5 := mr4Add2_limb_io (qv := s2) (rv :=
    ra4) hR6 hloc6 (hpc6.trans (pcAt_eq rfl)) (Or.inr rfl)
    cL5Pop cL5Mid cL5Push cL5Post
    (by rw [h6Oth .gp (by decide) (by decide) (by decide), hr5]; rget_simp
        rw [hr4]; rget_simp; exact hgp_3)
    hra6 hf6 (by simp)
  rw [hmr5] at hst5
  obtain ⟨c7, sh7, ks7, hE6, hR7, hpc7, hdm7, hra7, h7Oth, hf7, hf7o, hev7, hfl7, hoff7⟩ := hst5
  have hExec : ∀ clks : List (BitVec 30), clks.length = montRed4L05Pcs.length →
      CoreIoExec cid core₀ shared₀ clks c7 sh7
        [ .fifoPop cid s0, .fifoPop cid s1, .fifoPop cid s2, .fifoPop cid s3
        , .fifoPop cid s4, .fifoPush cid w0, .fifoPop cid s5, .fifoPush cid w1 ] montRed4L05Pcs :=
          by
    have h04 :=
      coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain
      (coreIoExec_chain hE0 hE1) hE2) hE3) hE4
    have h06 := coreIoExec_chain (coreIoExec_chain h04 hE5) hE6
    have hPcs : (((([BitVec.ofNat 32 (2 * 500)] ++ [BitVec.ofNat 32 (2 * 501)]) ++
        [BitVec.ofNat 32 (2 * 502)]) ++ [BitVec.ofNat 32 (2 * 504)]) ++
        blockPcs 0#32 (2 * 506) [(4, ⟨.SLTU .ra .tp .s0⟩)]) ++
        ([BitVec.ofNat 32 (2 * 508)] ++ blockPcs 0#32 (2 * 510) (mr4L4Mid .s1) ++
          [BitVec.ofNat 32 (2 * 513)] ++ blockPcs 0#32 (2 * 514) mr4L4Post) ++
        ([BitVec.ofNat 32 (2 * 518)] ++ blockPcs 0#32 (2 * 520) (mr4L4Mid .gp) ++
          [BitVec.ofNat 32 (2 * 523)] ++ blockPcs 0#32 (2 * 524) mr4L4Post) =
        montRed4L05Pcs := by
      have h506 : blockPcs 0#32 (2 * 506) [(4,
        ⟨.SLTU .ra .tp .s0⟩)] = [BitVec.ofNat 32 (2 * 506)] := by
        simp only [blockPcs, BitVec.zero_add]
      rw [h506]
      simp only [montRed4L05Pcs, List.append_assoc, List.cons_append, List.nil_append]
    intro clks hlen
    exact coreIoExec_castPcs (h06 clks (by rw [hPcs]; exact hlen)) hPcs
  have hfl4' : sh4.filter = shared₀.filter := by rw [hfl4, hfl3, hfl2, hfl1]
  refine ⟨c7, sh7, ks7, hExec, hR7, hpc7.trans (pcAt_eq rfl), hdm7.trans (hdm6.trans hdm5),
    by rw [h7Oth .s0 (by decide) (by decide) (by decide), h6Oth .s0 (by decide) (by decide)
        (by decide),
        hr5]; rget_simp; rw [hr4]; rget_simp; exact hs0_3,
    by rw [h7Oth .s1 (by decide) (by decide) (by decide), h6Oth .s1 (by decide) (by decide)
        (by decide),
        hr5]; rget_simp; rw [hr4]; rget_simp; exact hs1_3,
    by rw [h7Oth .gp (by decide) (by decide) (by decide), h6Oth .gp (by decide) (by decide)
        (by decide),
        hr5]; rget_simp; rw [hr4]; rget_simp; exact hgp_3,
    by rw [h7Oth .tp (by decide) (by decide) (by decide), h6Oth .tp (by decide) (by decide)
        (by decide),
        hr5]; rget_simp; rw [hr4]; rget_simp; rw [hs0_3],
    hra7,
    fun r n1 n2 n3 n4 n5 n6 n7 => by
      rw [h7Oth r n5 n6 n7, h6Oth r n5 n6 n7, hr5, rf_ne'' _ n7, hr4, rf_ne'' _ n4,
        hr3, rf_ne'' _ n3, hr2, rf_ne'' _ n2, hr1, rf_ne'' _ n1],
    hf7,
    fun f hf => by rw [hf7o f hf, hf6o f hf, hsh5f, hf4o f hf, hf3o f hf, hf2o f hf, hf1o f hf],
    by rw [hev7, hev6, hsh5e, hev4, hev3, hev2, hev1],
    by rw [hfl7, hfl6, hsh5fl, hfl4'], ?_⟩
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
  have h04 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh4 :=
    htr (hdm3.trans (hdm2.trans hdm1)) (by rw [hfl3, hfl2, hfl1])
      (htr (hdm2.trans hdm1) (by rw [hfl2, hfl1]) (htr hdm1 hfl1 hoff1 hoff2) hoff3) hoff4
  exact htr (hdm6.trans hdm5) (by rw [hfl6, hsh5fl, hfl4'])
    (htr hdm5
      (by
        rw [hsh5fl,
          hfl4']) (htr (hdm4.trans (hdm3.trans (hdm2.trans hdm1))) hfl4' h04 hoff5) hoff6) hoff7

/-- Low L6..L7 (`0x0420 .. 0x0462`) of 4-limb P-256 MontRed. -/
private theorem montRed4_l67_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {s0 s1 s2 q3 s6 s7 w0 w1 ra5 : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 528))
    (hs0 : ks₀.data.regs.get .s0 = s0) (hs1 : ks₀.data.regs.get .s1 = s1)
    (hgp : ks₀.data.regs.get .gp = s2) (htp : ks₀.data.regs.get .tp = q3)
    (hra : ks₀.data.regs.get .ra = ra5)
    (hfifo : (shared₀.fifos.get cid).entries = [s6, s7, w0, w1]) :
    let (w2, ra6) := mr4Add3 q3 s6 s0 ra5
    let d7 := s7 - s0
    let c7a' : BitVec 32 := (if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32
    let s7b := d7 + s1
    let c7ab := c7a' + (if s7b.ult s1 then 1#32 else 0#32)
    let w3 := s7b + ra6
    let c7c : BitVec 32 := if w3.ult ra6 then 1#32 else 0#32
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = montRed4L67Pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [ .fifoPop cid s6, .fifoPush cid w2, .fifoPop cid s7, .fifoPush cid w3 ] montRed4L67Pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 561) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .s0 = s0 ∧ ks'.data.regs.get .s1 = s1 ∧
      ks'.data.regs.get .gp = s2 ∧ ks'.data.regs.get .tp = q3 ∧
      ks'.data.regs.get .ra = c7c ∧ ks'.data.regs.get .a5 = c7ab ∧
      ks'.data.regs.get .a3 = s1 ^^^ 0xffffffff#32 ∧
      (∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (shared'.fifos.get cid).entries = [w0, w1, w2, w3] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  rcases hmr6 : mr4Add3 q3 s6 s0 ra5 with ⟨w2, ra6⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cL6Pop, cL6Mid, cL6Push, cL6Post,
    cL7Pop, cL7Body, cL7Push⟩ := c23_mr4_lo_chks cid hcid
  obtain ⟨c8, sh8, ks8, hE7, hR8, hpc8, hr8, hdm8, hf8, _, hf8o, hev8, hfl8, hoff8⟩ :=
    step_popFifo_add_ex hrel₀ hpc₀ (Or.inr rfl) cL6Pop (by decide) (by decide) (by decide) hfifo
  have hloc8 : BioLocalSramDom ks8.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm8])
  let s6a := q3 + s6; let c6a : BitVec 32 := if s6a.ult q3 then 1#32 else 0#32
  let s6b := s6a + s0; let c6b : BitVec 32 := if s6b.ult s0 then 1#32 else 0#32
  let c6ab := c6a + c6b; let w2' := s6b + ra5
  let c6c : BitVec 32 := if w2'.ult ra5 then 1#32 else 0#32
  have hmr6E : w2 = w2' ∧ ra6 = c6c + c6ab := by
    dsimp only [mr4Add3] at hmr6; exact ⟨(Prod.mk.inj hmr6).1.symm, (Prod.mk.inj hmr6).2.symm⟩
  obtain ⟨c9, sh9, ks9, hE8, hR9, ⟨hpc9, hdm9, hr9⟩, _, hoff9⟩ :=
    step_pureSL hR8 hloc8 (hpc8.trans (pcAt_eq rfl)) cL6Mid (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 540) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (((((ks8.data.regs.set .a4 c6a).set .a3 s6b).set .a5 c6b).set .a4 c6ab).set
        .a3 w2).set .ra c6c) (by
      unfold mr4L6Mid
      have ha3_8 : ks8.data.regs.get .a3 = s6a := by rw [hr8]; rget_simp; rw [htp]
      have htp_8 : ks8.data.regs.get .tp = q3 := by rw [hr8]; rget_simp; exact htp
      have hs0_8 : ks8.data.regs.get .s0 = s0 := by rw [hr8]; rget_simp; exact hs0
      have hra_8 : ks8.data.regs.get .ra = ra5 := by rw [hr8]; rget_simp; exact hra
      refine sl_sltu (v := c6a) (by rw [ha3_8, htp_8]) fun r1 hr1' => ?_
      refine sl_add (v := s6b) (by rw [hr1']; rget_simp; rw [ha3_8, hs0_8]) fun r2 hr2' => ?_
      refine sl_sltu (v := c6b) (by rw [hr2', hr1']; rget_simp; rw [hs0_8]) fun r3 hr3' => ?_
      refine sl_add (v := c6ab) (by rw [hr3', hr2', hr1']; rget_simp; rfl) fun r4 hr4' => ?_
      refine sl_add (v := w2) (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [hra_8, hmr6E.1])
        fun r5 hr5' => ?_
      refine sl_sltu (v := c6c)
        (by rw [hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hra_8, hmr6E.1])
        fun r6 hr6' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, hdm8,
        by rw [hr6', hr5', hr4', hr3', hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE8
  have hf9 : (sh9.fifos.get cid).entries = [s7, w0, w1] := by rw [hsh9f]; exact hf8
  obtain ⟨c10, sh10, ks10, hE9, hR10, hpc10, hd10, hf10, hf10o, hev10, hfl10, hoff10⟩ :=
    step_pushFifo_ex (v := w2) hR9 hpc9 (Or.inl rfl) cL6Push (by decide)
      (by rw [hr9]; rget_simp) hf9 (by simp)
  have hloc10 : BioLocalSramDom ks10.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd10, hdm9])
  obtain ⟨c11, sh11, ks11, hE10, hR11, ⟨hpc11, hdm11, hr11⟩, _, hoff11⟩ :=
    step_pureSL hR10 hloc10 (hpc10.trans (pcAt_eq rfl)) cL6Post (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 542) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks10.data.regs.set .ra ra6) (by
      refine sl_add (v := ra6) (by
        change ks10.data.regs.get .ra + ks10.data.regs.get .a4 = ra6
        rw [hd10, hr9]; rget_simp; exact hmr6E.2.symm)
        fun r1 hr1' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl,
        by change ks10.data.dmem = _; rw [hd10, hdm9], hr1'⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE10
  have hf11 : (sh11.fifos.get cid).entries = [s7, w0, w1, w2] := by rw [hsh11f]; exact hf10
  obtain ⟨c12, sh12, ks12, hE11, hR12, hpc12, hr12, hdm12, hf12, _, hf12o, hev12, hfl12, hoff12⟩ :=
    step_popFifo_addi_ex hR11 hpc11 cL7Pop (by decide) (by decide) hf11
  have hloc12 : BioLocalSramDom ks12.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm12, hdm11])
  have hR12Keep : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
      ks12.data.regs.get r = ks₀.data.regs.get r := fun r n1 n2 n3 n4 => by
    rw [hr12, rf_ne'' _ n1, hr11, rf_ne'' _ n4, hd10, hr9, rf_ne'' _ n4, rf_ne'' _ n1, rf_ne'' _ n2,
      rf_ne'' _ n3, rf_ne'' _ n1, rf_ne'' _ n2, hr8, rf_ne'' _ n1]
  let d7 := s7 - s0; let c7a : BitVec 32 := if s7.ult s0 then 1#32 else 0#32
  let c7a' := c7a ^^^ 1#32; let s7b := d7 + s1
  let c7b : BitVec 32 := if s7b.ult s1 then 1#32 else 0#32; let c7ab := c7a' + c7b
  let w3 := s7b + ra6; let c7c : BitVec 32 := if w3.ult ra6 then 1#32 else 0#32
  let nq1 := s1 ^^^ 0xffffffff#32
  obtain ⟨c13, sh13, ks13, hE12, hR13, ⟨hpc13, hdm13, hr13⟩, _, hoff13⟩ :=
    step_pureSL hR12 hloc12 (hpc12.trans (pcAt_eq rfl)) cL7Body (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 560) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ((((((((ks12.data.regs.set .x27 d7).set .a5 c7a).set .a5 c7a').set
        .x27 s7b).set .a4 c7b).set .a5 c7ab).set .x27 w3).set .ra c7c).set .a3 nq1) (by
      unfold mr4L7Body
      have ha3_12 : ks12.data.regs.get .a3 = s7 := by rw [hr12]; rget_simp
      have hs0_12 : ks12.data.regs.get .s0 = s0 := by
        rw [hR12Keep .s0 (by decide) (by decide)
        (by decide) (by decide), hs0]
      have hs1_12 : ks12.data.regs.get .s1 = s1 := by
        rw [hR12Keep .s1 (by decide) (by decide)
        (by decide) (by decide), hs1]
      have hra_12 : ks12.data.regs.get .ra = ra6 := by rw [hr12]; rget_simp; rw [hr11]; rget_simp
      refine sl_sub (v := d7) (by rw [ha3_12, hs0_12]) fun r1 hr1' => ?_
      refine sl_sltu (v := c7a) (by rw [hr1']; rget_simp; rw [ha3_12, hs0_12]) fun r2 hr2' => ?_
      refine sl_xori (v := c7a') (by rw [hr2']; rget_simp; rfl) fun r3 hr3' => ?_
      refine sl_add (v := s7b) (by rw [hr3', hr2', hr1']; rget_simp; rw [hs1_12]) fun r4 hr4' => ?_
      refine sl_sltu (v := c7b)
        (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [hs1_12]) fun r5 hr5' => ?_
      refine sl_add (v := c7ab) (by rw [hr5', hr4', hr3']; rget_simp; rfl) fun r6 hr6' => ?_
      refine sl_add (v := w3)
        (by rw [hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hra_12]) fun r7 hr7' => ?_
      refine sl_sltu (v := c7c)
        (by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hra_12]) fun r8 hr8' => ?_
      refine sl_xori (v := nq1)
        (by rw [hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hs1_12]; rfl)
        fun r9 hr9' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, by rw [hdm12, hdm11],
        by rw [hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE12
  have hf13 : (sh13.fifos.get cid).entries = [w0, w1, w2] := by rw [hsh13f]; exact hf12
  obtain ⟨c14, sh14, ks14, hE13, hR14, hpc14, hd14, hf14, hf14o, hev14, hfl14, hoff14⟩ :=
    step_pushFifo_ex (v := w3) hR13 hpc13 (Or.inl rfl) cL7Push (by decide)
      (by rw [hr13]; rget_simp) hf13 (by simp)
  have hR14Keep : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
      ks14.data.regs.get r = ks₀.data.regs.get r := fun r n1 n2 n3 n4 n5 => by
    rw [hd14, hr13, rf_ne'' _ n1, rf_ne'' _ n4, rf_ne'' _ n5, rf_ne'' _ n3, rf_ne'' _ n2,
      rf_ne'' _ n5, rf_ne'' _ n3, rf_ne'' _ n3, rf_ne'' _ n5]
    exact hR12Keep r n1 n2 n3 n4
  have hExec : ∀ clks : List (BitVec 30), clks.length = montRed4L67Pcs.length →
      CoreIoExec cid core₀ shared₀ clks c14 sh14
        [ .fifoPop cid s6, .fifoPush cid w2, .fifoPop cid s7, .fifoPush cid w3 ] montRed4L67Pcs :=
          by
    have h09 := coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain_nilR hE7 hE8) hE9) hE10
    have h13 := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain h09 hE11) hE12) hE13
    have hPcs : (([BitVec.ofNat 32 (2 * 528)] ++ blockPcs 0#32 (2 * 530) mr4L6Mid) ++
        [BitVec.ofNat 32 (2 * 540)] ++ blockPcs 0#32 (2 * 541) [(2, ⟨.ADD .ra .ra .a4⟩)] ++
        [BitVec.ofNat 32 (2 * 542)] ++ blockPcs 0#32 (2 * 544) mr4L7Body) ++
        [BitVec.ofNat 32 (2 * 560)] = montRed4L67Pcs := by
      have h541 : blockPcs 0#32 (2 * 541) [(2,
        ⟨.ADD .ra .ra .a4⟩)] = [BitVec.ofNat 32 (2 * 541)] := by
        simp only [blockPcs, BitVec.zero_add]
      rw [h541]; simp only [montRed4L67Pcs, List.append_assoc, List.cons_append, List.nil_append]
    intro clks hlen
    exact coreIoExec_castPcs (h13 clks (by rw [hPcs]; exact hlen)) hPcs
  have hfl11' : sh11.filter = shared₀.filter := by rw [hsh11fl, hfl10, hsh9fl, hfl8]
  refine ⟨c14, sh14, ks14, hExec, hR14, hpc14.trans (pcAt_eq rfl), by rw [hd14, hdm13],
    by rw [hR14Keep .s0 (by decide) (by decide) (by decide) (by decide) (by decide), hs0],
    by rw [hR14Keep .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hs1],
    by rw [hR14Keep .gp (by decide) (by decide) (by decide) (by decide) (by decide), hgp],
    by rw [hR14Keep .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp],
    by rw [hd14, hr13]; rget_simp; rfl,
    by rw [hd14, hr13]; rget_simp; rfl,
    by rw [hd14, hr13]; rget_simp; rfl,
    hR14Keep, hf14,
    fun f hf => by rw [hf14o f hf, hsh13f, hf12o f hf, hsh11f, hf10o f hf, hsh9f, hf8o f hf],
    by rw [hev14, hsh13e, hev12, hsh11e, hev10, hsh9e, hev8],
    by rw [hfl14, hsh13fl, hfl12, hfl11'], ?_⟩
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
  have h09 := htr hdm8 hfl8 hoff8 hoff9
  have h11 := htr (by rw [hd10, hdm9]) (by rw [hfl10, hsh9fl, hfl8]) (htr hdm9
    (by rw [hsh9fl, hfl8]) h09 hoff10) hoff11
  have h13 := htr (by rw [hdm12, hdm11])
    (by rw [hfl12, hfl11']) (htr hdm11 hfl11' h11 hoff12) hoff13
  exact htr hdm13 (by rw [hsh13fl, hfl12, hfl11']) h13 hoff14

/-- High half (`L8..L11`, `0x0462 .. 0x04f0`) of 4-limb P-256 MontRed. -/
private theorem montRed4_hi_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp bPtr a1Saved s0 s1 s2 q3 t0 t1 t2 x26 w8 c7c c7ab w0 w1 w2 w3 : BitVec 32}
    {Rstk : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 561))
    (hspAl : isAligned .W32 sp = true)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = w8)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hs0 : ks₀.data.regs.get .s0 = s0) (hs1 : ks₀.data.regs.get .s1 = s1)
    (hgp : ks₀.data.regs.get .gp = s2) (htp : ks₀.data.regs.get .tp = q3)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = t1)
    (ht2 : ks₀.data.regs.get .t2 = t2) (hx26 : ks₀.data.regs.get .x26 = x26)
    (hra : ks₀.data.regs.get .ra = c7c) (ha5 : ks₀.data.regs.get .a5 = c7ab)
    (ha3 : ks₀.data.regs.get .a3 = s1 ^^^ 0xffffffff#32)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a1Saved).At (sp + 8#32)) ⋆ Rstk)
    (hfifo : (shared₀.fifos.get cid).entries = [w0, w1, w2, w3]) :
    let ra7 := (c7c + c7ab) + w8
    let (w4, ra8) := mr4Not4 t0 ra7 s1 s2 s0
    let (w5, ra9) := mr4Not4 t1 ra8 s2 q3 s1
    let (w6, ra10) := mr4Not3 t2 ra9 q3 s2
    let (w7, r11b, b11) := mr4L11 x26 ra10 q3
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = montRed4HiPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [ .fifoPush cid w4, .fifoPush cid w5, .fifoPush cid w6, .fifoPush cid w7 ]
          montRed4HiPcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 632) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .a2 = bPtr ∧
      ks'.data.regs.get .a1 = a1Saved ∧ ks'.data.regs.get .a0 = r11b - b11 ∧
      (shared'.fifos.get cid).entries = [w0, w1, w2, w3, w4, w5, w6, w7] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  let ra7 := (c7c + c7ab) + w8
  rcases hmr8 : mr4Not4 t0 ra7 s1 s2 s0 with ⟨w4, ra8⟩
  rcases hmr9 : mr4Not4 t1 ra8 s2 q3 s1 with ⟨w5, ra9⟩
  rcases hmr10 : mr4Not3 t2 ra9 q3 s2 with ⟨w6, ra10⟩
  rcases hmr11 : mr4L11 x26 ra10 q3 with ⟨w7, r11b, b11⟩
  dsimp only
  rw [hmr8, hmr9, hmr10, hmr11]
  dsimp only
  obtain ⟨cL8Body, cL8Push, cL9Body, cL9Push, cL10Body, cL10Push, cL11Pre, cL11Push, cL11Post⟩ :=
    c23_mr4_hi_chks cid hcid
  let nq1 := s1 ^^^ 0xffffffff#32; let nq2 := s2 ^^^ 0xffffffff#32; let nq3 := q3 ^^^ 0xffffffff#32
  -- L8
  let t0a := t0 + ra7; let r8a : BitVec 32 := if t0a.ult ra7 then 1#32 else 0#32
  let t0b := t0a + nq1; let r8b : BitVec 32 := if t0b.ult nq1 then 1#32 else 0#32
  let t0c := t0b + s2; let r8c : BitVec 32 := if t0c.ult s2 then 1#32 else 0#32
  let w4' := t0c + s0; let r8d : BitVec 32 := if w4'.ult s0 then 1#32 else 0#32
  have hmr8E : w4 = w4' ∧ ra8 = ((r8a + r8b) + r8c) + r8d := by
    dsimp only [mr4Not4] at hmr8; exact ⟨(Prod.mk.inj hmr8).1.symm, (Prod.mk.inj hmr8).2.symm⟩
  obtain ⟨c15, sh15, ks15, hE14, hR15, ⟨hpc15, hdm15, hr15⟩, _, hoff15⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cL8Body (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 580) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (((((((((((((ks₀.data.regs.set .ra (c7c + c7ab)).set .ra ra7).set .t0 t0a).set
        .ra r8a).set .t0 t0b).set .a4 r8b).set .ra (r8a + r8b)).set .t0 t0c).set .a4 r8c).set
        .ra ((r8a + r8b) + r8c)).set .t0 w4).set .a4 r8d).set .a3 nq2)) (by
      unfold mr4L8Body
      refine sl_add (v := c7c + c7ab) (by rw [hra, ha5]) fun r1 hr1' => ?_
      refine sl_add (v := ra7) (by rw [hr1']; rget_simp; rw [ha0]) fun r2 hr2' => ?_
      refine sl_add (v := t0a) (by rw [hr2', hr1']; rget_simp; rw [ht0]) fun r3 hr3' => ?_
      refine sl_sltu (v := r8a) (by rw [hr3', hr2']; rget_simp; rfl) fun r4 hr4' => ?_
      refine sl_add (v := t0b) (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [ha3]) fun r5 hr5' =>
        ?_
      refine sl_sltu (v := r8b)
        (by rw [hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [ha3]) fun r6 hr6' => ?_
      refine sl_add (v := r8a + r8b) (by rw [hr6', hr5', hr4']; rget_simp) fun r7 hr7' => ?_
      refine sl_add (v := t0c)
        (by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hgp])
        fun r8 hr8' => ?_
      refine sl_sltu (v := r8c)
        (by rw [hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hgp])
        fun r9 hr9' => ?_
      refine sl_add (v := (r8a + r8b) + r8c) (by rw [hr9', hr8', hr7']; rget_simp) fun r10 hr10' =>
        ?_
      refine sl_add (v := w4) (by
        rw [hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hs0,
          hmr8E.1])
        fun r11 hr11' => ?_
      refine sl_sltu (v := r8d) (by
        rw [hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp; rw [hs0, hmr8E.1]) fun r12 hr12' => ?_
      refine sl_xori (v := nq2) (by
        rw [hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp; rw [hgp]; rfl) fun r13 hr13' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, rfl,
        by rw [hr13', hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']⟩,
            ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh15f, hsh15e, hsh15fl⟩ := coreIoExec_comm_nil hE14
  have hf15 : (sh15.fifos.get cid).entries = [w0, w1, w2, w3] := by rw [hsh15f]; exact hfifo
  obtain ⟨c16, sh16, ks16, hE15, hR16, hpc16, hd16, hf16, hf16o, hev16, hfl16, hoff16⟩ :=
    step_pushFifo_ex (v := w4) hR15 hpc15 (Or.inl rfl) cL8Push (by decide)
      (by rw [hr15]; rget_simp) hf15 (by simp)
  have hloc16 : BioLocalSramDom ks16.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd16, hdm15])
  have hR16Keep : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .ra → r ≠ .t0 →
      ks16.data.regs.get r = ks₀.data.regs.get r := fun r n1 n2 n3 n4 => by
    rw [hd16, hr15, rf_ne'' _ n1, rf_ne'' _ n2, rf_ne'' _ n4, rf_ne'' _ n3, rf_ne'' _ n2,
      rf_ne'' _ n4,
      rf_ne'' _ n3, rf_ne'' _ n2, rf_ne'' _ n4, rf_ne'' _ n3, rf_ne'' _ n4, rf_ne'' _ n3,
        rf_ne'' _ n3]
  -- L9
  let t1a := t1 + ra8; let r9a : BitVec 32 := if t1a.ult ra8 then 1#32 else 0#32
  let t1b := t1a + nq2; let r9b : BitVec 32 := if t1b.ult nq2 then 1#32 else 0#32
  let t1c := t1b + q3; let r9c : BitVec 32 := if t1c.ult q3 then 1#32 else 0#32
  let w5' := t1c + s1; let r9d : BitVec 32 := if w5'.ult s1 then 1#32 else 0#32
  have hmr9E : w5 = w5' ∧ ra9 = ((r9a + r9b) + r9c) + r9d := by
    dsimp only [mr4Not4] at hmr9; exact ⟨(Prod.mk.inj hmr9).1.symm, (Prod.mk.inj hmr9).2.symm⟩
  obtain ⟨c17, sh17, ks17, hE16, hR17, ⟨hpc17, hdm17, hr17⟩, _, hoff17⟩ :=
    step_pureSL hR16 hloc16 (hpc16.trans (pcAt_eq rfl)) cL9Body (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 600) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ((((((((((((ks16.data.regs.set .ra ra8).set .t1 t1a).set .ra r9a).set
        .t1 t1b).set .a4 r9b).set .ra (r9a + r9b)).set .t1 t1c).set .a4 r9c).set
        .ra ((r9a + r9b) + r9c)).set .t1 w5).set .a4 r9d).set .a3 nq3)) (by
      unfold mr4L9Body
      have hra_16 : ks16.data.regs.get .ra = (r8a + r8b) + r8c := by rw [hd16, hr15]; rget_simp
      have ha4_16 : ks16.data.regs.get .a4 = r8d := by rw [hd16, hr15]; rget_simp
      have ha3_16 : ks16.data.regs.get .a3 = nq2 := by rw [hd16, hr15]; rget_simp
      have ht1_16 : ks16.data.regs.get .t1 = t1 := by
        rw [hR16Keep .t1 (by decide) (by decide)
        (by decide) (by decide), ht1]
      have htp_16 : ks16.data.regs.get .tp = q3 := by
        rw [hR16Keep .tp (by decide) (by decide)
        (by decide) (by decide), htp]
      have hs1_16 : ks16.data.regs.get .s1 = s1 := by
        rw [hR16Keep .s1 (by decide) (by decide)
        (by decide) (by decide), hs1]
      refine sl_add (v := ra8) (by rw [hra_16, ha4_16, hmr8E.2]) fun r1 hr1' => ?_
      refine sl_add (v := t1a) (by rw [hr1']; rget_simp; rw [ht1_16]) fun r2 hr2' => ?_
      refine sl_sltu (v := r9a) (by rw [hr2', hr1']; rget_simp; rfl) fun r3 hr3' => ?_
      refine sl_add (v := t1b) (by rw [hr3', hr2', hr1']; rget_simp; rw [ha3_16]) fun r4 hr4' => ?_
      refine sl_sltu (v := r9b)
        (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [ha3_16]) fun r5 hr5' => ?_
      refine sl_add (v := r9a + r9b) (by rw [hr5', hr4', hr3']; rget_simp) fun r6 hr6' => ?_
      refine sl_add (v := t1c) (by rw [hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [htp_16])
        fun r7 hr7' => ?_
      refine sl_sltu (v := r9c)
        (by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [htp_16])
        fun r8 hr8' => ?_
      refine sl_add (v := (r9a + r9b) + r9c) (by rw [hr8', hr7', hr6']; rget_simp) fun r9 hr9' => ?_
      refine sl_add (v := w5) (by
        rw [hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hs1_16, hmr9E.1])
        fun r10 hr10' => ?_
      refine sl_sltu (v := r9d) (by
        rw [hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp; rw [hs1_16, hmr9E.1]) fun r11 hr11' => ?_
      refine sl_xori (v := nq3) (by
        rw [hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']
        rget_simp; rw [htp_16]; rfl) fun r12 hr12' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, by change ks16.data.dmem = _; rw [hd16, hdm15],
        by rw [hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh17f, hsh17e, hsh17fl⟩ := coreIoExec_comm_nil hE16
  have hf17 : (sh17.fifos.get cid).entries = [w0, w1, w2, w3, w4] := by rw [hsh17f]; exact hf16
  obtain ⟨c18, sh18, ks18, hE17, hR18, hpc18, hd18, hf18, hf18o, hev18, hfl18, hoff18⟩ :=
    step_pushFifo_ex (v := w5) hR17 hpc17 (Or.inl rfl) cL9Push (by decide)
      (by rw [hr17]; rget_simp) hf17 (by simp)
  have hloc18 : BioLocalSramDom ks18.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd18, hdm17])
  have hR18Keep : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .ra → r ≠ .t1 →
      ks18.data.regs.get r = ks16.data.regs.get r := fun r n1 n2 n3 n4 => by
    rw [hd18, hr17, rf_ne'' _ n1, rf_ne'' _ n2, rf_ne'' _ n4, rf_ne'' _ n3, rf_ne'' _ n2,
      rf_ne'' _ n4,
      rf_ne'' _ n3, rf_ne'' _ n2, rf_ne'' _ n4, rf_ne'' _ n3, rf_ne'' _ n4, rf_ne'' _ n3]
  -- L10
  let t2a := t2 + ra9; let r10a : BitVec 32 := if t2a.ult ra9 then 1#32 else 0#32
  let t2b := t2a + nq3; let r10b : BitVec 32 := if t2b.ult nq3 then 1#32 else 0#32
  let w6' := t2b + s2; let r10c : BitVec 32 := if w6'.ult s2 then 1#32 else 0#32
  have hmr10E : w6 = w6' ∧ ra10 = (r10a + r10b) + r10c := by
    dsimp only [mr4Not3] at hmr10; exact ⟨(Prod.mk.inj hmr10).1.symm, (Prod.mk.inj hmr10).2.symm⟩
  obtain ⟨c19, sh19, ks19, hE18, hR19, ⟨hpc19, hdm19, hr19⟩, _, hoff19⟩ :=
    step_pureSL hR18 hloc18 (hpc18.trans (pcAt_eq rfl)) cL10Body (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 614) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ((((((((ks18.data.regs.set .ra ra9).set .t2 t2a).set .ra r10a).set
        .t2 t2b).set .a4 r10b).set .ra (r10a + r10b)).set .t2 w6).set .a4 r10c)) (by
      unfold mr4L10Body
      have hra_18 : ks18.data.regs.get .ra = (r9a + r9b) + r9c := by rw [hd18, hr17]; rget_simp
      have ha4_18 : ks18.data.regs.get .a4 = r9d := by rw [hd18, hr17]; rget_simp
      have ha3_18 : ks18.data.regs.get .a3 = nq3 := by rw [hd18, hr17]; rget_simp
      have ht2_18 : ks18.data.regs.get .t2 = t2 := by
        rw [hR18Keep .t2 (by decide) (by decide) (by decide) (by decide),
            hR16Keep .t2 (by decide) (by decide) (by decide) (by decide), ht2]
      have hgp_18 : ks18.data.regs.get .gp = s2 := by
        rw [hR18Keep .gp (by decide) (by decide) (by decide) (by decide),
            hR16Keep .gp (by decide) (by decide) (by decide) (by decide), hgp]
      refine sl_add (v := ra9) (by rw [hra_18, ha4_18, hmr9E.2]) fun r1 hr1' => ?_
      refine sl_add (v := t2a) (by rw [hr1']; rget_simp; rw [ht2_18]) fun r2 hr2' => ?_
      refine sl_sltu (v := r10a) (by rw [hr2', hr1']; rget_simp; rfl) fun r3 hr3' => ?_
      refine sl_add (v := t2b) (by rw [hr3', hr2', hr1']; rget_simp; rw [ha3_18]) fun r4 hr4' => ?_
      refine sl_sltu (v := r10b)
        (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [ha3_18]) fun r5 hr5' => ?_
      refine sl_add (v := r10a + r10b) (by rw [hr5', hr4', hr3']; rget_simp) fun r6 hr6' => ?_
      refine sl_add (v := w6)
        (by rw [hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hgp_18, hmr10E.1])
        fun r7 hr7' => ?_
      refine sl_sltu (v := r10c)
        (by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hgp_18, hmr10E.1])
        fun r8 hr8' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, by change ks18.data.dmem = _; rw [hd18, hdm17],
        by rw [hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh19f, hsh19e, hsh19fl⟩ := coreIoExec_comm_nil hE18
  have hf19 : (sh19.fifos.get cid).entries = [w0, w1, w2, w3, w4, w5] := by rw [hsh19f]; exact hf18
  obtain ⟨c20, sh20, ks20, hE19, hR20, hpc20, hd20, hf20, hf20o, hev20, hfl20, hoff20⟩ :=
    step_pushFifo_ex (v := w6) hR19 hpc19 (Or.inl rfl) cL10Push (by decide)
      (by rw [hr19]; rget_simp) hf19 (by simp)
  have hloc20 : BioLocalSramDom ks20.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd20, hdm19])
  have hR20Keep : ∀ r : Reg, r ≠ .a4 → r ≠ .ra → r ≠ .t2 →
      ks20.data.regs.get r = ks18.data.regs.get r := fun r n1 n2 n3 => by
    rw [hd20, hr19, rf_ne'' _ n1, rf_ne'' _ n3, rf_ne'' _ n2, rf_ne'' _ n1, rf_ne'' _ n3,
      rf_ne'' _ n2,
      rf_ne'' _ n3, rf_ne'' _ n2]
  -- L11
  let x11a := x26 + ra10; let r11a : BitVec 32 := if x11a.ult ra10 then 1#32 else 0#32
  let x11b := x11a + q3; let r11c : BitVec 32 := if x11b.ult q3 then 1#32 else 0#32
  have hmr11E : w7 = x11b + 0xffffffff#32 ∧ r11b = r11a + r11c ∧
      b11 = (if x11b.ult 1#32 then 1#32 else 0#32) := by
    dsimp only [mr4L11] at hmr11
    have h1 := Prod.mk.inj hmr11; have h2 := Prod.mk.inj h1.2
    exact ⟨h1.1.symm, h2.1.symm, h2.2.symm⟩
  obtain ⟨c21, sh21, ks21, hE20, hR21, ⟨hpc21, hdm21, hr21⟩, _, hoff21⟩ :=
    step_pureSL hR20 hloc20 (hpc20.trans (pcAt_eq rfl)) cL11Pre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 628) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ((((((((ks20.data.regs.set .ra ra10).set .x26 x11a).set .ra r11a).set
        .x26 x11b).set .a4 r11c).set .a5 b11).set .ra r11b).set .x26 w7)) (by
      unfold mr4L11Pre
      have hra_20 : ks20.data.regs.get .ra = r10a + r10b := by rw [hd20, hr19]; rget_simp
      have ha4_20 : ks20.data.regs.get .a4 = r10c := by rw [hd20, hr19]; rget_simp
      have hx26_20 : ks20.data.regs.get .x26 = x26 := by
        rw [hR20Keep .x26 (by decide) (by decide) (by decide),
            hR18Keep .x26 (by decide) (by decide) (by decide) (by decide),
            hR16Keep .x26 (by decide) (by decide) (by decide) (by decide), hx26]
      have htp_20 : ks20.data.regs.get .tp = q3 := by
        rw [hR20Keep .tp (by decide) (by decide) (by decide),
            hR18Keep .tp (by decide) (by decide) (by decide) (by decide),
            hR16Keep .tp (by decide) (by decide) (by decide) (by decide), htp]
      refine sl_add (v := ra10) (by rw [hra_20, ha4_20, hmr10E.2]) fun r1 hr1' => ?_
      refine sl_add (v := x11a) (by rw [hr1']; rget_simp; rw [hx26_20]) fun r2 hr2' => ?_
      refine sl_sltu (v := r11a) (by rw [hr2', hr1']; rget_simp; rfl) fun r3 hr3' => ?_
      refine sl_add (v := x11b) (by rw [hr3', hr2', hr1']; rget_simp; rw [htp_20]) fun r4 hr4' => ?_
      refine sl_sltu (v := r11c)
        (by rw [hr4', hr3', hr2', hr1']; rget_simp; rw [htp_20]) fun r5 hr5' => ?_
      refine sl_sltiu (v := b11)
        (by rw [hr5', hr4']; rget_simp; exact hmr11E.2.2.symm) fun r6 hr6' => ?_
      refine sl_add (v := r11b) (by rw [hr6', hr5', hr4', hr3']; rget_simp; exact hmr11E.2.1.symm)
        fun r7 hr7' => ?_
      refine sl_addi (v := w7) (by rw [hr7', hr6', hr5', hr4']; rget_simp; exact hmr11E.1.symm)
        fun r8 hr8' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl, by change ks20.data.dmem = _; rw [hd20, hdm19],
        by rw [hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh21f, hsh21e, hsh21fl⟩ := coreIoExec_comm_nil hE20
  have hf21 : (sh21.fifos.get cid).entries = [w0, w1, w2, w3, w4, w5, w6] := by
    rw [hsh21f]; exact hf20
  obtain ⟨c22, sh22, ks22, hE21, hR22, hpc22, hd22, hf22, hf22o, hev22, hfl22, hoff22⟩ :=
    step_pushFifo_ex (v := w7) hR21 hpc21 (Or.inl rfl) cL11Push (by decide)
      (by rw [hr21]; rget_simp) hf21 (by simp)
  have hloc22 : BioLocalSramDom ks22.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hd22, hdm21])
  have hsp_22 : ks22.data.regs.get .sp = sp := by
    rw [hd22, hr21]; rget_simp
    rw [hR20Keep .sp (by decide) (by decide) (by decide),
        hR18Keep .sp (by decide) (by decide) (by decide) (by decide),
        hR16Keep .sp (by decide) (by decide) (by decide) (by decide), hsp]
  have ha2_22 : ks22.data.regs.get .a2 = bPtr := by
    rw [hd22, hr21]; rget_simp
    rw [hR20Keep .a2 (by decide) (by decide) (by decide),
        hR18Keep .a2 (by decide) (by decide) (by decide) (by decide),
        hR16Keep .a2 (by decide) (by decide) (by decide) (by decide), ha2]
  obtain ⟨c23, sh23, ks23, hE22, hR23, ⟨hpc23, hdm23, hr23⟩, _, hoff23⟩ :=
    step_pureSL hR22 hloc22 (hpc22.trans (pcAt_eq rfl)) cL11Post (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 632) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks22.data.regs.set .a1 a1Saved).set .a0 (r11b - b11)) (by
      unfold mr4L11Post
      have h8Eq : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
      refine sl_lw (v := a1Saved) (by
        change ks22.data.dmem =⋆ Eq ((UInt32.ofBitVec a1Saved).At (ks22.data.regs.get .sp + _)) ⋆ _
        rw [hsp_22, h8Eq, hd22, hdm21]; exact hmem)
        (by
          change isAligned .W32 (ks22.data.regs.get .sp + _) = true
          rw [hsp_22, h8Eq]; exact isAligned_w32_add hspAl 8 (by decide)) fun r1 hr1' => ?_
      refine sl_sub (v := r11b - b11) (by
        rw [hr1']; rget_simp
        change ks22.data.regs.get .ra - ks22.data.regs.get .a5 = r11b - b11
        rw [hd22, hr21]; rget_simp)
        fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq rfl,
        by change ks22.data.dmem = _; rw [hd22, hdm21], by rw [hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh23f, hsh23e, hsh23fl⟩ := coreIoExec_comm_nil hE22
  have hExec : ∀ clks : List (BitVec 30), clks.length = montRed4HiPcs.length →
      CoreIoExec cid core₀ shared₀ clks c23 sh23
        [.fifoPush cid w4, .fifoPush cid w5, .fifoPush cid w6, .fifoPush cid w7]
        montRed4HiPcs := by
    have h15 := coreIoExec_chain_nilL hE14 hE15
    have h17 := coreIoExec_chain (coreIoExec_chain_nilR h15 hE16) hE17
    have h19 := coreIoExec_chain (coreIoExec_chain_nilR h17 hE18) hE19
    have h22 := coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain_nilR h19 hE20) hE21) hE22
    have hPcs : ((((blockPcs 0#32 (2 * 561) mr4L8Body ++ [BitVec.ofNat 32 (2 * 580)]) ++
        blockPcs 0#32 (2 * 581) mr4L9Body) ++ [BitVec.ofNat 32 (2 * 600)]) ++
        blockPcs 0#32 (2 * 601) mr4L10Body) ++ [BitVec.ofNat 32 (2 * 614)] ++
        blockPcs 0#32 (2 * 615) mr4L11Pre ++ [BitVec.ofNat 32 (2 * 628)] ++
        blockPcs 0#32 (2 * 629) mr4L11Post = montRed4HiPcs := by
      simp only [montRed4HiPcs, List.append_assoc]
    intro clks hlen
    exact coreIoExec_castPcs (h22 clks (by rw [hPcs]; exact hlen)) hPcs
  have hfl19 : sh19.filter = shared₀.filter := by rw [hsh19fl, hfl18, hsh17fl, hfl16, hsh15fl]
  have hfl21 : sh21.filter = shared₀.filter := by rw [hsh21fl, hfl20, hfl19]
  refine ⟨c23, sh23, ks23, hExec, hR23, hpc23, hdm23,
    by rw [hr23]; rget_simp; exact hsp_22, by rw [hr23]; rget_simp; exact ha2_22,
    by rw [hr23]; rget_simp, by rw [hr23]; rget_simp,
    by rw [hsh23f]; exact hf22,
    fun f hf => by
      rw [hsh23f, hf22o f hf, hsh21f, hf20o f hf, hsh19f, hf18o f hf, hsh17f, hf16o f hf, hsh15f],
    by rw [hsh23e, hev22, hsh21e, hev20, hsh19e, hev18, hsh17e, hev16, hsh15e],
    by rw [hsh23fl, hfl22, hfl21], ?_⟩
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
  have h17 := htr (by rw [hd16, hdm15])
    (by rw [hfl16, hsh15fl]) (htr hdm15 hsh15fl hoff15 hoff16) hoff17
  have h19 := htr (by rw [hd18, hdm17]) (by rw [hfl18, hsh17fl, hfl16, hsh15fl])
    (htr hdm17 (by rw [hsh17fl, hfl16, hsh15fl]) h17 hoff18) hoff19
  have h21 := htr (by rw [hd20, hdm19]) (by rw [hfl20, hfl19]) (htr hdm19 hfl19 h19 hoff20) hoff21
  exact htr (by rw [hd22, hdm21]) (by rw [hfl22, hfl21]) (htr hdm21 hfl21 h21 hoff22) hoff23

/-- **Full 4-Limb P-256 MontRed `CoreIoExec` Lemma (`0x03e8 .. 0x04f0`, both Core 2 & Core 3).** -/
theorem montRed4_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp bPtr a1Saved s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 : BitVec 32} {Rstk : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 500))
    (hspAl : isAligned .W32 sp = true)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = w8)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = t1)
    (ht2 : ks₀.data.regs.get .t2 = t2) (hx26 : ks₀.data.regs.get .x26 = x26)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a1Saved).At (sp + 8#32)) ⋆ Rstk)
    (hfifo : (shared₀.fifos.get cid).entries = [s0, s1, s2, s3, s4, s5, s6, s7]) :
    let (ws, w8') := montRed4Words s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = montRed4Pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          (montRed4Ops cid [s0, s1, s2, s3, s4, s5, s6, s7] ws) montRed4Pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 632) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .a2 = bPtr ∧
      ks'.data.regs.get .a1 = a1Saved ∧ ks'.data.regs.get .a0 = w8' ∧
      (shared'.fifos.get cid).entries = ws ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  let q3 := s0 + s3
  let ra3 : BitVec 32 := if q3.ult s0 then 1#32 else 0#32
  rcases hmr4 : mr4Add2 s1 s4 ra3 with ⟨w0, ra4⟩
  rcases hmr5 : mr4Add2 s2 s5 ra4 with ⟨w1, ra5⟩
  rcases hmr6 : mr4Add3 q3 s6 s0 ra5 with ⟨w2, ra6⟩
  let d7 := s7 - s0
  let c7a' : BitVec 32 := (if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32
  let s7b := d7 + s1
  let c7ab := c7a' + (if s7b.ult s1 then 1#32 else 0#32)
  let w3 := s7b + ra6
  let c7c : BitVec 32 := if w3.ult ra6 then 1#32 else 0#32
  let ra7 := (c7c + c7ab) + w8
  rcases hmr8 : mr4Not4 t0 ra7 s1 s2 s0 with ⟨w4, ra8⟩
  rcases hmr9 : mr4Not4 t1 ra8 s2 q3 s1 with ⟨w5, ra9⟩
  rcases hmr10 : mr4Not3 t2 ra9 q3 s2 with ⟨w6, ra10⟩
  rcases hmr11 : mr4L11 x26 ra10 q3 with ⟨w7, r11b, b11⟩
  have hmr7 : mr4L7 s7 s0 s1 ra6 w8 = (w3, ra7) := rfl
  have hMR : montRed4Words s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 =
      ([w0, w1, w2, w3, w4, w5, w6, w7], r11b - b11) := by
    unfold montRed4Words
    dsimp only
    change (let (w0', ra4') := mr4Add2 s1 s4 ra3; let (w1', ra5') := mr4Add2 s2 s5 ra4';
      let (w2', ra6') := mr4Add3 q3 s6 s0 ra5'; let (w3', ra7') := mr4L7 s7 s0 s1 ra6' w8;
      let (w4', ra8') := mr4Not4 t0 ra7' s1 s2 s0; let (w5', ra9') := mr4Not4 t1 ra8' s2 q3 s1;
      let (w6', ra10') := mr4Not3 t2 ra9' q3 s2; let (w7', r11b', b11') := mr4L11 x26 ra10' q3;
      ([w0', w1', w2', w3', w4', w5', w6', w7'], r11b' - b11')) = _
    rw [hmr4]; dsimp only
    rw [hmr5]; dsimp only
    rw [hmr6]; dsimp only
    rw [hmr7]; dsimp only
    rw [hmr8]; dsimp only
    rw [hmr9]; dsimp only
    rw [hmr10]; dsimp only
    rw [hmr11]
  rw [hMR]
  dsimp only
  have h05 := montRed4_l05_io hcid hrel₀ hlocal₀ hpc₀ hfifo
  dsimp only at h05
  rw [hmr4] at h05; dsimp only at h05
  rw [hmr5] at h05; dsimp only at h05
  obtain ⟨c05, sh05, ks05, hE05, hR05, hpc05, hdm05, hs0_05, hs1_05, hgp_05, htp_05, hra_05,
    hOth05, hf05, hf05o, hev05, hfl05, hoff05⟩ := h05
  have hloc05 : BioLocalSramDom ks05.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm05])
  have h67 := montRed4_l67_io hcid hR05 hloc05 hpc05 hs0_05 hs1_05 hgp_05 htp_05 hra_05 hf05
  dsimp only at h67
  rw [hmr6] at h67; dsimp only at h67
  obtain ⟨c1, sh1, ks1, hE67, hR1, hpc1, hdm1, hs0_1, hs1_1, hgp_1, htp_1, hra_1, ha5_1, ha3_1,
    hOth1, hf1, hf1o, hev1, hfl1, hoff67⟩ := h67
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1, hdm05])
  have hhi := montRed4_hi_io hcid hR1 hloc1 hpc1 hspAl
    (by rw [hOth1 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hsp])
    (by rw [hOth1 .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ha0])
    (by rw [hOth1 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ha2])
    hs0_1 hs1_1 hgp_1 htp_1
    (by rw [hOth1 .t0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .t0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ht0])
    (by rw [hOth1 .t1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .t1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ht1])
    (by rw [hOth1 .t2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .t2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ht2])
    (by rw [hOth1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
      hOth05 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hx26])
    hra_1 ha5_1 ha3_1 (by rw [hdm1, hdm05]; exact hmem) hf1
  dsimp only at hhi
  rw [hmr8] at hhi; dsimp only at hhi
  rw [hmr9] at hhi; dsimp only at hhi
  rw [hmr10] at hhi; dsimp only at hhi
  rw [hmr11] at hhi; dsimp only at hhi
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, ha2_2, ha1_2, ha0_2, hf2, hf2o, hev2, hfl2,
    hoff2⟩ := hhi
  have hExecAll : ∀ clks : List (BitVec 30), clks.length = montRed4Pcs.length →
      CoreIoExec cid core₀ shared₀ clks c2 sh2
        (montRed4Ops cid [s0, s1, s2, s3, s4, s5, s6, s7] [w0, w1, w2, w3, w4, w5, w6, w7])
        montRed4Pcs := by
    have hc := coreIoExec_chain (coreIoExec_chain hE05 hE67) hE2
    intro clks hlen
    exact coreIoExec_castPcs
      (hc clks (by simp only [montRed4Pcs, montRed4LoPcs, List.append_assoc] at hlen ⊢; exact hlen))
      (by simp only [montRed4Pcs, montRed4LoPcs, List.append_assoc])
  exact ⟨c2, sh2, ks2, hExecAll, hR2, hpc2, hdm2.trans (hdm1.trans hdm05), hsp2, ha2_2, ha1_2,
    ha0_2, hf2, fun f hf => (hf2o f hf).trans ((hf1o f hf).trans (hf05o f hf)),
    hev2.trans (hev1.trans hev05), hfl2.trans (hfl1.trans hfl05),
    fun a => by rw [hdm2, hdm1, hdm05],
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm1, hdm05]) (hfl1.trans hfl05)
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm05]) hfl05 hoff05 hoff67) hoff2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
