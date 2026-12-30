/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.Ovl3Exec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Concrete `lane3_v5_c{0,1,2}` & `w5_{fnt257,ntt769}_fused` Execution
(`Pqc.MlDsa3Bio.Lane3FusedExec`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Shared Helpers & `w5_{fnt257,ntt769}_fused` Harness Execution (2 Binaries) -/

private theorem regs_get_set_same (r : BioRegs) (reg : Reg) (h0 : reg ≠ .x0) (hr : reg.toNat < 16)
    (v : BitVec 32) : (r.set reg v).get reg = v := by
  cases r
  cases reg <;> first | exact absurd rfl h0 | exact absurd hr (by decide) | rfl

private theorem regs_set_same (r : BioRegs) (reg : Reg) (a b : BitVec 32) :
    (r.set reg a).set reg b = r.set reg b := by
  cases r
  cases reg <;> rfl

local macro "dec3 " hcm:term:max off:term:max op:term:max sz:term:max : term =>
  `(decode_of_checkSubInstr3 $hcm (off := $off) (op := $op) (sz := $sz)
    (by decide) (by decide) (by decide) (by decide))

/-- 1-step BIO IO rule for `addi rd, x31, 0` (`mv t0, x31` in `w5_{fnt257,ntt769}_fused`). -/
theorem coreIoExec_addi_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADDI rd .x31 (.int64 0)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.ADDI rd .x31 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl,
        show archEventRd (.ADDI rd .x31 (.int64 0)) = false from rfl]
      rfl
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADDI rd .x31 (.int64 0))) = sh := by
      rw [show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl]
      cases sh
      rfl
    have hr1 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADDI rd .x31 (.int64 0))).get .x31 = (BitVec.ofNat 2 cid.val) ++ clk := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    have hbf : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : checkWriteBlock sh { quantum := false, clkCount := clk } rd = none := by
      cases rd <;> first | exact absurd hrd16 (by decide) | rfl
    have hdw : ∀ w, applyDeviceWrite c sh rd w = ({ c with regs := c.regs.set rd w }, sh) :=
      fun _ => by cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrd16 (by decide) | rfl
    have hpc : (Int64.ofBitVec (BitVec.zeroExtend 64
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&& ~~~1#32))).toBitVec.setWidth 32 &&&
        ~~~1#32 = ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 := by wnf_omega
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1, show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 by decide, BitVec.add_zero, hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0, Option.map, hcw, hdw,
      hpc]
  exact coreIoExec_of_stepped clk hnt hnp hdec hng hstep
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Shared 68-byte harness `_start..0x0044` identical across `w5_{fnt257,ntt769}_fused`. -/
def w5FusedHarness68 : ByteArray := ByteArray.mk #[
  0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xfe, 0x13, 0x03, 0x00, 0x7e,
  0x13, 0x03, 0x03, 0x40, 0x13, 0x03, 0x03, 0x40, 0x93, 0x82, 0x0f, 0x00, 0x23, 0x28, 0x53, 0x00,
  0xd1, 0x20, 0xfe, 0x83, 0x13, 0x03, 0x00, 0x7e, 0x13, 0x03, 0x03, 0x40, 0x13, 0x03, 0x03, 0x40,
  0x83, 0x22, 0x03, 0x01, 0xb3, 0x83, 0x53, 0x40, 0x23, 0x26, 0xa3, 0x00, 0x23, 0x28, 0x73, 0x00,
  0x01, 0xa0, 0x01, 0x00 ]

theorem w5_fused_harness_subimage (v : FusedKronVariant) :
    SubImageAt (bioImageTextBytes (fusedKronImg v)) w5FusedHarness68 0#32 0#32 := by
  cases v <;> exact subImageAt_of_checkBio (by decide +kernel)

/-- Exact 9-step PC trace of `w5_{fnt257,ntt769}_fused` from `0x0000` to `fused_pwm_intt`. -/
def w5FusedProloguePcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0018#32, 0x001c#32,
    0x0020#32 ]

/-- **Exact 9-Step From-Reset Prologue Execution of `w5_fnt257_fused` & `w5_ntt769_fused`:** -/
theorem w5_fused_prologue_exec (v : FusedKronVariant) (cid : CoreId)
    (c0 : BioCoreState) (sh0 : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 9)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (him : ImemMatchesImage (sh0.imems.get cid) (fusedKronImg v)) :
    let clk0 := (BitVec.ofNat 2 cid.val) ++ clks.getD 6 0#30
    let sh' := { sh0 with imems := sh0.imems.set cid ((sh0.imems.get cid).writeWord 1020#10 clk0) }
    ∃ c' : BioCoreState,
      CoreIoExec cid c0 sh0 clks c' sh' [.clkRead clk0] w5FusedProloguePcs ∧
      c'.pc = 0x00e4#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = 0x07e0#32 ∧ c'.regs.get .ra = 0x0022#32 ∧
      ImemMatchesImage (sh'.imems.get cid) (fusedKronImg v) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8], _ =>
    have hmem : fusedKronImg v ∈ allMlDsa3BioImages := by cases v <;> decide
    have hcm := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
      (w5_fused_harness_subimage v)
    obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dec3 hcm 0 (.LUI .sp (.int64 1)) 4
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dec3 hcm 4 (.ADDI .sp .sp (.int64 (-2048))) 4
    obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dec3 hcm 8 (.ADDI .sp .sp (.int64 (-32))) 4
    obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dec3 hcm 12 (.ADDI .t1 .x0 (.int64 2016)) 4
    obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ := dec3 hcm 16 (.ADDI .t1 .t1 (.int64 1024)) 4
    obtain ⟨_, hd5, hop5, hsz5, hwf5, hng5⟩ := dec3 hcm 20 (.ADDI .t1 .t1 (.int64 1024)) 4
    obtain ⟨_, hd6, hop6, hsz6, hwf6, hng6⟩ := dec3 hcm 24 (.ADDI .t0 .x31 (.int64 0)) 4
    obtain ⟨_, hd7, hop7, hsz7, hwf7, hng7⟩ := dec3 hcm 28 (.SW .t0 ⟨.t1, 16⟩) 4
    let rSp := c0.regs.set .sp 0x07e0#32
    let rT1 := rSp.set .t1 0x0fe0#32
    let clk0 := (BitVec.ofNat 2 cid.val) ++ k6
    let rT0 := rT1.set .t0 clk0
    have hs0 := coreIoExec_lui (cid := cid) (c := c0) (sh := sh0) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
      hop0 (by decide) (by decide)
    have hs1 := coreIoExec_addi (cid := cid)
      (c := { c0 with pc := 0x0004#32, regs := c0.regs.set .sp 0x1000#32 }) (sh := sh0) k1 hnt
      hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
    have hs2 := coreIoExec_addi (cid := cid)
      (c := { c0 with pc := 0x0008#32, regs := c0.regs.set .sp 0x0800#32 }) (sh := sh0) k2 hnt
      hnp hd2 hwf2 hng2 hop2 (by decide) (by decide)
    have hs3 := coreIoExec_addi (cid := cid) (c := { c0 with pc := 0x000c#32, regs := rSp })
      (sh := sh0) k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide) (by decide)
    have hs4 := coreIoExec_addi (cid := cid)
      (c := { c0 with pc := 0x0010#32, regs := rSp.set .t1 0x07e0#32 }) (sh := sh0) k4 hnt hnp
      hd4 hwf4 hng4 hop4 (by decide) (by decide)
    have hs5 := coreIoExec_addi (cid := cid)
      (c := { c0 with pc := 0x0014#32, regs := rSp.set .t1 0x0be0#32 }) (sh := sh0) k5 hnt hnp
      hd5 hwf5 hng5 hop5 (by decide) (by decide)
    have hs6 := coreIoExec_addi_clkRead (cid := cid)
      (c := { c0 with pc := 0x0018#32, regs := rT1 }) (sh := sh0) k6 hnt hnp hd6 hwf6 hng6 hop6
      (by decide) (by decide)
    have ht1_get : rT0.get .t1 = 0x0fe0#32 := by
      cases c0.regs
      rfl
    have hs7 := coreIoExec_sw_local (cid := cid) (c := { c0 with pc := 0x001c#32, regs := rT0 })
      (sh := sh0) k7 hnt hnp hd7 hwf7 hng7 hop7 (by decide) (by decide) (by rw [ht1_get]; decide)
    let sh' := { sh0 with imems := sh0.imems.set cid ((sh0.imems.get cid).writeWord 1020#10 clk0) }
    have hcm' := bioCodeMatchesImage_writeWord_disjoint (widx := 1020) hcm (by decide) (by decide)
      (.inr (by decide)) clk0
    obtain ⟨_, hd8, hop8, hsz8, hwf8, hng8⟩ := dec3 hcm' 32 (.JAL .ra (.int64 0x00c4)) 2
    have hs8 := coreIoExec_jal (cid := cid) (c := { c0 with pc := 0x0020#32, regs := rT0 })
      (sh := sh') k8 hnt hnp hd8 hwf8 hng8 hop8 (by decide)
    rw [hpc, hsz0] at hs0
    rw [hsz1] at hs1
    rw [hsz2] at hs2
    rw [hsz3] at hs3
    rw [hsz4] at hs4
    rw [hsz5] at hs5
    rw [hsz6] at hs6
    rw [hsz7] at hs7
    rw [hsz8] at hs8
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
    rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 by
      decide] at hs0
    simp only [show ¬(Reg.sp = Reg.x0) by decide, show ¬(Reg.t1 = Reg.x0) by decide,
      show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte,
      regs_get_set_same _ .sp (by decide) (by decide),
      regs_get_set_same _ .t1 (by decide) (by decide),
      regs_set_same] at hs1 hs2 hs3 hs4 hs5 hs8
    rw [ht1_get, show rT0.get .t0 = clk0 by cases c0.regs; rfl,
      show (0x0fe0#32 : BitVec 32) + (16 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 by decide] at hs7
    have hchain := (((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans
      hs6).trans hs7).trans hs8
    simp only [List.cons_append, List.nil_append] at hchain
    exact ⟨{ c0 with pc := 0x00e4#32, regs := rT0.set .ra 0x0022#32 }, hchain, rfl, hnt, hnp,
      by cases c0.regs; rfl, by cases c0.regs; rfl, by
        simp only [vec4_get_set_eq]
        exact imemMatchesImage_writeWord_ge him (by cases v <;> decide +kernel) (by decide) clk0⟩

/-- Exact 8-step epilogue PC trace of `w5_{fnt257,ntt769}_fused` (`0x0022 → 0x0040 = .Lhalt`). -/
def w5FusedEpiloguePcs : List (BitVec 32) :=
  [ 0x0022#32, 0x0024#32, 0x0028#32, 0x002c#32, 0x0030#32, 0x0034#32, 0x0038#32, 0x003c#32 ]

/-- **Exact 8-Step Epilogue Execution of `w5_fnt257_fused` & `w5_ntt769_fused`:** -/
theorem w5_fused_epilogue_exec (v : FusedKronVariant) (cid : CoreId)
    (c0 : BioCoreState) (sh0 : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0022#32)
    (him : ImemMatchesImage (sh0.imems.get cid) (fusedKronImg v)) :
    let clkEnd := (BitVec.ofNat 2 cid.val) ++ clks.getD 0 0#30
    let clkStart := (sh0.imems.get cid).readWord 1020#10
    let im' := ((sh0.imems.get cid).writeWord 1019#10 (c0.regs.get .x10)).writeWord 1020#10
      (clkEnd - clkStart)
    let sh' := { sh0 with imems := sh0.imems.set cid im' }
    ∃ c' : BioCoreState,
      CoreIoExec cid c0 sh0 clks c' sh' [.clkRead clkEnd] w5FusedEpiloguePcs ∧
      c'.pc = 0x0040#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      ImemMatchesImage (sh'.imems.get cid) (fusedKronImg v) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7], _ =>
    have hmem : fusedKronImg v ∈ allMlDsa3BioImages := by cases v <;> decide
    have hcm := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
      (w5_fused_harness_subimage v)
    obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dec3 hcm 34 (.ADD .x7 .x0 .x31) 2
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dec3 hcm 36 (.ADDI .t1 .x0 (.int64 2016)) 4
    obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dec3 hcm 40 (.ADDI .t1 .t1 (.int64 1024)) 4
    obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dec3 hcm 44 (.ADDI .t1 .t1 (.int64 1024)) 4
    obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ := dec3 hcm 48 (.LW .t0 ⟨.t1, 16⟩) 4
    obtain ⟨_, hd5, hop5, hsz5, hwf5, hng5⟩ := dec3 hcm 52 (.SUB .x7 .x7 .t0) 4
    obtain ⟨_, hd6, hop6, hsz6, hwf6, hng6⟩ := dec3 hcm 56 (.SW .x10 ⟨.t1, 12⟩) 4
    let clkEnd := (BitVec.ofNat 2 cid.val) ++ k0
    let clkStart := (sh0.imems.get cid).readWord 1020#10
    let r0 := c0.regs.set .x7 clkEnd
    let r3 := r0.set .t1 0x0fe0#32
    let r4 := r3.set .t0 clkStart
    let r5 := r4.set .x7 (clkEnd - clkStart)
    have hr3_t1 : r3.get .t1 = 0x0fe0#32 := by
      cases c0.regs
      rfl
    have hr5_t1 : r5.get .t1 = 0x0fe0#32 := by
      cases c0.regs
      rfl
    have hs0 := coreIoExec_cmv_clkRead (cid := cid) (c := c0) (sh := sh0) (rd := .x7) k0 hnt hnp
      (hpc ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide)
    have hs1 := coreIoExec_addi (cid := cid) (c := { c0 with pc := 0x0024#32, regs := r0 })
      (sh := sh0) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
    have hs2 := coreIoExec_addi (cid := cid)
      (c := { c0 with pc := 0x0028#32, regs := r0.set .t1 0x07e0#32 }) (sh := sh0) k2 hnt hnp
      hd2 hwf2 hng2 hop2 (by decide) (by decide)
    have hs3 := coreIoExec_addi (cid := cid)
      (c := { c0 with pc := 0x002c#32, regs := r0.set .t1 0x0be0#32 }) (sh := sh0) k3 hnt hnp
      hd3 hwf3 hng3 hop3 (by decide) (by decide)
    have hs4 := coreIoExec_lw_local (cid := cid) (c := { c0 with pc := 0x0030#32, regs := r3 })
      (sh := sh0) k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide) (by decide) (by decide)
      (by rw [hr3_t1]; decide)
    have hs5 := coreIoExec_sub (cid := cid) (c := { c0 with pc := 0x0034#32, regs := r4 })
      (sh := sh0) k5 hnt hnp hd5 hwf5 hng5 hop5 (by decide) (by decide) (by decide) (by decide)
    have hs6 := coreIoExec_sw_local (cid := cid) (c := { c0 with pc := 0x0038#32, regs := r5 })
      (sh := sh0) k6 hnt hnp hd6 hwf6 hng6 hop6 (by decide) (by decide) (by rw [hr5_t1]; decide)
    let im1 := (sh0.imems.get cid).writeWord 1019#10 (c0.regs.get .x10)
    let sh1 := { sh0 with imems := sh0.imems.set cid im1 }
    have hcm1 := bioCodeMatchesImage_writeWord_disjoint (widx := 1019) hcm (by decide) (by decide)
      (.inr (by decide)) (c0.regs.get .x10)
    obtain ⟨_, hd7, hop7, hsz7, hwf7, hng7⟩ := dec3 hcm1 60 (.SW .x7 ⟨.t1, 16⟩) 4
    have hs7 := coreIoExec_sw_local (cid := cid) (c := { c0 with pc := 0x003c#32, regs := r5 })
      (sh := sh1) k7 hnt hnp hd7 hwf7 hng7 hop7 (by decide) (by decide) (by rw [hr5_t1]; decide)
    rw [hpc, hsz0] at hs0
    rw [hsz1] at hs1
    rw [hsz2] at hs2
    rw [hsz3] at hs3
    rw [hsz4] at hs4
    rw [hsz5] at hs5
    rw [hsz6] at hs6
    rw [hsz7] at hs7
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
    simp only [show ¬(Reg.t1 = Reg.x0) by decide, ↓reduceIte,
      regs_get_set_same _ .t1 (by decide) (by decide), regs_set_same] at hs1 hs2 hs3
    rw [hr3_t1, show (0x0fe0#32 : BitVec 32) + (16 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 by
      decide, show (0x0ff0#32 : BitVec 32).toNat / 4 = 1020 by decide] at hs4
    rw [show r4.get .x7 = clkEnd by cases c0.regs; rfl,
      show r4.get .t0 = clkStart by cases c0.regs; rfl] at hs5
    rw [hr5_t1,
      show r5.get .x10 = c0.regs.get .x10 by dsimp only [r5, r4, r3, r0]; cases c0.regs; rfl,
      show (0x0fe0#32 : BitVec 32) + (12 : Int64).toBitVec.setWidth 32 = 0x0fec#32 by decide,
      show BitVec.ofNat 10 ((0x0fec#32 : BitVec 32).toNat / 4) = 1019#10 by decide] at hs6
    rw [hr5_t1, show r5.get .x7 = clkEnd - clkStart by cases c0.regs; rfl,
      show (0x0fe0#32 : BitVec 32) + (16 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 by decide,
      show BitVec.ofNat 10 ((0x0ff0#32 : BitVec 32).toNat / 4) = 1020#10 by decide] at hs7
    have hshEq : { sh1 with
        imems := sh1.imems.set cid ((sh1.imems.get cid).writeWord 1020#10 (clkEnd - clkStart)) } =
        { sh0 with imems := sh0.imems.set cid (im1.writeWord 1020#10 (clkEnd - clkStart)) } := by
      rcases sh0 with ⟨fs, gp, eb, fe, ⟨m0, m1, m2, m3⟩, ex, fl, iq⟩
      rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
    have hlenLe : (imemWordsOfImage (fusedKronImg v)).length ≤ 1019 := by
      cases v <;> decide +kernel
    have hchain := ((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans
      hs6).trans hs7
    rw [hshEq] at hchain
    simp only [List.cons_append, List.nil_append] at hchain
    exact ⟨{ c0 with pc := 0x0040#32, regs := r5 }, hchain, rfl, hnt, hnp, by
      simp only [vec4_get_set_eq]
      exact imemMatchesImage_writeWord_ge
        (imemMatchesImage_writeWord_ge him hlenLe (by decide) _) (by omega) (by decide) _⟩

/-- **Exact `.Lhalt` (`0x0040`: `c.j .Lhalt`) Fixed-Point Spin on `w5_{fnt257,ntt769}_fused`:** -/
theorem w5_fused_haltSpin_exec (v : FusedKronVariant) (cid : CoreId)
    (c : BioCoreState) (sh : BioSharedState) (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0040#32)
    (him : ImemMatchesImage (sh.imems.get cid) (fusedKronImg v)) :
    CoreIoExec cid c sh [clk] c sh [] [0x0040#32] := by
  have hmem : fusedKronImg v ∈ allMlDsa3BioImages := by cases v <;> decide
  have hcm := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
    (w5_fused_harness_subimage v)
  obtain ⟨_, hd0, hop0, _, hwf0, hng0⟩ := dec3 hcm 64 (.JAL .x0 (.int64 0)) 2
  have hs0 := coreIoExec_jal (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide)
  dsimp only at hs0
  simp only [↓reduceIte, hpc,
    show ((0x0040#32 &&& ~~~1#32) + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0x0040#32
      by decide] at hs0
  cases c
  simp only at hpc
  subst hpc
  exact hs0

/-! ## 2. `lane3_v5_c{0,1,2}` Certified Sub-Images, Prologue, `barrier_3core`, & Halt -/

/-- Exact 26-byte `_start` prologue (+ 2B context) identical across ALL 3 `lane3_v5_c{0,1,2}`. -/
def lane3Start24 : ByteArray := ByteArray.mk #[
  0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x81, 0xbc, 0x37, 0xed, 0x7f, 0x00,
  0x13, 0x0d, 0x1d, 0x00, 0xb7, 0x2d, 0x80, 0x03, 0x85, 0x0d, 0x7d, 0xaa,
  0x20, 0x18 ]

/-- Exact `.Lcmd_loop` dispatch prefix (`0x01d4`) for `lane3_v5_c{0,1,2}`. -/
def lane3CmdLoopSubr : Lane3 → ByteArray
  | ⟨0, _⟩ => ByteArray.mk #[
      0x13, 0x07, 0x00, 0x04, 0x93, 0x0d, 0x07, 0x00, 0xfa, 0x87, 0xba, 0x8e,
      0xf1, 0x2e, 0x42, 0x85, 0x93, 0x75, 0xf5, 0x0f, 0x23, 0x24, 0xb1, 0x00,
      0x21, 0x81, 0x2a, 0xc2, 0xf1, 0x26, 0xa2, 0x45, 0x13, 0x06, 0xf0, 0x0f,
      0x63, 0x80, 0xc5, 0x04, 0x13, 0x86, 0x0f, 0x00, 0x32, 0xc0 ]
  | ⟨1, _⟩ => ByteArray.mk #[
      0xc1, 0x2e, 0x46, 0x85, 0x93, 0x75, 0xf5, 0x0f, 0x23, 0x24, 0xb1, 0x00,
      0x21, 0x81, 0x2a, 0xc2, 0xc1, 0x26, 0xa2, 0x45, 0x13, 0x06, 0xf0, 0x0f,
      0x63, 0x8a, 0xc5, 0x02, 0x63, 0x86, 0x05, 0x02 ]
  | ⟨2, _⟩ => ByteArray.mk #[
      0xd1, 0x2e, 0x4a, 0x85, 0x93, 0x75, 0xf5, 0x0f, 0x23, 0x24, 0xb1, 0x00,
      0x21, 0x81, 0x2a, 0xc2, 0xd1, 0x26, 0xa2, 0x45, 0x13, 0x06, 0xf0, 0x0f,
      0x63, 0x8a, 0xc5, 0x02, 0x63, 0x86, 0x05, 0x02 ]

/-- Exact 4-byte `.Lcmd_halt` trap (`.hword 0x0000; .hword 0x0001`). -/
def lane3HaltTrap4 : ByteArray := ByteArray.mk #[0x00, 0x00, 0x01, 0x00]

/-- Exact `barrier_3core` sub-images for `lane3_v5_c{0,1,2}` (with 4-byte trailing context). -/
def lane3BarrierSubr : Lane3 → ByteArray
  | ⟨0, _⟩ => ByteArray.mk #[
      0x13, 0x07, 0x20, 0x00, 0xba, 0x8d, 0x7a, 0x87, 0x13, 0x07, 0x30, 0x02,
      0xba, 0x8e, 0x11, 0x47, 0x3a, 0x8e, 0x41, 0x47, 0xba, 0x8d, 0x7a, 0x87,
      0x71, 0x47, 0xba, 0x8e, 0x13, 0x07, 0x00, 0x02, 0x13, 0x0e, 0x07, 0x00,
      0xb7, 0x2d, 0x80, 0x03, 0x85, 0x0d, 0x82, 0x80, 0x03, 0x25, 0x41, 0x00 ]
  | ⟨1, _⟩ => ByteArray.mk #[
      0x13, 0x07, 0x10, 0x00, 0x3a, 0x8e, 0x11, 0x47, 0xba, 0x8d, 0x7a, 0x87,
      0x21, 0x47, 0x3a, 0x8e, 0x13, 0x07, 0x00, 0x02, 0xba, 0x8d, 0x7a, 0x87,
      0xb7, 0x2d, 0x80, 0x03, 0x85, 0x0d, 0x82, 0x80, 0x03, 0x25, 0x41, 0x00 ]
  | ⟨2, _⟩ => ByteArray.mk #[
      0x13, 0x07, 0x10, 0x00, 0xba, 0x8d, 0x7a, 0x87, 0x09, 0x47, 0x3a, 0x8e,
      0x11, 0x47, 0xba, 0x8d, 0x7a, 0x87, 0x21, 0x47, 0xba, 0x8d, 0x7a, 0x87,
      0x41, 0x47, 0x3a, 0x8e, 0x13, 0x07, 0x00, 0x02, 0xba, 0x8d, 0x7a, 0x87,
      0xb7, 0x2d, 0x80, 0x03, 0x85, 0x0d, 0x82, 0x80, 0x03, 0x25, 0x41, 0x00 ]

theorem lane3_subimages (c : Lane3) :
    SubImageAt (bioImageTextBytes (lane3Img c)) lane3Start24 0#32 0#32 ∧
    SubImageAt (bioImageTextBytes (lane3Img c)) (lane3CmdLoopSubr c) 0#32 0x01d4#32 ∧
    SubImageAt (bioImageTextBytes (lane3Img c)) lane3HaltTrap4 0#32 (lane3Layout c).haltPc ∧
    SubImageAt (bioImageTextBytes (lane3Img c)) (lane3BarrierSubr c) 0#32
      (lane3Layout c).barrierPc := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;>
    exact ⟨subImageAt_of_checkBio (by decide +kernel),
      subImageAt_of_checkBio (by decide +kernel),
      subImageAt_of_checkBio (by decide +kernel),
      subImageAt_of_checkBio (by decide +kernel)⟩

/-- Exact 7-step from-reset PC trace of `lane3_v5_c{0,1,2}` (`_start` → `.Lcmd_loop`). -/
def lane3StartPcs : List (BitVec 32) :=
  [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0016#32]

/-- **Exact 7-Step From-Reset Prologue Execution Across ALL 3 `lane3_v5_c{0,1,2}` Binaries:** -/
theorem lane3_start_exec (c : Lane3) (core0 : BioCoreState) (sh0 : BioSharedState)
    (clks : List (BitVec 30)) (hclks : clks.length = 7)
    (hnt : core0.trapped = false) (hnp : core0.pendingWb = none) (hpc : core0.pc = 0#32)
    (him : ImemMatchesImage (sh0.imems.get (laneCoreId c)) (lane3Img c)) :
    let c' : BioCoreState :=
      { core0 with
          pc := 0x01d4#32
          regs := core0.regs.set .sp 0x0bc8#32
          gpioMask := 8380417#32
          eventMask := 58728449#32 }
    CoreIoExec (laneCoreId c) core0 sh0 clks c' sh0 [] lane3StartPcs := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6], _ =>
    have hmem : lane3Img c ∈ allMlDsa3BioImages := by
      rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hcm := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
      (lane3_subimages c).1
    obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dec3 hcm 0 (.LUI .sp (.int64 1)) 4
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dec3 hcm 4 (.ADDI .sp .sp (.int64 (-1080))) 4
    obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dec3 hcm 8 (.LUI .x26 (.int64 0x7fe)) 4
    obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dec3 hcm 12 (.ADDI .x26 .x26 (.int64 1)) 4
    obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ := dec3 hcm 16 (.LUI .x27 (.int64 0x3802)) 4
    obtain ⟨_, hd5, hop5, hsz5, hwf5, hng5⟩ := dec3 hcm 20 (.ADDI .x27 .x27 (.int64 1)) 2
    obtain ⟨_, hd6, hop6, _, hwf6, hng6⟩ := dec3 hcm 22 (.JAL .x0 (.int64 0x01be)) 2
    let rSp := core0.regs.set .sp 0x0bc8#32
    have hs0 := coreIoExec_lui (cid := laneCoreId c) (c := core0) (sh := sh0) k0 hnt hnp
      (hpc ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide)
    have hs1 := coreIoExec_addi (cid := laneCoreId c)
      (c := { core0 with pc := 0x0004#32, regs := core0.regs.set .sp 0x1000#32 }) (sh := sh0)
      k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
    have hs2 := coreIoExec_lui_scratch (cid := laneCoreId c)
      (c := { core0 with pc := 0x0008#32, regs := rSp }) (sh := sh0) k2 hnt hnp hd2 hwf2 hng2 hop2
      (.inl rfl)
    have hs3 := coreIoExec_addi_scratch (cid := laneCoreId c)
      (c := { core0 with pc := 0x000c#32, regs := rSp, gpioMask := 0x7fe000#32 }) (sh := sh0)
      k3 hnt hnp hd3 hwf3 hng3 hop3 (.inl rfl)
    have hs4 := coreIoExec_lui_scratch (cid := laneCoreId c)
      (c := { core0 with pc := 0x0010#32, regs := rSp, gpioMask := 8380417#32 }) (sh := sh0)
      k4 hnt hnp hd4 hwf4 hng4 hop4 (.inr rfl)
    let c5 : BioCoreState :=
      { core0 with pc := 0x0014#32, regs := rSp, gpioMask := 8380417#32, eventMask := 0x3802000#32 }
    have hs5 := coreIoExec_addi_scratch (cid := laneCoreId c) (c := c5) (sh := sh0) k5 hnt hnp
      hd5 hwf5 hng5 hop5 (.inr rfl)
    let c6 : BioCoreState :=
      { core0 with pc := 0x0016#32, regs := rSp, gpioMask := 8380417#32, eventMask := 58728449#32 }
    have hs6 := coreIoExec_jal (cid := laneCoreId c) (c := c6) (sh := sh0) k6 hnt hnp hd6 hwf6
      hng6 hop6 (by decide)
    rw [hpc, hsz0] at hs0
    rw [hsz1] at hs1
    rw [hsz2] at hs2
    rw [hsz3] at hs3
    rw [hsz4] at hs4
    rw [hsz5] at hs5
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6
    rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 by
      decide] at hs0
    simp only [show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte,
      regs_get_set_same _ .sp (by decide) (by decide), regs_set_same] at hs1
    rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 0x7fe) <<< 12) = 0x7fe000#32
      by decide] at hs2
    rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 0x3802) <<< 12) = 0x3802000#32
      by decide] at hs4
    dsimp only [c5, c6] at hs5 hs6
    rw [show ((0x0014#32 &&& ~~~1#32) + 2#32 &&& ~~~1#32) = 0x0016#32 by decide,
      show (0x3802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = 58728449#32 by
        decide] at hs5
    simp only [↓reduceIte,
      show ((0x0016#32 &&& ~~~1#32) + BitVec.setWidth 32 (Int64.toBitVec 0x01be) &&& ~~~1#32) =
        0x01d4#32 by decide] at hs6
    have hchain := (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
    simp only [List.cons_append, List.nil_append] at hchain
    exact hchain

/-- Event bit `b` is set in `sh.aggregatedEvents` whenever `sh.eventBits.getLsbD b = true`. -/
theorem evMask_and_agg_ne_zero {sh : BioSharedState} {mask : BitVec 32} {b : Nat}
    (hb : b < 24) (hm : mask.getLsbD b = true) (hev : sh.eventBits.getLsbD b = true) :
    (mask &&& sh.aggregatedEvents) ≠ 0#32 := by
  intro hz
  have hbit := congrArg (fun v : BitVec 32 => v.getLsbD b) hz
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, Bool.true_and,
    BioSharedState.aggregatedEvents, BitVec.getLsbD_append, hb, ↓reduceIte, hev] at hbit
  cases hbit

/-- Exact 5-step `ev[6]` entry-trigger consumption on `lane3_v5_c0` (`0x01d4..0x01e2`). -/
theorem lane3_c0_wait_ev6_exec (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x01d4#32)
    (him : ImemMatchesImage (sh.imems.get 0) lane3_v5_c0)
    (hev6 : sh.eventBits.getLsbD 6 = true) :
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~64#24 }
    let r' := (core.regs.set .x14 64#32).set .x15 sh.aggregatedEvents
    let c' : BioCoreState :=
      { core with pc := 0x05bc#32, regs := r'.set .ra 0x01e2#32, eventMask := 64#32 }
    CoreIoExec 0 core sh [k0, k1, k2, k3, k4] c' sh'
      [.evWait 64#32 sh.aggregatedEvents, .evClr 64#24]
      [0x01d4#32, 0x01d8#32, 0x01dc#32, 0x01de#32, 0x01e0#32] := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c0 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 0).2.1
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dec3 hcm 0 (.ADDI .x14 .x0 (.int64 64)) 4
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dec3 hcm 4 (.ADDI .x27 .x14 (.int64 0)) 4
  obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dec3 hcm 8 (.ADD .x15 .x0 .x30) 2
  obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dec3 hcm 10 (.ADD .x29 .x0 .x14) 2
  let r0 := core.regs.set .x14 64#32
  let r2 := r0.set .x15 sh.aggregatedEvents
  let sh' := { sh with eventBits := sh.eventBits &&& ~~~64#24 }
  have hs0 := coreIoExec_addi (cid := 0) (c := core) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  have hs1 := coreIoExec_evMask (cid := 0) (c := { core with pc := 0x01d8#32, regs := r0 })
    (sh := sh) k1 hnt hnp hd1 hwf1 hng1 (.inr hop1) (by decide)
  have hs2 := coreIoExec_evWait (cid := 0)
    (c := { core with pc := 0x01dc#32, regs := r0, eventMask := 64#32 }) (sh := sh) k2 hnt hnp
    hd2 hwf2 hng2 hop2 (by decide) (by decide)
    (evMask_and_agg_ne_zero (b := 6) (by decide : 6 < 24)
      (by decide : (64#32 : BitVec 32).getLsbD 6 = true) hev6)
  have hs3 := coreIoExec_evClr (cid := 0)
    (c := { core with pc := 0x01de#32, regs := r2, eventMask := 64#32 }) (sh := sh) k3 hnt hnp
    hd3 hwf3 hng3 hop3 (by decide)
  have hcm' := bioCodeMatchesImage_of_imem_eq hcm (by decide) (sh₂ := sh') rfl
  obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ := dec3 hcm' 12 (.JAL .ra (.int64 0x03dc)) 2
  have hs4 := coreIoExec_jal (cid := 0)
    (c := { core with pc := 0x01e0#32, regs := r2, eventMask := 64#32 }) (sh := sh') k4 hnt hnp
    hd4 hwf4 hng4 hop4 (by decide)
  rw [hpc, hsz0] at hs0
  rw [hsz1] at hs1
  rw [hsz2] at hs2
  rw [hsz3] at hs3
  rw [hsz4] at hs4
  dsimp only at hs0 hs1 hs2 hs3 hs4
  simp only [show ¬(Reg.x14 = Reg.x0) by decide, show ¬(Reg.ra = Reg.x0) by decide,
    ↓reduceIte] at hs0 hs1 hs3 hs4
  have hchain := (((hs0.trans hs1).trans hs2).trans hs3).trans hs4
  simp only [List.cons_append, List.nil_append] at hchain
  exact hchain

private def lane3PopOff : Lane3 → Nat | ⟨0, _⟩ => 14 | _ => 2
private def lane3PopJalImm : Lane3 → Int64 | ⟨0, _⟩ => 0x03cc | ⟨1, _⟩ => 0x03c0 | ⟨2, _⟩ => 0x03c4
def lane3PopRetPc : Lane3 → BitVec 32 | ⟨0, _⟩ => 0x01f2#32 | _ => 0x01e6#32
def lane3PopPcs : Lane3 → List (BitVec 32)
  | ⟨0, _⟩ => [0x01e2#32, 0x01e4#32, 0x01e8#32, 0x01ec#32, 0x01ee#32, 0x01f0#32]
  | _ => [0x01d6#32, 0x01d8#32, 0x01dc#32, 0x01e0#32, 0x01e2#32, 0x01e4#32]
private def lane3HaltOff : Lane3 → Nat | ⟨0, _⟩ => 30 | _ => 18
private def lane3HaltBrImm : Lane3 → Int64 | ⟨0, _⟩ => 0x0040 | _ => 0x0034
def lane3HaltPcs : Lane3 → List (BitVec 32)
  | ⟨0, _⟩ => [0x01f2#32, 0x01f4#32, 0x01f8#32, 0x0238#32]
  | _ => [0x01e6#32, 0x01e8#32, 0x01ec#32, 0x0220#32]
private def lane3C12JalImm : Lane3 → Int64 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0x03d0 | ⟨2, _⟩ => 0x03d4

/-- Exact 6-step FIFO command pop + stack store + 2nd `barrier_3core` call across ALL 3 lanes. -/
theorem lane3_pop_unpack_exec (c : Lane3) (core : BioCoreState) (sh : BioSharedState)
    (flags : BitVec 24) (rest : List (BitVec 32)) (clks : List (BitVec 30))
    (hclks : clks.length = 6)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = match c with | ⟨0, _⟩ => 0x01e2#32 | _ => 0x01d6#32)
    (hsp : core.regs.get .sp = 0x0bc8#32)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (lane3Img c))
    (hf : (sh.fifos.get (laneCoreId c)).entries = lane3HaltWord flags :: rest) :
    let cid := laneCoreId c
    let im' := ((sh.imems.get cid).writeWord 756#10 255#32).writeWord 755#10 (flags.zeroExtend 32)
    let sh' := { sh with
      fifos := sh.fifos.set cid (sh.fifos.get cid).pop.2
      imems := sh.imems.set cid im' }
    let retPc : BitVec 32 := lane3PopRetPc c
    ∃ c' : BioCoreState,
      CoreIoExec cid core sh clks c' sh' [.fifoPop cid (lane3HaltWord flags)] (lane3PopPcs c) ∧
      c'.pc = (lane3Layout c).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = 0x0bc8#32 ∧ c'.regs.get .ra = retPc ∧
      ImemMatchesImage (sh'.imems.get cid) (lane3Img c) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5], _ =>
    have hmem : lane3Img c ∈ allMlDsa3BioImages := by
      rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hcm := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
      (lane3_subimages c).2.1
    have hpcEq : core.pc = 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c) := by
      rw [hpc]
      rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hAll :
        (0x01d4#32 : BitVec 32).toNat + (lane3CmdLoopSubr c).size ≤ 0x1000 ∧
        checkSubInstr3 (lane3CmdLoopSubr c) (lane3PopOff c)
          (.ADD .x10 .x0 (fifoReg (laneCoreId c))) 2 = true ∧
        checkSubInstr3 (lane3CmdLoopSubr c) (lane3PopOff c + 2)
          (.ANDI .x11 .x10 (.int64 255)) 4 = true ∧
        checkSubInstr3 (lane3CmdLoopSubr c) (lane3PopOff c + 6) (.SW .x11 ⟨.sp, 8⟩) 4 = true ∧
        checkSubInstr3 (lane3CmdLoopSubr c) (lane3PopOff c + 10) (.SRLI .x10 .x10 8) 2 = true ∧
        checkSubInstr3 (lane3CmdLoopSubr c) (lane3PopOff c + 12) (.SW .x10 ⟨.sp, 4⟩) 2 = true ∧
        checkSubInstr3 (lane3CmdLoopSubr c) (lane3PopOff c + 14)
          (.JAL .ra (.int64 (lane3PopJalImm c))) 2 = true ∧
        lane3PopOff c + 18 ≤ (lane3CmdLoopSubr c).size ∧
        ((0x01d4#32 : BitVec 32).toNat + lane3PopOff c) % 2 = 0 ∧
        (0x01d4#32 : BitVec 32).toNat + (lane3CmdLoopSubr c).size ≤ 4 * 755 ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c) &&& ~~~1#32) +
          BitVec.ofNat 32 2 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 2) ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 2) &&& ~~~1#32) +
          BitVec.ofNat 32 4 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 6) ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 6) &&& ~~~1#32) +
          BitVec.ofNat 32 4 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 10) ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 10) &&& ~~~1#32) +
          BitVec.ofNat 32 2 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 12) ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 12) &&& ~~~1#32) +
          BitVec.ofNat 32 2 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 14) ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 14) &&& ~~~1#32) +
          BitVec.setWidth 32 (lane3PopJalImm c).toBitVec &&& ~~~1#32) =
          (lane3Layout c).barrierPc ∧
        ((0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 14) &&& ~~~1#32) +
          BitVec.ofNat 32 2 &&& ~~~1#32) = lane3PopRetPc c ∧
        [0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c),
         0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 2),
         0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 6),
         0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 10),
         0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 12),
         0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 14)] = lane3PopPcs c := by
      rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    obtain ⟨hsz, hchk0, hchk1, hchk2, hchk3, hchk4, hchk5, hb, hev, hdisj,
      hpc01, hpc12, hpc23, hpc34, hpc45, hpc56, hret5, hpcsEq⟩ := hAll
    obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ :=
      decode_of_checkSubInstr3 hcm hev (by omega) hsz hchk0
    have hs0 := coreIoExec_cmv_fifoPop (cid := laneCoreId c) (c := core) (sh := sh)
      (fid := laneCoreId c) (rd := .x10) (v := lane3HaltWord flags) (rest := rest) k0 hnt hnp
      (hpcEq ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide) hf
    let sh1 := { sh with fifos := sh.fifos.set (laneCoreId c) (sh.fifos.get (laneCoreId c)).pop.2 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ :=
      decode_of_checkSubInstr3 hcm1 (by omega) (by omega) hsz hchk1
    let r0 := core.regs.set .x10 (lane3HaltWord flags)
    have hs1 := coreIoExec_andi (cid := laneCoreId c)
      (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 2), regs := r0 })
      (sh := sh1) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide) (by decide)
    let r1 := r0.set .x11 255#32
    obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ :=
      decode_of_checkSubInstr3 hcm1 (by omega) (by omega) hsz hchk2
    have hr1_sp : r1.get .sp = 0x0bc8#32 := by
      rw [← hsp]
      dsimp only [r1, r0]
      cases core.regs
      rfl
    have hs2 := coreIoExec_sw_local (cid := laneCoreId c)
      (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 6), regs := r1 })
      (sh := sh1) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide) (by rw [hr1_sp]; decide)
    let im2 := (sh1.imems.get (laneCoreId c)).writeWord 756#10 255#32
    let sh2 := { sh1 with imems := sh1.imems.set (laneCoreId c) im2 }
    have hcm2 := bioCodeMatchesImage_writeWord_disjoint (widx := 756) hcm1 (by decide) hsz
      (.inr (by omega)) 255#32
    obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ :=
      decode_of_checkSubInstr3 hcm2 (by omega) (by omega) hsz hchk3
    have hs3 := coreIoExec_srli (cid := laneCoreId c)
      (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 10), regs := r1 })
      (sh := sh2) k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide) (by decide) (by decide) (by decide)
    let r3 := r1.set .x10 (flags.zeroExtend 32)
    have hr3_sp : r3.get .sp = 0x0bc8#32 := by
      rw [← hsp]
      dsimp only [r3, r1, r0]
      cases core.regs
      rfl
    obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ :=
      decode_of_checkSubInstr3 hcm2 (by omega) (by omega) hsz hchk4
    have hs4 := coreIoExec_sw_local (cid := laneCoreId c)
      (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 12), regs := r3 })
      (sh := sh2) k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide) (by decide) (by rw [hr3_sp]; decide)
    let im3 := (sh2.imems.get (laneCoreId c)).writeWord 755#10 (flags.zeroExtend 32)
    let sh3 := { sh2 with imems := sh2.imems.set (laneCoreId c) im3 }
    have hcm3 := bioCodeMatchesImage_writeWord_disjoint (widx := 755) hcm2 (by decide) hsz
      (.inr hdisj) (flags.zeroExtend 32)
    obtain ⟨_, hd5, hop5, hsz5, hwf5, hng5⟩ :=
      decode_of_checkSubInstr3 hcm3 (by omega) (by omega) hsz hchk5
    have hs5 := coreIoExec_jal (cid := laneCoreId c)
      (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3PopOff c + 14), regs := r3 })
      (sh := sh3) k5 hnt hnp hd5 hwf5 hng5 hop5 (by decide)
    rw [hpcEq, hsz0] at hs0
    rw [hsz1] at hs1
    rw [hsz2] at hs2
    rw [hsz3] at hs3
    rw [hsz4] at hs4
    rw [hsz5] at hs5
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5
    rw [hpc01] at hs0
    rw [show r0.get .x10 &&& BitVec.setWidth 32 (Int64.toBitVec 255) = 255#32 by
      rw [show r0.get .x10 = lane3HaltWord flags by cases core.regs; rfl]
      exact packCmdWord_low8 255#8 flags, hpc12] at hs1
    rw [hr1_sp, show r1.get .x11 = 255#32 by cases core.regs; rfl, hpc23,
      show (0x0bc8#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32 = 0x0bd0#32 by decide] at hs2
    rw [show r1.get .x10 >>> 8 = flags.zeroExtend 32 by
      rw [show r1.get .x10 = lane3HaltWord flags by cases core.regs; rfl]
      exact packCmdWord_srli8 255#8 flags, hpc34] at hs3
    rw [hr3_sp, show r3.get .x10 = flags.zeroExtend 32 by cases core.regs; rfl, hpc45,
      show (0x0bc8#32 : BitVec 32) + (4 : Int64).toBitVec.setWidth 32 = 0x0bcc#32 by decide] at hs4
    simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte, hpc56, hret5] at hs5
    have hshEq : sh3 = { sh with
        fifos := sh.fifos.set (laneCoreId c) (sh.fifos.get (laneCoreId c)).pop.2
        imems := sh.imems.set (laneCoreId c)
          (((sh.imems.get (laneCoreId c)).writeWord 756#10 255#32).writeWord 755#10
            (flags.zeroExtend 32)) } := by
      rcases sh with ⟨fs, gp, eb, fe, ⟨m0, m1, m2, m3⟩, ex, fl, iq⟩
      rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl
    have hlenLe755 : (imemWordsOfImage (lane3Img c)).length ≤ 755 := by
      rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel
    have hchain := ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5
    rw [hshEq] at hchain
    simp only [List.cons_append, List.nil_append] at hchain
    rw [hpcsEq] at hchain
    exact ⟨_, hchain, rfl, hnt, hnp,
      by rw [← hsp]; dsimp only [r3, r1, r0]; cases core.regs; rfl,
      by cases core.regs; rfl, by
        simp only [vec4_get_set_eq]
        exact imemMatchesImage_writeWord_ge
          (imemMatchesImage_writeWord_ge him (by omega) (by decide) _) hlenLe755 (by decide) _⟩

/-- Exact 4-step `lane3_v5_c{0,1,2}` halt tail to clean `trapped = true`! -/
theorem lane3_halt_tail_exec (c : Lane3) (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = lane3PopRetPc c)
    (hsp : core.regs.get .sp = 0x0bc8#32)
    (hop : (sh.imems.get (laneCoreId c)).readWord 756#10 = 255#32)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (lane3Img c)) :
    ∃ c' : BioCoreState,
      CoreIoExec (laneCoreId c) core sh [k0, k1, k2, k3] c' sh [] (lane3HaltPcs c) ∧
      c'.pc = (lane3Layout c).haltPc ∧ c'.trapped = true := by
  have hmem : lane3Img c ∈ allMlDsa3BioImages := by
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hcmFull := mldsa3Bio_codeMatchesImage hmem him
  have hcm := bioCodeMatchesImage_of_subImageAt hcmFull (lane3_subimages c).2.1
  have hcmH := bioCodeMatchesImage_of_subImageAt hcmFull (lane3_subimages c).2.2.1
  have hpcEq : core.pc = 0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c) := by
    rw [hpc]
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hAll :
      (0x01d4#32 : BitVec 32).toNat + (lane3CmdLoopSubr c).size ≤ 0x1000 ∧
      checkSubInstr3 (lane3CmdLoopSubr c) (lane3HaltOff c) (.LW .x11 ⟨.sp, 8⟩) 2 = true ∧
      checkSubInstr3 (lane3CmdLoopSubr c) (lane3HaltOff c + 2)
        (.ADDI .x12 .x0 (.int64 255)) 4 = true ∧
      checkSubInstr3 (lane3CmdLoopSubr c) (lane3HaltOff c + 6)
        (.BEQ .x11 .x12 (.int64 (lane3HaltBrImm c))) 4 = true ∧
      lane3HaltOff c + 10 ≤ (lane3CmdLoopSubr c).size ∧
      ((0x01d4#32 : BitVec 32).toNat + lane3HaltOff c) % 2 = 0 ∧
      (lane3Layout c).haltPc.toNat + lane3HaltTrap4.size ≤ 0x1000 ∧
      ((lane3Layout c).haltPc.toNat + 0) % 2 = 0 ∧
      ((0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c) &&& ~~~1#32) +
        BitVec.ofNat 32 2 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 2) ∧
      ((0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 2) &&& ~~~1#32) +
        BitVec.ofNat 32 4 &&& ~~~1#32) = 0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 6) ∧
      ((0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 6) &&& ~~~1#32) +
        BitVec.setWidth 32 (lane3HaltBrImm c).toBitVec &&& ~~~1#32) = (lane3Layout c).haltPc ∧
      [0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c),
       0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 2),
       0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 6), (lane3Layout c).haltPc] =
        lane3HaltPcs c := by
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  obtain ⟨hsz, hchk0, hchk1, hchk2, hb, hev, hHsz, hHev, hpc01, hpc12, hpc23, hpcsEq⟩ := hAll
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm hev (by omega) hsz hchk0
  have hs0 := coreIoExec_lw_local (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp
    (hpcEq ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide) (by decide) (by rw [hsp]; decide)
  let r0 := core.regs.set .x11 255#32
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ :=
    decode_of_checkSubInstr3 hcm (by omega) (by omega) hsz hchk1
  have hs1 := coreIoExec_addi (cid := laneCoreId c)
    (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 2), regs := r0 })
    (sh := sh) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
  let r1 := r0.set .x12 255#32
  obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ :=
    decode_of_checkSubInstr3 hcm (by omega) (by omega) hsz hchk2
  have hs2 := coreIoExec_branch (cid := laneCoreId c)
    (c := { core with pc := 0x01d4#32 + BitVec.ofNat 32 (lane3HaltOff c + 6), regs := r1 })
    (sh := sh) false k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide)
  have hd3 : bioDecode (bioFetchHalf (laneCoreId c) sh ((lane3Layout c).haltPc &&& ~~~1#32))
      (bioFetchWord32 (laneCoreId c) sh ((lane3Layout c).haltPc &&& ~~~1#32)) = none := by
    rw [show (lane3Layout c).haltPc = (lane3Layout c).haltPc + BitVec.ofNat 32 0 by simp,
      bioDecode_of_code hcmH 0 hHev (by decide) hHsz]
    decide
  have hs3 := coreIoExec_trap (cid := laneCoreId c)
    (c := { core with pc := (lane3Layout c).haltPc, regs := r1 }) (sh := sh) k3 hnt hnp hd3
  rw [hpcEq, hsz0] at hs0
  rw [hsz1] at hs1
  rw [hsz2] at hs2
  dsimp only at hs0 hs1 hs2
  rw [hsp, hpc01, show (0x0bc8#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32 = 0x0bd0#32 by
    decide, show (0x0bd0#32 : BitVec 32).toNat / 4 = 756 by decide, hop] at hs0
  simp only [show ¬(Reg.x12 = Reg.x0) by decide, ↓reduceIte, hpc12] at hs1
  rw [show r1.get .x11 = 255#32 by cases core.regs; rfl,
    show r1.get .x12 = 255#32 by cases core.regs; rfl] at hs2
  simp only [beq_self_eq_true, hpc23] at hs2
  have hchain := ((hs0.trans hs1).trans hs2).trans hs3
  simp only [List.cons_append, List.nil_append] at hchain
  rw [hpcsEq] at hchain
  exact ⟨_, hchain, rfl, rfl⟩

/-- Exact 1-step `c.jal barrier_3core` entry on `lane3_v5_c1` and `lane3_v5_c2` (`0x01d4`). -/
theorem lane3_c12_call_barrier_exec (c : Lane3) (hc : c ≠ 0) (core : BioCoreState)
    (sh : BioSharedState) (k0 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x01d4#32)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (lane3Img c)) :
    let c' : BioCoreState :=
      { core with pc := (lane3Layout c).barrierPc, regs := core.regs.set .ra 0x01d6#32 }
    CoreIoExec (laneCoreId c) core sh [k0] c' sh [] [0x01d4#32] := by
  have hmem : lane3Img c ∈ allMlDsa3BioImages := by
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hcm := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
    (lane3_subimages c).2.1
  have hAll :
      (0x01d4#32 : BitVec 32).toNat + (lane3CmdLoopSubr c).size ≤ 0x1000 ∧
      4 ≤ (lane3CmdLoopSubr c).size ∧
      checkSubInstr3 (lane3CmdLoopSubr c) 0 (.JAL .ra (.int64 (lane3C12JalImm c))) 2 = true ∧
      ((0x01d4#32 &&& ~~~1#32) + BitVec.setWidth 32 (lane3C12JalImm c).toBitVec &&& ~~~1#32) =
        (lane3Layout c).barrierPc := by
    rcases lane3_three_cases c with rfl | rfl | rfl
    · exact absurd rfl hc
    · decide
    · decide
  obtain ⟨hsz, hb0, hchk, hpc'⟩ := hAll
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ :=
    decode_of_checkSubInstr3 hcm (by decide) hb0 hsz hchk
  have hs0 := coreIoExec_jal (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp
    (hpc ▸ hd0) hwf0 hng0 hop0 (by decide)
  rw [hpc, hsz0] at hs0
  dsimp only at hs0
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte, hpc'] at hs0
  exact hs0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
