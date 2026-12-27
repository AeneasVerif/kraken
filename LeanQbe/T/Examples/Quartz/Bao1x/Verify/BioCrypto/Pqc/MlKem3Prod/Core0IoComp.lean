/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoCompCt
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import Kraken.RISCV.Regs

/-!
# Core 0 Mixed-IO Subroutine `.L_comp_pack` (`MlKem3Prod.Core0IoComp`)

Full `CoreIoExec` + `Core0HostExec` + `CtProfile.bao1x` + FIPS 203 `Compress_d` verification
for `.L_comp_pack` (`0x614..0x6b0`) for `d ∈ {4, 10}` and `fo ∈ {false, true}`:
1. **`c0_comp_iter_exec`**: single-coefficient `CoreIoExec 0` step (`0x630..0x6a8`).
2. **`c0_comp_pack_exec`**: full 256-coeff `Core0HostExec` theorem + `.L_wait_fifo_empty` returning
   to `.L_cmd_loop` (`0x020`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Single-Coefficient Compression (`0x630..0x65c`) -/

private theorem c0_step_slli4_x10 {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    (clk : BitVec 30) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hop : d.instr.op = .SLLI .x10 .x10 4) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec 0 c sh [clk] { c with pc := nextPc, regs := c.regs.set .x10 (c.regs.get .x10 <<< 4) }
      sh [] [c.pc] := by
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set .x10 (c.regs.get .x10 <<< 4) },
         { sh with gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg (.SLLI .x10 .x10 4) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs
      rfl
    have hpop : popMaskedFifos shg (archFifoRdMask (.SLLI .x10 .x10 4)) = shg := by
      unfold archFifoRdMask opSrcRegs
      cases shg; rfl
    have heval : archEvalRegs 0 c shg e (.SLLI .x10 .x10 4) = c.regs.toRegFile := by
      unfold archEvalRegs opSrcRegs
      rfl
    have hand1 : ∀ a : BitVec 32, (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := fun a => by
      rw [BitVec.and_assoc, BitVec.and_self]
    rw [hrb, hpop, heval]
    dsimp only [opArchRd, execBioDatapathOp, Operation.interp, MachineData.setReg, evalBioEffects,
      bioDestReg, Config.bits, Xlen.bits, isFenceOp, Option.map]
    simp only [show decide (4 < 32) = true from rfl, show (Reg.x10 == Reg.x0) = false from rfl,
      evalBioEffects, checkWriteBlock, applyDeviceWrite, int64_ofBitVec_setWidth32,
      hand1, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ (by decide : Reg.x10 ≠ .x0),
      BioRegs.toRegFile_get_lt16 _ (by decide : Reg.x10.toNat < 16)]
    rfl
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set .x10 (c.regs.get .x10 <<< 4) }, sh, .stepped) := fun e => by
    simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

private theorem c0_comp_m4_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hval : BitVec 16)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx10 : d.regs.get .x10 = (hval.zeroExtend 32 <<< 4) + 1664#32)
    (hx14 : d.regs.get .x14 = c0ZOne)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x644 0x64c) 0x644#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x65c#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x10 = compLaneStep 4 hval ∧
          (∀ r : Reg, r.toNat ≠ 10 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x644#32 4, .fetch 0x648#32 2, .fetch 0x64a#32 2, .jump])
      ⟨⟨d, Int64.ofNat 0x644⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx10 hx14 hmem ⊢
  bct_step ⟨.MULHU .x10 .x10 .x14⟩
  rw [hx10, hx14]
  bct_step ⟨.ANDI .x10 .x10 (.int64 15)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 15) = 15#32 by decide]
  bct_step ⟨.JAL .x0 (.int64 18)⟩
  bct_jmp 0x64a 0x64c 18 0x65c
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x65c (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)]; rfl,
      fun r hr => by
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩, rfl⟩

private theorem c0_comp_s10_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hval : BitVec 16)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx10 : d.regs.get .x10 = hval.zeroExtend 32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x64c 0x650) 0x64c#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x650#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x10 = hval.zeroExtend 32 <<< 10 ∧
          (∀ r : Reg, r.toNat ≠ 10 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x64c#32 4])
      ⟨⟨d, Int64.ofNat 0x64c⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx10 hmem ⊢
  bct_step ⟨.SLLI .x10 .x10 10⟩
  rw [hx10]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x650 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)],
      fun r hr => by
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩, rfl⟩

private theorem c0_comp_m10_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hval : BitVec 16)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx10 : d.regs.get .x10 = (hval.zeroExtend 32 <<< 10) + 1664#32)
    (hx14 : d.regs.get .x14 = c0ZOne)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x654 0x65c) 0x654#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x65c#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x10 = compLaneStep 10 hval ∧
          (∀ r : Reg, r.toNat ≠ 10 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x654#32 4, .fetch 0x658#32 4])
      ⟨⟨d, Int64.ofNat 0x654⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx10 hx14 hmem ⊢
  bct_step ⟨.MULHU .x10 .x10 .x14⟩
  rw [hx10, hx14]
  bct_step ⟨.ANDI .x10 .x10 (.int64 1023)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 1023) = 1023#32 by decide]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x65c (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)]; rfl,
      fun r hr => by
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩, rfl⟩

private theorem c0_comp_lane_exec {c : BioCoreState} {sh : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {bits idx : Nat}
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256)
    (hs : Core0SramState c sh st polyA vecBuf) (_hreg : Core0RegInv c.regs)
    (hpc : c.pc = 0x630#32) (hx6 : c.regs.X6 = BitVec.ofNat 32 bits)
    (hx14 : c.regs.X14 = c0ZOne)
    (hx15 : c.regs.X15 = c0PolyABase + BitVec.ofNat 32 (2 * idx)) :
    let q := compLaneStep bits (words32GetHalf polyA idx (by have := hs.2.2.2.2.1; omega))
    let pcs := if bits = 10 then [0x630#32, 0x634#32, 0x638#32, 0x64c#32, 0x650#32, 0x654#32,
      0x658#32]
      else [0x630#32, 0x634#32, 0x638#32, 0x63c#32, 0x640#32, 0x644#32, 0x648#32, 0x64a#32]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁ [] pcs) ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧ c₁.pc = 0x65c#32 ∧
      c₁.regs.X10 = q ∧
      (∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10] → c₁.regs.get r = c.regs.get r) ∧
      c₁.gpioMask = c.gpioMask ∧ c₁.eventMask = c.eventMask ∧
      sh₁.fifos = sh.fifos ∧ sh₁.eventBits = sh.eventBits ∧
      sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  let hval := words32GetHalf polyA idx (by omega)
  let ldPc : BitVec 32 := if bits = 10 then 0x64c#32 else 0x63c#32
  obtain ⟨cA, shA, stA, pA, vbA, rfA, hA, hsA, hpcA, hregA, hAgp, hAev,
      ⟨hstA, hpA, hvA, hAx10, hApres⟩, hfA, heA, hfeA⟩ :=
    c0_lift_subr (lo := 0x630) (hi := 0x63c) (pc₀ := 0x630) (ra := ldPc)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x10 = hval.zeroExtend 32 ∧
        ∀ r : Reg, r.toNat ∉ [7, 10] → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0CompLd_pure hs hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_comp_ld_ct d st polyA vecBuf R bits idx hstL hpL hvL hbits hidx
          (by rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx6)
          (by rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx15) hmem)
  rw [hstA, hpA, hvA] at hsA
  have hArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10] → cA.regs.get r = c.regs.get r :=
    fun r hr hnm => by rw [hregA r hr, hApres r hnm, c.toScratchRegFile_get_lt16 hr]
  rcases hbits with rfl | rfl
  · have hpcA' : cA.pc = 0x63c#32 := hpcA
    obtain ⟨vS, hvS⟩ : ∃ v : BitVec 32, v = hval.zeroExtend 32 <<< 4 := ⟨_, rfl⟩
    obtain ⟨vB, hvB⟩ : ∃ v : BitVec 32, v = vS + 1664#32 := ⟨_, rfl⟩
    obtain ⟨dS, hdecS, hszS, hopS, hwfS⟩ := c0_bioDecode_spec hsA.2.2.1 0x63c 4
      (.SLLI .x10 .x10 4) (Or.inr rfl) (by decide) (by decide) (by decide)
    rw [← hpcA'] at hdecS
    let cS : BioCoreState := { cA with pc := 0x640#32, regs := cA.regs.set .x10 vS }
    have hS : ∀ clk, CoreIoExec 0 cA shA [clk] cS shA [] [0x63c#32] := fun clk => by
      have hv10 : cA.regs.get .x10 = hval.zeroExtend 32 := (hregA .x10 (by decide)).trans hAx10
      have h := c0_step_slli4_x10 clk hsA.1 hsA.2.1 hdecS hwfS hopS
      rw [hpcA', hszS, hv10, ← hvS,
        show ((0x63c#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x640#32 by decide] at h
      exact h
    have hsS : Core0SramState cS shA st polyA vecBuf :=
      ⟨hsA.1, hsA.2.1, hsA.2.2.1, hstL, hpL, hvL,
        hsA.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.2⟩
    obtain ⟨dAd, hdecAd, hszAd, hopAd, hwfAd⟩ := c0_bioDecode_spec hsS.2.2.1 0x640 4
      (.ADDI .x10 .x10 (.int64 1664)) (Or.inr rfl) (by decide) (by decide) (by decide)
    let cB : BioCoreState := { cS with pc := 0x644#32, regs := cS.regs.set .x10 vB }
    have hAd : ∀ clk, CoreIoExec 0 cS shA [clk] cB shA [] [0x640#32] := fun clk => by
      have h := c0_step_pureAlu (rd := .x10) (rs1 := .x10) (rhs := vB)
        clk hsS.1 hsS.2.1 hdecAd hwfAd (by decide) (by decide) (by decide)
        (Or.inl ⟨1664, hopAd, by rw [hvB]; rfl⟩)
      rw [hszAd, show ((0x640#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
        0x644#32 by decide] at h
      exact h
    have hsB : Core0SramState cB shA st polyA vecBuf :=
      ⟨hsS.1, hsS.2.1, hsS.2.2.1, hstL, hpL, hvL,
        hsS.2.2.2.2.2.2.1, hsS.2.2.2.2.2.2.2.1, hsS.2.2.2.2.2.2.2.2⟩
    obtain ⟨cC, shC, stC, pC, vbC, rfC, hC, hsC, hpcC, hregC, hCgp, hCev,
        ⟨hstC, hpC, hvC, hCx10, hCpres⟩, hfC, heC, hfeC⟩ :=
      c0_lift_subr (lo := 0x644) (hi := 0x64c) (pc₀ := 0x644) (ra := 0x65c#32)
        (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          rf.get .x10 = compLaneStep 4 hval ∧
          ∀ r : Reg, r.toNat ≠ 10 → rf.get r = cB.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide) c0CompM4_pure hsB rfl
        (fun d R hregs hmem => by
          rw [← hregs]
          exact c0_comp_m4_ct d st polyA vecBuf R hval hstL hpL hvL
            (by rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]; exact hvB.trans (by rw [hvS]))
            (by rw [hregs,
              cB.toScratchRegFile_get_lt16 (by decide)]; exact (hArc .x14 (by decide)
                (by decide)).trans hx14)
            hmem)
    rw [hstC, hpC, hvC] at hsC
    refine ⟨cC, shC, fun clks hcl => ?_, hsC, hpcC, (hregC .x10 (by decide)).trans hCx10,
      fun r hr hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
        rw [hregC r hr, hCpres r hnm.2, cB.toScratchRegFile_get_lt16 hr]
        have hBc : cB.regs.get r = cA.regs.get r := by
          cases r <;> first | rfl | exact absurd rfl hnm.2 | exact absurd hr (by decide)
        rw [hBc, hArc r hr (by simp [hnm.1, hnm.2])],
      by rw [hCgp, hCpres .x26 (by decide),
        cB.toScratchRegFile_get_x26]; exact hAgp.trans (by rw [hApres .x26 (by decide),
          c.toScratchRegFile_get_x26]),
      by rw [hCev, hCpres .x27 (by decide),
        cB.toScratchRegFile_get_x27]; exact hAev.trans (by rw [hApres .x27 (by decide),
          c.toScratchRegFile_get_x27]),
      hfC.trans hfA, heC.trans heA, hfeC.trans hfeA⟩
    rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hcl; done)
    simpa [fetchPcsOfLeak] using
      (((hA [k0, k1, k2] rfl).trans (hS k3)).trans (hAd k4)).trans (hC [k5, k6, k7] rfl)
  · have hpcA' : cA.pc = 0x64c#32 := hpcA
    obtain ⟨vS, hvS⟩ : ∃ v : BitVec 32, v = hval.zeroExtend 32 <<< 10 := ⟨_, rfl⟩
    obtain ⟨vB, hvB⟩ : ∃ v : BitVec 32, v = vS + 1664#32 := ⟨_, rfl⟩
    obtain ⟨cS, shS, stS, pS, vbS, rfS, hS, hsS, hpcS, hregS, hSgp, hSev,
        ⟨hstS, hpS, hvS', hSx10, hSpres⟩, hfS, heS, hfeS⟩ :=
      c0_lift_subr (lo := 0x64c) (hi := 0x650) (pc₀ := 0x64c) (ra := 0x650#32)
        (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          rf.get .x10 = vS ∧
          ∀ r : Reg, r.toNat ≠ 10 → rf.get r = cA.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide) c0CompS10_pure hsA hpcA'
        (fun d R hregs hmem => by
          rw [← hregs, hvS]
          exact c0_comp_s10_ct d st polyA vecBuf R hval hstL hpL hvL
            (by rw [hregs, cA.toScratchRegFile_get_lt16 (by decide), hregA .x10 (by decide), hAx10])
            hmem)
    rw [hstS, hpS, hvS'] at hsS
    obtain ⟨dAd, hdecAd, hszAd, hopAd, hwfAd⟩ := c0_bioDecode_spec hsS.2.2.1 0x650 4
      (.ADDI .x10 .x10 (.int64 1664)) (Or.inr rfl) (by decide) (by decide) (by decide)
    rw [← hpcS] at hdecAd
    let cB : BioCoreState := { cS with pc := 0x654#32, regs := cS.regs.set .x10 vB }
    have hAd : ∀ clk, CoreIoExec 0 cS shS [clk] cB shS [] [0x650#32] := fun clk => by
      have hv10 : cS.regs.get .x10 = vS := (hregS .x10 (by decide)).trans hSx10
      have h := c0_step_pureAlu (rd := .x10) (rs1 := .x10) (rhs := vB)
        clk hsS.1 hsS.2.1 hdecAd hwfAd (by decide) (by decide) (by decide)
        (Or.inl ⟨1664, hopAd, by rw [hv10, hvB]; rfl⟩)
      rw [hpcS, hszAd, show ((0x650#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
        0x654#32 by decide] at h
      exact h
    have hsB : Core0SramState cB shS st polyA vecBuf :=
      ⟨hsS.1, hsS.2.1, hsS.2.2.1, hstL, hpL, hvL,
        hsS.2.2.2.2.2.2.1, hsS.2.2.2.2.2.2.2.1, hsS.2.2.2.2.2.2.2.2⟩
    obtain ⟨cC, shC, stC, pC, vbC, rfC, hC, hsC, hpcC, hregC, hCgp, hCev,
        ⟨hstC, hpC, hvC, hCx10, hCpres⟩, hfC, heC, hfeC⟩ :=
      c0_lift_subr (lo := 0x654) (hi := 0x65c) (pc₀ := 0x654) (ra := 0x65c#32)
        (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          rf.get .x10 = compLaneStep 10 hval ∧
          ∀ r : Reg, r.toNat ≠ 10 → rf.get r = cB.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide) c0CompM10_pure hsB rfl
        (fun d R hregs hmem => by
          rw [← hregs]
          exact c0_comp_m10_ct d st polyA vecBuf R hval hstL hpL hvL
            (by rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]; exact hvB.trans (by rw [hvS]))
            (by rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]
                change cS.regs.get .x14 = _
                rw [hregS .x14 (by decide), hSpres .x14 (by decide),
                  cA.toScratchRegFile_get_lt16 (by decide), hArc .x14 (by decide) (by decide)]
                exact hx14)
            hmem)
    rw [hstC, hpC, hvC] at hsC
    refine ⟨cC, shC, fun clks hcl => ?_, hsC, hpcC, (hregC .x10 (by decide)).trans hCx10,
      fun r hr hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
        rw [hregC r hr, hCpres r hnm.2, cB.toScratchRegFile_get_lt16 hr]
        have hBc : cB.regs.get r = cS.regs.get r := by
          cases r <;> first | rfl | exact absurd rfl hnm.2 | exact absurd hr (by decide)
        rw [hBc, hregS r hr, hSpres r hnm.2, cA.toScratchRegFile_get_lt16 hr,
          hArc r hr (by simp [hnm.1, hnm.2])],
      by rw [hCgp, hCpres .x26 (by decide),
        cB.toScratchRegFile_get_x26]; exact hSgp.trans (by rw [hSpres .x26 (by decide),
          cA.toScratchRegFile_get_x26, hAgp, hApres .x26 (by decide), c.toScratchRegFile_get_x26]),
      by rw [hCev, hCpres .x27 (by decide),
        cB.toScratchRegFile_get_x27]; exact hSev.trans (by rw [hSpres .x27 (by decide),
          cA.toScratchRegFile_get_x27, hAev, hApres .x27 (by decide), c.toScratchRegFile_get_x27]),
      hfC.trans (hfS.trans hfA), heC.trans (heS.trans heA), hfeC.trans (hfeS.trans hfeA)⟩
    rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hcl; done)
    simpa [fetchPcsOfLeak] using
      (((hA [k0, k1, k2] rfl).trans (hS [k3] rfl)).trans (hAd k4)).trans (hC [k5, k6] rfl)

private theorem c0_comp_fo_sh_ct (d : MachineData 32) (stF polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits idx nb : Nat) (q bb1 diff expW : BitVec 32)
    (hst : stF.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hnb : nb < 32 ∧ 32 ≤ nb + bits)
    (hst3 : stF[3]'(by omega) = 1#32)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx5 : d.regs.get .x5 = c0PolyABase + 512#32)
    (hx6 : d.regs.get .x6 = BitVec.ofNat 32 bits) (hx10 : d.regs.get .x10 = q)
    (hx12 : d.regs.get .x12 = bb1) (hx13 : d.regs.get .x13 = BitVec.ofNat 32 (nb + bits))
    (hx15 : d.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx26 : d.regs.get .x26 = expW) (hx27 : d.regs.get .x27 = diff)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes stF).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let nb2 := nb + bits - 32
    let bb2 := if nb2 = 0 then 0#32 else q >>> (bits - nb2)
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x630#32 else 0x6a8#32
    let shLk : LeakTrace 32 :=
      [.fetch 0x680#32 4, .fetch 0x684#32 4, .fetch 0x688#32 4, .fetch 0x68c#32 2,
       .fetch 0x68e#32 2, .branch (decide (nb2 = 0))] ++
      (if nb2 = 0 then [] else [.fetch 0x690#32 4, .fetch 0x694#32 4])
    let nxLk : LeakTrace 32 :=
      if idx + 1 != 256 then [.fetch 0x698#32 4, .fetch 0x69c#32 4, .branch true]
      else [.fetch 0x698#32 4, .fetch 0x69c#32 4, .branch false,
            .fetch 0x6a0#32 4, .load (c0StackBase + 12#32) .W32, .fetch 0x6a4#32 4, .branch false]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x680 0x6a8) 0x680#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x12 = bb2 ∧ s.ms.data.regs.get .x13 = BitVec.ofNat 32 nb2 ∧
          s.ms.data.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          s.ms.data.regs.get .x27 = diff ||| (expW ^^^ bb1) ∧
          (∀ r : Reg, r.toNat ∉ [7, 12, 13, 15, 26, 27] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ (shLk ++ nxLk))
      ⟨⟨d, Int64.ofNat 0x680⟩, []⟩ := by
  dsimp only
  bct_step ⟨.XOR .x26 .x26 .x12⟩
  rw [hx26, hx12]
  bct_step ⟨.OR .x27 .x27 .x26⟩
  rw [hx27]
  refine eventually_trans _ _ _ _
    (c0_comp_sh_ct _ stF polyA vecBuf R [.fetch 0x680#32 4, .fetch 0x684#32 4] bits idx nb true q
      hst hp hv hbits hidx hnb hst3
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx5])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx6])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx10])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx13])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx15])
      hmem) fun s h => .done s ?_
  rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6, hx12'', hx13'', hx15'', hpr'⟩,
    hlk'⟩
  refine ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6, hx12'', hx13'', hx15'',
    by rw [hpr' .x27 (by decide)]; dsimp only; rw [RegFile.get_set_same _ (by decide)],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hpr' r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1]),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1))]⟩,
    by rw [hlk']; simp only [Bool.not_true, List.cons_append, List.nil_append]⟩

/-! ## 2. Single-Iteration `CoreIoExec` & Full `.L_comp_pack` Theorem -/

/-- Single coefficient iteration (`0x630..0x6a8`) of `.L_comp_pack` as a pure
`CoreIoExec 0` step. -/
theorem c0_comp_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {stF polyA vecBuf rest : List (BitVec 32)} {bits idx nb : Nat} {fo : Bool}
    {bb diff expW : BitVec 32}
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hnb : nb < 32)
    (hs : Core0SramState c sh stF polyA vecBuf) (hreg : Core0RegInv c.regs)
    (hst3 : stF[3]'(by have := hs.2.2.2.1; omega) = if fo then 1#32 else 0#32)
    (hpc : c.pc = 0x630#32) (hx5 : c.regs.X5 = c0PolyABase + 512#32)
    (hx6 : c.regs.X6 = BitVec.ofNat 32 bits) (hx12 : c.regs.X12 = bb)
    (hx13 : c.regs.X13 = BitVec.ofNat 32 nb) (hx14 : c.regs.X14 = c0ZOne)
    (hx15 : c.regs.X15 = c0PolyABase + BitVec.ofNat 32 (2 * idx)) (hx27 : c.eventMask = diff)
    (hio : ¬ (nb + bits < 32) →
      if !fo then (sh.fifos.get ⟨0, by decide⟩).writable = true
      else (sh.fifos.get ⟨0, by decide⟩).entries = expW :: rest) :
    let q := compLaneStep bits (words32GetHalf polyA idx (by have := hs.2.2.2.2.1; omega))
    let bb1 := bb ||| (q <<< nb)
    let nb' := if nb + bits < 32 then nb + bits else nb + bits - 32
    let bb' := if nb + bits < 32 then bb1 else if nb' = 0 then 0#32 else q >>> (bits - nb')
    let diff' := if nb + bits < 32 then diff else if !fo then diff else diff ||| (expW ^^^ bb1)
    let ops := if nb + bits < 32 then []
      else if !fo then [.fifoPush ⟨0, by decide⟩ bb1] else [.fifoPop ⟨0, by decide⟩ expW]
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x630#32 else if !fo then 0x04c#32 else 0x6a8#32
    ∃ (c₂ : BioCoreState) (sh₂ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (compIterPcs bits fo idx nb).length →
        CoreIoExec 0 c sh clks c₂ sh₂ ops (compIterPcs bits fo idx nb)) ∧
      Core0SramState c₂ sh₂ stF polyA vecBuf ∧ Core0RegInv c₂.regs ∧ c₂.pc = outPc ∧
      c₂.regs.X5 = c0PolyABase + 512#32 ∧ c₂.regs.X6 = BitVec.ofNat 32 bits ∧
      c₂.regs.X12 = bb' ∧ c₂.regs.X13 = BitVec.ofNat 32 nb' ∧ c₂.regs.X14 = c0ZOne ∧
      c₂.regs.X15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧ c₂.eventMask = diff' ∧
      sh₂.fifos =
        (if nb + bits < 32 then sh.fifos
         else if !fo then sh.fifos.set ⟨0, by decide⟩ ((sh.fifos.get ⟨0, by decide⟩).push bb1)
         else sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2) ∧
      sh₂.eventBits = sh.eventBits ∧ sh₂.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  let q := compLaneStep bits (words32GetHalf polyA idx (by omega))
  let bb1 := bb ||| (q <<< nb)
  obtain ⟨cL, shL, hLane, hsL, hpcL, hLx10, hLrc, _, hLev, hfL, heL, hfeL⟩ :=
    c0_comp_lane_exec hbits hidx hs hreg hpc hx6 hx14 hx15
  let insPc : BitVec 32 := if nb + bits < 32 then 0x698#32 else if !fo then 0x678#32 else 0x67c#32
  obtain ⟨cI, shI, stI, pI, vbI, rfI, hIns, hsI, hpcI, hregI, _, hIev,
      ⟨hstI, hpI, hvI, hIx12, hIx13, hIpres⟩, hfI, heI, hfeI⟩ :=
    c0_lift_subr (lo := 0x65c) (hi := 0x678) (pc₀ := 0x65c) (ra := insPc)
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x12 = bb1 ∧ rf.get .x13 = BitVec.ofNat 32 (nb + bits) ∧
        ∀ r : Reg, r.toNat ∉ [7, 12, 13, 26] → rf.get r = cL.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0CompIns_pure hsL hpcL
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_comp_ins_ct d stF polyA vecBuf R bits nb fo q bb hstL hpL hvL hbits hnb hst3
          (by rw [hregs, cL.toScratchRegFile_get_lt16 (by decide),
            hLrc .x2 (by decide) (by decide)]; exact hreg.1)
          (by rw [hregs, cL.toScratchRegFile_get_lt16 (by decide),
            hLrc .x6 (by decide) (by decide)]; exact hx6)
          (by rw [hregs, cL.toScratchRegFile_get_lt16 (by decide)]; exact hLx10)
          (by rw [hregs, cL.toScratchRegFile_get_lt16 (by decide),
            hLrc .x12 (by decide) (by decide)]; exact hx12)
          (by rw [hregs, cL.toScratchRegFile_get_lt16 (by decide),
            hLrc .x13 (by decide) (by decide)]; exact hx13)
          hmem)
  rw [hstI, hpI, hvI] at hsI
  have hIrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10, 12, 13] → cI.regs.get r = c.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hregI r hr, hIpres r (by simp [hnm.1, hnm.2.2.1, hnm.2.2.2]; omega),
        cL.toScratchRegFile_get_lt16 hr, hLrc r hr (by simp [hnm.1, hnm.2.1])]
  have hIx10 : cI.regs.get .x10 = q := by
    rw [hregI .x10 (by decide), hIpres .x10 (by decide), cL.toScratchRegFile_get_lt16 (by decide)]
    exact hLx10
  have hIevEq : cI.eventMask = diff := by
    rw [hIev, hIpres .x27 (by decide), cL.toScratchRegFile_get_x27, hLev]
    exact hx27
  let outPc : BitVec 32 := if idx + 1 != 256 then 0x630#32 else if !fo then 0x04c#32 else 0x6a8#32
  by_cases hlt : nb + bits < 32
  · have hpcI' : cI.pc = 0x698#32 := by simpa [insPc, hlt] using hpcI
    obtain ⟨c2, sh2, st2, p2, vb2, rf2, hNx, hs2, hpc2, hreg2, _, h2ev,
        ⟨hst2, hp2, hv2, h2x15, h2pres⟩, hf2, he2, hfe2⟩ :=
      c0_lift_subr (lo := 0x680) (hi := 0x6a8) (pc₀ := 0x698) (ra := outPc)
        (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          rf.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          ∀ r : Reg, r.toNat ∉ [15, 26] → rf.get r = cI.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide) c0CompSh_pure hsI hpcI'
        (fun d R hregs hmem => by
          rw [← hregs]
          exact c0_comp_nx_ct d stF polyA vecBuf R [] idx fo hstL hpL hvL hidx hst3
            (by rw [hregs, cI.toScratchRegFile_get_lt16 (by decide),
              hIrc .x2 (by decide) (by decide)]; exact hreg.1)
            (by rw [hregs, cI.toScratchRegFile_get_lt16 (by decide),
              hIrc .x5 (by decide) (by decide)]; exact hx5)
            (by rw [hregs, cI.toScratchRegFile_get_lt16 (by decide),
              hIrc .x15 (by decide) (by decide)]; exact hx15)
            hmem)
    rw [hst2, hp2, hv2] at hs2
    have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10, 12, 13, 15] →
        c2.regs.get r = c.regs.get r := fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hreg2 r hr, h2pres r (by simp [hnm.2.2.2.2]; omega), cI.toScratchRegFile_get_lt16 hr,
        hIrc r hr (by simp [hnm.1, hnm.2.1, hnm.2.2.1, hnm.2.2.2.1])]
    refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
      core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
      hpc2, (h2rc .x5 (by decide) (by decide)).trans hx5,
        (h2rc .x6 (by decide) (by decide)).trans hx6,
      by simp only [hlt, ↓reduceIte]; change c2.regs.get .x12 = _; rw [hreg2 .x12 (by decide),
        h2pres .x12 (by decide), cI.toScratchRegFile_get_lt16 (by decide), hregI .x12 (by decide),
          hIx12],
      by simp only [hlt, ↓reduceIte]; change c2.regs.get .x13 = _; rw [hreg2 .x13 (by decide),
        h2pres .x13 (by decide), cI.toScratchRegFile_get_lt16 (by decide), hregI .x13 (by decide),
          hIx13],
      (h2rc .x14 (by decide) (by decide)).trans hx14, (hreg2 .x15 (by decide)).trans h2x15,
      by simp only [hlt, ↓reduceIte]; rw [h2ev, h2pres .x27 (by decide),
        cI.toScratchRegFile_get_x27, hIevEq],
      by simp only [hlt, ↓reduceIte]; exact hf2.trans (hfI.trans hfL),
      he2.trans (heI.trans heL), hfe2.trans (hfeI.trans hfeL)⟩
    let L1 := if bits = 10 then 7 else 8
    have hsp : clks = clks.take L1 ++ (clks.drop L1).take 5 ++ clks.drop (L1 + 5) := by
      have h1 := List.take_append_drop L1 clks
      have h2 := List.take_append_drop 5 (clks.drop L1)
      rw [List.drop_drop] at h2
      rw [List.append_assoc, h2, h1]
    rw [hsp]
    have hA := hLane (clks.take L1) (by
      rw [List.length_take]
      unfold compIterPcs at hcl
      rcases hbits with rfl | rfl <;> (cases hc : (idx + 1 != 256) <;> simp [L1, hlt,
        hc] at hcl ⊢ <;> omega))
    have hB := hIns ((clks.drop L1).take 5) (by
      rw [List.length_take, List.length_drop]
      unfold compIterPcs at hcl
      rcases hbits with rfl | rfl <;>
        (cases hc : (idx + 1 != 256) <;> simp [L1, hlt, hc, fetchPcsOfLeak] at hcl ⊢ <;> omega))
    have hC := hNx (clks.drop (L1 + 5)) (by
      rw [List.length_drop]
      unfold compIterPcs at hcl
      rcases hbits with rfl | rfl <;>
        (cases hc : (idx + 1 != 256) <;> simp [L1, hlt, hc, fetchPcsOfLeak] at hcl ⊢ <;> omega))
    have ht := (hA.trans hB).trans hC
    unfold compIterPcs
    rcases hbits with rfl | rfl <;>
      (cases hc : (idx + 1 != 256) <;>
        simpa [hlt, hc, fetchPcsOfLeak, fetchPcsOfLeak_append, List.append_assoc] using ht)
  · have hge : 32 ≤ nb + bits := by omega
    cases fo
    · have hpcI' : cI.pc = 0x678#32 := by simpa [insPc, hlt] using hpcI
      have hw0 : (sh.fifos.get ⟨0, by decide⟩).writable = true := by simpa using hio hlt
      obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hsI.2.2.1 0x678 2
        (.ADD .x16 .x0 .x12) (Or.inl rfl) (by decide) (by decide) (by decide)
      rw [← hpcI'] at hdec0
      let cP : BioCoreState := { cI with pc := 0x67a#32 }
      let shP : BioSharedState :=
        { shI with fifos := shI.fifos.set ⟨0, by decide⟩ ((shI.fifos.get ⟨0, by decide⟩).push bb1) }
      have hPush : ∀ clk,
          CoreIoExec 0 cI shI [clk] cP shP [.fifoPush ⟨0, by decide⟩ bb1] [0x678#32] := fun clk =>
            by
        have h := c0_step_fifoPush (fid := ⟨0, by decide⟩) (rs := .x12) (isAdd := true) clk
          hsI.1 hsI.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide)
          (by rw [hfI, hfL]; exact hw0)
        have hv12 : getBioScratch cI .x12 = bb1 := (hregI .x12 (by decide)).trans hIx12
        rw [hpcI', hsz0, hv12, show ((0x678#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
          0x67a#32 by decide] at h
        exact h
      have hsP : Core0SramState cP shP stF polyA vecBuf :=
        ⟨hsI.1, hsI.2.1, hsI.2.2.1, hstL, hpL, hvL,
          hsI.2.2.2.2.2.2.1, hsI.2.2.2.2.2.2.2.1, hsI.2.2.2.2.2.2.2.2⟩
      obtain ⟨cJ, shJ, stJ, pJ, vbJ, rfJ, hJmp, hsJ, hpcJ, hregJ, _, hJev,
          ⟨hstJ, hpJ, hvJ, hJrf⟩, hfJ, heJ, hfeJ⟩ :=
        c0_lift_subr (lo := 0x67a) (hi := 0x67c) (pc₀ := 0x67a) (ra := 0x688#32)
          (L := [.fetch 0x67a#32 2, .jump])
          (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧ rf = cP.toScratchRegFile)
          (by decide) (by decide) (by decide) (by decide) c0CompJsh_pure hsP rfl
          (fun d R hregs hmem => by
            bct_step ⟨.JAL .x0 (.int64 14)⟩
            bct_jmp 0x67a 0x67c 14 0x688
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x688 (by decide)).symm,
              ⟨stF, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, hregs⟩, rfl⟩)
      rw [hstJ, hpJ, hvJ] at hsJ
      have hJrc : ∀ r : Reg, r.toNat < 16 → cJ.regs.get r = cI.regs.get r := fun r hr => by
        rw [hregJ r hr, hJrf, cP.toScratchRegFile_get_lt16 hr]
      obtain ⟨c2, sh2, st2, p2, vb2, rf2, hSh, hs2, hpc2, hreg2, _, h2ev,
          ⟨hst2, hp2, hv2, h2x12, h2x13, h2x15, h2pres⟩, hf2, he2, hfe2⟩ :=
        c0_lift_subr (lo := 0x680) (hi := 0x6a8) (pc₀ := 0x688) (ra := outPc)
          (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
            rf.get .x12 = (if nb + bits - 32 = 0 then 0#32 else q >>> (bits - (nb + bits - 32))) ∧
            rf.get .x13 = BitVec.ofNat 32 (nb + bits - 32) ∧
            rf.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
            ∀ r : Reg, r.toNat ∉ [7, 12, 13, 15, 26] → rf.get r = cJ.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide) c0CompSh_pure hsJ hpcJ
          (fun d R hregs hmem => by
            rw [← hregs]
            exact c0_comp_sh_ct d stF polyA vecBuf R [] bits idx nb false q hstL hpL hvL hbits hidx
              ⟨hnb, hge⟩ hst3
              (by rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide), hJrc .x2 (by decide),
                hIrc .x2 (by decide) (by decide)]; exact hreg.1)
              (by rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide), hJrc .x5 (by decide),
                hIrc .x5 (by decide) (by decide)]; exact hx5)
              (by rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide), hJrc .x6 (by decide),
                hIrc .x6 (by decide) (by decide)]; exact hx6)
              (by rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide),
                hJrc .x10 (by decide)]; exact hIx10)
              (by rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide), hJrc .x13 (by decide),
                hregI .x13 (by decide), hIx13])
              (by rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide), hJrc .x15 (by decide),
                hIrc .x15 (by decide) (by decide)]; exact hx15)
              hmem)
      rw [hst2, hp2, hv2] at hs2
      have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10, 12, 13, 15] →
          c2.regs.get r = c.regs.get r := fun r hr hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
        rw [hreg2 r hr, h2pres r (by simp [hnm.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2]; omega),
          cJ.toScratchRegFile_get_lt16 hr, hJrc r hr,
          hIrc r hr (by simp [hnm.1, hnm.2.1, hnm.2.2.1, hnm.2.2.2.1])]
      refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
        core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
        hpc2, (h2rc .x5 (by decide) (by decide)).trans hx5,
          (h2rc .x6 (by decide) (by decide)).trans hx6,
        by simp only [hlt, ↓reduceIte]; exact (hreg2 .x12 (by decide)).trans h2x12,
        by simp only [hlt, ↓reduceIte]; exact (hreg2 .x13 (by decide)).trans h2x13,
        (h2rc .x14 (by decide) (by decide)).trans hx14, (hreg2 .x15 (by decide)).trans h2x15,
        by simp only [hlt, Bool.not_false, ↓reduceIte]; rw [h2ev, h2pres .x27 (by decide),
          cJ.toScratchRegFile_get_x27, hJev, hJrf, cP.toScratchRegFile_get_x27]; exact hIevEq,
        by simp only [hlt, Bool.not_false, ↓reduceIte]; rw [hf2, hfJ]; dsimp only [shP]; rw [hfI,
          hfL],
        he2.trans (heJ.trans (heI.trans heL)), hfe2.trans (hfeJ.trans (hfeI.trans hfeL))⟩
      let L1 := if bits = 10 then 7 else 8
      have hclB : L1 + 9 ≤ clks.length := by
        unfold compIterPcs at hcl
        rcases hbits with rfl | rfl
        · by_cases hz : nb - 28 = 0 <;>
            (cases hc : (idx + 1 != 256) <;> simp [L1, hlt, hz, hc] at hcl ⊢ <;> omega)
        · by_cases hz : nb - 22 = 0 <;>
            (cases hc : (idx + 1 != 256) <;> simp [L1, hlt, hz, hc] at hcl ⊢ <;> omega)
      have hsp : clks = clks.take L1 ++ (clks.drop L1).take 7 ++
          (clks.drop (L1 + 7)).take 1 ++ (clks.drop (L1 + 8)).take 1 ++ clks.drop (L1 + 9) := by
        have e1 := List.take_append_drop L1 clks
        have e2 := List.take_append_drop 7 (clks.drop L1)
        have e3 := List.take_append_drop 1 (clks.drop (L1 + 7))
        have e4 := List.take_append_drop 1 (clks.drop (L1 + 8))
        rw [List.drop_drop] at e2 e3 e4
        rw [List.append_assoc, List.append_assoc, List.append_assoc, e4, e3, e2, e1]
      rw [hsp]
      have hA := hLane (clks.take L1) (by
        rw [List.length_take]; rcases hbits with rfl | rfl <;> (dsimp only [L1]; simp; omega))
      have hB := hIns ((clks.drop L1).take 7) (by
        rw [List.length_take, List.length_drop]
        simp [hlt, fetchPcsOfLeak]; omega)
      have h1L : ((clks.drop (L1 + 7)).take 1).length = 1 := by
        rw [List.length_take, List.length_drop]; omega
      have h2L : ((clks.drop (L1 + 8)).take 1).length = 1 := by
        rw [List.length_take, List.length_drop]; omega
      rcases hD1 : (clks.drop (L1 + 7)).take 1 with _ | ⟨kP, _ | _⟩ <;>
        try (rw [hD1] at h1L; simp at h1L)
      rcases hD2 : (clks.drop (L1 + 8)).take 1 with _ | ⟨kJ, _ | _⟩ <;>
        try (rw [hD2] at h2L; simp at h2L)
      have hC := hPush kP
      have hD := hJmp [kJ] rfl
      have hE := hSh (clks.drop (L1 + 9)) (by
        rw [List.length_drop]
        unfold compIterPcs at hcl
        rcases hbits with rfl | rfl
        · by_cases hz : nb - 28 = 0 <;>
            (cases hc : (idx + 1 != 256) <;>
              simp [L1, hlt, hc, fetchPcsOfLeak, hz] at hcl ⊢ <;> omega)
        · by_cases hz : nb - 22 = 0 <;>
            (cases hc : (idx + 1 != 256) <;>
              simp [L1, hlt, hc, fetchPcsOfLeak, hz] at hcl ⊢ <;> omega))
      have ht := (((hA.trans hB).trans hC).trans hD).trans hE
      unfold compIterPcs
      rcases hbits with rfl | rfl
      · by_cases hz : nb - 28 = 0 <;>
          (cases hc : (idx + 1 != 256) <;>
            simpa [hlt, hc, fetchPcsOfLeak, fetchPcsOfLeak_append, hz, List.append_assoc] using ht)
      · by_cases hz : nb - 22 = 0 <;>
          (cases hc : (idx + 1 != 256) <;>
            simpa [hlt, hc, fetchPcsOfLeak, fetchPcsOfLeak_append, hz, List.append_assoc] using ht)
    · have hpcI' : cI.pc = 0x67c#32 := by simpa [insPc, hlt] using hpcI
      have hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = expW :: rest := by simpa using hio hlt
      obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hsI.2.2.1 0x67c 4
        (.ADDI .x26 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
      rw [← hpcI'] at hdec0
      let cP : BioCoreState := { setBioScratch cI .x26 expW with pc := 0x680#32 }
      let shP : BioSharedState :=
        { shI with fifos := shI.fifos.set ⟨0, by decide⟩ (shI.fifos.get ⟨0, by decide⟩).pop.2 }
      have hPop : ∀ clk,
          CoreIoExec 0 cI shI [clk] cP shP [.fifoPop ⟨0, by decide⟩ expW] [0x67c#32] := fun clk =>
            by
        have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x26) (isAdd := false) clk
          hsI.1 hsI.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide)
          (by rw [hfI, hfL]; exact hf0)
        rw [hpcI', hsz0, show ((0x67c#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
          0x680#32 by decide] at h
        exact h
      have hsP : Core0SramState cP shP stF polyA vecBuf :=
        ⟨hsI.1, hsI.2.1, hsI.2.2.1, hstL, hpL, hvL,
          hsI.2.2.2.2.2.2.1, hsI.2.2.2.2.2.2.2.1, hsI.2.2.2.2.2.2.2.2⟩
      obtain ⟨c2, sh2, st2, p2, vb2, rf2, hSh, hs2, hpc2, hreg2, _, h2ev,
          ⟨hst2, hp2, hv2, h2x12, h2x13, h2x15, h2x27, h2pres⟩, hf2, he2, hfe2⟩ :=
        c0_lift_subr (lo := 0x680) (hi := 0x6a8) (pc₀ := 0x680) (ra := outPc)
          (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
            rf.get .x12 = (if nb + bits - 32 = 0 then 0#32 else q >>> (bits - (nb + bits - 32))) ∧
            rf.get .x13 = BitVec.ofNat 32 (nb + bits - 32) ∧
            rf.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
            rf.get .x27 = diff ||| (expW ^^^ bb1) ∧
            ∀ r : Reg, r.toNat ∉ [7, 12, 13, 15, 26, 27] → rf.get r = cP.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide) c0CompSh_pure hsP rfl
          (fun d R hregs hmem => by
            rw [← hregs]
            exact c0_comp_fo_sh_ct d stF polyA vecBuf R bits idx nb q bb1 diff expW hstL hpL hvL
              hbits hidx ⟨hnb, hge⟩ hst3
              (by rw [hregs,
                cP.toScratchRegFile_get_lt16 (by decide)]; exact (hIrc .x2 (by decide)
                  (by decide)).trans hreg.1)
              (by rw [hregs,
                cP.toScratchRegFile_get_lt16 (by decide)]; exact (hIrc .x5 (by decide)
                  (by decide)).trans hx5)
              (by rw [hregs,
                cP.toScratchRegFile_get_lt16 (by decide)]; exact (hIrc .x6 (by decide)
                  (by decide)).trans hx6)
              (by rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; exact hIx10)
              (by rw [hregs,
                cP.toScratchRegFile_get_lt16 (by decide)]; exact (hregI .x12
                  (by decide)).trans hIx12)
              (by rw [hregs,
                cP.toScratchRegFile_get_lt16 (by decide)]; exact (hregI .x13
                  (by decide)).trans hIx13)
              (by rw [hregs,
                cP.toScratchRegFile_get_lt16 (by decide)]; exact (hIrc .x15 (by decide)
                  (by decide)).trans hx15)
              (by rw [hregs, cP.toScratchRegFile_get_x26]; rfl)
              (by rw [hregs, cP.toScratchRegFile_get_x27]; exact hIevEq) hmem)
      rw [hst2, hp2, hv2] at hs2
      have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10, 12, 13, 15] →
          c2.regs.get r = c.regs.get r := fun r hr hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
        rw [hreg2 r hr, h2pres r (by simp [hnm.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2]; omega),
          cP.toScratchRegFile_get_lt16 hr]
        exact hIrc r hr (by simp [hnm.1, hnm.2.1, hnm.2.2.1, hnm.2.2.2.1])
      refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
        core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
        hpc2, (h2rc .x5 (by decide) (by decide)).trans hx5,
          (h2rc .x6 (by decide) (by decide)).trans hx6,
        by simp only [hlt, ↓reduceIte]; exact (hreg2 .x12 (by decide)).trans h2x12,
        by simp only [hlt, ↓reduceIte]; exact (hreg2 .x13 (by decide)).trans h2x13,
        (h2rc .x14 (by decide) (by decide)).trans hx14, (hreg2 .x15 (by decide)).trans h2x15,
        by simp only [hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h2ev.trans h2x27,
        by simp only [hlt, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]; rw [hf2]; dsimp only [shP]; rw [hfI, hfL],
        he2.trans (heI.trans heL), hfe2.trans (hfeI.trans hfeL)⟩
      let L1 := if bits = 10 then 7 else 8
      have hclB : L1 + 8 ≤ clks.length := by
        unfold compIterPcs at hcl
        rcases hbits with rfl | rfl
        · by_cases hz : nb - 28 = 0 <;>
            (cases hc : (idx + 1 != 256) <;> simp [L1, hlt, hz, hc] at hcl ⊢ <;> omega)
        · by_cases hz : nb - 22 = 0 <;>
            (cases hc : (idx + 1 != 256) <;> simp [L1, hlt, hz, hc] at hcl ⊢ <;> omega)
      have hsp : clks = clks.take L1 ++ (clks.drop L1).take 7 ++
          (clks.drop (L1 + 7)).take 1 ++ clks.drop (L1 + 8) := by
        have e1 := List.take_append_drop L1 clks
        have e2 := List.take_append_drop 7 (clks.drop L1)
        have e3 := List.take_append_drop 1 (clks.drop (L1 + 7))
        rw [List.drop_drop] at e2 e3
        rw [List.append_assoc, List.append_assoc, e3, e2, e1]
      rw [hsp]
      have hA := hLane (clks.take L1) (by
        rw [List.length_take]; rcases hbits with rfl | rfl <;> (dsimp only [L1]; simp; omega))
      have hB := hIns ((clks.drop L1).take 7) (by
        rw [List.length_take, List.length_drop]
        simp [hlt, fetchPcsOfLeak]; omega)
      have h1L : ((clks.drop (L1 + 7)).take 1).length = 1 := by
        rw [List.length_take, List.length_drop]; omega
      rcases hD1 : (clks.drop (L1 + 7)).take 1 with _ | ⟨kP, _ | _⟩ <;>
        try (rw [hD1] at h1L; simp at h1L)
      have hC := hPop kP
      have hD := hSh (clks.drop (L1 + 8)) (by
        rw [List.length_drop]
        unfold compIterPcs at hcl
        rcases hbits with rfl | rfl
        · by_cases hz : nb - 28 = 0 <;>
            (cases hc : (idx + 1 != 256) <;>
              simp [L1, hlt, hc, fetchPcsOfLeak, hz] at hcl ⊢ <;> omega)
        · by_cases hz : nb - 22 = 0 <;>
            (cases hc : (idx + 1 != 256) <;>
              simp [L1, hlt, hc, fetchPcsOfLeak, hz] at hcl ⊢ <;> omega))
      have ht := ((hA.trans hB).trans hC).trans hD
      unfold compIterPcs
      rcases hbits with rfl | rfl
      · by_cases hz : nb - 28 = 0 <;>
          (cases hc : (idx + 1 != 256) <;>
            simpa [hlt, hc, fetchPcsOfLeak, fetchPcsOfLeak_append, hz, List.append_assoc] using ht)
      · by_cases hz : nb - 22 = 0 <;>
          (cases hc : (idx + 1 != 256) <;>
            simpa [hlt, hc, fetchPcsOfLeak, fetchPcsOfLeak_append, hz, List.append_assoc] using ht)

/-- **`.L_comp_pack` (`0x614..0x6b0` + `.L_wait_fifo_empty`) Full `Core0HostExec` Theorem:**
for `d ∈ {4, 10}` and `fo ∈ {false, true}`, executes all 256 coefficients of `polyA`,
pushes `8 * d` compressed words (`fo = false`) or compares against `8 * d` expected words from
`FIFO0` and pushes `finalDiff` (`fo = true`), waits on `FIFO0`-empty (`0x04c`), and returns to
`.L_cmd_loop` (`0x020`) with fixed secret-independent PC trace `compFullPcs d fo` and `NoFifo3Ops`.
-/
theorem c0_comp_pack_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf expWs : List (BitVec 32)} {bits : Nat} {fo : Bool}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x614#32) (hbits : bits = 4 ∨ bits = 10)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 bits)
    (hx11 : c₀.regs.X11 = if fo then 1#32 else 0#32)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = if !fo then [] else expWs)
    (hexp : fo = true → expWs.length = 8 * bits)
    (hready : (0x01000000#32 &&&
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents) ≠ 0#32) :
    let res := compPackLoop bits fo polyA 256 0 0#32 0 0#32 expWs
    let evEmpty := ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents
    let ops := res.1 ++ (if !fo then [] else [.fifoPush ⟨0, by decide⟩ res.2]) ++
      [.evWait 0x01000000#32 evEmpty]
    let stF := st.set 3 (if fo then 1#32 else 0#32)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (compFullPcs bits fo) ∧
      Core0SramState c₁ sh₁ stF polyA vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  let stF := st.set 3 (if fo then 1#32 else 0#32)
  have hstFL : stF.length = 16 := by simp [stF, hstL]
  have hstF3 : stF[3]'(by omega) = if fo then 1#32 else 0#32 := by simp [stF]
  let proAPc : BitVec 32 := if bits = 10 then 0x62c#32 else 0x630#32
  obtain ⟨cPA, shPA, stPA, pPA, vbPA, rfPA, hProA, hsPA, hpcPA, hregPA, _, hPAev,
      ⟨hstPA, hpPA, hvPA, hPAx5, hPAx6, hPAx12, hPAx13, hPAx14, hPAx15, hPAx27, hPApres⟩,
      hfPA, hePA, hfePA⟩ :=
    c0_lift_subr (lo := 0x614) (hi := 0x62c) (pc₀ := 0x614) (ra := proAPc)
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x5 = c0PolyABase + 512#32 ∧ rf.get .x6 = BitVec.ofNat 32 bits ∧
        rf.get .x12 = 0#32 ∧ rf.get .x13 = 0#32 ∧ rf.get .x14 = c0ZOne ∧
        rf.get .x15 = c0PolyABase ∧ rf.get .x27 = 0#32 ∧
        ∀ r : Reg, r.toNat ∉ [5, 6, 10, 12, 13, 14, 15, 27] →
          rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0CompProA_pure hs₀ hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_comp_proA_ct d st polyA vecBuf R bits fo hstL hpL hvL hbits
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.1)
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.2.2.2.1)
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx10)
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx11) hmem)
  rw [hstPA, hpPA, hvPA] at hsPA
  have hPArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 12, 13, 14, 15, 27] →
      cPA.regs.get r = c₀.regs.get r := fun r hr hnm => by
    rw [hregPA r hr, hPApres r hnm, c₀.toScratchRegFile_get_lt16 hr]
  have hProFull : ∃ (cP : BioCoreState) (shP : BioSharedState),
      Core0HostExec c₀ sh₀ cP shP []
        ([0x614#32, 0x616#32, 0x618#32, 0x61a#32, 0x61c#32, 0x620#32, 0x622#32, 0x624#32,
          0x626#32, 0x628#32] ++ (if bits = 10 then [0x62c#32] else [])) ∧
      Core0SramState cP shP stF polyA vecBuf ∧ Core0RegInv cP.regs ∧ cP.pc = 0x630#32 ∧
      cP.regs.X5 = c0PolyABase + 512#32 ∧ cP.regs.X6 = BitVec.ofNat 32 bits ∧
      cP.regs.X12 = 0#32 ∧ cP.regs.X13 = 0#32 ∧ cP.regs.X14 = c0ZOne ∧
      cP.regs.X15 = c0PolyABase ∧ cP.eventMask = 0#32 ∧
      shP.fifos = sh₀.fifos ∧ shP.eventBits = sh₀.eventBits ∧ shP.fifoEvents = sh₀.fifoEvents := by
    rcases hbits with rfl | rfl
    · refine ⟨cPA, shPA, by simpa [fetchPcsOfLeak] using Core0HostExec.of_coreIoExec hProA,
        hsPA,
          core0RegInv_of_pres hreg₀ hPArc (by decide) (by decide) (by decide) (by decide)
            (by decide),
        hpcPA, (hregPA .x5 (by decide)).trans hPAx5, (hregPA .x6 (by decide)).trans hPAx6,
        (hregPA .x12 (by decide)).trans hPAx12, (hregPA .x13 (by decide)).trans hPAx13,
        (hregPA .x14 (by decide)).trans hPAx14, (hregPA .x15 (by decide)).trans hPAx15,
        hPAev.trans hPAx27, hfPA, hePA, hfePA⟩
    · have hpcPA' : cPA.pc = 0x62c#32 := hpcPA
      obtain ⟨cPB, shPB, stPB, pPB, vbPB, rfPB, hProB, hsPB, hpcPB, hregPB, _, hPBev,
          ⟨hstPB, hpPB, hvPB, hPBx14, hPBpres⟩, hfPB, hePB, hfePB⟩ :=
        c0_lift_subr (lo := 0x62c) (hi := 0x630) (pc₀ := 0x62c) (ra := 0x630#32)
          (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧ rf.get .x14 = c0ZOne ∧
            ∀ r : Reg, r.toNat ≠ 14 → rf.get r = cPA.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide) c0CompProB_pure hsPA hpcPA'
          (fun d R hregs hmem => by
            rw [← hregs]
            exact c0_comp_proB_ct d stF polyA vecBuf R hstFL hpL hvL
              (by rw [hregs, cPA.toScratchRegFile_get_lt16 (by decide),
                hPArc .x8 (by decide) (by decide)]; exact hreg₀.2.2.2.1)
              hmem)
      rw [hstPB, hpPB, hvPB] at hsPB
      have hPBrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 12, 13, 14, 15, 27] →
          cPB.regs.get r = c₀.regs.get r := fun r hr hnm => by
        have h14 : r.toNat ≠ 14 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
          exact hnm.2.2.2.2.2.1
        rw [hregPB r hr, hPBpres r h14, cPA.toScratchRegFile_get_lt16 hr, hPArc r hr hnm]
      have hPBpa : ∀ r : Reg, r.toNat < 16 → r.toNat ≠ 14 → cPB.regs.get r = cPA.regs.get r :=
        fun r hr h14 => by rw [hregPB r hr, hPBpres r h14, cPA.toScratchRegFile_get_lt16 hr]
      refine ⟨cPB, shPB,
        by
          simpa [fetchPcsOfLeak] using (Core0HostExec.of_coreIoExec hProA).trans
            (Core0HostExec.of_coreIoExec hProB),
        hsPB,
          core0RegInv_of_pres hreg₀ hPBrc (by decide) (by decide) (by decide) (by decide)
            (by decide),
        hpcPB, (hPBpa .x5 (by decide) (by decide)).trans ((hregPA .x5 (by decide)).trans hPAx5),
        (hPBpa .x6 (by decide) (by decide)).trans ((hregPA .x6 (by decide)).trans hPAx6),
        (hPBpa .x12 (by decide) (by decide)).trans ((hregPA .x12 (by decide)).trans hPAx12),
        (hPBpa .x13 (by decide) (by decide)).trans ((hregPA .x13 (by decide)).trans hPAx13),
        (hregPB .x14 (by decide)).trans hPBx14,
        (hPBpa .x15 (by decide) (by decide)).trans ((hregPA .x15 (by decide)).trans hPAx15),
        by rw [hPBev, hPBpres .x27 (by decide), cPA.toScratchRegFile_get_x27, hPAev, hPAx27],
        hfPB.trans hfPA, hePB.trans hePA, hfePB.trans hfePA⟩
  obtain ⟨cP, shP, hProH, hsP, hregP, hpcP, hPx5, hPx6, hPx12, hPx13, hPx14, hPx15, hPx27,
      hfP, heP, hfeP⟩ := hProFull
  have hLoop : ∀ (n idx nb : Nat) (bb diff : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
      (ws' : List (BitVec 32)),
      idx + n = 256 → 1 ≤ n → nb < 32 →
      (fo = true → ws'.length = compPackWordCount bits n nb) →
      Core0SramState c sh stF polyA vecBuf → Core0RegInv c.regs →
      c.pc = 0x630#32 → c.regs.X5 = c0PolyABase + 512#32 →
      c.regs.X6 = BitVec.ofNat 32 bits → c.regs.X12 = bb →
      c.regs.X13 = BitVec.ofNat 32 nb → c.regs.X14 = c0ZOne →
      c.regs.X15 = c0PolyABase + BitVec.ofNat 32 (2 * idx) → c.eventMask = diff →
      (sh.fifos.get ⟨0, by decide⟩).entries = (if !fo then [] else ws') →
      let res := compPackLoop bits fo polyA n idx bb nb diff ws'
      ∃ (cF : BioCoreState) (shF : BioSharedState),
        Core0HostExec c sh cF shF res.1 (compLoopPcs bits fo n idx nb) ∧
        Core0SramState cF shF stF polyA vecBuf ∧ Core0RegInv cF.regs ∧
        cF.pc = (if !fo then 0x04c#32 else 0x6a8#32) ∧ cF.eventMask = res.2 ∧
        (shF.fifos.get ⟨0, by decide⟩).entries = [] ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shF.fifos.get fid = sh.fifos.get fid) ∧
        shF.eventBits = sh.eventBits ∧ shF.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ h1; omega
    | succ m ih =>
      intro idx nb bb diff c sh ws' hsum _ hnb hws' hs hreg hpcC hx5C hx6C hx12C hx13C hx14C hx15C
        hx27C hf0C
      dsimp only
      let q := compLaneStep bits (words32GetHalf polyA idx (by omega))
      let bb1 := bb ||| (q <<< nb)
      let nb' := if nb + bits < 32 then nb + bits else nb + bits - 32
      let bb' := if nb + bits < 32 then bb1 else if nb' = 0 then 0#32 else q >>> (bits - nb')
      have hnb' : nb' < 32 := by dsimp only [nb']; rcases hbits with rfl | rfl <;> (split <;> omega)
      have hStep : ∃ (c1 : BioCoreState) (sh1 : BioSharedState) (wsNext : List (BitVec 32))
          (ops1 : List BioIoOp) (diff1 : BitVec 32),
          Core0HostExec c sh c1 sh1 ops1 (compIterPcs bits fo idx nb) ∧
          Core0SramState c1 sh1 stF polyA vecBuf ∧ Core0RegInv c1.regs ∧
          c1.pc = (if idx + 1 != 256 then 0x630#32 else if !fo then 0x04c#32 else 0x6a8#32) ∧
          c1.regs.X5 = c0PolyABase + 512#32 ∧ c1.regs.X6 = BitVec.ofNat 32 bits ∧
          c1.regs.X12 = bb' ∧ c1.regs.X13 = BitVec.ofNat 32 nb' ∧ c1.regs.X14 = c0ZOne ∧
          c1.regs.X15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧ c1.eventMask = diff1 ∧
          (sh1.fifos.get ⟨0, by decide⟩).entries = (if !fo then [] else wsNext) ∧
          (fo = true → wsNext.length = compPackWordCount bits m nb') ∧
          (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh1.fifos.get fid = sh.fifos.get fid) ∧
          sh1.eventBits = sh.eventBits ∧ sh1.fifoEvents = sh.fifoEvents ∧
          compPackLoop bits fo polyA (m + 1) idx bb nb diff ws' =
            (ops1 ++ (compPackLoop bits fo polyA m (idx + 1) bb' nb' diff1 wsNext).1,
             (compPackLoop bits fo polyA m (idx + 1) bb' nb' diff1 wsNext).2) := by
        by_cases hlt : nb + bits < 32
        · obtain ⟨c1, sh1, hOne, hs1, hreg1, hpc1, h1x5, h1x6, h1x12, h1x13, h1x14, h1x15, h1x27,
              hf1, he1, hfe1⟩ :=
            c0_comp_iter_exec (rest := []) (expW := 0#32) hbits (by omega) hnb hs hreg hstF3 hpcC
              hx5C hx6C hx12C hx13C hx14C hx15C hx27C (fun h => absurd hlt h)
          refine ⟨c1, sh1, ws', [], diff, by simpa [hlt] using Core0HostExec.of_coreIoExec hOne,
            hs1, hreg1, hpc1, h1x5, h1x6, h1x12, h1x13, h1x14, h1x15, by simpa [hlt] using h1x27,
            by rw [hf1, ite_eq_left hlt]; exact hf0C,
            fun hfo => by
              have := hws' hfo
              simp [compPackWordCount, hlt, nb'] at this ⊢
              exact this,
            fun fid _ => by rw [hf1, ite_eq_left hlt], he1, hfe1, ?_⟩
          conv => lhs; unfold compPackLoop
          simp [hlt, dite_eq_left (show idx < 2 * polyA.length by omega), q, bb1, nb', bb']
        · cases fo
          · have hw0 : (sh.fifos.get ⟨0, by decide⟩).writable = true := by
              unfold BioFifo.writable; rw [hf0C]; simp [bioFifoDepth]
            obtain ⟨c1, sh1, hOne, hs1, hreg1, hpc1, h1x5, h1x6, h1x12, h1x13, h1x14, h1x15, h1x27,
                hf1, he1, hfe1⟩ :=
              c0_comp_iter_exec (rest := []) (expW := 0#32) hbits (by omega) hnb hs hreg hstF3 hpcC
                hx5C hx6C hx12C hx13C hx14C hx15C hx27C (fun _ => by simpa using hw0)
            let shD : BioSharedState :=
              { sh1 with fifos := sh1.fifos.set ⟨0, by decide⟩ (sh1.fifos.get ⟨0,
                by decide⟩).pop.2 }
            have hf10 : (sh1.fifos.get ⟨0, by decide⟩).entries = [bb1] := by
              rw [hf1, ite_eq_right hlt]
              simp only [Bool.not_false, ↓reduceIte, Vec4.get_set_same]
              unfold BioFifo.push BioFifo.writable
              rw [hf0C]
              simp [bioFifoDepth]
              rfl
            have hEx := (Core0HostExec.of_coreIoExec hOne).trans
              (Core0HostExec.hostDrain0 hf10 (Core0HostExec.refl c1 shD))
            have hD0 : (shD.fifos.get ⟨0, by decide⟩).entries = [] := by
              dsimp only [shD]
              rw [Vec4.get_set_same]
              cases hf : sh1.fifos.get ⟨0, by decide⟩ with
              | mk es lr =>
                simp only [hf] at hf10
                simp [BioFifo.pop, hf10]
            refine ⟨c1, shD, ws', [.fifoPush ⟨0, by decide⟩ bb1], diff, by simpa [hlt] using hEx,
              ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
                hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩,
              hreg1, hpc1, h1x5, h1x6, h1x12, h1x13, h1x14, h1x15, by simpa [hlt] using h1x27,
              by simpa using hD0,
              (fun h => Bool.noConfusion h),
              fun fid hne => by
                dsimp only [shD]
                rw [Vec4.get_set_of_ne _ (Ne.symm hne), hf1, ite_eq_right hlt]
                simp only [Bool.not_false, ↓reduceIte, Vec4.get_set_of_ne _ (Ne.symm hne)],
              he1, hfe1, ?_⟩
            conv => lhs; unfold compPackLoop
            simp [hlt, dite_eq_left (show idx < 2 * polyA.length by omega), q, bb1, nb', bb']
          · have hlen := hws' rfl
            simp only [compPackWordCount, hlt, ↓reduceIte] at hlen
            match ws', hlen, hf0C with
            | [], hlen, _ => simp at hlen; omega
            | w :: wsRest, hlen, hf0C =>
              have hrestL : wsRest.length = compPackWordCount bits m nb' := by
                simp only [List.length_cons] at hlen
                dsimp only [nb']
                rw [ite_eq_right hlt]
                omega
              obtain ⟨c1, sh1, hOne, hs1, hreg1, hpc1, h1x5, h1x6, h1x12, h1x13, h1x14, h1x15,
                h1x27,
                  hf1, he1, hfe1⟩ :=
                c0_comp_iter_exec (rest := wsRest) (expW := w) hbits (by omega) hnb hs hreg hstF3
                  hpcC hx5C hx6C hx12C hx13C hx14C hx15C hx27C (fun _ => by simpa using hf0C)
              have hf1E : (sh1.fifos.get ⟨0, by decide⟩).entries = wsRest := by
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf0C
                rw [hf1, ite_eq_right hlt]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
                cases hf : sh.fifos.get ⟨0, by decide⟩ with
                | mk es lr =>
                  simp only [hf] at hf0C
                  simp [BioFifo.pop, hf0C]
              refine ⟨c1, sh1, wsRest, [.fifoPop ⟨0, by decide⟩ w], diff ||| (w ^^^ bb1),
                by simpa [hlt] using Core0HostExec.of_coreIoExec hOne,
                hs1, hreg1, hpc1, h1x5, h1x6, h1x12, h1x13, h1x14, h1x15,
                by simpa [hlt] using h1x27,
                by simpa using hf1E,
                fun _ => hrestL,
                fun fid hne => by
                  rw [hf1, ite_eq_right hlt]
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Vec4.get_set_of_ne _ (Ne.symm hne)],
                he1, hfe1, ?_⟩
              conv => lhs; unfold compPackLoop
              simp [hlt, dite_eq_left (show idx < 2 * polyA.length by omega), q, bb1, nb', bb']
      obtain ⟨c1, sh1, wsNext, ops1, diff1, hEx1, hs1, hreg1, hpc1, h1x5, h1x6, h1x12, h1x13,
          h1x14, h1x15, h1x27, hf1, hwsNext, hf1Oth, he1, hfe1, hloopEq⟩ := hStep
      rw [hloopEq]
      cases m with
      | zero =>
        have hEnd : (idx + 1 != 256) = false := by rw [show idx + 1 = 256 by omega]; rfl
        have hpc1' : c1.pc = (if !fo then 0x04c#32 else 0x6a8#32) := by simpa [hEnd] using hpc1
        have hf1Nil : (sh1.fifos.get ⟨0, by decide⟩).entries = [] := by
          cases fo
          · simpa using hf1
          · have h0 := hwsNext rfl
            simp only [compPackWordCount] at h0
            rw [List.eq_nil_of_length_eq_zero h0] at hf1
            simpa using hf1
        refine ⟨c1, sh1, ?_, hs1, hreg1, hpc1', h1x27, hf1Nil, hf1Oth, he1, hfe1⟩
        simpa [compPackLoop, compLoopPcs, nb'] using hEx1
      | succ m' =>
        have hCont : (idx + 1 != 256) = true := by simp only [bne_iff_ne, ne_eq]; omega
        have hpc1' : c1.pc = 0x630#32 := by simpa [hCont] using hpc1
        obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hFx27, hfF0, hfFOth, heF, hfeF⟩ :=
          ih (idx + 1) nb' bb' diff1 c1 sh1 wsNext (by omega) (by omega) hnb' hwsNext hs1 hreg1
            hpc1' h1x5 h1x6 h1x12 h1x13 h1x14 h1x15 h1x27 hf1
        refine ⟨cF, shF, ?_, hsF, hregF, hpcF, hFx27, hfF0,
          fun fid hne => (hfFOth fid hne).trans (hf1Oth fid hne),
          heF.trans he1, hfeF.trans hfe1⟩
        have hlp : compLoopPcs bits fo (m' + 2) idx nb =
            compIterPcs bits fo idx nb ++ compLoopPcs bits fo (m' + 1) (idx + 1) nb' := rfl
        rw [hlp]
        exact hEx1.trans hRest
  have hwc : compPackWordCount bits 256 0 = 8 * bits := by
    rcases hbits with rfl | rfl
    · exact compPackWordCount_4
    · exact compPackWordCount_10
  obtain ⟨cL, shL, hRun, hsL, hregL, hpcL, hLx27, hfL0, hfLOth, heL, hfeL⟩ :=
    hLoop 256 0 0 0#32 0#32 cP shP expWs rfl (by decide) (by decide)
      (fun h => by rw [hwc]; exact hexp h) hsP hregP hpcP hPx5 hPx6 hPx12 hPx13 hPx14
      (by simpa using hPx15) hPx27 (by rw [hfP]; exact hf0)
  have hEpi : ∃ (cE : BioCoreState) (shE : BioSharedState),
      Core0HostExec cL shL cE shE
        (if !fo then [] else [.fifoPush ⟨0,
          by decide⟩ (compPackLoop bits fo polyA 256 0 0#32 0 0#32 expWs).2])
        (if !fo then [] else [0x6a8#32, 0x6ac#32]) ∧
      Core0SramState cE shE stF polyA vecBuf ∧ Core0RegInv cE.regs ∧ cE.pc = 0x04c#32 ∧
      (shE.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = shL.fifos.get fid) ∧
      shE.eventBits = shL.eventBits ∧ shE.fifoEvents = shL.fifoEvents := by
    cases fo
    · exact ⟨cL, shL, Core0HostExec.refl cL shL, hsL, hregL, hpcL, hfL0, fun _ _ => rfl, rfl, rfl⟩
    · have hpcL' : cL.pc = 0x6a8#32 := hpcL
      obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hsL.2.2.1 0x6a8 4
        (.ADDI .x16 .x27 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
      rw [← hpcL'] at hdec0
      let diffF := (compPackLoop bits true polyA 256 0 0#32 0 0#32 expWs).2
      let cEp : BioCoreState := { cL with pc := 0x6ac#32 }
      let shEp : BioSharedState :=
        { shL with fifos := shL.fifos.set ⟨0, by decide⟩ ((shL.fifos.get ⟨0,
          by decide⟩).push diffF) }
      have hPushE : ∀ clk,
          CoreIoExec 0 cL shL [clk] cEp shEp [.fifoPush ⟨0, by decide⟩ diffF] [0x6a8#32] :=
            fun clk => by
        have h := c0_step_fifoPush (fid := ⟨0, by decide⟩) (rs := .x27) (isAdd := false) clk
          hsL.1 hsL.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide)
          (by unfold BioFifo.writable; rw [hfL0]; decide)
        have hv27 : getBioScratch cL .x27 = diffF := hLx27
        rw [hpcL', hsz0, hv27, show ((0x6a8#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
          0x6ac#32 by decide] at h
        exact h
      have hsEp : Core0SramState cEp shEp stF polyA vecBuf :=
        ⟨hsL.1, hsL.2.1, hsL.2.2.1, hstFL, hpL, hvL,
          hsL.2.2.2.2.2.2.1, hsL.2.2.2.2.2.2.2.1, hsL.2.2.2.2.2.2.2.2⟩
      obtain ⟨cJ, shJ, stJ, pJ, vbJ, rfJ, hJmp, hsJ, hpcJ, hregJ, _, _,
          ⟨hstJ, hpJ, hvJ, hJrf⟩, hfJ, heJ, hfeJ⟩ :=
        c0_lift_subr (lo := 0x6ac) (hi := 0x6b0) (pc₀ := 0x6ac) (ra := 0x04c#32)
          (L := [.fetch 0x6ac#32 4, .jump])
          (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧ rf = cEp.toScratchRegFile)
          (by decide) (by decide) (by decide) (by decide) c0CompEnd_pure hsEp rfl
          (fun d R hregs hmem => by
            bct_step ⟨.JAL .x0 (.int64 (-1632))⟩
            bct_jmp 0x6ac 0x6b0 (-1632) 0x04c
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x04c (by decide)).symm,
              ⟨stF, polyA, vecBuf, hstFL, hpL, hvL, hmem, rfl, rfl, rfl, hregs⟩, rfl⟩)
      rw [hstJ, hpJ, hvJ] at hsJ
      let shD : BioSharedState :=
        { shJ with fifos := shJ.fifos.set ⟨0, by decide⟩ (shJ.fifos.get ⟨0, by decide⟩).pop.2 }
      have hfJ0 : (shJ.fifos.get ⟨0, by decide⟩).entries = [diffF] := by
        rw [hfJ]; dsimp only [shEp]; rw [Vec4.get_set_same]
        unfold BioFifo.push BioFifo.writable; rw [hfL0]; simp [bioFifoDepth]
      have hPushH : Core0HostExec cL shL cEp shEp [.fifoPush ⟨0, by decide⟩ diffF] [0x6a8#32] :=
        Core0HostExec.of_coreIoExec (pcs := [0x6a8#32]) fun clks h => by
          match clks, h with | [k], _ => exact hPushE k
      have hEx := (hPushH.trans (Core0HostExec.of_coreIoExec hJmp)).trans
        (Core0HostExec.hostDrain0 hfJ0 (Core0HostExec.refl cJ shD))
      have hJrc : ∀ r : Reg, r.toNat < 16 → cJ.regs.get r = cL.regs.get r := fun r hr => by
        rw [hregJ r hr, hJrf, cEp.toScratchRegFile_get_lt16 hr]
      refine ⟨cJ, shD, by simpa [fetchPcsOfLeak] using hEx,
        ⟨hsJ.1, hsJ.2.1, hsJ.2.2.1, hsJ.2.2.2.1, hsJ.2.2.2.2.1, hsJ.2.2.2.2.2.1,
          hsJ.2.2.2.2.2.2.1, hsJ.2.2.2.2.2.2.2.1, hsJ.2.2.2.2.2.2.2.2⟩,
        core0RegInv_of_pres (clob := []) hregL (fun r hr _ => hJrc r hr)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hpcJ,
        by
          dsimp only [shD]; rw [Vec4.get_set_same]
          cases hf : shJ.fifos.get ⟨0, by decide⟩ with
          | mk es lr => simp only [hf] at hfJ0; simp [BioFifo.pop, hfJ0],
        fun fid hne => by
          dsimp only [shD]
          rw [Vec4.get_set_of_ne _ (Ne.symm hne), hfJ]
          exact Vec4.get_set_of_ne _ (Ne.symm hne) _,
        heJ, hfeJ⟩
  obtain ⟨cE, shE, hEpiEx, hsE, hregE, hpcE, hfE0, hfEOth, heE, hfeE⟩ := hEpi
  have haggEq : shE.aggregatedEvents =
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [heE, heL, heP, hfeE, hfeL, hfeP]
    congr 1
    apply evalFifoEventBits_eq_of_len
    intro fid
    by_cases h0 : fid = ⟨0, by decide⟩
    · subst h0
      rw [hfE0, Vec4.get_set_same]
    · rw [hfEOth fid h0, hfLOth fid h0, hfP, Vec4.get_set_of_ne _ (Ne.symm h0)]
  obtain ⟨cF, shF, hWait, hsF, hregF, hpcF, hfF, heF, hfeF⟩ :=
    c0_wait_fifo_empty_exec hsE hregE hpcE (by rw [haggEq]; exact hready)
  refine ⟨cF, shF, ?_, hsF, hregF, hpcF,
    by rw [hfF]; exact hfE0,
    fun fid hne => by rw [hfF]; exact (hfEOth fid hne).trans ((hfLOth fid hne).trans (by rw [hfP])),
    heF.trans (heE.trans (heL.trans heP)), hfeF.trans (hfeE.trans (hfeL.trans hfeP))⟩
  have hWaitH := Core0HostExec.of_coreIoExec (pcs := [0x04c#32, 0x050#32, 0x054#32, 0x056#32]) hWait
  have hAll := ((hProH.trans hRun).trans hEpiEx).trans hWaitH
  rw [haggEq] at hAll
  simpa [compFullPcs, List.append_assoc] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
