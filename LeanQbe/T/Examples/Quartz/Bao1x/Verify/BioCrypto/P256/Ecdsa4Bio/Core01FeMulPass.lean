/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01FeMul
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 `fe_mul` Pass Multiply (`Ecdsa4Bio.Core01FeMulPass`)

Verifies the complete 4×8 Comba pass multiply (`0x01dc..0x03e8`) of `fe_mul` (`FE_MUL_E10_COMPACT`)
**ONCE** for both `p256_4core_c0` (`cid = 0`, FIFO `x16`) and `p256_4core_c1` (`cid = 1`, FIFO
`x17`), matching `Core01FeMulMath.c1m2PassMul`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `j = 0` Step (`0x01dc..0x0238`) -/

private def step0PreInsns : List (Nat × Instr) :=
  [ (2, ⟨.LW .s0 ⟨.a1, .int64 0⟩⟩),
    (2, ⟨.LW .s1 ⟨.a1, .int64 4⟩⟩),
    (4, ⟨.LW .gp ⟨.a1, .int64 8⟩⟩),
    (4, ⟨.LW .tp ⟨.a1, .int64 12⟩⟩),
    (4, ⟨.LW .x27 ⟨.a2, .int64 0⟩⟩),
    (4, ⟨.MUL .a3 .s0 .x27⟩),
    (4, ⟨.MULHU .ra .s0 .x27⟩) ]

private noncomputable def step0PostInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADD .ra .ra .a5⟩),
    (4, ⟨.MUL .t1 .s1 .x27⟩),
    (4, ⟨.MULHU .a4 .s1 .x27⟩),
    (4, ⟨.ADD .t1 .t1 .ra⟩),
    (4, ⟨.SLTU .a5 .t1 .ra⟩),
    (4, ⟨.MUL .t2 .gp .x27⟩),
    (4, ⟨.MULHU .ra .gp .x27⟩),
    (2, ⟨.ADD .a4 .a4 .a5⟩),
    (2, ⟨.ADD .t2 .t2 .a4⟩),
    (4, ⟨.SLTU .a5 .t2 .a4⟩),
    (4, ⟨.MUL .x26 .tp .x27⟩),
    (4, ⟨.MULHU .t0 .tp .x27⟩),
    (2, ⟨.ADD .ra .ra .a5⟩),
    (2, ⟨.ADD .x26 .x26 .ra⟩),
    (4, ⟨.SLTU .a5 .x26 .ra⟩),
    (4, ⟨.ADD .t0 .t0 .a5⟩),
    (2, ⟨.ADDI .a1 .x0 (.int64 2)⟩),
    (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

/-- Exact 28-element PC trace of `j = 0` (`0x01dc..0x0238`). -/
def feMulStep0Pcs : List (BitVec 32) :=
  ([0x1dc, 0x1de, 0x1e0, 0x1e4, 0x1e8, 0x1ec, 0x1f0,
    0x1f4, 0x1f8, 0x1fc,
    0x1fe, 0x200, 0x204, 0x208, 0x20c, 0x210, 0x214, 0x218, 0x21a,
    0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c, 0x230, 0x234, 0x236]).map (BitVec.ofNat 32)

/-- Instant `O(block.length)` `checkStraightLineBlock` certificate on `c01TextBytes cid`. -/
theorem c01_sl_of_half {cid : CoreId} {off : Nat} {block : List (Nat × Instr)}
    (hev : off % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c01TextWords cid)).drop (off / 2)) block =
      true) :
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 off) block =
      true := by
  rw [show off = 2 * (off / 2) by omega]
  exact checkStraightLineBlock_of_halfStream (by simpa using c01TextWords_fit cid) (by decide) hchk

/-- Instant `O(1)` `fetchDecode` certificate on `c01TextBytes cid`. -/
theorem c01_fd_of_half {cid : CoreId} {off sz : Nat} {ins : Instr}
    (hev : off % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c01TextWords cid)).drop (off / 2))
      [(sz, ins)] = true) :
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 off) = some (sz, ins) := by
  have h := c01_sl_of_half hev hchk
  simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem c01_step0_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x1dc) step0PreInsns = true ∧
    checkBioInsnAt (c01TextWords cid) (0x1f4 / 2) 4
      (.ADD .a4 .a3 (fifoReg (c01PrivFifo cid))) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x1f8) [(4, ⟨.SLTU .a5 .a4 .a3⟩)] = true ∧
    checkBioInsnAt (c01TextWords cid) (0x1fc / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a4) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x1fe) step0PostInsns = true ∧
    (feMulStep0Pcs.take 7).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    [0x1f8#32].all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    (feMulStep0Pcs.drop 10).all (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel),
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Helper: extract 1 word from `Words8In` at index `k < 8` with offset `4 * k`. -/
theorem words8In_at {dm : Mem 32} {base : BitVec 32} {ws : List (BitVec 32)}
    (h : Words8In dm base ws) (k : Nat) (hk : k < 8) :
    ∃ R : Mem 32 → Prop,
      dm =⋆ Eq ((UInt32.ofBitVec (ws.getD k 0#32)).At (base + BitVec.ofNat 32 (4 * k))) ⋆ R :=
  h.2 k hk

/-- `j = 0` step (`0x01dc..0x0238`) for Core 0 & Core 1 matching `c1m2Step0`. -/
theorem c01_fe_mul_step0 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {aPtr bPtr a0V a1V a2V a3V b0V w0V : BitVec 32}
    {wRest : List (BitVec 32)} {Ra0 Ra1 Ra2 Ra3 Rb0 : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x1dc)
    (ha1 : ks₀.data.regs.get .a1 = aPtr) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (halA : isAligned .W32 aPtr = true) (halB : isAligned .W32 bPtr = true)
    (hA0 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a0V).At aPtr) ⋆ Ra0)
    (hA1 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a1V).At (aPtr + 4#32)) ⋆ Ra1)
    (hA2 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a2V).At (aPtr + 8#32)) ⋆ Ra2)
    (hA3 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a3V).At (aPtr + 12#32)) ⋆ Ra3)
    (hB0 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b0V).At bPtr) ⋆ Rb0)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = w0V :: wRest)
    (hflen : wRest.length < 9) :
    let (s0, r0, r1, r2, r3) := c1m2Step0 a0V a1V a2V a3V b0V w0V
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulStep0Pcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          [.fifoPop (c01PrivFifo cid) w0V, .fifoPush (c01PrivFifo cid) s0] feMulStep0Pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 0x238 ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .s0 = a0V ∧ ks'.data.regs.get .s1 = a1V ∧
      ks'.data.regs.get .gp = a2V ∧ ks'.data.regs.get .tp = a3V ∧
      ks'.data.regs.get .t1 = r0 ∧ ks'.data.regs.get .t2 = r1 ∧
      ks'.data.regs.get .x26 = r2 ∧ ks'.data.regs.get .t0 = r3 ∧
      ks'.data.regs.get .a1 = 2#32 ∧ ks'.data.regs.get .a2 = bPtr ∧
      ks'.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = wRest ++ [s0] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  obtain ⟨hpreChk, hpopChk, hmidChk, hpushChk, hpostChk, hpPre, hpMid, hpPost⟩ :=
    c01_step0_checks hcid
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha1 ha2 hA0 hA1 hA2 hA3 hB0 hlocal₀
  subst hpc₀
  -- 1. Pure pre: `0x1dc..0x1f4`
  let L1 : LeakTrace 32 :=
    [ .fetch 0x1dc#32 2, .load aPtr .W32,
      .fetch 0x1de#32 2, .load (aPtr + 4#32) .W32,
      .fetch 0x1e0#32 4, .load (aPtr + 8#32) .W32,
      .fetch 0x1e4#32 4, .load (aPtr + 12#32) .W32,
      .fetch 0x1e8#32 4, .load bPtr .W32,
      .fetch 0x1ec#32 4, .fetch 0x1f0#32 4 ]
  have hpcs1 : fetchPcsOfLeak L1 = feMulStep0Pcs.take 7 := by
    simp [L1, fetchPcsOfLeak, feMulStep0Pcs]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_block (L := L1) (pcs := feMulStep0Pcs.take 7)
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x1f4 ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .s0 = a0V ∧ ks.data.regs.get .s1 = a1V ∧
        ks.data.regs.get .gp = a2V ∧ ks.data.regs.get .tp = a3V ∧
        ks.data.regs.get .x27 = b0V ∧ ks.data.regs.get .a3 = a0V * b0V ∧
        ks.data.regs.get .ra = rvMulhu32 a0V b0V ∧
        ∀ r : Reg, r = .a0 ∨ r = .a2 ∨ r = .sp → ks.data.regs.get r = rf0.get r)
      hrel₀ hlocal₀ hpcs1 hpPre hpreChk (by
        unfold step0PreInsns
        refine sl_lw (a := aPtr) (v := a0V) (R := Ra0)
          (by rw [ha1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
          hA0 halA fun r1 hr1 => ?_
        refine sl_lw (a := aPtr + 4#32) (v := a1V) (R := Ra1)
          (by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha1]; rfl)
          hA1 (isAligned_w32_add halA 4 (by decide)) fun r2 hr2 => ?_
        refine sl_lw (a := aPtr + 8#32) (v := a2V) (R := Ra2)
          (by
            rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
            RegFile.get_set_of_ne _ (by decide), ha1]; rfl)
          hA2 (isAligned_w32_add halA 8 (by decide)) fun r3 hr3 => ?_
        refine sl_lw (a := aPtr + 12#32) (v := a3V) (R := Ra3)
          (by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
            RegFile.get_set_of_ne _ (by decide), hr1,
            RegFile.get_set_of_ne _ (by decide), ha1]; rfl)
          hA3 (isAligned_w32_add halA 12 (by decide)) fun r4 hr4 => ?_
        refine sl_lw (a := bPtr) (v := b0V) (R := Rb0)
          (by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
            RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), ha2,
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
          hB0 halB fun r5 hr5 => ?_
        have hr5s0 : r5.get .s0 = a0V := by
          rw [hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_same _ (by decide)]
        have hr5x27 : r5.get .x27 = b0V := by rw [hr5, RegFile.get_set_same _ (by decide)]
        refine sl_mul (v := a0V * b0V) (by rw [hr5s0, hr5x27]) fun r6 hr6 => ?_
        refine sl_mulhu (v := rvMulhu32 a0V b0V) (by
          rw [hr6, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5s0, hr5x27, rvMulhu_eq_rvMulhu32]) fun r7 hr7 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5s0]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_same _ (by decide)]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_same _ (by decide)]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5x27]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide)]
        · rw [hr7, RegFile.get_set_same _ (by decide)]
        · intro r hr
          rcases hr with rfl | rfl | rfl <;>
            rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
              hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
              hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
              hr1, RegFile.get_set_of_ne _ (by decide)]
        · simp [L1])
  rcases hP1 with ⟨hpc1, hdm1, hs0_1, hs1_1, hgp_1, htp_1, hx27_1, ha3_1, hra_1, hoth1⟩
  -- 2. IO pop: `0x1f4`: `ADD a4 a3 FIFO`
  have hc1pc : c1.pc = BitVec.ofNat 32 (2 * (0x1f4 / 2)) := core_pc_of_pcAt hrel1 hpc1
  have hfif1_eq : (sh1.fifos.get fid).entries = w0V :: wRest := by rw [hfif1]; exact hfif
  have ⟨hE2_1, hrel2⟩ := step_popFifo_add hrel1 hc1pc (by decide) hpopChk
    (by decide) (by decide) (by decide) hfif1_eq
  let sh2 := { sh1 with fifos := sh1.fifos.set fid (sh1.fifos.get fid).pop.2 }
  let ks2 : MachineState 32 :=
    { data := { ks1.data with regs := ks1.data.regs.set .a4 (ks1.data.regs.get .a3 + w0V) }
      pc := Int64.ofBitVec ((c1.pc + BitVec.ofNat 32 4).zeroExtend 64) }
  have hpc2 : ks2.pc = pcAt 0#32 0x1f8 := by
    dsimp only [ks2, pcAt]; rw [core_pc_of_pcAt hrel1 hpc1]; rfl
  let s0V := a0V * b0V + w0V
  let c0aV : BitVec 32 := if s0V.ult (a0V * b0V) then 1#32 else 0#32
  have hks2_eq : ks2 = ⟨⟨ks1.data.regs.set .a4 s0V, dm0, ks1.data.csrs⟩, pcAt 0#32 0x1f8⟩ := by
    have hd : ks2.data = ⟨ks1.data.regs.set .a4 s0V, dm0, ks1.data.csrs⟩ := by
      change { ks1.data with regs := ks1.data.regs.set .a4 (ks1.data.regs.get .a3 + w0V) } = _
      rw [ha3_1, ← hdm1]
    show Kraken.MachineState.mk ks2.data ks2.pc = _
    rw [hd, hpc2]
  -- 3. Pure mid: `0x1f8`: `SLTU a5 a4 a3`
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_block (ks₀ := ks2) (L := [.fetch 0x1f8#32 4]) (pcs := [0x1f8#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x1fc ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .a5 = c0aV ∧ ks.data.regs.get .a4 = s0V ∧
        ∀ r : Reg, r ≠ .a4 → r ≠ .a5 → ks.data.regs.get r = ks1.data.regs.get r)
      hrel2 (by rw [show ks2.data.dmem = dm0 from hdm1]; exact hlocal₀) (by rfl) hpMid
      (by
        rw [hpc2]; exact hmidChk) (by
        rw [hks2_eq]
        refine sl_sltu (v := c0aV) (by
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            ha3_1]) fun r1 hr1 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr1, RegFile.get_set_same _ (by decide)]
        · rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
        · intro r ha4 ha5
          rw [hr1, RegFile.get_set_of_ne _ ha5.symm, RegFile.get_set_of_ne _ ha4.symm])
  rcases hP3 with ⟨hpc3, hdm3, ha5_3, ha4_3, hoth3⟩
  -- 4. IO push: `0x1fc`: `ADD FIFO x0 a4`
  have hc3pc : c3.pc = BitVec.ofNat 32 (2 * (0x1fc / 2)) := core_pc_of_pcAt hrel3 hpc3
  have hsh3_ent : (sh3.fifos.get fid).entries = wRest := by
    rw [hfif3]; dsimp only [sh2]; rw [Vec4.get_set_same]
    exact bioFifo_pop_entries _ w0V wRest hfif1_eq
  have hsh3_w : (sh3.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hsh3_ent]; exact decide_eq_true hflen
  have ⟨hE4_1, hrel4⟩ := step_pushFifo hrel3 hc3pc (by decide) hpushChk (by decide) hsh3_w
  let sh4 :=
    { sh3 with fifos := sh3.fifos.set fid ((sh3.fifos.get fid).push (ks3.data.regs.get .a4)) }
  let ks4 : MachineState 32 :=
    { ks3 with pc := Int64.ofBitVec ((c3.pc + BitVec.ofNat 32 2).zeroExtend 64) }
  have hpc4 : ks4.pc = pcAt 0#32 0x1fe := by
    dsimp only [ks4, pcAt]; rw [core_pc_of_pcAt hrel3 hpc3]; rfl
  have hks4_eq : ks4 = ⟨⟨ks3.data.regs, dm0, ks3.data.csrs⟩, pcAt 0#32 0x1fe⟩ := by
    have hd : ks4.data = ⟨ks3.data.regs, dm0, ks3.data.csrs⟩ := by
      change ks3.data = _
      rw [← hdm3]
    show Kraken.MachineState.mk ks4.data ks4.pc = _
    rw [hd, hpc4]
  -- 5. Pure post: `0x1fe..0x238`
  let c0V := rvMulhu32 a0V b0V + c0aV
  let t1V := a1V * b0V + c0V
  let c1aV : BitVec 32 := if t1V.ult c0V then 1#32 else 0#32
  let c1V := rvMulhu32 a1V b0V + c1aV
  let t2V := a2V * b0V + c1V
  let c2aV : BitVec 32 := if t2V.ult c1V then 1#32 else 0#32
  let c2V := rvMulhu32 a2V b0V + c2aV
  let x26V := a3V * b0V + c2V
  let c3aV : BitVec 32 := if x26V.ult c2V then 1#32 else 0#32
  let t0V := rvMulhu32 a3V b0V + c3aV
  let L5 : LeakTrace 32 := (feMulStep0Pcs.drop 10).zip
    [2, 4, 4, 4, 4, 4, 4, 2, 2, 4, 4, 4, 2, 2, 4, 4, 2, 2]
    |>.map fun (p, s) => .fetch p s
  have hpcs5 : fetchPcsOfLeak L5 = feMulStep0Pcs.drop 10 := by
    simp [L5, fetchPcsOfLeak, feMulStep0Pcs]
  have hs0_3 : ks3.data.regs.get .s0 = a0V := by rw [hoth3 .s0 (by decide) (by decide), hs0_1]
  have hs1_3 : ks3.data.regs.get .s1 = a1V := by rw [hoth3 .s1 (by decide) (by decide), hs1_1]
  have hgp_3 : ks3.data.regs.get .gp = a2V := by rw [hoth3 .gp (by decide) (by decide), hgp_1]
  have htp_3 : ks3.data.regs.get .tp = a3V := by rw [hoth3 .tp (by decide) (by decide), htp_1]
  have hx27_3 : ks3.data.regs.get .x27 = b0V := by rw [hoth3 .x27 (by decide) (by decide), hx27_1]
  have hra_3 : ks3.data.regs.get .ra = rvMulhu32 a0V b0V := by
    rw [hoth3 .ra (by decide) (by decide), hra_1]
  obtain ⟨c5, sh5, ks5, hE5, hrel5, hP5, hdom5, hoff5, hfif5⟩ :=
    step_pure_block (ks₀ := ks4) (L := L5) (pcs := feMulStep0Pcs.drop 10)
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x238 ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .s0 = a0V ∧ ks.data.regs.get .s1 = a1V ∧
        ks.data.regs.get .gp = a2V ∧ ks.data.regs.get .tp = a3V ∧
        ks.data.regs.get .t1 = t1V ∧ ks.data.regs.get .t2 = t2V ∧
        ks.data.regs.get .x26 = x26V ∧ ks.data.regs.get .t0 = t0V ∧
        ks.data.regs.get .a1 = 2#32 ∧ ks.data.regs.get .a2 = bPtr ∧
        ks.data.regs.get .a0 = rf0.get .a0 ∧ ks.data.regs.get .sp = rf0.get .sp)
      hrel4 (by rw [show ks4.data.dmem = dm0 from hdm3]; exact hlocal₀) hpcs5 hpPost
      (by
        rw [hpc4]; exact hpostChk) (by
        rw [hks4_eq]
        unfold step0PostInsns
        refine sl_add (v := c0V) (by rw [hra_3, ha5_3]) fun r1 hr1 => ?_
        refine sl_mul (v := a1V * b0V) (by
          rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hs1_3, hx27_3]) fun r2 hr2 => ?_
        refine sl_mulhu (v := rvMulhu32 a1V b0V) (by
          rw [hr2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hs1_3, hx27_3, rvMulhu_eq_rvMulhu32]) fun r3 hr3 => ?_
        refine sl_add (v := t1V) (by
          rw [hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_same _ (by decide)]) fun r4 hr4 => ?_
        refine sl_sltu (v := c1aV) (by
          rw [hr4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_same _ (by decide)]) fun r5 hr5 => ?_
        have hr5o : ∀ r : Reg, r ≠ .ra → r ≠ .t1 → r ≠ .a4 → r ≠ .a5 →
            r5.get r = ks3.data.regs.get r := fun r h1 h2 h3 h4 => by
          rw [hr5, RegFile.get_set_of_ne _ h4.symm, hr4, RegFile.get_set_of_ne _ h2.symm,
            hr3, RegFile.get_set_of_ne _ h3.symm, hr2, RegFile.get_set_of_ne _ h2.symm,
            hr1, RegFile.get_set_of_ne _ h1.symm]
        have hr5t1 : r5.get .t1 = t1V := by
          rw [hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_same _ (by decide)]
        have hr5a4 : r5.get .a4 = rvMulhu32 a1V b0V := by
          rw [hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_same _ (by decide)]
        have hr5a5 : r5.get .a5 = c1aV := by rw [hr5, RegFile.get_set_same _ (by decide)]
        refine sl_mul (v := a2V * b0V) (by
          rw [hr5o .gp (by decide) (by decide) (by decide) (by decide), hgp_3,
            hr5o .x27 (by decide) (by decide) (by decide) (by decide), hx27_3]) fun r6 hr6 => ?_
        refine sl_mulhu (v := rvMulhu32 a2V b0V) (by
          rw [hr6, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5o .gp (by decide) (by decide) (by decide) (by decide), hgp_3,
            hr5o .x27 (by decide) (by decide) (by decide) (by decide), hx27_3,
            rvMulhu_eq_rvMulhu32]) fun r7 hr7 => ?_
        refine sl_add (v := c1V) (by
          rw [hr7, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr6, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5a4, hr5a5]) fun r8 hr8 => ?_
        refine sl_add (v := t2V) (by
          rw [hr8, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide)])
          fun r9 hr9 => ?_
        refine sl_sltu (v := c2aV) (by
          rw [hr9, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr8, RegFile.get_set_same _ (by decide)]) fun r10 hr10 => ?_
        have hr10o : ∀ r : Reg, r ≠ .t2 → r ≠ .ra → r ≠ .a4 → r ≠ .a5 →
            r10.get r = r5.get r := fun r h1 h2 h3 h4 => by
          rw [hr10, RegFile.get_set_of_ne _ h4.symm, hr9, RegFile.get_set_of_ne _ h1.symm,
            hr8, RegFile.get_set_of_ne _ h3.symm, hr7, RegFile.get_set_of_ne _ h2.symm,
            hr6, RegFile.get_set_of_ne _ h1.symm]
        have hr10t2 : r10.get .t2 = t2V := by
          rw [hr10, RegFile.get_set_of_ne _ (by decide), hr9, RegFile.get_set_same _ (by decide)]
        have hr10ra : r10.get .ra = rvMulhu32 a2V b0V := by
          rw [hr10, RegFile.get_set_of_ne _ (by decide), hr9, RegFile.get_set_of_ne _ (by decide),
            hr8, RegFile.get_set_of_ne _ (by decide), hr7, RegFile.get_set_same _ (by decide)]
        have hr10a5 : r10.get .a5 = c2aV := by rw [hr10, RegFile.get_set_same _ (by decide)]
        refine sl_mul (v := a3V * b0V) (by
          rw [hr10o .tp (by decide) (by decide) (by decide) (by decide),
            hr5o .tp (by decide) (by decide) (by decide) (by decide), htp_3,
            hr10o .x27 (by decide) (by decide) (by decide) (by decide),
            hr5o .x27 (by decide) (by decide) (by decide) (by decide), hx27_3]) fun r11 hr11 => ?_
        refine sl_mulhu (v := rvMulhu32 a3V b0V) (by
          rw [hr11, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr10o .tp (by decide) (by decide) (by decide) (by decide),
            hr5o .tp (by decide) (by decide) (by decide) (by decide), htp_3,
            hr10o .x27 (by decide) (by decide) (by decide) (by decide),
            hr5o .x27 (by decide) (by decide) (by decide) (by decide), hx27_3,
            rvMulhu_eq_rvMulhu32]) fun r12 hr12 => ?_
        refine sl_add (v := c2V) (by
          rw [hr12, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr11, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr10ra, hr10a5]) fun r13 hr13 => ?_
        refine sl_add (v := x26V) (by
          rw [hr13, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr12, RegFile.get_set_of_ne _ (by decide), hr11, RegFile.get_set_same _ (by decide)])
          fun r14 hr14 => ?_
        refine sl_sltu (v := c3aV) (by
          rw [hr14, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr13, RegFile.get_set_same _ (by decide)]) fun r15 hr15 => ?_
        refine sl_add (v := t0V) (by
          rw [hr15, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr14, RegFile.get_set_of_ne _ (by decide), hr13, RegFile.get_set_of_ne _ (by decide),
            hr12, RegFile.get_set_same _ (by decide)]) fun r16 hr16 => ?_
        refine sl_addi (v := 2#32) (by rfl) fun r17 hr17 => ?_
        refine sl_addi (v := 0#32) (by rfl) fun r18 hr18 => ?_
        have hr18o : ∀ r : Reg, r ≠ .x0 → r ≠ .a1 → r ≠ .t0 → r ≠ .a5 → r ≠ .x26 → r ≠ .ra →
            r18.get r = r10.get r := fun r h0 h1 h2 h3 h4 h5 => by
          rw [hr18, RegFile.get_set_of_ne _ h0.symm, hr17, RegFile.get_set_of_ne _ h1.symm,
            hr16, RegFile.get_set_of_ne _ h2.symm, hr15, RegFile.get_set_of_ne _ h3.symm,
            hr14, RegFile.get_set_of_ne _ h4.symm, hr13, RegFile.get_set_of_ne _ h5.symm,
            hr12, RegFile.get_set_of_ne _ h2.symm, hr11, RegFile.get_set_of_ne _ h4.symm]
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hr18o .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .s0 (by decide) (by decide) (by decide) (by decide),
            hr5o .s0 (by decide) (by decide) (by decide) (by decide), hs0_3]
        · rw [hr18o .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .s1 (by decide) (by decide) (by decide) (by decide),
            hr5o .s1 (by decide) (by decide) (by decide) (by decide), hs1_3]
        · rw [hr18o .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .gp (by decide) (by decide) (by decide) (by decide),
            hr5o .gp (by decide) (by decide) (by decide) (by decide), hgp_3]
        · rw [hr18o .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .tp (by decide) (by decide) (by decide) (by decide),
            hr5o .tp (by decide) (by decide) (by decide) (by decide), htp_3]
        · rw [hr18o .t1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .t1 (by decide) (by decide) (by decide) (by decide), hr5t1]
        · rw [hr18o .t2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10t2]
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_of_ne _ (by decide),
            hr16, RegFile.get_set_of_ne _ (by decide), hr15, RegFile.get_set_of_ne _ (by decide),
            hr14, RegFile.get_set_same _ (by decide)]
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_of_ne _ (by decide),
            hr16, RegFile.get_set_same _ (by decide)]
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_same _ (by decide)]
        · rw [hr18o .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .a2 (by decide) (by decide) (by decide) (by decide),
            hr5o .a2 (by decide) (by decide) (by decide) (by decide),
            hoth3 .a2 (by decide) (by decide), hoth1 .a2 (Or.inr (Or.inl rfl)), ha2]
        · rw [hr18o .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .a0 (by decide) (by decide) (by decide) (by decide),
            hr5o .a0 (by decide) (by decide) (by decide) (by decide),
            hoth3 .a0 (by decide) (by decide), hoth1 .a0 (Or.inl rfl)]
        · rw [hr18o .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr10o .sp (by decide) (by decide) (by decide) (by decide),
            hr5o .sp (by decide) (by decide) (by decide) (by decide),
            hoth3 .sp (by decide) (by decide), hoth1 .sp (Or.inr (Or.inr rfl))]
        · simp [L5, feMulStep0Pcs])
  rcases hP5 with ⟨hpc5, hdm5, hs0_5, hs1_5, hgp_5, htp_5, ht1_5, ht2_5, hx26_5, ht0_5,
    ha1_5, ha2_5, ha0_5, hsp_5⟩
  have hE12 := coreIoExec_forall_trans hE1 (coreIoExec_one hE2_1)
  have hE123 := coreIoExec_forall_trans hE12 hE3
  have hE1234 := coreIoExec_forall_trans hE123 (coreIoExec_one hE4_1)
  have hEall := coreIoExec_forall_trans hE1234 hE5
  have hpcAll : feMulStep0Pcs.take 7 ++ [c1.pc] ++ [0x1f8#32] ++ [c3.pc] ++
      feMulStep0Pcs.drop 10 = feMulStep0Pcs := by
    rw [core_pc_of_pcAt hrel1 hpc1, core_pc_of_pcAt hrel3 hpc3]; rfl
  have hopsAll : ([] : List BioIoOp) ++ [.fifoPop fid w0V] ++ [] ++
      [.fifoPush fid (ks3.data.regs.get .a4)] ++ [] =
      [.fifoPop fid w0V, .fifoPush fid s0V] := by rw [ha4_3]; rfl
  rw [hpcAll, hopsAll] at hEall
  have hfif5_self : (sh5.fifos.get fid).entries = wRest ++ [s0V] := by
    rw [hfif5]; dsimp only [sh4]
    rw [Vec4.get_set_same, ha4_3, bioFifo_push_entries _ s0V hsh3_w, hsh3_ent]
  have hfif5_oth : ∀ f : FifoId, f ≠ fid → sh5.fifos.get f = sh₀.fifos.get f := by
    intro f hne; rw [hfif5]; dsimp only [sh4]
    rw [Vec4.get_set_of_ne _ hne.symm, hfif3]; dsimp only [sh2]
    rw [Vec4.get_set_of_ne _ hne.symm, hfif1]
  have hflt1 : sh1.filter = sh₀.filter :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hflt3 : sh3.filter = sh2.filter :=
    (hE3 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hoffAll : bioOffDmemPreserved cid dm0 sh₀ sh5 := by
    have h12 : bioOffDmemPreserved cid dm0 sh₀ sh2 :=
      bioOffDmemPreserved_trans hdom1 hflt1 hoff1 bioOffDmemPreserved_fifo
    have h123 : bioOffDmemPreserved cid dm0 sh₀ sh3 :=
      bioOffDmemPreserved_trans (by rw [show ks2.data.dmem = dm0 from hdm1]; intro a; exact Iff.rfl)
        hflt1 h12 hoff3
    have h1234 : bioOffDmemPreserved cid dm0 sh₀ sh4 :=
      bioOffDmemPreserved_trans (dm₁ := ks3.data.dmem) (by rw [hdm3]; intro a; exact Iff.rfl)
        (hflt3.trans hflt1) h123 bioOffDmemPreserved_fifo
    exact bioOffDmemPreserved_trans
      (by rw [show ks4.data.dmem = dm0 from hdm3]; intro a; exact Iff.rfl)
      (hflt3.trans hflt1) h1234 hoff5
  exact ⟨c5, sh5, ks5, hEall, hrel5, hpc5, hdm5, hs0_5, hs1_5, hgp_5, htp_5,
    ht1_5, ht2_5, hx26_5, ht0_5, ha1_5, ha2_5, ha0_5, hsp_5, hfif5_self, hfif5_oth, hoffAll⟩

/-! ## 2. Reusable 3-Step Half-Loop (`0x0238..0x0370`) & Complete Pass Multiply (`0x01dc..0x03e8`)
-/

/-- Exact 102-element PC trace of `0x0238..0x0370` (3 `C1M2_STEP`s). -/
def feMulHalf3Pcs : List (BitVec 32) :=
  c1m2StepPcs 0x238 ++ c1m2StepPcs 0x2a0 ++ c1m2StepPcs 0x308

/-- Exact PC trace of one complete 4×8 pass multiply (`0x01dc..0x03e8`). -/
def feMulPassMulPcs : List (BitVec 32) :=
  feMulStep0Pcs ++ feMulHalf3Pcs ++ [0x370#32, 0x374#32] ++
  c1m2StepPcs 0x378 ++ [0x3e0#32, 0x3e2#32] ++
  feMulHalf3Pcs ++ [0x370#32, 0x374#32, 0x3e4#32]

/-- Exact FIFO I/O ops of one 4×8 pass multiply (interleaved pop/push of 8 words). -/
def feMulPassIoOps (fid : FifoId) (ws ss : List (BitVec 32)) : List BioIoOp :=
  (ws.zip ss).flatMap fun (w, s) => [.fifoPop fid w, .fifoPush fid s]

private theorem c01_step1234_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    (checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x238) (c1m2StepPreInsns 4) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x238 + 12) / 2) 4
      (.ADD .a4 .a3 (fifoReg (c01PrivFifo cid))) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x238 + 16)) (c1m2StepMidInsns .t1) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x238 + 22) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a4) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x238 + 24)) (c1m2StepPostInsns .t1 .t2 .x26 .t0) = true ∧
     ((c1m2StepPcs 0x238).take 3).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     (((c1m2StepPcs 0x238).drop 4).take 2).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     ((c1m2StepPcs 0x238).drop 7).all (checkPurePcAt (c01TextWords cid) 0#32) = true) ∧
    (checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x2a0) (c1m2StepPreInsns 8) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x2a0 + 12) / 2) 4
      (.ADD .a4 .a3 (fifoReg (c01PrivFifo cid))) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x2a0 + 16)) (c1m2StepMidInsns .t2) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x2a0 + 22) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a4) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x2a0 + 24)) (c1m2StepPostInsns .t2 .x26 .t0 .t1) = true ∧
     ((c1m2StepPcs 0x2a0).take 3).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     (((c1m2StepPcs 0x2a0).drop 4).take 2).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     ((c1m2StepPcs 0x2a0).drop 7).all (checkPurePcAt (c01TextWords cid) 0#32) = true) ∧
    (checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x308) (c1m2StepPreInsns 12) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x308 + 12) / 2) 4
      (.ADD .a4 .a3 (fifoReg (c01PrivFifo cid))) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x308 + 16)) (c1m2StepMidInsns .x26) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x308 + 22) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a4) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x308 + 24)) (c1m2StepPostInsns .x26 .t0 .t1 .t2) = true ∧
     ((c1m2StepPcs 0x308).take 3).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     (((c1m2StepPcs 0x308).drop 4).take 2).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     ((c1m2StepPcs 0x308).drop 7).all (checkPurePcAt (c01TextWords cid) 0#32) = true) ∧
    (checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x378) (c1m2StepPreInsns 16) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x378 + 12) / 2) 4
      (.ADD .a4 .a3 (fifoReg (c01PrivFifo cid))) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x378 + 16)) (c1m2StepMidInsns .t0) = true ∧
     checkBioInsnAt (c01TextWords cid) ((0x378 + 22) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a4) = true ∧
     checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (0x378 + 24)) (c1m2StepPostInsns .t0 .t1 .t2 .x26) = true ∧
     ((c1m2StepPcs 0x378).take 3).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     (((c1m2StepPcs 0x378).drop 4).take 2).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
     ((c1m2StepPcs 0x378).drop 7).all (checkPurePcAt (c01TextWords cid) 0#32) = true) := by
  rcases hcid with rfl | rfl <;>
    exact ⟨⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel),
            by decide +kernel, by decide +kernel, by decide +kernel⟩,
           ⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel),
            by decide +kernel, by decide +kernel, by decide +kernel⟩,
           ⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel),
            by decide +kernel, by decide +kernel, by decide +kernel⟩,
           ⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
            c01_sl_of_half (by decide) (by decide +kernel),
            by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Reusable 3-step loop body (`0x0238..0x0370`) for Core 0 & Core 1. -/
theorem c01_fe_mul_half3 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {bPtr a0V a1V a2V a3V b1V b2V b3V f1 f2 f3 w0V w1V w2V w3V : BitVec 32}
    {fTail : List (BitVec 32)} {Rb1 Rb2 Rb3 : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x238)
    (hs0 : ks₀.data.regs.get .s0 = a0V) (hs1 : ks₀.data.regs.get .s1 = a1V)
    (hgp : ks₀.data.regs.get .gp = a2V) (htp : ks₀.data.regs.get .tp = a3V)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (ht1 : ks₀.data.regs.get .t1 = w0V) (ht2 : ks₀.data.regs.get .t2 = w1V)
    (hx26 : ks₀.data.regs.get .x26 = w2V) (ht0 : ks₀.data.regs.get .t0 = w3V)
    (halB : isAligned .W32 bPtr = true)
    (hB1 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b1V).At (bPtr + 4#32)) ⋆ Rb1)
    (hB2 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b2V).At (bPtr + 8#32)) ⋆ Rb2)
    (hB3 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b3V).At (bPtr + 12#32)) ⋆ Rb3)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = f1 :: f2 :: f3 :: fTail)
    (hflen : fTail.length ≤ 5) :
    let p1 := c1m2Step a0V a1V a2V a3V b1V f1 w0V w1V w2V w3V
    let p2 := c1m2Step a0V a1V a2V a3V b2V f2 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2
    let p3 := c1m2Step a0V a1V a2V a3V b3V f3 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulHalf3Pcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          [.fifoPop (c01PrivFifo cid) f1, .fifoPush (c01PrivFifo cid) p1.1,
           .fifoPop (c01PrivFifo cid) f2, .fifoPush (c01PrivFifo cid) p2.1,
           .fifoPop (c01PrivFifo cid) f3, .fifoPush (c01PrivFifo cid) p3.1]
          feMulHalf3Pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 0x370 ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .t0 = p3.2.1 ∧ ks'.data.regs.get .t1 = p3.2.2.1 ∧
      ks'.data.regs.get .t2 = p3.2.2.2.1 ∧ ks'.data.regs.get .x26 = p3.2.2.2.2 ∧
      (∀ r : Reg, r = .s0 ∨ r = .s1 ∨ r = .gp ∨ r = .tp ∨ r = .a0 ∨ r = .a1 ∨ r = .a2 ∨ r = .sp →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = fTail ++ [p1.1, p2.1, p3.1] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  obtain ⟨⟨c1a, c1b, c1c, c1d, c1e, c1f, c1g, c1h⟩,
          ⟨c2a, c2b, c2c, c2d, c2e, c2f, c2g, c2h⟩,
          ⟨c3a, c3b, c3c, c3d, c3e, c3f, c3g, c3h⟩, _⟩ := c01_step1234_checks hcid
  rcases hp1 : c1m2Step a0V a1V a2V a3V b1V f1 w0V w1V w2V w3V with ⟨s1, r11, r12, r13, r10⟩
  rcases hp2 : c1m2Step a0V a1V a2V a3V b2V f2 r11 r12 r13 r10 with ⟨s2, r22, r23, r20, r21⟩
  rcases hp3 : c1m2Step a0V a1V a2V a3V b3V f3 r22 r23 r20 r21 with ⟨s3, r33, r30, r31, r32⟩
  have hstep1 :=
    c01_fe_mul_c1m2Step (off0 := 0x238) (bOff := 4) (w0 := .t1) (w1 := .t2) (w2 := .x26) (w3 := .t0)
      hrel₀ hlocal₀ hpc₀ (by decide) c1a c1b c1c c1d c1e c1f c1g c1h
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hs0 hs1 hgp htp ha2 ht1 ht2 hx26 ht0
      (isAligned_w32_add halB 4 (by decide)) hB1 hfif (by simp; omega)
  rw [hp1] at hstep1
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hdm1, hw1_1, hw2_1, hw3_1, hw0_1, hoth1,
      hfif1, hfoth1, hoff1⟩ := hstep1
  have hstep2 :=
    c01_fe_mul_c1m2Step (off0 := 0x2a0) (bOff := 8) (w0 := .t2) (w1 := .x26) (w2 := .t0) (w3 := .t1)
      hrel1 (hdm1 ▸ hlocal₀) hpc1 (by decide) c2a c2b c2c c2d c2e c2f c2g c2h
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      ((hoth1 .s0 (by simp)).trans hs0) ((hoth1 .s1 (by simp)).trans hs1)
      ((hoth1 .gp (by simp)).trans hgp) ((hoth1 .tp (by simp)).trans htp)
      ((hoth1 .a2 (by simp)).trans ha2) hw1_1 hw2_1 hw3_1 hw0_1
      (isAligned_w32_add halB 8 (by decide)) (hdm1 ▸ hB2) (by simpa using hfif1) (by simp; omega)
  rw [hp2] at hstep2
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, hw1_2, hw2_2, hw3_2, hw0_2, hoth2,
      hfif2, hfoth2, hoff2⟩ := hstep2
  have hstep3 :=
    c01_fe_mul_c1m2Step (off0 := 0x308) (bOff := 12) (w0 := .x26) (w1 := .t0) (w2 := .t1) (w3 :=
      .t2)
      hrel2 (hdm2 ▸ hdm1 ▸ hlocal₀) hpc2 (by decide) c3a c3b c3c c3d c3e c3f c3g c3h
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      ((hoth2 .s0 (by simp)).trans ((hoth1 .s0 (by simp)).trans hs0))
      ((hoth2 .s1 (by simp)).trans ((hoth1 .s1 (by simp)).trans hs1))
      ((hoth2 .gp (by simp)).trans ((hoth1 .gp (by simp)).trans hgp))
      ((hoth2 .tp (by simp)).trans ((hoth1 .tp (by simp)).trans htp))
      ((hoth2 .a2 (by simp)).trans ((hoth1 .a2 (by simp)).trans ha2))
      hw1_2 hw2_2 hw3_2 hw0_2
      (isAligned_w32_add halB 12 (by decide)) (hdm2 ▸ hdm1 ▸ hB3) (by simpa using hfif2)
      (by simp; omega)
  rw [hp3] at hstep3
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hpc3, hdm3, hw1_3, hw2_3, hw3_3, hw0_3, hoth3,
      hfif3, hfoth3, hoff3⟩ := hstep3
  have hE123 := coreIoExec_forall_trans (coreIoExec_forall_trans hE1 hE2) hE3
  have hflt1 : sh1.filter = sh₀.filter :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hflt2 : sh2.filter = sh1.filter :=
    (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hoff123 : bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh3 :=
    bioOffDmemPreserved_trans (by rw [hdm2, hdm1]; intro a; exact Iff.rfl) (hflt2.trans hflt1)
      (bioOffDmemPreserved_trans (by rw [hdm1]; intro a; exact Iff.rfl) hflt1 hoff1 hoff2) hoff3
  simp only [hp2, hp3]
  refine ⟨c3, sh3, ks3, ?_, hrel3, hpc3, hdm3.trans (hdm2.trans hdm1),
    hw1_3, hw2_3, hw3_3, hw0_3, fun r hr => (hoth3 r hr).trans ((hoth2 r hr).trans (hoth1 r hr)),
    by simpa [List.append_assoc] using hfif3,
    fun f hf => (hfoth3 f hf).trans ((hfoth2 f hf).trans (hfoth1 f hf)), hoff123⟩
  simpa only [feMulHalf3Pcs, List.cons_append, List.nil_append] using hE123

private theorem c01_loopCtrl_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x370) =
      some (4, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x374) =
      some (4, ⟨.BEQ .a1 .x0 (.int64 112)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x3e0) =
      some (2, ⟨.ADDI .a2 .a2 (.int64 16)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x3e2) =
      some (2, ⟨.JAL .x0 (.int64 (-426))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x3e4) =
      some (4, ⟨.ADDI .a2 .a2 (.int64 (-16))⟩) ∧
    ([0x370#32, 0x374#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ([0x3e0#32, 0x3e2#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ([0x370#32, 0x374#32, 0x3e4#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Complete 4×8 pass multiply (`0x01dc..0x03e8`) for Core 0 & Core 1 matching `c1m2PassMul`. -/
theorem c01_fe_mul_passMul {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {aPtr bPtr a0V a1V a2V a3V : BitVec 32} {bs ws : List (BitVec 32)}
    {Ra0 Ra1 Ra2 Ra3 : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x1dc)
    (hbLen : bs.length = 8) (hwLen : ws.length = 8)
    (ha1 : ks₀.data.regs.get .a1 = aPtr) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (halA : isAligned .W32 aPtr = true) (halB : isAligned .W32 bPtr = true)
    (hA0 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a0V).At aPtr) ⋆ Ra0)
    (hA1 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a1V).At (aPtr + 4#32)) ⋆ Ra1)
    (hA2 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a2V).At (aPtr + 8#32)) ⋆ Ra2)
    (hA3 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a3V).At (aPtr + 12#32)) ⋆ Ra3)
    (hB : Words8In ks₀.data.dmem bPtr bs)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = ws) :
    let (ss, cs) := c1m2PassMul a0V a1V a2V a3V bs ws
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulPassMulPcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (feMulPassIoOps (c01PrivFifo cid) ws ss) feMulPassMulPcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 0x3e8 ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .t0 = cs.getD 0 0#32 ∧
      ks'.data.regs.get .t1 = cs.getD 1 0#32 ∧
      ks'.data.regs.get .t2 = cs.getD 2 0#32 ∧
      ks'.data.regs.get .x26 = cs.getD 3 0#32 ∧
      ks'.data.regs.get .a0 = ks₀.data.regs.get .a0 ∧
      ks'.data.regs.get .a2 = bPtr ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = ss ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  match bs, hbLen, ws, hwLen with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _, [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    obtain ⟨_, _, _, ⟨c4a, c4b, c4c, c4d, c4e, c4f, c4g, c4h⟩⟩ := c01_step1234_checks hcid
    obtain ⟨hfd370, hfd374, hfd3e0, hfd3e2, hfd3e4, hp370, hp3e0, hp370e⟩ :=
      c01_loopCtrl_checks hcid
    obtain ⟨Rb0, hB0⟩ := words8In_at hB 0 (by decide)
    obtain ⟨Rb1, hB1⟩ := words8In_at hB 1 (by decide)
    obtain ⟨Rb2, hB2⟩ := words8In_at hB 2 (by decide)
    obtain ⟨Rb3, hB3⟩ := words8In_at hB 3 (by decide)
    obtain ⟨Rb4, hB4⟩ := words8In_at hB 4 (by decide)
    obtain ⟨Rb5, hB5⟩ := words8In_at hB 5 (by decide)
    obtain ⟨Rb6, hB6⟩ := words8In_at hB 6 (by decide)
    obtain ⟨Rb7, hB7⟩ := words8In_at hB 7 (by decide)
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      at hB0 hB1 hB2 hB3 hB4 hB5 hB6 hB7
    have hB0' : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Rb0 := by
      simpa only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] using hB0
    have hB5' : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b5).At (bPtr + 16#32 + 4#32)) ⋆ Rb5 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 (4 * 5) from rfl]
      exact hB5
    have hB6' : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b6).At (bPtr + 16#32 + 8#32)) ⋆ Rb6 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 (4 * 6) from rfl]
      exact hB6
    have hB7' : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b7).At (bPtr + 16#32 + 12#32)) ⋆ Rb7 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 (4 * 7) from rfl]
      exact hB7
    rcases hp0 : c1m2Step0 a0V a1V a2V a3V b0 w0 with ⟨s0, r00, r01, r02, r03⟩
    rcases hp1 : c1m2Step a0V a1V a2V a3V b1 w1 r00 r01 r02 r03 with ⟨s1, r11, r12, r13, r10⟩
    rcases hp2 : c1m2Step a0V a1V a2V a3V b2 w2 r11 r12 r13 r10 with ⟨s2, r22, r23, r20, r21⟩
    rcases hp3 : c1m2Step a0V a1V a2V a3V b3 w3 r22 r23 r20 r21 with ⟨s3, r33, r30, r31, r32⟩
    rcases hp4 : c1m2Step a0V a1V a2V a3V b4 w4 r33 r30 r31 r32 with ⟨s4, r40, r41, r42, r43⟩
    rcases hp5 : c1m2Step a0V a1V a2V a3V b5 w5 r40 r41 r42 r43 with ⟨s5, r51, r52, r53, r50⟩
    rcases hp6 : c1m2Step a0V a1V a2V a3V b6 w6 r51 r52 r53 r50 with ⟨s6, r62, r63, r60, r61⟩
    rcases hp7 : c1m2Step a0V a1V a2V a3V b7 w7 r62 r63 r60 r61 with ⟨s7, r73, r70, r71, r72⟩
    -- 1. j = 0 (`0x1dc..0x238`)
    have hst0 := c01_fe_mul_step0 hcid hrel₀ hlocal₀ hpc₀ ha1 ha2 halA halB hA0 hA1 hA2 hA3 hB0'
      hfif (by simp)
    rw [hp0] at hst0
    obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hdm1, hs0_1, hs1_1, hgp_1, htp_1,
        ht1_1, ht2_1, hx26_1, ht0_1, ha1_1, ha2_1, ha0_1, hsp_1, hfif1, hfoth1, hoff1⟩ := hst0
    -- 2. j = 1..3 (`0x238..0x370`)
    have hst123 :=
      c01_fe_mul_half3 hcid hrel1 (hdm1 ▸ hlocal₀) hpc1 hs0_1 hs1_1 hgp_1 htp_1 ha2_1
        ht1_1 ht2_1 hx26_1 ht0_1 halB (hdm1 ▸ hB1) (hdm1 ▸ hB2) (hdm1 ▸ hB3)
        (by simpa using hfif1) (by simp)
    dsimp only at hst123
    rw [hp1] at hst123
    dsimp only at hst123
    rw [hp2] at hst123
    dsimp only at hst123
    rw [hp3] at hst123
    dsimp only at hst123
    obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, ht0_2, ht1_2, ht2_2, hx26_2, hoth2,
        hfif2, hfoth2, hoff2⟩ := hst123
    -- 3. Loop check 1 (`0x370..0x378`, `a1 = 2 -> 1`, BEQ not taken)
    have ha1_2 : ks2.data.regs.get .a1 = 2#32 := (hoth2 .a1 (by simp)).trans ha1_1
    obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
      step_pure_ev (L := [.fetch 0x370#32 4, .fetch 0x374#32 4, .branch false])
        (pcs := [0x370#32, 0x374#32])
        (P := fun ks =>
          ks.pc = pcAt 0#32 0x378 ∧ ks.data.dmem = ks₀.data.dmem ∧
          ks.data.regs.get .a1 = 1#32 ∧
          ∀ r : Reg, r ≠ .a1 → ks.data.regs.get r = ks2.data.regs.get r)
        hrel2 (hdm2 ▸ hdm1 ▸ hlocal₀) (by
          rfl) hp370 (by
          rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, pc2⟩
          rw [hks2] at hpc2 hdm2 ha1_2
          dsimp only at hpc2 hdm2 ha1_2
          subst hpc2
          have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x374 ∧ st.ms.data = ⟨rf2.set .a1 1#32, dm2, csrs2⟩ ∧
                st.leak = [.fetch 0x370#32 4])
              ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 0x370⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc)
              (block := [(4, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩)])
              (by simp [checkStraightLineBlock, hfd370])
              (sl_addi (v := 1#32) (by rw [ha1_2]; rfl) fun r' hr' => by
                rw [hr']; exact ⟨rfl, rfl, rfl⟩)
          refine eventually_trans _ _ _ _ h1 fun st ⟨hstPc, hstD, hstL⟩ => ?_
          rcases st with ⟨⟨d', pc'⟩, tr'⟩
          dsimp only at hstPc hstD hstL
          subst hstPc; subst hstD; subst hstL
          have hne : (rf2.set .a1 1#32).get .a1 ≠ (rf2.set .a1 1#32).get .x0 := by
            rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_x0]
            decide
          refine byteStepCT_beq_step (tgtOff := 0x3e4) hfd374 (by decide) (by decide)
            (fun heq => absurd heq hne) (fun _ => .done _ ⟨⟨rfl, hdm2.trans hdm1,
              RegFile.get_set_same (r := .a1) rf2 (by decide) 1#32,
              fun r hr => RegFile.get_set_of_ne rf2 hr.symm 1#32⟩, rfl⟩))
    rcases hP3 with ⟨hpc3, hdm3, ha1_3, hoth3⟩
    -- 4. j = 4 (`0x378..0x3e0`)
    have hst4 :=
      c01_fe_mul_c1m2Step (off0 := 0x378) (bOff := 16) (w0 := .t0) (w1 := .t1) (w2 := .t2) (w3 :=
        .x26)
        hrel3 (hdm3 ▸ hlocal₀) hpc3 (by decide) c4a c4b c4c c4d c4e c4f c4g c4h
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
        ((hoth3 .s0 (by decide)).trans ((hoth2 .s0 (by simp)).trans hs0_1))
        ((hoth3 .s1 (by decide)).trans ((hoth2 .s1 (by simp)).trans hs1_1))
        ((hoth3 .gp (by decide)).trans ((hoth2 .gp (by simp)).trans hgp_1))
        ((hoth3 .tp (by decide)).trans ((hoth2 .tp (by simp)).trans htp_1))
        ((hoth3 .a2 (by decide)).trans ((hoth2 .a2 (by simp)).trans ha2_1))
        ((hoth3 .t0 (by decide)).trans ht0_2) ((hoth3 .t1 (by decide)).trans ht1_2)
        ((hoth3 .t2 (by decide)).trans ht2_2) ((hoth3 .x26 (by decide)).trans hx26_2)
        (isAligned_w32_add halB 16 (by decide)) (hdm3 ▸ hB4)
        (by rw [hfif3]; simpa using hfif2) (by simp)
    rw [hp4] at hst4
    obtain ⟨c4, sh4, ks4, hE4, hrel4, hpc4, hdm4, hw1_4, hw2_4, hw3_4, hw0_4, hoth4,
        hfif4, hfoth4, hoff4⟩ := hst4
    -- 5. Loop back (`0x3e0..0x3e4`: `a2 += 16`, `j 0x238`)
    have ha2_4 : ks4.data.regs.get .a2 = bPtr :=
      (hoth4 .a2 (by
        simp)).trans ((hoth3 .a2 (by decide)).trans ((hoth2 .a2 (by
        simp)).trans ha2_1))
    obtain ⟨c5, sh5, ks5, hE5, hrel5, hP5, hdom5, hoff5, hfif5⟩ :=
      step_pure_ev (L := [.fetch 0x3e0#32 2, .fetch 0x3e2#32 2, .jump])
        (pcs := [0x3e0#32, 0x3e2#32])
        (P := fun ks =>
          ks.pc = pcAt 0#32 0x238 ∧ ks.data.dmem = ks₀.data.dmem ∧
          ks.data.regs.get .a2 = bPtr + 16#32 ∧
          ∀ r : Reg, r ≠ .a2 → ks.data.regs.get r = ks4.data.regs.get r)
        hrel4 (hdm4 ▸ hdm3 ▸ hlocal₀) (by
          rfl) hp3e0 (by
          rcases hks4 : ks4 with ⟨⟨rf4, dm4, csrs4⟩, pc4⟩
          rw [hks4] at hpc4 hdm4 ha2_4
          dsimp only at hpc4 hdm4 ha2_4
          subst hpc4
          have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x3e2 ∧
                st.ms.data = ⟨rf4.set .a2 (bPtr + 16#32), dm4, csrs4⟩ ∧
                st.leak = [.fetch 0x3e0#32 2])
              ⟨⟨⟨rf4, dm4, csrs4⟩, pcAt 0#32 0x3e0⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc)
              (block := [(2, ⟨.ADDI .a2 .a2 (.int64 16)⟩)])
              (by simp [checkStraightLineBlock, hfd3e0])
              (sl_addi (v := bPtr + 16#32) (by rw [ha2_4]; rfl) fun r' hr' => by
                rw [hr']; exact ⟨rfl, rfl, rfl⟩)
          refine eventually_trans _ _ _ _ h1 fun st ⟨hstPc, hstD, hstL⟩ => ?_
          rcases st with ⟨⟨d', pc'⟩, tr'⟩
          dsimp only at hstPc hstD hstL
          subst hstPc; subst hstD; subst hstL
          refine byteStepCT_jal_step (tgtOff := 0x238) hfd3e2 (by decide) (by decide) ?_
          refine .done _ ⟨⟨rfl, hdm4.trans hdm3, ?_, ?_⟩, rfl⟩
          · rw [RegFile.set_x0, RegFile.get_set_same _ (by decide)]
          · intro r hr
            rw [RegFile.set_x0, RegFile.get_set_of_ne _ hr.symm])
    rcases hP5 with ⟨hpc5, hdm5, ha2_5, hoth5⟩
    -- 6. j = 5..7 (`0x238..0x370` with `a2 = bPtr + 16#32`)
    have hst567 :=
      c01_fe_mul_half3 hcid hrel5 (hdm5 ▸ hlocal₀) hpc5
        ((hoth5 .s0 (by decide)).trans ((hoth4 .s0 (by simp)).trans
          ((hoth3 .s0 (by decide)).trans ((hoth2 .s0 (by simp)).trans hs0_1))))
        ((hoth5 .s1 (by decide)).trans ((hoth4 .s1 (by simp)).trans
          ((hoth3 .s1 (by decide)).trans ((hoth2 .s1 (by simp)).trans hs1_1))))
        ((hoth5 .gp (by decide)).trans ((hoth4 .gp (by simp)).trans
          ((hoth3 .gp (by decide)).trans ((hoth2 .gp (by simp)).trans hgp_1))))
        ((hoth5 .tp (by decide)).trans ((hoth4 .tp (by simp)).trans
          ((hoth3 .tp (by decide)).trans ((hoth2 .tp (by simp)).trans htp_1))))
        ha2_5
        ((hoth5 .t1 (by decide)).trans hw1_4) ((hoth5 .t2 (by decide)).trans hw2_4)
        ((hoth5 .x26 (by decide)).trans hw3_4) ((hoth5 .t0 (by decide)).trans hw0_4)
        (isAligned_w32_add halB 16 (by decide)) (hdm5 ▸ hB5') (hdm5 ▸ hB6') (hdm5 ▸ hB7')
        (by rw [hfif5]; simpa using hfif4) (by simp)
    dsimp only at hst567
    rw [hp5] at hst567
    dsimp only at hst567
    rw [hp6] at hst567
    dsimp only at hst567
    rw [hp7] at hst567
    dsimp only at hst567
    obtain ⟨c6, sh6, ks6, hE6, hrel6, hpc6, hdm6, ht0_6, ht1_6, ht2_6, hx26_6, hoth6,
        hfif6, hfoth6, hoff6⟩ := hst567
    -- 7. Loop check 2 + restore a2 (`0x370, 0x374, 0x3e4`: `a1 = 1 -> 0`, BEQ taken, `a2 -= 16`)
    have ha1_6 : ks6.data.regs.get .a1 = 1#32 :=
      (hoth6 .a1 (by simp)).trans ((hoth5 .a1 (by decide)).trans
        ((hoth4 .a1 (by simp)).trans ha1_3))
    have ha2_6 : ks6.data.regs.get .a2 = bPtr + 16#32 := (hoth6 .a2 (by simp)).trans ha2_5
    obtain ⟨c7, sh7, ks7, hE7, hrel7, hP7, hdom7, hoff7, hfif7⟩ :=
      step_pure_ev (L := [.fetch 0x370#32 4, .fetch 0x374#32 4, .branch true, .fetch 0x3e4#32 4])
        (pcs := [0x370#32, 0x374#32, 0x3e4#32])
        (P := fun ks =>
          ks.pc = pcAt 0#32 0x3e8 ∧ ks.data.dmem = ks₀.data.dmem ∧
          ks.data.regs.get .a2 = bPtr ∧
          ∀ r : Reg, r ≠ .a1 → r ≠ .a2 → ks.data.regs.get r = ks6.data.regs.get r)
        hrel6 (hdm6 ▸ hdm5 ▸ hlocal₀) (by
          rfl) hp370e (by
          rcases hks6 : ks6 with ⟨⟨rf6, dm6, csrs6⟩, pc6⟩
          rw [hks6] at hpc6 hdm6 ha1_6 ha2_6
          dsimp only at hpc6 hdm6 ha1_6 ha2_6
          subst hpc6
          have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x374 ∧ st.ms.data = ⟨rf6.set .a1 0#32, dm6, csrs6⟩ ∧
                st.leak = [.fetch 0x370#32 4])
              ⟨⟨⟨rf6, dm6, csrs6⟩, pcAt 0#32 0x370⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc)
              (block := [(4, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩)])
              (by simp [checkStraightLineBlock, hfd370])
              (sl_addi (v := 0#32) (by rw [ha1_6]; rfl) fun r' hr' => by
                rw [hr']; exact ⟨rfl, rfl, rfl⟩)
          refine eventually_trans _ _ _ _ h1 fun st ⟨hstPc, hstD, hstL⟩ => ?_
          rcases st with ⟨⟨d', pc'⟩, tr'⟩
          dsimp only at hstPc hstD hstL
          subst hstPc; subst hstD; subst hstL
          have heq : (rf6.set .a1 0#32).get .a1 = (rf6.set .a1 0#32).get .x0 := by
            rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_x0]
          refine byteStepCT_beq_step (tgtOff := 0x3e4) hfd374 (by decide) (by decide)
            (fun _ => straightLineBlock_sound (cfg := Config.rv32imc)
              (block := [(4, ⟨.ADDI .a2 .a2 (.int64 (-16))⟩)])
              (by simp [checkStraightLineBlock, hfd3e4])
              (sl_addi (v := bPtr) (by
                rw [RegFile.get_set_of_ne _ (by decide), ha2_6]; wnf_omega) fun r' hr' => by
                refine ⟨⟨rfl, hdm6.trans hdm5, ?_, ?_⟩, rfl⟩
                · rw [hr', RegFile.get_set_same _ (by decide)]
                · intro r hr1 hr2
                  rw [hr', RegFile.get_set_of_ne _ hr2.symm, RegFile.get_set_of_ne _ hr1.symm]))
            (fun hne => absurd heq hne))
    rcases hP7 with ⟨hpc7, hdm7, ha2_7, hoth7⟩
    -- Combine all 7 stages and match `c1m2PassMul`
    have hpassEq : c1m2PassMul a0V a1V a2V a3V [b0, b1, b2, b3, b4, b5, b6, b7]
        [w0, w1, w2, w3, w4, w5, w6, w7] =
        ([s0, s1, s2, s3, s4, s5, s6, s7], [r73, r70, r71, r72]) := by
      unfold c1m2PassMul
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD]
      have hd1 : [b0, b1, b2, b3, b4, b5, b6, b7].drop 1 = [b1, b2, b3, b4, b5, b6, b7] := rfl
      have hd2 : [w0, w1, w2, w3, w4, w5, w6, w7].drop 1 = [w1, w2, w3, w4, w5, w6, w7] := rfl
      rw [hd1, hd2, hp0]
      dsimp only [c1m2PassGo]
      rw [hp1]
      dsimp only [c1m2PassGo]
      rw [hp2]
      dsimp only [c1m2PassGo]
      rw [hp3]
      dsimp only [c1m2PassGo]
      rw [hp4]
      dsimp only [c1m2PassGo]
      rw [hp5]
      dsimp only [c1m2PassGo]
      rw [hp6]
      dsimp only [c1m2PassGo]
      rw [hp7]
    rw [hpassEq]
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans (coreIoExec_forall_trans
      (coreIoExec_forall_trans (coreIoExec_forall_trans (coreIoExec_forall_trans hE1 hE2) hE3)
        hE4) hE5) hE6) hE7
    have hflt1 : sh1.filter = sh₀.filter :=
      (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
    have hflt2 : sh2.filter = sh1.filter :=
      (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
    have hflt3 : sh3.filter = sh2.filter :=
      (hE3 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
    have hflt4 : sh4.filter = sh3.filter :=
      (hE4 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
    have hflt5 : sh5.filter = sh4.filter :=
      (hE5 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
    have hflt6 : sh6.filter = sh5.filter :=
      (hE6 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
    have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh7 := by
      have h12 := bioOffDmemPreserved_trans (by rw [hdm1]; intro a; exact Iff.rfl) hflt1 hoff1 hoff2
      have h123 := bioOffDmemPreserved_trans (by rw [hdm2, hdm1]; intro a; exact Iff.rfl)
        (hflt2.trans hflt1) h12 hoff3
      have h1234 := bioOffDmemPreserved_trans (by rw [hdm3]; intro a; exact Iff.rfl)
        (hflt3.trans (hflt2.trans hflt1)) h123 hoff4
      have h12345 := bioOffDmemPreserved_trans (by rw [hdm4, hdm3]; intro a; exact Iff.rfl)
        (hflt4.trans (hflt3.trans (hflt2.trans hflt1))) h1234 hoff5
      have h123456 := bioOffDmemPreserved_trans (by rw [hdm5]; intro a; exact Iff.rfl)
        (hflt5.trans (hflt4.trans (hflt3.trans (hflt2.trans hflt1)))) h12345 hoff6
      exact bioOffDmemPreserved_trans (by rw [hdm6, hdm5]; intro a; exact Iff.rfl)
        (hflt6.trans (hflt5.trans (hflt4.trans (hflt3.trans (hflt2.trans hflt1))))) h123456 hoff7
    refine ⟨c7, sh7, ks7, ?_, hrel7, hpc7, hdm7,
      (hoth7 .t0 (by decide) (by decide)).trans ht0_6,
      (hoth7 .t1 (by decide) (by decide)).trans ht1_6,
      (hoth7 .t2 (by decide) (by decide)).trans ht2_6,
      (hoth7 .x26 (by decide) (by decide)).trans hx26_6,
      (hoth7 .a0 (by decide) (by decide)).trans ((hoth6 .a0 (by simp)).trans
        ((hoth5 .a0 (by decide)).trans ((hoth4 .a0 (by simp)).trans
          ((hoth3 .a0 (by decide)).trans ((hoth2 .a0 (by simp)).trans ha0_1))))),
      ha2_7,
      (hoth7 .sp (by decide) (by decide)).trans ((hoth6 .sp (by simp)).trans
        ((hoth5 .sp (by decide)).trans ((hoth4 .sp (by simp)).trans
          ((hoth3 .sp (by decide)).trans ((hoth2 .sp (by simp)).trans hsp_1))))),
      by rw [hfif7]; simpa using hfif6,
      fun f hf => by
        rw [hfif7, hfoth6 f hf, hfif5, hfoth4 f hf, hfif3, hfoth2 f hf, hfoth1 f hf],
      hoffAll⟩
    simpa only [feMulPassMulPcs, feMulPassIoOps, List.zip, List.zipWith, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.append_assoc] using hEall

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
