/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01FeMulPass
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 `fe_mul` 4-Limb Montgomery Reduction (`Ecdsa4Bio.Core01FeMulRed`)

Verifies the 4-limb P-256 Montgomery reduction (`0x03e8..0x04ea`) of `fe_mul`
(`FE_MUL_E10_COMPACT`) **ONCE** for both `p256_4core_c0` (`cid = 0`, FIFO `x16`) and
`p256_4core_c1` (`cid = 1`, FIFO `x17`), matching `Core01FeMulMath.montRed4Words`.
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

/-- `applyBioIoOps` never changes `sh.filter`. -/
theorem applyBioIoOps_filter (sh : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps sh ops).filter = sh.filter := by
  induction ops generalizing sh with
  | nil => rfl
  | cons op rest ih =>
    rw [applyBioIoOps_cons, ih]
    cases op <;> rfl

private theorem prod3_eq {α β γ : Type} {a a' : α} {b b' : β} {c c' : γ}
    (h : (a, b, c) = (a', b', c')) : a = a' ∧ b = b' ∧ c = c' := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `v ^^^ (-1 : Int64).toBitVec.setWidth 32 = ~~~v`. -/
theorem bv32_xor_neg1 (v : BitVec 32) :
    v ^^^ (-1 : Int64).toBitVec.setWidth 32 = ~~~v := by
  rw [show (-1 : Int64).toBitVec.setWidth 32 = BitVec.allOnes 32 by decide]
  exact BitVec.xor_allOnes

/-! ## 1. Reusable `mr4Add2` (`W0`, `W1`) & `mr4Not4` (`W4`, `W5`) Stepping Lemmas -/

private def mr4Add2MidInsns (xReg : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a4 .a3 xReg⟩),
    (2, ⟨.ADD .a3 .a3 .ra⟩) ]

private def mr4Add2PostInsns : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .ra .a3 .ra⟩),
    (4, ⟨.ADD .ra .ra .a4⟩) ]

/-- Exact 6-element PC trace of `mr4Add2` (`W0` at `0x3f8`, `W1` at `0x40c`). -/
def mr4Add2Pcs (off0 : Nat) : List (BitVec 32) :=
  ([0, 4, 8, 10, 12, 16]).map fun d => BitVec.ofNat 32 (off0 + d)

private theorem c01_mr4Add2 {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {off0 : Nat} {xReg : Reg} {xV yV cInV : BitVec 32} {fRest : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 off0) (hoffEv : off0 % 2 = 0)
    (hxReg : xReg = .s1 ∨ xReg = .gp)
    (hpopChk : checkBioInsnAt (c01TextWords cid) (off0 / 2) 4
      (.ADD .a3 xReg (fifoReg (c01PrivFifo cid))) = true)
    (hmidChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (off0 + 4)) (mr4Add2MidInsns xReg) = true)
    (hpushChk : checkBioInsnAt (c01TextWords cid) ((off0 + 10) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a3) = true)
    (hpostChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (off0 + 12)) mr4Add2PostInsns = true)
    (hpMid : (((mr4Add2Pcs off0).drop 1).take 2).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hpPost : ((mr4Add2Pcs off0).drop 4).all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hx : ks₀.data.regs.get xReg = xV) (hra : ks₀.data.regs.get .ra = cInV)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = yV :: fRest)
    (hflen : fRest.length < 9) :
    let (w, cOut) := mr4Add2 xV yV cInV
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (mr4Add2Pcs off0).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          [.fifoPop (c01PrivFifo cid) yV, .fifoPush (c01PrivFifo cid) w] (mr4Add2Pcs off0)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (off0 + 20) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .ra = cOut ∧
      (∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .ra → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = fRest ++ [w] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  have hxLt : xReg.toNat < 16 := by rcases hxReg with rfl | rfl <;> decide
  have hxNe : xReg ≠ .a3 ∧ xReg ≠ .a4 ∧ xReg ≠ .ra := by
    rcases hxReg with rfl | rfl <;> repeat (first | apply And.intro | decide)
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ hx hra hlocal₀
  subst hpc₀
  -- 1. IO pop: `ADD a3 xReg FIFO`
  have hc0pc : c₀.pc = BitVec.ofNat 32 (2 * (off0 / 2)) := by
    rw [core_pc_of_pcAt hrel₀ rfl]; congr 1; omega
  have ⟨hE1_1, hrel1⟩ := step_popFifo_add hrel₀ hc0pc (by decide) hpopChk
    hxLt (by decide) (by decide) hfif
  let sh1 := { sh₀ with fifos := sh₀.fifos.set fid (sh₀.fifos.get fid).pop.2 }
  let ks1 : MachineState 32 :=
    { data := { regs := rf0.set .a3 (rf0.get xReg + yV), dmem := dm0, csrs := csrs0 }
      pc := Int64.ofBitVec ((c₀.pc + BitVec.ofNat 32 4).zeroExtend 64) }
  have hpc1 : ks1.pc = pcAt 0#32 (off0 + 4) := by
    dsimp only [ks1, pcAt]; rw [core_pc_of_pcAt hrel₀ rfl, bv32_ofNat_add, BitVec.zero_add]
  have hks1_eq : ks1 = ⟨⟨rf0.set .a3 (xV + yV), dm0, csrs0⟩, pcAt 0#32 (off0 + 4)⟩ := by
    have hd : ks1.data = ⟨rf0.set .a3 (xV + yV), dm0, csrs0⟩ := by dsimp only [ks1]; rw [hx]
    show Kraken.MachineState.mk ks1.data ks1.pc = _; rw [hd, hpc1]
  -- 2. Pure mid: `SLTU a4 a3 xReg; ADD a3 a3 ra`
  let a4V : BitVec 32 := if (xV + yV).ult xV then 1#32 else 0#32
  let wV := (xV + yV) + cInV
  let L2 : LeakTrace 32 :=
    [ .fetch (0#32 + BitVec.ofNat 32 (off0 + 4)) 4,
      .fetch (0#32 + BitVec.ofNat 32 (off0 + 8)) 2 ]
  have hpcs2 : fetchPcsOfLeak L2 = ((mr4Add2Pcs off0).drop 1).take 2 := by
    simp [L2, fetchPcsOfLeak, mr4Add2Pcs]
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hP2, hdom2, hoff2, hfif2⟩ :=
    step_pure_block (ks₀ := ks1) (L := L2) (pcs := ((mr4Add2Pcs off0).drop 1).take 2)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + 10) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .a4 = a4V ∧ ks.data.regs.get .a3 = wV ∧
        ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → ks.data.regs.get r = rf0.get r)
      hrel1 hlocal₀ hpcs2 hpMid (by
        rw [hpc1]; exact hmidChk) (by
        rw [hks1_eq]
        unfold mr4Add2MidInsns
        refine sl_sltu (v := a4V) (by
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ hxNe.1.symm, hx])
          fun r1 hr1 => ?_
        refine sl_add (v := wV) (by
          rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hra])
          fun r2 hr2 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ?_⟩
        · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
        · rw [hr2, RegFile.get_set_same _ (by decide)]
        · intro r ha3 ha4
          rw [hr2, RegFile.get_set_of_ne _ ha3.symm, hr1, RegFile.get_set_of_ne _ ha4.symm,
            RegFile.get_set_of_ne _ ha3.symm]
        · simp [L2, Nat.add_assoc])
  rcases hP2 with ⟨hpc2, hdm2, ha4_2, ha3_2, hoth2⟩
  -- 3. IO push: `ADD FIFO x0 a3`
  have hc2pc : c2.pc = BitVec.ofNat 32 (2 * ((off0 + 10) / 2)) := by
    rw [core_pc_of_pcAt hrel2 hpc2]; congr 1; omega
  have hsh2_ent : (sh2.fifos.get fid).entries = fRest := by
    rw [hfif2]; dsimp only [sh1]; rw [Vec4.get_set_same]
    exact bioFifo_pop_entries _ yV fRest hfif
  have hsh2_w : (sh2.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hsh2_ent]; exact decide_eq_true hflen
  have ⟨hE3_1, hrel3⟩ := step_pushFifo hrel2 hc2pc (by decide) hpushChk (by decide) hsh2_w
  let sh3 :=
    { sh2 with fifos := sh2.fifos.set fid ((sh2.fifos.get fid).push (ks2.data.regs.get .a3)) }
  let ks3 : MachineState 32 :=
    { ks2 with pc := Int64.ofBitVec ((c2.pc + BitVec.ofNat 32 2).zeroExtend 64) }
  have hpc3 : ks3.pc = pcAt 0#32 (off0 + 12) := by
    dsimp only [ks3, pcAt]; rw [core_pc_of_pcAt hrel2 hpc2, bv32_ofNat_add, BitVec.zero_add]
  have hks3_eq : ks3 = ⟨⟨ks2.data.regs, dm0, ks2.data.csrs⟩, pcAt 0#32 (off0 + 12)⟩ := by
    have hd : ks3.data = ⟨ks2.data.regs, dm0, ks2.data.csrs⟩ := by change ks2.data = _; rw [← hdm2]
    show Kraken.MachineState.mk ks3.data ks3.pc = _; rw [hd, hpc3]
  -- 4. Pure post: `SLTU ra a3 ra; ADD ra ra a4`
  let cOutV := (if wV.ult cInV then 1#32 else 0#32) + a4V
  let L4 : LeakTrace 32 :=
    [ .fetch (0#32 + BitVec.ofNat 32 (off0 + 12)) 4,
      .fetch (0#32 + BitVec.ofNat 32 (off0 + 16)) 4 ]
  have hpcs4 : fetchPcsOfLeak L4 = (mr4Add2Pcs off0).drop 4 := by
    simp [L4, fetchPcsOfLeak, mr4Add2Pcs]
  obtain ⟨c4, sh4, ks4, hE4, hrel4, hP4, hdom4, hoff4, hfif4⟩ :=
    step_pure_block (ks₀ := ks3) (L := L4) (pcs := (mr4Add2Pcs off0).drop 4)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + 20) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .ra = cOutV ∧
        ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .ra → ks.data.regs.get r = rf0.get r)
      hrel3 (by rw [show ks3.data.dmem = dm0 from hdm2]; exact hlocal₀) hpcs4 hpPost
      (by
        rw [hpc3]; exact hpostChk) (by
        rw [hks3_eq]
        unfold mr4Add2PostInsns
        refine sl_sltu (v := if wV.ult cInV then 1#32 else 0#32) (by
          rw [ha3_2, hoth2 .ra (by decide) (by decide), hra]) fun r1 hr1 => ?_
        refine sl_add (v := cOutV) (by
          rw [hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            ha4_2]) fun r2 hr2 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
        · rw [hr2, RegFile.get_set_same _ (by decide)]
        · intro r ha3 ha4 hneRa
          rw [hr2, RegFile.get_set_of_ne _ hneRa.symm, hr1, RegFile.get_set_of_ne _ hneRa.symm,
            hoth2 r ha3 ha4]
        · simp [L4, Nat.add_assoc])
  rcases hP4 with ⟨hpc4, hdm4, hra_4, hoth4⟩
  have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans
    (coreIoExec_forall_trans (coreIoExec_one hE1_1) hE2) (coreIoExec_one hE3_1)) hE4
  have hpcAll : [c₀.pc] ++ ((mr4Add2Pcs off0).drop 1).take 2 ++ [c2.pc] ++
      (mr4Add2Pcs off0).drop 4 = mr4Add2Pcs off0 := by
    rw [core_pc_of_pcAt hrel₀ rfl, core_pc_of_pcAt hrel2 hpc2]
    simp [mr4Add2Pcs]
  have hopsAll : ([BioIoOp.fifoPop fid yV] ++ []) ++ [.fifoPush fid (ks2.data.regs.get .a3)] ++ [] =
      [.fifoPop fid yV, .fifoPush fid wV] := by rw [ha3_2]; rfl
  rw [hpcAll, hopsAll] at hEall
  have hflt2' : sh2.filter = sh₀.filter :=
    (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hoffAll : bioOffDmemPreserved cid dm0 sh₀ sh4 := by
    have h12 : bioOffDmemPreserved cid dm0 sh₀ sh2 :=
      bioOffDmemPreserved_trans (dm₁ := dm0) (sh₁ := sh1) (fun _ => Iff.rfl) rfl
        bioOffDmemPreserved_fifo hoff2
    have h123 : bioOffDmemPreserved cid dm0 sh₀ sh3 :=
      bioOffDmemPreserved_trans (dm₁ := ks2.data.dmem) (by rw [hdm2]; intro _; exact Iff.rfl)
        hflt2' h12 bioOffDmemPreserved_fifo
    exact bioOffDmemPreserved_trans (by
      rw [show ks3.data.dmem =
      dm0 from hdm2]; intro _; exact Iff.rfl)
      hflt2' h123 hoff4
  refine ⟨c4, sh4, ks4, hEall, hrel4, hpc4, hdm4, hra_4, hoth4, ?_, ?_, hoffAll⟩
  · rw [hfif4]; dsimp only [sh3]
    rw [Vec4.get_set_same, ha3_2, bioFifo_push_entries _ wV hsh2_w, hsh2_ent]
  · intro f hf
    rw [hfif4]; dsimp only [sh3]
    rw [Vec4.get_set_of_ne _ hf.symm, hfif2]; dsimp only [sh1]
    rw [Vec4.get_set_of_ne _ hf.symm]

private noncomputable def mr4Not4PreInsns (sz0 : Nat) (tReg xReg yReg nextNReg : Reg) : List
  (Nat × Instr) :=
  [ (sz0, ⟨.ADD tReg tReg .ra⟩),
    (4, ⟨.SLTU .ra tReg .ra⟩),
    (4, ⟨.ADD tReg tReg .a3⟩),
    (4, ⟨.SLTU .a4 tReg .a3⟩),
    (2, ⟨.ADD .ra .ra .a4⟩),
    (2, ⟨.ADD tReg tReg xReg⟩),
    (4, ⟨.SLTU .a4 tReg xReg⟩),
    (2, ⟨.ADD .ra .ra .a4⟩),
    (2, ⟨.ADD tReg tReg yReg⟩),
    (4, ⟨.SLTU .a4 tReg yReg⟩),
    (4, ⟨.XORI .a3 nextNReg (.int64 (-1))⟩) ]

/-- Exact 13-element PC trace of `mr4Not4` (`W4` at `0x466` with `sz0=2`, `W5` at `0x48c` with
`sz0=4`). -/
def mr4Not4Pcs (off0 sz0 : Nat) : List (BitVec 32) :=
  ([0, sz0, sz0 + 4, sz0 + 8, sz0 + 12, sz0 + 14, sz0 + 16, sz0 + 20, sz0 + 22,
    sz0 + 24, sz0 + 28, sz0 + 32, sz0 + 34]).map fun d => BitVec.ofNat 32 (off0 + d)

private theorem c01_mr4Not4 {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {off0 sz0 : Nat} {tReg xReg yReg nextNReg : Reg}
    {tV raV nTermV xV yV nextNV : BitVec 32} {fEnt : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 off0) (hoffEv : off0 % 2 = 0)
    (hcfg : (sz0 = 2 ∧ tReg = .t0 ∧ xReg = .gp ∧ yReg = .s0 ∧ nextNReg = .gp) ∨
            (sz0 = 4 ∧ tReg = .t1 ∧ xReg = .tp ∧ yReg = .s1 ∧ nextNReg = .tp))
    (hpreChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 off0) (mr4Not4PreInsns sz0 tReg xReg yReg nextNReg) = true)
    (hpushChk : checkBioInsnAt (c01TextWords cid) ((off0 + sz0 + 32) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 tReg) = true)
    (hpostChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (off0 + sz0 + 34)) [(2, ⟨.ADD .ra .ra .a4⟩)] = true)
    (hpPre : ((mr4Not4Pcs off0 sz0).take 11).all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hpPost : ((mr4Not4Pcs off0 sz0).drop 12).all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (ht : ks₀.data.regs.get tReg = tV) (hra : ks₀.data.regs.get .ra = raV)
    (ha3 : ks₀.data.regs.get .a3 = ~~~nTermV) (hx : ks₀.data.regs.get xReg = xV)
    (hy : ks₀.data.regs.get yReg = yV) (hnn : ks₀.data.regs.get nextNReg = nextNV)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = fEnt)
    (hflen : fEnt.length < 9) :
    let (w, cOut) := mr4Not4 tV raV nTermV xV yV
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (mr4Not4Pcs off0 sz0).length →
        CoreIoExec cid c₀ sh₀ clks c' sh' [.fifoPush (c01PrivFifo cid) w]
          (mr4Not4Pcs off0 sz0)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (off0 + sz0 + 36) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .ra = cOut ∧
      ks'.data.regs.get .a3 = ~~~nextNV ∧
      (∀ r : Reg, r ≠ tReg → r ≠ .ra → r ≠ .a3 → r ≠ .a4 → ks'.data.regs.get r =
        ks₀.data.regs.get r) ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = fEnt ++ [w] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  have hdR : (tReg ≠ .ra ∧ tReg ≠ .a3 ∧ tReg ≠ .a4 ∧ tReg ≠ .x0 ∧
      xReg ≠ tReg ∧ xReg ≠ .ra ∧ xReg ≠ .a3 ∧ xReg ≠ .a4 ∧
      yReg ≠ tReg ∧ yReg ≠ .ra ∧ yReg ≠ .a3 ∧ yReg ≠ .a4 ∧
      nextNReg ≠ tReg ∧ nextNReg ≠ .ra ∧ nextNReg ≠ .a3 ∧ nextNReg ≠ .a4 ∧
      isRv32eScratchReg tReg = true ∧ sz0 % 2 = 0) := by
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      repeat (first | apply And.intro | decide)
  rcases hdR with ⟨ht1, ht2, ht3, ht0, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4,
    hn1, hn2, hn3, hn4, htSc, hszEv⟩
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ht hra ha3 hx hy hnn hlocal₀
  subst hpc₀
  let t1 := tV + raV
  let r1 : BitVec 32 := if t1.ult raV then 1#32 else 0#32
  let t2 := t1 + ~~~nTermV
  let a4a : BitVec 32 := if t2.ult (~~~nTermV) then 1#32 else 0#32
  let r2 := r1 + a4a
  let t3 := t2 + xV
  let a4b : BitVec 32 := if t3.ult xV then 1#32 else 0#32
  let r3 := r2 + a4b
  let t4 := t3 + yV
  let a4c : BitVec 32 := if t4.ult yV then 1#32 else 0#32
  have hnotNeg := bv32_xor_neg1
  let L1 : LeakTrace 32 := ((mr4Not4Pcs off0 sz0).take 11).zip
    [sz0, 4, 4, 4, 2, 2, 4, 2, 2, 4, 4] |>.map fun (p, s) => .fetch p s
  have hpcs1 : fetchPcsOfLeak L1 = (mr4Not4Pcs off0 sz0).take 11 := by
    simp [L1, fetchPcsOfLeak, mr4Not4Pcs]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_block (L := L1) (pcs := (mr4Not4Pcs off0 sz0).take 11)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + sz0 + 32) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get tReg = t4 ∧ ks.data.regs.get .ra = r3 ∧
        ks.data.regs.get .a4 = a4c ∧ ks.data.regs.get .a3 = ~~~nextNV ∧
        ∀ r : Reg, r ≠ tReg → r ≠ .ra → r ≠ .a3 → r ≠ .a4 → ks.data.regs.get r = rf0.get r)
      hrel₀ hlocal₀ hpcs1 hpPre hpreChk (by
        unfold mr4Not4PreInsns
        refine sl_add (v := t1) (by rw [ht, hra]) fun s1 hs1 => ?_
        refine sl_sltu (v := r1) (by
          rw [hs1, RegFile.get_set_same _ ht0, RegFile.get_set_of_ne _ ht1, hra]) fun s2 hs2 => ?_
        refine sl_add (v := t2) (by
          rw [hs2, RegFile.get_set_of_ne _ ht1.symm, RegFile.get_set_of_ne _ (by decide),
            hs1, RegFile.get_set_same _ ht0, RegFile.get_set_of_ne _ ht2, ha3]) fun s3 hs3 => ?_
        refine sl_sltu (v := a4a) (by
          rw [hs3, RegFile.get_set_same _ ht0, RegFile.get_set_of_ne _ ht2,
            hs2, RegFile.get_set_of_ne _ (by decide), hs1, RegFile.get_set_of_ne _ ht2, ha3])
          fun s4 hs4 => ?_
        refine sl_add (v := r2) (by
          rw [hs4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hs3, RegFile.get_set_of_ne _ ht1, hs2, RegFile.get_set_same _ (by decide)])
          fun s5 hs5 => ?_
        have hs5o : ∀ r : Reg, r ≠ tReg → r ≠ .ra → r ≠ .a4 → s5.get r = rf0.get r := by
          intro r h1 h2 h3
          rw [hs5, RegFile.get_set_of_ne _ h2.symm, hs4, RegFile.get_set_of_ne _ h3.symm,
            hs3, RegFile.get_set_of_ne _ h1.symm, hs2, RegFile.get_set_of_ne _ h2.symm,
            hs1, RegFile.get_set_of_ne _ h1.symm]
        have hs5t : s5.get tReg = t2 := by
          rw [hs5, RegFile.get_set_of_ne _ ht1.symm, hs4, RegFile.get_set_of_ne _ ht3.symm,
            hs3, RegFile.get_set_same _ ht0]
        have hs5ra : s5.get .ra = r2 := by rw [hs5, RegFile.get_set_same _ (by decide)]
        refine sl_add (v := t3) (by rw [hs5t, hs5o xReg hx1 hx2 hx4, hx]) fun s6 hs6 => ?_
        refine sl_sltu (v := a4b) (by
          rw [hs6, RegFile.get_set_same _ ht0, RegFile.get_set_of_ne _ hx1.symm,
            hs5o xReg hx1 hx2 hx4, hx]) fun s7 hs7 => ?_
        refine sl_add (v := r3) (by
          rw [hs7, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hs6, RegFile.get_set_of_ne _ ht1, hs5ra]) fun s8 hs8 => ?_
        refine sl_add (v := t4) (by
          rw [hs8, RegFile.get_set_of_ne _ ht1.symm, RegFile.get_set_of_ne _ hy2.symm,
            hs7, RegFile.get_set_of_ne _ ht3.symm, RegFile.get_set_of_ne _ hy4.symm,
            hs6, RegFile.get_set_same _ ht0, RegFile.get_set_of_ne _ hy1.symm,
            hs5o yReg hy1 hy2 hy4, hy]) fun s9 hs9 => ?_
        refine sl_sltu (v := a4c) (by
          rw [hs9, RegFile.get_set_same _ ht0, RegFile.get_set_of_ne _ hy1.symm,
            hs8, RegFile.get_set_of_ne _ hy2.symm, hs7, RegFile.get_set_of_ne _ hy4.symm,
            hs6, RegFile.get_set_of_ne _ hy1.symm, hs5o yReg hy1 hy2 hy4, hy]) fun s10 hs10 => ?_
        refine sl_xori (v := ~~~nextNV) (by
          rw [hs10, RegFile.get_set_of_ne _ hn4.symm, hs9, RegFile.get_set_of_ne _ hn1.symm,
            hs8, RegFile.get_set_of_ne _ hn2.symm, hs7, RegFile.get_set_of_ne _ hn4.symm,
            hs6, RegFile.get_set_of_ne _ hn1.symm, hs5o nextNReg hn1 hn2 hn4, hnn, hnotNeg])
          fun s11 hs11 => ?_
        refine ⟨⟨by congr 1, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hs11, RegFile.get_set_of_ne _ ht2.symm, hs10, RegFile.get_set_of_ne _ ht3.symm,
            hs9, RegFile.get_set_same _ ht0]
        · rw [hs11, RegFile.get_set_of_ne _ (by decide), hs10, RegFile.get_set_of_ne _ (by decide),
            hs9, RegFile.get_set_of_ne _ ht1, hs8, RegFile.get_set_same _ (by decide)]
        · rw [hs11, RegFile.get_set_of_ne _ (by decide), hs10, RegFile.get_set_same _ (by decide)]
        · rw [hs11, RegFile.get_set_same _ (by decide)]
        · intro r hr1 hr2 hr3 hr4
          rw [hs11, RegFile.get_set_of_ne _ hr3.symm, hs10, RegFile.get_set_of_ne _ hr4.symm,
            hs9, RegFile.get_set_of_ne _ hr1.symm, hs8, RegFile.get_set_of_ne _ hr2.symm,
            hs7, RegFile.get_set_of_ne _ hr4.symm, hs6, RegFile.get_set_of_ne _ hr1.symm,
            hs5o r hr1 hr2 hr4]
        · simp [L1, mr4Not4Pcs, Nat.add_assoc, BitVec.zero_add])
  rcases hP1 with ⟨hpc1, hdm1, ht_1, hra_1, ha4_1, ha3_1, hoth1⟩
  -- 2. IO push: `ADD FIFO x0 tReg`
  have hc1pc : c1.pc = BitVec.ofNat 32 (2 * ((off0 + sz0 + 32) / 2)) := by
    rw [core_pc_of_pcAt hrel1 hpc1]; congr 1; omega
  have hsh1_w : (sh1.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hfif1, hfif]; exact decide_eq_true hflen
  have ⟨hE2_1, hrel2⟩ := step_pushFifo hrel1 hc1pc (by decide) hpushChk htSc hsh1_w
  let sh2 :=
    { sh1 with fifos := sh1.fifos.set fid ((sh1.fifos.get fid).push (ks1.data.regs.get tReg)) }
  let ks2 : MachineState 32 :=
    { ks1 with pc := Int64.ofBitVec ((c1.pc + BitVec.ofNat 32 2).zeroExtend 64) }
  have hpc2 : ks2.pc = pcAt 0#32 (off0 + sz0 + 34) := by
    dsimp only [ks2, pcAt]; rw [core_pc_of_pcAt hrel1 hpc1, bv32_ofNat_add, BitVec.zero_add]
  have hks2_eq : ks2 = ⟨⟨ks1.data.regs, dm0, ks1.data.csrs⟩, pcAt 0#32 (off0 + sz0 + 34)⟩ := by
    have hd : ks2.data = ⟨ks1.data.regs, dm0, ks1.data.csrs⟩ := by change ks1.data = _; rw [← hdm1]
    show Kraken.MachineState.mk ks2.data ks2.pc = _; rw [hd, hpc2]
  -- 3. Pure post: `ADD ra ra a4`
  let L3 : LeakTrace 32 := [.fetch (0#32 + BitVec.ofNat 32 (off0 + sz0 + 34)) 2]
  have hpcs3 : fetchPcsOfLeak L3 = (mr4Not4Pcs off0 sz0).drop 12 := by
    simp [L3, fetchPcsOfLeak, mr4Not4Pcs, Nat.add_assoc]
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_block (ks₀ := ks2) (L := L3) (pcs := (mr4Not4Pcs off0 sz0).drop 12)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + sz0 + 36) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .ra = r3 + a4c ∧ ks.data.regs.get .a3 = ~~~nextNV ∧
        ∀ r : Reg, r ≠ tReg → r ≠ .ra → r ≠ .a3 → r ≠ .a4 → ks.data.regs.get r = rf0.get r)
      hrel2 (by rw [show ks2.data.dmem = dm0 from hdm1]; exact hlocal₀) hpcs3 hpPost
      (by
        rw [hpc2]; exact hpostChk) (by
        rw [hks2_eq]
        refine sl_add (v := r3 + a4c) (by rw [hra_1, ha4_1]) fun s1 hs1 => ?_
        refine ⟨⟨by congr 1, rfl, ?_, ?_, ?_⟩, ?_⟩
        · rw [hs1, RegFile.get_set_same _ (by decide)]
        · rw [hs1, RegFile.get_set_of_ne _ (by decide), ha3_1]
        · intro r hr1 hr2 hr3 hr4
          rw [hs1, RegFile.get_set_of_ne _ hr2.symm, hoth1 r hr1 hr2 hr3 hr4]
        · simp [L3])
  rcases hP3 with ⟨hpc3, hdm3, hra_3, ha3_3, hoth3⟩
  have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans hE1 (coreIoExec_one hE2_1)) hE3
  have hpcAll : (mr4Not4Pcs off0 sz0).take 11 ++ [c1.pc] ++ (mr4Not4Pcs off0 sz0).drop 12 =
      mr4Not4Pcs off0 sz0 := by
    rw [core_pc_of_pcAt hrel1 hpc1]; simp [mr4Not4Pcs, Nat.add_assoc]
  have hopsAll : ([] : List BioIoOp) ++ [.fifoPush fid (ks1.data.regs.get tReg)] ++ [] =
      [.fifoPush fid t4] := by rw [ht_1]; rfl
  rw [hpcAll, hopsAll] at hEall
  have hflt1 : sh1.filter = sh₀.filter :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hoffAll : bioOffDmemPreserved cid dm0 sh₀ sh3 := by
    have h12 : bioOffDmemPreserved cid dm0 sh₀ sh2 :=
      bioOffDmemPreserved_trans (dm₁ := ks1.data.dmem) (by rw [hdm1]; intro _; exact Iff.rfl)
        hflt1 hoff1 bioOffDmemPreserved_fifo
    exact bioOffDmemPreserved_trans (by
      rw [show ks2.data.dmem =
      dm0 from hdm1]; intro _; exact Iff.rfl)
      hflt1 h12 hoff3
  refine ⟨c3, sh3, ks3, hEall, hrel3, hpc3, hdm3, hra_3, ha3_3, hoth3, ?_, ?_, hoffAll⟩
  · rw [hfif3]; dsimp only [sh2]
    rw [Vec4.get_set_same, ht_1, bioFifo_push_entries _ t4 hsh1_w, hfif1, hfif]
  · intro f hf
    rw [hfif3]; dsimp only [sh2]
    rw [Vec4.get_set_of_ne _ hf.symm, hfif1]

/-! ## 2. Complete `montRed4` (`0x03e8..0x04ea`) -/

/-- Exact PC trace of `montRed4` (`0x03e8..0x04ea`). -/
def feMulMontRed4Pcs : List (BitVec 32) :=
  [0x3e8#32, 0x3ea#32, 0x3ec#32, 0x3f0#32, 0x3f4#32] ++
  mr4Add2Pcs 0x3f8 ++ mr4Add2Pcs 0x40c ++
  [0x420#32, 0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32, 0x438#32, 0x43a#32] ++
  [0x43c#32, 0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32, 0x456#32, 0x458#32,
   0x45c#32, 0x460#32, 0x462#32, 0x464#32] ++
  mr4Not4Pcs 0x466 2 ++ mr4Not4Pcs 0x48c 4 ++
  [0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32, 0x4cc#32, 0x4ce#32] ++
  [0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32, 0x4e8#32]

/-- Exact 16-op FIFO I/O trace of `montRed4` (`0x03e8..0x04ea`). -/
def feMulMontRed4IoOps (fid : FifoId) (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 32)
    (ws : List (BitVec 32)) : List BioIoOp :=
  [ .fifoPop fid s0, .fifoPop fid s1, .fifoPop fid s2, .fifoPop fid s3,
    .fifoPop fid s4, .fifoPush fid (ws.getD 0 0#32),
    .fifoPop fid s5, .fifoPush fid (ws.getD 1 0#32),
    .fifoPop fid s6, .fifoPush fid (ws.getD 2 0#32),
    .fifoPop fid s7, .fifoPush fid (ws.getD 3 0#32),
    .fifoPush fid (ws.getD 4 0#32), .fifoPush fid (ws.getD 5 0#32),
    .fifoPush fid (ws.getD 6 0#32), .fifoPush fid (ws.getD 7 0#32) ]

private def mr4W2MidInsns : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a4 .a3 .tp⟩), (4, ⟨.ADD .a3 .a3 .s0⟩), (4, ⟨.SLTU .a5 .a3 .s0⟩),
    (2, ⟨.ADD .a4 .a4 .a5⟩), (2, ⟨.ADD .a3 .a3 .ra⟩), (4, ⟨.SLTU .ra .a3 .ra⟩) ]

private noncomputable def mr4W3MidInsns : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x27 .a3 .s0⟩), (4, ⟨.SLTU .a5 .a3 .s0⟩), (4, ⟨.XORI .a5 .a5 (.int64 1)⟩),
    (4, ⟨.ADD .x27 .x27 .s1⟩), (4, ⟨.SLTU .a4 .x27 .s1⟩), (2, ⟨.ADD .a5 .a5 .a4⟩),
    (2, ⟨.ADD .x27 .x27 .ra⟩), (4, ⟨.SLTU .ra .x27 .ra⟩), (4, ⟨.XORI .a3 .s1 (.int64 (-1))⟩) ]

private def mr4W6PreInsns : List (Nat × Instr) :=
  [ (4, ⟨.ADD .t2 .t2 .ra⟩), (4, ⟨.SLTU .ra .t2 .ra⟩), (4, ⟨.ADD .t2 .t2 .a3⟩),
    (4, ⟨.SLTU .a4 .t2 .a3⟩), (2, ⟨.ADD .ra .ra .a4⟩), (2, ⟨.ADD .t2 .t2 .gp⟩),
    (4, ⟨.SLTU .a4 .t2 .gp⟩) ]

private noncomputable def mr4W7PreInsns : List (Nat × Instr) :=
  [ (4, ⟨.ADD .x26 .x26 .ra⟩), (4, ⟨.SLTU .ra .x26 .ra⟩), (4, ⟨.ADD .x26 .x26 .tp⟩),
    (4, ⟨.SLTU .a4 .x26 .tp⟩), (4, ⟨.SLTIU .a5 .x26 (.int64 1)⟩), (2, ⟨.ADD .ra .ra .a4⟩),
    (2, ⟨.ADDI .x26 .x26 (.int64 (-1))⟩) ]

private theorem c01_mr4_checks_a {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    checkBioInsnAt (c01TextWords cid) (0x3e8 / 2) 2
      (.ADD .s0 .x0 (fifoReg (c01PrivFifo cid))) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x3ea / 2) 2
      (.ADD .s1 .x0 (fifoReg (c01PrivFifo cid))) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x3ec / 2) 4
      (.ADDI .gp (fifoReg (c01PrivFifo cid)) (.int64 0)) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x3f0 / 2) 4
      (.ADD .tp .s0 (fifoReg (c01PrivFifo cid))) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x3f4) [(4, ⟨.SLTU .ra .tp .s0⟩)] = true ∧
    ([0x3f4#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x3f8 / 2) 4
      (.ADD .a3 .s1 (fifoReg (c01PrivFifo cid))) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x3fc) (mr4Add2MidInsns .s1) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x402 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a3) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x404) mr4Add2PostInsns = true ∧
    (((mr4Add2Pcs 0x3f8).drop 1).take 2).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ((mr4Add2Pcs 0x3f8).drop 4).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x40c / 2) 4
      (.ADD .a3 .gp (fifoReg (c01PrivFifo cid))) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x410) (mr4Add2MidInsns .gp) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x416 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a3) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x418) mr4Add2PostInsns = true ∧
    (((mr4Add2Pcs 0x40c).drop 1).take 2).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ((mr4Add2Pcs 0x40c).drop 4).all (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      by decide +kernel, c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel,
      by decide +kernel, c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel⟩

private theorem c01_mr4_checks_b {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    checkBioInsnAt (c01TextWords cid) (0x420 / 2) 4
      (.ADD .a3 .tp (fifoReg (c01PrivFifo cid))) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x424) mr4W2MidInsns = true ∧
    checkBioInsnAt (c01TextWords cid) (0x438 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a3) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x43a) [(2, ⟨.ADD .ra .ra .a4⟩)] = true ∧
    ([0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ([0x43a#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x43c / 2) 4
      (.ADDI .a3 (fifoReg (c01PrivFifo cid)) (.int64 0)) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x440) mr4W3MidInsns = true ∧
    checkBioInsnAt (c01TextWords cid) (0x460 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .x27) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x462) [(2, ⟨.ADD .ra .ra .a5⟩), (2, ⟨.ADD .ra .ra .a0⟩)] = true ∧
    ([0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32, 0x456#32, 0x458#32,
      0x45c#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ([0x462#32, 0x464#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel,
      by decide +kernel, c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel⟩

private theorem c01_mr4_checks_c {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x466) (mr4Not4PreInsns 2 .t0 .gp .s0 .gp) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x488 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .t0) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x48a) [(2, ⟨.ADD .ra .ra .a4⟩)] = true ∧
    ((mr4Not4Pcs 0x466 2).take 11).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ((mr4Not4Pcs 0x466 2).drop 12).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x48c) (mr4Not4PreInsns 4 .t1 .tp .s1 .tp) = true ∧
    checkBioInsnAt (c01TextWords cid) (0x4b0 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .t1) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4b2) [(2, ⟨.ADD .ra .ra .a4⟩)] = true ∧
    ((mr4Not4Pcs 0x48c 4).take 11).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ((mr4Not4Pcs 0x48c 4).drop 12).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4b4) mr4W6PreInsns = true ∧
    checkBioInsnAt (c01TextWords cid) (0x4cc / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .t2) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4ce) [(2, ⟨.ADD .ra .ra .a4⟩)] = true ∧
    ([0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ([0x4ce#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4d0) mr4W7PreInsns = true ∧
    checkBioInsnAt (c01TextWords cid) (0x4e8 / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .x26) = true ∧
    ([0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel, by decide +kernel⟩

private theorem c01_fe_mul_montRed4_hi {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {cE : BioCoreState} {shE : BioSharedState} {ksE : MachineState 32}
    {s0 s1 s2 q3 t0V t1V t2V x26V ra7 w0 w1 w2 w3 w4 w5 w6 w7 ra8 ra9 ra10 r11 b11 : BitVec 32}
    (hrelE : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 cE shE ksE)
    (hlocalE : BioLocalSramDom ksE.data.dmem)
    (hpcE : ksE.pc = pcAt 0#32 0x466)
    (hs0 : ksE.data.regs.get .s0 = s0) (hs1 : ksE.data.regs.get .s1 = s1)
    (hgp : ksE.data.regs.get .gp = s2) (htp : ksE.data.regs.get .tp = q3)
    (ht0 : ksE.data.regs.get .t0 = t0V) (ht1 : ksE.data.regs.get .t1 = t1V)
    (ht2 : ksE.data.regs.get .t2 = t2V) (hx26 : ksE.data.regs.get .x26 = x26V)
    (hraE : ksE.data.regs.get .ra = ra7) (ha3E : ksE.data.regs.get .a3 = ~~~s1)
    (hfifE : (shE.fifos.get (c01PrivFifo cid)).entries = [w0, w1, w2, w3])
    (hmr4 : mr4Not4 t0V ra7 s1 s2 s0 = (w4, ra8))
    (hmr5 : mr4Not4 t1V ra8 s2 q3 s1 = (w5, ra9))
    (hmr6 : mr4Not3 t2V ra9 q3 s2 = (w6, ra10))
    (hmr7 : mr4L11 x26V ra10 q3 = (w7, r11, b11)) :
    let fid := c01PrivFifo cid
    let pcs := mr4Not4Pcs 0x466 2 ++ mr4Not4Pcs 0x48c 4 ++
      [0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32, 0x4cc#32, 0x4ce#32,
       0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32, 0x4e8#32]
    ∃ (cJ : BioCoreState) (shJ : BioSharedState) (ksJ : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid cE shE clks cJ shJ
          [.fifoPush fid w4, .fifoPush fid w5, .fifoPush fid w6, .fifoPush fid w7] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 cJ shJ ksJ ∧
      ksJ.pc = pcAt 0#32 0x4ea ∧
      ksJ.data.dmem = ksE.data.dmem ∧
      ksJ.data.regs.get .ra - ksJ.data.regs.get .a5 = r11 - b11 ∧
      ksJ.data.regs.get .a2 = ksE.data.regs.get .a2 ∧
      ksJ.data.regs.get .sp = ksE.data.regs.get .sp ∧
      (shJ.fifos.get fid).entries = [w0, w1, w2, w3, w4, w5, w6, w7] ∧
      (∀ f : FifoId, f ≠ fid → shJ.fifos.get f = shE.fifos.get f) ∧
      bioOffDmemPreserved cid ksE.data.dmem shE shJ := by
  let fid := c01PrivFifo cid
  obtain ⟨hcc0, hcc1, hcc2, hcc3, hcc4, hcc5, hcc6, hcc7, hcc8, hcc9, hcc10, hcc11,
      hcc12, hcc13, hcc14, hcc15, hcc16, hcc17⟩ := c01_mr4_checks_c hcid
  -- Step 10: W4 (`0x466..0x48c`)
  have hstW4 := c01_mr4Not4 (off0 := 0x466) (sz0 := 2) (tReg := .t0) (xReg := .gp) (yReg := .s0)
    (nextNReg := .gp) hrelE hlocalE hpcE (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    hcc0 hcc1 hcc2 hcc3 hcc4 ht0 hraE ha3E hgp hs0 hgp hfifE (by simp)
  rw [hmr4] at hstW4
  obtain ⟨cF, shF, ksF, hEF, hrelF, hpcF, hdmF, hra_F, ha3_F, hothF, hfifF, hfothF, hoffF⟩ := hstW4
  -- Step 11: W5 (`0x48c..0x4b4`)
  have hstW5 := c01_mr4Not4 (off0 := 0x48c) (sz0 := 4) (tReg := .t1) (xReg := .tp) (yReg := .s1)
    (nextNReg := .tp) hrelF (hdmF ▸ hlocalE) hpcF (by decide)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hcc5 hcc6 hcc7 hcc8 hcc9
    ((hothF .t1 (by decide) (by decide) (by decide) (by decide)).trans ht1)
    hra_F ha3_F
    ((hothF .tp (by decide) (by decide) (by decide) (by decide)).trans htp)
    ((hothF .s1 (by decide) (by decide) (by decide) (by decide)).trans hs1)
    ((hothF .tp (by decide) (by decide) (by decide) (by decide)).trans htp)
    (by simpa using hfifF) (by simp)
  rw [hmr5] at hstW5
  obtain ⟨cG, shG, ksG, hEG, hrelG, hpcG, hdmG, hra_G, ha3_G, hothG, hfifG, hfothG, hoffG⟩ := hstW5
  have hG_o : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .a3 → r ≠ .a4 → r ≠ .ra →
      ksG.data.regs.get r = ksE.data.regs.get r := fun r ht0' ht1' h3 h4 hra' =>
    (hothG r ht1' hra' h3 h4).trans (hothF r ht0' hra' h3 h4)
  -- Step 12: W6 (`0x4b4..0x4d0`)
  let t6_1 := t2V + ra9
  let r6_1 : BitVec 32 := if t6_1.ult ra9 then 1#32 else 0#32
  let t6_2 := t6_1 + ~~~q3
  let a4_6a : BitVec 32 := if t6_2.ult (~~~q3) then 1#32 else 0#32
  let r6_2 := r6_1 + a4_6a
  let w6' := t6_2 + s2
  let a4_6b : BitVec 32 := if w6'.ult s2 then 1#32 else 0#32
  have hw6Eq : w6' = w6 ∧ r6_2 + a4_6b = ra10 := by
    unfold mr4Not3 at hmr6; exact ⟨congrArg Prod.fst hmr6, congrArg Prod.snd hmr6⟩
  let LH1 : LeakTrace 32 :=
    [ .fetch 0x4b4#32 4, .fetch 0x4b8#32 4, .fetch 0x4bc#32 4, .fetch 0x4c0#32 4,
      .fetch 0x4c4#32 2, .fetch 0x4c6#32 2, .fetch 0x4c8#32 4 ]
  obtain ⟨cH1, shH1, ksH1, hEH1, hrelH1, hPH1, hdomH1, hoffH1, hfifH1⟩ :=
    step_pure_block (L := LH1)
      (pcs := [0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x4cc ∧ ks.data.dmem = ksE.data.dmem ∧
        ks.data.regs.get .t2 = w6 ∧ ks.data.regs.get .ra = r6_2 ∧
        ks.data.regs.get .a4 = a4_6b ∧
        ∀ r : Reg, r ≠ .t2 → r ≠ .ra → r ≠ .a4 → ks.data.regs.get r = ksG.data.regs.get r)
      hrelG (hdmG ▸ hdmF ▸ hlocalE) (by
        rfl) hcc13 (by rw [hpcG]; exact hcc10) (by
        rcases hksG : ksG with ⟨⟨rfG, dmG, csrsG⟩, pcG⟩
        rw [hksG] at hpcG hdmG hra_G ha3_G hG_o
        dsimp only at hpcG hdmG hra_G ha3_G hG_o
        subst hpcG
        have hGt2 : rfG.get .t2 = t2V :=
          (hG_o .t2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht2
        have hGgp : rfG.get .gp = s2 :=
          (hG_o .gp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp
        unfold mr4W6PreInsns
        refine sl_add (v := t6_1) (by rw [hGt2, hra_G]) fun r1 hr1 => ?_
        refine sl_sltu (v := r6_1) (by
          rw [hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hra_G])
          fun r2 hr2 => ?_
        refine sl_add (v := t6_2) (by
          rw [hr2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), ha3_G])
          fun r3 hr3 => ?_
        refine sl_sltu (v := a4_6a) (by
          rw [hr3, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            ha3_G]) fun r4 hr4 => ?_
        refine sl_add (v := r6_2) (by
          rw [hr4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)])
          fun r5 hr5 => ?_
        refine sl_add (v := w6') (by
          rw [hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            hGgp]) fun r6 hr6 => ?_
        refine sl_sltu (v := a4_6b) (by
          rw [hr6, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), hGgp]) fun r7 hr7 => ?_
        refine ⟨⟨rfl, hdmG.trans hdmF, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide),
            hw6Eq.1]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_same _ (by decide)]
        · rw [hr7, RegFile.get_set_same _ (by decide)]
        · intro r h1 h2 h3
          rw [hr7, RegFile.get_set_of_ne _ h3.symm, hr6, RegFile.get_set_of_ne _ h1.symm,
            hr5, RegFile.get_set_of_ne _ h2.symm, hr4, RegFile.get_set_of_ne _ h3.symm,
            hr3, RegFile.get_set_of_ne _ h1.symm, hr2, RegFile.get_set_of_ne _ h2.symm,
            hr1, RegFile.get_set_of_ne _ h1.symm])
  rcases hPH1 with ⟨hpcH1, hdmH1, ht2_H1, hra_H1, ha4_H1, hothH1⟩
  have hcH1pc : cH1.pc = BitVec.ofNat 32 (2 * (0x4cc / 2)) := core_pc_of_pcAt hrelH1 hpcH1
  have hshH1_e : (shH1.fifos.get fid).entries = [w0, w1, w2, w3, w4, w5] := by
    rw [hfifH1]; simpa using hfifG
  have hshH1_w : (shH1.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hshH1_e]; simp
  have ⟨hEH2, hrelH2⟩ := step_pushFifo hrelH1 hcH1pc (by decide) hcc11 (by decide) hshH1_w
  let shH2 :=
    { shH1 with
      fifos := shH1.fifos.set fid ((shH1.fifos.get fid).push (ksH1.data.regs.get .t2)) }
  let ksH2 : MachineState 32 :=
    { ksH1 with pc := Int64.ofBitVec ((cH1.pc + 2#32).zeroExtend 64) }
  have hpcH2 : ksH2.pc = pcAt 0#32 0x4ce := by
    dsimp only [ksH2, pcAt]; rw [core_pc_of_pcAt hrelH1 hpcH1]; rfl
  have hksH2_eq : ksH2 = ⟨⟨ksH1.data.regs, ksE.data.dmem, ksH1.data.csrs⟩, pcAt 0#32 0x4ce⟩ := by
    have hd : ksH2.data = ⟨ksH1.data.regs, ksE.data.dmem, ksH1.data.csrs⟩ := by
      change ksH1.data = _; rw [← hdmH1]
    show Kraken.MachineState.mk ksH2.data ksH2.pc = _; rw [hd, hpcH2]
  obtain ⟨cH, shH, ksH, hEH3, hrelH, hPH, hdomH, hoffH, hfifH⟩ :=
    step_pure_block (ks₀ := ksH2) (L := [.fetch 0x4ce#32 2]) (pcs := [0x4ce#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x4d0 ∧ ks.data.dmem = ksE.data.dmem ∧
        ks.data.regs.get .ra = ra10 ∧
        ∀ r : Reg, r ≠ .t2 → r ≠ .ra → r ≠ .a4 → ks.data.regs.get r = ksG.data.regs.get r)
      hrelH2 (by rw [show ksH2.data.dmem = ksE.data.dmem from hdmH1]; exact hlocalE) (by rfl) hcc14
      (by
        rw [hpcH2]; exact hcc12) (by
        rw [hksH2_eq]
        refine sl_add (v := ra10) (by rw [hra_H1, ha4_H1, hw6Eq.2]) fun r1 hr1 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩
        · rw [hr1, RegFile.get_set_same _ (by decide)]
        · intro r h1 h2 h3; rw [hr1, RegFile.get_set_of_ne _ h2.symm, hothH1 r h1 h2 h3])
  rcases hPH with ⟨hpcH, hdmH, hra_H, hothH⟩
  -- Step 13: W7 (`0x4d0..0x4ea`)
  let x7_1 := x26V + ra10
  let r7_1 : BitVec 32 := if x7_1.ult ra10 then 1#32 else 0#32
  let x7_2 := x7_1 + q3
  let a4_7 : BitVec 32 := if x7_2.ult q3 then 1#32 else 0#32
  let b11' : BitVec 32 := if x7_2.ult 1#32 then 1#32 else 0#32
  let r11' := r7_1 + a4_7
  let w7' := x7_2 + (-1#32)
  have hw7Eq : w7' = w7 ∧ r11' = r11 ∧ b11' = b11 := prod3_eq hmr7
  let LJ1 : LeakTrace 32 :=
    [ .fetch 0x4d0#32 4, .fetch 0x4d4#32 4, .fetch 0x4d8#32 4, .fetch 0x4dc#32 4,
      .fetch 0x4e0#32 4, .fetch 0x4e4#32 2, .fetch 0x4e6#32 2 ]
  obtain ⟨cJ1, shJ1, ksJ1, hEJ1, hrelJ1, hPJ1, hdomJ1, hoffJ1, hfifJ1⟩ :=
    step_pure_block (L := LJ1)
      (pcs := [0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x4e8 ∧ ks.data.dmem = ksE.data.dmem ∧
        ks.data.regs.get .x26 = w7 ∧ ks.data.regs.get .ra = r11 ∧
        ks.data.regs.get .a5 = b11 ∧
        ks.data.regs.get .a2 = ksE.data.regs.get .a2 ∧ ks.data.regs.get .sp = ksE.data.regs.get .sp)
      hrelH (hdmH ▸ hlocalE) (by
        rfl) hcc17 (by rw [hpcH]; exact hcc15) (by
        rcases hksH : ksH with ⟨⟨rfH, dmH, csrsH⟩, pcH⟩
        rw [hksH] at hpcH hdmH hra_H hothH
        dsimp only at hpcH hdmH hra_H hothH
        subst hpcH
        have hHx26 : rfH.get .x26 = x26V :=
          (hothH .x26 (by decide) (by decide) (by decide)).trans
            ((hG_o .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26)
        have hHtp : rfH.get .tp = q3 :=
          (hothH .tp (by decide) (by decide) (by decide)).trans
            ((hG_o .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans htp)
        unfold mr4W7PreInsns
        refine sl_add (v := x7_1) (by rw [hHx26, hra_H]) fun r1 hr1 => ?_
        refine sl_sltu (v := r7_1) (by
          rw [hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hra_H])
          fun r2 hr2 => ?_
        refine sl_add (v := x7_2) (by
          rw [hr2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hHtp])
          fun r3 hr3 => ?_
        refine sl_sltu (v := a4_7) (by
          rw [hr3, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            hHtp]) fun r4 hr4 => ?_
        refine sl_sltiu (v := b11') (by
          rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
            RegFile.get_set_same _ (by decide)]; rfl)
          fun r5 hr5 => ?_
        refine sl_add (v := r11') (by
          rw [hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)])
          fun r6 hr6 => ?_
        refine sl_addi (v := w7') (by
          rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide)]; rfl)
          fun r7 hr7 => ?_
        refine ⟨⟨rfl, hdmH, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr7, RegFile.get_set_same _ (by decide), hw7Eq.1]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide),
            hw7Eq.2.1]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_same _ (by decide), hw7Eq.2.2]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide),
            hothH .a2 (by decide) (by decide) (by decide),
            hG_o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)]
        · rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide),
            hothH .sp (by decide) (by decide) (by decide),
            hG_o .sp (by decide) (by decide) (by decide) (by decide) (by decide)])
  rcases hPJ1 with ⟨hpcJ1, hdmJ1, hx26_J1, hra_J1, ha5_J1, ha2_J1, hsp_J1⟩
  have hcJ1pc : cJ1.pc = BitVec.ofNat 32 (2 * (0x4e8 / 2)) := core_pc_of_pcAt hrelJ1 hpcJ1
  have hshJ1_e : (shJ1.fifos.get fid).entries = [w0, w1, w2, w3, w4, w5, w6] := by
    rw [hfifJ1, hfifH]; dsimp only [shH2]
    rw [Vec4.get_set_same, ht2_H1, bioFifo_push_entries _ w6 hshH1_w, hshH1_e]; rfl
  have hshJ1_w : (shJ1.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hshJ1_e]; simp
  have ⟨hEJ2, hrelJ⟩ := step_pushFifo hrelJ1 hcJ1pc (by decide) hcc16 (by decide) hshJ1_w
  let cJ := { cJ1 with pc := cJ1.pc + 2#32 }
  let shJ :=
    { shJ1 with
      fifos := shJ1.fifos.set fid ((shJ1.fifos.get fid).push (ksJ1.data.regs.get .x26)) }
  let ksJ : MachineState 32 :=
    { ksJ1 with pc := Int64.ofBitVec ((cJ1.pc + 2#32).zeroExtend 64) }
  have hEG' := coreIoExec_forall_trans hEF hEG
  have hEH' := coreIoExec_forall_trans (coreIoExec_forall_trans hEH1 (coreIoExec_one hEH2)) hEH3
  have hEJ' := coreIoExec_forall_trans hEJ1 (coreIoExec_one hEJ2)
  have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans hEG' hEH') hEJ'
  have hflt : ∀ {c₁ c₂ sh₁ sh₂ ops pcs},
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops pcs) → sh₂.filter = sh₁.filter := fun h =>
    ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
      (applyBioIoOps_filter _ _)
  have hoffAll : bioOffDmemPreserved cid ksE.data.dmem shE shJ := by
    have h0G := bioOffDmemPreserved_trans (by
      rw [hdmF]; intro _; exact Iff.rfl) (hflt hEF) hoffF hoffG
    have hfG : shG.filter = shE.filter := hflt hEG'
    have h0H1 := bioOffDmemPreserved_trans (by
      rw [hdmG,
      hdmF]; intro _; exact Iff.rfl) hfG h0G hoffH1
    have hfH1 : shH1.filter = shE.filter := (hflt hEH1).trans hfG
    have h0H2 : bioOffDmemPreserved cid ksE.data.dmem shE shH2 :=
      bioOffDmemPreserved_trans (dm₁ := ksH1.data.dmem) (by rw [hdmH1]; intro _; exact Iff.rfl)
        hfH1 h0H1 bioOffDmemPreserved_fifo
    have h0H := bioOffDmemPreserved_trans
      (by rw [show ksH2.data.dmem = ksE.data.dmem from hdmH1]; intro _; exact Iff.rfl)
      (show shH2.filter = shE.filter from hfH1) h0H2 hoffH
    have hfH : shH.filter = shE.filter := (hflt hEH').trans hfG
    have h0J1 := bioOffDmemPreserved_trans (by rw [hdmH]; intro _; exact Iff.rfl) hfH h0H hoffJ1
    exact bioOffDmemPreserved_trans (dm₁ := ksJ1.data.dmem)
      (by rw [hdmJ1]; intro _; exact Iff.rfl) ((hflt hEJ1).trans hfH) h0J1 bioOffDmemPreserved_fifo
  refine ⟨cJ, shJ, ksJ, ?_, hrelJ, ?_, hdmJ1, by rw [hra_J1, ha5_J1], ha2_J1, hsp_J1, ?_, ?_,
    hoffAll⟩
  · have hpcE : (mr4Not4Pcs 0x466 2 ++ mr4Not4Pcs 0x48c 4) ++
        (([0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32] ++ [cH1.pc]) ++
          [0x4ce#32]) ++
        ([0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32] ++ [cJ1.pc]) =
        mr4Not4Pcs 0x466 2 ++ mr4Not4Pcs 0x48c 4 ++
          [0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32, 0x4cc#32, 0x4ce#32,
           0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32, 0x4e8#32] := by
      rw [core_pc_of_pcAt hrelH1 hpcH1, core_pc_of_pcAt hrelJ1 hpcJ1]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hopsE : ([BioIoOp.fifoPush fid w4] ++ [.fifoPush fid w5]) ++
        (([] ++ [.fifoPush fid (ksH1.data.regs.get .t2)]) ++ []) ++
        ([] ++ [.fifoPush fid (ksJ1.data.regs.get .x26)]) =
        [.fifoPush fid w4, .fifoPush fid w5, .fifoPush fid w6, .fifoPush fid w7] := by
      rw [ht2_H1, hx26_J1]; rfl
    rwa [hpcE, hopsE] at hEall
  · dsimp only [ksJ, pcAt]; rw [core_pc_of_pcAt hrelJ1 hpcJ1]; rfl
  · dsimp only [shJ]
    rw [Vec4.get_set_same, hx26_J1, bioFifo_push_entries _ w7 hshJ1_w, hshJ1_e]; rfl
  · intro f hf
    dsimp only [shJ]
    rw [Vec4.get_set_of_ne _ hf.symm, hfifJ1, hfifH]
    dsimp only [shH2]
    rw [Vec4.get_set_of_ne _ hf.symm, hfifH1, hfothG f hf, hfothF f hf]

private theorem c01_fe_mul_montRed4_mid {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {cC : BioCoreState} {shC : BioSharedState} {ksC : MachineState 32}
    {s0 s1 q3 s6 s7 ra5 w8V w0 w1 w2 w3 ra6 ra7 : BitVec 32}
    (hrelC : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 cC shC ksC)
    (hlocalC : BioLocalSramDom ksC.data.dmem)
    (hpcC : ksC.pc = pcAt 0#32 0x420)
    (hs0 : ksC.data.regs.get .s0 = s0) (hs1 : ksC.data.regs.get .s1 = s1)
    (htp : ksC.data.regs.get .tp = q3) (ha0 : ksC.data.regs.get .a0 = w8V)
    (hraC : ksC.data.regs.get .ra = ra5)
    (hfifC : (shC.fifos.get (c01PrivFifo cid)).entries = [s6, s7, w0, w1])
    (hmr2 : mr4Add3 q3 s6 s0 ra5 = (w2, ra6))
    (hmr3 : mr4L7 s7 s0 s1 ra6 w8V = (w3, ra7)) :
    let fid := c01PrivFifo cid
    let pcs := [0x420#32, 0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32, 0x438#32,
      0x43a#32, 0x43c#32, 0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32, 0x456#32,
      0x458#32, 0x45c#32, 0x460#32, 0x462#32, 0x464#32]
    ∃ (cE : BioCoreState) (shE : BioSharedState) (ksE : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid cC shC clks cE shE
          [.fifoPop fid s6, .fifoPush fid w2, .fifoPop fid s7, .fifoPush fid w3] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 cE shE ksE ∧
      ksE.pc = pcAt 0#32 0x466 ∧
      ksE.data.dmem = ksC.data.dmem ∧
      ksE.data.regs.get .ra = ra7 ∧
      ksE.data.regs.get .a3 = ~~~s1 ∧
      (∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
        ksE.data.regs.get r = ksC.data.regs.get r) ∧
      (shE.fifos.get fid).entries = [w0, w1, w2, w3] ∧
      (∀ f : FifoId, f ≠ fid → shE.fifos.get f = shC.fifos.get f) ∧
      bioOffDmemPreserved cid ksC.data.dmem shC shE := by
  let fid := c01PrivFifo cid
  obtain ⟨hcb0, hcb1, hcb2, hcb3, hcb4, hcb5, hcb6, hcb7, hcb8, hcb9, hcb10, hcb11⟩ :=
    c01_mr4_checks_b hcid
  -- Step 8: W2 (`0x420..0x43c`, `mr4Add3 q3 s6 s0 ra5`)
  have hcCpc : cC.pc = BitVec.ofNat 32 (2 * (0x420 / 2)) := core_pc_of_pcAt hrelC hpcC
  have ⟨hED1, hrelD1⟩ := step_popFifo_add hrelC hcCpc (by decide) hcb0
    (by decide) (by decide) (by decide) hfifC
  let shD1 := { shC with fifos := shC.fifos.set fid (shC.fifos.get fid).pop.2 }
  let ksD1 : MachineState 32 :=
    { data := { ksC.data with regs := ksC.data.regs.set .a3 (ksC.data.regs.get .tp + s6) }
      pc := Int64.ofBitVec ((cC.pc + 4#32).zeroExtend 64) }
  have hpcD1 : ksD1.pc = pcAt 0#32 0x424 := by
    dsimp only [ksD1, pcAt]; rw [core_pc_of_pcAt hrelC hpcC]; rfl
  have hksD1_eq : ksD1 = ⟨⟨ksC.data.regs.set .a3 (q3 + s6), ksC.data.dmem, ksC.data.csrs⟩,
      pcAt 0#32 0x424⟩ := by
    have hd : ksD1.data = ⟨ksC.data.regs.set .a3 (q3 + s6), ksC.data.dmem, ksC.data.csrs⟩ := by
      change { ksC.data with regs := ksC.data.regs.set .a3 (ksC.data.regs.get .tp + s6) } = _
      rw [htp]
    show Kraken.MachineState.mk ksD1.data ksD1.pc = _; rw [hd, hpcD1]
  let a4_2a : BitVec 32 := if (q3 + s6).ult q3 then 1#32 else 0#32
  let a5_2b : BitVec 32 := if (q3 + s6 + s0).ult s0 then 1#32 else 0#32
  let a4_2 := a4_2a + a5_2b
  let w2' := (q3 + s6 + s0) + ra5
  let ra_2a : BitVec 32 := if w2'.ult ra5 then 1#32 else 0#32
  have hw2Eq : w2' = w2 ∧ ra_2a + a4_2 = ra6 := by
    unfold mr4Add3 at hmr2; exact ⟨congrArg Prod.fst hmr2, congrArg Prod.snd hmr2⟩
  let LD2 : LeakTrace 32 :=
    [ .fetch 0x424#32 4, .fetch 0x428#32 4, .fetch 0x42c#32 4,
      .fetch 0x430#32 2, .fetch 0x432#32 2, .fetch 0x434#32 4 ]
  obtain ⟨cD2, shD2, ksD2, hED2, hrelD2, hPD2, hdomD2, hoffD2, hfifD2⟩ :=
    step_pure_block (ks₀ := ksD1) (L := LD2)
      (pcs := [0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x438 ∧ ks.data.dmem = ksC.data.dmem ∧
        ks.data.regs.get .a3 = w2 ∧ ks.data.regs.get .ra = ra_2a ∧
        ks.data.regs.get .a4 = a4_2 ∧
        ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
          ks.data.regs.get r = ksC.data.regs.get r)
      hrelD1 hlocalC (by rfl) hcb4 (by rw [hpcD1]; exact hcb1) (by
        rw [hksD1_eq]
        unfold mr4W2MidInsns
        refine sl_sltu (v := a4_2a) (by
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), htp])
          fun r1 hr1 => ?_
        refine sl_add (v := q3 + s6 + s0) (by
          rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0])
          fun r2 hr2 => ?_
        refine sl_sltu (v := a5_2b) (by
          rw [hr2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0])
          fun r3 hr3 => ?_
        refine sl_add (v := a4_2) (by
          rw [hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)])
          fun r4 hr4 => ?_
        refine sl_add (v := w2') (by
          rw [hr4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hraC])
          fun r5 hr5 => ?_
        refine sl_sltu (v := ra_2a) (by
          rw [hr5, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hraC]) fun r6 hr6 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_same _ (by decide),
            hw2Eq.1]
        · rw [hr6, RegFile.get_set_same _ (by decide)]
        · rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_same _ (by decide)]
        · intro r h1 h2 h3 h4
          rw [hr6, RegFile.get_set_of_ne _ h4.symm, hr5, RegFile.get_set_of_ne _ h1.symm,
            hr4, RegFile.get_set_of_ne _ h2.symm, hr3, RegFile.get_set_of_ne _ h3.symm,
            hr2, RegFile.get_set_of_ne _ h1.symm, hr1, RegFile.get_set_of_ne _ h2.symm,
            RegFile.get_set_of_ne _ h1.symm])
  rcases hPD2 with ⟨hpcD2, hdmD2, ha3_D2, hra_D2, ha4_D2, hothD2⟩
  have hcD2pc : cD2.pc = BitVec.ofNat 32 (2 * (0x438 / 2)) := core_pc_of_pcAt hrelD2 hpcD2
  have hshD2_e : (shD2.fifos.get fid).entries = [s7, w0, w1] := by
    rw [hfifD2]; dsimp only [shD1]; rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ s6 _ hfifC
  have hshD2_w : (shD2.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hshD2_e]; simp
  have ⟨hED3, hrelD3⟩ := step_pushFifo hrelD2 hcD2pc (by decide) hcb2 (by decide) hshD2_w
  let shD3 :=
    { shD2 with
      fifos := shD2.fifos.set fid ((shD2.fifos.get fid).push (ksD2.data.regs.get .a3)) }
  let ksD3 : MachineState 32 :=
    { ksD2 with pc := Int64.ofBitVec ((cD2.pc + 2#32).zeroExtend 64) }
  have hpcD3 : ksD3.pc = pcAt 0#32 0x43a := by
    dsimp only [ksD3, pcAt]; rw [core_pc_of_pcAt hrelD2 hpcD2]; rfl
  have hksD3_eq : ksD3 = ⟨⟨ksD2.data.regs, ksC.data.dmem, ksD2.data.csrs⟩,
      pcAt 0#32 0x43a⟩ := by
    have hd : ksD3.data = ⟨ksD2.data.regs, ksC.data.dmem, ksD2.data.csrs⟩ := by
      change ksD2.data = _; rw [← hdmD2]
    show Kraken.MachineState.mk ksD3.data ksD3.pc = _; rw [hd, hpcD3]
  obtain ⟨cD, shD, ksD, hED4, hrelD, hPD, hdomD, hoffD, hfifD⟩ :=
    step_pure_block (ks₀ := ksD3) (L := [.fetch 0x43a#32 2]) (pcs := [0x43a#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x43c ∧ ks.data.dmem = ksC.data.dmem ∧
        ks.data.regs.get .ra = ra6 ∧
        ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
          ks.data.regs.get r = ksC.data.regs.get r)
      hrelD3 (by rw [show ksD3.data.dmem = ksC.data.dmem from hdmD2]; exact hlocalC) (by rfl) hcb5
      (by
        rw [hpcD3]; exact hcb3) (by
        rw [hksD3_eq]
        refine sl_add (v := ra6) (by rw [hra_D2, ha4_D2, hw2Eq.2]) fun r1 hr1 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩
        · rw [hr1, RegFile.get_set_same _ (by decide)]
        · intro r h1 h2 h3 h4; rw [hr1, RegFile.get_set_of_ne _ h4.symm, hothD2 r h1 h2 h3 h4])
  rcases hPD with ⟨hpcD, hdmD, hra_D, hothD⟩
  -- Step 9: W3 (`0x43c..0x466`, `mr4L7 s7 s0 s1 ra6 w8V` + hoisted `a3 = ~~~s1`)
  have hcDpc : cD.pc = BitVec.ofNat 32 (2 * (0x43c / 2)) := core_pc_of_pcAt hrelD hpcD
  have hfifD' : (shD.fifos.get fid).entries = [s7, w0, w1, w2] := by
    rw [hfifD]; dsimp only [shD3]
    rw [Vec4.get_set_same, ha3_D2, bioFifo_push_entries _ w2 hshD2_w, hshD2_e]; rfl
  have ⟨hEE1, hrelE1⟩ := step_popFifo_addi hrelD hcDpc (by decide) hcb6
    (by decide) (by decide) hfifD'
  let shE1 := { shD with fifos := shD.fifos.set fid (shD.fifos.get fid).pop.2 }
  let ksE1 : MachineState 32 :=
    { data := { ksD.data with regs := ksD.data.regs.set .a3 s7 }
      pc := Int64.ofBitVec ((cD.pc + 4#32).zeroExtend 64) }
  have hpcE1 : ksE1.pc = pcAt 0#32 0x440 := by
    dsimp only [ksE1, pcAt]; rw [core_pc_of_pcAt hrelD hpcD]; rfl
  have hksE1_eq : ksE1 = ⟨⟨ksD.data.regs.set .a3 s7, ksC.data.dmem, ksD.data.csrs⟩,
      pcAt 0#32 0x440⟩ := by
    have hd : ksE1.data = ⟨ksD.data.regs.set .a3 s7, ksC.data.dmem, ksD.data.csrs⟩ := by
      change { ksD.data with regs := ksD.data.regs.set .a3 s7 } = _; rw [← hdmD]
    show Kraken.MachineState.mk ksE1.data ksE1.pc = _; rw [hd, hpcE1]
  let d0 := s7 - s0
  let a5_3a : BitVec 32 := (if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32
  let d1 := d0 + s1
  let a4_3 : BitVec 32 := if d1.ult s1 then 1#32 else 0#32
  let a5_3 := a5_3a + a4_3
  let w3' := d1 + ra6
  let ra_3a : BitVec 32 := if w3'.ult ra6 then 1#32 else 0#32
  have hw3Eq : w3' = w3 ∧ (ra_3a + a5_3) + w8V = ra7 := by
    unfold mr4L7 at hmr3; exact ⟨congrArg Prod.fst hmr3, congrArg Prod.snd hmr3⟩
  have hnotNeg := bv32_xor_neg1
  let LE2 : LeakTrace 32 :=
    [ .fetch 0x440#32 4, .fetch 0x444#32 4, .fetch 0x448#32 4, .fetch 0x44c#32 4,
      .fetch 0x450#32 4, .fetch 0x454#32 2, .fetch 0x456#32 2, .fetch 0x458#32 4,
      .fetch 0x45c#32 4 ]
  obtain ⟨cE2, shE2, ksE2, hEE2, hrelE2, hPE2, hdomE2, hoffE2, hfifE2⟩ :=
    step_pure_block (ks₀ := ksE1) (L := LE2)
      (pcs := [0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32, 0x456#32,
        0x458#32, 0x45c#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x460 ∧ ks.data.dmem = ksC.data.dmem ∧
        ks.data.regs.get .x27 = w3 ∧ ks.data.regs.get .ra = ra_3a ∧
        ks.data.regs.get .a5 = a5_3 ∧ ks.data.regs.get .a3 = ~~~s1 ∧
        ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
          ks.data.regs.get r = ksC.data.regs.get r)
      hrelE1 (by rw [show ksE1.data.dmem = ksC.data.dmem from hdmD]; exact hlocalC) (by rfl) hcb10
      (by
        rw [hpcE1]; exact hcb7) (by
        rw [hksE1_eq]
        unfold mr4W3MidInsns
        have hDs0 : ksD.data.regs.get .s0 = s0 :=
          (hothD .s0 (by decide) (by decide) (by decide) (by decide)).trans hs0
        have hDs1 : ksD.data.regs.get .s1 = s1 :=
          (hothD .s1 (by decide) (by decide) (by decide) (by decide)).trans hs1
        refine sl_sub (v := d0) (by
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hDs0])
          fun r1 hr1 => ?_
        refine sl_sltu (v := if s7.ult s0 then 1#32 else 0#32) (by
          rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hDs0])
          fun r2 hr2 => ?_
        refine sl_xori (v := a5_3a) (by
          rw [hr2, RegFile.get_set_same _ (by decide)]; rfl) fun r3 hr3 => ?_
        refine sl_add (v := d1) (by
          rw [hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hDs1]) fun r4 hr4 => ?_
        refine sl_sltu (v := a4_3) (by
          rw [hr4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hDs1])
          fun r5 hr5 => ?_
        refine sl_add (v := a5_3) (by
          rw [hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide)])
          fun r6 hr6 => ?_
        refine sl_add (v := w3') (by
          rw [hr6, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hra_D])
          fun r7 hr7 => ?_
        refine sl_sltu (v := ra_3a) (by
          rw [hr7, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hra_D]) fun r8 hr8 => ?_
        refine sl_xori (v := ~~~s1) (by
          rw [hr8, RegFile.get_set_of_ne _ (by decide), hr7, RegFile.get_set_of_ne _ (by decide),
            hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hDs1, hnotNeg]) fun r9 hr9 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
            hr7, RegFile.get_set_same _ (by decide), hw3Eq.1]
        · rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_same _ (by decide)]
        · rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
            hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide)]
        · rw [hr9, RegFile.get_set_same _ (by decide)]
        · intro r h1 h2 h3 h4 h5
          rw [hr9, RegFile.get_set_of_ne _ h1.symm, hr8, RegFile.get_set_of_ne _ h4.symm,
            hr7, RegFile.get_set_of_ne _ h5.symm, hr6, RegFile.get_set_of_ne _ h3.symm,
            hr5, RegFile.get_set_of_ne _ h2.symm, hr4, RegFile.get_set_of_ne _ h5.symm,
            hr3, RegFile.get_set_of_ne _ h3.symm, hr2, RegFile.get_set_of_ne _ h3.symm,
            hr1, RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h1.symm,
            hothD r h1 h2 h3 h4])
  rcases hPE2 with ⟨hpcE2, hdmE2, hx27_E2, hra_E2, ha5_E2, ha3_E2, hothE2⟩
  have hcE2pc : cE2.pc = BitVec.ofNat 32 (2 * (0x460 / 2)) := core_pc_of_pcAt hrelE2 hpcE2
  have hshE2_e : (shE2.fifos.get fid).entries = [w0, w1, w2] := by
    rw [hfifE2]; dsimp only [shE1]; rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ s7 _ hfifD'
  have hshE2_w : (shE2.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth; rw [hshE2_e]; simp
  have ⟨hEE3, hrelE3⟩ := step_pushFifo hrelE2 hcE2pc (by decide) hcb8 (by decide) hshE2_w
  let shE3 :=
    { shE2 with
      fifos := shE2.fifos.set fid ((shE2.fifos.get fid).push (ksE2.data.regs.get .x27)) }
  let ksE3 : MachineState 32 :=
    { ksE2 with pc := Int64.ofBitVec ((cE2.pc + 2#32).zeroExtend 64) }
  have hpcE3 : ksE3.pc = pcAt 0#32 0x462 := by
    dsimp only [ksE3, pcAt]; rw [core_pc_of_pcAt hrelE2 hpcE2]; rfl
  have hksE3_eq : ksE3 = ⟨⟨ksE2.data.regs, ksC.data.dmem, ksE2.data.csrs⟩,
      pcAt 0#32 0x462⟩ := by
    have hd : ksE3.data = ⟨ksE2.data.regs, ksC.data.dmem, ksE2.data.csrs⟩ := by
      change ksE2.data = _; rw [← hdmE2]
    show Kraken.MachineState.mk ksE3.data ksE3.pc = _; rw [hd, hpcE3]
  obtain ⟨cE, shE, ksE, hEE4, hrelE, hPE, hdomE, hoffE, hfifE⟩ :=
    step_pure_block (ks₀ := ksE3) (L := [.fetch 0x462#32 2, .fetch 0x464#32 2])
      (pcs := [0x462#32, 0x464#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x466 ∧ ks.data.dmem = ksC.data.dmem ∧
        ks.data.regs.get .ra = ra7 ∧ ks.data.regs.get .a3 = ~~~s1 ∧
        ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
          ks.data.regs.get r = ksC.data.regs.get r)
      hrelE3 (by rw [show ksE3.data.dmem = ksC.data.dmem from hdmE2]; exact hlocalC) (by rfl) hcb11
      (by
        rw [hpcE3]; exact hcb9) (by
        rw [hksE3_eq]
        refine sl_add (v := ra_3a + a5_3) (by rw [hra_E2, ha5_E2]) fun r1 hr1 => ?_
        refine sl_add (v := ra7) (by
          rw [hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hothE2 .a0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0, hw3Eq.2])
          fun r2 hr2 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr2, RegFile.get_set_same _ (by decide)]
        · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            ha3_E2]
        · intro r h1 h2 h3 h4 h5
          rw [hr2, RegFile.get_set_of_ne _ h4.symm, hr1, RegFile.get_set_of_ne _ h4.symm,
            hothE2 r h1 h2 h3 h4 h5])
  rcases hPE with ⟨hpcE, hdmE, hra_E, ha3_E, hothE⟩
  have hED' := coreIoExec_forall_trans (coreIoExec_forall_trans
    (coreIoExec_forall_trans (coreIoExec_one hED1) hED2) (coreIoExec_one hED3)) hED4
  have hEE' := coreIoExec_forall_trans (coreIoExec_forall_trans
    (coreIoExec_forall_trans (coreIoExec_one hEE1) hEE2) (coreIoExec_one hEE3)) hEE4
  have hEmid := coreIoExec_forall_trans hED' hEE'
  have hflt : ∀ {c₁ c₂ sh₁ sh₂ ops pcs},
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops pcs) → sh₂.filter = sh₁.filter := fun h =>
    ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
      (applyBioIoOps_filter _ _)
  have hoffMid : bioOffDmemPreserved cid ksC.data.dmem shC shE := by
    have h0D1 : bioOffDmemPreserved cid ksC.data.dmem shC shD1 := bioOffDmemPreserved_fifo
    have h0D2 := bioOffDmemPreserved_trans (dm₁ := ksD1.data.dmem) (fun _ => Iff.rfl) rfl h0D1
      hoffD2
    have hfD2 : shD2.filter = shC.filter :=
      (hflt hED2).trans (show shD1.filter = shC.filter from rfl)
    have h0D3 : bioOffDmemPreserved cid ksC.data.dmem shC shD3 :=
      bioOffDmemPreserved_trans (dm₁ := ksD2.data.dmem) (by rw [hdmD2]; intro _; exact Iff.rfl)
        hfD2 h0D2 bioOffDmemPreserved_fifo
    have h0D := bioOffDmemPreserved_trans
      (by rw [show ksD3.data.dmem = ksC.data.dmem from hdmD2]; intro _; exact Iff.rfl)
      (show shD3.filter = shC.filter from hfD2) h0D3 hoffD
    have hfD : shD.filter = shC.filter := hflt hED'
    have h0E1 : bioOffDmemPreserved cid ksC.data.dmem shC shE1 :=
      bioOffDmemPreserved_trans (dm₁ := ksD.data.dmem) (by rw [hdmD]; intro _; exact Iff.rfl)
        hfD h0D bioOffDmemPreserved_fifo
    have h0E2 := bioOffDmemPreserved_trans
      (by rw [show ksE1.data.dmem = ksC.data.dmem from hdmD]; intro _; exact Iff.rfl)
      (show shE1.filter = shC.filter from hfD) h0E1 hoffE2
    have hfE2 : shE2.filter = shC.filter := (hflt hEE2).trans hfD
    have h0E3 : bioOffDmemPreserved cid ksC.data.dmem shC shE3 :=
      bioOffDmemPreserved_trans (dm₁ := ksE2.data.dmem) (by rw [hdmE2]; intro _; exact Iff.rfl)
        hfE2 h0E2 bioOffDmemPreserved_fifo
    exact bioOffDmemPreserved_trans
      (by rw [show ksE3.data.dmem = ksC.data.dmem from hdmE2]; intro _; exact Iff.rfl)
      (show shE3.filter = shC.filter from hfE2) h0E3 hoffE
  refine ⟨cE, shE, ksE, ?_, hrelE, hpcE, hdmE, hra_E, ha3_E, hothE, ?_, ?_, hoffMid⟩
  · have hpcM : ((([cC.pc] ++ [0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32]) ++
        [cD2.pc]) ++ [0x43a#32]) ++
        ((([cD.pc] ++ [0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32, 0x456#32,
          0x458#32, 0x45c#32]) ++ [cE2.pc]) ++ [0x462#32, 0x464#32]) =
        [0x420#32, 0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32, 0x438#32,
         0x43a#32, 0x43c#32, 0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32,
         0x456#32, 0x458#32, 0x45c#32, 0x460#32, 0x462#32, 0x464#32] := by
      rw [core_pc_of_pcAt hrelC hpcC, core_pc_of_pcAt hrelD2 hpcD2,
        core_pc_of_pcAt hrelD hpcD, core_pc_of_pcAt hrelE2 hpcE2]; rfl
    have hopsM : ((([BioIoOp.fifoPop fid s6] ++ []) ++ [.fifoPush fid (ksD2.data.regs.get .a3)]) ++
        []) ++
        ((([.fifoPop fid s7] ++ []) ++ [.fifoPush fid (ksE2.data.regs.get .x27)]) ++ []) =
        [.fifoPop fid s6, .fifoPush fid w2, .fifoPop fid s7, .fifoPush fid w3] := by
      rw [ha3_D2, hx27_E2]; rfl
    rwa [hpcM, hopsM] at hEmid
  · rw [hfifE]; dsimp only [shE3]
    rw [Vec4.get_set_same, hx27_E2, bioFifo_push_entries _ w3 hshE2_w, hshE2_e]; rfl
  · intro f hf
    rw [hfifE]; dsimp only [shE3]; rw [Vec4.get_set_of_ne _ hf.symm, hfifE2]
    dsimp only [shE1]; rw [Vec4.get_set_of_ne _ hf.symm, hfifD]
    dsimp only [shD3]; rw [Vec4.get_set_of_ne _ hf.symm, hfifD2]
    dsimp only [shD1]; rw [Vec4.get_set_of_ne _ hf.symm]

/-- Complete 4-limb P-256 Montgomery reduction (`0x03e8..0x04ea`) matching `montRed4Words`
for Core 0 (`cid = 0`, FIFO `x16`) and Core 1 (`cid = 1`, FIFO `x17`). -/
theorem c01_fe_mul_montRed4 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {s0 s1 s2 s3 s4 s5 s6 s7 t0V t1V t2V x26V w8V : BitVec 32}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x3e8)
    (ht0 : ks₀.data.regs.get .t0 = t0V) (ht1 : ks₀.data.regs.get .t1 = t1V)
    (ht2 : ks₀.data.regs.get .t2 = t2V) (hx26 : ks₀.data.regs.get .x26 = x26V)
    (ha0 : ks₀.data.regs.get .a0 = w8V)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = [s0, s1, s2, s3, s4, s5, s6, s7]) :
    let (ws, w8') := montRed4Words s0 s1 s2 s3 s4 s5 s6 s7 t0V t1V t2V x26V w8V
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulMontRed4Pcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (feMulMontRed4IoOps (c01PrivFifo cid) s0 s1 s2 s3 s4 s5 s6 s7 ws)
          feMulMontRed4Pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 0x4ea ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .ra - ks'.data.regs.get .a5 = w8' ∧
      ks'.data.regs.get .a2 = ks₀.data.regs.get .a2 ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = ws ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  obtain ⟨hca0, hca1, hca2, hca3, hca4, hca5, hca6, hca7, hca8, hca9, hca10, hca11,
      hca12, hca13, hca14, hca15, hca16, hca17⟩ := c01_mr4_checks_a hcid
  let q3 := s0 + s3
  let ra3 : BitVec 32 := if q3.ult s0 then 1#32 else 0#32
  rcases hmr0 : mr4Add2 s1 s4 ra3 with ⟨w0, ra4⟩
  rcases hmr1 : mr4Add2 s2 s5 ra4 with ⟨w1, ra5⟩
  rcases hmr2 : mr4Add3 q3 s6 s0 ra5 with ⟨w2, ra6⟩
  rcases hmr3 : mr4L7 s7 s0 s1 ra6 w8V with ⟨w3, ra7⟩
  rcases hmr4 : mr4Not4 t0V ra7 s1 s2 s0 with ⟨w4, ra8⟩
  rcases hmr5 : mr4Not4 t1V ra8 s2 q3 s1 with ⟨w5, ra9⟩
  rcases hmr6 : mr4Not3 t2V ra9 q3 s2 with ⟨w6, ra10⟩
  rcases hmr7 : mr4L11 x26V ra10 q3 with ⟨w7, r11, b11⟩
  have hmrEq : montRed4Words s0 s1 s2 s3 s4 s5 s6 s7 t0V t1V t2V x26V w8V =
      ([w0, w1, w2, w3, w4, w5, w6, w7], r11 - b11) := by
    unfold montRed4Words
    dsimp only
    rw [hmr0]
    dsimp only
    rw [hmr1]
    dsimp only
    rw [hmr2]
    dsimp only
    rw [hmr3]
    dsimp only
    rw [hmr4]
    dsimp only
    rw [hmr5]
    dsimp only
    rw [hmr6]
    dsimp only
    rw [hmr7]
  rw [hmrEq]
  dsimp only [feMulMontRed4IoOps, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ht0 ht1 ht2 hx26 ha0 hlocal₀
  subst hpc₀
  -- Step 1..4: pop q0=s0, q1=s1, q2=s2, q3=s0+s3 (`0x3e8..0x3f4`)
  have hc0pc : c₀.pc = BitVec.ofNat 32 (2 * (0x3e8 / 2)) := core_pc_of_pcAt hrel₀ rfl
  have ⟨hEq0, hrelq0⟩ := step_popFifo_add hrel₀ hc0pc (by decide) hca0
    (by decide) (by decide) (by decide) hfif
  let cq0 := setScratchRegPc c₀ (c₀.pc + 2#32) .s0 (rf0.get .x0 + s0)
  let shq0 := { sh₀ with fifos := sh₀.fifos.set fid (sh₀.fifos.get fid).pop.2 }
  let ksq0 : MachineState 32 :=
    { data := { regs := rf0.set .s0 (rf0.get .x0 + s0), dmem := dm0, csrs := csrs0 }
      pc := Int64.ofBitVec ((c₀.pc + 2#32).zeroExtend 64) }
  have hcq0pc : cq0.pc = BitVec.ofNat 32 (2 * (0x3ea / 2)) :=
    core_pc_of_pcAt hrelq0 (by dsimp only [ksq0, pcAt]; rw [core_pc_of_pcAt hrel₀ rfl]; rfl)
  have hshq0e : (shq0.fifos.get fid).entries = [s1, s2, s3, s4, s5, s6, s7] := by
    dsimp only [shq0]; rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ s0 _ hfif
  have ⟨hEq1, hrelq1⟩ := step_popFifo_add (c := cq0) (sh := shq0) (ks := ksq0) hrelq0 hcq0pc
    (by decide) hca1 (by decide) (by decide) (by decide) hshq0e
  let cq1 := setScratchRegPc cq0 (cq0.pc + 2#32) .s1 (ksq0.data.regs.get .x0 + s1)
  let shq1 := { shq0 with fifos := shq0.fifos.set fid (shq0.fifos.get fid).pop.2 }
  let ksq1 : MachineState 32 :=
    { data := { ksq0.data with regs := ksq0.data.regs.set .s1 (ksq0.data.regs.get .x0 + s1) }
      pc := Int64.ofBitVec ((cq0.pc + 2#32).zeroExtend 64) }
  have hcq1pc : cq1.pc = BitVec.ofNat 32 (2 * (0x3ec / 2)) :=
    core_pc_of_pcAt hrelq1 (by dsimp only [ksq1, pcAt]; rw [hcq0pc]; rfl)
  have hshq1e : (shq1.fifos.get fid).entries = [s2, s3, s4, s5, s6, s7] := by
    dsimp only [shq1]; rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ s1 _ hshq0e
  have ⟨hEq2, hrelq2⟩ := step_popFifo_addi (c := cq1) (sh := shq1) (ks := ksq1) hrelq1 hcq1pc
    (by decide) hca2 (by decide) (by decide) hshq1e
  let cq2 := setScratchRegPc cq1 (cq1.pc + 4#32) .gp s2
  let shq2 := { shq1 with fifos := shq1.fifos.set fid (shq1.fifos.get fid).pop.2 }
  let ksq2 : MachineState 32 :=
    { data := { ksq1.data with regs := ksq1.data.regs.set .gp s2 }
      pc := Int64.ofBitVec ((cq1.pc + 4#32).zeroExtend 64) }
  have hcq2pc : cq2.pc = BitVec.ofNat 32 (2 * (0x3f0 / 2)) :=
    core_pc_of_pcAt hrelq2 (by dsimp only [ksq2, pcAt]; rw [hcq1pc]; rfl)
  have hshq2e : (shq2.fifos.get fid).entries = [s3, s4, s5, s6, s7] := by
    dsimp only [shq2]; rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ s2 _ hshq1e
  have ⟨hEq3, hrelq3⟩ := step_popFifo_add (c := cq2) (sh := shq2) (ks := ksq2) hrelq2 hcq2pc
    (by decide) hca3 (by decide) (by decide) (by decide) hshq2e
  let cq3 := setScratchRegPc cq2 (cq2.pc + 4#32) .tp (ksq2.data.regs.get .s0 + s3)
  let shq3 := { shq2 with fifos := shq2.fifos.set fid (shq2.fifos.get fid).pop.2 }
  let ksq3 : MachineState 32 :=
    { data := { ksq2.data with regs := ksq2.data.regs.set .tp (ksq2.data.regs.get .s0 + s3) }
      pc := Int64.ofBitVec ((cq2.pc + 4#32).zeroExtend 64) }
  have hq0v : rf0.get .x0 + s0 = s0 := by rw [RegFile.get_x0, BitVec.zero_add]
  have hq1v : ksq0.data.regs.get .x0 + s1 = s1 := by
    dsimp only [ksq0]; rw [RegFile.get_x0, BitVec.zero_add]
  have hq3v : ksq2.data.regs.get .s0 + s3 = q3 := by
    dsimp only [ksq2, ksq1, ksq0]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), hq0v]
  have hpcq3 : ksq3.pc = pcAt 0#32 0x3f4 := by dsimp only [ksq3, pcAt]; rw [hcq2pc]; rfl
  have hksq3_eq : ksq3 = ⟨⟨ksq3.data.regs, dm0, csrs0⟩, pcAt 0#32 0x3f4⟩ := by
    show Kraken.MachineState.mk ksq3.data ksq3.pc = _; rw [hpcq3]
  have hrfq3_s0 : ksq3.data.regs.get .s0 = s0 := by
    dsimp only [ksq3, ksq2, ksq1, ksq0]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hq0v]
  have hrfq3_s1 : ksq3.data.regs.get .s1 = s1 := by
    dsimp only [ksq3, ksq2, ksq1, ksq0]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), hq1v]
  have hrfq3_gp : ksq3.data.regs.get .gp = s2 := by
    dsimp only [ksq3, ksq2, ksq1, ksq0]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have hrfq3_tp : ksq3.data.regs.get .tp = q3 := by
    dsimp only [ksq3]; rw [RegFile.get_set_same _ (by decide), hq3v]
  have hrfq3_o : ∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .tp →
      ksq3.data.regs.get r = rf0.get r := by
    intro r h0 h1 h2 h3
    dsimp only [ksq3, ksq2, ksq1, ksq0]
    rw [RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h2.symm,
      RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h0.symm]
  -- Step 5: `0x3f4`: `SLTU ra tp s0`
  obtain ⟨cA, shA, ksA, hEA, hrelA, hPA, hdomA, hoffA, hfifA⟩ :=
    step_pure_block (ks₀ := ksq3) (L := [.fetch 0x3f4#32 4]) (pcs := [0x3f4#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x3f8 ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .ra = ra3 ∧
        ∀ r : Reg, r ≠ .ra → ks.data.regs.get r = ksq3.data.regs.get r)
      hrelq3 hlocal₀ (by rfl) hca5 (by rw [hpcq3]; exact hca4) (by
        rw [hksq3_eq]
        refine sl_sltu (v := ra3) (by rw [hrfq3_tp, hrfq3_s0]) fun r1 hr1 => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩
        · rw [hr1, RegFile.get_set_same _ (by decide)]
        · intro r hr; rw [hr1, RegFile.get_set_of_ne _ hr.symm])
  rcases hPA with ⟨hpcA, hdmA, hra_A, hothA⟩
  have hshA_e : (shA.fifos.get fid).entries = [s4, s5, s6, s7] := by
    rw [hfifA]; dsimp only [shq3]; rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ s3 _ hshq2e
  -- Step 6: W0 (`0x3f8..0x40c`)
  have hstW0 := c01_mr4Add2 (off0 := 0x3f8) (xReg := .s1) hrelA (hdmA ▸ hlocal₀) hpcA
    (by decide) (Or.inl rfl) hca6 hca7 hca8 hca9 hca10 hca11
    ((hothA .s1 (by decide)).trans hrfq3_s1) hra_A hshA_e (by simp)
  rw [hmr0] at hstW0
  obtain ⟨cB, shB, ksB, hEB, hrelB, hpcB, hdmB, hra_B, hothB, hfifB, hfothB, hoffB⟩ := hstW0
  -- Step 7: W1 (`0x40c..0x420`)
  have hstW1 := c01_mr4Add2 (off0 := 0x40c) (xReg := .gp) hrelB (hdmB ▸ hdmA ▸ hlocal₀) hpcB
    (by decide) (Or.inr rfl) hca12 hca13 hca14 hca15 hca16 hca17
    ((hothB .gp (by decide) (by decide) (by decide)).trans ((hothA .gp (by decide)).trans hrfq3_gp))
    hra_B (by simpa using hfifB) (by simp)
  rw [hmr1] at hstW1
  obtain ⟨cC, shC, ksC, hEC, hrelC, hpcC, hdmC, hra_C, hothC, hfifC, hfothC, hoffC⟩ := hstW1
  have hC_o : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .ra → ksC.data.regs.get r = ksq3.data.regs.get r :=
    fun r h1 h2 h3 => (hothC r h1 h2 h3).trans ((hothB r h1 h2 h3).trans (hothA r h3))
  -- Steps 8..9: W2 & W3 (`0x420..0x466`) via `c01_fe_mul_montRed4_mid`
  obtain ⟨cE, shE, ksE, hEmid, hrelE, hpcE, hdmE, hra_E, ha3_E, hothE, hfifE', hfothE, hoffMid⟩ :=
    c01_fe_mul_montRed4_mid hcid hrelC (hdmC ▸ hdmB ▸ hdmA ▸ hlocal₀) hpcC
      ((hC_o .s0 (by decide) (by decide) (by decide)).trans hrfq3_s0)
      ((hC_o .s1 (by decide) (by decide) (by decide)).trans hrfq3_s1)
      ((hC_o .tp (by decide) (by decide) (by decide)).trans hrfq3_tp)
      ((hC_o .a0 (by decide) (by decide) (by decide)).trans
        ((hrfq3_o .a0 (by decide) (by decide) (by decide) (by decide)).trans ha0))
      hra_C (by simpa using hfifC) hmr2 hmr3
  have hE_o : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
      ksE.data.regs.get r = ksq3.data.regs.get r := fun r h1 h2 h3 h4 h5 =>
    (hothE r h1 h2 h3 h4 h5).trans (hC_o r h1 h2 h4)
  -- Steps 10..13: W4, W5, W6, W7 (`0x466..0x4ea`) via `c01_fe_mul_montRed4_hi`
  obtain ⟨cJ, shJ, ksJ, hEhi, hrelJ, hpcJ, hdmJ, hw8J, ha2J, hspJ, hfifJ, hfothJ, hoffHi⟩ :=
    c01_fe_mul_montRed4_hi hcid hrelE (hdmE ▸ hdmC ▸ hdmB ▸ hdmA ▸ hlocal₀) hpcE
      ((hE_o .s0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrfq3_s0)
      ((hE_o .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrfq3_s1)
      ((hE_o .gp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrfq3_gp)
      ((hE_o .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrfq3_tp)
      ((hE_o .t0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hrfq3_o .t0 (by decide) (by decide) (by decide) (by decide)).trans ht0))
      ((hE_o .t1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hrfq3_o .t1 (by decide) (by decide) (by decide) (by decide)).trans ht1))
      ((hE_o .t2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hrfq3_o .t2 (by decide) (by decide) (by decide) (by decide)).trans ht2))
      ((hE_o .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hrfq3_o .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26))
      hra_E ha3_E hfifE' hmr4 hmr5 hmr6 hmr7
  -- Combine Steps 1..7 + Steps 8..9 + Steps 10..13
  have hEq03 := coreIoExec_forall_trans (coreIoExec_forall_trans
    (coreIoExec_forall_trans (coreIoExec_one hEq0) (coreIoExec_one hEq1))
    (coreIoExec_one hEq2)) (coreIoExec_one hEq3)
  have hEA' := coreIoExec_forall_trans hEq03 hEA
  have hEC' := coreIoExec_forall_trans (coreIoExec_forall_trans hEA' hEB) hEC
  have hElo := coreIoExec_forall_trans hEC' hEmid
  have hEall := coreIoExec_forall_trans hElo hEhi
  have hpcAll : (((((([c₀.pc] ++ [cq0.pc]) ++ [cq1.pc]) ++ [cq2.pc]) ++ [0x3f4#32]) ++
      mr4Add2Pcs 0x3f8) ++ mr4Add2Pcs 0x40c) ++
      [0x420#32, 0x424#32, 0x428#32, 0x42c#32, 0x430#32, 0x432#32, 0x434#32, 0x438#32,
       0x43a#32, 0x43c#32, 0x440#32, 0x444#32, 0x448#32, 0x44c#32, 0x450#32, 0x454#32, 0x456#32,
       0x458#32, 0x45c#32, 0x460#32, 0x462#32, 0x464#32] ++
      (mr4Not4Pcs 0x466 2 ++ mr4Not4Pcs 0x48c 4 ++
        [0x4b4#32, 0x4b8#32, 0x4bc#32, 0x4c0#32, 0x4c4#32, 0x4c6#32, 0x4c8#32, 0x4cc#32,
         0x4ce#32, 0x4d0#32, 0x4d4#32, 0x4d8#32, 0x4dc#32, 0x4e0#32, 0x4e4#32, 0x4e6#32,
         0x4e8#32]) =
      feMulMontRed4Pcs := by
    rw [core_pc_of_pcAt hrel₀ rfl, hcq0pc, hcq1pc, hcq2pc]; rfl
  have hopsAll : (((((([BioIoOp.fifoPop fid s0] ++ [.fifoPop fid s1]) ++ [.fifoPop fid s2]) ++
      [.fifoPop fid s3]) ++ []) ++ [.fifoPop fid s4, .fifoPush fid w0]) ++
      [.fifoPop fid s5, .fifoPush fid w1]) ++
      [.fifoPop fid s6, .fifoPush fid w2, .fifoPop fid s7, .fifoPush fid w3] ++
      [.fifoPush fid w4, .fifoPush fid w5, .fifoPush fid w6, .fifoPush fid w7] =
      [.fifoPop fid s0, .fifoPop fid s1, .fifoPop fid s2, .fifoPop fid s3,
       .fifoPop fid s4, .fifoPush fid w0, .fifoPop fid s5, .fifoPush fid w1,
       .fifoPop fid s6, .fifoPush fid w2, .fifoPop fid s7, .fifoPush fid w3,
       .fifoPush fid w4, .fifoPush fid w5, .fifoPush fid w6, .fifoPush fid w7] := rfl
  rw [hpcAll, hopsAll] at hEall
  have hflt : ∀ {c₁ c₂ sh₁ sh₂ ops pcs},
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops pcs) → sh₂.filter = sh₁.filter := fun h =>
    ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
      (applyBioIoOps_filter _ _)
  have hoffAll : bioOffDmemPreserved cid dm0 sh₀ shJ := by
    have h0q : bioOffDmemPreserved cid dm0 sh₀ shq3 :=
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have h0A := bioOffDmemPreserved_trans (dm₁ := dm0) (fun _ => Iff.rfl) rfl h0q hoffA
    have h0B := bioOffDmemPreserved_trans (by
      rw [hdmA]; intro _; exact Iff.rfl) (hflt hEA') h0A hoffB
    have h0C := bioOffDmemPreserved_trans (by rw [hdmB, hdmA]; intro _; exact Iff.rfl)
      ((hflt hEB).trans (hflt hEA')) h0B hoffC
    have h0E := bioOffDmemPreserved_trans (by rw [hdmC, hdmB, hdmA]; intro _; exact Iff.rfl)
      (hflt hEC') h0C hoffMid
    exact bioOffDmemPreserved_trans (by rw [hdmE, hdmC, hdmB, hdmA]; intro _; exact Iff.rfl)
      (hflt hElo) h0E hoffHi
  refine ⟨cJ, shJ, ksJ, hEall, hrelJ, hpcJ,
    hdmJ.trans (hdmE.trans (hdmC.trans (hdmB.trans hdmA))), hw8J,
    ha2J.trans ((hE_o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hrfq3_o .a2 (by decide) (by decide) (by decide) (by decide))),
    hspJ.trans ((hE_o .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hrfq3_o .sp (by decide) (by decide) (by decide) (by decide))),
    hfifJ, ?_, hoffAll⟩
  intro f hf
  rw [hfothJ f hf, hfothE f hf, hfothC f hf, hfothB f hf, hfifA]
  dsimp only [shq3, shq2, shq1, shq0]
  rw [Vec4.get_set_of_ne _ hf.symm, Vec4.get_set_of_ne _ hf.symm,
    Vec4.get_set_of_ne _ hf.symm, Vec4.get_set_of_ne _ hf.symm]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
