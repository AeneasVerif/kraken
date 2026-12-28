/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01CombStep0
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 Full Phase 1 `COMB_RUN_4C` Macro (`Ecdsa4Bio.Core01CombRun`)

Verifies the 7-iteration `.Lc4_loop` (`j = 6..0`) and composes it with `comb_step0_exec`
(`Core01CombStep0`) into `c01_comb_run_4c_io` for both `p256_4core_c0` and `p256_4core_c1`.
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

/-- One iteration of `.Lc4_loop` at index `j`: `bc_dbl` → `madd(j+8)` → `madd(j)`. -/
def comb4cLoopIterSlots (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (j : Nat) (s : Fin 8 → List (BitVec 32)) : Fin 8 → List (BitVec 32) :=
  let s1 := evalBcSlots bcDblOps s
  let s2 := combMaddStepSlots tblLo tblHi w0 w1 (j + 8) s1
  combMaddStepSlots tblLo tblHi w0 w1 j s2

/-- Recursive `.Lc4_loop` evaluation for `n` iterations counting down from `n - 1` to `0`. -/
def comb4cLoopSlots (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) : Nat → (Fin 8 → List (BitVec 32)) → (Fin 8 → List (BitVec 32))
  | 0, s => s
  | n + 1, s => comb4cLoopSlots tblLo tblHi w0 w1 n (comb4cLoopIterSlots tblLo tblHi w0 w1 n s)

/-- Full Phase 1 `COMB_RUN_4C` 8-slot result (Step 0 + 7 loop iterations `j = 6..0`). -/
def comb4cRunSlots (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s0 : Fin 8 → List (BitVec 32)) : Fin 8 → List (BitVec 32) :=
  comb4cLoopSlots tblLo tblHi w0 w1 7 (comb4cStep0Slots tblLo tblHi w0 w1 s0)

/-- Private-FIFO I/O trace of one `.Lc4_loop` iteration at index `j`. -/
def comb4cLoopIterIoOps (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (j : Nat) (s : Fin 8 → List (BitVec 32)) : List BioIoOp :=
  let s1 := evalBcSlots bcDblOps s
  let s2 := combMaddStepSlots tblLo tblHi w0 w1 (j + 8) s1
  runBcIoOps fid bcDblOps s ++
  (combMaddStepIoOps fid tblLo tblHi w0 w1 (j + 8) s1 ++
   combMaddStepIoOps fid tblLo tblHi w0 w1 j s2)

/-- Private-FIFO I/O trace of `.Lc4_loop` for `n` iterations (`j = n - 1 .. 0`). -/
def comb4cLoopIoOps (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) : Nat → (Fin 8 → List (BitVec 32)) → List BioIoOp
  | 0, _ => []
  | n + 1, s =>
    comb4cLoopIterIoOps fid tblLo tblHi w0 w1 n s ++
    comb4cLoopIoOps fid tblLo tblHi w0 w1 n (comb4cLoopIterSlots tblLo tblHi w0 w1 n s)

/-- Full private-FIFO I/O trace of `COMB_RUN_4C`. -/
def comb4cRunIoOps (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s0 : Fin 8 → List (BitVec 32)) : List BioIoOp :=
  comb4cStep0IoOps fid tblLo tblHi w0 w1 s0 ++
  comb4cLoopIoOps fid tblLo tblHi w0 w1 7 (comb4cStep0Slots tblLo tblHi w0 w1 s0)

noncomputable def combIterDblPcs (cid : CoreId) : List (BitVec 32) :=
  ([0x38, 0x3c]).map (fun d => BitVec.ofNat 32 (combRunBase cid + d)) ++ runBcPcs cid bcDblOps

noncomputable def combIterM1Pcs (cid : CoreId) : List (BitVec 32) :=
  ([0x3e, 0x42, 0x46, 0x4a, 0x4c]).map (fun d => BitVec.ofNat 32 (combRunBase cid + d)) ++
  combMaddStepPcs cid

noncomputable def combIterM2Pcs (cid : CoreId) : List (BitVec 32) :=
  ([0x4e, 0x52, 0x56, 0x5a]).map (fun d => BitVec.ofNat 32 (combRunBase cid + d)) ++
  (combMaddStepPcs cid ++
   ([0x5c, 0x60, 0x62, 0x66]).map (fun d => BitVec.ofNat 32 (combRunBase cid + d)))

/-- Exact secret-independent PC trace of one `.Lc4_loop` iteration. -/
noncomputable def comb4cLoopIterPcs (cid : CoreId) : List (BitVec 32) :=
  combIterDblPcs cid ++ (combIterM1Pcs cid ++ combIterM2Pcs cid)

/-- Exact secret-independent PC trace of the full `COMB_RUN_4C` macro (`0x00..0x6a`). -/
noncomputable def comb4cRunPcs (cid : CoreId) : List (BitVec 32) :=
  comb4cStep0Pcs cid ++ (List.replicate 7 (comb4cLoopIterPcs cid)).flatten

private theorem comb_iter_dbl {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 jVal st0 st1 st2 st3 st4 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid + 0x38))
    (hsWf : Slots8Wf s) (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jVal s tblLo tblHi R ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combIterDblPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (runBcIoOps (c01PrivFifo cid) bcDblOps s) (combIterDblPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x3e) ∧
      CombRunMem cid sp st0' st1' st2' (BitVec.ofNat 32 (combRunBase cid + 0x3e)) st4' w0 w1 jVal
        (evalBcSlots bcDblOps s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combRunBase cid
  let w0A := sp + BitVec.ofNat 32 (combW0Off cid)
  let w1A := sp + BitVec.ofNat 32 (combW0Off cid + 4)
  let jA := sp + BitVec.ofNat 32 (combJOff cid)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcDbl, hfdDbl, _⟩ := c01_combRun_checks hcid
  let L1 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x38)) 4, .fetch (BitVec.ofNat 32 (b + 0x3c)) 2, .jump]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := L1) (pcs := ([0x38, 0x3c]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt 0#32 (runBcBase cid) ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = (bcDblImm cid).toBitVec.setWidth 32 ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x3e))
      hrel₀ hlocal₀ (by
        simp [L1, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ hsp; dsimp only at hpc₀ hsp; subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x3c) ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = (bcDblImm cid).toBitVec.setWidth 32 ∧
              st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x38)) 4])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 (b + 0x38)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcDbl (by
            refine sl_addi (v := (bcDblImm cid).toBitVec.setWidth 32)
              (by rw [RegFile.get_x0, BitVec.zero_add]) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp],
              by simp [b, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp hdm ha0 hsp' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := runBcBase cid) hfdDbl
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [L1, b, BitVec.zero_add]⟩)
  rcases hP1 with ⟨hpc1, hdm1, ha01, hsp1, hra1⟩
  have hDblAddr : (bcDblImm cid).toBitVec.setWidth 32 + 0x1000#32 = bcDblAddr cid := by
    rcases hcid with rfl | rfl <;> decide +kernel
  have hmem1F : ks1.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec st4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆
      HalfsAt ((bcDblImm cid).toBitVec.setWidth 32 + 0x1000#32) (bcDblOps ++ [0xFFFF#16]) ⋆
      ((Eq ((UInt32.ofBitVec w0).At w0A) ⋆ Eq ((UInt32.ofBitVec w1).At w1A) ⋆
        Eq ((UInt32.ofBitVec jVal).At jA)) ⋆
       HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
       CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) := by
    rw [hdm1, hDblAddr]; unfold CombRunMem at hmem; rw [sep_foc_bc1] at hmem
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, st0a, st1a, st2a, st4a, hE2, hrel2, hpc2, hmem2, hsp2, _,
      hfif2, hfoth2, hdom2, hoff2⟩ :=
    c01_run_bc_io hcid hrel1 hloc1 hpc1 hsWf bcOps_all_valid.1 ha01 hsp1 hra1 hslotNe0
      (by rw [hDblAddr]; rcases hcid with rfl | rfl <;> decide) halSp
      (by rcases hcid with rfl | rfl <;> decide) hmem1F (by rw [hfif1]; exact hfifEmpty)
  have hmem2C : CombRunMem cid sp st0a st1a st2a (BitVec.ofNat 32 (b + 0x3e)) st4a w0 w1
      jVal (evalBcSlots bcDblOps s) tblLo tblHi R ks2.data.dmem := by
    unfold CombRunMem; rw [sep_foc_bc1]; rw [hDblAddr] at hmem2
    simpa only [Std.ExtHashMap.sep_assoc] using hmem2
  exact ⟨c2, sh2, ks2, st0a, st1a, st2a, st4a, coreIoExec_forall_nil_left hE1 hE2, hrel2,
    by rw [hpc2]; unfold pcAt; rw [BitVec.zero_add], hmem2C, hsp2, hfif2,
    fun f hf => by rw [hfoth2 f hf, hfif1], fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

private theorem comb_iter_madd1 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 st0 st1 st2 st3 st4 : BitVec 32} {j : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid + 0x3e)) (hjLt : j < 7)
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 (BitVec.ofNat 32 j) s tblLo tblHi R
      ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combIterM1Pcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (combMaddStepIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 (j + 8) s)
          (combIterM1Pcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x4e) ∧
      CombRunMem cid sp st0' st1' st2' (BitVec.ofNat 32 (combRunBase cid + 0x4e))
        (BitVec.ofNat 32 (j + 8)) w0 w1 (BitVec.ofNat 32 j)
        (combMaddStepSlots tblLo tblHi w0 w1 (j + 8) s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combRunBase cid
  let w0A := sp + BitVec.ofNat 32 (combW0Off cid)
  let w1A := sp + BitVec.ofNat 32 (combW0Off cid + 4)
  let jA := sp + BitVec.ofNat 32 (combJOff cid)
  have halW0 : isAligned .W32 w0A = true :=
    isAligned_w32_add halSp (combW0Off cid) (by rcases hcid with rfl | rfl <;> decide)
  have halW1 : isAligned .W32 w1A = true :=
    isAligned_w32_add halSp (combW0Off cid + 4) (by rcases hcid with rfl | rfl <;> decide)
  have halJ : isAligned .W32 jA = true :=
    isAligned_w32_add halSp (combJOff cid) (by rcases hcid with rfl | rfl <;> decide)
  have hw0Imm : (Int64.ofNat (combW0Off cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  have hw1Imm : (Int64.ofNat (combW0Off cid + 4)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid + 4) := by rcases hcid with rfl | rfl <;> decide +kernel
  have hjImm : (Int64.ofNat (combJOff cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combJOff cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcM1, hfdM1, _⟩ := c01_combRun_checks hcid
  let L3 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x3e)) 4, .load w0A .W32,
     .fetch (BitVec.ofNat 32 (b + 0x42)) 4, .load w1A .W32,
     .fetch (BitVec.ofNat 32 (b + 0x46)) 4, .load jA .W32,
     .fetch (BitVec.ofNat 32 (b + 0x4a)) 2, .fetch (BitVec.ofNat 32 (b + 0x4c)) 2, .jump]
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_ev (L := L3) (pcs := ([0x3e, 0x42, 0x46, 0x4a, 0x4c]).map fun d =>
        BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt 0#32 (combMaddBase cid) ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = w0 ∧ ks.data.regs.get .a1 = w1 ∧
        ks.data.regs.get .a2 = BitVec.ofNat 32 (j + 8) ∧ ks.data.regs.get .sp = sp ∧
        ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x4e))
      hrel₀ hlocal₀ (by
        simp [L3, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ hsp hmem; dsimp only at hpc₀ hsp hmem; subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x4c) ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = w0 ∧ st.ms.data.regs.get .a1 = w1 ∧
              st.ms.data.regs.get .a2 = BitVec.ofNat 32 (j + 8) ∧ st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x3e)) 4, .load w0A .W32,
                .fetch (BitVec.ofNat 32 (b + 0x42)) 4, .load w1A .W32,
                .fetch (BitVec.ofNat 32 (b + 0x46)) 4, .load jA .W32,
                .fetch (BitVec.ofNat 32 (b + 0x4a)) 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 (b + 0x3e)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcM1 (by
            unfold CombRunMem at hmem; rw [sep_w01j] at hmem
            refine sl_lw (a := w0A) (v := w0) (R := _)
              (by rw [hsp, hw0Imm]) hmem halW0 fun r1 hr1 => ?_
            refine sl_lw (a := w1A) (v := w1) (R := _)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp, hw1Imm])
              (by rwa [Std.ExtHashMap.sep_comm_l] at hmem) halW1 fun r2 hr2 => ?_
            refine sl_lw (a := jA) (v := BitVec.ofNat 32 j) (R := _)
              (by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp, hjImm])
              (by
                rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At w1A)),
                  Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At w0A))] at hmem
                exact hmem) halJ fun r3 hr3 => ?_
            refine sl_addi (v := BitVec.ofNat 32 (j + 8)) (by
              rw [hr3, RegFile.get_set_same _ (by decide)]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
              rw [h8]; simp) fun r4 hr4 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
                RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
                RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)],
              by rw [hr4, RegFile.get_set_same _ (by decide)],
              by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
                RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
                hr1, RegFile.get_set_of_ne _ (by decide), hsp],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, ha1, ha2, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
        dsimp only at hp hdm ha0 ha1 ha2 hsp' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := combMaddBase cid) hfdM1
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl | rfl <;> decide⟩,
          by simp [L3, b, BitVec.zero_add]⟩)
  rcases hP3 with ⟨hpc3, hdm3, ha03, ha13, ha23, hsp3, hra3⟩
  have hmem3F : ks3.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec st4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆
      ((Eq ((UInt32.ofBitVec w0).At w0A) ⋆ Eq ((UInt32.ofBitVec w1).At w1A) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At jA)) ⋆
       HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
       HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆ R) := by
    rw [hdm3]; unfold CombRunMem at hmem; rw [sep_foc_madd] at hmem
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom3
  obtain ⟨c4, sh4, ks4, st0b, st1b, st2b, hE4, hrel4, hpc4, hmem4, hsp4, _,
      hfif4, hfoth4, hdom4, hoff4⟩ :=
    c01_comb4c_madd_step_io hcid hrel3 hloc3 hpc3 (by omega) hsWf hLoWf hHiWf
      ha03 ha13 ha23 hsp3 hra3 hslotNe0 halSp (by rcases hcid with rfl | rfl <;> decide)
      hmem3F (by rw [hfif3]; exact hfifEmpty)
  have hmem4C : CombRunMem cid sp st0b st1b st2b (BitVec.ofNat 32 (b + 0x4e))
      (BitVec.ofNat 32 (j + 8)) w0 w1 (BitVec.ofNat 32 j)
      (combMaddStepSlots tblLo tblHi w0 w1 (j + 8) s) tblLo tblHi R ks4.data.dmem := by
    unfold CombRunMem; rw [sep_foc_madd]; simpa only [Std.ExtHashMap.sep_assoc] using hmem4
  exact ⟨c4, sh4, ks4, st0b, st1b, st2b, coreIoExec_forall_nil_left hE3 hE4, hrel4,
    by rw [hpc4]; unfold pcAt; rw [BitVec.zero_add], hmem4C, hsp4, hfif4,
    fun f hf => by rw [hfoth4 f hf, hfif3], fun a => (hdom4 a).trans (hdom3 a),
    bioOffDmemPreserved_trans hdom3 (c01_flt hE3) hoff3 hoff4⟩

private theorem comb_iter_madd2_dec {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 st0 st1 st2 st3 st4 : BitVec 32} {j : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid + 0x4e)) (hjLt : j < 7)
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 (BitVec.ofNat 32 j) s tblLo tblHi R
      ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st3' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combIterM2Pcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (combMaddStepIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 j s) (combIterM2Pcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (if j = 0 then combRunBase cid + 0x6a else combRunBase cid + 0x38) ∧
      CombRunMem cid sp st0' st1' st2' st3' st4' w0 w1 (BitVec.ofNat 32 j + (-1#32))
        (combMaddStepSlots tblLo tblHi w0 w1 j s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combRunBase cid
  let w0A := sp + BitVec.ofNat 32 (combW0Off cid)
  let w1A := sp + BitVec.ofNat 32 (combW0Off cid + 4)
  let jA := sp + BitVec.ofNat 32 (combJOff cid)
  have halW0 : isAligned .W32 w0A = true :=
    isAligned_w32_add halSp (combW0Off cid) (by rcases hcid with rfl | rfl <;> decide)
  have halW1 : isAligned .W32 w1A = true :=
    isAligned_w32_add halSp (combW0Off cid + 4) (by rcases hcid with rfl | rfl <;> decide)
  have halJ : isAligned .W32 jA = true :=
    isAligned_w32_add halSp (combJOff cid) (by rcases hcid with rfl | rfl <;> decide)
  have hw0Imm : (Int64.ofNat (combW0Off cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  have hw1Imm : (Int64.ofNat (combW0Off cid + 4)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid + 4) := by rcases hcid with rfl | rfl <;> decide +kernel
  have hjImm : (Int64.ofNat (combJOff cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combJOff cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcM2, hfdM2, hcDec, hfdBge, _⟩ :=
    c01_combRun_checks hcid
  let L5 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x4e)) 4, .load w0A .W32,
     .fetch (BitVec.ofNat 32 (b + 0x52)) 4, .load w1A .W32,
     .fetch (BitVec.ofNat 32 (b + 0x56)) 4, .load jA .W32,
     .fetch (BitVec.ofNat 32 (b + 0x5a)) 2, .jump]
  obtain ⟨c5, sh5, ks5, hE5, hrel5, hP5, hdom5, hoff5, hfif5⟩ :=
    step_pure_ev (L := L5) (pcs := ([0x4e, 0x52, 0x56, 0x5a]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt 0#32 (combMaddBase cid) ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = w0 ∧ ks.data.regs.get .a1 = w1 ∧
        ks.data.regs.get .a2 = BitVec.ofNat 32 j ∧ ks.data.regs.get .sp = sp ∧
        ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x5c))
      hrel₀ hlocal₀ (by
        simp [L5, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ hsp hmem; dsimp only at hpc₀ hsp hmem; subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x5a) ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = w0 ∧ st.ms.data.regs.get .a1 = w1 ∧
              st.ms.data.regs.get .a2 = BitVec.ofNat 32 j ∧ st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x4e)) 4, .load w0A .W32,
                .fetch (BitVec.ofNat 32 (b + 0x52)) 4, .load w1A .W32,
                .fetch (BitVec.ofNat 32 (b + 0x56)) 4, .load jA .W32])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 (b + 0x4e)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcM2 (by
            unfold CombRunMem at hmem; rw [sep_w01j] at hmem
            refine sl_lw (a := w0A) (v := w0) (R := _)
              (by rw [hsp, hw0Imm]) hmem halW0 fun r1 hr1 => ?_
            refine sl_lw (a := w1A) (v := w1) (R := _)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp, hw1Imm])
              (by rwa [Std.ExtHashMap.sep_comm_l] at hmem) halW1 fun r2 hr2 => ?_
            refine sl_lw (a := jA) (v := BitVec.ofNat 32 j) (R := _)
              (by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp, hjImm])
              (by
                rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At w1A)),
                  Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At w0A))] at hmem
                exact hmem) halJ fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), hsp],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, ha1, ha2, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
        dsimp only at hp hdm ha0 ha1 ha2 hsp' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := combMaddBase cid) hfdM2
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl | rfl <;> decide⟩,
          by simp [L5, b, BitVec.zero_add]⟩)
  rcases hP5 with ⟨hpc5, hdm5, ha05, ha15, ha25, hsp5, hra5⟩
  have hmem5F : ks5.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec st4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆
      ((Eq ((UInt32.ofBitVec w0).At w0A) ⋆ Eq ((UInt32.ofBitVec w1).At w1A) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At jA)) ⋆
       HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
       HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆ R) := by
    rw [hdm5]; unfold CombRunMem at hmem; rw [sep_foc_madd] at hmem
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom5
  obtain ⟨c6, sh6, ks6, st0c, st1c, st2c, hE6, hrel6, hpc6, hmem6, hsp6, _,
      hfif6, hfoth6, hdom6, hoff6⟩ :=
    c01_comb4c_madd_step_io hcid hrel5 hloc5 hpc5 (by omega) hsWf hLoWf hHiWf
      ha05 ha15 ha25 hsp5 hra5 hslotNe0 halSp (by rcases hcid with rfl | rfl <;> decide)
      hmem5F (by rw [hfif5]; exact hfifEmpty)
  let s3 := combMaddStepSlots tblLo tblHi w0 w1 j s
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc5 hdom6
  let jNext : BitVec 32 := BitVec.ofNat 32 j + (-1#32)
  let L7 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x5c)) 4, .load jA .W32,
     .fetch (BitVec.ofNat 32 (b + 0x60)) 2,
     .fetch (BitVec.ofNat 32 (b + 0x62)) 4, .store jA .W32,
     .fetch (BitVec.ofNat 32 (b + 0x66)) 4, .branch (decide (j ≠ 0))]
  obtain ⟨c7, sh7, ks7, hE7, hrel7, hP7, hdom7, hoff7, hfif7⟩ :=
    step_pure_ev (L := L7) (pcs := ([0x5c, 0x60, 0x62, 0x66]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt 0#32 (if j = 0 then b + 0x6a else b + 0x38) ∧
        CombRunMem cid sp st0c st1c st2c (BitVec.ofNat 32 (b + 0x5c)) (BitVec.ofNat 32 j)
          w0 w1 jNext s3 tblLo tblHi R ks.data.dmem ∧
        ks.data.regs.get .sp = sp)
      hrel6 hloc6 (by
        simp [L7, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks6 : ks6 with ⟨⟨rf6, dm6, csrs6⟩, pc6⟩
        rw [hks6] at hpc6 hsp6 hmem6; dsimp only at hpc6 hsp6 hmem6
        have hpc6' : pc6 = pcAt 0#32 (b + 0x5c) := by rw [hpc6]; unfold pcAt; rw [BitVec.zero_add]
        rw [hpc6']
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x66) ∧
              CombRunMem cid sp st0c st1c st2c (BitVec.ofNat 32 (b + 0x5c)) (BitVec.ofNat 32 j)
                w0 w1 jNext s3 tblLo tblHi R st.ms.data.dmem ∧
              st.ms.data.regs.get .a3 = jNext ∧ st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x5c)) 4, .load jA .W32,
                .fetch (BitVec.ofNat 32 (b + 0x60)) 2,
                .fetch (BitVec.ofNat 32 (b + 0x62)) 4, .store jA .W32])
            ⟨⟨⟨rf6, dm6, csrs6⟩, pcAt 0#32 (b + 0x5c)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcDec (by
            have h6c : CombRunMem cid sp st0c st1c st2c (BitVec.ofNat 32 (b + 0x5c))
                (BitVec.ofNat 32 j) w0 w1 (BitVec.ofNat 32 j) s3 tblLo tblHi R dm6 := by
              unfold CombRunMem; rw [sep_foc_madd]
              simpa only [Std.ExtHashMap.sep_assoc] using hmem6
            unfold CombRunMem at h6c
            rw [sep_w01j, Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At w1A)),
              Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At w0A))] at h6c
            refine sl_lw (a := jA) (v := BitVec.ofNat 32 j) (R := _)
              (by rw [hsp6, hjImm]) h6c halJ fun r1 hr1 => ?_
            refine sl_addi (v := jNext) (by rw [hr1, RegFile.get_set_same _ (by decide)]; rfl)
              fun r2 hr2 => ?_
            refine sl_sw (a := jA) (val := jNext) (old := BitVec.ofNat 32 j) (R := _)
              (by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp6, hjImm])
              (by rw [hr2, RegFile.get_set_same _ (by decide)]) h6c halJ fun dm7 hdm7 => ?_
            refine ⟨by congr 1, ?_,
              by rw [hr2, RegFile.get_set_same _ (by decide)],
              by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp6],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩
            unfold CombRunMem
            rw [sep_w01j, Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At w1A)),
              Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At w0A))]
            exact hdm7)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha3, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf7, dm7, csrs7⟩, pc7⟩, tr7⟩
        dsimp only at hp hdm ha3 hsp' hl; rw [hp, hl]
        have hSlt : (rf7.get .a3).slt (rf7.get .x0) = decide (j = 0) := by
          rw [ha3, RegFile.get_x0]; dsimp only [jNext]
          have hj7 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
          rcases hj7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
        refine byteStepCT_bge_step (tgtOff := b + 0x38) hfdBge
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) (fun hF => ?_) (fun hT => ?_)
        · have hne : j ≠ 0 := by intro h0; subst h0; rw [hSlt] at hF; cases hF
          refine .done _ ⟨⟨by simp [hne], hdm, hsp'⟩, by simp [L7, b, hne, BitVec.zero_add]⟩
        · have heq : j = 0 := by rw [hSlt, decide_eq_true_eq] at hT; exact hT
          subst heq
          refine .done _ ⟨⟨by congr 1, hdm, hsp'⟩, by simp [L7, b, BitVec.zero_add]⟩)
  rcases hP7 with ⟨hpc7, hmem7, hsp7⟩
  have hEall := coreIoExec_forall_nil_left hE5 (coreIoExec_forall_nil_right hE6 hE7)
  have hd56 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom6 a).trans (hdom5 a)
  have hf56 : sh6.filter = sh₀.filter := (c01_flt hE6).trans (c01_flt hE5)
  exact ⟨c7, sh7, ks7, st0c, st1c, st2c, BitVec.ofNat 32 (b + 0x5c), BitVec.ofNat 32 j, hEall,
    hrel7, hpc7, hmem7, hsp7, by rw [hfif7]; exact hfif6,
    fun f hf => by rw [hfif7, hfoth6 f hf, hfif5], fun a => (hdom7 a).trans (hd56 a),
    bioOffDmemPreserved_trans hd56 hf56
      (bioOffDmemPreserved_trans hdom5 (c01_flt hE5) hoff5 hoff6) hoff7⟩

private theorem comb_loop_iter_exec {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 st0 st1 st2 st3 st4 : BitVec 32} {j : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid + 0x38)) (hjLt : j < 7)
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 (BitVec.ofNat 32 j) s tblLo tblHi R
      ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st3' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (comb4cLoopIterPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (comb4cLoopIterIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 j s) (comb4cLoopIterPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (if j = 0 then combRunBase cid + 0x6a else combRunBase cid + 0x38) ∧
      CombRunMem cid sp st0' st1' st2' st3' st4' w0 w1 (BitVec.ofNat 32 j + (-1#32))
        (comb4cLoopIterSlots tblLo tblHi w0 w1 j s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  obtain ⟨c1, sh1, ks1, st0a, st1a, st2a, st4a, hE1, hrel1, hpc1, hmem1, hsp1,
      hfif1, hfoth1, hdom1, hoff1⟩ :=
    comb_iter_dbl hcid hrel₀ hlocal₀ hpc₀ hsWf hsp hslotNe0 halSp hmem hfifEmpty
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, st0b, st1b, st2b, hE2, hrel2, hpc2, hmem2, hsp2,
      hfif2, hfoth2, hdom2, hoff2⟩ :=
    comb_iter_madd1 hcid hrel1 hloc1 hpc1 hjLt (evalBcSlots_wf hsWf) hLoWf hHiWf hsp1
      hslotNe0 halSp hmem1 hfif1
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 hdom2
  obtain ⟨c3, sh3, ks3, st0c, st1c, st2c, st3c, st4c, hE3, hrel3, hpc3, hmem3, hsp3,
      hfif3, hfoth3, hdom3, hoff3⟩ :=
    comb_iter_madd2_dec hcid hrel2 hloc2 hpc2 hjLt
      (combMaddStepSlots_wf (evalBcSlots_wf hsWf) hLoWf hHiWf) hLoWf hHiWf hsp2
      hslotNe0 halSp hmem2 hfif2
  have hEall := coreIoExec_forall_trans hE1 (coreIoExec_forall_trans hE2 hE3)
  have hd12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom2 a).trans (hdom1 a)
  have hf12 : sh2.filter = sh₀.filter := (c01_flt hE2).trans (c01_flt hE1)
  exact ⟨c3, sh3, ks3, st0c, st1c, st2c, st3c, st4c, hEall, hrel3, hpc3, hmem3, hsp3, hfif3,
    fun f hf => (hfoth3 f hf).trans ((hfoth2 f hf).trans (hfoth1 f hf)),
    fun a => (hdom3 a).trans (hd12 a),
    bioOffDmemPreserved_trans hd12 hf12
      (bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2) hoff3⟩

private theorem flatten_replicate_one {α : Type} (l : List α) :
    l = (List.replicate (0 + 1) l).flatten := by
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]

private theorem flatten_replicate_succ {α : Type} (n : Nat) (l : List α) :
    l ++ (List.replicate n l).flatten = (List.replicate (n + 1) l).flatten := by
  rw [List.replicate_succ, List.flatten_cons]

private theorem coreIoExec_forall_eq_pcs {cid : CoreId}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (hp : pcs₁ = pcs₂)
    (h : ∀ clks : List (BitVec 30), clks.length = pcs₁.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs₁) :
    ∀ clks : List (BitVec 30), clks.length = pcs₂.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs₂ := hp ▸ h

private theorem coreIoExec_forall_eq_ops {cid : CoreId}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)}
    (ho : ops₁ = ops₂)
    (h : ∀ clks : List (BitVec 30), clks.length = pcs.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs) :
    ∀ clks : List (BitVec 30), clks.length = pcs.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₂ pcs := ho ▸ h

private theorem comb4cLoopSlots_one (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s : Fin 8 → List (BitVec 32)) :
    comb4cLoopSlots tblLo tblHi w0 w1 (0 + 1) s = comb4cLoopIterSlots tblLo tblHi w0 w1 0 s := rfl

private theorem comb4cLoopSlots_succ (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (n : Nat) (s : Fin 8 → List (BitVec 32)) :
    comb4cLoopSlots tblLo tblHi w0 w1 (n + 1) s =
      comb4cLoopSlots tblLo tblHi w0 w1 n (comb4cLoopIterSlots tblLo tblHi w0 w1 n s) := rfl

private theorem comb4cLoopIoOps_one (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s : Fin 8 → List (BitVec 32)) :
    comb4cLoopIoOps fid tblLo tblHi w0 w1 (0 + 1) s =
      comb4cLoopIterIoOps fid tblLo tblHi w0 w1 0 s :=
  List.append_nil _

private theorem comb4cLoopIoOps_succ (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (n : Nat) (s : Fin 8 → List (BitVec 32)) :
    comb4cLoopIoOps fid tblLo tblHi w0 w1 (n + 1) s =
      comb4cLoopIterIoOps fid tblLo tblHi w0 w1 n s ++
      comb4cLoopIoOps fid tblLo tblHi w0 w1 n (comb4cLoopIterSlots tblLo tblHi w0 w1 n s) := rfl

private theorem comb_loop_exec {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {sp w0 w1 : BitVec 32}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (n : Nat) (hn : n ≤ 7) (hn0 : 0 < n)
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {sa0 sa1 sa2 sa3 sa4 : BitVec 32} {sCur : Fin 8 → List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (hpc : ks.pc = pcAt 0#32 (combRunBase cid + 0x38))
    (hsW : Slots8Wf sCur) (hspC : ks.data.regs.get .sp = sp)
    (hmemC : CombRunMem cid sp sa0 sa1 sa2 sa3 sa4 w0 w1 (BitVec.ofNat 32 (n -
      1)) sCur tblLo tblHi R
      ks.data.dmem)
    (hfifC : (sh.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (sb0 sb1 sb2 sb3 sb4 : BitVec 32),
      (∀ clks : List (BitVec 30),
        clks.length = (List.replicate n (comb4cLoopIterPcs cid)).flatten.length →
        CoreIoExec cid c sh clks c' sh'
          (comb4cLoopIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 n sCur)
          (List.replicate n (comb4cLoopIterPcs cid)).flatten) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x6a) ∧
      CombRunMem cid sp sb0 sb1 sb2 sb3 sb4 w0 w1 (-1#32)
        (comb4cLoopSlots tblLo tblHi w0 w1 n sCur) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks.data.dmem) ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  induction n generalizing c sh ks sa0 sa1 sa2 sa3 sa4 sCur with
  | zero => omega
  | succ k ih =>
    have hmemC' : CombRunMem cid sp sa0 sa1 sa2 sa3 sa4 w0 w1 (BitVec.ofNat 32 k) sCur
        tblLo tblHi R ks.data.dmem := by
      rw [Nat.add_sub_cancel] at hmemC; exact hmemC
    obtain ⟨cA, shA, ksA, sa0A, sa1A, sa2A, sa3A, sa4A, hEA, hrelA, hpcA, hmemA, hspA,
        hfifA, hfothA, hdomA, hoffA⟩ :=
      comb_loop_iter_exec hcid hrel hloc hpc (j := k) (by omega) hsW hLoWf hHiWf hspC
        hslotNe0 halSp hmemC' hfifC
    cases k with
    | zero =>
      have hEA' := coreIoExec_forall_eq_ops
        (comb4cLoopIoOps_one (c01PrivFifo cid) tblLo tblHi w0 w1 sCur).symm
        (coreIoExec_forall_eq_pcs (flatten_replicate_one (comb4cLoopIterPcs cid)) hEA)
      have hpcA0 : ksA.pc = pcAt 0#32 (combRunBase cid + 0x6a) := by
        simpa only [↓reduceIte] using hpcA
      have hmemA0 : CombRunMem cid sp sa0A sa1A sa2A sa3A sa4A w0 w1 (-1#32)
          (comb4cLoopSlots tblLo tblHi w0 w1 (0 + 1) sCur) tblLo tblHi R ksA.data.dmem := by
        have h01 : BitVec.ofNat 32 0 + (-1#32) = (-1#32 : BitVec 32) := BitVec.zero_add _
        rw [comb4cLoopSlots_one]; rw [h01] at hmemA; exact hmemA
      exact ⟨cA, shA, ksA, sa0A, sa1A, sa2A, sa3A, sa4A, hEA', hrelA, hpcA0, hmemA0, hspA,
        hfifA, hfothA, hdomA, hoffA⟩
    | succ m =>
      have hSub : BitVec.ofNat 32 (m + 1) + (-1#32) = BitVec.ofNat 32 m := by
        have h1 : BitVec.ofNat 32 (m + 1) = BitVec.ofNat 32 m + 1#32 := by
          apply BitVec.eq_of_toNat_eq
          have h1' : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1', Nat.add_mod,
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32)]
        have h1m1 : (1#32 : BitVec 32) + (-1#32) = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          have h1' : (1#32 : BitVec 32).toNat = 1 := rfl
          have h0' : (0#32 : BitVec 32).toNat = 0 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_neg, h1', h0']
        rw [h1, BitVec.add_assoc, h1m1, BitVec.add_zero]
      have hsNextWf : Slots8Wf (comb4cLoopIterSlots tblLo tblHi w0 w1 (m + 1) sCur) :=
        combMaddStepSlots_wf (combMaddStepSlots_wf (evalBcSlots_wf hsW) hLoWf hHiWf) hLoWf hHiWf
      have hpcAS : ksA.pc = pcAt 0#32 (combRunBase cid + 0x38) := by
        rw [ite_eq_right (Nat.succ_ne_zero m)] at hpcA; exact hpcA
      have hmemAS : CombRunMem cid sp sa0A sa1A sa2A sa3A sa4A w0 w1 (BitVec.ofNat 32 (m + 1 - 1))
          (comb4cLoopIterSlots tblLo tblHi w0 w1 (m + 1) sCur) tblLo tblHi R ksA.data.dmem := by
        rw [Nat.add_sub_cancel, ← hSub]; exact hmemA
      obtain ⟨c', sh', ks', sb0, sb1, sb2, sb3, sb4, hER, hrel', hpc', hmem', hsp',
          hfif', hfoth', hdom', hoff'⟩ :=
        ih (by omega) (by omega) hrelA (bioLocalSramDom_of_iff hloc hdomA) hpcAS hsNextWf hspA
          hmemAS hfifA
      have hEall' := coreIoExec_forall_eq_ops
        (comb4cLoopIoOps_succ (c01PrivFifo cid) tblLo tblHi w0 w1 (m + 1) sCur).symm
        (coreIoExec_forall_eq_pcs (flatten_replicate_succ (m + 1) (comb4cLoopIterPcs cid))
          (coreIoExec_forall_trans hEA hER))
      have hmem'' : CombRunMem cid sp sb0 sb1 sb2 sb3 sb4 w0 w1 (-1#32)
          (comb4cLoopSlots tblLo tblHi w0 w1 (m + 1 + 1) sCur) tblLo tblHi R ks'.data.dmem := by
        rw [comb4cLoopSlots_succ]; exact hmem'
      exact ⟨c', sh', ks', sb0, sb1, sb2, sb3, sb4, hEall', hrel', hpc', hmem'', hsp', hfif',
        fun f hf => (hfoth' f hf).trans (hfothA f hf),
        fun a => (hdom' a).trans (hdomA a),
        bioOffDmemPreserved_trans hdomA (c01_flt hEA) hoffA hoff'⟩

/-- **Unified Phase 1 `COMB_RUN_4C` Theorem (`c01_comb_run_4c_io`)**:
Executes the complete Signed 2×4 Comb (`c0: 0x089c..0x0906`, `c1: 0x08da..0x0944`), Step 0 +
7 iterations (`j = 6..0`), with 100% secret-independent PC trace `comb4cRunPcs cid` and exact
private-FIFO I/O trace `comb4cRunIoOps`. -/
theorem c01_comb_run_4c_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 jOld st0 st1 st2 st3 st4 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid))
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s tblLo tblHi R ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st3' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (comb4cRunPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (comb4cRunIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 s) (comb4cRunPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x6a) ∧
      CombRunMem cid sp st0' st1' st2' st3' st4' w0 w1 (-1#32)
        (comb4cRunSlots tblLo tblHi w0 w1 s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  obtain ⟨c1, sh1, ks1, st0a, st1a, st2a, st3a, st4a, hE1, hrel1, hpc1, hmem1, hsp1,
      hfif1, hfoth1, hdom1, hoff1⟩ :=
    comb_step0_exec hcid hrel₀ hlocal₀ hpc₀ hsWf hLoWf hHiWf hsp hslotNe0 halSp hmem hfifEmpty
  have h6 : (6#32 : BitVec 32) = BitVec.ofNat 32 (7 - 1) := rfl
  rw [h6] at hmem1
  obtain ⟨c', sh', ks', st0', st1', st2', st3', st4', hEL, hrel', hpc', hmem', hsp',
      hfif', hfoth', hdom', hoff'⟩ :=
    comb_loop_exec hcid hLoWf hHiWf hslotNe0 halSp 7 (Nat.le_refl 7) (by decide)
      hrel1 (bioLocalSramDom_of_iff hlocal₀ hdom1) hpc1
      (comb4cStep0Slots_wf hsWf hLoWf hHiWf) hsp1 hmem1 hfif1
  have hPcsEq : comb4cStep0Pcs cid ++ (List.replicate 7 (comb4cLoopIterPcs cid)).flatten =
      comb4cRunPcs cid := rfl
  have hIoEq : comb4cStep0IoOps (c01PrivFifo cid) tblLo tblHi w0 w1 s ++
      comb4cLoopIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 7 (comb4cStep0Slots tblLo tblHi w0 w1 s) =
      comb4cRunIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 s := rfl
  have hSlEq : comb4cLoopSlots tblLo tblHi w0 w1 7 (comb4cStep0Slots tblLo tblHi w0 w1 s) =
      comb4cRunSlots tblLo tblHi w0 w1 s := rfl
  have hEall := coreIoExec_forall_eq_ops hIoEq
    (coreIoExec_forall_eq_pcs hPcsEq (coreIoExec_forall_trans hE1 hEL))
  rw [hSlEq] at hmem'
  exact ⟨c', sh', ks', st0', st1', st2', st3', st4', hEall, hrel', hpc', hmem', hsp', hfif',
    fun f hf => (hfoth' f hf).trans (hfoth1 f hf),
    fun a => (hdom' a).trans (hdom1 a),
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
