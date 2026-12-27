/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.PrefixCerts
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 4-Core Batch-4 / Live Mode B `BioSystemSteps` & Zero-Kraken Subroutine Lifts

Provides:
1. 4-core parallel Batch-4 `BioSystemSteps` (`w6_dz_1bio_batch4_bioSystemSteps`,
   `resident_1bio_v6_batch4_bioSystemSteps`).
2. Live 4-core Mode B `BioSystemSteps` with genuine 2-core `w6_p0 ↔ w6_p1` `x18 + ev2 + ev28`
   handshake (`bio_only_modeB_4core_bioSystemSteps`).
3. Zero-Kraken-TCB `bioCoreSteps` lifts of landed ML-DSA arithmetic subroutines
   (`resident_1bio_v6_montRedOne_bioCoreSteps`, `resident_1bio_v6_r4_ct3_bioCoreSteps`,
   `resident_1bio_v6_r4_gs3_bioCoreSteps`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-- Pure `BitVec 32` signed high-word product (identical to RV32IM `MULH`, zero Kraken TCB). -/
def mldsaMulh32 (a b : BitVec 32) : BitVec 32 :=
  (a.signExtend 64 * b.signExtend 64).extractLsb' 32 32

private theorem bioSystemSteps_append {evs₁ evs₂ : List BioEvent} {s₀ s₁ s₂ : BioSystem}
    (h₁ : BioSystemSteps evs₁ s₀ s₁) (h₂ : BioSystemSteps evs₂ s₁ s₂) :
    BioSystemSteps (evs₁ ++ evs₂) s₀ s₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact BioSystemSteps.cons hs (ih h₂)

/-! ## 3. 4-Core Parallel Batch-4 & Live 4-Core Mode B `BioSystemSteps` -/

/-- **4-Core Parallel Batch-4 `w6_dz_1bio` (`BioSystemSteps`):**
All 4 enabled cores (`c = 0, 1, 2, 3`) independently boot, pop their private FIFO `x16+c` halt
command `arg c`, and trap cleanly at `pc = 0x002c` with all 4 FIFOs drained. -/
theorem w6_dz_1bio_batch4_bioSystemSteps (args : Vec4 (BitVec 24))
    (rests : Vec4 (List (BitVec 32))) (clks : Vec4 (List (BitVec 30)))
    (sys₀ : BioSystem)
    (hclks : ∀ c : CoreId, (clks.get c).length = 9)
    (hEn : ∀ c : CoreId, sys₀.coreEnabled.get c = true)
    (hReady : ∀ c : CoreId, CoreResetReady (sys₀.cores.get c))
    (hIm : ∀ c : CoreId, BioImemLoaded (w6Dz1BioImg c) (sys₀.shared.imems.get c))
    (hFifo : ∀ c : CoreId, (sys₀.shared.fifos.get c).entries =
      encodeDz1BioCmd (.halt (args.get c)) :: rests.get c) :
    ∃ sys₁,
      BioSystemSteps
        ((clks.get 0).map (fun clk => BioEvent.coreStep 0 clk) ++
         (clks.get 1).map (fun clk => BioEvent.coreStep 1 clk) ++
         (clks.get 2).map (fun clk => BioEvent.coreStep 2 clk) ++
         (clks.get 3).map (fun clk => BioEvent.coreStep 3 clk))
        sys₀ sys₁ ∧
      (∀ c : CoreId, (sys₁.cores.get c).trapped = true ∧ (sys₁.cores.get c).pc = 0x002c#32 ∧
        (sys₁.cores.get c).regs.X2 = 0x0360#32 ∧ (sys₁.shared.fifos.get c).entries = rests.get c ∧
        BioImemLoaded (w6Dz1BioImg c) (sys₁.shared.imems.get c)) := by
  have hFifoFrame : ∀ {cid other : CoreId} {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {ks : List (BitVec 30)} {cmd : BitVec 32} {pcs : List (BitVec 32)},
      cid ≠ other →
      CoreIoExec cid c₀ sh₀ ks c₁ sh₁ [.fifoPop cid cmd, .halt] pcs →
      (sh₁.fifos.get other).entries = (sh₀.fifos.get other).entries := by
    intro cid other c₀ c₁ sh₀ sh₁ ks cmd pcs hne hIo
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get other).entries) hIo.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ hne]
  obtain ⟨c0', sh1, hIo0, ht0, hpc0, hsp0, hf0, him0⟩ :=
    w6_dz_1bio_boot_halt_coreIoExec 0 (args.get 0) (sys₀.cores.get 0) sys₀.shared (rests.get 0)
      (clks.get 0) (hclks 0) (hReady 0) (hIm 0) (hFifo 0)
  have hS0 := coreIoExec_to_bioSystemSteps hIo0 (hEn 0) rfl rfl
  let sys1 : BioSystem := { sys₀ with cores := sys₀.cores.set 0 c0', shared := sh1 }
  have him1 : ∀ c : CoreId, c ≠ 0 → BioImemLoaded (w6Dz1BioImg c) (sh1.imems.get c) :=
    fun c hc => by rw [hIo0.other_imem_eq c hc]; exact hIm c
  obtain ⟨c1', sh2, hIo1, ht1, hpc1, hsp1, hf1, him1'⟩ :=
    w6_dz_1bio_boot_halt_coreIoExec 1 (args.get 1) (sys₀.cores.get 1) sh1 (rests.get 1)
      (clks.get 1) (hclks 1) (hReady 1) (him1 1 (by decide))
      (by rw [hFifoFrame (by decide) hIo0]; exact hFifo 1)
  have hS1 := coreIoExec_to_bioSystemSteps (sys₀ := sys1) hIo1 (hEn 1)
    (Vec4.get_set_of_ne sys₀.cores (show (0 : CoreId) ≠ 1 by decide) _) rfl
  let sys2 : BioSystem := { sys1 with cores := sys1.cores.set 1 c1', shared := sh2 }
  obtain ⟨c2', sh3, hIo2, ht2, hpc2, hsp2, hf2, him2'⟩ :=
    w6_dz_1bio_boot_halt_coreIoExec 2 (args.get 2) (sys₀.cores.get 2) sh2 (rests.get 2)
      (clks.get 2) (hclks 2) (hReady 2)
      (by rw [hIo1.other_imem_eq 2 (by decide)]; exact him1 2 (by decide))
      (by rw [hFifoFrame (by decide) hIo1, hFifoFrame (by decide) hIo0]; exact hFifo 2)
  have hS2 := coreIoExec_to_bioSystemSteps (sys₀ := sys2) hIo2 (hEn 2)
    (by simp [sys2, sys1, Vec4.get_set_of_ne]) rfl
  let sys3 : BioSystem := { sys2 with cores := sys2.cores.set 2 c2', shared := sh3 }
  obtain ⟨c3', sh4, hIo3, ht3, hpc3, hsp3, hf3, him3'⟩ :=
    w6_dz_1bio_boot_halt_coreIoExec 3 (args.get 3) (sys₀.cores.get 3) sh3 (rests.get 3)
      (clks.get 3) (hclks 3) (hReady 3)
      (by rw [hIo2.other_imem_eq 3 (by decide),
      hIo1.other_imem_eq 3 (by decide)]; exact him1 3 (by decide))
      (by rw [hFifoFrame (by decide) hIo2, hFifoFrame (by decide) hIo1,
              hFifoFrame (by decide) hIo0]; exact hFifo 3)
  have hS3 := coreIoExec_to_bioSystemSteps (sys₀ := sys3) hIo3 (hEn 3)
    (by simp [sys3, sys2, sys1, Vec4.get_set_of_ne]) rfl
  let sys4 : BioSystem := { sys3 with cores := sys3.cores.set 3 c3', shared := sh4 }
  refine ⟨sys4,
  bioSystemSteps_append (bioSystemSteps_append (bioSystemSteps_append hS0 hS1) hS2) hS3, fun c =>
    ?_⟩
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht0,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc0,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same,
      BioRegs.get] using hsp0,
      by rw [hFifoFrame (by decide) hIo3, hFifoFrame (by decide) hIo2,
             hFifoFrame (by decide) hIo1]; exact hf0,
      by rw [hIo3.other_imem_eq 0 (by decide), hIo2.other_imem_eq 0 (by decide),
             hIo1.other_imem_eq 0 (by decide)]; exact him0⟩
  · refine ⟨by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht1,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc1,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same,
      BioRegs.get] using hsp1,
      by rw [hFifoFrame (by decide) hIo3, hFifoFrame (by decide) hIo2]; exact hf1,
      by rw [hIo3.other_imem_eq 1 (by decide), hIo2.other_imem_eq 1 (by decide)]; exact him1'⟩
  · refine ⟨by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht2,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc2,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same,
      BioRegs.get] using hsp2,
      by rw [hFifoFrame (by decide) hIo3]; exact hf2,
      by rw [hIo3.other_imem_eq 2 (by decide)]; exact him2'⟩
  · refine ⟨by simpa [sys4, Vec4.get_set_same] using ht3,
      by simpa [sys4, Vec4.get_set_same] using hpc3,
      by simpa [sys4, Vec4.get_set_same, BioRegs.get] using hsp3, hf3, him3'⟩

/-- **4-Core Parallel Batch-4 `resident_1bio_v6` (`BioSystemSteps`):**
All 4 enabled cores (`c = 0, 1, 2, 3`) independently boot, pin `x26 = mldsaQ32` &
`x27 = mldsaQInv32`, pop private FIFO `x16+c`, store `arg c` to stack `0x0bcc`, and trap at
`pc = 0x0228`. -/
theorem resident_1bio_v6_batch4_bioSystemSteps (args : Vec4 (BitVec 24))
    (rests : Vec4 (List (BitVec 32))) (clks : Vec4 (List (BitVec 30)))
    (sys₀ : BioSystem)
    (hclks : ∀ c : CoreId, (clks.get c).length = 14)
    (hEn : ∀ c : CoreId, sys₀.coreEnabled.get c = true)
    (hReady : ∀ c : CoreId, CoreResetReady (sys₀.cores.get c))
    (hIm : ∀ c : CoreId, BioFullImemLoaded (resident1BioV6Img c) (sys₀.shared.imems.get c))
    (hFifo : ∀ c : CoreId, (sys₀.shared.fifos.get c).entries =
      encodeResident1BioCmd (.halt (args.get c)) :: rests.get c) :
    ∃ sys₁,
      BioSystemSteps
        ((clks.get 0).map (fun clk => BioEvent.coreStep 0 clk) ++
         (clks.get 1).map (fun clk => BioEvent.coreStep 1 clk) ++
         (clks.get 2).map (fun clk => BioEvent.coreStep 2 clk) ++
         (clks.get 3).map (fun clk => BioEvent.coreStep 3 clk))
        sys₀ sys₁ ∧
      (∀ c : CoreId, (sys₁.cores.get c).trapped = true ∧ (sys₁.cores.get c).pc = 0x0228#32 ∧
        (sys₁.cores.get c).regs.X2 = 0x0bc8#32 ∧
        (sys₁.cores.get c).gpioMask = mldsaQ32 ∧ (sys₁.cores.get c).eventMask = mldsaQInv32 ∧
        (sys₁.shared.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = (args.get c).zeroExtend 32 ∧
        (sys₁.shared.fifos.get c).entries = rests.get c ∧
        BioFullImemLoaded (resident1BioV6Img c) (sys₁.shared.imems.get c)) := by
  have hFifoFrame : ∀ {cid other : CoreId} {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {ks : List (BitVec 30)} {cmd : BitVec 32} {pcs : List (BitVec 32)},
      cid ≠ other →
      CoreIoExec cid c₀ sh₀ ks c₁ sh₁ [.fifoPop cid cmd, .halt] pcs →
      (sh₁.fifos.get other).entries = (sh₀.fifos.get other).entries := by
    intro cid other c₀ c₁ sh₀ sh₁ ks cmd pcs hne hIo
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get other).entries) hIo.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ hne]
  obtain ⟨c0', sh1, hIo0, ht0, hpc0, hsp0, h26_0, h27_0, hst0, hf0, him0⟩ :=
    resident_1bio_v6_boot_halt_coreIoExec 0 (args.get 0) (sys₀.cores.get 0) sys₀.shared (rests.get
      0)
      (clks.get 0) (hclks 0) (hReady 0) (hIm 0) (hFifo 0)
  have hS0 := coreIoExec_to_bioSystemSteps hIo0 (hEn 0) rfl rfl
  let sys1 : BioSystem := { sys₀ with cores := sys₀.cores.set 0 c0', shared := sh1 }
  have him1 : ∀ c : CoreId, c ≠ 0 → BioFullImemLoaded (resident1BioV6Img c) (sh1.imems.get c) :=
    fun c hc => by rw [hIo0.other_imem_eq c hc]; exact hIm c
  obtain ⟨c1', sh2, hIo1, ht1, hpc1, hsp1, h26_1, h27_1, hst1, hf1, him1'⟩ :=
    resident_1bio_v6_boot_halt_coreIoExec 1 (args.get 1) (sys₀.cores.get 1) sh1 (rests.get 1)
      (clks.get 1) (hclks 1) (hReady 1) (him1 1 (by decide))
      (by rw [hFifoFrame (by decide) hIo0]; exact hFifo 1)
  have hS1 := coreIoExec_to_bioSystemSteps (sys₀ := sys1) hIo1 (hEn 1)
    (Vec4.get_set_of_ne sys₀.cores (show (0 : CoreId) ≠ 1 by decide) _) rfl
  let sys2 : BioSystem := { sys1 with cores := sys1.cores.set 1 c1', shared := sh2 }
  obtain ⟨c2', sh3, hIo2, ht2, hpc2, hsp2, h26_2, h27_2, hst2, hf2, him2'⟩ :=
    resident_1bio_v6_boot_halt_coreIoExec 2 (args.get 2) (sys₀.cores.get 2) sh2 (rests.get 2)
      (clks.get 2) (hclks 2) (hReady 2)
      (by rw [hIo1.other_imem_eq 2 (by decide)]; exact him1 2 (by decide))
      (by rw [hFifoFrame (by decide) hIo1, hFifoFrame (by decide) hIo0]; exact hFifo 2)
  have hS2 := coreIoExec_to_bioSystemSteps (sys₀ := sys2) hIo2 (hEn 2)
    (by simp [sys2, sys1, Vec4.get_set_of_ne]) rfl
  let sys3 : BioSystem := { sys2 with cores := sys2.cores.set 2 c2', shared := sh3 }
  obtain ⟨c3', sh4, hIo3, ht3, hpc3, hsp3, h26_3, h27_3, hst3, hf3, him3'⟩ :=
    resident_1bio_v6_boot_halt_coreIoExec 3 (args.get 3) (sys₀.cores.get 3) sh3 (rests.get 3)
      (clks.get 3) (hclks 3) (hReady 3)
      (by rw [hIo2.other_imem_eq 3 (by decide),
      hIo1.other_imem_eq 3 (by decide)]; exact him1 3 (by decide))
      (by rw [hFifoFrame (by decide) hIo2, hFifoFrame (by decide) hIo1,
              hFifoFrame (by decide) hIo0]; exact hFifo 3)
  have hS3 := coreIoExec_to_bioSystemSteps (sys₀ := sys3) hIo3 (hEn 3)
    (by simp [sys3, sys2, sys1, Vec4.get_set_of_ne]) rfl
  let sys4 : BioSystem := { sys3 with cores := sys3.cores.set 3 c3', shared := sh4 }
  refine ⟨sys4,
  bioSystemSteps_append (bioSystemSteps_append (bioSystemSteps_append hS0 hS1) hS2) hS3, fun c =>
    ?_⟩
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht0,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc0,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same,
      BioRegs.get] using hsp0,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using h26_0,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using h27_0,
      by rw [hIo3.other_imem_eq 0 (by decide), hIo2.other_imem_eq 0 (by decide),
             hIo1.other_imem_eq 0 (by decide)]; exact hst0,
      by rw [hFifoFrame (by decide) hIo3, hFifoFrame (by decide) hIo2,
             hFifoFrame (by decide) hIo1]; exact hf0,
      by rw [hIo3.other_imem_eq 0 (by decide), hIo2.other_imem_eq 0 (by decide),
             hIo1.other_imem_eq 0 (by decide)]; exact him0⟩
  · refine ⟨by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht1,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc1,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same,
      BioRegs.get] using hsp1,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using h26_1,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using h27_1,
      by rw [hIo3.other_imem_eq 1 (by decide), hIo2.other_imem_eq 1 (by decide)]; exact hst1,
      by rw [hFifoFrame (by decide) hIo3, hFifoFrame (by decide) hIo2]; exact hf1,
      by rw [hIo3.other_imem_eq 1 (by decide), hIo2.other_imem_eq 1 (by decide)]; exact him1'⟩
  · refine ⟨by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht2,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc2,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same,
      BioRegs.get] using hsp2,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using h26_2,
      by simpa [sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using h27_2,
      by rw [hIo3.other_imem_eq 2 (by decide)]; exact hst2,
      by rw [hFifoFrame (by decide) hIo3]; exact hf2,
      by rw [hIo3.other_imem_eq 2 (by decide)]; exact him2'⟩
  · refine ⟨by simpa [sys4, Vec4.get_set_same] using ht3,
      by simpa [sys4, Vec4.get_set_same] using hpc3,
      by simpa [sys4, Vec4.get_set_same, BioRegs.get] using hsp3,
      by simpa [sys4, Vec4.get_set_same] using h26_3,
      by simpa [sys4, Vec4.get_set_same] using h27_3, hst3, hf3, him3'⟩

private theorem ev2_ready_of_eventBits_eq4 (sh : BioSharedState) (he : sh.eventBits = 4#24) :
    (4#32 &&& sh.aggregatedEvents) ≠ 0#32 := by
  intro h0
  have hb := congrArg (fun v : BitVec 32 => v.getLsbD 2) h0
  unfold BioSharedState.aggregatedEvents at hb
  rw [he] at hb
  generalize evalFifoEventBits sh.fifos sh.fifoEvents = ff at hb
  have hL : (4#32 &&& (ff ++ 4#24)).getLsbD 2 = true := by wnf_omega
  rw [hL] at hb
  cases hb

/-- **Live 4-Core Mode B (`mldsa_w7_bio_only`) `BioSystemSteps` with Real `x18 + ev2 + ev28`
Handshake (`bio_only_modeB_4core_bioSystemSteps`):**
Executes ALL 4 Mode B cores in a single live `BioSystemSteps` trace:
1. `w7_k0` (Core 0, 8 steps, FIFO 0) halts at `0x0358`, writing `0` at `0x0b4c`.
2. `w7_k1` (Core 1, 8 steps, FIFO 1) halts at `0x02c4`, writing `0` at `0x0b4c`.
3. `w6_p0` Phase 1 (Core 2, 17 steps, FIFO 2) pops `cmd`, echoes `cmd` on FIFO 2, sets `ev2`,
   and arms `ev28` (`0x10000000`) waiting for FIFO 2 empty at `0x00aa`.
4. `w6_p1` (Core 3, 38 steps) wakes on `ev2`, clears `ev2`, pops `cmd` draining FIFO 2 to `[]`,
   stores `arg` at `0x0bd4`, and halts at `0x0090`.
5. `w6_p0` Phase 2 (Core 2, 28 steps) wakes on hardware `ev28` (`batch4_fifoEmpty_bit_iff`),
   restores `x27 = mldsaQInv32`, stores `arg` at `0x0bd4`, and halts at `0x00c4`! -/
theorem bio_only_modeB_4core_bioSystemSteps (op : BitVec 4) (arg : BitVec 28) (hOp : 9 ≤ op.toNat)
    (k0Clks k1Clks p0aClks p1Clks p0bClks : List (BitVec 30))
    (hk0 : k0Clks.length = 8) (hk1 : k1Clks.length = 8)
    (hp0a : p0aClks.length = 17) (hp1 : p1Clks.length = 38) (hp0b : p0bClks.length = 28)
    (sys₀ : BioSystem)
    (hEn : ∀ c : CoreId, sys₀.coreEnabled.get c = true)
    (hReady : ∀ c : CoreId, CoreResetReady (sys₀.cores.get c))
    (hIm0 : BioFullImemLoaded w7_k0 (sys₀.shared.imems.get 0))
    (hIm1 : BioFullImemLoaded w7_k1 (sys₀.shared.imems.get 1))
    (hIm2 : BioFullImemLoaded w6_p0 (sys₀.shared.imems.get 2))
    (hIm3 : BioFullImemLoaded w6_p1 (sys₀.shared.imems.get 3))
    (hF0 : (sys₀.shared.fifos.get 0).entries = [encodeBioOnlyKeccakCmd .halt])
    (hF1 : (sys₀.shared.fifos.get 1).entries = [encodeBioOnlyKeccakCmd .halt])
    (hF2 : (sys₀.shared.fifos.get 2).entries = [encodeBioOnlyPolyCmd (.halt op arg)])
    (hEv0 : sys₀.shared.eventBits = 0#24)
    (hCfg : sys₀.shared.fifoEvents = batch4FifoEmptyCfg) :
    ∃ sys₁,
      BioSystemSteps
        (k0Clks.map (fun clk => BioEvent.coreStep 0 clk) ++
         k1Clks.map (fun clk => BioEvent.coreStep 1 clk) ++
         p0aClks.map (fun clk => BioEvent.coreStep 2 clk) ++
         p1Clks.map (fun clk => BioEvent.coreStep 3 clk) ++
         p0bClks.map (fun clk => BioEvent.coreStep 2 clk))
        sys₀ sys₁ ∧
      (sys₁.cores.get 0).trapped = true ∧ (sys₁.cores.get 0).pc = 0x0358#32 ∧
      (sys₁.cores.get 1).trapped = true ∧ (sys₁.cores.get 1).pc = 0x02c4#32 ∧
      (sys₁.cores.get 2).trapped = true ∧ (sys₁.cores.get 2).pc = 0x00c4#32 ∧
      (sys₁.cores.get 3).trapped = true ∧ (sys₁.cores.get 3).pc = 0x0090#32 ∧
      (sys₁.shared.imems.get 0).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
      (sys₁.shared.imems.get 1).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
      (sys₁.shared.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
      (sys₁.shared.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
      (sys₁.shared.fifos.get 0).entries = [] ∧ (sys₁.shared.fifos.get 1).entries = [] ∧
      (sys₁.shared.fifos.get 2).entries = [] ∧ sys₁.shared.eventBits = 0#24 := by
  have hPopF : ∀ {cid other : CoreId} {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {ks : List (BitVec 30)} {cmd : BitVec 32} {pcs : List (BitVec 32)},
      cid ≠ other → CoreIoExec cid c₀ sh₀ ks c₁ sh₁ [.fifoPop cid cmd, .halt] pcs →
      (sh₁.fifos.get other).entries = (sh₀.fifos.get other).entries ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
    intro cid other c₀ c₁ sh₀ sh₁ ks cmd pcs hne hIo
    refine ⟨?_, hIo.comm_eq.2.1, hIo.comm_eq.2.2.1⟩
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get other).entries) hIo.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ hne]
  obtain ⟨c0', sh1, hIo0, ht0, hpc0, _, hst0, hf0_1, _⟩ :=
    w7_k0_boot_halt_coreIoExec (sys₀.cores.get 0) sys₀.shared [] k0Clks hk0 (hReady 0) hIm0 hF0
  have hS0 := coreIoExec_to_bioSystemSteps hIo0 (hEn 0) rfl rfl
  let sys1 : BioSystem := { sys₀ with cores := sys₀.cores.set 0 c0', shared := sh1 }
  have hFr01 := hPopF (other := 1) (by decide) hIo0
  have hFr02 := hPopF (other := 2) (by decide) hIo0
  obtain ⟨c1', sh2, hIo1, ht1, hpc1, _, hst1, hf1_2, _⟩ :=
    w7_k1_boot_halt_coreIoExec (sys₀.cores.get 1) sh1 [] k1Clks hk1 (hReady 1)
      (by rw [hIo0.other_imem_eq 1 (by decide)]; exact hIm1) (by rw [hFr01.1]; exact hF1)
  have hS1 := coreIoExec_to_bioSystemSteps (sys₀ := sys1) hIo1 (hEn 1)
    (Vec4.get_set_of_ne sys₀.cores (show (0 : CoreId) ≠ 1 by decide) _) rfl
  let sys2 : BioSystem := { sys1 with cores := sys1.cores.set 1 c1', shared := sh2 }
  have hFr10 := hPopF (other := 0) (by decide) hIo1
  have hFr12 := hPopF (other := 2) (by decide) hIo1
  obtain ⟨c2a, sh3, hIo2a, hnt2a, hnp2a, hpc2a, hsp2a, hra2a, hs0_2a, h26_2a, h27_2a,
      hf2_3, hev3, hcfg3, him2_3⟩ :=
    w6_p0_boot_phase1_coreIoExec op arg (sys₀.cores.get 2) sh2 [] p0aClks hp0a (hReady 2)
      (by rw [hIo1.other_imem_eq 2 (by decide), hIo0.other_imem_eq 2 (by decide)]; exact hIm2)
      (by rw [hFr12.1, hFr02.1]; exact hF2) (by decide)
  have hS2a := coreIoExec_to_bioSystemSteps (sys₀ := sys2) hIo2a (hEn 2)
    (by simp [sys2, sys1, Vec4.get_set_of_ne]) rfl
  let sys3 : BioSystem := { sys2 with cores := sys2.cores.set 2 c2a, shared := sh3 }
  have hev3Eq : sh3.eventBits = 4#24 := by
    rw [hev3, hFr12.2.1, hFr02.2.1, hEv0]
    decide
  have hcfg3Eq : sh3.fifoEvents = batch4FifoEmptyCfg := by
    rw [hcfg3, hFr12.2.2, hFr02.2.2, hCfg]
  have hf0_3 : (sh3.fifos.get 0).entries = [] := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get 0).entries) hIo2a.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hFr10.1, hf0_1]
  have hf1_3 : (sh3.fifos.get 1).entries = [] := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get 1).entries) hIo2a.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hf1_2]
  obtain ⟨c3', sh4, hIo3, ht3, hpc3, _, _, _, hst3, hf2_4, _⟩ :=
    w6_p1_boot_halt_coreIoExec op arg hOp (sys₀.cores.get 3) sh3 [] p1Clks hp1 (hReady 3)
      (by rw [hIo2a.other_imem_eq 3 (by decide), hIo1.other_imem_eq 3 (by decide),
              hIo0.other_imem_eq 3 (by decide)]; exact hIm3)
      (ev2_ready_of_eventBits_eq4 sh3 hev3Eq) (by simpa using hf2_3)
  have hS3 := coreIoExec_to_bioSystemSteps (sys₀ := sys3) hIo3 (hEn 3)
    (by simp [sys3, sys2, sys1, Vec4.get_set_of_ne]) rfl
  let sys4 : BioSystem := { sys3 with cores := sys3.cores.set 3 c3', shared := sh4 }
  have hev4Eq : sh4.eventBits = 0#24 := by
    have h1 := hIo3.comm_eq.2.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [hev3Eq]
    decide
  have hcfg4Eq : sh4.fifoEvents = batch4FifoEmptyCfg := by
    rw [hIo3.comm_eq.2.2.1]
    exact hcfg3Eq
  have hEv28 : (0x10000000#32 &&& sh4.aggregatedEvents) ≠ 0#32 := by
    rw [← bioOnlyFifo2EmptyMask_eq]
    exact (batch4_fifoEmpty_bit_iff sh4 2 hcfg4Eq (by rw [hf2_4]; decide)).mpr hf2_4
  obtain ⟨c2b, sh5, _, hIo2b, ht2, hpc2, _, _, _, hst2, _, _⟩ :=
    w6_p0_resume_halt_coreIoExec op arg hOp c2a sh4 p0bClks hp0b hnt2a hnp2a hpc2a hsp2a hra2a
      hs0_2a h26_2a h27_2a hEv28 (by rw [hIo3.other_imem_eq 2 (by decide)]; exact him2_3)
  have hS2b := coreIoExec_to_bioSystemSteps (sys₀ := sys4) hIo2b (hEn 2)
    (by simp [sys4, sys3, Vec4.get_set_of_ne, Vec4.get_set_same]) rfl
  let sys5 : BioSystem := { sys4 with cores := sys4.cores.set 2 c2b, shared := sh5 }
  have hf0_5 : (sh5.fifos.get 0).entries = [] := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get 0).entries) hIo2b.comm_eq.1
    have h2 := congrArg (fun f : Vec4 BioFifo => (f.get 0).entries) hIo3.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [h2]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ (by decide), hf0_3]
  have hf1_5 : (sh5.fifos.get 1).entries = [] := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get 1).entries) hIo2b.comm_eq.1
    have h2 := congrArg (fun f : Vec4 BioFifo => (f.get 1).entries) hIo3.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [h2]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    rw [Vec4.get_set_of_ne _ (by decide), hf1_3]
  have hf2_5 : (sh5.fifos.get 2).entries = [] := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get 2).entries) hIo2b.comm_eq.1
    rw [h1]
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp]
    exact hf2_4
  have hev5 : sh5.eventBits = 0#24 := by
    rw [hIo2b.comm_eq.2.1]
    exact hev4Eq
  refine ⟨sys5,
    bioSystemSteps_append
      (bioSystemSteps_append (bioSystemSteps_append (bioSystemSteps_append hS0 hS1) hS2a) hS3)
      hS2b,
    by simpa [sys5, sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht0,
    by simpa [sys5, sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc0,
    by simpa [sys5, sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using ht1,
    by simpa [sys5, sys4, sys3, sys2, sys1, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc1,
    by simpa [sys5, Vec4.get_set_same] using ht2,
    by simpa [sys5, Vec4.get_set_same] using hpc2,
    by simpa [sys5, sys4, Vec4.get_set_of_ne, Vec4.get_set_same] using ht3,
    by simpa [sys5, sys4, Vec4.get_set_of_ne, Vec4.get_set_same] using hpc3,
    by rw [hIo2b.other_imem_eq 0 (by decide), hIo3.other_imem_eq 0 (by decide),
           hIo2a.other_imem_eq 0 (by decide), hIo1.other_imem_eq 0 (by decide)]; exact hst0,
    by rw [hIo2b.other_imem_eq 1 (by decide), hIo3.other_imem_eq 1 (by decide),
           hIo2a.other_imem_eq 1 (by decide)]; exact hst1,
    hst2,
    by rw [hIo2b.other_imem_eq 3 (by decide)]; exact hst3,
    hf0_5, hf1_5, hf2_5, hev5⟩

/-! ## 4. Zero-Kraken-TCB `bioCoreSteps` Lifts of Landed ML-DSA Arithmetic Subroutines -/

/-- Pure `BioIsa` lift of `resident_1bio_v6_c{0..3}` Montgomery reduction (`0x0940`, 4 steps)
with ZERO Kraken TCB types in signature. -/
theorem resident_1bio_v6_montRedOne_bioCoreSteps (c : Fin 4) (hi lo ra : BitVec 32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0940#32) (hIm : BioImemLoaded (resident1BioV6Img c) (sh₀.imems.get c))
    (hx26 : c₀.gpioMask = mldsaQ32) (hx27 : c₀.eventMask = mldsaQInv32)
    (ha4 : c₀.regs.X14 = lo) (ha5 : c₀.regs.X15 = hi) (hra : c₀.regs.X1 = ra) :
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        bioCoreSteps c c₀ sh₀ (nonQuantumEnvs clks) = (c₁, sh₁)) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.X15 = hi - mldsaMulh32 (lo * mldsaQInv32) mldsaQ32 := by
  have hcode := mldsa1Bio_codeMatches_of_imemLoaded c sh₀ (.resident c) hIm
  have hrel0 := mkRelEmpty hnt hnp (by rw [hpc]; decide) hcode
  have hRegEq : c₀.toScratchRegFile =
      ((((c₀.toScratchRegFile.set .x26 8380417#32).set .x27 58728449#32).set .a4 lo).set
        .a5 hi).set .ra ra := by
    apply RegFile.ext
    intro r
    cases r
    all_goals simp [BioCoreState.toScratchRegFile, BioRegs.toRegFile, hx26, hx27,
      mldsaQ32, mldsaQInv32, ha4, ha5, hra]
    all_goals rfl
  rw [hpc, show Int64.ofBitVec ((0x0940#32 : BitVec 32).zeroExtend 64) = 0x0940 by decide,
    hRegEq] at hrel0
  obtain ⟨c₁, sh₁, _, hIo, hpc₁, ha5₁, _⟩ :=
    resident_1bio_v6_montRedOne_coreIoExec c hi lo ra { regs := c₀.toScratchRegFile, dmem := ∅ }
      c₀ sh₀ hrel0 (fun _ ha => by simp at ha)
  exact ⟨c₁, sh₁, fun clks hcl => (hIo clks hcl).run_eq, hpc₁, ha5₁⟩

/-- Pure `BioIsa` lift of `resident_1bio_v6_c{0..3}` Radix-4 Cooley-Tukey butterfly (`0x034c`,
25 steps) with ZERO Kraken TCB types in signature. -/
theorem resident_1bio_v6_r4_ct3_bioCoreSteps (c : Fin 4)
    (a0 a1 a2 a3 z0 z1 z2 ra : BitVec 32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x034c#32) (hIm : BioImemLoaded (resident1BioV6Img c) (sh₀.imems.get c))
    (hx26 : c₀.gpioMask = mldsaQ32)
    (ht0 : c₀.regs.X5 = z0) (ht1 : c₀.regs.X6 = z1) (ht2 : c₀.regs.X7 = z2)
    (hgp : c₀.regs.X3 = z0 * mldsaQInv32) (htp : c₀.regs.X4 = z1 * mldsaQInv32)
    (hs1 : c₀.regs.X9 = z2 * mldsaQInv32)
    (ha0 : c₀.regs.X10 = a0) (ha1 : c₀.regs.X11 = a1)
    (ha2 : c₀.regs.X12 = a2) (ha3 : c₀.regs.X13 = a3) (hra : c₀.regs.X1 = ra) :
    let (y0, y1, y2, y3) := mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = 25 →
        bioCoreSteps c c₀ sh₀ (nonQuantumEnvs clks) = (c₁, sh₁)) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.X10 = y0 ∧ c₁.regs.X11 = y1 ∧ c₁.regs.X12 = y2 ∧ c₁.regs.X13 = y3 := by
  have hcode := mldsa1Bio_codeMatches_of_imemLoaded c sh₀ (.resident c) hIm
  have hrel0 := mkRelEmpty hnt hnp (by rw [hpc]; decide) hcode
  have hRegEq : c₀.toScratchRegFile =
      ((((((((((c₀.toScratchRegFile.set .x26 8380417#32).set .t0 z0).set .t1 z1).set .t2 z2).set
        .gp (z0 * 58728449#32)).set .tp (z1 * 58728449#32)).set .s1 (z2 * 58728449#32)).set
        .a0 a0).set .a1 a1).set .a2 a2 |>.set .a3 a3 |>.set .ra ra) := by
    apply RegFile.ext
    intro r
    cases r
    all_goals simp [BioCoreState.toScratchRegFile, BioRegs.toRegFile, hx26,
      mldsaQ32, mldsaQInv32, ht0, ht1, ht2, hgp, htp, hs1, ha0, ha1, ha2, ha3, hra]
    all_goals rfl
  rw [hpc, show Int64.ofBitVec ((0x034c#32 : BitVec 32).zeroExtend 64) = Int64.ofNat 0x034c by
    decide, hRegEq] at hrel0
  obtain ⟨c₁, sh₁, _, hIo, hpc₁, hy0, hy1, hy2, hy3, _⟩ :=
    resident_1bio_v6_r4_ct3_coreIoExec c a0 a1 a2 a3 z0 z1 z2 ra
      { regs := c₀.toScratchRegFile, dmem := ∅ } c₀ sh₀ hrel0 (fun _ ha => by simp at ha)
  exact ⟨c₁, sh₁, fun clks hcl => (hIo clks hcl).run_eq, hpc₁, hy0, hy1, hy2, hy3⟩

/-- Pure `BioIsa` lift of `resident_1bio_v6_c{0..3}` Radix-4 Gentleman-Sande butterfly (`0x03d4`,
25 steps) with ZERO Kraken TCB types in signature. -/
theorem resident_1bio_v6_r4_gs3_bioCoreSteps (c : Fin 4)
    (a0 a1 a2 a3 z0 z1 z2 ra : BitVec 32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x03d4#32) (hIm : BioImemLoaded (resident1BioV6Img c) (sh₀.imems.get c))
    (hx26 : c₀.gpioMask = mldsaQ32)
    (ht0 : c₀.regs.X5 = z0) (ht1 : c₀.regs.X6 = z1) (ht2 : c₀.regs.X7 = z2)
    (hgp : c₀.regs.X3 = z0 * mldsaQInv32) (htp : c₀.regs.X4 = z1 * mldsaQInv32)
    (hs1 : c₀.regs.X9 = z2 * mldsaQInv32)
    (ha0 : c₀.regs.X10 = a0) (ha1 : c₀.regs.X11 = a1)
    (ha2 : c₀.regs.X12 = a2) (ha3 : c₀.regs.X13 = a3) (hra : c₀.regs.X1 = ra) :
    let (y0, y1, y2, y3) := mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = 25 →
        bioCoreSteps c c₀ sh₀ (nonQuantumEnvs clks) = (c₁, sh₁)) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.X10 = y0 ∧ c₁.regs.X11 = y1 ∧ c₁.regs.X12 = y2 ∧ c₁.regs.X13 = y3 := by
  have hcode := mldsa1Bio_codeMatches_of_imemLoaded c sh₀ (.resident c) hIm
  have hrel0 := mkRelEmpty hnt hnp (by rw [hpc]; decide) hcode
  have hRegEq : c₀.toScratchRegFile =
      ((((((((((c₀.toScratchRegFile.set .x26 8380417#32).set .t0 z0).set .t1 z1).set .t2 z2).set
        .gp (z0 * 58728449#32)).set .tp (z1 * 58728449#32)).set .s1 (z2 * 58728449#32)).set
        .a0 a0).set .a1 a1).set .a2 a2 |>.set .a3 a3 |>.set .ra ra) := by
    apply RegFile.ext
    intro r
    cases r
    all_goals simp [BioCoreState.toScratchRegFile, BioRegs.toRegFile, hx26,
      mldsaQ32, mldsaQInv32, ht0, ht1, ht2, hgp, htp, hs1, ha0, ha1, ha2, ha3, hra]
    all_goals rfl
  rw [hpc, show Int64.ofBitVec ((0x03d4#32 : BitVec 32).zeroExtend 64) = Int64.ofNat 0x03d4 by
    decide, hRegEq] at hrel0
  obtain ⟨c₁, sh₁, _, hIo, hpc₁, hy0, hy1, hy2, hy3, _⟩ :=
    resident_1bio_v6_r4_gs3_coreIoExec c a0 a1 a2 a3 z0 z1 z2 ra
      { regs := c₀.toScratchRegFile, dmem := ∅ } c₀ sh₀ hrel0 (fun _ ha => by simp at ha)
  exact ⟨c₁, sh₁, fun clks hcl => (hIo clks hcl).run_eq, hpc₁, hy0, hy1, hy2, hy3⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
