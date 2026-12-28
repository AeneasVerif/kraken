/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreeCoreComposeBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesExec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Coupled 3-Core Kahn Barrier, Halt, Boot Invariants & Exact RTL Cycles
(`MlKem3Prod.ThreeCoreCompose`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

noncomputable def mlkem3BarrierPlan : List KahnSegDesc :=
  let z (n : Nat) : List (BitVec 30) := List.replicate n 0#30
  [ ⟨0, z 11, c0DispatchPcs, 0x6b0#32⟩,
    ⟨1, z 11, dispPcs, c1CmdTarget ⟨1, by decide⟩⟩,
    ⟨2, z 11, dispPcs, c2CmdTarget ⟨1, by decide⟩⟩,
    ⟨1, z 8, [0x69c#32, 0x58#32, 0x5a#32, 0x5c#32, 0x60#32, 0x62#32, 0x64#32, 0x68#32], 0x6a#32⟩,
    ⟨2, z 12, [0x6b4#32, 0x64#32, 0x66#32, 0x68#32, 0x6c#32, 0x70#32,
               0x72#32, 0x74#32, 0x78#32, 0x7a#32, 0x7c#32, 0x80#32], 0x82#32⟩,
    ⟨0, z 16, [0x6b0#32] ++ c0BarrierPcs ++ [0x6b4#32], 0x020#32⟩,
    ⟨1, z 5, [0x6a#32, 0x6c#32, 0x70#32, 0x72#32, 0x6a0#32], 0x020#32⟩,
    ⟨2, z 5, [0x82#32, 0x84#32, 0x88#32, 0x8a#32, 0x6b8#32], 0x020#32⟩ ]

/-- **Coupled 3-Core Synchronized 2-Phase Barrier (`mlkem3_kahn_barrier_exec`):**
Starting from ANY `MlKem3ClusterAtLoop s0 phase st0 polyAs vecBufs` with ZERO pre-set event bits
(`eventBits` arbitrary!), feeding `[cmd_c]` (`cmd_c % 16 = 1`) into `FIFO 0..2` executes the
exact 5-wave 77-step inter-core barrier (`C1 → ev[0/3] → C2 → ev[1/4] → C0 → ev[2/5] → {C1, C2}`),
flipping `phase ↦ phase ^^^ 3` across ALL 3 cores, returning all 3 cores to `.L_cmd_loop` (`0x20`),
and preserving `StateEq3` (Core `3` untouched)! -/
theorem mlkem3_kahn_barrier_exec (s0 : BioSystem) (phase : Nat)
    (st0 : List (BitVec 32)) (polyAs vecBufs : MlKemLane → List (BitVec 32))
    (cmds : MlKemLane → BitVec 32)
    (hLoop : MlKem3ClusterAtLoop s0 phase st0 polyAs vecBufs)
    (hCmds : ∀ c : MlKemLane, (cmds c).toNat % 16 = 1) :
    let sIn := mlKem3FeedFifos (fun c => [cmds c]) s0
    ∃ s1 : BioSystem,
      KahnPlanExec mlkem3BarrierPlan sIn s1 ∧
      MlKem3ClusterAtLoop s1 (phase ^^^ 3) (st0.set 0 (BitVec.ofNat 32 (phase ^^^ 3)))
        polyAs vecBufs ∧
      StateEq3 s0 s1 := by
  intro sIn
  have hLoopIn := mlKem3FeedFifos_atLoop (fun c => [cmds c]) hLoop
  rcases hLoopIn with ⟨hen, hph, hs0, hreg0, hpc0, hst0, hinv1, hinv2⟩
  have hst0Idx : st0[0]'(by
      have := hs0.2.2.2.1
      omega) = BitVec.ofNat 32 phase := by
    have hL : 0 < st0.length := by
      have := hs0.2.2.2.1
      omega
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL] using hst0
  have hf0 : (sIn.shared.fifos.get 0).entries = [cmds 0] := by
    simp [sIn, mlKem3FeedFifos, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hf1 : (sIn.shared.fifos.get 1).entries = [cmds 1] := by
    simp [sIn, mlKem3FeedFifos, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hf2 : (sIn.shared.fifos.get 2).entries = [cmds 2] := by
    simp [sIn, mlKem3FeedFifos, Vec4.get_set_same]
  -- Wave 1a: Core 0 dispatch
  obtain ⟨c0D, shA, hD0, hs0A, hreg0A, hpc0A, hfA, heA, hfeA⟩ :=
    c0_dispatch_exec hs0 hreg0 hpc0 hf0
  have hIo0D := hD0 (List.replicate 11 0#30) (List.length_replicate)
  have hpc0A' : c0D.pc = 0x6b0#32 := by
    rw [hpc0A, hCmds 0]
    decide
  let sA : BioSystem := { sIn with cores := sIn.cores.set 0 c0D, shared := shA }
  -- Wave 1b: Core 1 dispatch
  have hIm1A : shA.imems.get 1 = sIn.shared.imems.get 1 := hIo0D.other_imem_eq 1 (by decide)
  have hInv1A : MlKemCoreInv 1 c1Cfg.img c1RodataBase (sA.cores.get 1) shA phase
      (polyAs 1) (vecBufs 1) := by
    rw [show sA.cores.get 1 = sIn.cores.get 1 from
      Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _]
    rcases hinv1 with ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨a, b, c, d, e, f, g, h1, hIm1A.symm ▸ h2, h3,
      (bioReadWord32_of_imem_eq 1 hIm1A spInit (by decide)).trans h4, h5, h6,
      (readBioWords_of_imem_eq 1 hIm1A polyABase 128 (by decide)).trans h7,
      (readBioWords_of_imem_eq 1 hIm1A vecBufBase 128 (by decide)).trans h8⟩
  have hf1A : (shA.fifos.get 1).entries = [cmds 1] := by
    rw [hfA, Vec4.get_set_of_ne _ (by decide)]
    exact hf1
  obtain ⟨c1D, shB, hD1, hpc1B, hnt1B, hnp1B, hx21B, hx31B, hx41B, hx81B, hx91B, him1B, hsp1B,
      hpa1B, hvb1B, hcomm1B⟩ := core1_dispatch_ok hInv1A hf1A
  have hIo1D := hD1 (List.replicate 11 0#30) (List.length_replicate)
  have hpc1B' : c1D.pc = c1CmdTarget ⟨1, by decide⟩ := by
    rw [hpc1B]
    congr 1
    exact Fin.ext (hCmds 1)
  let sB : BioSystem := { sA with cores := sA.cores.set 1 c1D, shared := shB }
  -- Wave 1c: Core 2 dispatch
  have hIm2B : shB.imems.get 2 = sIn.shared.imems.get 2 :=
    (hIo1D.other_imem_eq 2 (by decide)).trans (hIo0D.other_imem_eq 2 (by decide))
  have hInv2B : MlKemCoreInv 2 c2Cfg.img c2RodataBase (sB.cores.get 2) shB phase
      (polyAs 2) (vecBufs 2) := by
    rw [show sB.cores.get 2 = sIn.cores.get 2 by simp [sB, sA, Vec4.get_set_of_ne]]
    rcases hinv2 with ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨a, b, c, d, e, f, g, h1, hIm2B.symm ▸ h2, h3,
      (bioReadWord32_of_imem_eq 2 hIm2B spInit (by decide)).trans h4, h5, h6,
      (readBioWords_of_imem_eq 2 hIm2B polyABase 128 (by decide)).trans h7,
      (readBioWords_of_imem_eq 2 hIm2B vecBufBase 128 (by decide)).trans h8⟩
  have hf2B : (shB.fifos.get 2).entries = [cmds 2] := by
    rw [hcomm1B.1, Vec4.get_set_of_ne _ (by decide), hfA, Vec4.get_set_of_ne _ (by decide)]
    exact hf2
  obtain ⟨c2D, shC, hD2, hpc2C, hnt2C, hnp2C, hx22C, hx32C, hx42C, hx82C, hx92C, him2C, hsp2C,
      hpa2C, hvb2C, _⟩ := core2_dispatch_ok hInv2B hf2B
  have hIo2D := hD2 (List.replicate 11 0#30) (List.length_replicate)
  have hpc2C' : c2D.pc = c2CmdTarget ⟨1, by decide⟩ := by
    rw [hpc2C]
    congr 1
    exact Fin.ext (hCmds 2)
  let sC : BioSystem := { sB with cores := sB.cores.set 2 c2D, shared := shC }
  -- Wave 2: Core 1 barrier part 1 (sets ev[0/3])
  have hIm1C : shC.imems.get 1 = shB.imems.get 1 := hIo2D.other_imem_eq 1 (by decide)
  have hIo1P1 := mlkem3_c1_barrier_part1 (c₀ := c1D) (sh₀ := shC) hpc1B' hnt1B hnp1B hx21B
    (hIm1C.symm ▸ him1B) hph ((bioReadWord32_of_imem_eq 1 hIm1C spInit (by decide)).trans hsp1B)
    (List.replicate 8 0#30) (List.length_replicate)
  let shD := { shC with eventBits := shC.eventBits ||| (1#24 <<< phase) }
  let c1Mid : BioCoreState :=
    { c1D with
      pc := 0x6a#32
      regs := { c1D.regs with X1 := 0x6a0#32, X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase }
      eventMask := 4#32 <<< phase }
  let sD : BioSystem := { sC with cores := sC.cores.set 1 c1Mid, shared := shD }
  -- Wave 3: Core 2 barrier part 1 (sees ev[0/3], sets ev[1/4])
  have hEvOrNz : ∀ (hi : BitVec 8) (ev m : BitVec 24), m ≠ 0#24 →
      ((m.zeroExtend 32) &&& (hi ++ (ev ||| m))) ≠ 0#32 := by
    intro hi ev m hm h
    apply hm
    apply BitVec.eq_of_getLsbD_eq
    intro i hi24
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_zero, hi24, ↓reduceIte] at this
    cases hm' : m.getLsbD i <;> simp [hm'] at this ⊢ <;> omega
  have hWait1D : ((1#32 <<< phase) &&& shD.aggregatedEvents) ≠ 0#32 := by
    unfold BioSharedState.aggregatedEvents
    dsimp only [shD]
    have hZ : (1#32 <<< phase) = (1#24 <<< phase).zeroExtend 32 := by
      rcases hph with rfl | rfl <;> decide
    rw [hZ]
    exact hEvOrNz _ _ _ (by rcases hph with rfl | rfl <;> decide)
  have hIo2P1 := mlkem3_c2_barrier_part1 (c₀ := c2D) (sh₀ := shD) hpc2C' hnt2C hnp2C hx22C him2C hph
    ((bioReadWord32_of_imem_eq 2 rfl spInit (by decide)).trans hsp2C) hWait1D
    (List.replicate 12 0#30) (List.length_replicate)
  let shE := { shD with eventBits := shD.eventBits ||| (2#24 <<< phase) }
  let c2Mid : BioCoreState :=
    { c2D with
      pc := 0x82#32
      regs := { c2D.regs with X1 := 0x6b8#32, X10 := BitVec.ofNat 32 phase,
                              X11 := 4#32 <<< phase, X12 := shD.aggregatedEvents }
      eventMask := 4#32 <<< phase }
  let sE : BioSystem := { sD with cores := sD.cores.set 2 c2Mid, shared := shE }
  -- Wave 4: Core 0 full barrier (sees ev[1/4], clears opposite, sets ev[2/5], returns to 0x20)
  have hIm0E : shE.imems.get 0 = shA.imems.get 0 :=
    (hIo2D.other_imem_eq 0 (by decide)).trans (hIo1D.other_imem_eq 0 (by decide))
  have hs0E : Core0SramState c0D shE st0 (polyAs 0) (vecBufs 0) := by
    rcases hs0A with ⟨a, b, c, d, e, f, g, h1, h2⟩
    exact ⟨a, b, (by
      unfold C0ImemOk
      rw [hIm0E]
      exact c), d, e, f,
      (readBioWords_of_imem_eq 0 hIm0E c0StackBase 16 (by decide)).trans g,
      (readBioWords_of_imem_eq 0 hIm0E c0PolyABase 128 (by decide)).trans h1,
      (readBioWords_of_imem_eq 0 hIm0E c0VecBufBase 128 (by decide)).trans h2⟩
  have hWait2E : (BitVec.ofNat 32 (2 <<< phase) &&& shE.aggregatedEvents) ≠ 0#32 := by
    unfold BioSharedState.aggregatedEvents
    dsimp only [shE]
    have hZ : BitVec.ofNat 32 (2 <<< phase) = (2#24 <<< phase).zeroExtend 32 := by
      rcases hph with rfl | rfl <;> decide
    rw [hZ]
    exact hEvOrNz _ _ _ (by rcases hph with rfl | rfl <;> decide)
  obtain ⟨c0F, shF, hBar0, hs0F, hreg0F, hpc0F, _, heF, _⟩ :=
    c0_cmd_barrier_exec hs0E hreg0A hpc0A' hph hst0Idx hWait2E
  have hIo0Bar := hBar0 (List.replicate 16 0#30) (by decide)
  let sF : BioSystem := { sE with cores := sE.cores.set 0 c0F, shared := shF }
  -- Wave 5a: Core 1 barrier part 2 (sees ev[2/5], returns to 0x20)
  have hWait4F : ((4#32 <<< phase) &&& shF.aggregatedEvents) ≠ 0#32 := by
    unfold BioSharedState.aggregatedEvents
    rw [heF]
    have hZ : (4#32 <<< phase) = (BitVec.ofNat 24 (4 <<< phase)).zeroExtend 32 := by
      rcases hph with rfl | rfl <;> decide
    rw [hZ]
    exact hEvOrNz _ _ _ (by rcases hph with rfl | rfl <;> decide)
  have hIm1F : shF.imems.get 1 = shB.imems.get 1 :=
    (hIo0Bar.other_imem_eq 1 (by decide)).trans hIm1C
  obtain ⟨c1F, hBar1P2, hpc1F, hnt1F, hnp1F, hx21F, hx31F, hx41F, hx81F, hx91F, him1F, hsp1F,
      hpa1F, hvb1F⟩ :=
    mlkem3_c1_barrier_part2 (c₀ := c1Mid) (sh₀ := shF) rfl hnt1B hnp1B rfl hx21B rfl rfl
      (hIm1F.symm ▸ him1B) hph hWait4F
  have hIo1P2 := hBar1P2 (List.replicate 5 0#30) (List.length_replicate)
  let shG := bioWriteWord32 1 shF spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let sG : BioSystem := { sF with cores := sF.cores.set 1 c1F, shared := shG }
  -- Wave 5b: Core 2 barrier part 2 (sees ev[2/5], returns to 0x20)
  have hWait4G : ((4#32 <<< phase) &&& shG.aggregatedEvents) ≠ 0#32 := by
    have hAggG : shG.aggregatedEvents = shF.aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents
      rfl
    rw [hAggG]
    exact hWait4F
  have hIm2G : shG.imems.get 2 = shC.imems.get 2 :=
    (hIo1P2.other_imem_eq 2 (by decide)).trans (hIo0Bar.other_imem_eq 2 (by decide))
  obtain ⟨c2F, hBar2P2, hpc2F, hnt2F, hnp2F, hx22F, hx32F, hx42F, hx82F, hx92F, him2F, hsp2F,
      hpa2F, hvb2F⟩ :=
    mlkem3_c2_barrier_part2 (c₀ := c2Mid) (sh₀ := shG) rfl hnt2C hnp2C rfl hx22C rfl rfl
      (hIm2G.symm ▸ him2C) hph hWait4G
  have hIo2P2 := hBar2P2 (List.replicate 5 0#30) (List.length_replicate)
  let shH := bioWriteWord32 2 shG spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let s1 : BioSystem := { sG with cores := sG.cores.set 2 c2F, shared := shH }
  have hC1P1 : sC.cores.get 1 = c1D := by simp [sC, sB, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC2P1 : sD.cores.get 2 = c2D := by simp [sD, sC, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC0Bar : sE.cores.get 0 = c0D := by
    simp [sE, sD, sC, sB, sA, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC1P2 : sF.cores.get 1 = c1Mid := by simp [sF, sE, sD, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC2P2 : sG.cores.get 2 = c2Mid := by simp [sG, sF, sE, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hIo1P1' : CoreIoExec 1 (sC.cores.get 1) shC (List.replicate 8 0#30) c1Mid shD _ _ :=
    hC1P1.symm ▸ hIo1P1
  have hIo2P1' : CoreIoExec 2 (sD.cores.get 2) shD (List.replicate 12 0#30) c2Mid shE _ _ :=
    hC2P1.symm ▸ hIo2P1
  have hIo0Bar' : CoreIoExec 0 (sE.cores.get 0) shE (List.replicate 16 0#30) c0F shF _ _ :=
    hC0Bar.symm ▸ hIo0Bar
  have hIo1P2' : CoreIoExec 1 (sF.cores.get 1) shF (List.replicate 5 0#30) c1F shG _ _ :=
    hC1P2.symm ▸ hIo1P2
  have hIo2P2' : CoreIoExec 2 (sG.cores.get 2) shG (List.replicate 5 0#30) c2F shH _ _ :=
    hC2P2.symm ▸ hIo2P2
  have hPlan : KahnPlanExec mlkem3BarrierPlan sIn s1 :=
    .cons (hen 0) hIo0D hpc0A'
      (.cons (hen 1) hIo1D hpc1B'
        (.cons (hen 2) hIo2D hpc2C'
          (.cons (hen 1) hIo1P1' rfl
            (.cons (hen 2) hIo2P1' rfl
              (.cons (hen 0) hIo0Bar' hpc0F
                (.cons (hen 1) hIo1P2' hpc1F
                  (.cons (hen 2) hIo2P2' hpc2F (.nil s1))))))))
  have hno3_pop : ∀ {fid : FifoId} (w : BitVec 32), fid ≠ 3 → NoFifo3Ops [.fifoPop fid w] :=
    fun _ hf o ho v => by
      simp at ho
      subst ho
      exact ⟨by simp, by simp [hf]⟩
  have hno3_ev : ∀ {ops : List BioIoOp},
      (∀ o ∈ ops, (∃ m a, o = .evWait m a) ∨ (∃ m, o = .evSet m) ∨ (∃ m, o = .evClr m)) →
      NoFifo3Ops ops := fun h o ho v => by
    rcases h o ho with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by simp, by simp⟩
  have hSt3 : StateEq3 s0 s1 :=
    (mlKem3FeedFifos_stateEq3 _ s0).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo0D (hno3_pop _ (by decide))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo1D (hno3_pop _ (by decide))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo2D (hno3_pop _ (by decide))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo1P1' (hno3_ev fun o ho => by
      simp at ho
      subst ho
      exact .inr (.inl ⟨_, rfl⟩))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo2P1' (hno3_ev fun o ho => by
      simp at ho
      rcases ho with rfl | rfl
      · exact .inl ⟨_, _, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo0Bar' (hno3_ev fun o ho => by
      simp at ho
      rcases ho with rfl | rfl | rfl
      · exact .inl ⟨_, _, rfl⟩
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo1P2' (hno3_ev fun o ho => by
      simp at ho
      subst ho
      exact .inl ⟨_, _, rfl⟩)).trans
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo2P2' (hno3_ev fun o ho => by
      simp at ho
      subst ho
      exact .inl ⟨_, _, rfl⟩))
  refine ⟨s1, hPlan, ?_, hSt3⟩
  have hIm0H : shH.imems.get 0 = shF.imems.get 0 :=
    (hIo2P2.other_imem_eq 0 (by decide)).trans (hIo1P2.other_imem_eq 0 (by decide))
  have hIm1H : shH.imems.get 1 = shG.imems.get 1 := hIo2P2.other_imem_eq 1 (by decide)
  have hC0F : s1.cores.get 0 = c0F := by simp [s1, sG, sF, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC1F : s1.cores.get 1 = c1F := by simp [s1, sG, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC2F : s1.cores.get 2 = c2F := by simp [s1, Vec4.get_set_same]
  refine ⟨hen, by rcases hph with rfl | rfl <;> decide, ?_, hC0F.symm ▸ hreg0F,
    hC0F.symm ▸ hpc0F, ?_, ?_, ?_⟩
  · rw [hC0F]
    rcases hs0F with ⟨a, b, c, d, e, f, g, h1, h2⟩
    exact ⟨a, b, (by
      unfold C0ImemOk
      rw [hIm0H]
      exact c), d, e, f,
      (readBioWords_of_imem_eq 0 hIm0H c0StackBase 16 (by decide)).trans g,
      (readBioWords_of_imem_eq 0 hIm0H c0PolyABase 128 (by decide)).trans h1,
      (readBioWords_of_imem_eq 0 hIm0H c0VecBufBase 128 (by decide)).trans h2⟩
  · have hL : 0 < st0.length := by
      have := hs0.2.2.2.1
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hL]
  · rw [hC1F]
    exact ⟨hpc1F, hnt1F, hnp1F, hx21F, hx31F.trans hx31B, hx41F.trans hx41B,
      hx81F.trans hx81B, hx91F.trans hx91B, hIm1H.symm ▸ him1F,
      by rcases hph with rfl | rfl <;> decide,
      (bioReadWord32_of_imem_eq 1 hIm1H spInit (by decide)).trans hsp1F,
      hinv1.2.2.2.2.2.2.2.2.2.2.2.1, hinv1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ((readBioWords_of_imem_eq 1 hIm1H polyABase 128 (by decide)).trans hpa1F).trans
        ((readBioWords_of_imem_eq 1 hIm1F polyABase 128 (by decide)).trans hpa1B),
      ((readBioWords_of_imem_eq 1 hIm1H vecBufBase 128 (by decide)).trans hvb1F).trans
        ((readBioWords_of_imem_eq 1 hIm1F vecBufBase 128 (by decide)).trans hvb1B)⟩
  · rw [hC2F]
    exact ⟨hpc2F, hnt2F, hnp2F, hx22F, hx32F.trans hx32C, hx42F.trans hx42C,
      hx82F.trans hx82C, hx92F.trans hx92C, him2F, by rcases hph with rfl | rfl <;> decide,
      hsp2F, hinv2.2.2.2.2.2.2.2.2.2.2.2.1, hinv2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa2F.trans ((readBioWords_of_imem_eq 2 hIm2G polyABase 128 (by decide)).trans hpa2C),
      hvb2F.trans ((readBioWords_of_imem_eq 2 hIm2G vecBufBase 128 (by decide)).trans hvb2C)⟩

/-- Fixed 39-step 3-core fail-closed halt `KahnSegDesc` plan (`13` steps × 3 cores). -/
noncomputable def mlkem3HaltPlan (clks0 clks1 clks2 : List (BitVec 30)) : List KahnSegDesc :=
  [ ⟨0, clks0, c0DispatchPcs ++ [0x044#32, 0x048#32], 0x048#32⟩,
    ⟨1, clks1, dispPcs ++ [0x044#32, 0x048#32], 0x048#32⟩,
    ⟨2, clks2, dispPcs ++ [0x044#32, 0x048#32], 0x048#32⟩ ]

/-- **Coupled 3-Core Fail-Closed Halt (`mlkem3_kahn_halt_exec`):**
For ANY 3 halt command words `cmds : MlKemLane → BitVec 32` with `cmds c % 16 ∈ {0, 6, 15}`,
executes a 39-step `.coreStep`-only `KahnPlanExec` trapping all 3 cores cleanly at `0x48#32` with
`X13 = 0#32` (`MlKem3ClusterHalted`), preserving `StateEq3` and exact secret-independent 4-core
`corePcTrace`! -/
theorem mlkem3_kahn_halt_exec (s0 : BioSystem) (phase : Nat)
    (st0 : List (BitVec 32)) (polyAs vecBufs : MlKemLane → List (BitVec 32))
    (cmds : MlKemLane → BitVec 32) (clks0 clks1 clks2 : List (BitVec 30))
    (hl0 : clks0.length = 13) (hl1 : clks1.length = 13) (hl2 : clks2.length = 13)
    (hLoop : MlKem3ClusterAtLoop s0 phase st0 polyAs vecBufs)
    (hHalt : ∀ c : MlKemLane,
      (cmds c).toNat % 16 = 0 ∨ (cmds c).toNat % 16 = 6 ∨ (cmds c).toNat % 16 = 15) :
    let sIn := mlKem3FeedFifos (fun c => [cmds c]) s0
    ∃ s1 : BioSystem,
      KahnPlanExec (mlkem3HaltPlan clks0 clks1 clks2) sIn s1 ∧
      MlKem3ClusterHalted s1 ∧
      StateEq3 s0 s1 := by
  intro sIn
  have hLoopIn := mlKem3FeedFifos_atLoop (fun c => [cmds c]) hLoop
  rcases hLoopIn with ⟨hen, _, hs0, hreg0, hpc0, _, hinv1, hinv2⟩
  have hf0 : (sIn.shared.fifos.get 0).entries = [cmds 0] := by
    simp [sIn, mlKem3FeedFifos, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hf1 : (sIn.shared.fifos.get 1).entries = [cmds 1] := by
    simp [sIn, mlKem3FeedFifos, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hf2 : (sIn.shared.fifos.get 2).entries = [cmds 2] := by
    simp [sIn, mlKem3FeedFifos, Vec4.get_set_same]
  obtain ⟨c0D, sh0D, hD0, hs0D, _, hpc0D, hf0D, _, _⟩ := c0_dispatch_exec hs0 hreg0 hpc0 hf0
  have hpc044 : c0D.pc = 0x044#32 := by
    rw [hpc0D]
    rcases hHalt 0 with h | h | h <;> rw [h] <;> decide
  have hH0 : ∀ clks : List (BitVec 30), clks.length = 2 →
      CoreIoExec 0 c0D sh0D clks
        { c0D with pc := 0x048#32, regs := c0D.regs.set .x13 0#32, trapped := true }
        sh0D [.halt] [0x044#32, 0x048#32] := fun clks hcl => by
    match clks, hcl with
    | [clk0, clk1], _ =>
      obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs0D.2.2.1 0x044 4
        (.ADDI .x13 .x0 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
      rw [← hpc044] at hdec0
      have hs0 := coreIoExec_addi_x13_zero (cid := 0) clk0 hs0D.1 hs0D.2.1
        (by
            rw [hpc044]
            decide) hdec0 hwf0 hop0
      have hs0' : CoreIoExec 0 c0D sh0D [clk0]
          { c0D with pc := 0x048#32, regs := c0D.regs.set .x13 0#32 } sh0D [] [0x044#32] := by
        simpa [hpc044, hsz0] using hs0
      have hdec1 : bioDecode (bioFetchHalf 0 sh0D (0x048#32 &&& ~~~1#32))
          (bioFetchWord32 0 sh0D (0x048#32 &&& ~~~1#32)) = none := by
        rw [c0_bioFetchHalf_eq hs0D.2.2.1 0x048 (by decide) (by decide),
            c0_bioFetchWord32_eq hs0D.2.2.1 0x048 (by decide) (by decide)]
        decide
      have hs1 := coreIoExec_halt_trap (cid := 0)
        (c := { c0D with pc := 0x048#32, regs := c0D.regs.set .x13 0#32 })
        clk1 hs0D.1 hs0D.2.1 hdec1
      simpa using hs0'.trans hs1
  let c0H : BioCoreState :=
    { c0D with pc := 0x048#32, regs := c0D.regs.set .x13 0#32, trapped := true }
  have hIo0 := coreIoExec_seq hD0 hH0 clks0 hl0
  let sA : BioSystem := { sIn with cores := sIn.cores.set 0 c0H, shared := sh0D }
  have hIm1A : sh0D.imems.get 1 = sIn.shared.imems.get 1 := hIo0.other_imem_eq 1 (by decide)
  have hInv1A : MlKemCoreInv 1 c1Cfg.img c1RodataBase (sA.cores.get 1) sh0D phase
      (polyAs 1) (vecBufs 1) := by
    rw [show sA.cores.get 1 = sIn.cores.get 1 from
      Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _]
    rcases hinv1 with ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨a, b, c, d, e, f, g, h1, hIm1A.symm ▸ h2, h3,
      (bioReadWord32_of_imem_eq 1 hIm1A spInit (by decide)).trans h4, h5, h6,
      (readBioWords_of_imem_eq 1 hIm1A polyABase 128 (by decide)).trans h7,
      (readBioWords_of_imem_eq 1 hIm1A vecBufBase 128 (by decide)).trans h8⟩
  have hf1A : (sh0D.fifos.get 1).entries = [cmds 1] := by
    rw [hf0D, Vec4.get_set_of_ne _ (by decide)]
    exact hf1
  obtain ⟨c1D, shB, hD1, hpc1D, hnt1D, hnp1D, _, _, _, _, _, him1B, _, _, _, hcomm1B⟩ :=
    core1_dispatch_ok hInv1A hf1A
  have hpc144 : c1D.pc = 0x44#32 := by
    rw [hpc1D]
    rcases hHalt 1 with h | h | h
    · rw [show (⟨(cmds 1).toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨0, by decide⟩ from
        Fin.ext h]
      decide
    · rw [show (⟨(cmds 1).toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨6, by decide⟩ from
        Fin.ext h]
      decide
    · rw [show (⟨(cmds 1).toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨15, by decide⟩ from
        Fin.ext h]
      decide
  let c1H : BioCoreState :=
    { c1D with pc := 0x48#32, regs := c1D.regs.set .x13 0#32, trapped := true }
  have hIo1 : CoreIoExec 1 (sA.cores.get 1) sh0D clks1 c1H shB
      [.fifoPop 1 (cmds 1), .halt] (dispPcs ++ [0x44#32, 0x48#32]) :=
    coreIoExec_seq hD1 (fun clks hcl => c1_halt_exec hpc144 hnt1D hnp1D him1B clks hcl) clks1 hl1
  let sB : BioSystem := { sA with cores := sA.cores.set 1 c1H, shared := shB }
  have hIm2B : shB.imems.get 2 = sIn.shared.imems.get 2 :=
    (hIo1.other_imem_eq 2 (by decide)).trans (hIo0.other_imem_eq 2 (by decide))
  have hInv2B : MlKemCoreInv 2 c2Cfg.img c2RodataBase (sB.cores.get 2) shB phase
      (polyAs 2) (vecBufs 2) := by
    rw [show sB.cores.get 2 = sIn.cores.get 2 by simp [sB, sA, Vec4.get_set_of_ne]]
    rcases hinv2 with ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨a, b, c, d, e, f, g, h1, hIm2B.symm ▸ h2, h3,
      (bioReadWord32_of_imem_eq 2 hIm2B spInit (by decide)).trans h4, h5, h6,
      (readBioWords_of_imem_eq 2 hIm2B polyABase 128 (by decide)).trans h7,
      (readBioWords_of_imem_eq 2 hIm2B vecBufBase 128 (by decide)).trans h8⟩
  have hf2B : (shB.fifos.get 2).entries = [cmds 2] := by
    rw [hcomm1B.1, Vec4.get_set_of_ne _ (by decide), hf0D, Vec4.get_set_of_ne _ (by decide)]
    exact hf2
  obtain ⟨c2D, shC, hD2, hpc2D, hnt2D, hnp2D, _, _, _, _, _, him2C, _, _, _, _⟩ :=
    core2_dispatch_ok hInv2B hf2B
  have hpc244 : c2D.pc = 0x44#32 := by
    rw [hpc2D]
    rcases hHalt 2 with h | h | h
    · rw [show (⟨(cmds 2).toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨0, by decide⟩ from
        Fin.ext h]
      decide
    · rw [show (⟨(cmds 2).toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨6, by decide⟩ from
        Fin.ext h]
      decide
    · rw [show (⟨(cmds 2).toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨15, by decide⟩ from
        Fin.ext h]
      decide
  let c2H : BioCoreState :=
    { c2D with pc := 0x48#32, regs := c2D.regs.set .x13 0#32, trapped := true }
  have hIo2 : CoreIoExec 2 (sB.cores.get 2) shB clks2 c2H shC
      [.fifoPop 2 (cmds 2), .halt] (dispPcs ++ [0x44#32, 0x48#32]) :=
    coreIoExec_seq hD2 (fun clks hcl => c2_halt_exec hpc244 hnt2D hnp2D him2C clks hcl) clks2 hl2
  let s1 : BioSystem := { sB with cores := sB.cores.set 2 c2H, shared := shC }
  have hPlan : KahnPlanExec (mlkem3HaltPlan clks0 clks1 clks2) sIn s1 :=
    .cons (hen 0) hIo0 rfl
      (.cons (hen 1) hIo1 rfl (.cons (hen 2) hIo2 rfl (.nil s1)))
  have hNo3 : ∀ {fid : FifoId} (w : BitVec 32), fid ≠ 3 → NoFifo3Ops [.fifoPop fid w, .halt] :=
    fun _ hf o ho v => by
      simp at ho
      rcases ho with rfl | rfl
      · exact ⟨by simp, by simp [hf]⟩
      · exact ⟨by simp, by simp⟩
  have hSt3 : StateEq3 s0 s1 :=
    (mlKem3FeedFifos_stateEq3 _ s0).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo0 (hNo3 _ (by decide))).trans <|
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo1 (hNo3 _ (by decide))).trans
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo2 (hNo3 _ (by decide)))
  refine ⟨s1, hPlan, fun c => ?_, hSt3⟩
  rcases mlKemLane_three_cases c with rfl | rfl | rfl
  · have hget0 : s1.cores.get (mlKemLaneCoreId 0) = c0H := by
      simp [s1, sB, sA, mlKemLaneCoreId, Vec4.get_set_of_ne, Vec4.get_set_same]
    refine ⟨hget0.symm ▸ rfl, hget0.symm ▸ rfl, hget0.symm ▸ rfl, ?_⟩
    change ImemMatchesImage (shC.imems.get 0) k4_mlkem3_768_prod_c0
    rw [hIo2.other_imem_eq 0 (by decide), hIo1.other_imem_eq 0 (by decide)]
    exact hs0D.2.2.1
  · have hget1 : s1.cores.get (mlKemLaneCoreId 1) = c1H := by
      simp [s1, sB, mlKemLaneCoreId, Vec4.get_set_of_ne, Vec4.get_set_same]
    refine ⟨hget1.symm ▸ rfl, hget1.symm ▸ rfl, hget1.symm ▸ rfl, ?_⟩
    change ImemMatchesImage (shC.imems.get 1) k4_mlkem3_768_prod_c1
    rw [hIo2.other_imem_eq 1 (by decide)]
    exact him1B
  · have hget2 : s1.cores.get (mlKemLaneCoreId 2) = c2H := by
      simp [s1, mlKemLaneCoreId, Vec4.get_set_same]
    exact ⟨hget2.symm ▸ rfl, hget2.symm ▸ rfl, hget2.symm ▸ rfl, him2C⟩

/-! ## 3. Per-Step 3-Core Boot Confinement, Pure `CoreFair` Liveness & `qPicoRv32` RTL Lifts -/

/-- Exact countdown rank (`10 → 9 → ... → 0`) from a core's boot PC (`0x00 .. 0x20`). -/
noncomputable def mlkem3BootPcRank (pc : BitVec 32) : Nat :=
  if pc = 0x00#32 then 10
  else if pc = 0x04#32 then 9
  else if pc = 0x08#32 then 8
  else if pc = 0x0c#32 then 7
  else if pc = 0x10#32 then 6
  else if pc = 0x14#32 then 5
  else if pc = 0x18#32 then 4
  else if pc = 0x1a#32 then 3
  else if pc = 0x1c#32 then 2
  else if pc = 0x1e#32 then 1
  else 0

/-- Exact 3-core Cluster-`012` boot countdown rank (`≤ 30`, `0` iff all 3 cores at `0x20`). -/
noncomputable def mlkem3BootClusterRank (s : BioSystem) : Nat :=
  mlkem3BootPcRank (s.cores.get 0).pc + mlkem3BootPcRank (s.cores.get 1).pc +
    mlkem3BootPcRank (s.cores.get 2).pc

/-- Per-lane boot state invariant (`0 ≤ k ≤ 10` steps of `_start` → `.L_cmd_loop`, `pc = 0x20`). -/
def MlKem3BootCoreInv (lane : MlKemLane) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  let cid := mlKemLaneCoreId lane
  let roBase := mlKem3RodataBase lane
  ImemMatchesImage (sh.imems.get cid) (mlKem3Img lane) ∧
  c.trapped = false ∧ c.pendingWb = none ∧
  (c.pc = 0x00#32 ∨
   (c.pc = 0x04#32 ∧ c.regs.X2 = 0x1000#32) ∨
   (c.pc = 0x08#32 ∧ c.regs.X2 = spInit) ∨
   (c.pc = 0x0c#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = 0x1008#32) ∨
   (c.pc = 0x10#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase) ∨
   (c.pc = 0x14#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase ∧ c.regs.X3 = c0Q) ∨
   (c.pc = 0x18#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase ∧ c.regs.X3 = c0Q ∧
     c.regs.X4 = mlkemQInv32Bv) ∨
   (c.pc = 0x1a#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase ∧ c.regs.X3 = c0Q ∧
     c.regs.X4 = mlkemQInv32Bv ∧ c.regs.X9 = 0x10000#32) ∨
   (c.pc = 0x1c#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase ∧ c.regs.X3 = c0Q ∧
     c.regs.X4 = mlkemQInv32Bv ∧ c.regs.X9 = mlkemMask16Bv) ∨
   (c.pc = 0x1e#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase ∧ c.regs.X3 = c0Q ∧
     c.regs.X4 = mlkemQInv32Bv ∧ c.regs.X9 = mlkemMask16Bv ∧
     bioReadWord32 cid sh spInit = 0#32) ∨
   (c.pc = 0x20#32 ∧ c.regs.X2 = spInit ∧ c.regs.X8 = roBase ∧ c.regs.X3 = c0Q ∧
     c.regs.X4 = mlkemQInv32Bv ∧ c.regs.X9 = mlkemMask16Bv ∧
     bioReadWord32 cid sh spInit = 0#32 ∧ bioReadWord32 cid sh (spInit + 4#32) = 0#32))

/-- Cluster-`012` boot invariant across Cores `0, 1, 2` (Core `3` completely unconstrained!). -/
def MlKem3BootClusterInv (s : BioSystem) : Prop :=
  (∀ c : MlKemLane, s.coreEnabled.get (mlKemLaneCoreId c) = true) ∧
  (∀ c : MlKemLane, (s.shared.fifos.get (mlKemLaneCoreId c)).entries = []) ∧
  FifoEventsDisjointFrom3 s.shared.fifoEvents ∧
  (∀ c : MlKemLane, MlKem3BootCoreInv c (s.cores.get (mlKemLaneCoreId c)) s.shared)

/-- Next boot PC as a pure secret-independent function of `pc`. -/
noncomputable def mlkem3BootNextPc (pc : BitVec 32) : BitVec 32 :=
  if pc = 0x00#32 then 0x04#32
  else if pc = 0x04#32 then 0x08#32
  else if pc = 0x08#32 then 0x0c#32
  else if pc = 0x0c#32 then 0x10#32
  else if pc = 0x10#32 then 0x14#32
  else if pc = 0x14#32 then 0x18#32
  else if pc = 0x18#32 then 0x1a#32
  else if pc = 0x1a#32 then 0x1c#32
  else if pc = 0x1c#32 then 0x1e#32
  else if pc = 0x1e#32 then 0x20#32
  else 0x20#32

theorem mlkem3BootClusterInv_of_reset {s : BioSystem} (hR : MlKem3ClusterResetReady s) :
    MlKem3BootClusterInv s :=
  ⟨hR.1, hR.2.2.2.1, hR.2.2.2.2.2 ▸ fifoEventsDisjointFrom3_default,
   fun c => ⟨hR.2.2.1 c, (hR.2.1 c).2.1, (hR.2.1 c).2.2.1, .inl (hR.2.1 c).1⟩⟩

theorem mlkem3BootClusterInv_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂)
    (hI : MlKem3BootClusterInv s₁) : MlKem3BootClusterInv s₂ := by
  refine ⟨fun c => (hEq.2.1 _ (mlKemLaneCoreId_ne_three c)).symm.trans (hI.1 c),
    fun c => (hEq.2.2.2.1 _ (mlKemLaneCoreId_ne_three c)) ▸ hI.2.1 c,
    hEq.2.2.2.2.2 ▸ hI.2.2.1, fun c => ?_⟩
  have hcEq := hEq.1 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)
  have himEq := hEq.2.2.1 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)
  rcases hI.2.2.2 c with ⟨him, hnt, hnp, hst⟩
  refine ⟨himEq ▸ him, hcEq ▸ hnt, hcEq ▸ hnp, ?_⟩
  rw [← hcEq]
  have hr0 := bioReadWord32_of_imem_eq (mlKemLaneCoreId c) himEq.symm spInit (by decide)
  have hr4 := bioReadWord32_of_imem_eq (mlKemLaneCoreId c) himEq.symm (spInit + 4#32) (by decide)
  rcases hst with h | h | h | h | h | h | h | h | h | ⟨a, b, d, e, f, g, h0⟩ |
    ⟨a, b, d, e, f, g, h0, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨a, b, d, e, f, g, hr0.trans h0⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨a, b, d, e, f, g, hr0.trans h0, hr4.trans h4⟩)))))))))

theorem mlkem3BootClusterRank_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂) :
    mlkem3BootClusterRank s₁ = mlkem3BootClusterRank s₂ := by
  unfold mlkem3BootClusterRank
  rw [hEq.1 0 (by decide), hEq.1 1 (by decide), hEq.1 2 (by decide)]

theorem mlkem3AtLoop_of_boot_rank_zero {s : BioSystem} (hI : MlKem3BootClusterInv s)
    (hz : mlkem3BootClusterRank s = 0) :
    ∃ st0 polyAs vecBufs, MlKem3ClusterAtLoop s 0 st0 polyAs vecBufs := by
  have hAt20 : ∀ c : MlKemLane, (s.cores.get (mlKemLaneCoreId c)).pc = 0x20#32 ∧
      (s.cores.get (mlKemLaneCoreId c)).regs.X2 = spInit ∧
      (s.cores.get (mlKemLaneCoreId c)).regs.X8 = mlKem3RodataBase c ∧
      (s.cores.get (mlKemLaneCoreId c)).regs.X3 = c0Q ∧
      (s.cores.get (mlKemLaneCoreId c)).regs.X4 = mlkemQInv32Bv ∧
      (s.cores.get (mlKemLaneCoreId c)).regs.X9 = mlkemMask16Bv ∧
      bioReadWord32 (mlKemLaneCoreId c) s.shared spInit = 0#32 := fun c => by
    have hr0 : mlkem3BootPcRank (s.cores.get (mlKemLaneCoreId c)).pc = 0 := by
      unfold mlkem3BootClusterRank at hz
      rcases mlKemLane_three_cases c with rfl | rfl | rfl
      · change mlkem3BootPcRank (s.cores.get 0).pc = 0
        omega
      · change mlkem3BootPcRank (s.cores.get 1).pc = 0
        omega
      · change mlkem3BootPcRank (s.cores.get 2).pc = 0
        omega
    rcases (hI.2.2.2 c).2.2.2 with h | h | h | h | h | h | h | h | h | h | h
    · simp [mlkem3BootPcRank, h] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · simp [mlkem3BootPcRank, h.1] at hr0
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  obtain ⟨p0, x20, x80, x30, x40, x90, sp0⟩ := hAt20 0
  obtain ⟨p1, x21, x81, x31, x41, x91, sp1⟩ := hAt20 1
  obtain ⟨p2, x22, x82, x32, x42, x92, sp2⟩ := hAt20 2
  refine ⟨readBioWords 0 s.shared c0StackBase 16,
    fun c => readBioWords (mlKemLaneCoreId c) s.shared polyABase 128,
    fun c => readBioWords (mlKemLaneCoreId c) s.shared vecBufBase 128,
    hI.1, .inl rfl,
    mlkem3_core0SramState_of_imem (hI.2.2.2 0).2.1 (hI.2.2.2 0).2.2.1 (hI.2.2.2 0).1,
    ⟨x20, x30, x40, x80, x90⟩, p0, ?_,
    ⟨p1, (hI.2.2.2 1).2.1, (hI.2.2.2 1).2.2.1, x21, x31, x41, x81, x91, (hI.2.2.2 1).1,
      .inl rfl, sp1, mlkem3_readBioWords_length .., mlkem3_readBioWords_length .., rfl, rfl⟩,
    ⟨p2, (hI.2.2.2 2).2.1, (hI.2.2.2 2).2.2.1, x22, x32, x42, x82, x92, (hI.2.2.2 2).1,
      .inl rfl, sp2, mlkem3_readBioWords_length .., mlkem3_readBioWords_length .., rfl, rfl⟩⟩
  simp [readBioWords]
  exact sp0

/-- **Exact `RtlCycleSoundness` Hardware Clock-Cycle Counts Across All 3 Production Binaries:**
kernel-checked cycle counts of `_start` boot (`0x00 → 0x20`, `38` cycles), hardened 16-slot
dispatch (`0x20 → 0x44`, `38` cycles), and dispatch+halt (`0x20 → 0x48`, `41` cycles) directly
against `qPicoRv32.stepFn`! -/
theorem mlkem3_rtl_exact_cycles (c : MlKemLane) :
    picoTraceCyclesImg (mlKem3Img c) bootPcs 0x020#32 = 38 ∧
    picoTraceCyclesImg (mlKem3Img c) dispPcs 0x044#32 = 38 ∧
    picoTraceCyclesImg (mlKem3Img c) (dispPcs ++ [0x044#32]) 0x048#32 = 41 := by
  rcases mlKemLane_three_cases c with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
