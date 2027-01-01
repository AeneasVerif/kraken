/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.KahnCompose

/-!
# 3-Core Kahn Composition for `w5_dz3_{4487,65}_c{0,1,2}` (`Pqc.MlDsa3Bio.KahnDz3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-- Canonical 46-step `.coreStep`-only schedule executing one complete `w5_dz3` `barrier_3core`. -/
def dz3BarrierEvs : List BioEvent :=
  coreRunEvs 1 2 ++ coreRunEvs 2 5 ++ coreRunEvs 0 8 ++ coreRunEvs 1 6 ++
  coreRunEvs 2 9 ++ coreRunEvs 0 8 ++ coreRunEvs 1 4 ++ coreRunEvs 2 4

/-- Canonical 164-step `.coreStep`-only schedule executing `w5_dz3_{4487,65}_c{0,1,2}`. -/
def dz3HaltEvs : List BioEvent :=
  coreRunEvs 0 5 ++ coreRunEvs 1 4 ++ coreRunEvs 2 4 ++ dz3BarrierEvs ++
  coreRunEvs 0 7 ++ coreRunEvs 1 8 ++ coreRunEvs 2 8 ++ dz3BarrierEvs ++
  coreRunEvs 0 12 ++ coreRunEvs 1 12 ++ coreRunEvs 2 12

theorem dz3BarrierEvs_all_crypto : ∀ ev ∈ dz3BarrierEvs, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [dz3BarrierEvs, List.mem_append] at hm
  rcases hm with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
    exact coreRunEvs_all_crypto _ _ ev h

theorem dz3HaltEvs_all_crypto : ∀ ev ∈ dz3HaltEvs, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [dz3HaltEvs, List.mem_append] at hm
  rcases hm with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first | exact coreRunEvs_all_crypto _ _ ev h | exact dz3BarrierEvs_all_crypto ev h

private def ioOpNoFifo3B' : BioIoOp → Bool
  | .fifoPush fid _ | .fifoPop fid _ => fid != 3
  | _ => true

private theorem noF3_of_all' {ops : List BioIoOp} (h : ops.all ioOpNoFifo3B' = true) :
    ∀ op ∈ ops, ioOpNoFifo3 op := fun op hm => by
  have hb := List.all_eq_true.mp h op hm
  cases op with
  | fifoPush fid _ | fifoPop fid _ => exact bne_iff_ne.mp hb
  | _ => trivial

local macro "noF3" : term => `(noF3_of_all' (by simp [ioOpNoFifo3B']))
local infixl:65 " ⬝ " => bioSteps_trans
local infixl:65 " ∘₃ " => StateEq3.trans

/-- Complete 46-step `w5_dz3` `barrier_3core` wave across Cores `0..2`. -/
theorem dz3_barrier_wave (v : Dz3Variant) (s : BioSystem)
    (hEn : ∀ c : Lane3, s.coreEnabled.get (laneCoreId c) = true)
    (hnt : ∀ c : Lane3, (s.cores.get (laneCoreId c)).trapped = false)
    (hnp : ∀ c : Lane3, (s.cores.get (laneCoreId c)).pendingWb = none)
    (hpc : ∀ c : Lane3, (s.cores.get (laneCoreId c)).pc = (dz3Layout v c).barrierPc)
    (hIm : ∀ c : Lane3, ImemMatchesImage (s.shared.imems.get (laneCoreId c)) (dz3Img v c)) :
    ∃ s' : BioSystem,
      BioSystemSteps dz3BarrierEvs s s' ∧ StateEq3 s s' ∧
      s'.coreEnabled = s.coreEnabled ∧ s'.shared.imems = s.shared.imems ∧
      s'.shared.fifos = s.shared.fifos ∧
      (∀ c : Lane3,
        (s'.cores.get (laneCoreId c)).pc = (s.cores.get (laneCoreId c)).regs.get .ra &&& ~~~1#32 ∧
        (s'.cores.get (laneCoreId c)).trapped = false ∧
        (s'.cores.get (laneCoreId c)).pendingWb = none ∧
        (∀ r, r ≠ .x14 → (s'.cores.get (laneCoreId c)).regs.get r =
          (s.cores.get (laneCoreId c)).regs.get r)) := by
  have hEn0 : s.coreEnabled.get 0 = true := hEn 0
  have hEn1 : s.coreEnabled.get 1 = true := hEn 1
  have hEn2 : s.coreEnabled.get 2 = true := hEn 2
  obtain ⟨r1a, h1a, hr1a⟩ := dz3_barrier_c1_segA v (s.cores.get 1) s.shared 0#30 0#30
    (hnt 1) (hnp 1) (hpc 1) (hIm 1)
  obtain ⟨s1, hw1a, hst1, hcs1, hen1, hsh1⟩ := waveStep_exists (sys := s) (by decide) hEn1 h1a noF3
  have hc2_1 : s1.cores.get 2 = s.cores.get 2 := hcs1 ▸ Vec4.get_set_of_ne _ (by decide) _
  obtain ⟨r2a, h2a, hr2a⟩ := dz3_barrier_c2_segA v (s1.cores.get 2) s1.shared 0#30 0#30 0#30 0#30
    0#30 (hc2_1 ▸ hnt 2) (hc2_1 ▸ hnp 2) (hc2_1 ▸ hpc 2) (hsh1 ▸ hIm 2) (by simp [hsh1])
  obtain ⟨s2, hw2a, hst2, hcs2, hen2, hsh2⟩ :=
    waveStep_exists (sys := s1) (by decide) (hen1 ▸ hEn2) h2a noF3
  have hc0_2 : s2.cores.get 0 = s.cores.get 0 := by
    rw [hcs2, Vec4.get_set_of_ne _ (by decide), hcs1, Vec4.get_set_of_ne _ (by decide)]
  obtain ⟨r0a, h0a, hr0a⟩ := dz3_barrier_c0_segA v (s2.cores.get 0) s2.shared
    (List.replicate 8 0#30) (by simp) (hc0_2 ▸ hnt 0) (hc0_2 ▸ hnp 0) (hc0_2 ▸ hpc 0)
    (hsh2 ▸ hsh1 ▸ hIm 0) (by simp [hsh2])
  obtain ⟨s3, hw0a, hst3, hcs3, hen3, hsh3⟩ :=
    waveStep_exists (sys := s2) (by decide) (hen2 ▸ hen1 ▸ hEn0) h0a noF3
  have hc1_3 : s3.cores.get 1 =
      { s.cores.get 1 with pc := (dz3Layout v 1).barrierPc + 4#32, regs := r1a } := by
    rw [hcs3, Vec4.get_set_of_ne _ (by decide), hcs2, Vec4.get_set_of_ne _ (by decide), hcs1,
      Vec4.get_set_same]
  have hev2_3 : s3.shared.eventBits.getLsbD 2 = true := by simp [hsh3]
  obtain ⟨r1b, h1b, hr1b⟩ := dz3_barrier_c1_segB v (s3.cores.get 1) s3.shared 0#30 0#30 0#30 0#30
    0#30 0#30 (hc1_3.symm ▸ hnt 1) (hc1_3.symm ▸ hnp 1) (hc1_3.symm ▸ rfl)
    (hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 1) hev2_3
  obtain ⟨s4, hw1b, hst4, hcs4, hen4, hsh4⟩ :=
    waveStep_exists (sys := s3) (by decide) (hen3 ▸ hen2 ▸ hen1 ▸ hEn1) h1b noF3
  have hc2_4 : s4.cores.get 2 =
      { s1.cores.get 2 with pc := (dz3Layout v 2).barrierPc + 10#32, regs := r2a, eventMask :=
        1#32 } := by
    rw [hcs4, Vec4.get_set_of_ne _ (by decide), hcs3, Vec4.get_set_of_ne _ (by decide), hcs2,
      Vec4.get_set_same]
  obtain ⟨r2b, h2b, hr2b⟩ := dz3_barrier_c2_segB v (s4.cores.get 2) s4.shared
    (List.replicate 9 0#30) (by simp) (hc2_4.symm ▸ hc2_1.symm ▸ hnt 2)
    (hc2_4.symm ▸ hc2_1.symm ▸ hnp 2) (hc2_4.symm ▸ rfl)
    (hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 2) (by simp [hsh4, hev2_3]) (by simp [hsh4])
  obtain ⟨s5, hw2b, hst5, hcs5, hen5, hsh5⟩ :=
    waveStep_exists (sys := s4) (by decide) (hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn2) h2b noF3
  have hc0_5 : s5.cores.get 0 =
      { s2.cores.get 0 with pc := (dz3Layout v 0).barrierPc + 18#32, regs := r0a, eventMask :=
        2#32 } := by
    rw [hcs5, Vec4.get_set_of_ne _ (by decide), hcs4, Vec4.get_set_of_ne _ (by decide), hcs3,
      Vec4.get_set_same]
  obtain ⟨r0b, h0b, hr0b⟩ := dz3_barrier_c0_segB v (s5.cores.get 0) s5.shared
    (List.replicate 8 0#30) (by simp) (hc0_5.symm ▸ hc0_2.symm ▸ hnt 0)
    (hc0_5.symm ▸ hc0_2.symm ▸ hnp 0) (hc0_5.symm ▸ rfl)
    (hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 0) (by simp [hsh5])
  obtain ⟨s6, hw0b, hst6, hcs6, hen6, hsh6⟩ :=
    waveStep_exists (sys := s5) (by decide) (hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn0) h0b noF3
  have hc1_6 : s6.cores.get 1 =
      { s3.cores.get 1 with pc := (dz3Layout v 1).barrierPc + 16#32, regs := r1b, eventMask :=
        4#32 } := by
    rw [hcs6, Vec4.get_set_of_ne _ (by decide), hcs5, Vec4.get_set_of_ne _ (by decide), hcs4,
      Vec4.get_set_same]
  have hev5_6 : s6.shared.eventBits.getLsbD 5 = true := by simp [hsh6]
  obtain ⟨r1c, h1c, hr1c⟩ := dz3_barrier_c1_segC v (s6.cores.get 1) s6.shared 0#30 0#30 0#30 0#30
    (hc1_6.symm ▸ hc1_3.symm ▸ hnt 1) (hc1_6.symm ▸ hc1_3.symm ▸ hnp 1) (hc1_6.symm ▸ rfl)
    (hsh6 ▸ hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 1) hev5_6
  obtain ⟨s7, hw1c, hst7, hcs7, hen7, hsh7⟩ :=
    waveStep_exists (sys :=
      s6) (by decide) (hen6 ▸ hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn1) h1c noF3
  have hc2_7 : s7.cores.get 2 =
      { s4.cores.get 2 with
        pc := (dz3Layout v 2).barrierPc + 28#32, regs := r2b, eventMask := 8#32 } := by
    rw [hcs7, Vec4.get_set_of_ne _ (by decide), hcs6, Vec4.get_set_of_ne _ (by decide), hcs5,
      Vec4.get_set_same]
  obtain ⟨r2c, h2c, hr2c⟩ := dz3_barrier_c2_segC v (s7.cores.get 2) s7.shared 0#30 0#30 0#30 0#30
    (hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnt 2) (hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnp 2)
    (hc2_7.symm ▸ rfl) (hsh7 ▸ hsh6 ▸ hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 2) (hsh7 ▸ hev5_6)
  obtain ⟨s8, hw2c, hst8, hcs8, hen8, hsh8⟩ :=
    waveStep_exists (sys := s7) (by decide)
      (hen7 ▸ hen6 ▸ hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn2) h2c noF3
  refine ⟨s8, hw1a ⬝ hw2a ⬝ hw0a ⬝ hw1b ⬝ hw2b ⬝ hw0b ⬝ hw1c ⬝ hw2c,
    hst1 ∘₃ hst2 ∘₃ hst3 ∘₃ hst4 ∘₃ hst5 ∘₃ hst6 ∘₃ hst7 ∘₃ hst8,
    by rw [hen8, hen7, hen6, hen5, hen4, hen3, hen2, hen1],
    by rw [hsh8, hsh7, hsh6, hsh5, hsh4, hsh3, hsh2, hsh1],
    by rw [hsh8, hsh7, hsh6, hsh5, hsh4, hsh3, hsh2, hsh1], fun c => ?_⟩
  rcases lane3_three_cases c with rfl | rfl | rfl
  · have hc : s8.cores.get 0 =
        { s5.cores.get 0 with
          pc := (s5.cores.get 0).regs.get .ra &&& ~~~1#32, regs := r0b, eventMask := 16#32 } := by
      rw [hcs8, Vec4.get_set_of_ne _ (by decide), hcs7, Vec4.get_set_of_ne _ (by decide), hcs6,
        Vec4.get_set_same]
    have hr : ∀ r, r ≠ .x14 → (s5.cores.get 0).regs.get r = (s.cores.get 0).regs.get r :=
      fun r h => hc0_5.symm ▸ (hr0a r h).trans (hc0_2.symm ▸ rfl)
    exact ⟨hc.symm ▸ hr .ra (by decide) ▸ rfl, hc.symm ▸ hc0_5.symm ▸ hc0_2.symm ▸ hnt 0,
      hc.symm ▸ hc0_5.symm ▸ hc0_2.symm ▸ hnp 0, fun r h => hc.symm ▸ (hr0b r h).trans (hr r h)⟩
  · have hc : s8.cores.get 1 =
        { s6.cores.get 1 with
          pc := (s6.cores.get 1).regs.get .ra &&& ~~~1#32, regs := r1c, eventMask := 32#32 } := by
      rw [hcs8, Vec4.get_set_of_ne _ (by decide), hcs7, Vec4.get_set_same]
    have hr : ∀ r, r ≠ .x14 → (s6.cores.get 1).regs.get r = (s.cores.get 1).regs.get r :=
      fun r h => hc1_6.symm ▸ (hr1b r h).trans (hc1_3.symm ▸ hr1a r h)
    exact ⟨hc.symm ▸ hr .ra (by decide) ▸ rfl, hc.symm ▸ hc1_6.symm ▸ hc1_3.symm ▸ hnt 1,
      hc.symm ▸ hc1_6.symm ▸ hc1_3.symm ▸ hnp 1, fun r h => hc.symm ▸ (hr1c r h).trans (hr r h)⟩
  · have hc : s8.cores.get 2 =
        { s7.cores.get 2 with
          pc := (s7.cores.get 2).regs.get .ra &&& ~~~1#32, regs := r2c, eventMask := 32#32 } :=
      hcs8 ▸ Vec4.get_set_same _ _ _
    have hr : ∀ r, r ≠ .x14 → (s7.cores.get 2).regs.get r = (s.cores.get 2).regs.get r :=
      fun r h => hc2_7.symm ▸ (hr2b r h).trans (hc2_4.symm ▸ (hr2a r h).trans (hc2_1.symm ▸ rfl))
    exact ⟨hc.symm ▸ hr .ra (by decide) ▸ rfl,
      hc.symm ▸ hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnt 2,
      hc.symm ▸ hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnp 2,
      fun r h => hc.symm ▸ (hr2c r h).trans (hr r h)⟩

/-- **3-Core Kahn Broadcast + Barrier Halt for ALL 6 `w5_dz3_{4487,65}_c{0,1,2}` Binaries.** -/
theorem dz3_kahn_halt_exec (v : Dz3Variant) (arg : BitVec 24) (bio0 : BioSystem)
    (hR : Cluster012ResetReady (dz3Img v) bio0) :
    ∃ sDone : BioSystem,
      BioSystemSteps dz3HaltEvs (feedFifo0 [dz3HaltWord arg] bio0) sDone ∧
      Dz3HaltDone v sDone ∧ StateEq3 bio0 sDone := by
  let s0 := feedFifo0 [dz3HaltWord arg] bio0
  obtain ⟨hEn, hCore, hFif, _, hIm⟩ := hR
  have hEn0 : s0.coreEnabled.get 0 = true := hEn 0
  have hEn1 : s0.coreEnabled.get 1 = true := hEn 1
  have hEn2 : s0.coreEnabled.get 2 = true := hEn 2
  have hpu1 : ∀ f : BioFifo,
    f.entries = [] → (f.push (dz3HaltWord arg)).entries = [dz3HaltWord arg] :=
    fun f hf => by
      cases f
      simp_all [BioFifo.push, BioFifo.writable, bioFifoDepth]
  have hpop1 : ∀ f : BioFifo, f.entries = [dz3HaltWord arg] → f.pop.2.entries = [] :=
    fun f hf => by
      cases f
      simp_all [BioFifo.pop]
  have hwr_e : ∀ f : BioFifo, f.entries = [] → f.writable = true := fun f hf => by
    simp [BioFifo.writable, hf, bioFifoDepth]
  have hF0 : (s0.shared.fifos.get 0).entries = [dz3HaltWord arg] := hpu1 _ (hFif 0)
  obtain ⟨c0s, hS0, hpc0s, hnt0s, hnp0s, hsp0s, hx50s, hra0s⟩ :=
    dz3_start_c0_exec v arg [] (s0.cores.get 0) s0.shared 0#30 0#30 0#30 0#30 0#30
      (hCore 0).2.1 (hCore 0).2.2.1 (hCore 0).1 (hIm 0) hF0
  obtain ⟨s1, hwS0, hst01, hcs1, hen1, hsh1⟩ :=
    waveStep_exists (cid := 0) (sys := s0) (by decide) hEn0 hS0 noF3
  have hc1_1 : s1.cores.get 1 = bio0.cores.get 1 := by
    rw [hcs1, Vec4.get_set_of_ne _ (by decide)]
    rfl
  obtain ⟨c1s, hS1, hpc1s, hnt1s, hnp1s, hsp1s, hra1s⟩ :=
    dz3_start_c12_exec v 1 (by decide) (s1.cores.get 1) s1.shared 0#30 0#30 0#30 0#30
      (hc1_1 ▸ (hCore 1).2.1) (hc1_1 ▸ (hCore 1).2.2.1) (hc1_1 ▸ (hCore 1).1) (hsh1 ▸ hIm 1)
  obtain ⟨s2, hwS1, hst12, hcs2, hen2, hsh2⟩ :=
    waveStep_exists (cid := 1) (sys := s1) (by decide) (hen1 ▸ hEn1) hS1 (fun _ h => nomatch h)
  have hc2_2 : s2.cores.get 2 = bio0.cores.get 2 := by
    rw [hcs2, Vec4.get_set_of_ne _ (by decide), hcs1, Vec4.get_set_of_ne _ (by decide)]
    rfl
  obtain ⟨c2s, hS2, hpc2s, hnt2s, hnp2s, hsp2s, hra2s⟩ :=
    dz3_start_c12_exec v 2 (by decide) (s2.cores.get 2) s2.shared 0#30 0#30 0#30 0#30
      (hc2_2 ▸ (hCore 2).2.1) (hc2_2 ▸ (hCore 2).2.2.1) (hc2_2 ▸ (hCore 2).1) (hsh2 ▸ hsh1 ▸ hIm 2)
  obtain ⟨s3, hwS2, hst23, hcs3, hen3, hsh3⟩ :=
    waveStep_exists (cid := 2) (sys :=
      s2) (by decide) (hen2 ▸ hen1 ▸ hEn2) hS2 (fun _ h => nomatch h)
  have hEn3 : s3.coreEnabled = bio0.coreEnabled := hen3.trans (hen2.trans hen1)
  have hc0_3 : s3.cores.get 0 = c0s := by
    rw [hcs3, Vec4.get_set_of_ne _ (by decide), hcs2, Vec4.get_set_of_ne _ (by decide), hcs1,
      Vec4.get_set_same]
  have hc1_3 : s3.cores.get 1 = c1s := by
    rw [hcs3, Vec4.get_set_of_ne _ (by decide), hcs2, Vec4.get_set_same]
  have hc2_3 : s3.cores.get 2 = c2s := hcs3 ▸ Vec4.get_set_same _ _ _
  have hIm3 : ∀ c : Lane3, ImemMatchesImage (s3.shared.imems.get (laneCoreId c)) (dz3Img v c) :=
    fun c => hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm c
  obtain ⟨s4, hB1, hst34, hEn4, hImEq4, hFifEq4, hC4⟩ :=
    dz3_barrier_wave v s3 (fun c => hEn3 ▸ hEn c)
    (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl
                 · exact hc0_3 ▸ hnt0s
                 · exact hc1_3 ▸ hnt1s
                 · exact hc2_3 ▸ hnt2s)
    (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl
                 · exact hc0_3 ▸ hnp0s
                 · exact hc1_3 ▸ hnp1s
                 · exact hc2_3 ▸ hnp2s)
    (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl
                 · exact hc0_3 ▸ hpc0s
                 · exact hc1_3 ▸ hpc1s
                 · exact hc2_3 ▸ hpc2s) hIm3
  have hsp4 : ∀ c : Lane3, (s4.cores.get (laneCoreId c)).regs.get .sp = dz3SpBaseV v := fun c => by
    rw [(hC4 c).2.2.2 .sp (by decide)]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · exact hc0_3 ▸ hsp0s
    · exact hc1_3 ▸ hsp1s
    · exact hc2_3 ▸ hsp2s
  have hpc4_0 : (s4.cores.get 0).pc = 0x0010#32 := by
    change (s4.cores.get (laneCoreId 0)).pc = _
    rw [(hC4 0).1, show laneCoreId 0 = 0 from rfl, hc0_3, hra0s]
    decide
  have hpc4_1 : (s4.cores.get 1).pc = 0x000e#32 := by
    change (s4.cores.get (laneCoreId 1)).pc = _
    rw [(hC4 1).1, show laneCoreId 1 = 1 from rfl, hc1_3, hra1s]
    decide
  have hpc4_2 : (s4.cores.get 2).pc = 0x000e#32 := by
    change (s4.cores.get (laneCoreId 2)).pc = _
    rw [(hC4 2).1, show laneCoreId 2 = 2 from rfl, hc2_3, hra2s]
    decide
  have hF4_0 : (s4.shared.fifos.get 0).entries = [] := by
    rw [hFifEq4, hsh3, hsh2, hsh1, Vec4.get_set_same]
    exact hpop1 _ hF0
  have hF4_1 : (s4.shared.fifos.get 1).entries = [] := by
    rw [hFifEq4, hsh3, hsh2, hsh1, Vec4.get_set_of_ne _ (by decide)]
    exact hFif 1
  have hF4_2 : (s4.shared.fifos.get 2).entries = [] := by
    rw [hFifEq4, hsh3, hsh2, hsh1, Vec4.get_set_of_ne _ (by decide)]
    exact hFif 2
  have hIm4 : ∀ c : Lane3, ImemMatchesImage (s4.shared.imems.get (laneCoreId c)) (dz3Img v c) :=
    fun c => hImEq4 ▸ hIm3 c
  obtain ⟨c0b, hU0, hpc0b, hnt0b, hnp0b, hsp0b, hra0b, hIm0b⟩ :=
    dz3_bcast_unpack_c0_exec v arg (s4.cores.get 0) s4.shared (List.replicate 7 0#30) (by simp)
      (hC4 0).2.1 (hC4 0).2.2.1 hpc4_0 (hsp4 0)
        (((hC4 0).2.2.2 .x5 (by decide)).trans (hc0_3 ▸ hx50s))
      (hIm4 0) (hwr_e _ hF4_1)
  obtain ⟨s5, hwU0, hst45, hcs5, hen5, hsh5⟩ :=
    waveStep_exists (cid := 0) (sys := s4) (by decide) (hEn4 ▸ hEn3 ▸ hEn0) hU0 noF3
  have hc1_5 : s5.cores.get 1 = s4.cores.get 1 := hcs5 ▸ Vec4.get_set_of_ne _ (by decide) _
  have him1_5 : s5.shared.imems.get 1 = s4.shared.imems.get 1 := by
    rw [hsh5, Vec4.get_set_of_ne _ (by decide)]
  have hF5_1 : (s5.shared.fifos.get 1).entries = [dz3HaltWord arg] := by
    rw [hsh5, Vec4.get_set_same]
    exact hpu1 _ hF4_1
  have hF5_2 : (s5.shared.fifos.get 2).entries = [] := by
    rw [hsh5, Vec4.get_set_of_ne _ (by decide)]
    exact hF4_2
  obtain ⟨c1b, hU1, hpc1b, hnt1b, hnp1b, hsp1b, hra1b, hIm1b⟩ :=
    dz3_bcast_unpack_c1_exec v arg [] (s5.cores.get 1) s5.shared (List.replicate 8 0#30) (by simp)
      (hc1_5 ▸ (hC4 1).2.1) (hc1_5 ▸ (hC4 1).2.2.1) (hc1_5 ▸ hpc4_1) (hc1_5 ▸ hsp4 1)
      (him1_5 ▸ hIm4 1) hF5_1 (hwr_e _ hF5_2)
  obtain ⟨s6, hwU1, hst56, hcs6, hen6, hsh6⟩ :=
    waveStep_exists (cid := 1) (sys := s5) (by decide) (hen5 ▸ hEn4 ▸ hEn3 ▸ hEn1) hU1 noF3
  have hc2_6 : s6.cores.get 2 = s4.cores.get 2 := by
    rw [hcs6, Vec4.get_set_of_ne _ (by decide), hcs5, Vec4.get_set_of_ne _ (by decide)]
  have him2_6 : s6.shared.imems.get 2 = s4.shared.imems.get 2 := by
    rw [hsh6, Vec4.get_set_of_ne _ (by decide), hsh5, Vec4.get_set_of_ne _ (by decide)]
  have hF6_2 : (s6.shared.fifos.get 2).entries = [dz3HaltWord arg] := by
    rw [hsh6, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]
    exact hpu1 _ hF5_2
  obtain ⟨c2b, hU2, hpc2b, hnt2b, hnp2b, hsp2b, hra2b, hIm2b⟩ :=
    dz3_bcast_unpack_c2_exec v arg [] (s6.cores.get 2) s6.shared (List.replicate 8 0#30) (by simp)
      (hc2_6 ▸ (hC4 2).2.1) (hc2_6 ▸ (hC4 2).2.2.1) (hc2_6 ▸ hpc4_2) (hc2_6 ▸ hsp4 2)
        (him2_6 ▸ hIm4 2) hF6_2
  obtain ⟨s7, hwU2, hst67, hcs7, hen7, hsh7⟩ :=
    waveStep_exists (cid := 2) (sys := s6) (by decide) (hen6 ▸ hen5 ▸ hEn4 ▸ hEn3 ▸ hEn2) hU2 noF3
  have hEn7 : s7.coreEnabled = bio0.coreEnabled :=
    hen7.trans (hen6.trans (hen5.trans (hEn4.trans hEn3)))
  have hc0_7 : s7.cores.get 0 = c0b := by
    rw [hcs7, Vec4.get_set_of_ne _ (by decide), hcs6, Vec4.get_set_of_ne _ (by decide), hcs5,
      Vec4.get_set_same]
  have hc1_7 : s7.cores.get 1 = c1b := by
    rw [hcs7, Vec4.get_set_of_ne _ (by decide), hcs6, Vec4.get_set_same]
  have hc2_7 : s7.cores.get 2 = c2b := hcs7 ▸ Vec4.get_set_same _ _ _
  have hIm7 : ∀ c : Lane3, ImemMatchesImage (s7.shared.imems.get (laneCoreId c)) (dz3Img v c) :=
    fun c => by
    rcases lane3_three_cases c with rfl | rfl | rfl
    · rw [show laneCoreId 0 = 0 from rfl, hsh7, Vec4.get_set_of_ne _ (by decide), hsh6,
        Vec4.get_set_of_ne _ (by decide), hsh5]
      exact hIm0b
    · rw [show laneCoreId 1 = 1 from rfl, hsh7, Vec4.get_set_of_ne _ (by decide), hsh6]
      exact hIm1b
    · exact hsh7 ▸ hIm2b
  have hOp7 : ∀ c : Lane3, (s7.shared.imems.get (laneCoreId c)).readWord (dz3SpWord0 v) = 4#32 :=
    fun c => by
    have hwr : ∀ (im : Imem) w,
        ((im.writeWord (dz3SpWord0 v) 4#32).writeWord (dz3SpWord1 v) w).readWord (dz3SpWord0 v) =
          4#32 := fun _ _ => by
      rw [WordMem.readWord_writeWord_ne _ (by cases v <;> decide)]
      simp [WordMem.readWord,
        WordMem.writeWord]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · rw [show laneCoreId 0 = 0 from rfl, hsh7, Vec4.get_set_of_ne _ (by decide), hsh6,
        Vec4.get_set_of_ne _ (by decide), hsh5, Vec4.get_set_same]
      exact hwr _ _
    · rw [show laneCoreId 1 = 1 from rfl, hsh7, Vec4.get_set_of_ne _ (by decide), hsh6,
        Vec4.get_set_same]
      exact hwr _ _
    · rw [show laneCoreId 2 = 2 from rfl, hsh7, Vec4.get_set_same]
      exact hwr _ _
  have hF7 : ∀ c : Lane3, (s7.shared.fifos.get (laneCoreId c)).entries = [] := fun c => by
    rcases lane3_three_cases c with rfl | rfl | rfl
    · rw [show laneCoreId 0 = 0 from rfl, hsh7, Vec4.get_set_of_ne _ (by decide), hsh6,
        Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hsh5,
          Vec4.get_set_of_ne _ (by decide)]
      exact hF4_0
    · rw [show laneCoreId 1 = 1 from rfl, hsh7, Vec4.get_set_of_ne _ (by decide), hsh6,
        Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
      exact hpop1 _ hF5_1
    · rw [show laneCoreId 2 = 2 from rfl, hsh7, Vec4.get_set_same]
      exact hpop1 _ hF6_2
  obtain ⟨s8, hB2, hst78, hEn8, hImEq8, hFifEq8, hC8⟩ :=
    dz3_barrier_wave v s7 (fun c => hEn7 ▸ hEn c)
    (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl
                 · exact hc0_7 ▸ hnt0b
                 · exact hc1_7 ▸ hnt1b
                 · exact hc2_7 ▸ hnt2b)
    (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl
                 · exact hc0_7 ▸ hnp0b
                 · exact hc1_7 ▸ hnp1b
                 · exact hc2_7 ▸ hnp2b)
    (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl
                 · exact hc0_7 ▸ hpc0b
                 · exact hc1_7 ▸ hpc1b
                 · exact hc2_7 ▸ hpc2b) hIm7
  have hsp8 : ∀ c : Lane3, (s8.cores.get (laneCoreId c)).regs.get .sp = dz3SpBaseV v := fun c => by
    rw [(hC8 c).2.2.2 .sp (by decide)]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · exact hc0_7 ▸ hsp0b
    · exact hc1_7 ▸ hsp1b
    · exact hc2_7 ▸ hsp2b
  have hpc8 : ∀ c : Lane3, (s8.cores.get (laneCoreId c)).pc = 0x0022#32 := fun c => by
    rw [(hC8 c).1]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · rw [show laneCoreId 0 = 0 from rfl, hc0_7, hra0b]
      decide
    · rw [show laneCoreId 1 = 1 from rfl, hc1_7, hra1b]
      decide
    · rw [show laneCoreId 2 = 2 from rfl, hc2_7, hra2b]
      decide
  have hIm8 : ∀ c : Lane3, ImemMatchesImage (s8.shared.imems.get (laneCoreId c)) (dz3Img v c) :=
    fun c => hImEq8 ▸ hIm7 c
  have hOp8 : ∀ c : Lane3, (s8.shared.imems.get (laneCoreId c)).readWord (dz3SpWord0 v) = 4#32 :=
    fun c => hImEq8 ▸ hOp7 c
  obtain ⟨c0h, hH0, hpc0h, htr0h⟩ := dz3_halt_tail_exec v 0 (s8.cores.get 0) s8.shared
    (List.replicate 12 0#30) (by simp) (hC8 0).2.1 (hC8 0).2.2.1 (hpc8 0) (hsp8 0) (hOp8 0) (hIm8 0)
  obtain ⟨s9, hwH0, hst89, hcs9, hen9, hsh9⟩ :=
    waveStep_exists (cid := 0) (sys :=
      s8) (by decide) (hEn8 ▸ hEn7 ▸ hEn0) hH0 (fun _ h => nomatch h)
  have hc1_9 : s9.cores.get 1 = s8.cores.get 1 := hcs9 ▸ Vec4.get_set_of_ne _ (by decide) _
  obtain ⟨c1h, hH1, hpc1h, htr1h⟩ := dz3_halt_tail_exec v 1 (s9.cores.get 1) s9.shared
    (List.replicate 12 0#30) (by simp) (hc1_9 ▸ (hC8 1).2.1) (hc1_9 ▸ (hC8 1).2.2.1)
    (hc1_9 ▸ hpc8 1) (hc1_9 ▸ hsp8 1) (hsh9 ▸ hOp8 1) (hsh9 ▸ hIm8 1)
  obtain ⟨s10, hwH1, hst910, hcs10, hen10, hsh10⟩ :=
    waveStep_exists (cid := 1) (sys :=
      s9) (by decide) (hen9 ▸ hEn8 ▸ hEn7 ▸ hEn1) hH1 (fun _ h => nomatch h)
  have hc2_10 : s10.cores.get 2 = s8.cores.get 2 := by
    rw [hcs10, Vec4.get_set_of_ne _ (by decide), hcs9, Vec4.get_set_of_ne _ (by decide)]
  obtain ⟨c2h, hH2, hpc2h, htr2h⟩ := dz3_halt_tail_exec v 2 (s10.cores.get 2) s10.shared
    (List.replicate 12 0#30) (by simp) (hc2_10 ▸ (hC8 2).2.1) (hc2_10 ▸ (hC8 2).2.2.1)
    (hc2_10 ▸ hpc8 2) (hc2_10 ▸ hsp8 2) (hsh10 ▸ hsh9 ▸ hOp8 2) (hsh10 ▸ hsh9 ▸ hIm8 2)
  obtain ⟨s11, hwH2, hst1011, hcs11, _, hsh11⟩ :=
    waveStep_exists (cid := 2) (sys :=
      s10) (by decide) (hen10 ▸ hen9 ▸ hEn8 ▸ hEn7 ▸ hEn2) hH2 (fun _ h => nomatch h)
  have hSh11 : s11.shared = s8.shared := hsh11.trans (hsh10.trans hsh9)
  refine ⟨s11, hwS0 ⬝ hwS1 ⬝ hwS2 ⬝ hB1 ⬝ hwU0 ⬝ hwU1 ⬝ hwU2 ⬝ hB2 ⬝ hwH0 ⬝ hwH1 ⬝ hwH2, fun c =>
    ?_,
    (feedFifo0_stateEq3 _ bio0) ∘₃ hst01 ∘₃ hst12 ∘₃ hst23 ∘₃ hst34 ∘₃ hst45 ∘₃ hst56 ∘₃ hst67 ∘₃
    hst78 ∘₃ hst89 ∘₃ hst910 ∘₃ hst1011⟩
  rcases lane3_three_cases c with rfl | rfl | rfl
  · have hc : s11.cores.get 0 = c0h := by
      rw [hcs11, Vec4.get_set_of_ne _ (by decide), hcs10, Vec4.get_set_of_ne _ (by decide), hcs9,
        Vec4.get_set_same]
    exact ⟨hc ▸ htr0h, by rw [show laneCoreId 0 = 0 from rfl, hc, hpc0h]; cases v <;> decide,
      hSh11 ▸ hFifEq8 ▸ hF7 0, hSh11 ▸ hIm8 0⟩
  · have hc : s11.cores.get 1 = c1h := by
      rw [hcs11, Vec4.get_set_of_ne _ (by decide), hcs10, Vec4.get_set_same]
    exact ⟨hc ▸ htr1h, by rw [show laneCoreId 1 = 1 from rfl, hc, hpc1h]; cases v <;> decide,
      hSh11 ▸ hFifEq8 ▸ hF7 1, hSh11 ▸ hIm8 1⟩
  · have hc : s11.cores.get 2 = c2h := hcs11 ▸ Vec4.get_set_same _ _ _
    exact ⟨hc ▸ htr2h, by rw [show laneCoreId 2 = 2 from rfl, hc, hpc2h]; cases v <;> decide,
      hSh11 ▸ hFifEq8 ▸ hF7 2, hSh11 ▸ hIm8 2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
