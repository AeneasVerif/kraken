/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreePlusOneGhashMulti
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb `3+1` Joint `CoreFair` Liveness & Constructive Non-Vacuity Witness
(`MlKem3Prod.ThreePlusOneGhash`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

private theorem schedTrace_eq_runTrace_pref (sys0 : BioSystem) (sched : Nat → BioEvent) (i : Nat) :
    schedTrace sys0 sched i = runTrace sys0 ((List.range i).map sched) := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [schedTrace, List.range_succ, List.map_append, List.map_singleton, ih]
    rw [runTrace_append]
    rfl

private theorem project3_pref_length (sched : Nat → BioEvent)
    (hSched : ∀ i, IsMlKem3GhashEvent (sched i)) (i : Nat) :
    (project3 ((List.range i).map sched)).length = countCore3Steps sched i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, countCore3Steps]
    unfold project3
    rw [List.filter_append, List.length_append]
    change (project3 ((List.range k).map sched)).length + _ = _
    rw [ih]
    cases hE : sched k with
    | coreStep cid _ =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 3, _ => simp [isEvent3]
      | 0, _ | 1, _ | 2, _ => simp [isEvent3]
    | pinChange _ => simp [isEvent3]
    | _ =>
      have hk := hSched k
      rw [hE] at hk
      exact hk.elim

private theorem extractCore3Clks_append (l₁ l₂ : List BioEvent) :
    extractCore3Clks (l₁ ++ l₂) = extractCore3Clks l₁ ++ extractCore3Clks l₂ := by
  induction l₁ with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | coreStep cid _ =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 3, _ => simp [extractCore3Clks, ih]
      | 0, _ | 1, _ | 2, _ => simp [extractCore3Clks, ih]
    | _ => simp [extractCore3Clks, ih]

private theorem ghashStepRank_mono (steps : Nat) (sched : Nat → BioEvent) (i : Nat) :
    ghashStepRank steps sched (i + 1) ≤ ghashStepRank steps sched i := by
  simp only [ghashStepRank, countCore3Steps]
  split <;> omega

private theorem ghashStepRank_exact_hit (steps : Nat) (sched : Nat → BioEvent)
    (hFair : ActiveCoresFair sched 0b1111#4) :
    ∃ j, countCore3Steps sched j = steps ∧ ∀ i < j, countCore3Steps sched i < steps := by
  have hL3 : BioLeadsTo (fun _ => True) (fun i => ghashStepRank steps sched i = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (ghashStepRank steps sched)
      (fun c i => c = 3 ∧ 0 < ghashStepRank steps sched i)
      (allCoresFair_of_active15 hFair) (ghashStepRank_mono steps sched)
      (fun i hp => ⟨3, rfl, hp⟩) (fun c i ⟨hc, hp⟩ heq => ⟨hc, heq ▸ hp⟩)
      (fun c i clk ⟨hc, hp⟩ hsk => by
        subst hc
        simp only [ghashStepRank, countCore3Steps, hsk] at hp ⊢
        omega)
  obtain ⟨j', _, hj'⟩ := hL3 0 trivial
  suffices hR : ∀ n, steps ≤ countCore3Steps sched n →
      ∃ j, countCore3Steps sched j = steps ∧ ∀ i < j, countCore3Steps sched i < steps from
    hR j' (by
      simp only [ghashStepRank] at hj'
      omega)
  intro n
  induction n with
  | zero =>
    intro hGe
    refine ⟨0, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp [countCore3Steps] at hGe ⊢
    omega
  | succ k ih =>
    intro hGe
    by_cases hk : steps ≤ countCore3Steps sched k
    · exact ih hk
    · have hinc : countCore3Steps sched (k + 1) ≤ countCore3Steps sched k + 1 := by
        simp only [countCore3Steps]
        split <;> omega
      have hMonoC : ∀ a b, a ≤ b → countCore3Steps sched a ≤ countCore3Steps sched b := by
        intro a b hab
        induction hab with
        | refl => exact Nat.le_refl _
        | step _ ih' =>
          simp only [countCore3Steps]
          split <;> omega
      exact ⟨k + 1, by omega, fun i hi =>
        Nat.lt_of_le_of_lt (hMonoC i k (by omega)) (Nat.lt_of_not_ge hk)⟩

/-- **Joint `3+1` `ActiveCoresFair` Boot-to-Ready Liveness:**
Starting all 4 cores from hardware reset (`MlKem3BootClusterInv` on Cores `0..2`, `_start` at
`pc = 0#32` on Core `3` with idle mailbox `ghashMbCmd = 0#32`), under ANY infinite interleaved
`MlKem3Prod ⊗ Ghash` schedule `sched` satisfying `ActiveCoresFair sched 0b1111#4`, Cluster `012`
satisfies `BioLeadsTo MlKem3ClusterAtLoop`, Core `3` reaches `GhashCore3PollReady`, AND there
exists a joint trace point `j` where BOTH Cluster `012` is at `MlKem3ClusterAtLoop` AND Core `3`
is in `GhashCore3IdleDone`! -/
theorem mlkem3prod_ghash_boot_joint_coreFair_liveness
    {sys0 : BioSystem}
    (hBoot0 : MlKem3BootClusterInv sys0)
    (hen3 : sys0.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hnt3 : (sys0.cores.get 3).trapped = false)
    (hnp3 : (sys0.cores.get 3).pendingWb = none)
    (hpc3 : (sys0.cores.get 3).pc = 0#32)
    (him3 : GhashImemOk sys0.shared.imems)
    (hcfg : Ifram0Window0Ok sys0.shared.filter)
    (hCmd0 : ghashMbCmd sys0.shared = 0#32)
    (sched : Nat → BioEvent)
    (hSched : ∀ i, IsMlKem3GhashEvent (sched i))
    (hFair : ActiveCoresFair sched 0b1111#4) :
    let tr := schedTrace sys0 sched
    BioLeadsTo (fun _ => True) (fun i =>
      ∃ st0 polyAs vecBufs, MlKem3ClusterAtLoop (tr i) 0 st0 polyAs vecBufs) ∧
    (∃ j3 : Nat,
      ghashStepRank ghashBootSteps sched j3 = 0 ∧
      GhashCore3PollReady ((tr j3).cores.get 3) (tr j3).shared 0#32 0#32 ∧
      MlKem3BootClusterInv (tr j3)) ∧
    (∃ j : Nat,
      (∃ st0 polyAs vecBufs, MlKem3ClusterAtLoop (tr j) 0 st0 polyAs vecBufs) ∧
      ghashStepRank ghashBootSteps sched j = 0 ∧
      GhashCore3IdleDone ((tr j).cores.get 3) (tr j).shared) := by
  let tr := schedTrace sys0 sched
  let pref : Nat → List BioEvent := fun i => (List.range i).map sched
  have hTrEq : ∀ i, tr i = runTrace sys0 (pref i) := schedTrace_eq_runTrace_pref sys0 sched
  have hPrefEvs : ∀ i, ∀ ev ∈ pref i, IsMlKem3GhashEvent ev := fun i ev hev => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hev
    exact hSched m
  have hClksLen : ∀ i, (extractCore3Clks (pref i)).length = countCore3Steps sched i := fun i =>
    (extractCore3Clks_len_eq_project3 (pref i) (hPrefEvs i)).trans
      (project3_pref_length sched hSched i)
  have hFairAll : AllCoresFair sched := allCoresFair_of_active15 hFair
  have hMono3 : ∀ i, ghashStepRank ghashBootSteps sched (i + 1) ≤
      ghashStepRank ghashBootSteps sched i := ghashStepRank_mono ghashBootSteps sched
  obtain ⟨j3, hj3Eq, hj3Min⟩ := ghashStepRank_exact_hit ghashBootSteps sched hFair
  obtain ⟨cB, shB, hExB, hPollB, hExtB⟩ :=
    ghash_core3_boot_exec (extractCore3Clks (pref j3))
      ((hClksLen j3).trans (hj3Eq.trans bootPcs_length.symm))
      hnt3 hnp3 hpc3 him3 hcfg
  obtain ⟨_, _, hBootJ3, hc3J3, _, him3J3, _, hextJ3, hfltJ3⟩ :=
    mlkem3prod_ghash_trace_projection hBoot0 hen3 hdisj (hPrefEvs j3) hExB ghash_bootPcs_valid
  rw [← hTrEq j3] at hBootJ3 hc3J3 him3J3 hextJ3 hfltJ3
  have hPollJ3 : GhashCore3PollReady ((tr j3).cores.get 3) (tr j3).shared 0#32 0#32 := by
    rcases hPollB with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨hc3J3 ▸ h1, hc3J3 ▸ h2, hc3J3 ▸ h3, hc3J3 ▸ h4,
      fun i hi => him3J3 ▸ h5 i hi, hfltJ3 ▸ h6,
      by simpa [ghashSramWord, sramOfShared, him3J3] using h7,
      by simpa [ghashSramWord, sramOfShared, him3J3] using h8⟩
  have hCmdJ3 : ghashMbCmd (tr j3).shared = 0#32 := by
    have hW := hExtB ((0x50000004#32).extractLsb' 2 30) (by decide)
    simpa [ghashMbCmd, hextJ3] using hW.trans hCmd0
  have hIdleJ3 : GhashCore3IdleDone ((tr j3).cores.get 3) (tr j3).shared := by
    rcases hPollJ3 with ⟨h1, h2, h3, h4, h5, h6, _, h8⟩
    exact ⟨h1, h2, h4, h5, h6, h8.trans hCmdJ3.symm, .inl h3⟩
  have hClksPrefTake : ∀ i ≤ j3,
      extractCore3Clks (pref i) = (extractCore3Clks (pref j3)).take (countCore3Steps sched i) := by
    intro i hi
    have hSp : pref j3 = pref i ++ ((List.range (j3 - i)).map fun d => sched (i + d)) := by
      have hRng : List.range j3 = List.range i ++ (List.range (j3 - i)).map (i + ·) := by
        have hEq : i + (j3 - i) = j3 := Nat.add_sub_cancel' hi
        rw [← hEq, List.range_add]
        simp [Nat.add_sub_cancel_left]
      simp only [pref, hRng, List.map_append, List.map_map]
      rfl
    rw [hSp, extractCore3Clks_append, List.take_append_of_le_length (by
        rw [hClksLen i]
        exact Nat.le_refl _),
      List.take_of_length_le (by
          rw [hClksLen i]
          exact Nat.le_refl _)]
  have hClkAtJ3 : ∀ (i : Nat) (hi : i < j3) (clk : BitVec 30), sched i = .coreStep 3 clk →
      (extractCore3Clks (pref j3))[countCore3Steps sched i]'(by
        rw [hClksLen j3, hj3Eq]
        exact hj3Min i hi) = clk := by
    intro i hi clk hE
    have h1 := hClksPrefTake (i + 1) hi
    have h2 : extractCore3Clks (pref (i + 1)) = extractCore3Clks (pref i) ++ [clk] := by
      simp [pref, List.range_succ, List.map_append, extractCore3Clks_append, hE, extractCore3Clks]
    have h3 : countCore3Steps sched (i + 1) = countCore3Steps sched i + 1 := by
      simp [countCore3Steps, hE]
    have hlt : countCore3Steps sched i < (extractCore3Clks (pref j3)).length := by
      rw [hClksLen j3, hj3Eq]
      exact hj3Min i hi
    rw [h2, h3, List.take_succ_eq_append_getElem hlt, ← hClksPrefTake i (Nat.le_of_lt hi)] at h1
    exact (List.cons.inj (List.append_cancel_left h1)).1.symm
  have hInvAll : ∀ i,
      MlKem3BootClusterInv (tr i) ∧ (tr i).coreEnabled.get 3 = true ∧
      FifoEventsDisjointFrom3 (tr i).shared.fifoEvents ∧
      ((tr i).cores.get 3).pendingWb = none ∧
      GhashCore3ImemLoaded (tr i).shared.imems ∧
      ((tr i).cores.get 3).pc.toNat ∈ ghashValidPcs ∧
      (i < j3 →
        let k := countCore3Steps sched i
        let (ck, shk) := bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
          (nonQuantumEnvs ((extractCore3Clks (pref j3)).take k))
        (tr i).cores.get 3 = ck ∧ (tr i).shared.imems.get 3 = shk.imems.get 3 ∧
        (tr i).shared.fifos.get 3 = shk.fifos.get 3 ∧
        (tr i).shared.extMem = shk.extMem ∧ (tr i).shared.filter = shk.filter) ∧
      (j3 ≤ i → GhashCore3IdleDone ((tr i).cores.get 3) (tr i).shared) := by
    intro i
    induction i with
    | zero =>
      refine ⟨hBoot0, hen3, hdisj, hnp3, him3, (by
        simp only [tr, schedTrace, hpc3]
        decide +kernel),
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h0 => ?_⟩
      have hj0 : j3 = 0 := by omega
      subst hj0
      exact hIdleJ3
    | succ m ih =>
      obtain ⟨hBm, hEnm, hDm, hNpm, hImm, hPcm, hPreM, hPostM⟩ := ih
      have hStepNext :
          MlKem3BootClusterInv (tr (m + 1)) ∧ (tr (m + 1)).coreEnabled.get 3 = true ∧
          FifoEventsDisjointFrom3 (tr (m + 1)).shared.fifoEvents ∧
          (isEvent3 (sched m) = false → StateEq3 (tr m) (tr (m + 1))) := by
        cases hS : sched m with
        | coreStep cid clk =>
          by_cases hc3 : cid = 3
          · subst hc3
            obtain ⟨_, hFr0, he', _, _, _⟩ :=
              ghash_stepCore3_frame_congr clk (.refl (tr m)) hNpm hImm hPcm
            exact ⟨by simpa [tr, schedTrace, hS] using mlkem3BootClusterInv_eq012 hFr0 hBm,
              by simpa [tr, schedTrace, hS] using he'.trans hEnm,
              by simpa [tr, schedTrace, hS] using (hFr0.2.2.2.2.2 ▸ hDm),
              fun h => by simp [isEvent3] at h⟩
          · have hStep0 := mlkem3BootCluster_step_core012 hc3 clk hBm
            obtain ⟨_, hFr3, he', hd', _, _, _⟩ :=
              stepSystem_event012_frame_congr (en3 := true) (ev := .coreStep cid clk)
                (bne_iff_ne.mpr hc3) (.refl (tr m)) hEnm hDm
                (fun cid' _ hEq => by
                  injection hEq with h1 _
                  subst h1
                  exact hStep0.1)
            exact ⟨by simpa [tr, schedTrace, hS] using hStep0.2.2.1,
              by simpa [tr, schedTrace, hS] using he',
              by simpa [tr, schedTrace, hS] using hd',
              fun _ => by simpa [tr, schedTrace, hS] using hFr3⟩
        | pinChange p =>
          have hV := stepSystem_pinChange_viewEq (tr m) p
          have hFr0 := stateEq012_of_viewEq hV
          have hFr3 := stateEq3_of_viewEq hV
          exact ⟨by simpa [tr, schedTrace, hS] using mlkem3BootClusterInv_eq012 hFr0 hBm,
            by simpa [tr, schedTrace, hS] using hFr3.2.1.symm.trans hEnm,
            by simpa [tr, schedTrace, hS] using (hFr0.2.2.2.2.2 ▸ hDm),
            fun _ => by simpa [tr, schedTrace, hS] using hFr3⟩
        | _ =>
          have hm := hSched m
          rw [hS] at hm
          exact hm.elim
      have hPre1 : m + 1 < j3 →
          let k := countCore3Steps sched (m + 1)
          let (ck, shk) := bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
            (nonQuantumEnvs ((extractCore3Clks (pref j3)).take k))
          (tr (m + 1)).cores.get 3 = ck ∧ (tr (m + 1)).shared.imems.get 3 = shk.imems.get 3 ∧
          (tr (m + 1)).shared.fifos.get 3 = shk.fifos.get 3 ∧
          (tr (m + 1)).shared.extMem = shk.extMem ∧ (tr (m + 1)).shared.filter = shk.filter := by
        intro hlt1
        have hltM : m < j3 := by omega
        cases hS : sched m with
        | coreStep cid clk =>
          by_cases hc3 : cid = 3
          · subst hc3
            have hklt : countCore3Steps sched m < (extractCore3Clks (pref j3)).length := by
              rw [hClksLen j3, hj3Eq]
              exact hj3Min m hltM
            have hClkAt := hClkAtJ3 m hltM clk hS
            have hP := hPreM hltM
            dsimp only at hP
            rcases hRunK : bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
                (nonQuantumEnvs ((extractCore3Clks (pref j3)).take (countCore3Steps sched m))) with
              ⟨ck, shk⟩
            rw [hRunK] at hP
            have hCnt : countCore3Steps sched (m + 1) = countCore3Steps sched m + 1 := by
              simp [countCore3Steps, hS]
            dsimp only
            rw [hCnt, List.take_succ_eq_append_getElem hklt, hClkAt,
              show nonQuantumEnvs
                  ((extractCore3Clks (pref j3)).take (countCore3Steps sched m) ++ [clk]) =
                nonQuantumEnvs ((extractCore3Clks (pref j3)).take (countCore3Steps sched m)) ++
                  [{ quantum := false, clkCount := clk }] from by simp [nonQuantumEnvs],
              bioCoreSteps_append, hRunK]
            dsimp only [bioCoreSteps]
            have hEqK : StateEq3 (tr m)
                { tr m with cores := (tr m).cores.set 3 ck, shared := shk } :=
              ⟨by simp [Vec4.get_set_same, hP.1], rfl, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
            obtain ⟨hEq3', _, _, _, _, _⟩ := ghash_stepCore3_frame_congr clk hEqK hNpm hImm hPcm
            have hStEq : (stepSystem { tr m with cores := (tr m).cores.set 3 ck, shared := shk }
                (.coreStep 3 clk)).1.cores.get 3 =
                  (stepCore 3 ck shk { quantum := false, clkCount := clk }).1 ∧
                (stepSystem { tr m with cores := (tr m).cores.set 3 ck, shared := shk }
                  (.coreStep 3 clk)).1.shared =
                  (stepCore 3 ck shk { quantum := false, clkCount := clk }).2.1 := by
              simp [stepSystem, hEnm, Vec4.get_set_same]
            simp only [tr, schedTrace, hS]
            exact ⟨hEq3'.1.trans hStEq.1,
              hEq3'.2.2.1.trans (congrArg (fun sh => sh.imems.get 3) hStEq.2),
              hEq3'.2.2.2.1.trans (congrArg (fun sh => sh.fifos.get 3) hStEq.2),
              hEq3'.2.2.2.2.1.trans (congrArg BioSharedState.extMem hStEq.2),
              hEq3'.2.2.2.2.2.trans (congrArg BioSharedState.filter hStEq.2)⟩
          · have hFr3 := hStepNext.2.2.2 (by
              rw [hS]
              exact beq_eq_false_iff_ne.mpr hc3)
            have hCnt : countCore3Steps sched (m + 1) = countCore3Steps sched m := by
              have h4 : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
                rcases cid with ⟨n, hn⟩
                match n, hn with
                | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
                | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))
              rcases h4 with rfl | rfl | rfl | rfl
              · simp [countCore3Steps, hS]
              · simp [countCore3Steps, hS]
              · simp [countCore3Steps, hS]
              · exact absurd rfl hc3
            rw [hCnt]
            have hP := hPreM hltM
            rcases bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
                (nonQuantumEnvs ((extractCore3Clks (pref j3)).take (countCore3Steps sched m))) with
              ⟨ck, shk⟩
            exact ⟨hFr3.1.symm.trans hP.1, hFr3.2.2.1.symm.trans hP.2.1,
              hFr3.2.2.2.1.symm.trans hP.2.2.1, hFr3.2.2.2.2.1.symm.trans hP.2.2.2.1,
              hFr3.2.2.2.2.2.symm.trans hP.2.2.2.2⟩
        | pinChange _ =>
          have hFr3 := hStepNext.2.2.2 (by
              rw [hS]
              rfl)
          have hCnt : countCore3Steps sched (m + 1) = countCore3Steps sched m := by
            simp [countCore3Steps, hS]
          rw [hCnt]
          have hP := hPreM hltM
          rcases bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
              (nonQuantumEnvs ((extractCore3Clks (pref j3)).take (countCore3Steps sched m))) with
            ⟨ck, shk⟩
          exact ⟨hFr3.1.symm.trans hP.1, hFr3.2.2.1.symm.trans hP.2.1,
            hFr3.2.2.2.1.symm.trans hP.2.2.1, hFr3.2.2.2.2.1.symm.trans hP.2.2.2.1,
            hFr3.2.2.2.2.2.symm.trans hP.2.2.2.2⟩
        | _ =>
          have hm := hSched m
          rw [hS] at hm
          exact hm.elim
      have hPost1 : j3 ≤ m + 1 →
          GhashCore3IdleDone ((tr (m + 1)).cores.get 3) (tr (m + 1)).shared := by
        intro hge1
        by_cases hEqJ3 : m + 1 = j3
        · subst hEqJ3
          exact hIdleJ3
        · have hIdleM := hPostM (by omega)
          cases hS : sched m with
          | coreStep cid clk =>
            by_cases hc3 : cid = 3
            · subst hc3
              simpa [tr, schedTrace, hS, stepSystem, hEnm, Vec4.get_set_same] using
                (mlkem3Ghash_idle_poll_step clk hIdleM).1
            · exact mlkem3Ghash_idleDone_of_eq3
                (hStepNext.2.2.2 (by
                    rw [hS]
                    exact beq_eq_false_iff_ne.mpr hc3)) hIdleM
          | pinChange _ =>
            exact mlkem3Ghash_idleDone_of_eq3 (hStepNext.2.2.2 (by
                rw [hS]
                rfl)) hIdleM
          | _ =>
            have hm := hSched m
            rw [hS] at hm
            exact hm.elim
      have hC3Meta : ((tr (m + 1)).cores.get 3).pendingWb = none ∧
          GhashCore3ImemLoaded (tr (m + 1)).shared.imems ∧
          ((tr (m + 1)).cores.get 3).pc.toNat ∈ ghashValidPcs := by
        by_cases hlt1 : m + 1 < j3
        · have hklt : countCore3Steps sched (m + 1) < (extractCore3Clks (pref j3)).length := by
            rw [hClksLen j3, hj3Eq]
            exact hj3Min (m + 1) hlt1
          have hSafe := hExB.prefix_safe _ hklt
          have hPcAt := hExB.pcs_at _ hklt
          have hP := hPre1 hlt1
          dsimp only at hP
          rcases hRunK : bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
              (nonQuantumEnvs
                ((extractCore3Clks (pref j3)).take (countCore3Steps sched (m + 1)))) with
            ⟨ck, shk⟩
          rw [hRunK] at hP hSafe hPcAt
          exact ⟨hP.1 ▸ hSafe.2.1, fun idx hidx => by
            rw [hP.2.1]
            exact hSafe.2.2.2.2.2.1 idx hidx,
            hP.1 ▸ hPcAt ▸ ghash_bootPcs_valid _ (List.getElem_mem (hExB.pcs_len.symm ▸ hklt))⟩
        · have hi := hPost1 (by omega)
          exact ⟨hi.2.1, hi.2.2.2.1, mlkem3Ghash_idle_validPc hi⟩
      exact ⟨hStepNext.1, hStepNext.2.1, hStepNext.2.2.1,
        hC3Meta.1, hC3Meta.2.1, hC3Meta.2.2, hPre1, hPost1⟩
  have hNoninc0 : ∀ i,
      mlkem3BootClusterRank (tr (i + 1)) ≤ mlkem3BootClusterRank (tr i) := fun i => by
    cases hS : sched i with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        have hI := hInvAll i
        obtain ⟨_, hFr0, _, _, _, _⟩ :=
          ghash_stepCore3_frame_congr clk (.refl (tr i)) hI.2.2.2.1 hI.2.2.2.2.1 hI.2.2.2.2.2.1
        simp only [tr, schedTrace, hS]
        rw [← mlkem3BootClusterRank_eq012 hFr0]
        exact Nat.le_refl _
      · simp only [tr, schedTrace, hS]
        exact (mlkem3BootCluster_step_core012 hc3 clk (hInvAll i).1).2.2.2.2.1
    | pinChange p =>
      have hFr0 := stateEq012_of_viewEq (stepSystem_pinChange_viewEq (tr i) p)
      simp only [tr, schedTrace, hS]
      rw [← mlkem3BootClusterRank_eq012 hFr0]
      exact Nat.le_refl _
    | _ =>
      have hi := hSched i
      rw [hS] at hi
      exact hi.elim
  have hL0 : BioLeadsTo (fun _ => True) (fun i => mlkem3BootClusterRank (tr i) = 0) := by
    refine coreFair_leadsTo_of_kahn_progress sched (fun i => mlkem3BootClusterRank (tr i))
      (fun cid i => cid ≠ 3 ∧ ((tr i).cores.get cid).pc ≠ 0x20#32) hFairAll hNoninc0 ?_ ?_ ?_
    · intro i hpos
      have hne : (((tr i).cores.get 0).pc ≠ 0x20#32) ∨ (((tr i).cores.get 1).pc ≠ 0x20#32) ∨
          (((tr i).cores.get 2).pc ≠ 0x20#32) :=
        Classical.byContradiction fun hall => by
          simp only [not_or, Classical.not_not] at hall
          simp [mlkem3BootClusterRank, mlkem3BootPcRank, hall.1, hall.2.1, hall.2.2] at hpos
      rcases hne with h0 | h1 | h2
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
    · intro cid i ⟨hc3, hne20⟩ hEqRk
      refine ⟨hc3, ?_⟩
      cases hS : sched i with
      | coreStep cid' clk =>
        by_cases h3' : cid' = 3
        · subst h3'
          have hI := hInvAll i
          obtain ⟨_, hFr0, _, _, _, _⟩ :=
            ghash_stepCore3_frame_congr clk (.refl (tr i)) hI.2.2.2.1 hI.2.2.2.2.1 hI.2.2.2.2.2.1
          simp only [tr, schedTrace, hS]
          rw [← hFr0.1 cid hc3]
          exact hne20
        · by_cases hEqC : cid' = cid
          · subst hEqC
            have hLt := (mlkem3BootCluster_step_core012 hc3 clk (hInvAll i).1).2.2.2.2.2.1 hne20
            change mlkem3BootClusterRank (stepSystem (tr i) (sched i)).1 =
              mlkem3BootClusterRank (tr i) at hEqRk
            rw [hS] at hEqRk
            omega
          · simp only [tr, schedTrace, hS]
            rw [(mlkem3BootCluster_step_core012 h3' clk (hInvAll i).1).2.2.2.2.2.2.2.2 cid
              (Ne.symm hEqC)]
            exact hne20
      | pinChange p =>
        have hFr0 := stateEq012_of_viewEq (stepSystem_pinChange_viewEq (tr i) p)
        simp only [tr, schedTrace, hS]
        rw [← hFr0.1 cid hc3]
        exact hne20
      | _ =>
        have hi := hSched i
        rw [hS] at hi
        exact hi.elim
    · intro cid i clk ⟨hc3, hne20⟩ hsk
      simp only [tr, schedTrace, hsk]
      exact (mlkem3BootCluster_step_core012 hc3 clk (hInvAll i).1).2.2.2.2.2.1 hne20
  have hDone0 : BioLeadsTo (fun _ => True) (fun i =>
      ∃ st0 polyAs vecBufs, MlKem3ClusterAtLoop (tr i) 0 st0 polyAs vecBufs) :=
    hL0.mono (fun _ h => h) (fun i hz => mlkem3AtLoop_of_boot_rank_zero (hInvAll i).1 hz)
  obtain ⟨jJoint, hj3Le, hRkJoint⟩ := hL0 j3 trivial
  have hRk3Joint : ghashStepRank ghashBootSteps sched jJoint = 0 := by
    have hMono : ∀ a b, a ≤ b →
        ghashStepRank ghashBootSteps sched b ≤ ghashStepRank ghashBootSteps sched a := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | step _ ih' => exact Nat.le_trans (hMono3 _) ih'
    have h0 : ghashStepRank ghashBootSteps sched j3 = 0 := by simp [ghashStepRank, hj3Eq]
    have hle := hMono j3 jJoint hj3Le
    omega
  exact ⟨hDone0, ⟨j3, by simp [ghashStepRank, hj3Eq], hPollJ3, hBootJ3⟩,
    ⟨jJoint, mlkem3AtLoop_of_boot_rank_zero (hInvAll jJoint).1 hRkJoint,
      hRk3Joint, (hInvAll jJoint).2.2.2.2.2.2.2 hj3Le⟩⟩

/-- **Active GHASH Job (`GhashUpdate` / `GhashOneShot`) `CoreFair` Liveness:**
Under ANY infinite `ActiveCoresFair sched 0b1111#4` schedule interleaving `MlKem3Prod` Cores `0..2`
with Core `3` executing an arbitrary `N`-block NIST SP 800-38D GHASH job (`1 ≤ N < 8192`), Core `3`
reaches exact completion (`GhashCore3PollReady`, `GhashCore3KeyInstalled`,
`ghashMbTagY = ghashBlocksAcc h y0 blocks`, `ghashMbAck = ghashMbCmd`) while preserving
`MlKem3BootClusterInv` on Cores `0..2`! -/
theorem mlkem3prod_ghash_job_coreFair_liveness
    {sys0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
    {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (hBoot0 : MlKem3BootClusterInv sys0)
    (hen3 : sys0.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hPoll : GhashCore3PollReady (sys0.cores.get 3) sys0.shared jobs lastAck)
    (hNew : ghashMbCmd sys0.shared ≠ lastAck)
    (hOp : ghashMbBody sys0.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sys0.shared ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sys0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sys0.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sys0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sys0.shared.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks sys0.shared dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey sys0.shared = h
      else GhashCore3KeyInstalled sys0.shared h)
    (sched : Nat → BioEvent)
    (hSched : ∀ i, IsMlKem3GhashEvent (sched i))
    (hFair : ActiveCoresFair sched 0b1111#4) :
    let tr := schedTrace sys0 sched
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY sys0.shared
    ∃ j : Nat,
      ghashStepRank steps sched j = 0 ∧
      MlKem3BootClusterInv (tr j) ∧
      GhashCore3PollReady ((tr j).cores.get 3) (tr j).shared
        (jobs + 1#32) (ghashMbCmd sys0.shared) ∧
      GhashCore3KeyInstalled (tr j).shared h ∧
      ghashMbTagY (tr j).shared = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck (tr j).shared = ghashMbCmd sys0.shared := by
  let tr := schedTrace sys0 sched
  let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
               else ghashUpdateSteps blocks.length resetY
  let pref : Nat → List BioEvent := fun i => (List.range i).map sched
  have hTrEq : ∀ i, tr i = runTrace sys0 (pref i) := schedTrace_eq_runTrace_pref sys0 sched
  obtain ⟨j, hjEq, _⟩ := ghashStepRank_exact_hit steps sched hFair
  have hRes := mlkem3prod_ghash_interleaved_exec (pref j) hRelImp hBoot0 hen3 hdisj
    hPoll hNew hOp hPtr hNum hFlg0 hFlg1 hBuf hDmaMem hKeyCond
    (fun ev hev => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hev
      exact hSched m)
    ((project3_pref_length sched hSched j).trans hjEq)
  rw [← hTrEq j] at hRes
  exact ⟨j, by simp [ghashStepRank, hjEq, steps], hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1,
    hRes.2.2.2.2.2.1, hRes.2.2.2.2.2.2⟩

/-! ## 3. Concrete Constructive Non-Vacuity Witness (`MlKem3Prod ⊗ Ghash`) -/

/-- Protected external memory word index (`0x6000_0000 >> 2`), strictly outside IFRAM0 Window 0
(`0x5000_0000..0x5001_F000`) and both BDMA gutters (`periGutter = 0x5000_004C`, `memGutter = 0`). -/
noncomputable def mlkem3GhashProtectedWidx : BitVec 30 := (0x60000000#32).extractLsb' 2 30

/-- **Constructive Non-Vacuity Witness (`mlkem3prod_ghash_3plus1_witness`):**
Explicitly constructs a live `3+1` `BioSystem` holding `k4_mlkem3_768_prod_c{0,1,2}` on Cores
`0..2` (`MlKem3ClusterResetReady`), `ghash_shoup22_dma_c3` on Core `3` (`GhashImemOk`),
`Ifram0Window0Ok` filter with NIST SP 800-38D TC2 mailbox + DMA buffer, a `FilterProtectsWord`
external address `mlkem3GhashProtectedWidx`, and valid `qPicoRv32` reset states — certifying
every precondition of all `MlKem3Prod` and `MlKem3Prod ⊗ Ghash` headlines is jointly satisfiable! -/
theorem mlkem3prod_ghash_3plus1_witness :
    ∃ (sys0 : BioSystem) (q0 : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In),
      MlKem3ClusterResetReady sys0 ∧
      MlKem3BootClusterInv sys0 ∧
      sys0.coreEnabled.get 3 = true ∧
      FifoEventsDisjointFrom3 sys0.shared.fifoEvents ∧
      (sys0.cores.get 3).trapped = false ∧
      (sys0.cores.get 3).pendingWb = none ∧
      (sys0.cores.get 3).pc = 0#32 ∧
      GhashImemOk sys0.shared.imems ∧
      Ifram0Window0Ok sys0.shared.filter ∧
      FilterProtectsWord sys0.shared.filter mlkem3GhashProtectedWidx ∧
      ghashMbCmd sys0.shared = 1#32 ∧
      ghashMbAck sys0.shared = 0#32 ∧
      ghashMbBody sys0.shared ⟨0, by decide⟩ = 3#32 ∧
      ghashMbBody sys0.shared ⟨2, by decide⟩ = 0x50000080#32 ∧
      ghashMbBody sys0.shared ⟨3, by decide⟩ = 2#32 ∧
      (ghashMbBody sys0.shared ⟨4, by decide⟩).getLsbD 0 = true ∧
      (ghashMbBody sys0.shared ⟨4, by decide⟩).getLsbD 1 = true ∧
      ghashMbHKey sys0.shared = words4ToGhashBlock katTc2H ∧
      GhashDmaBufOk sys0.shared.filter 0x50000080#32
        (katTc2Blocks.map words4ToGhashBlock).length ∧
      GhashExtHasBlocks sys0.shared 0x50000080#32
        (katTc2Blocks.map words4ToGhashBlock) ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 := by
  obtain ⟨c3, sh3, hnt3, hnp3, hpc3, him3, hflt, hcmd, hack, hop, hptr, hnum,
    hf0, hf1, hhkey, hbuf, hdma⟩ := ghash_c3_init_exists
  let flt' : FilterConfig := { sh3.filter with memGutter := 0#32 }
  let sh3' : BioSharedState := { sh3 with eventBits := 0#24, fifoEvents := {}, filter := flt' }
  let baseSys : BioSystem :=
    { cores := (Vec4.replicate {}).set 3 c3
      coreEnabled := ⟨false, false, false, true⟩
      shared := sh3' }
  let sys0 := runTrace baseSys mlkem3HostReloadEvs
  obtain ⟨hEq3, hBootFn, _, hfe, hResetFn⟩ :=
    mlkem3prod_hostReload_preserves_ghash baseSys rfl
  have hBoot : MlKem3BootClusterInv sys0 := hBootFn fifoEventsDisjointFrom3_default
  have hReset : MlKem3ClusterResetReady sys0 := hResetFn rfl rfl
  have hFlt' : Ifram0Window0Ok flt' := hflt
  have hProt : FilterProtectsWord flt' mlkem3GhashProtectedWidx := by
    rcases hflt with ⟨hdis, hb0, _, hhi, hr1, hr2, hr3, hpg⟩
    refine ⟨hdis, ?_, mlkem3Ghash_filterRangeMatches_zero_len _ _ hr1,
      mlkem3Ghash_filterRangeMatches_zero_len _ _ hr2,
      mlkem3Ghash_filterRangeMatches_zero_len _ _ hr3, ?_, ?_⟩
    · rw [show mlkem3GhashProtectedWidx.extractLsb' 10 20 = 0x60000#20 by decide]
      exact mlkem3Ghash_filterRangeMatches_r0_60000 hb0 hhi
    · rw [hpg]
      decide
    · change mlkem3GhashProtectedWidx ≠ (0#32).extractLsb' 2 30
      decide
  have hBuf' : GhashDmaBufOk flt' 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock).length := hbuf
  let q0 : PicoRv32State := witnessQ0
  let core0 : BioCoreState := { regs := absBioRegs q0.cpuregs.regs }
  have hExt : sys0.shared.extMem = sh3.extMem := hEq3.2.2.2.2.1.symm
  refine ⟨sys0, q0, core0, witnessRstInp, hReset, hBoot, hEq3.2.1.symm,
    hfe ▸ fifoEventsDisjointFrom3_default,
    (by
      rw [← hEq3.1]
      simpa [baseSys, Vec4.get_set_same] using hnt3),
    (by
      rw [← hEq3.1]
      simpa [baseSys, Vec4.get_set_same] using hnp3),
    (by
      rw [← hEq3.1]
      simpa [baseSys, Vec4.get_set_same] using hpc3),
    fun i hi => hEq3.2.2.1 ▸ him3 i hi,
    hEq3.2.2.2.2.2 ▸ hFlt', hEq3.2.2.2.2.2 ▸ hProt,
    by simpa [ghashMbCmd, hExt] using hcmd,
    by simpa [ghashMbAck, hExt] using hack,
    by simpa [ghashMbBody, hExt] using hop,
    by simpa [ghashMbBody, hExt] using hptr,
    by simpa [ghashMbBody, hExt] using hnum,
    by simpa [ghashMbBody, hExt] using hf0,
    by simpa [ghashMbBody, hExt] using hf1,
    by simpa [ghashMbHKey, ghashMbBody, hExt] using hhkey,
    hEq3.2.2.2.2.2 ▸ hBuf',
    fun i hi => by simpa [hExt] using hdma i hi,
    rfl, ⟨by decide, by decide⟩, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
