/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreeCoreBootStep
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesExec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 3-Core Boot `CoreFair` Liveness, Universal PC-Trace CT & `qPicoRv32` Lift
(`MlKem3Prod.ThreeCoreLivenessRtl`)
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

theorem mlkem3BootCluster_step_core012 {s : BioSystem} {cid : CoreId} (hc3 : cid ≠ 3)
    (clk : BitVec 30) (hI : MlKem3BootClusterInv s) :
    let s' := (stepSystem s (.coreStep cid clk)).1
    Core012ConfinedAt cid (s.cores.get cid) s.shared ∧
    NoQuantumAccess cid (s.cores.get cid) s.shared ∧
    MlKem3BootClusterInv s' ∧
    StateEq3 s s' ∧
    mlkem3BootClusterRank s' ≤ mlkem3BootClusterRank s ∧
    ((s.cores.get cid).pc ≠ 0x20#32 → mlkem3BootClusterRank s' < mlkem3BootClusterRank s) ∧
    ((s.cores.get cid).pc = 0x20#32 → s' = s) ∧
    (s'.cores.get cid).pc = mlkem3BootNextPc (s.cores.get cid).pc ∧
    (∀ o : CoreId, o ≠ cid → s'.cores.get o = s.cores.get o) := by
  have hLane : ∃ c : MlKemLane, mlKemLaneCoreId c = cid := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact ⟨0, rfl⟩ | 1, _ => exact ⟨1, rfl⟩
    | 2, _ => exact ⟨2, rfl⟩ | 3, _ => exact absurd rfl hc3
  rcases hLane with ⟨c, rfl⟩
  have hEnC := hI.1 c
  obtain ⟨hConf, hNoQ, _, hInv', hDec, hIdle, hNxt, hFif, _, hFev, _, hExt, hFlt, _, hOthIm⟩ :=
    mlkem3BootCore_step c clk (hI.2.2.2 c) (fun _ => hI.2.1 c)
  have hSysEq : (stepSystem s (.coreStep (mlKemLaneCoreId c) clk)).1 =
      { s with
        cores := s.cores.set (mlKemLaneCoreId c)
          (stepCore (mlKemLaneCoreId c) (s.cores.get (mlKemLaneCoreId c)) s.shared
            { quantum := false, clkCount := clk }).1
        shared := (stepCore (mlKemLaneCoreId c) (s.cores.get (mlKemLaneCoreId c)) s.shared
            { quantum := false, clkCount := clk }).2.1 } := by
    simp [stepSystem, hEnC]
  have hLeSelf : mlkem3BootPcRank
      (stepCore (mlKemLaneCoreId c) (s.cores.get (mlKemLaneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).1.pc ≤
      mlkem3BootPcRank (s.cores.get (mlKemLaneCoreId c)).pc := by
    by_cases h20 : (s.cores.get (mlKemLaneCoreId c)).pc = 0x20#32
    · rw [(hIdle h20).1]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (hDec h20)
  refine ⟨hConf, hNoQ, ?_, ?_, ?_, ?_, ?_, ?_, fun o ho => ?_⟩
  · rw [hSysEq]
    refine ⟨hI.1, fun c' => hFif.symm ▸ hI.2.1 c', hFev.symm ▸ hI.2.2.1, fun c' => ?_⟩
    by_cases hcc : c' = c
    · subst hcc
      simpa [Vec4.get_set_same] using hInv'
    · have hne : mlKemLaneCoreId c' ≠ mlKemLaneCoreId c := mlKemLaneCoreId_ne hcc
      rw [Vec4.get_set_of_ne _ hne.symm]
      have himEq := hOthIm (mlKemLaneCoreId c') hne
      rcases hI.2.2.2 c' with ⟨him', hnt', hnp', hst'⟩
      refine ⟨himEq.symm ▸ him', hnt', hnp', ?_⟩
      have hr0 := bioReadWord32_of_imem_eq (mlKemLaneCoreId c') himEq spInit (by decide)
      have hr4 := bioReadWord32_of_imem_eq (mlKemLaneCoreId c') himEq (spInit + 4#32) (by decide)
      rcases hst' with h | h | h | h | h | h | h | h | h | ⟨a, b, d, e, f, g, h0⟩ |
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
  · rw [hSysEq]
    exact ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, (hOthIm 3 hc3.symm).symm,
      by rw [hFif], hExt.symm, hFlt.symm⟩
  · rw [hSysEq]
    unfold mlkem3BootClusterRank
    rcases mlKemLane_three_cases c with rfl | rfl | rfl
    · have hl : mlKemLaneCoreId 0 = 0 := rfl
      rw [hl] at hLeSelf ⊢
      rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
        Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
      omega
    · have hl : mlKemLaneCoreId 1 = 1 := rfl
      rw [hl] at hLeSelf ⊢
      rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)]
      omega
    · have hl : mlKemLaneCoreId 2 = 2 := rfl
      rw [hl] at hLeSelf ⊢
      rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1)]
      omega
  · intro hne20
    rw [hSysEq]
    unfold mlkem3BootClusterRank
    have hlt := hDec hne20
    rcases mlKemLane_three_cases c with rfl | rfl | rfl
    · have hl : mlKemLaneCoreId 0 = 0 := rfl
      rw [hl] at hlt ⊢
      rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
        Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
      omega
    · have hl : mlKemLaneCoreId 1 = 1 := rfl
      rw [hl] at hlt ⊢
      rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)]
      omega
    · have hl : mlKemLaneCoreId 2 = 2 := rfl
      rw [hl] at hlt ⊢
      rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1)]
      omega
  · intro h20
    rw [hSysEq]
    cases s with | mk cs en qe sh =>
      dsimp only at hIdle ⊢
      rw [(hIdle h20).1, (hIdle h20).2.1]
      congr 1
      cases cs
      rcases mlKemLane_three_cases c with rfl | rfl | rfl <;> rfl
  · rw [hSysEq, Vec4.get_set_same]
    exact hNxt
  · rw [hSysEq, Vec4.get_set_of_ne _ ho.symm]

/-- **Pure 3-Core `ActiveCoresFair` Liveness (`mlkem3_boot_coreFair_terminates`):**
Under ANY infinite `IsCryptoEnvBioEvent` schedule `evs` with Core `3` disabled and Cores `0..2`
scheduled fairly (`ActiveCoresFair evs 7#4`), ALL 3 `MlKem3Prod` cores provably reach
`MlKem3ClusterAtLoop` (`pc = 0x20`) via `CoreFairLiveness.fair_terminates_of_coreFair_done`! -/
theorem mlkem3_boot_coreFair_terminates (s0 : BioSystem) (tr : Nat → BioSystem)
    (evs : Nat → BioEvent)
    (hI0 : MlKem3BootClusterInv s0) (hDis3 : s0.coreEnabled.get 3 = false)
    (h0 : tr 0 = s0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 7#4) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ∃ st0 polyAs vecBufs, MlKem3ClusterAtLoop (tr i) 0 st0 polyAs vecBufs) := by
  let Inv : BioSystem → Prop := fun s => MlKem3BootClusterInv s ∧ s.coreEnabled.get 3 = false
  have hStepPres : ∀ s ev, Inv s → IsCryptoEnvBioEvent ev →
      Inv (stepSystem s ev).1 ∧
      mlkem3BootClusterRank (stepSystem s ev).1 ≤ mlkem3BootClusterRank s ∧
      ∀ c : MlKemLane, (s.cores.get (mlKemLaneCoreId c)).pc ≠ 0x20#32 →
        mlkem3BootClusterRank (stepSystem s ev).1 = mlkem3BootClusterRank s →
        ((stepSystem s ev).1.cores.get (mlKemLaneCoreId c)).pc ≠ 0x20#32 := by
    intro s ev ⟨hI, hd3⟩ hev
    cases ev with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        rw [stepSystem_coreStep_disabled_eq s 3 clk hd3]
        exact ⟨⟨hI, hd3⟩, Nat.le_refl _, fun _ h _ => h⟩
      · obtain ⟨_, _, hI', hSt3, hLe, hDec, _, _, hOth⟩ := mlkem3BootCluster_step_core012 hc3 clk hI
        refine ⟨⟨hI', hSt3.2.1.symm.trans hd3⟩, hLe, fun c hne hEq => ?_⟩
        by_cases hcc : mlKemLaneCoreId c = cid
        · rw [hcc] at hne
          have hlt := hDec hne
          omega
        · rw [hOth (mlKemLaneCoreId c) hcc]
          exact hne
    | pinChange p =>
      have hEq : StateEq012 s (stepSystem s (.pinChange p)).1 := by simp [stepSystem, StateEq012]
      exact ⟨⟨mlkem3BootClusterInv_eq012 hEq hI, hd3⟩,
        (mlkem3BootClusterRank_eq012 hEq).symm ▸ Nat.le_refl _,
        fun c hne _ => (hEq.1 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)) ▸ hne⟩
    | quantumTick mask clks =>
      have hNoQ : ∀ c : CoreId, s.coreEnabled.get c = true →
          NoQuantumAccess c (s.cores.get c) s.shared := fun c hen => by
        rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact (mlkem3BootCore_step 0 0#30 (hI.2.2.2 0) (fun _ => hI.2.1 0)).2.1
        | 1, _ => exact (mlkem3BootCore_step 1 0#30 (hI.2.2.2 1) (fun _ => hI.2.1 1)).2.1
        | 2, _ => exact (mlkem3BootCore_step 2 0#30 (hI.2.2.2 2) (fun _ => hI.2.1 2)).2.1
        | 3, _ => exact absurd (hd3.symm.trans hen) (by decide)
      have hv := stepSystem_quantumTick_viewEq s mask clks hNoQ
      have hEq : StateEq012 s (stepSystem s (.quantumTick mask clks)).1 := stateEq012_of_viewEq hv
      exact ⟨⟨mlkem3BootClusterInv_eq012 hEq hI, hv.2.1.symm ▸ hd3⟩,
        (mlkem3BootClusterRank_eq012 hEq).symm ▸ Nat.le_refl _,
        fun c hne _ => (hEq.1 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)) ▸ hne⟩
    | host _ | dmaReqSet _ => exact False.elim hev
  refine fair_terminates_of_coreFair_done (Inv := Inv) (rank := mlkem3BootClusterRank)
    (EvOk := IsCryptoEnvBioEvent) (activeMask := 7#4) (h0 ▸ ⟨hI0, hDis3⟩) hEv hStep
    (fun s ev hI hE => (hStepPres s ev hI hE).1)
    (fun s ev hI hE => (hStepPres s ev hI hE).2.1) ?_ ?_ hFair
    (fun s hI hz => mlkem3AtLoop_of_boot_rank_zero hI.1 hz)
  · intro s ⟨hI, _⟩ hpos
    unfold mlkem3BootClusterRank at hpos
    by_cases h0ne : (s.cores.get 0).pc ≠ 0x20#32
    · exact ⟨0, by decide, fun clk =>
        (mlkem3BootCluster_step_core012 (by decide) clk hI).2.2.2.2.2.1 h0ne⟩
    · by_cases h1ne : (s.cores.get 1).pc ≠ 0x20#32
      · exact ⟨1, by decide, fun clk =>
          (mlkem3BootCluster_step_core012 (by decide) clk hI).2.2.2.2.2.1 h1ne⟩
      · by_cases h2ne : (s.cores.get 2).pc ≠ 0x20#32
        · exact ⟨2, by decide, fun clk =>
            (mlkem3BootCluster_step_core012 (by decide) clk hI).2.2.2.2.2.1 h2ne⟩
        · have e0 : (s.cores.get 0).pc = 0x20#32 := Classical.not_not.mp h0ne
          have e1 : (s.cores.get 1).pc = 0x20#32 := Classical.not_not.mp h1ne
          have e2 : (s.cores.get 2).pc = 0x20#32 := Classical.not_not.mp h2ne
          simp [mlkem3BootPcRank, e0, e1, e2] at hpos
  · intro s ev cid ⟨hI, hd3⟩ hev hDec hEq clk
    by_cases hc3 : cid = 3
    · subst hc3
      have hlt := hDec clk
      rw [stepSystem_coreStep_disabled_eq s 3 clk hd3] at hlt
      omega
    · have hne20 : (s.cores.get cid).pc ≠ 0x20#32 := fun h20 => by
        have hlt := hDec clk
        rw [(mlkem3BootCluster_step_core012 hc3 clk hI).2.2.2.2.2.2.1 h20] at hlt
        omega
      have hne20' : ((stepSystem s ev).1.cores.get cid).pc ≠ 0x20#32 := by
        rcases cid with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact (hStepPres s ev ⟨hI, hd3⟩ hev).2.2 0 hne20 hEq
        | 1, _ => exact (hStepPres s ev ⟨hI, hd3⟩ hev).2.2 1 hne20 hEq
        | 2, _ => exact (hStepPres s ev ⟨hI, hd3⟩ hev).2.2 2 hne20 hEq
        | 3, _ => exact absurd rfl hc3
      exact (mlkem3BootCluster_step_core012 hc3 clk
        (hStepPres s ev ⟨hI, hd3⟩ hev).1.1).2.2.2.2.2.1 hne20'

/-- **Universal-Schedule 4-Core `corePcTrace` CT (`mlkem3_boot_universal_pc_ct`):**
For ANY two states `sA, sB` in `MlKem3BootClusterInv` with equal initial PCs across all 4 cores
and ANY arbitrary schedule `evs` of Cluster-`012` `.coreStep` events,
`corePcTrace c sA evs = corePcTrace c sB evs` across ALL 4 cores! -/
theorem mlkem3_boot_universal_pc_ct (sA sB : BioSystem) (evs : List BioEvent)
    (hIA : MlKem3BootClusterInv sA) (hIB : MlKem3BootClusterInv sB)
    (hPcs : AllCorePcsEq sA sB)
    (hevs : ∀ ev ∈ evs,
      ∃ c : MlKemLane, ∃ clk : BitVec 30, ev = .coreStep (mlKemLaneCoreId c) clk) :
    ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs := by
  induction evs generalizing sA sB with
  | nil =>
    intro c
    simp [corePcTrace, hPcs c]
  | cons ev rest ih =>
    obtain ⟨lane, clk, rfl⟩ := hevs ev (List.mem_cons_self ..)
    have hRest := fun e h => hevs e (List.mem_cons_of_mem _ h)
    obtain ⟨_, _, hIA', _, _, _, _, hNxtA, hOthA⟩ :=
      mlkem3BootCluster_step_core012 (mlKemLaneCoreId_ne_three lane) clk hIA
    obtain ⟨_, _, hIB', _, _, _, _, hNxtB, hOthB⟩ :=
      mlkem3BootCluster_step_core012 (mlKemLaneCoreId_ne_three lane) clk hIB
    have hPcs' : AllCorePcsEq (stepSystem sA (.coreStep (mlKemLaneCoreId lane) clk)).1
        (stepSystem sB (.coreStep (mlKemLaneCoreId lane) clk)).1 := fun c => by
      by_cases hc : c = mlKemLaneCoreId lane
      · subst hc
        rw [hNxtA, hNxtB, hPcs]
      · rw [hOthA c hc, hOthB c hc, hPcs c]
    have hR := ih _ _ hIA' hIB' hPcs' hRest
    intro c
    simp only [corePcTrace, hPcs c, hR c]

/-! ## 4. Unconditional From-Reset Fabricated `1,202`-FF `qPicoRv32` RTL Lifts (All 3 Cores) -/

private theorem qPicoRv32_refines_indexed (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat) (wbReady : Bool)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core shared)
    (hwbR : wbReady = true → CoreAtWbCommit q)
    (Inv : Nat → BioCoreState → BioSharedState → Prop) (hInv0 : Inv 0 core shared)
    (hInvPre : ∀ i c sh t, i < n → Inv i c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ i c sh tRd tWb, i < n → Inv i c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      Inv (i + 1) (stepCore cid c sh e).1 (stepCore cid c sh e).2.1) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  induction n generalizing q core shared t0 wbReady Inv with
  | zero => exact ⟨0, [], q, Nat.le_refl 0, rfl, rfl, rfl, hrel⟩
  | succ m ih =>
    obtain ⟨k1, tRd, tWb, q1, ⟨hk1, hlo1, hmid1, hhi1, _, _, hbp1, _⟩, hrun1, hrel1⟩ :=
      qPicoRv32_refines_stepCore_stream_explicit cid q core shared envs readys t0 (fun _ => hlive)
        hrel (fun t => hInvPre 0 core shared t (Nat.zero_lt_succ m) hInv0)
    let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    let core1 := (stepCore cid core shared e1).1
    let sh1 := (stepCore cid core shared e1).2.1
    let wbReady1 : Bool := match (stepCore cid core shared e1).2.2 with
      | .blocked .quantum | .blocked (.fifoFull _) | .blockedWriteback _ => true
      | _ => false
    have hwbR1 : wbReady1 = true → CoreAtWbCommit q1 := by
      have hbp : BlockBoundaryPost (stepCore cid core shared e1).2.2 q1 := hbp1
      dsimp only [wbReady1]
      cases hst : (stepCore cid core shared e1).2.2 with
      | blocked r =>
        cases r with
        | quantum | fifoFull _ =>
          intro _
          rw [hst] at hbp
          exact hbp
        | fifoEmpty _ | event | disabled | trapped =>
          intro h
          cases h
      | blockedWriteback _ =>
        intro _
        rw [hst] at hbp
        exact hbp
      | stepped | trapped =>
        intro h
        cases h
    have hInv1 : Inv 1 core1 sh1 := hInvNext 0 core shared tRd tWb (Nat.zero_lt_succ m) hInv0
    obtain ⟨K2, restEnvs, q2, hK2, hlen2, halign2, hrun2, hrel2⟩ :=
      ih q1 core1 sh1 (t0 + k1) wbReady1 hrel1 hwbR1 (fun i => Inv (i + 1)) hInv1
        (fun i c sh t hi => hInvPre (i + 1) c sh t (Nat.succ_lt_succ hi))
        (fun i c sh tr tw hi => hInvNext (i + 1) c sh tr tw (Nat.succ_lt_succ hi))
    refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hlen2],
      ⟨k1, tRd, tWb, hk1, by omega, hlo1, hmid1, hhi1, rfl, by simpa using halign2⟩, ?_, hrel2⟩
    rw [runPicoCoreStream_add, hrun1]
    exact hrun2

private theorem boot_rank_succ_of_inv {lane : MlKemLane} {c : BioCoreState} {sh : BioSharedState}
    {i : Nat} (hI : MlKem3BootCoreInv lane c sh) (hRk : mlkem3BootPcRank c.pc = 10 - i)
    (hi : i < 10) : mlkem3BootPcRank (mlkem3BootNextPc c.pc) = 10 - (i + 1) := by
  have hne20 : c.pc ≠ 0x20#32 := fun h20 => by
    rw [h20] at hRk
    simp [mlkem3BootPcRank] at hRk
    omega
  rcases hI.2.2.2 with h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · rw [h.1] at hRk ⊢
    simp [mlkem3BootPcRank, mlkem3BootNextPc] at hRk ⊢
    omega
  · exact absurd h.1 hne20

/-- **Unconditional From-Reset Fabricated `1,202`-FF `qPicoRv32` Boot Lift (ALL 3 Cores):**
Starts directly from active-low hardware reset (`rstInp.resetn = 0#1`) on fabricated
`qPicoRv32.stepFn` under arbitrary `BusLive readys` wait states and proves that ALL 3 BaoWeb
ML-KEM-768 production cores (`c ∈ {0, 1, 2}`) reach `.L_cmd_loop` (`pc = 0x020#32`) with exact
`CoreBoundaryRel`, `Core0RegInv` / `MlKemCoreInv`, and `sp[0] = 0` — ZERO user-supplied
step invariants required! -/
theorem mlkem3_qPicoRv32_boot_all3 (lane : MlKemLane)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane)) :
    let cid := mlKemLaneCoreId lane
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 10 ∧ stepEnvs.length = 10 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.pc = 0x020#32 ∧ core'.trapped = false ∧ core'.pendingWb = none ∧
      core'.regs.X2 = spInit ∧ core'.regs.X3 = c0Q ∧ core'.regs.X4 = mlkemQInv32Bv ∧
      core'.regs.X8 = mlKem3RodataBase lane ∧ core'.regs.X9 = mlkemMask16Bv ∧
      bioReadWord32 cid shared' spInit = 0#32 ∧
      ImemMatchesImage (shared'.imems.get cid) (mlKem3Img lane) := by
  intro cid qRst
  obtain ⟨qPost, hstepPost, hrelPost⟩ := qPicoRv32_reset_establishes_rel_any_mr cid q0 core0
    shared (envs t0) (readys t0) rstInp hregs0 hnqr0 hrst (mlkem3_noQuantaRdAt_zero lane him)
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun i c sh =>
    MlKem3BootCoreInv lane c sh ∧ mlkem3BootPcRank c.pc = 10 - i
  have hInv0 : Inv 0 (BioCoreState.reset core0) shared := ⟨⟨him, rfl, rfl, .inl rfl⟩, rfl⟩
  have hInvStep : ∀ i c sh (e : BioCoreEnv), i < 10 → e.quantum = false → Inv i c sh →
      Inv (i + 1) (stepCore cid c sh e).1 (stepCore cid c sh e).2.1 :=
    fun i c sh e hi hq ⟨hI, hRk⟩ => by
    have hne20 : c.pc ≠ 0x20#32 := fun h20 => by
      rw [h20] at hRk
      simp [mlkem3BootPcRank] at hRk
      omega
    have hEqE : e = { quantum := false, clkCount := e.clkCount } := by
      cases e
      simp only at hq
      subst hq
      rfl
    have hS := mlkem3BootCore_step lane e.clkCount hI (fun h => absurd h hne20)
    rw [hEqE]
    exact ⟨hS.2.2.2.1, hS.2.2.2.2.2.2.1 ▸ boot_rank_succ_of_inv hI hRk hi⟩
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_indexed cid qPost (BioCoreState.reset core0) shared envs readys (t0 + 1)
      10 false hlive hrelPost (fun h => nomatch h) Inv hInv0
      (fun i c sh t hi ⟨hI, hRk⟩ =>
        have hne20 : c.pc ≠ 0x20#32 := fun h20 => by
          rw [h20] at hRk
          simp [mlkem3BootPcRank] at hRk
          omega
        (mlkem3BootCore_step lane 0#30 hI (fun h => absurd h hne20)).2.2.1 hne20 (envs t))
      (fun i c sh tRd tWb hi hI => hInvStep i c sh _ hi (hNoQEnv tWb) hI)
  have hRunInv : ∀ (es : List BioCoreEnv) (k : Nat) (c : BioCoreState) (sh : BioSharedState),
      k + es.length = 10 → (∀ e ∈ es, e.quantum = false) → Inv k c sh →
      Inv 10 (bioCoreSteps cid c sh es).1 (bioCoreSteps cid c sh es).2 := by
    intro es
    induction es with
    | nil =>
      intro k c sh hk _ hI
      have hk10 : k = 10 := by
        simp at hk
        omega
      subst hk10
      exact hI
    | cons e rest ih =>
      intro k c sh hk hq hI
      simpa [bioCoreSteps] using ih (k + 1) _ _ (by
          simp at hk
          omega)
        (fun x hx => hq x (List.mem_cons_of_mem _ hx))
        (hInvStep k c sh e (by
            simp at hk
            omega) (hq e (List.mem_cons_self ..)) hI)
  have hNoQStep : ∀ e ∈ stepEnvs, e.quantum = false := by
    have hGen : ∀ (ts : List BioCoreEnv) (tS len : Nat),
        StreamSampleAligned envs tS len ts → ∀ e ∈ ts, e.quantum = false := by
      intro ts
      induction ts with
      | nil =>
        intro _ _ _ _ hm
        cases hm
      | cons e rest ih =>
        intro tS len ⟨k1, tRd, tWb, _, _, _, _, _, heEq, hrest⟩ e' hm
        rcases List.mem_cons.mp hm with rfl | hmR
        · rw [heEq]
          exact hNoQEnv tWb
        · exact ih (tS + k1) (len - k1) hrest e' hmR
    exact hGen stepEnvs (t0 + 1) K halign
  have ⟨⟨himF, hntF, hnpF, hCasesF⟩, hRkFin⟩ := hRunInv stepEnvs 0 _ _ (by omega) hNoQStep hInv0
  have hAt20 : (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).1.pc = 0x20#32 ∧
      (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).1.regs.X2 = spInit ∧
      (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).1.regs.X8 =
        mlKem3RodataBase lane ∧
      (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).1.regs.X3 = c0Q ∧
      (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).1.regs.X4 = mlkemQInv32Bv ∧
      (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).1.regs.X9 = mlkemMask16Bv ∧
      bioReadWord32 cid (bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs).2 spInit =
        0#32 := by
    rcases hCasesF with h | h | h | h | h | h | h | h | h | h | h
    · simp [mlkem3BootPcRank, h] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · simp [mlkem3BootPcRank, h.1] at hRkFin
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  refine ⟨K, stepEnvs, q', hK, hlen, halign, ?_, hrel',
    hAt20.1, hntF, hnpF, hAt20.2.1, hAt20.2.2.2.1, hAt20.2.2.2.2.1,
    hAt20.2.2.1, hAt20.2.2.2.2.2.1, hAt20.2.2.2.2.2.2, himF⟩
  rw [runPicoCoreStream_add]
  simp only [runPicoCoreStream]
  rw [hstepPost]
  exact hrun

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
