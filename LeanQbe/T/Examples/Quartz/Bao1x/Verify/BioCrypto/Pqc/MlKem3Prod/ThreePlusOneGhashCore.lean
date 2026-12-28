/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreePlusOneGhashFrame
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb `3+1` Host Reload, Step Commutation & Interleaved Execution
(`MlKem3Prod.ThreePlusOneGhashCore`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 3. Host Overlay Reload, Step Commutation & Arbitrary-Interleaving Trace Projection -/

private theorem loadWords_go_read (ws : List (BitVec 32)) (start : Nat) (acc : Imem)
    (hfit : start + ws.length ≤ 1024) :
    (∀ k < start, (WordMem.loadWords.go 0#10 start acc ws).readWord (BitVec.ofNat 10 k) =
      acc.readWord (BitVec.ofNat 10 k)) ∧
    (∀ (i : Nat) (hi : i < ws.length),
      (WordMem.loadWords.go 0#10 start acc ws).readWord (BitVec.ofNat 10 (start + i)) = ws[i]) := by
  induction ws generalizing start acc with
  | nil => exact ⟨fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w rest ih =>
    simp only [WordMem.loadWords.go, BitVec.zero_add]
    have hfit' : (start + 1) + rest.length ≤ 1024 := by
      simp at hfit
      omega
    obtain ⟨hPre, hAt⟩ := ih (start + 1) (acc.writeWord (BitVec.ofNat 10 start) w) hfit'
    refine ⟨fun k hk => ?_, fun i hi => ?_⟩
    · rw [hPre k (by omega)]
      have hne : BitVec.ofNat 10 start ≠ BitVec.ofNat 10 k := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp at this
        omega
      exact WordMem.readWord_writeWord_ne acc hne w
    · cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hPre start (by omega)]
        exact WordMem.readWord_writeWord_same acc _ w
      | succ i' =>
        have hEq : start + (i' + 1) = (start + 1) + i' := by omega
        rw [hEq]
        exact hAt i' (by
            simp at hi
            omega)

private theorem loadWords_imemMatchesImage (im : Imem) (img : BioCryptoImage)
    (hlen : (imemWordsOfImage img).length ≤ 1024) :
    ImemMatchesImage (im.loadWords 0#10 (imemWordsOfImage img)) img := by
  intro idx hidx
  have h := (loadWords_go_read (imemWordsOfImage img) 0 im (by simpa using hlen)).2 idx hidx
  simpa [WordMem.loadWords] using h

/-- Canonical 5-event host overlay reload sequence loading `k4_mlkem3_768_prod_c{0,1,2}` onto
Cores `0..2` while keeping Core `3` enabled (`en3 = true`, `restart[3] = 0`). -/
noncomputable def mlkem3HostReloadEvs : List BioEvent :=
  hostReload012Evs true
    (imemWordsOfImage k4_mlkem3_768_prod_c0)
    (imemWordsOfImage k4_mlkem3_768_prod_c1)
    (imemWordsOfImage k4_mlkem3_768_prod_c2)

/-- **Host Overlay Reload Preservation (`mlkem3prod_hostReload_preserves_ghash`):**
Reloading `k4_mlkem3_768_prod_c{0,1,2}` onto Cores `0..2` on ANY running system where Core `3`
is enabled preserves Core `3` bit-for-bit (`StateEq3`) and establishes `MlKem3BootClusterInv`
(and `MlKem3ClusterResetReady` when `eventBits = 0#24 ∧ fifoEvents = {}`). -/
theorem mlkem3prod_hostReload_preserves_ghash (sys : BioSystem)
    (hen3 : sys.coreEnabled.get 3 = true) :
    let sf := runTrace sys mlkem3HostReloadEvs
    StateEq3 sys sf ∧
    (FifoEventsDisjointFrom3 sys.shared.fifoEvents → MlKem3BootClusterInv sf) ∧
    sf.shared.eventBits = sys.shared.eventBits ∧
    sf.shared.fifoEvents = sys.shared.fifoEvents ∧
    (sys.shared.eventBits = 0#24 → sys.shared.fifoEvents = {} →
      MlKem3ClusterResetReady sf) := by
  intro sf
  obtain ⟨hEq3, h012, him0, him1, him2, hev, hfe⟩ :=
    hostReload012Evs_preserves_core3_and_loads_012 sys
      (imemWordsOfImage k4_mlkem3_768_prod_c0)
      (imemWordsOfImage k4_mlkem3_768_prod_c1)
      (imemWordsOfImage k4_mlkem3_768_prod_c2) hen3
  have hIm : ∀ c : MlKemLane, ImemMatchesImage (sf.shared.imems.get (mlKemLaneCoreId c))
      (mlKem3Img c) := fun c => by
    rcases mlKemLane_three_cases c with rfl | rfl | rfl
    · change ImemMatchesImage ((runTrace sys (hostReload012Evs true _ _ _)).shared.imems.get 0) _
      rw [him0]
      exact loadWords_imemMatchesImage _ _ (mlKem3Img_imemWords_le_1024 0)
    · change ImemMatchesImage ((runTrace sys (hostReload012Evs true _ _ _)).shared.imems.get 1) _
      rw [him1]
      exact loadWords_imemMatchesImage _ _ (mlKem3Img_imemWords_le_1024 1)
    · change ImemMatchesImage ((runTrace sys (hostReload012Evs true _ _ _)).shared.imems.get 2) _
      rw [him2]
      exact loadWords_imemMatchesImage _ _ (mlKem3Img_imemWords_le_1024 2)
  have hCoreRst : ∀ c : MlKemLane, sf.cores.get (mlKemLaneCoreId c) =
      (sys.cores.get (mlKemLaneCoreId c)).reset := fun c =>
    (h012 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)).2.1
  have hFifo0 : ∀ c : MlKemLane,
      (sf.shared.fifos.get (mlKemLaneCoreId c)).entries = [] := fun c => by
    change ((runTrace sys (hostReload012Evs true _ _ _)).shared.fifos.get
      (mlKemLaneCoreId c)).entries = []
    rw [(h012 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)).2.2]
    rfl
  refine ⟨hEq3, fun hdisj =>
    ⟨fun c => (h012 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)).1, hFifo0, hfe ▸ hdisj,
     fun c => ⟨hIm c, (hCoreRst c).symm ▸ rfl, (hCoreRst c).symm ▸ rfl,
       .inl ((hCoreRst c).symm ▸ rfl)⟩⟩,
    hev, hfe, fun hEv0 hFe0 =>
    ⟨fun c => (h012 (mlKemLaneCoreId c) (mlKemLaneCoreId_ne_three c)).1,
     fun c => (hCoreRst c).symm ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩,
     hIm, hFifo0, hev.trans hEv0, hfe.trans hFe0⟩⟩

/-- **Single-Step `MlKem3Prod ⊗ Ghash` Commutation (`mlkem3prod_ghash_step_commute`):**
Any Cluster-`012` event (`MlKem3Prod` core step under `MlKem3BootClusterInv`, OR any host
reload event in `mlkem3HostReloadEvs`) and any Cluster-`3` `Ghash` event (Core `3` step at ANY
of the 297 PCs in `ghashValidPcs`, OR `.host (.writeExtWord a d)`) commute to **propositionally
identical `BioSystem`s**! -/
theorem mlkem3prod_ghash_step_commute (sys : BioSystem) {ev012 ev3 : BioEvent}
    (hen3 : sys.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 sys.shared.fifoEvents)
    (h012 : (∃ (c : MlKemLane) (clk : BitVec 30),
        ev012 = .coreStep (mlKemLaneCoreId c) clk ∧ MlKem3BootClusterInv sys) ∨
      ev012 ∈ mlkem3HostReloadEvs)
    (h3 : (∃ clk : BitVec 30, ev3 = .coreStep 3 clk ∧
        (sys.cores.get 3).pendingWb = none ∧
        GhashCore3ImemLoaded sys.shared.imems ∧
        (sys.cores.get 3).pc.toNat ∈ ghashValidPcs) ∨
      (∃ a d, ev3 = .host (.writeExtWord a d))) :
    (stepSystem (stepSystem sys ev012).1 ev3).1 =
      (stepSystem (stepSystem sys ev3).1 ev012).1 := by
  have hEv012 : isEvent012 true ev012 = true := by
    rcases h012 with ⟨c, clk, rfl, _⟩ | hm
    · exact bne_iff_ne.mpr (mlKemLaneCoreId_ne_three c)
    · exact hostReload012Evs_all_event012 true _ _ _ ev012 hm
  have hc012 : ∀ cid clk, ev012 = .coreStep cid clk →
      Core012ConfinedAt cid (sys.cores.get cid) sys.shared := by
    intro cid clk hEq
    rcases h012 with ⟨c, _, hEq', hBoot⟩ | hm
    · rw [hEq'] at hEq
      injection hEq with hcid _
      subst hcid
      exact (mlkem3BootCluster_step_core012 (mlKemLaneCoreId_ne_three c) clk hBoot).1
    · simp only [mlkem3HostReloadEvs, hostReload012Evs, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      rcases hm with h | h | h | h | h <;> rw [h] at hEq <;> cases hEq
  rcases h3 with ⟨clk3, rfl, hnp, him, hpc⟩ | ⟨a, d, rfl⟩
  · let sA := (stepSystem sys ev012).1
    let sB := (stepSystem sys (.coreStep 3 clk3)).1
    obtain ⟨_, hA_eq3, hA_en3, _, hA_qe, hA_gp, hA_iq⟩ :=
      stepSystem_event012_frame_congr hEv012 (.refl sys) hen3 hdisj hc012
    obtain ⟨_, hB_eq012, hB_en3, hB_qe, hB_gp, hB_iq⟩ :=
      ghash_stepCore3_frame_congr clk3 (.refl sys) hnp him hpc
    have hc012_B : ∀ cid clk, ev012 = .coreStep cid clk →
        Core012ConfinedAt cid (sB.cores.get cid) sB.shared := fun cid clk he => by
      have hne : cid ≠ 3 := by
        subst he
        simpa [isEvent012] using hEv012
      exact core012ConfinedAt_of_eq012 hne hB_eq012 hdisj (hc012 cid clk he)
    obtain ⟨hAB_eq3, hAB_eq012, _, hAB_qe, hAB_gp, hAB_iq⟩ :=
      ghash_stepCore3_frame_congr clk3 hA_eq3.symm (hA_eq3.1 ▸ hnp)
        (fun i hi => by
          rw [← hA_eq3.2.2.1]
          exact him i hi) (hA_eq3.1 ▸ hpc)
    obtain ⟨hBA_eq012, hBA_eq3, _, _, hBA_qe, hBA_gp, hBA_iq⟩ :=
      stepSystem_event012_frame_congr hEv012 hB_eq012.symm (hB_en3.trans hen3)
        (hB_eq012.2.2.2.2.2 ▸ hdisj) hc012_B
    exact bioSystem_eq_of_eq012_eq3
      (hAB_eq012.symm.trans hBA_eq012.symm) (hAB_eq3.trans hBA_eq3)
      (hAB_qe.trans (hA_qe.trans (hBA_qe.trans hB_qe).symm))
      (hAB_gp.trans (hA_gp.trans (hBA_gp.trans hB_gp).symm))
      (hAB_iq.trans (hA_iq.trans (hBA_iq.trans hB_iq).symm))
  · exact threePlusOne_step_commute sys hEv012 rfl hen3 hdisj hc012 (fun _ h => nomatch h)

/-- Pure runtime event predicate for interleaved `MlKem3Prod ⊗ Ghash` execution traces:
any `.coreStep cid clk` (`cid ∈ {0, 1, 2, 3}`) or external `.pinChange`. -/
def IsMlKem3GhashEvent : BioEvent → Prop
  | .coreStep _ _ => True
  | .pinChange _ => True
  | _ => False

/-- Extract Core `3` clock values in order from a `BioEvent` trace. -/
noncomputable def extractCore3Clks : List BioEvent → List (BitVec 30)
  | [] => []
  | .coreStep 3 clk :: rest => clk :: extractCore3Clks rest
  | _ :: rest => extractCore3Clks rest

theorem runTrace_core3_eq_bioCoreSteps (s : BioSystem) (evs : List BioEvent)
    (hen3 : s.coreEnabled.get 3 = true)
    (hall3 : ∀ ev ∈ evs, ∃ clk : BitVec 30, ev = .coreStep 3 clk) :
    let (c', sh') := bioCoreSteps 3 (s.cores.get 3) s.shared
      (nonQuantumEnvs (extractCore3Clks evs))
    (runTrace s evs).cores.get 3 = c' ∧
    (runTrace s evs).coreEnabled.get 3 = true ∧
    (runTrace s evs).shared = sh' := by
  induction evs generalizing s with
  | nil => exact ⟨rfl, hen3, rfl⟩
  | cons ev rest ih =>
    obtain ⟨clk, rfl⟩ := hall3 ev (List.mem_cons_self ..)
    have hRest := fun e h => hall3 e (List.mem_cons_of_mem _ h)
    change (let p :=
        bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs (clk :: extractCore3Clks rest))
      (runTrace (stepSystem s (.coreStep 3 clk)).1 rest).cores.get 3 = p.1 ∧
      (runTrace (stepSystem s (.coreStep 3 clk)).1 rest).coreEnabled.get 3 = true ∧
      (runTrace (stepSystem s (.coreStep 3 clk)).1 rest).shared = p.2)
    simp only [stepSystem, hen3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      nonQuantumEnvs, List.map_cons, bioCoreSteps]
    rcases hst : stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk } with
      ⟨c1, sh1, _⟩
    dsimp only
    obtain ⟨h1, h2, h3⟩ := ih { s with cores := s.cores.set 3 c1, shared := sh1 } hen3 hRest
    simp only [Vec4.get_set_same] at h1 h3
    exact ⟨h1, h2, h3⟩

theorem project3_all_core3 (evs : List BioEvent)
    (hevs : ∀ ev ∈ evs, IsMlKem3GhashEvent ev) :
    ∀ ev ∈ project3 evs, ∃ clk : BitVec 30, ev = .coreStep 3 clk := by
  intro ev hev
  obtain ⟨hm, h3⟩ := List.mem_filter.mp hev
  have hk := hevs ev hm
  cases ev with
  | coreStep cid clk =>
    have hcid : cid = 3 := by simpa [isEvent3] using h3
    exact ⟨clk, hcid ▸ rfl⟩
  | pinChange _ => simp [isEvent3] at h3
  | _ => cases hk

theorem extractCore3Clks_project3 (evs : List BioEvent)
    (hevs : ∀ ev ∈ evs, IsMlKem3GhashEvent ev) :
    extractCore3Clks (project3 evs) = extractCore3Clks evs := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    have hEv := hevs ev (List.mem_cons_self ..)
    have hRest := fun e h => hevs e (List.mem_cons_of_mem _ h)
    cases ev with
    | coreStep cid clk =>
      rcases (show cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 by
        rcases cid with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
        | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))) with
        rfl | rfl | rfl | rfl
      · simpa [project3, isEvent3, extractCore3Clks] using ih hRest
      · simpa [project3, isEvent3, extractCore3Clks] using ih hRest
      · simpa [project3, isEvent3, extractCore3Clks] using ih hRest
      · simpa [project3, isEvent3, extractCore3Clks] using congrArg (clk :: ·) (ih hRest)
    | pinChange _ => simpa [project3, isEvent3, extractCore3Clks] using ih hRest
    | _ => cases hEv

theorem extractCore3Clks_len_eq_project3 (evs : List BioEvent)
    (hevs : ∀ ev ∈ evs, IsMlKem3GhashEvent ev) :
    (extractCore3Clks evs).length = (project3 evs).length := by
  rw [← extractCore3Clks_project3 evs hevs]
  have hGen : ∀ (l : List BioEvent), (∀ e ∈ l, ∃ clk, e = .coreStep 3 clk) →
      (extractCore3Clks l).length = l.length := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons e rest ih =>
      intro hl
      obtain ⟨clk, rfl⟩ := hl e (List.mem_cons_self ..)
      simp [extractCore3Clks, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  exact hGen _ (project3_all_core3 evs hevs)

/-- Generic runtime-certified `3+1` trace projection for `MlKem3BootClusterInv` (Cores `0..2`)
interleaved with ANY valid `BioCoreExec3` execution on Core `3` plus arbitrary `.pinChange`! -/
theorem mlkem3prod_ghash_trace_projection {sys0 : BioSystem} {evs : List BioEvent}
    {c3End : BioCoreState} {sh3End : BioSharedState} {pcs : List (BitVec 32)}
    (hBoot0 : MlKem3BootClusterInv sys0)
    (hen3 : sys0.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsMlKem3GhashEvent ev)
    (hEx3 : BioCoreExec3 (sys0.cores.get 3) sys0.shared (extractCore3Clks evs) c3End sh3End pcs)
    (hPcsValid : ∀ p ∈ pcs, p.toNat ∈ ghashValidPcs) :
    let sf := runTrace sys0 evs
    StateEq012 sf (runTrace sys0 (project012 true evs)) ∧
    StateEq3 sf (runTrace sys0 (project3 evs)) ∧
    MlKem3BootClusterInv sf ∧
    sf.cores.get 3 = c3End ∧
    sf.coreEnabled.get 3 = true ∧
    sf.shared.imems.get 3 = sh3End.imems.get 3 ∧
    sf.shared.fifos.get 3 = sh3End.fifos.get 3 ∧
    sf.shared.extMem = sh3End.extMem ∧
    sf.shared.filter = sh3End.filter := by
  have hProjRun := runTrace_core3_eq_bioCoreSteps sys0 (project3 evs) hen3
    (project3_all_core3 evs hevs)
  rw [extractCore3Clks_project3 evs hevs, hEx3.run_eq] at hProjRun
  suffices hGen : ∀ (es : List BioEvent) (k : Nat) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, IsMlKem3GhashEvent ev) →
      extractCore3Clks es = (extractCore3Clks evs).drop k →
      k + (extractCore3Clks es).length = (extractCore3Clks evs).length →
      StateEq012 s s012 → StateEq3 s s3 →
      MlKem3BootClusterInv s →
      s.coreEnabled.get 3 = true →
      FifoEventsDisjointFrom3 s.shared.fifoEvents →
      s3.coreEnabled.get 3 = true →
      (let (ck, shk) := bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
         (nonQuantumEnvs ((extractCore3Clks evs).take k))
       s3.cores.get 3 = ck ∧ s3.shared.imems.get 3 = shk.imems.get 3 ∧
       s3.shared.fifos.get 3 = shk.fifos.get 3 ∧
       s3.shared.extMem = shk.extMem ∧ s3.shared.filter = shk.filter) →
      StateEq012 (runTrace s es) (runTrace s012 (project012 true es)) ∧
      StateEq3 (runTrace s es) (runTrace s3 (project3 es)) ∧
      MlKem3BootClusterInv (runTrace s es) by
    obtain ⟨hEq0, hEq3, hB⟩ := hGen evs 0 sys0 sys0 sys0 hevs rfl (by simp)
      (.refl sys0) (.refl sys0) hBoot0 hen3 hdisj hen3 ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hEq0, hEq3, hB,
      hEq3.1.trans hProjRun.1, hEq3.2.1.trans hProjRun.2.1,
      hEq3.2.2.1.trans (congrArg (fun sh => sh.imems.get 3) hProjRun.2.2),
      hEq3.2.2.2.1.trans (congrArg (fun sh => sh.fifos.get 3) hProjRun.2.2),
      hEq3.2.2.2.2.1.trans (congrArg BioSharedState.extMem hProjRun.2.2),
      hEq3.2.2.2.2.2.trans (congrArg BioSharedState.filter hProjRun.2.2)⟩
  intro es
  induction es with
  | nil =>
    intro _ _ _ _ _ _ _ h0 h3 hB _ _ _ _
    exact ⟨h0, h3, hB⟩
  | cons ev rest ih =>
    intro k s s012 s3 hes hdrop hlen h0 h3 hB he hd he3 hk3
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    cases ev with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        have hlt : k < (extractCore3Clks evs).length := by
          simp only [extractCore3Clks, List.length_cons] at hlen
          omega
        have hClkAt : (extractCore3Clks evs)[k]'hlt = clk := by
          simp only [extractCore3Clks] at hdrop
          have h0' := congrArg List.head? hdrop
          rw [List.head?_drop, List.getElem?_eq_getElem hlt] at h0'
          exact Option.some.inj h0'.symm
        have hDropRest : extractCore3Clks rest = (extractCore3Clks evs).drop (k + 1) := by
          simp only [extractCore3Clks] at hdrop
          simpa [List.tail_drop] using congrArg List.tail hdrop
        have hSafe := hEx3.prefix_safe k hlt
        have hPcAt := hEx3.pcs_at k hlt
        have hPcMem : pcs[k]'(hEx3.pcs_len.symm ▸ hlt) ∈ pcs := List.getElem_mem _
        rcases hRunK : bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
            (nonQuantumEnvs ((extractCore3Clks evs).take k)) with ⟨ck, shk⟩
        rw [hRunK] at hk3 hSafe hPcAt
        have hnpS : (s.cores.get 3).pendingWb = none := by
          rw [h3.1, hk3.1]
          exact hSafe.2.1
        have himS : GhashCore3ImemLoaded s.shared.imems := fun i hi => by
          rw [h3.2.2.1, hk3.2.1]
          exact hSafe.2.2.2.2.2.1 i hi
        have hpcS : (s.cores.get 3).pc.toNat ∈ ghashValidPcs := by
          rw [h3.1, hk3.1, hPcAt]
          exact hPcsValid _ hPcMem
        obtain ⟨hEq3', hFr0, he', _, _, _⟩ := ghash_stepCore3_frame_congr clk h3 hnpS himS hpcS
        have hEq3_k : StateEq3 { s3 with cores := s3.cores.set 3 ck, shared := shk } s3 :=
          ⟨by simp [Vec4.get_set_same, hk3.1], rfl, hk3.2.1.symm, hk3.2.2.1.symm,
            hk3.2.2.2.1.symm, hk3.2.2.2.2.symm⟩
        have hNextK :
            let (ck1, shk1) := bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
              (nonQuantumEnvs ((extractCore3Clks evs).take (k + 1)))
            (stepSystem s3 (.coreStep 3 clk)).1.cores.get 3 = ck1 ∧
            (stepSystem s3 (.coreStep 3 clk)).1.shared.imems.get 3 = shk1.imems.get 3 ∧
            (stepSystem s3 (.coreStep 3 clk)).1.shared.fifos.get 3 = shk1.fifos.get 3 ∧
            (stepSystem s3 (.coreStep 3 clk)).1.shared.extMem = shk1.extMem ∧
            (stepSystem s3 (.coreStep 3 clk)).1.shared.filter = shk1.filter := by
          rw [List.take_succ_eq_append_getElem hlt, hClkAt,
            show nonQuantumEnvs ((extractCore3Clks evs).take k ++ [clk]) =
              nonQuantumEnvs ((extractCore3Clks evs).take k) ++
                [{ quantum := false, clkCount := clk }]
              from by simp [nonQuantumEnvs],
            bioCoreSteps_append, hRunK]
          dsimp only [bioCoreSteps]
          have hFr := ghash_stepCore3_frame_congr clk hEq3_k
            (by simp [Vec4.get_set_same, hSafe.2.1]) hSafe.2.2.2.2.2.1
            (by
                simp only [Vec4.get_set_same]
                rw [hPcAt]
                exact hPcsValid _ hPcMem)
          have hStEq : (stepSystem { s3 with cores := s3.cores.set 3 ck, shared := shk }
              (.coreStep 3 clk)).1.cores.get 3 =
                (stepCore 3 ck shk { quantum := false, clkCount := clk }).1 ∧
              (stepSystem { s3 with cores := s3.cores.set 3 ck, shared := shk }
                (.coreStep 3 clk)).1.shared =
                (stepCore 3 ck shk { quantum := false, clkCount := clk }).2.1 := by
            simp [stepSystem, he3, Vec4.get_set_same]
          exact ⟨hFr.1.1.symm.trans hStEq.1,
            hFr.1.2.2.1.symm.trans (congrArg (fun sh => sh.imems.get 3) hStEq.2),
            hFr.1.2.2.2.1.symm.trans (congrArg (fun sh => sh.fifos.get 3) hStEq.2),
            hFr.1.2.2.2.2.1.symm.trans (congrArg BioSharedState.extMem hStEq.2),
            hFr.1.2.2.2.2.2.symm.trans (congrArg BioSharedState.filter hStEq.2)⟩
        simpa [runTrace, project012, project3, isEvent012, isEvent3] using
          ih (k + 1) (stepSystem s (.coreStep 3 clk)).1 s012 (stepSystem s3 (.coreStep 3 clk)).1
            hRest hDropRest (by
                simp [extractCore3Clks] at hlen
                omega)
            (hFr0.symm.trans h0) hEq3' (mlkem3BootClusterInv_eq012 hFr0 hB)
            (he'.trans he) (hFr0.2.2.2.2.2 ▸ hd) (by simp [stepSystem, he3]) hNextK
      · have hIs0 : isEvent012 true (.coreStep cid clk) = true := bne_iff_ne.mpr hc3
        have hNot3 : isEvent3 (.coreStep cid clk) = false := beq_eq_false_iff_ne.mpr hc3
        have hStep0 := mlkem3BootCluster_step_core012 hc3 clk hB
        obtain ⟨hEq0', hFr3, he', hd', _, _, _⟩ :=
          stepSystem_event012_frame_congr hIs0 h0 he hd (fun cid' _ hEq => by
            injection hEq with h1 _
            subst h1
            exact hStep0.1)
        have hDrop' : extractCore3Clks rest = (extractCore3Clks evs).drop k := by
          rcases cid with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ => simpa [extractCore3Clks] using hdrop
          | 3, _ => exact absurd rfl hc3
        have hLen' : k + (extractCore3Clks rest).length = (extractCore3Clks evs).length := by
          rcases cid with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ => simpa [extractCore3Clks] using hlen
          | 3, _ => exact absurd rfl hc3
        simpa [runTrace, project012, project3, hIs0, hNot3] using
          ih k (stepSystem s (.coreStep cid clk)).1 (stepSystem s012 (.coreStep cid clk)).1 s3
            hRest hDrop' hLen' hEq0' (hFr3.symm.trans h3) hStep0.2.2.1 he' hd' he3 hk3
    | pinChange rawPins =>
      have hView := stepSystem_pinChange_viewEq s rawPins
      have hFr0 := stateEq012_of_viewEq hView
      have hFr3 := stateEq3_of_viewEq hView
      simpa [runTrace, project012, project3, isEvent012, isEvent3] using
        ih k (stepSystem s (.pinChange rawPins)).1 s012 s3 hRest
          (by simpa [extractCore3Clks] using hdrop) (by simpa [extractCore3Clks] using hlen)
          (hFr0.symm.trans h0) (hFr3.symm.trans h3)
          (mlkem3BootClusterInv_eq012 hFr0 hB) (hFr3.2.1.symm.trans he)
          (hFr0.2.2.2.2.2 ▸ hd) he3 hk3
    | _ => cases hEv

theorem mbHKey_eq_of_ghashMbHKey {sh : BioSharedState} {h : GhashBlock}
    (hH : ghashMbHKey sh = h) : mbHKeyOfShared sh = ghashBlockToWords4 h :=
  words4ToBv128_inj (by
    rw [← ghashBlockToBv128_words4ToGhashBlock, ← ghashBlockToBv128_words4ToGhashBlock,
      words4ToGhashBlock_ghashBlockToWords4]
    exact congrArg ghashBlockToBv128 hH)

theorem blocksToDmaWords_map_eq (bs : List GhashBlock) :
    blocksToDmaWords (bs.map ghashBlockToWords4) = ghashBlocksToWords bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [blocksToDmaWords, ghashBlocksToWords, ih]

theorem ghashKeyInstalled_iff_loaded (sh : BioSharedState) (h : GhashBlock) :
    GhashCore3KeyInstalled sh h ↔ GhashCore3KeyLoaded sh (ghashBlockToWords4 h) := by
  have hv : words4ToBv128 (ghashBlockToWords4 h) = ghashBlockToBv128 h := by
    rw [← ghashBlockToBv128_words4ToGhashBlock, words4ToGhashBlock_ghashBlockToWords4]
  unfold GhashCore3KeyInstalled GhashCore3KeyLoaded SramHasShoupTables SramHasTable
    sramWords4 ghashSramWord sramOfShared
  rw [hv]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨fun i hi _ => a i hi, fun i hi _ => b i hi,
    fun i hi _ => c i hi, fun i hi _ => d i hi⟩,
    fun ⟨a, b, c, d⟩ => ⟨fun i hi => a i hi (by omega), fun i hi => b i hi (by omega),
    fun i hi => c i hi (by omega), fun i hi => d i hi (by omega)⟩⟩

/-- **Arbitrary-Interleaving `MlKem3Prod` Boot ⊗ Core 3 NIST SP 800-38D GHASH Execution:**
Under ANY interleaved schedule `evs` of `.coreStep 0/1/2/3` and `.pinChange` whose Core 3 steps
match the exact GHASH job length, Cluster `012` projects identically onto isolated `MlKem3Prod`
execution AND Core `3` computes the exact NIST SP 800-38D `ghashBlocksAcc` tag! -/
theorem mlkem3prod_ghash_interleaved_exec
    {sys0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
    {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool} (evs : List BioEvent)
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
    (hevs : ∀ ev ∈ evs, IsMlKem3GhashEvent ev)
    (hLen3 : (project3 evs).length =
      if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
      else ghashUpdateSteps blocks.length resetY) :
    let sf := runTrace sys0 evs
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY sys0.shared
    StateEq012 sf (runTrace sys0 (project012 true evs)) ∧
    StateEq3 sf (runTrace sys0 (project3 evs)) ∧
    MlKem3BootClusterInv sf ∧
    GhashCore3PollReady (sf.cores.get 3) sf.shared (jobs + 1#32) (ghashMbCmd sys0.shared) ∧
    GhashCore3KeyInstalled sf.shared h ∧
    ghashMbTagY sf.shared = ghashBlocksAcc h y0 blocks ∧
    ghashMbAck sf.shared = ghashMbCmd sys0.shared := by
  have hClksLen := extractCore3Clks_len_eq_project3 evs hevs
  have hKeyW : if reloadH then mbHKeyOfShared sys0.shared = ghashBlockToWords4 h
      else GhashCore3KeyLoaded sys0.shared (ghashBlockToWords4 h) := by
    cases reloadH with
    | true => simpa using mbHKey_eq_of_ghashMbHKey (by simpa using hKeyCond)
    | false => simpa using (ghashKeyInstalled_iff_loaded sys0.shared h).mp (by simpa using hKeyCond)
  have hBlocksMap : (blocks.map ghashBlockToWords4).length = blocks.length := List.length_map ..
  have hDmaW : ExtHasDmaBlocks sys0.shared dmaBase (blocks.map ghashBlockToWords4) := fun i hi => by
    have hEq := blocksToDmaWords_map_eq blocks
    simpa [hEq] using hDmaMem i (by simpa [hEq] using hi)
  have hDmaValid : GhashDmaValid sys0.shared.filter dmaBase
      (blocksToDmaWords (blocks.map ghashBlockToWords4)) := by
    refine ⟨hBuf.2.2.1, hBuf.2.2.2.1, ?_⟩
    rw [blocksToDmaWords_length, hBlocksMap]
    have : 4 * (4 * blocks.length) = 16 * blocks.length := by omega
    rw [this]
    exact hBuf.2.2.2.2
  obtain ⟨c3End, sh3End, hEx3, _, _, _, _, _, _, _, _⟩ :=
    ghash_core3_ghash_exec (isOneShot := isOneShot) (reloadH := reloadH) (resetY := resetY)
      (h := ghashBlockToWords4 h) (blocks := blocks.map ghashBlockToWords4)
      hRelImp (extractCore3Clks evs)
      (by rw [hBlocksMap, hClksLen, hLen3, ghash_job_pcs_len_eq])
      hPoll hNew hOp hPtr (by
          change ghashMbBody sys0.shared _ = _
          rw [hBlocksMap]
          exact hNum)
      hFlg0 hFlg1 (by simpa [hBlocksMap] using hBuf.1) (by simpa [hBlocksMap] using hBuf.2.1)
      hDmaValid hDmaW hKeyW
  have hRes := ghash_c3_ghash_exec hRelImp (extractCore3Clks evs) (hClksLen.trans hLen3)
    hPoll hNew hOp hPtr hNum hFlg0 hFlg1 hBuf hDmaMem hKeyCond
  have hRun3 : bioCoreSteps 3 (sys0.cores.get 3) sys0.shared
      ((extractCore3Clks evs).map fun clk => { quantum := false, clkCount := clk }) =
      (c3End, sh3End) := hEx3.run_eq
  rw [hRun3] at hRes
  obtain ⟨hEq0, hEq3, hB, hc3, _, him3, _, hext3, hflt3⟩ :=
    mlkem3prod_ghash_trace_projection hBoot0 hen3 hdisj hevs hEx3
      (by simpa [hBlocksMap] using ghash_jobPcs_valid isOneShot reloadH resetY blocks.length)
  refine ⟨hEq0, hEq3, hB, ?_, ?_, ?_, ?_⟩
  · rcases hRes.1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨hc3 ▸ h1, hc3 ▸ h2, hc3 ▸ h3, hc3 ▸ h4,
      fun i hi => him3 ▸ h5 i hi, hflt3 ▸ h6,
      by simpa [ghashSramWord, him3] using h7, by simpa [ghashSramWord, him3] using h8⟩
  · exact ⟨fun i hi => by simpa [ghashSramWord, him3] using hRes.2.1.1 i hi,
      fun i hi => by simpa [ghashSramWord, him3] using hRes.2.1.2.1 i hi,
      fun i hi => by simpa [ghashSramWord, him3] using hRes.2.1.2.2.1 i hi,
      fun i hi => by simpa [ghashSramWord, him3] using hRes.2.1.2.2.2 i hi⟩
  · simpa [ghashMbTagY, ghashMbBody, hext3] using hRes.2.2.1
  · simpa [ghashMbAck, hext3] using hRes.2.2.2.2.2.1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
