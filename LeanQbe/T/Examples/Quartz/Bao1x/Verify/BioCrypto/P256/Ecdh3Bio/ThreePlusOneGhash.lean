/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.ThreePlusOneGhashBase

/-!
# BaoWeb Live `3+1` Interleaving, Persistent Multi-Job & `AllCoresFair` Liveness
(`P256.Ecdh3Bio.ThreePlusOneGhash`)

Builds the live `P256/Ecdh3Bio ⊗ Ghash` `3+1` composition over `ThreePlusOneGhashBase` and
`KrakenKit.StaticThreePlusOne`:
1. **`ecdh3_ghash_interleaved_projection`:** arbitrary-interleaving trace projection
   (`StateEq012` / `StateEq3`), exact NIST SP 800-38D GHASH tag output, and BDMA
   `threePlusOne_filter_isolation`.
2. **`ecdh3_ghash_persistent_multijob_3plus1`:** instantiates
   `StaticThreePlusOne.PersistentCore3LoopSpec` + `persistentCore3_multiJob_sound` for `M`
   sequential GHASH jobs (`setKey`/`update`/`oneShot`) across Cores `0..2` ECDH reloads.
3. **`ecdh3_ghash_allCoresFair_liveness`:** joint 4-core `AllCoresFair` liveness via
   `coreFair_leadsTo_of_kahn_progress` reaching BOTH `Ecdh3Finalized` progress on Cores `0..2`
   AND exact NIST SP 800-38D GHASH completion on Core `3` along the same live `3+1` trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

@[expose] public section

/-! ## 1. Runtime-Certified `3+1` Interleaved Trace Projection & BDMA Filter Isolation -/

/-- Extract the ordered list of Core `3` clock inputs from a finite `BioEvent` trace. -/
def ecdh3GhashCore3Clks : List BioEvent → List (BitVec 30)
  | [] => []
  | .coreStep 3 clk :: rest => clk :: ecdh3GhashCore3Clks rest
  | _ :: rest => ecdh3GhashCore3Clks rest

private theorem ecdh3GhashCore3Clks_append (a b : List BioEvent) :
    ecdh3GhashCore3Clks (a ++ b) = ecdh3GhashCore3Clks a ++ ecdh3GhashCore3Clks b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | coreStep cid _ =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ih
      | 3, _ => simp [ecdh3GhashCore3Clks, ih]
    | _ => exact ih

private theorem runTrace_project3_core3Steps (s : BioSystem) (evs : List BioEvent)
    (hen3 : s.coreEnabled.get 3 = true)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    let (c3', sh3') :=
      bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs (ecdh3GhashCore3Clks evs))
    (runTrace s (project3 evs)).cores.get 3 = c3' ∧
    (runTrace s (project3 evs)).shared = sh3' ∧
    (runTrace s (project3 evs)).coreEnabled.get 3 = true := by
  induction evs generalizing s with
  | nil => exact ⟨rfl, rfl, hen3⟩
  | cons ev rest ih =>
    have hE := hEv ev (List.mem_cons_self ..)
    have hR := fun e hm => hEv e (List.mem_cons_of_mem _ hm)
    cases ev with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        simp only [project3, List.filter_cons, isEvent3, beq_self_eq_true, ↓reduceIte,
          runTrace, ecdh3GhashCore3Clks, nonQuantumEnvs, List.map_cons, bioCoreSteps]
        let s1 := (stepSystem s (.coreStep 3 clk)).1
        have hs1c : s1.cores.get 3 =
            (stepCore 3 (s.cores.get 3) s.shared { clkCount := clk }).1 := by
          simp [s1, stepSystem, hen3, Vec4.get_set_same]
        have hs1sh : s1.shared = (stepCore 3 (s.cores.get 3) s.shared { clkCount := clk }).2.1 := by
          simp [s1, stepSystem, hen3]
        have hs1en : s1.coreEnabled.get 3 = true := by simp [s1, stepSystem, hen3]
        have hrec := ih s1 hs1en hR
        rwa [hs1c, hs1sh] at hrec
      · have hne : (cid == 3) = false := beq_false_of_ne hc3
        have hc3' :
            ecdh3GhashCore3Clks (.coreStep cid clk :: rest) = ecdh3GhashCore3Clks rest := by
          rcases cid with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ => rfl
          | 3, _ => exact absurd rfl hc3
        simp only [project3, List.filter_cons, isEvent3, hne, Bool.false_eq_true, ↓reduceIte, hc3']
        exact ih s hen3 hR
    | pinChange _ | quantumTick _ _ =>
      simp only [project3, List.filter_cons, isEvent3, Bool.false_eq_true, ↓reduceIte,
        ecdh3GhashCore3Clks]
      exact ih s hen3 hR
    | host _ | dmaReqSet _ => exact False.elim hE

private theorem ecdh3_ghash_projection_core
    {s0 : BioSystem} {pcs : List (BitVec 32)} (evs : List BioEvent)
    (hI012 : Ecdh3FinalizeInv012 s0)
    (hen3 : s0.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 s0.shared.fifoEvents)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hConfPcs : ecdh3AllAllowedGhashPcs pcs)
    (hEx3 : ∀ clks : List (BitVec 30), clks.length = pcs.length →
      ∃ c' sh', BioCoreExec3 (s0.cores.get 3) s0.shared clks c' sh' pcs ∧
        c'.pendingWb = none ∧ c'.pc = 0x10#32)
    (hBound : (ecdh3GhashCore3Clks evs).length ≤ pcs.length) :
    let sf := runTrace s0 evs
    StateEq012 sf (runTrace s0 (project012 true evs)) ∧
    StateEq3 sf (runTrace s0 (project3 evs)) ∧
    Ecdh3FinalizeInv012 sf ∧
    sf.coreEnabled.get 3 = true ∧
    FifoEventsDisjointFrom3 sf.shared.fifoEvents ∧
    GhashImemOk sf.shared.imems ∧
    (sf.cores.get 3).pendingWb = none ∧
    ecdh3CheckGhashPcAllowed3 (sf.cores.get 3).pc.toNat = true := by
  let clksFull :=
    ecdh3GhashCore3Clks evs ++ List.replicate (pcs.length - (ecdh3GhashCore3Clks evs).length) 0#30
  have hFullLen : clksFull.length = pcs.length := by
    simp only [clksFull, List.length_append, List.length_replicate]
    omega
  obtain ⟨cEnd, shEnd, hExec, hEndNp, hEndPc⟩ := hEx3 clksFull hFullLen
  have hValidAtIdx : ∀ (k : Nat) (s s3 : BioSystem),
      k ≤ pcs.length → StateEq3 s s3 →
      s3.cores.get 3 =
        (bioCoreSteps 3 (s0.cores.get 3) s0.shared (nonQuantumEnvs (clksFull.take k))).1 →
      s3.shared =
        (bioCoreSteps 3 (s0.cores.get 3) s0.shared (nonQuantumEnvs (clksFull.take k))).2 →
      GhashImemOk s.shared.imems ∧ (s.cores.get 3).pendingWb = none ∧
        ecdh3CheckGhashPcAllowed3 (s.cores.get 3).pc.toNat = true := by
    intro k s s3 hle hEq3 hc3 hsh3
    by_cases hLt : k < clksFull.length
    · have hSafe := hExec.prefix_safe k hLt
      have hPcAt := hExec.pcs_at k hLt
      refine ⟨?_, ?_, ?_⟩
      · unfold GhashImemOk
        rw [hEq3.2.2.1, hsh3]
        exact hSafe.2.2.2.2.2.1
      · rw [hEq3.1, hc3]
        exact hSafe.2.1
      · rw [hEq3.1, hc3, hPcAt]
        exact hConfPcs _ (List.getElem_mem _)
    · have hkEq : k = clksFull.length := by omega
      rw [hkEq, List.take_length, hExec.run_eq] at hc3 hsh3
      refine ⟨?_, ?_, ?_⟩
      · unfold GhashImemOk
        rw [hEq3.2.2.1, hsh3]
        exact hExec.imem3_ok
      · rw [hEq3.1, hc3]
        exact hEndNp
      · rw [hEq3.1, hc3, hEndPc]
        exact ecdh3PollPc_allowed3
  suffices hWalk : ∀ (suf : List BioEvent) (k : Nat) (s s012 s3 : BioSystem),
      (∀ ev ∈ suf, IsCryptoEnvBioEvent ev) →
      ecdh3GhashCore3Clks suf = (clksFull.drop k).take (ecdh3GhashCore3Clks suf).length →
      k + (ecdh3GhashCore3Clks suf).length ≤ pcs.length →
      StateEq012 s s012 → StateEq3 s s3 →
      Ecdh3FinalizeInv012 s → s.coreEnabled.get 3 = true →
      FifoEventsDisjointFrom3 s.shared.fifoEvents →
      s3.coreEnabled.get 3 = true →
      s3.cores.get 3 =
        (bioCoreSteps 3 (s0.cores.get 3) s0.shared (nonQuantumEnvs (clksFull.take k))).1 →
      s3.shared =
        (bioCoreSteps 3 (s0.cores.get 3) s0.shared (nonQuantumEnvs (clksFull.take k))).2 →
      let sf := runTrace s suf
      StateEq012 sf (runTrace s012 (project012 true suf)) ∧
      StateEq3 sf (runTrace s3 (project3 suf)) ∧
      Ecdh3FinalizeInv012 sf ∧
      sf.coreEnabled.get 3 = true ∧
      FifoEventsDisjointFrom3 sf.shared.fifoEvents ∧
      GhashImemOk sf.shared.imems ∧
      (sf.cores.get 3).pendingWb = none ∧
      ecdh3CheckGhashPcAllowed3 (sf.cores.get 3).pc.toNat = true by
    refine hWalk evs 0 s0 s0 s0 hEv ?_ (by omega) (.refl s0) (.refl s0) hI012 hen3 hdisj hen3
      rfl rfl
    simp [clksFull]
  intro suf
  induction suf with
  | nil =>
    intro k s s012 s3 _ _ hle h012 h3 hI hEn hD _ hc3 hsh3
    have hV := hValidAtIdx k s s3 (by simpa [ecdh3GhashCore3Clks] using hle) h3 hc3 hsh3
    exact ⟨h012, h3, hI, hEn, hD, hV.1, hV.2.1, hV.2.2⟩
  | cons ev rest ih =>
    intro k s s012 s3 hEvS hClks hle h012 h3 hI hEn hD hEn3 hc3 hsh3
    have hE := hEvS ev (List.mem_cons_self ..)
    have hR := fun e hm => hEvS e (List.mem_cons_of_mem _ hm)
    have hV := hValidAtIdx k s s3 (by omega) h3 hc3 hsh3
    cases ev with
    | coreStep cid clk =>
      by_cases hc3eq : cid = 3
      · subst hc3eq
        obtain ⟨h3', _, hFr012, hEn', _, _, _, _⟩ :=
          ecdh3Ghash_stepSystem_core3_frame_congr clk h3 hV.1 hV.2.1 hV.2.2
        have hLt : k < clksFull.length := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hle
          omega
        have hClkEq : clksFull[k]'hLt = clk := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hClks
          rw [List.drop_eq_getElem_cons hLt, List.take_succ_cons] at hClks
          exact (List.cons.inj hClks).1.symm
        have hClksR : ecdh3GhashCore3Clks rest =
            (clksFull.drop (k + 1)).take (ecdh3GhashCore3Clks rest).length := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hClks
          rw [List.drop_eq_getElem_cons hLt, List.take_succ_cons] at hClks
          exact (List.cons.inj hClks).2
        have hTakeSucc : clksFull.take (k + 1) = clksFull.take k ++ [clk] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hLt, Option.toList_some, hClkEq]
        let s3' := (stepSystem s3 (.coreStep 3 clk)).1
        have hStep3Eq : s3'.cores.get 3 =
            (bioCoreSteps 3 (s0.cores.get 3) s0.shared
              (nonQuantumEnvs (clksFull.take (k + 1)))).1 ∧
            s3'.shared =
            (bioCoreSteps 3 (s0.cores.get 3) s0.shared
              (nonQuantumEnvs (clksFull.take (k + 1)))).2 := by
          rw [hTakeSucc, show nonQuantumEnvs (clksFull.take k ++ [clk]) =
            nonQuantumEnvs (clksFull.take k) ++ [{ quantum := false, clkCount := clk }] by
              simp [nonQuantumEnvs], bioCoreSteps_append]
          rcases hPrev :
              bioCoreSteps 3 (s0.cores.get 3) s0.shared (nonQuantumEnvs (clksFull.take k)) with
            ⟨cK, shK⟩
          rw [hPrev] at hc3 hsh3
          dsimp only [s3', stepSystem]
          rw [hEn3]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same, bioCoreSteps]
          rw [hc3, hsh3]
          exact ⟨rfl, rfl⟩
        have hEn3' : s3'.coreEnabled.get 3 = true := by simp [s3', stepSystem, hEn3]
        simp only [runTrace, project012, project3, List.filter_cons, isEvent012, isEvent3,
          bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have hleR : k + 1 + (ecdh3GhashCore3Clks rest).length ≤ pcs.length := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hle
          omega
        exact ih (k + 1) _ s012 s3' hR hClksR hleR
          (hFr012.symm.trans h012) h3' (ecdh3FinalizeInv012_eq012 hFr012 hI)
          (hEn'.trans hEn) (hFr012.2.2.2.2.2 ▸ hD) hEn3' hStep3Eq.1 hStep3Eq.2
      · have h012ev : isEvent012 true (.coreStep cid clk) = true := by simp [isEvent012, hc3eq]
        have hNot3 : isEvent3 (.coreStep cid clk) = false := by simp [isEvent3, hc3eq]
        have hClkRest :
            ecdh3GhashCore3Clks (.coreStep cid clk :: rest) = ecdh3GhashCore3Clks rest := by
          rcases cid with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ => rfl
          | 3, _ => exact absurd rfl hc3eq
        rw [hClkRest] at hClks hle
        have hStep012 := ecdh3Finalize_step_core012 hc3eq clk hI
        obtain ⟨h012', hFr3, hEn', hD', _, _, _⟩ :=
          stepSystem_event012_frame_congr h012ev h012 hEn hD (fun _ _ h => by
            cases h
            exact hStep012.1)
        simp only [runTrace, project012, project3, List.filter_cons, h012ev, hNot3,
          Bool.false_eq_true, ↓reduceIte]
        exact ih k _ _ s3 hR hClks hle h012' (hFr3.symm.trans h3) hStep012.2.2.1 hEn' hD'
          hEn3 hc3 hsh3
    | pinChange p =>
      have hView := stepSystem_pinChange_viewEq s p
      have hFr012 := stateEq012_of_viewEq hView
      have hFr3 := stateEq3_of_viewEq hView
      simp only [ecdh3GhashCore3Clks] at hClks hle
      simp only [runTrace, project012, project3, List.filter_cons, isEvent012, isEvent3,
        Bool.false_eq_true, ↓reduceIte]
      exact ih k _ s012 s3 hR hClks hle (hFr012.symm.trans h012) (hFr3.symm.trans h3)
        (ecdh3FinalizeInv012_eq012 hFr012 hI) (hFr3.2.1.symm.trans hEn)
        (hFr012.2.2.2.2.2 ▸ hD) hEn3 hc3 hsh3
    | quantumTick m clks =>
      have hNoQ : ∀ c : CoreId, s.coreEnabled.get c = true →
          NoQuantumAccess c (s.cores.get c) s.shared := fun c _ => by
        by_cases hc3' : c = 3
        · subst hc3'
          exact (ecdh3Ghash_stepSystem_core3_frame_congr
            0#30 h3 hV.1 hV.2.1 hV.2.2).2.2.2.2.2.2.2
        · exact (ecdh3Finalize_step_core012 hc3' 0#30 hI).2.1
      have hView := stepSystem_quantumTick_viewEq s m clks hNoQ
      have hFr012 := stateEq012_of_viewEq hView
      have hFr3 := stateEq3_of_viewEq hView
      simp only [ecdh3GhashCore3Clks] at hClks hle
      simp only [runTrace, project012, project3, List.filter_cons, isEvent012, isEvent3,
        Bool.false_eq_true, ↓reduceIte]
      exact ih k _ s012 s3 hR hClks hle (hFr012.symm.trans h012) (hFr3.symm.trans h3)
        (ecdh3FinalizeInv012_eq012 hFr012 hI) (hFr3.2.1.symm.trans hEn)
        (hFr012.2.2.2.2.2 ▸ hD) hEn3 hc3 hsh3
    | host _ | dmaReqSet _ => exact False.elim hE

/-- **Live `3+1` Interleaved Trace Projection + NIST SP 800-38D GHASH + BDMA Filter Isolation:**
Under ANY arbitrary `IsCryptoEnvBioEvent` interleaving `evs` of Cluster `012` ECDH
(`Ecdh3FinalizeInv012`) and Core `3` GHASH (`GhashUpdate` or `GhashOneShot`):
1. Cluster `012` equals `project012 true evs` (`StateEq012`) and preserves `Ecdh3FinalizeInv012`.
2. Core `3` equals `project3 evs` (`StateEq3`), completes exact NIST SP 800-38D `ghashBlocksAcc`,
   maintains `GhashCore3PollReady` & `GhashCore3KeyInstalled`, and commits `ack_seq = cmd_seq`.
3. Every BDMA-protected external word (`FilterProtectsWord s0.shared.filter widx`) and `filter`
   are 100% preserved via `StaticThreePlusOne.threePlusOne_filter_isolation`. -/
theorem ecdh3_ghash_interleaved_projection
    {s0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
    {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
    (evs : List BioEvent) (widx : BitVec 30)
    (hRelImp : reloadH = true → isOneShot = true)
    (hI012 : Ecdh3FinalizeInv012 s0)
    (hen3 : s0.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 s0.shared.fifoEvents)
    (hPoll : GhashCore3PollReady (s0.cores.get 3) s0.shared jobs lastAck)
    (hNew : ghashMbCmd s0.shared ≠ lastAck)
    (hOp : ghashMbBody s0.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody s0.shared ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody s0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk s0.shared.filter dmaBase blocks.length)
    (hDma : GhashExtHasBlocks s0.shared dmaBase blocks)
    (hKey : if reloadH then ghashMbHKey s0.shared = h else GhashCore3KeyInstalled s0.shared h)
    (hProt : FilterProtectsWord s0.shared.filter widx)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps3 : (ecdh3GhashCore3Clks evs).length =
      if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
      else ghashUpdateSteps blocks.length resetY) :
    let sf := runTrace s0 evs
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY s0.shared
    StateEq012 sf (runTrace s0 (project012 true evs)) ∧
    StateEq3 sf (runTrace s0 (project3 evs)) ∧
    Ecdh3FinalizeInv012 sf ∧
    GhashCore3PollReady (sf.cores.get 3) sf.shared (jobs + 1#32) (ghashMbCmd s0.shared) ∧
    GhashCore3KeyInstalled sf.shared h ∧
    ghashMbTagY sf.shared = ghashBlocksAcc h y0 blocks ∧
    ghashMbAck sf.shared = ghashMbCmd s0.shared ∧
    sf.shared.extMem.readWord widx = s0.shared.extMem.readWord widx ∧
    sf.shared.filter = s0.shared.filter := by
  obtain ⟨hPcsLen, hEx⟩ := ecdh3_ghash_exec3_of_spec hRelImp hPoll hNew hOp hPtr hNum hFlg0 hFlg1
    hBuf hDma hKey
  obtain ⟨hEq012, hEq3, hI', _, _, _, _, _⟩ :=
    ecdh3_ghash_projection_core evs hI012 hen3 hdisj hEv
      (ecdh3GhashJobPcs_allowed3 blocks.length isOneShot reloadH resetY) hEx (by omega)
  have hProj3 := runTrace_project3_core3Steps s0 evs hen3 hEv
  have hGhash := ghash_c3_ghash_exec hRelImp (ecdh3GhashCore3Clks evs) hSteps3 hPoll hNew hOp
    hPtr hNum hFlg0 hFlg1 hBuf hDma hKey
  have hFlt := threePlusOne_filter_isolation s0 evs widx hProt fun ev hm => by
    have hc := hEv ev hm
    cases ev <;> simp_all [IsCryptoEnvBioEvent, EventPreservesProtectedExtWord]
  rcases hRun :
      bioCoreSteps 3 (s0.cores.get 3) s0.shared (nonQuantumEnvs (ecdh3GhashCore3Clks evs)) with
    ⟨c3', sh3'⟩
  rw [hRun] at hProj3
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun] at hGhash
  have hPollP3 : GhashCore3PollReady ((runTrace s0 (project3 evs)).cores.get 3)
      (runTrace s0 (project3 evs)).shared (jobs + 1#32) (ghashMbCmd s0.shared) := by
    rw [hProj3.1, hProj3.2.1]
    exact hGhash.1
  have hKeyP3 : GhashCore3KeyInstalled (runTrace s0 (project3 evs)).shared h := by
    rw [hProj3.2.1]
    exact hGhash.2.1
  refine ⟨hEq012, hEq3, hI',
    ecdh3_ghashPollReady_of_stateEq3 hEq3.symm hPollP3,
    ecdh3_ghashKeyInstalled_of_stateEq3 hEq3.symm hKeyP3,
    ?_, ?_, hFlt.1, hFlt.2⟩
  · unfold ghashMbTagY ghashMbBody
    rw [hEq3.2.2.2.2.1, hProj3.2.1]
    exact hGhash.2.2.1
  · unfold ghashMbAck
    rw [hEq3.2.2.2.2.1, hProj3.2.1]
    exact hGhash.2.2.2.2.2.1

/-! ## 2. Persistent Core `3` Multi-Job `PersistentCore3LoopSpec` + ECDH Reload Composition -/

/-- Host mailbox-prep + Core `3` execution job bundled for `PersistentCore3LoopSpec`. -/
structure Ecdh3Ghash3Plus1Job where
  prepEvs : List BioEvent
  spec    : GhashJobSpec
  clks    : List (BitVec 30)

/-- Abstract Core `3` persistent GHASH state tracked across `M` sequential jobs. -/
structure Ecdh3Ghash3Plus1Model where
  jobsDone : BitVec 32
  lastAck  : BitVec 32
  curH?    : Option GhashBlock
  curTagY  : GhashBlock

private theorem runTrace_extWrite_preserves_imem_filter (s : BioSystem) (evs : List BioEvent)
    (hW : ∀ ev ∈ evs, ∃ a d, ev = .host (.writeExtWord a d)) :
    (runTrace s evs).cores = s.cores ∧
    (runTrace s evs).coreEnabled = s.coreEnabled ∧
    (runTrace s evs).shared.imems = s.shared.imems ∧
    (runTrace s evs).shared.filter = s.shared.filter ∧
    (∀ ev ∈ evs, isEvent3 ev = true) := by
  induction evs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  | cons ev rest ih =>
    obtain ⟨a, d, rfl⟩ := hW ev (List.mem_cons_self ..)
    obtain ⟨hc, he, hi, hf, hall⟩ :=
      ih (stepSystem s (.host (.writeExtWord a d))).1
        (fun e hm => hW e (List.mem_cons_of_mem _ hm))
    exact ⟨hc, he, hi, hf, fun e hm =>
      (List.mem_cons.mp hm).elim (fun h => h ▸ rfl) (hall e)⟩

/-- **Persistent Core `3` Multi-Job `StaticThreePlusOne.persistentCore3_multiJob_sound` +
Cores `0..2` ECDH Reload Composition:**
Instantiates `StaticThreePlusOne.PersistentCore3LoopSpec` for arbitrary `M` sequential GHASH jobs
(`setKey`, `update`, `oneShot`) on Core `3` after reloading `p256_ecdh_3core_c{0,1,2}` onto Cores
`0..2`, preserving `GhashCore3PollReady`, `GhashCore3KeyInstalled`, and exact NIST SP 800-38D
`ghashJobNextModel`. -/
theorem ecdh3_ghash_persistent_multijob_3plus1
    (s0 : BioSystem) (m0 : Ecdh3Ghash3Plus1Model) (jobs : List Ecdh3Ghash3Plus1Job)
    (hen3 : s0.coreEnabled.get 3 = true)
    (hPoll0 : GhashCore3PollReady (s0.cores.get 3) s0.shared m0.jobsDone m0.lastAck)
    (hKey0 : ∀ h, m0.curH? = some h → GhashCore3KeyInstalled s0.shared h)
    (hTag0 : ghashMbTagY s0.shared = m0.curTagY)
    (hJobsOk : ∀ j ∈ jobs,
      (∀ ev ∈ j.prepEvs, ∃ a d, ev = .host (.writeExtWord a d)) ∧
      j.clks.length = ghashJobStepCount j.spec ∧
      (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
        ghashMbTagY (runTrace s j.prepEvs).shared = ghashMbTagY s.shared ∧
        GhashJobPre (runTrace s j.prepEvs).shared lA h? j.spec)) :
    let jobEvs : Ecdh3Ghash3Plus1Job → List BioEvent := fun j =>
      j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)
    let stepM : Ecdh3Ghash3Plus1Model → Ecdh3Ghash3Plus1Job → Ecdh3Ghash3Plus1Model := fun m j =>
      let (nh, nt) := ghashJobNextModel m.curH? m.curTagY j.spec
      { jobsDone := m.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec,
        curH? := nh, curTagY := nt }
    let mFin := jobs.foldl stepM m0
    let sReload := runTrace s0 (ecdh3HostReload012Evs true)
    let sFin := runTrace sReload (jobs.flatMap jobEvs)
    P256Ecdh3ImemsLoaded sReload.shared.imems ∧
    GhashCore3PollReady (sFin.cores.get 3) sFin.shared mFin.jobsDone mFin.lastAck ∧
    (∀ h, mFin.curH? = some h → GhashCore3KeyInstalled sFin.shared h) ∧
    ghashMbTagY sFin.shared = mFin.curTagY ∧
    (∀ ev ∈ jobs.flatMap jobEvs, isEvent3 ev = true) := by
  intro jobEvs stepM mFin sReload sFin
  have hRel := ecdh3_hostReload012_preserves_ghash_core3 s0 hen3
  let ValidJob := { j : Ecdh3Ghash3Plus1Job // j ∈ jobs }
  let spec3 : PersistentCore3LoopSpec Ecdh3Ghash3Plus1Model ValidJob :=
    { Ready3 := fun m s =>
        s.coreEnabled.get 3 = true ∧
        GhashCore3PollReady (s.cores.get 3) s.shared m.jobsDone m.lastAck ∧
        (∀ h, m.curH? = some h → GhashCore3KeyInstalled s.shared h) ∧
        ghashMbTagY s.shared = m.curTagY
      stepModel := fun m j => stepM m j.val
      jobEvs := fun j => jobEvs j.val
      ready_eq3 := fun m s₁ s₂ h3 ⟨he, hp, hk, ht⟩ =>
        ⟨h3.2.1 ▸ he, ecdh3_ghashPollReady_of_stateEq3 h3 hp,
         fun h hh => ecdh3_ghashKeyInstalled_of_stateEq3 h3 (hk h hh),
         by
           unfold ghashMbTagY ghashMbBody
           rw [← h3.2.2.2.2.1]
           exact ht⟩
      job_all3 := fun j ev hev => by
        obtain ⟨hW, _, _⟩ := hJobsOk j.val j.property
        rcases List.mem_append.mp hev with h1 | h2
        · obtain ⟨_, _, rfl⟩ := hW ev h1
          rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
          rfl
      job_sound := fun m j s ⟨he, hp, hk, ht⟩ => by
        obtain ⟨hW, hLen, hPre⟩ := hJobsOk j.val j.property
        have hPrep := runTrace_extWrite_preserves_imem_filter s j.val.prepEvs hW
        let sP := runTrace s j.val.prepEvs
        have hPollP : GhashCore3PollReady (sP.cores.get 3) sP.shared m.jobsDone m.lastAck := by
          rcases hp with ⟨h1, h2, h3p, h4, h5, h6, h7, h8⟩
          refine ⟨hPrep.1 ▸ h1, hPrep.1 ▸ h2, hPrep.1 ▸ h3p, hPrep.1 ▸ h4, ?_, hPrep.2.2.2.1 ▸ h6,
            ?_, ?_⟩
          · unfold GhashImemOk
            rw [hPrep.2.2.1]
            exact h5
          · unfold ghashSramWord
            rw [hPrep.2.2.1]
            exact h7
          · unfold ghashSramWord
            rw [hPrep.2.2.1]
            exact h8
        have hKeyP : ∀ h, m.curH? = some h → GhashCore3KeyInstalled sP.shared h := fun h hh => by
          unfold GhashCore3KeyInstalled ghashSramWord
          rw [hPrep.2.2.1]
          exact hk h hh
        have hFltEq : project3 (j.val.clks.map fun clk => BioEvent.coreStep 3 clk) =
            j.val.clks.map fun clk => BioEvent.coreStep 3 clk := by
          simp [project3, isEvent3]
        have hClksEq : ecdh3GhashCore3Clks (j.val.clks.map fun clk => BioEvent.coreStep 3 clk) =
            j.val.clks := by
          induction j.val.clks with | nil => rfl | cons _ _ ihc => simp [ecdh3GhashCore3Clks, ihc]
        have hRun := runTrace_project3_core3Steps sP
          (j.val.clks.map fun clk => BioEvent.coreStep 3 clk) (hPrep.2.1 ▸ he)
          (fun ev hm => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
            trivial)
        rw [hFltEq, hClksEq] at hRun
        have hRunEq : runTrace s (jobEvs j.val) =
            runTrace sP (j.val.clks.map fun clk => BioEvent.coreStep 3 clk) := by
          simp [jobEvs, sP, runTrace_append]
        rw [hRunEq]
        obtain ⟨hTagP, hPreJ⟩ := hPre s m.lastAck m.curH?
        rcases hSteps : bioCoreSteps 3 (sP.cores.get 3) sP.shared (nonQuantumEnvs j.val.clks) with
          ⟨cEnd, shEnd⟩
        rw [hSteps] at hRun
        dsimp only [nonQuantumEnvs] at hSteps
        cases hSp : j.val.spec with
        | setKey cmdSeq h =>
          rw [hSp] at hLen hPreJ
          rcases hPreJ with ⟨hNe, hCmd, hOp, hH⟩
          have hRes := ghash_c3_setKey_exec j.val.clks hLen hPollP (hCmd ▸ hNe) hOp hH
          rw [hSteps, hCmd] at hRes
          refine ⟨hRun.2.2, ?_, ?_, ?_⟩
          · simp only [stepM, hSp, ghashJobCmdSeq]
            rw [hRun.1, hRun.2.1]
            exact hRes.1
          · intro h' hh'
            simp only [stepM, hSp, ghashJobNextModel] at hh'
            cases hh'
            rw [hRun.2.1]
            exact hRes.2.1
          · simp only [stepM, hSp, ghashJobNextModel]
            rw [hRun.2.1]
            exact hRes.2.2.1
        | update cmdSeq dmaBase blocks resetY =>
          rw [hSp] at hLen hPreJ
          rcases hPreJ with ⟨hNe, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hSome⟩
          cases hCur : m.curH? with
          | none => simp [hCur] at hSome
          | some h =>
            have hRes := ghash_c3_ghash_exec (isOneShot := false) (reloadH := false)
              (resetY := resetY) (h := h) (fun h' => nomatch h') j.val.clks hLen hPollP
              (hCmd ▸ hNe) hOp hPtr hNum hF0 hF1 hBuf hDma (by simp [hKeyP h hCur])
            rw [hSteps, hCmd] at hRes
            refine ⟨hRun.2.2, ?_, ?_, ?_⟩
            · simp only [stepM, hSp, ghashJobCmdSeq]
              rw [hRun.1, hRun.2.1]
              exact hRes.1
            · intro h' hh'
              simp only [stepM, hSp, ghashJobNextModel, hCur] at hh'
              cases hh'
              rw [hRun.2.1]
              exact hRes.2.1
            · rw [hRun.2.1, hRes.2.2.1, hTagP, ht]
              simp [stepM, hSp, ghashJobNextModel, hCur]
        | oneShot cmdSeq dmaBase h blocks reloadH resetY =>
          rw [hSp] at hLen hPreJ
          rcases hPreJ with ⟨hNe, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hK⟩
          have hK' : if reloadH then ghashMbHKey sP.shared = h
              else GhashCore3KeyInstalled sP.shared h := by
            cases reloadH with
            | true => simpa [sP] using hK
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hK ⊢
              exact hKeyP h hK
          have hRes := ghash_c3_ghash_exec (isOneShot := true) (reloadH := reloadH)
            (resetY := resetY) (h := h) (fun _ => rfl) j.val.clks hLen hPollP
            (hCmd ▸ hNe) hOp hPtr hNum hF0 hF1 hBuf hDma hK'
          rw [hSteps, hCmd] at hRes
          refine ⟨hRun.2.2, ?_, ?_, ?_⟩
          · simp only [stepM, hSp, ghashJobCmdSeq]
            rw [hRun.1, hRun.2.1]
            exact hRes.1
          · intro h' hh'
            simp only [stepM, hSp, ghashJobNextModel] at hh'
            cases hh'
            rw [hRun.2.1]
            exact hRes.2.1
          · rw [hRun.2.1, hRes.2.2.1, hTagP, ht]
            simp [stepM, hSp, ghashJobNextModel] }
  have hReadyRel : spec3.Ready3 m0 sReload :=
    spec3.ready_eq3 m0 s0 sReload hRel.1 ⟨hen3, hPoll0, hKey0, hTag0⟩
  have hSound := persistentCore3_multiJob_sound spec3 m0 jobs.attach sReload hReadyRel
  have hAtt : jobs.attach.map Subtype.val = jobs := by simp
  have hFoldEq : jobs.attach.foldl spec3.stepModel m0 = mFin := by
    change jobs.attach.foldl (fun m j => stepM m j.val) m0 = jobs.foldl stepM m0
    rw [← List.foldl_map]
    exact congrArg (fun l => l.foldl stepM m0) hAtt
  have hFlatEq : jobs.attach.flatMap spec3.jobEvs = jobs.flatMap jobEvs := by
    change jobs.attach.flatMap (fun j => jobEvs j.val) = jobs.flatMap jobEvs
    rw [← List.flatMap_map]
    exact congrArg (fun l => l.flatMap jobEvs) hAtt
  rw [hFoldEq, hFlatEq] at hSound
  exact ⟨hRel.2.1, hSound.1.2.1, hSound.1.2.2.1, hSound.1.2.2.2, hSound.2⟩

/-! ## 3. Joint `AllCoresFair` `3+1` Liveness (`coreFair_leadsTo_of_kahn_progress`) -/

private def schedPrefix (sched : Nat → BioEvent) : Nat → List BioEvent
  | 0 => []
  | i + 1 => schedPrefix sched i ++ [sched i]

private theorem schedTrace_eq_runTrace (s0 : BioSystem) (sched : Nat → BioEvent) (i : Nat) :
    schedTrace s0 sched i = runTrace s0 (schedPrefix sched i) := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [schedTrace, schedPrefix, runTrace_append, ih]
    rfl

private theorem countCore3Steps_eq_length (sched : Nat → BioEvent) (i : Nat) :
    countCore3Steps sched i = (ecdh3GhashCore3Clks (schedPrefix sched i)).length := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [countCore3Steps, schedPrefix, ecdh3GhashCore3Clks_append, List.length_append, ih]
    cases sched k with
    | coreStep cid _ =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => simp [ecdh3GhashCore3Clks]
      | 3, _ => simp [ecdh3GhashCore3Clks]
    | _ => simp [ecdh3GhashCore3Clks]

/-- **Joint `AllCoresFair` `3+1` Liveness (`P256/Ecdh3Bio ⊗ Ghash`):**
Under ANY infinite `IsCryptoEnvBioEvent` schedule `sched` satisfying `AllCoresFair sched`:
1. Core `3` reaches exact NIST SP 800-38D GHASH completion (`GhashCore3PollReady`,
   `GhashCore3KeyInstalled`, `ghashMbTagY = ghashBlocksAcc`, `ghashMbAck = ghashMbCmd`) via
   `StaticThreePlusOne.coreFair_leadsTo_of_kahn_progress`, AND
2. Cluster `012` satisfies `BioLeadsTo` progress (`Ecdh3Finalized ∨ steps < countCore3Steps`)
   via `StaticThreePlusOne.coreFair_leadsTo_of_kahn_progress`. -/
theorem ecdh3_ghash_allCoresFair_liveness
    {s0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
    {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
    (sched : Nat → BioEvent)
    (hRelImp : reloadH = true → isOneShot = true)
    (hI012 : Ecdh3FinalizeInv012 s0)
    (hen3 : s0.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 s0.shared.fifoEvents)
    (hPoll : GhashCore3PollReady (s0.cores.get 3) s0.shared jobs lastAck)
    (hNew : ghashMbCmd s0.shared ≠ lastAck)
    (hOp : ghashMbBody s0.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody s0.shared ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody s0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk s0.shared.filter dmaBase blocks.length)
    (hDma : GhashExtHasBlocks s0.shared dmaBase blocks)
    (hKey : if reloadH then ghashMbHKey s0.shared = h else GhashCore3KeyInstalled s0.shared h)
    (hSched : ∀ i, IsCryptoEnvBioEvent (sched i))
    (hFair : AllCoresFair sched) :
    let tr := schedTrace s0 sched
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY s0.shared
    (∃ j : Nat,
      countCore3Steps sched j = steps ∧
      GhashCore3PollReady ((tr j).cores.get 3) (tr j).shared (jobs + 1#32) (ghashMbCmd s0.shared) ∧
      GhashCore3KeyInstalled (tr j).shared h ∧
      ghashMbTagY (tr j).shared = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck (tr j).shared = ghashMbCmd s0.shared ∧
      Ecdh3FinalizeInv012 (tr j)) ∧
    BioLeadsTo (fun _ => True) (fun i =>
      Ecdh3Finalized (tr i) ∨ steps < countCore3Steps sched i) := by
  intro tr steps y0
  obtain ⟨hPcsLen, hEx⟩ := ecdh3_ghash_exec3_of_spec hRelImp hPoll hNew hOp hPtr hNum hFlg0 hFlg1
    hBuf hDma hKey
  have hPreEv : ∀ n, ∀ ev ∈ schedPrefix sched n, IsCryptoEnvBioEvent ev := by
    intro n
    induction n with
    | zero => exact fun _ h => nomatch h
    | succ k ih =>
      intro ev hm
      simp only [schedPrefix, List.mem_append, List.mem_singleton] at hm
      exact hm.elim (ih ev) (fun h => h ▸ hSched k)
  have hReach3 : BioLeadsTo (fun _ => True) (fun i => steps - countCore3Steps sched i = 0) := by
    refine coreFair_leadsTo_of_kahn_progress sched
      (fun i => steps - countCore3Steps sched i)
      (fun c i => c = 3 ∧ countCore3Steps sched i < steps) hFair ?_ ?_ ?_ ?_
    · intro i
      simp only [countCore3Steps]
      split <;> omega
    · intro i hpos
      exact ⟨3, rfl, by omega⟩
    · intro c i ⟨hc, hlt⟩ hEq
      refine ⟨hc, ?_⟩
      simp only [countCore3Steps] at hEq ⊢
      split at hEq <;> omega
    · intro c i clk ⟨hc, hlt⟩ hsk
      subst hc
      simp only [countCore3Steps, hsk]
      omega
  obtain ⟨j0, _, hj0⟩ := hReach3 0 trivial
  have hExEq : ∃ j, countCore3Steps sched j = steps := by
    suffices h : ∀ n, steps ≤ countCore3Steps sched n → ∃ j, countCore3Steps sched j = steps from
      h j0 (by omega)
    intro n
    induction n with
    | zero =>
      intro hGe
      refine ⟨0, ?_⟩
      simp only [countCore3Steps] at hGe ⊢
      omega
    | succ k ih =>
      intro hGe
      by_cases hk : steps ≤ countCore3Steps sched k
      · exact ih hk
      · have hinc : countCore3Steps sched (k + 1) ≤ countCore3Steps sched k + 1 := by
          simp only [countCore3Steps]
          split <;> omega
        exact ⟨k + 1, by omega⟩
  obtain ⟨jG, hjG⟩ := hExEq
  have hTrG : tr jG = runTrace s0 (schedPrefix sched jG) := schedTrace_eq_runTrace s0 sched jG
  have hClksG : (ecdh3GhashCore3Clks (schedPrefix sched jG)).length = steps := by
    rw [← countCore3Steps_eq_length, hjG]
  have hProjG := ecdh3_ghash_projection_core (schedPrefix sched jG) hI012 hen3 hdisj
    (hPreEv jG) (ecdh3GhashJobPcs_allowed3 blocks.length isOneShot reloadH resetY) hEx (by omega)
  have hProj3G := runTrace_project3_core3Steps s0 (schedPrefix sched jG) hen3 (hPreEv jG)
  have hGhash := ghash_c3_ghash_exec hRelImp (ecdh3GhashCore3Clks (schedPrefix sched jG))
    hClksG hPoll hNew hOp hPtr hNum hFlg0 hFlg1 hBuf hDma hKey
  rcases hRun :
      bioCoreSteps 3 (s0.cores.get 3) s0.shared
        (nonQuantumEnvs (ecdh3GhashCore3Clks (schedPrefix sched jG))) with ⟨c3', sh3'⟩
  rw [hRun] at hProj3G
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun] at hGhash
  have hPollP3 :
      GhashCore3PollReady ((runTrace s0 (project3 (schedPrefix sched jG))).cores.get 3)
        (runTrace s0 (project3 (schedPrefix sched jG))).shared
        (jobs + 1#32) (ghashMbCmd s0.shared) := by
    rw [hProj3G.1, hProj3G.2.1]
    exact hGhash.1
  have hKeyP3 :
      GhashCore3KeyInstalled (runTrace s0 (project3 (schedPrefix sched jG))).shared h := by
    rw [hProj3G.2.1]
    exact hGhash.2.1
  let r012 : Nat → Nat := fun i =>
    if countCore3Steps sched i ≤ steps then ecdh3FinalizeRank (tr i) else 0
  have hInvUpTo : ∀ i, countCore3Steps sched i ≤ steps →
      Ecdh3FinalizeInv012 (tr i) ∧ (tr i).coreEnabled.get 3 = true ∧
      FifoEventsDisjointFrom3 (tr i).shared.fifoEvents ∧
      GhashImemOk (tr i).shared.imems ∧ ((tr i).cores.get 3).pendingWb = none ∧
      ecdh3CheckGhashPcAllowed3 ((tr i).cores.get 3).pc.toNat = true := fun i hle => by
    have hBndI : (ecdh3GhashCore3Clks (schedPrefix sched i)).length ≤
        (if isOneShot then oneShotPcs blocks.length reloadH resetY
         else updatePcs blocks.length resetY).length := by
      rw [← countCore3Steps_eq_length, hPcsLen]
      exact hle
    have hP := ecdh3_ghash_projection_core (schedPrefix sched i) hI012 hen3 hdisj
      (hPreEv i) (ecdh3GhashJobPcs_allowed3 blocks.length isOneShot reloadH resetY) hEx hBndI
    dsimp only [tr]
    rw [schedTrace_eq_runTrace s0 sched i]
    exact hP.2.2
  have hStepNoninc : ∀ i, countCore3Steps sched i ≤ steps →
      (ecdh3FinalizeRank (tr (i + 1)) ≤ ecdh3FinalizeRank (tr i)) ∧
      (∀ clk, sched i = .coreStep 0 clk → ((tr i).cores.get 0).trapped = false →
        ecdh3FinalizeRank (tr (i + 1)) < ecdh3FinalizeRank (tr i)) ∧
      (ecdh3FinalizeRank (tr (i + 1)) = ecdh3FinalizeRank (tr i) →
        ((tr i).cores.get 0).trapped = false → ((tr (i + 1)).cores.get 0).trapped = false) := by
    intro i hle
    obtain ⟨hI, _, _, hIm3, hNp3, hPc3⟩ := hInvUpTo i hle
    have hEvI := hSched i
    have hFrameStep (hFr : StateEq012 (tr i) (tr (i + 1)))
        (hNe : ∀ clk, sched i ≠ .coreStep 0 clk) :
        (ecdh3FinalizeRank (tr (i + 1)) ≤ ecdh3FinalizeRank (tr i)) ∧
        (∀ clk, sched i = .coreStep 0 clk → ((tr i).cores.get 0).trapped = false →
          ecdh3FinalizeRank (tr (i + 1)) < ecdh3FinalizeRank (tr i)) ∧
        (ecdh3FinalizeRank (tr (i + 1)) = ecdh3FinalizeRank (tr i) →
          ((tr i).cores.get 0).trapped = false → ((tr (i + 1)).cores.get 0).trapped = false) :=
      ⟨by
          rw [← ecdh3FinalizeRank_eq012 hFr]
          exact Nat.le_refl _,
        fun clk h _ => absurd h (hNe clk),
        fun _ h => (hFr.1 0 (by decide)) ▸ h⟩
    cases hsk : sched i with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        obtain ⟨_, _, hFr012, _, _, _, _, _⟩ :=
          ecdh3Ghash_stepSystem_core3_frame_congr clk (.refl (tr i)) hIm3 hNp3 hPc3
        have htr1 : tr (i + 1) = (stepSystem (tr i) (.coreStep 3 clk)).1 := by
          simp [tr, schedTrace, hsk]
        simpa [hsk] using hFrameStep (htr1.symm ▸ hFr012) (fun _ h => by
          rw [hsk] at h
          cases h)
      · have hs := ecdh3Finalize_step_core012 hc3 clk hI
        have htr1 : tr (i + 1) = (stepSystem (tr i) (.coreStep cid clk)).1 := by
          simp [tr, schedTrace, hsk]
        rw [htr1]
        refine ⟨hs.2.2.2.2.1, fun _ h => ?_, fun hEq hnt0 => ?_⟩
        · cases h
          exact hs.2.2.2.2.2.1 rfl
        · by_cases hc0 : cid = 0
          · subst hc0
            have hlt := hs.2.2.2.2.2.1 rfl hnt0
            omega
          · rw [hs.2.2.2.2.2.2.2.2 0 (Ne.symm hc0)]
            exact hnt0
    | pinChange p =>
      have htr1 : tr (i + 1) = (stepSystem (tr i) (.pinChange p)).1 := by
        simp [tr, schedTrace, hsk]
      simpa [hsk] using hFrameStep
        (htr1.symm ▸ stateEq012_of_viewEq (stepSystem_pinChange_viewEq (tr i) p))
        (fun _ h => by
          rw [hsk] at h
          cases h)
    | quantumTick m clks =>
      have hNoQ : ∀ c : CoreId, (tr i).coreEnabled.get c = true →
          NoQuantumAccess c ((tr i).cores.get c) (tr i).shared := fun c _ => by
        by_cases hc3 : c = 3
        · subst hc3
          exact (ecdh3Ghash_stepSystem_core3_frame_congr
            0#30 (.refl (tr i)) hIm3 hNp3 hPc3).2.2.2.2.2.2.2
        · exact (ecdh3Finalize_step_core012 hc3 0#30 hI).2.1
      have htr1 : tr (i + 1) = (stepSystem (tr i) (.quantumTick m clks)).1 := by
        simp [tr, schedTrace, hsk]
      simpa [hsk] using hFrameStep
        (htr1.symm ▸ stateEq012_of_viewEq (stepSystem_quantumTick_viewEq (tr i) m clks hNoQ))
        (fun _ h => by
          rw [hsk] at h
          cases h)
    | host _ | dmaReqSet _ =>
      rw [hsk] at hEvI
      exact False.elim hEvI
  have hLeads012 : BioLeadsTo (fun _ => True) (fun i => r012 i = 0) := by
    refine coreFair_leadsTo_of_kahn_progress sched r012
      (fun c i => countCore3Steps sched i ≤ steps ∧ c = 0 ∧ ((tr i).cores.get 0).trapped = false)
      hFair ?_ ?_ ?_ ?_
    · intro i
      dsimp only [r012]
      by_cases hi : countCore3Steps sched i ≤ steps
      · by_cases hi1 : countCore3Steps sched (i + 1) ≤ steps
        · simp only [hi, hi1, ↓reduceIte]
          exact (hStepNoninc i hi).1
        · simp [hi, hi1]
      · have hi1 : ¬ countCore3Steps sched (i + 1) ≤ steps := by
          simp only [countCore3Steps]
          split <;> omega
        simp [hi, hi1]
    · intro i hpos
      dsimp only [r012] at hpos
      by_cases hi : countCore3Steps sched i ≤ steps
      · simp only [hi, ↓reduceIte] at hpos
        by_cases ht0 : ((tr i).cores.get 0).trapped = false
        · exact ⟨0, hi, rfl, ht0⟩
        · have ht0' : ((tr i).cores.get 0).trapped = true := Bool.eq_true_of_ne_false ht0
          simp [ecdh3FinalizeRank, ht0'] at hpos
      · simp [hi] at hpos
    · intro c i ⟨hi, hc, hnt0⟩ hEq
      subst hc
      have hpos : 0 < ecdh3FinalizeRank (tr i) := by
        unfold ecdh3FinalizeRank
        simp [hnt0]
      have hi1 : countCore3Steps sched (i + 1) ≤ steps := by
        by_cases hnot : countCore3Steps sched (i + 1) ≤ steps
        · exact hnot
        · simp only [r012, hi, hnot, ↓reduceIte] at hEq
          omega
      have hEqR : ecdh3FinalizeRank (tr (i + 1)) = ecdh3FinalizeRank (tr i) := by
        simpa [r012, hi, hi1] using hEq
      exact ⟨hi1, rfl, (hStepNoninc i hi).2.2 hEqR hnt0⟩
    · intro c i clk ⟨hi, hc, hnt0⟩ hsk
      subst hc
      have hi1 : countCore3Steps sched (i + 1) ≤ steps := by simp [countCore3Steps, hsk, hi]
      simp only [r012, hi, hi1, ↓reduceIte]
      exact (hStepNoninc i hi).2.1 clk hsk hnt0
  refine ⟨⟨jG, hjG, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hTrG]
    exact ecdh3_ghashPollReady_of_stateEq3 hProjG.2.1.symm hPollP3
  · rw [hTrG]
    exact ecdh3_ghashKeyInstalled_of_stateEq3 hProjG.2.1.symm hKeyP3
  · rw [hTrG]
    unfold ghashMbTagY ghashMbBody
    rw [hProjG.2.1.2.2.2.2.1, hProj3G.2.1]
    exact hGhash.2.2.1
  · rw [hTrG]
    unfold ghashMbAck
    rw [hProjG.2.1.2.2.2.2.1, hProj3G.2.1]
    exact hGhash.2.2.2.2.2.1
  · rw [hTrG]
    exact hProjG.2.2.1
  · exact hLeads012.mono (fun _ h => h) fun i hr => by
      dsimp only [r012] at hr
      by_cases hi : countCore3Steps sched i ≤ steps
      · simp only [hi, ↓reduceIte] at hr
        exact .inl (ecdh3Finalized_of_rank_zero (hInvUpTo i hi).1 hr)
      · exact .inr (by omega)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
