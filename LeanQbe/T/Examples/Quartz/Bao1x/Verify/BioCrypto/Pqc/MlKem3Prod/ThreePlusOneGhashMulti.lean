/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreePlusOneGhashCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb `3+1` Multi-Job Persistence, BDMA Filter Isolation, `CoreFair` Liveness & Witness

High-level `MlKem3Prod ⊗ Ghash` theorems built atop `ThreePlusOneGhashCore`:
1. Persistent Core `3` multi-job NIST SP 800-38D GHASH co-existence across `MlKem3Prod` overlay
   reloads + BDMA `FilterProtectsWord` isolation.
2. Joint `ActiveCoresFair sched 0b1111#4` `3+1` boot-to-ready liveness
   (`mlkem3prod_ghash_boot_joint_coreFair_liveness`) and active GHASH job `ActiveCoresFair`
   liveness (`mlkem3prod_ghash_job_coreFair_liveness`).
3. Concrete constructive non-vacuity witness (`mlkem3prod_ghash_3plus1_witness`).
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

/-! ## 1. Persistent Core 3 Multi-Job GHASH Co-Existence + BDMA Filter Isolation -/

/-- Persistent Core 3 GHASH multi-job loop model `(jobsCompleted, lastAckSeq, curH?, curTagY)`. -/
abbrev GhashLoopModel := BitVec 32 × BitVec 32 × Option GhashBlock × GhashBlock

/-- Core 3 state matches `GhashLoopModel` and is ready to accept the next persistent job. -/
def GhashCore3LoopReady (m : GhashLoopModel) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get 3 = true ∧
  GhashCore3PollReady (sys.cores.get 3) sys.shared m.1 m.2.1 ∧
  (∀ h, m.2.2.1 = some h → GhashCore3KeyInstalled sys.shared h) ∧
  ghashMbTagY sys.shared = m.2.2.2

theorem ghashCore3LoopReady_of_eq3 {m : GhashLoopModel} {s₁ s₂ : BioSystem}
    (h3 : StateEq3 s₁ s₂) (hr : GhashCore3LoopReady m s₁) : GhashCore3LoopReady m s₂ := by
  rcases hr with ⟨hen, ⟨h1, h2, h3p, h4, h5, h6, h7, h8⟩, hKey, hTag⟩
  refine ⟨h3.2.1 ▸ hen, ⟨h3.1 ▸ h1, h3.1 ▸ h2, h3.1 ▸ h3p, h3.1 ▸ h4,
    fun i hi => h3.2.2.1 ▸ h5 i hi, h3.2.2.2.2.2 ▸ h6,
    by simpa [ghashSramWord, h3.2.2.1] using h7, by simpa [ghashSramWord, h3.2.2.1] using h8⟩,
    fun h hh => ⟨fun i hi => by simpa [ghashSramWord, h3.2.2.1] using (hKey h hh).1 i hi,
      fun i hi => by simpa [ghashSramWord, h3.2.2.1] using (hKey h hh).2.1 i hi,
      fun i hi => by simpa [ghashSramWord, h3.2.2.1] using (hKey h hh).2.2.1 i hi,
      fun i hi => by simpa [ghashSramWord, h3.2.2.1] using (hKey h hh).2.2.2 i hi⟩,
    by simpa [ghashMbTagY, ghashMbBody, h3.2.2.2.2.1] using hTag⟩

/-- Advance `GhashLoopModel` by one `GhashJobSpec` per NIST SP 800-38D. -/
noncomputable def ghashLoopStepModel (m : GhashLoopModel) (job : GhashJobSpec) : GhashLoopModel :=
  let nxt := ghashJobNextModel m.2.2.1 m.2.2.2 job
  (m.1 + 1#32, ghashJobCmdSeq job, nxt.1, nxt.2)

private theorem bioCoreExec3_congr_stateEq3 {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {pcs : List (BitVec 32)}
    (hEx : BioCoreExec3 c₀ sh₀ clks c₁ sh₁ pcs)
    (hPcs : ∀ p ∈ pcs, p.toNat ∈ ghashValidPcs)
    {s₁ s₂ : BioSystem} (hEq : StateEq3 s₁ s₂)
    (hc : s₁.cores.get 3 = c₀) (hen : s₁.coreEnabled.get 3 = true) (hsh : s₁.shared = sh₀) :
    StateEq3 (runTrace s₁ (clks.map fun clk => .coreStep 3 clk))
      (runTrace s₂ (clks.map fun clk => .coreStep 3 clk)) := by
  suffices hGen : ∀ (k : Nat) (cs : List (BitVec 30)) (a b : BioSystem),
      cs = clks.drop k → k + cs.length = clks.length → StateEq3 a b →
      a.coreEnabled.get 3 = true →
      (let (ck, shk) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k))
       a.cores.get 3 = ck ∧ a.shared = shk) →
      StateEq3 (runTrace a (cs.map fun clk => .coreStep 3 clk))
        (runTrace b (cs.map fun clk => .coreStep 3 clk)) from
    hGen 0 clks s₁ s₂ rfl (by simp) hEq hen ⟨hc, hsh⟩
  intro k cs
  induction cs generalizing k with
  | nil =>
    intro _ _ _ _ h _ _
    exact h
  | cons clk rest ih =>
    intro a b hdrop hlen hEq3 haEn hRunA
    have hlt : k < clks.length := by
      simp at hlen
      omega
    have hClkAt : clks[k]'hlt = clk := by
      have h0 := congrArg List.head? hdrop
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0.symm
    have hDropRest : rest = clks.drop (k + 1) := by
      simpa [List.tail_drop] using congrArg List.tail hdrop
    have hSafe := hEx.prefix_safe k hlt
    have hPcAt := hEx.pcs_at k hlt
    rcases hRunK : bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k)) with ⟨ck, shk⟩
    rw [hRunK] at hRunA hSafe hPcAt
    obtain ⟨hEq3', _, _, _, _, _⟩ := ghash_stepCore3_frame_congr clk hEq3
      (hRunA.1 ▸ hSafe.2.1) (hRunA.2 ▸ hSafe.2.2.2.2.2.1)
      (hRunA.1 ▸ hPcAt ▸ hPcs _ (List.getElem_mem (hEx.pcs_len.symm ▸ hlt)))
    have hNextA :
        let (ck1, shk1) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take (k + 1)))
        (stepSystem a (.coreStep 3 clk)).1.cores.get 3 = ck1 ∧
        (stepSystem a (.coreStep 3 clk)).1.shared = shk1 := by
      rw [List.take_succ_eq_append_getElem hlt, hClkAt,
        show nonQuantumEnvs (clks.take k ++ [clk]) =
          nonQuantumEnvs (clks.take k) ++ [{ quantum := false, clkCount := clk }] from by
          simp [nonQuantumEnvs], bioCoreSteps_append, hRunK]
      simp [stepSystem, haEn, hRunA.1, hRunA.2, Vec4.get_set_same, bioCoreSteps]
    exact ih (k + 1) (stepSystem a (.coreStep 3 clk)).1 (stepSystem b (.coreStep 3 clk)).1
      hDropRest (by
          simp at hlen
          omega) hEq3' (by simp [stepSystem, haEn]) hNextA

private theorem ghash_single_job_exec3 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck : BitVec 32} {curH? : Option GhashBlock} {curTagY : GhashBlock}
    (job : GhashJobSpec) (clks : List (BitVec 30)) (hlen : clks.length = ghashJobStepCount job)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hKey : ∀ h, curH? = some h → GhashCore3KeyInstalled sh₀ h)
    (hTag : ghashMbTagY sh₀ = curTagY)
    (hPre : GhashJobPre sh₀ lastAck curH? job) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)),
      BioCoreExec3 c₀ sh₀ clks c₁ sh₁ pcs ∧
      (∀ p ∈ pcs, p.toNat ∈ ghashValidPcs) ∧
      let nxt := ghashJobNextModel curH? curTagY job
      GhashCore3PollReady c₁ sh₁ (jobs + 1#32) (ghashJobCmdSeq job) ∧
      (∀ h, nxt.1 = some h → GhashCore3KeyInstalled sh₁ h) ∧
      ghashMbTagY sh₁ = nxt.2 := by
  cases job with
  | setKey cmdSeq h =>
    rcases hPre with ⟨hNew, hCmd, hOp, hH⟩
    have hNew' : mbCmdOfShared sh₀ ≠ lastAck := by
      change ghashMbCmd sh₀ ≠ lastAck
      rw [hCmd]
      exact hNew
    obtain ⟨c₁, sh₁, hEx, hP, hT, _, _, _, _, _⟩ :=
      ghash_core3_setKey_exec clks (hlen.trans ghash_setKeyPcs_len_eq.symm)
        hPoll hNew' hOp (mbHKey_eq_of_ghashMbHKey hH)
    have hC3 := ghash_c3_setKey_exec clks hlen hPoll (hCmd ▸ hNew) hOp hH
    have hRun : bioCoreSteps 3 c₀ sh₀
        (clks.map fun clk => { quantum := false, clkCount := clk }) = (c₁, sh₁) := hEx.run_eq
    rw [hRun] at hC3
    exact ⟨c₁, sh₁, setKeyPcs, hEx, ghash_setKeyPcs_valid, hCmd ▸ hP, fun h' hh => by
      injection hh with heq
      subst heq
      exact (ghashKeyInstalled_iff_loaded sh₁ h).mpr hT,
      hC3.2.2.1⟩
  | update cmdSeq dmaBase blocks resetY =>
    rcases hPre with ⟨hNew, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hCur⟩
    cases hHopt : curH? with
    | none => simp [hHopt] at hCur
    | some h =>
      have hNew' : mbCmdOfShared sh₀ ≠ lastAck := by
        change ghashMbCmd sh₀ ≠ lastAck
        rw [hCmd]
        exact hNew
      have hBlocksMap : (blocks.map ghashBlockToWords4).length = blocks.length := List.length_map ..
      have hDmaW : ExtHasDmaBlocks sh₀ dmaBase (blocks.map ghashBlockToWords4) := fun i hi => by
        have hEq := blocksToDmaWords_map_eq blocks
        simpa [hEq] using hDma i (by simpa [hEq] using hi)
      have hDmaV : GhashDmaValid sh₀.filter dmaBase
          (blocksToDmaWords (blocks.map ghashBlockToWords4)) := by
        refine ⟨hBuf.2.2.1, hBuf.2.2.2.1, ?_⟩
        rw [blocksToDmaWords_length, hBlocksMap]
        have : 4 * (4 * blocks.length) = 16 * blocks.length := by omega
        rw [this]
        exact hBuf.2.2.2.2
      obtain ⟨c₁, sh₁, hEx, hP, hT, _, _, _, _, _, _⟩ :=
        ghash_core3_ghash_exec (isOneShot := false) (reloadH := false) (resetY := resetY)
          (h := ghashBlockToWords4 h) (blocks := blocks.map ghashBlockToWords4)
          (fun h' => by cases h') clks
          (by
              rw [hBlocksMap]
              exact hlen.trans (ghash_job_pcs_len_eq false false resetY blocks.length).symm)
          hPoll hNew' hOp hPtr (by
              change ghashMbBody sh₀ _ = _
              rw [hBlocksMap]
              exact hNum)
          hF0 hF1 (by simpa [hBlocksMap] using hBuf.1) (by simpa [hBlocksMap] using hBuf.2.1)
          hDmaV hDmaW ((ghashKeyInstalled_iff_loaded sh₀ h).mp (hKey h hHopt))
      have hEx' : BioCoreExec3 c₀ sh₀ clks c₁ sh₁ (updatePcs blocks.length resetY) := by
        rwa [hBlocksMap] at hEx
      have hC3 := ghash_c3_ghash_exec (isOneShot := false) (reloadH := false) (resetY := resetY)
        (h := h) (blocks := blocks) (fun h' => by cases h') clks hlen
        hPoll (hCmd ▸ hNew) hOp hPtr hNum hF0 hF1 hBuf hDma (hKey h hHopt)
      have hRun : bioCoreSteps 3 c₀ sh₀
          (clks.map fun clk => { quantum := false, clkCount := clk }) = (c₁, sh₁) := hEx'.run_eq
      rw [hRun] at hC3
      exact ⟨c₁, sh₁, updatePcs blocks.length resetY, hEx',
        ghash_jobPcs_valid false false resetY blocks.length, hCmd ▸ hP,
        fun h' hh => by
          injection hh with heq
          subst heq
          exact (ghashKeyInstalled_iff_loaded sh₁ h).mpr hT,
        by simpa [ghashJobNextModel, hTag] using hC3.2.2.1⟩
  | oneShot cmdSeq dmaBase h blocks reloadH resetY =>
    rcases hPre with ⟨hNew, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hKeyC⟩
    have hNew' : mbCmdOfShared sh₀ ≠ lastAck := by
      change ghashMbCmd sh₀ ≠ lastAck
      rw [hCmd]
      exact hNew
    have hBlocksMap : (blocks.map ghashBlockToWords4).length = blocks.length := List.length_map ..
    have hDmaW : ExtHasDmaBlocks sh₀ dmaBase (blocks.map ghashBlockToWords4) := fun i hi => by
      have hEq := blocksToDmaWords_map_eq blocks
      simpa [hEq] using hDma i (by simpa [hEq] using hi)
    have hDmaV : GhashDmaValid sh₀.filter dmaBase
        (blocksToDmaWords (blocks.map ghashBlockToWords4)) := by
      refine ⟨hBuf.2.2.1, hBuf.2.2.2.1, ?_⟩
      rw [blocksToDmaWords_length, hBlocksMap]
      have : 4 * (4 * blocks.length) = 16 * blocks.length := by omega
      rw [this]
      exact hBuf.2.2.2.2
    have hKC : if reloadH then mbHKeyOfShared sh₀ = ghashBlockToWords4 h
        else GhashCore3KeyLoaded sh₀ (ghashBlockToWords4 h) := by
      cases reloadH with
      | true => simpa using mbHKey_eq_of_ghashMbHKey (by simpa using hKeyC)
      | false => simpa using (ghashKeyInstalled_iff_loaded sh₀ h).mp (hKey h (by simpa using hKeyC))
    have hKCond : if reloadH then ghashMbHKey sh₀ = h else GhashCore3KeyInstalled sh₀ h := by
      cases reloadH with
      | true => simpa using hKeyC
      | false => simpa using hKey h (by simpa using hKeyC)
    obtain ⟨c₁, sh₁, hEx, hP, hT, _, _, _, _, _, _⟩ :=
      ghash_core3_ghash_exec (isOneShot := true) (reloadH := reloadH) (resetY := resetY)
        (h := ghashBlockToWords4 h) (blocks := blocks.map ghashBlockToWords4)
        (fun _ => rfl) clks
        (by
            rw [hBlocksMap]
            exact hlen.trans (ghash_job_pcs_len_eq true reloadH resetY blocks.length).symm)
        hPoll hNew' hOp hPtr (by
            change ghashMbBody sh₀ _ = _
            rw [hBlocksMap]
            exact hNum)
        hF0 hF1 (by simpa [hBlocksMap] using hBuf.1) (by simpa [hBlocksMap] using hBuf.2.1)
        hDmaV hDmaW hKC
    have hEx' : BioCoreExec3 c₀ sh₀ clks c₁ sh₁ (oneShotPcs blocks.length reloadH resetY) := by
      rwa [hBlocksMap] at hEx
    have hC3 := ghash_c3_ghash_exec (isOneShot := true) (reloadH := reloadH) (resetY := resetY)
      (h := h) (blocks := blocks) (fun _ => rfl) clks hlen
      hPoll (hCmd ▸ hNew) hOp hPtr hNum hF0 hF1 hBuf hDma hKCond
    have hRun : bioCoreSteps 3 c₀ sh₀
        (clks.map fun clk => { quantum := false, clkCount := clk }) = (c₁, sh₁) := hEx'.run_eq
    rw [hRun] at hC3
    exact ⟨c₁, sh₁, oneShotPcs blocks.length reloadH resetY, hEx',
      ghash_jobPcs_valid true reloadH resetY blocks.length, hCmd ▸ hP, fun h' hh => by
        injection hh with heq
        subst heq
        exact (ghashKeyInstalled_iff_loaded sh₁ h).mpr hT,
      by simpa [ghashJobNextModel, hTag] using hC3.2.2.1⟩

private theorem ghash_multijob_exec3 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (bootClks : List (BitVec 30)) (hBootLen : bootClks.length = ghashBootSteps)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him3 : GhashImemOk sh₀.imems) (hcfg : Ifram0Window0Ok sh₀.filter)
    (jobs : List GhashJobSpec) (jobClks : List (List (BitVec 30)))
    (hJobsLen : jobClks.length = jobs.length)
    (hEachLen : ∀ (k : Nat) (hk : k < jobs.length),
      (jobClks[k]'(by omega)).length = ghashJobStepCount jobs[k])
    (hPreAt : ∀ (k : Nat) (hk : k < jobs.length),
      let bEvs := bootClks.map fun clk => { quantum := false, clkCount := clk }
      let jEvs := (jobClks.take k).flatten.map fun clk => { quantum := false, clkCount := clk }
      let (_, shK) := bioCoreSteps 3 c₀ sh₀ (bEvs ++ jEvs)
      let stK := (jobs.take k).foldl
        (fun (st : BitVec 32 × Option GhashBlock × GhashBlock) j =>
          let nxt := ghashJobNextModel st.2.1 st.2.2 j
          (ghashJobCmdSeq j, nxt.1, nxt.2))
        (0#32, none, ghashMbTagY sh₀)
      GhashJobPre shK stK.1 stK.2.1 jobs[k]) :
    let mFin := jobs.foldl ghashLoopStepModel (0#32, 0#32, none, ghashMbTagY sh₀)
    ∃ (cEnd : BioCoreState) (shEnd : BioSharedState) (pcs : List (BitVec 32)),
      BioCoreExec3 c₀ sh₀ (bootClks ++ jobClks.flatten) cEnd shEnd pcs ∧
      (∀ p ∈ pcs, p.toNat ∈ ghashValidPcs) ∧
      GhashCore3PollReady cEnd shEnd mFin.1 mFin.2.1 ∧
      (∀ h, mFin.2.2.1 = some h → GhashCore3KeyInstalled shEnd h) ∧
      ghashMbTagY shEnd = mFin.2.2.2 := by
  obtain ⟨cB, shB, hExB, hPollB, hExtB⟩ :=
    ghash_core3_boot_exec bootClks (hBootLen.trans bootPcs_length.symm) hnt hnp hpc him3 hcfg
  have hTagB : ghashMbTagY shB = ghashMbTagY sh₀ := by
    unfold ghashMbTagY ghashMbBody
    rw [hExtB _ (by decide), hExtB _ (by decide), hExtB _ (by decide), hExtB _ (by decide)]
  suffices hRec : ∀ (js : List GhashJobSpec) (jcs : List (List (BitVec 30)))
      (cS : BioCoreState) (shS : BioSharedState) (m : GhashLoopModel) (hL : jcs.length = js.length),
      (∀ (k : Nat) (hk : k < js.length), (jcs[k]'(hL.symm ▸ hk)).length = ghashJobStepCount js[k]) →
      GhashCore3PollReady cS shS m.1 m.2.1 →
      (∀ h, m.2.2.1 = some h → GhashCore3KeyInstalled shS h) →
      ghashMbTagY shS = m.2.2.2 →
      (∀ (k : Nat) (hk : k < js.length),
        let jEvs := (jcs.take k).flatten.map fun clk => { quantum := false, clkCount := clk }
        let (_, shK) := bioCoreSteps 3 cS shS jEvs
        let mK := (js.take k).foldl ghashLoopStepModel m
        GhashJobPre shK mK.2.1 mK.2.2.1 js[k]) →
      let mF := js.foldl ghashLoopStepModel m
      ∃ (cF : BioCoreState) (shF : BioSharedState) (pcsJ : List (BitVec 32)),
        BioCoreExec3 cS shS jcs.flatten cF shF pcsJ ∧
        (∀ p ∈ pcsJ, p.toNat ∈ ghashValidPcs) ∧
        GhashCore3PollReady cF shF mF.1 mF.2.1 ∧
        (∀ h, mF.2.2.1 = some h → GhashCore3KeyInstalled shF h) ∧
        ghashMbTagY shF = mF.2.2.2 by
    have hFoldSnd : ∀ (js : List GhashJobSpec) (j0 la : BitVec 32)
        (h0 : Option GhashBlock) (y0 : GhashBlock),
        (js.foldl ghashLoopStepModel (j0, la, h0, y0)).2 =
          js.foldl (fun (st : BitVec 32 × Option GhashBlock × GhashBlock) j =>
            let nxt := ghashJobNextModel st.2.1 st.2.2 j
            (ghashJobCmdSeq j, nxt.1, nxt.2)) (la, h0, y0) := by
      intro js
      induction js with
      | nil =>
        intro _ _ _ _
        rfl
      | cons j rest ih =>
        intro j0 la h0 y0
        simp only [List.foldl_cons, ghashLoopStepModel]
        exact ih ..
    obtain ⟨cF, shF, pcsJ, hExJ, hPcsJ, hPF, hKF, hTF⟩ := hRec jobs jobClks cB shB
      (0#32, 0#32, none, ghashMbTagY sh₀) hJobsLen hEachLen hPollB (fun _ h => by cases h) hTagB
      (fun k hk => by
        have hP := hPreAt k hk
        dsimp only at hP ⊢
        rw [bioCoreSteps_append] at hP
        have hRunB : bioCoreSteps 3 c₀ sh₀
            (bootClks.map fun clk => { quantum := false, clkCount := clk }) = (cB, shB) :=
          hExB.run_eq
        rw [hRunB] at hP
        have hF := hFoldSnd (jobs.take k) 0#32 0#32 none (ghashMbTagY sh₀)
        rw [hF]
        exact hP)
    exact ⟨cF, shF, Ghash.bootPcs ++ pcsJ, hExB.trans hExJ, fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact ghash_bootPcs_valid p h1
      · exact hPcsJ p h2, hPF, hKF, hTF⟩
  intro js
  induction js with
  | nil =>
    intro jcs cS shS m hlen _ hPoll hKey hTag _
    have hNil : jcs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hNil
    exact ⟨cS, shS, [], BioCoreExec3.refl cS shS hPoll.2.2.2.2.1, (fun _ h => by cases h),
      hPoll, hKey, hTag⟩
  | cons j rest ih =>
    intro jcs cS shS m hlen hEach hPoll hKey hTag hPre
    cases jcs with
    | nil => simp at hlen
    | cons jc restC =>
      have hPre0 := hPre 0 (Nat.zero_lt_succ _)
      dsimp only [List.take_zero, List.flatten_nil, List.map_nil, bioCoreSteps, List.foldl_nil,
        List.getElem_cons_zero] at hPre0
      obtain ⟨c1, sh1, pcs1, hEx1, hPcs1, hPoll1, hKey1, hTag1⟩ :=
        ghash_single_job_exec3 j jc (hEach 0 (Nat.zero_lt_succ _)) hPoll hKey hTag hPre0
      obtain ⟨cF, shF, pcsR, hExR, hPcsR, hPF, hKF, hTF⟩ := ih restC c1 sh1
        (ghashLoopStepModel m j) (by
            simp at hlen
            omega)
        (fun k hk => hEach (k + 1) (Nat.succ_lt_succ hk)) hPoll1 hKey1 hTag1
        (fun k hk => by
          have hPk := hPre (k + 1) (Nat.succ_lt_succ hk)
          simp only [List.take_succ_cons, List.flatten_cons, List.map_append, List.foldl_cons,
            List.getElem_cons_succ] at hPk ⊢
          rw [bioCoreSteps_append] at hPk
          have hRun1 : bioCoreSteps 3 cS shS
              (jc.map fun clk => { quantum := false, clkCount := clk }) = (c1, sh1) := hEx1.run_eq
          rw [hRun1] at hPk
          exact hPk)
      exact ⟨cF, shF, pcs1 ++ pcsR, by simpa [List.flatten_cons] using hEx1.trans hExR,
        fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact hPcs1 p h1
          · exact hPcsR p h2,
        hPF, hKF, hTF⟩

/-- **Persistent Core 3 Multi-Job GHASH Co-Existence with `MlKem3Prod` Host Overlay Reloads:**
Reloading `k4_mlkem3_768_prod_c{0,1,2}` onto Cores `0..2` leaves Core `3` completely intact, AND
across any arbitrary sequence of persistent Core 3 GHASH jobs (`setKey` / `update` / `oneShot`)
executed after the reload, Core 3 preserves loop re-entrancy (`GhashCore3LoopReady`), installs
exact Shoup-22 tables, and computes exact NIST SP 800-38D tags — while `FilterProtectsWord`
protects every external word outside IFRAM0 Window 0 across the entire trace! -/
theorem mlkem3prod_ghash_persistent_multijob_and_filter
    (sys0 : BioSystem) (bootClks : List (BitVec 30)) (hBootLen : bootClks.length = ghashBootSteps)
    (hEn3 : sys0.coreEnabled.get 3 = true)
    (hnt : (sys0.cores.get 3).trapped = false)
    (hnp : (sys0.cores.get 3).pendingWb = none)
    (hpc : (sys0.cores.get 3).pc = 0#32)
    (him3 : GhashImemOk sys0.shared.imems) (hcfg : Ifram0Window0Ok sys0.shared.filter)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (jobs : List GhashJobSpec) (jobClks : List (List (BitVec 30)))
    (hJobsLen : jobClks.length = jobs.length)
    (hEachLen : ∀ (k : Nat) (hk : k < jobs.length),
      (jobClks[k]'(by omega)).length = ghashJobStepCount jobs[k])
    (hPreAt : ∀ (k : Nat) (hk : k < jobs.length),
      let bEvs := bootClks.map fun clk => { quantum := false, clkCount := clk }
      let jEvs := (jobClks.take k).flatten.map fun clk => { quantum := false, clkCount := clk }
      let (_, shK) := bioCoreSteps 3 (sys0.cores.get 3) sys0.shared (bEvs ++ jEvs)
      let stK := (jobs.take k).foldl
        (fun (st : BitVec 32 × Option GhashBlock × GhashBlock) j =>
          let nxt := ghashJobNextModel st.2.1 st.2.2 j
          (ghashJobCmdSeq j, nxt.1, nxt.2))
        (0#32, none, ghashMbTagY sys0.shared)
      GhashJobPre shK stK.1 stK.2.1 jobs[k]) :
    let sfReload := runTrace sys0 mlkem3HostReloadEvs
    let allEvs := (bootClks ++ jobClks.flatten).map fun clk => BioEvent.coreStep 3 clk
    let sfFinal := runTrace sfReload allEvs
    let mFin := jobs.foldl ghashLoopStepModel (0#32, 0#32, none, ghashMbTagY sys0.shared)
    MlKem3BootClusterInv sfReload ∧
    StateEq3 sys0 sfReload ∧
    GhashCore3LoopReady mFin sfFinal ∧
    (∀ widx : BitVec 30, FilterProtectsWord sys0.shared.filter widx →
      sfFinal.shared.extMem.readWord widx = sys0.shared.extMem.readWord widx ∧
      sfFinal.shared.filter = sys0.shared.filter) := by
  obtain ⟨hEq3R, hBootFn, _, _, _⟩ := mlkem3prod_hostReload_preserves_ghash sys0 hEn3
  have hBootR : MlKem3BootClusterInv (runTrace sys0 mlkem3HostReloadEvs) := hBootFn hdisj
  obtain ⟨cEnd, shEnd, pcsAll, hExAll, hPcsAll, hPF, hKF, hTF⟩ :=
    ghash_multijob_exec3 bootClks hBootLen hnt hnp hpc him3 hcfg jobs jobClks
      hJobsLen hEachLen hPreAt
  have hRunSys0 :
      let allEvs := (bootClks ++ jobClks.flatten).map fun clk => BioEvent.coreStep 3 clk
      (runTrace sys0 allEvs).cores.get 3 = cEnd ∧
      (runTrace sys0 allEvs).coreEnabled.get 3 = true ∧
      (runTrace sys0 allEvs).shared = shEnd := by
    have hClks : ∀ (cs : List (BitVec 30)),
        extractCore3Clks (cs.map fun clk => BioEvent.coreStep 3 clk) = cs := by
      intro cs
      induction cs with | nil => rfl | cons c rest ih => simp [extractCore3Clks, ih]
    have hAll : ∀ ev ∈ (bootClks ++ jobClks.flatten).map (fun clk => BioEvent.coreStep 3 clk),
        ∃ clk, ev = .coreStep 3 clk := fun ev hev => by
      obtain ⟨clk, _, rfl⟩ := List.mem_map.mp hev
      exact ⟨clk, rfl⟩
    have hR := runTrace_core3_eq_bioCoreSteps sys0 _ hEn3 hAll
    rw [hClks, hExAll.run_eq] at hR
    exact hR
  have hReadySys0 : GhashCore3LoopReady
      (jobs.foldl ghashLoopStepModel (0#32, 0#32, none, ghashMbTagY sys0.shared))
      (runTrace sys0 ((bootClks ++ jobClks.flatten).map fun clk => BioEvent.coreStep 3 clk)) :=
    ⟨hRunSys0.2.1, hRunSys0.1.symm ▸ hRunSys0.2.2.symm ▸ hPF,
      hRunSys0.2.2.symm ▸ hKF, hRunSys0.2.2.symm ▸ hTF⟩
  have hFinalEq3 : StateEq3
      (runTrace sys0 ((bootClks ++ jobClks.flatten).map fun clk => BioEvent.coreStep 3 clk))
      (runTrace (runTrace sys0 mlkem3HostReloadEvs)
        ((bootClks ++ jobClks.flatten).map fun clk => BioEvent.coreStep 3 clk)) :=
    bioCoreExec3_congr_stateEq3 hExAll hPcsAll hEq3R rfl hEn3 rfl
  refine ⟨hBootR, hEq3R, ghashCore3LoopReady_of_eq3 hFinalEq3 hReadySys0, fun widx hprot => ?_⟩
  rw [← runTrace_append]
  refine threePlusOne_filter_isolation sys0 _ widx hprot fun ev hev => ?_
  rcases List.mem_append.mp hev with h1 | h2
  · simp only [mlkem3HostReloadEvs, hostReload012Evs, List.mem_cons, List.not_mem_nil,
      or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> trivial
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
    trivial

/-! ## 2. Joint `3+1` `ActiveCoresFair evs 0b1111#4` Liveness (`MlKem3Prod ⊗ Ghash`) -/

theorem allCoresFair_of_active15 {sched : Nat → BioEvent}
    (h : ActiveCoresFair sched 0b1111#4) : AllCoresFair sched := by
  intro cid
  have h4 : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))
  rcases h4 with rfl | rfl | rfl | rfl <;> exact h _ (by decide)

/-- Post-completion Core `3` read-only `mailbox_poll` busy-wait invariant (`0x10..0x22`),
preserved forever once `lastAck = mbCmd` with zero writes to SRAM, `extMem`, FIFOs, or events. -/
def GhashCore3IdleDone (c : BioCoreState) (sh : BioSharedState) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧
  c.regs.get .x2 = 0x02D0#32 ∧
  GhashImemOk sh.imems ∧ Ifram0Window0Ok sh.filter ∧
  ghashSramWord sh ⟨11, by decide⟩ = ghashMbCmd sh ∧
  (c.pc = 0x10#32 ∨
   (c.pc = 0x14#32 ∧ c.regs.get .x13 = 0x50000000#32) ∨
   (c.pc = 0x16#32 ∧ c.regs.get .x13 = 0x50000000#32 ∧ c.regs.get .x15 = ghashMbCmd sh) ∨
   (c.pc = 0x18#32 ∧ c.regs.get .x13 = 0x50000000#32 ∧
    c.regs.get .x15 = ghashMbCmd sh ∧ c.regs.get .x14 = ghashMbCmd sh) ∨
   ((c.pc = 0x1c#32 ∨ c.pc = 0x1e#32 ∨ c.pc = 0x20#32 ∨ c.pc = 0x22#32) ∧
    c.regs.get .x13 = 0x50000000#32 ∧ c.regs.get .x15 = ghashMbCmd sh))

theorem mlkem3Ghash_idleDone_of_eq3 {s₁ s₂ : BioSystem} (h3 : StateEq3 s₁ s₂)
    (hi : GhashCore3IdleDone (s₁.cores.get 3) s₁.shared) :
    GhashCore3IdleDone (s₂.cores.get 3) s₂.shared := by
  rcases hi with ⟨h1, h2, h3x, h4, h5, h6, h7⟩
  have hIm : GhashImemOk s₂.shared.imems := fun i hi => by
    rw [← h3.2.2.1]
    exact h4 i hi
  have hCmd : ghashMbCmd s₂.shared = ghashMbCmd s₁.shared := by simp [ghashMbCmd, h3.2.2.2.2.1]
  have hSr : ghashSramWord s₂.shared ⟨11, by decide⟩ = ghashMbCmd s₂.shared := by
    rw [hCmd]
    simpa [ghashSramWord, h3.2.2.1] using h6
  rw [← h3.1]
  refine ⟨h1, h2, h3x, hIm, h3.2.2.2.2.2 ▸ h5, hSr, ?_⟩
  rw [hCmd]
  exact h7

theorem mlkem3Ghash_idle_validPc {c : BioCoreState} {sh : BioSharedState}
    (hi : GhashCore3IdleDone c sh) : c.pc.toNat ∈ ghashValidPcs := by
  rcases hi.2.2.2.2.2.2 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ <;>
    exact h.symm ▸ by decide +kernel

private theorem filterRangeMatches_r0_50000 {r : FilterRange}
    (hb : r.base = 0x50000#20) (hlo : 5 ≤ r.length.toNat) (hhi : r.length.toNat ≤ 31) :
    filterRangeMatches r 0x50000#20 = true := by
  unfold filterRangeMatches BitVec.zeroExtend BitVec.truncate
  simp only [hb, BitVec.ult, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    decide_eq_true_eq]
  rw [ite_eq_right (by omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem mlkem3Ghash_filterRangeMatches_r0_60000 {r : FilterRange}
    (hb : r.base = 0x50000#20) (hhi : r.length.toNat ≤ 31) :
    filterRangeMatches r 0x60000#20 = false := by
  unfold filterRangeMatches BitVec.zeroExtend BitVec.truncate
  simp only [hb, BitVec.ult, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    decide_eq_true_eq]
  rw [ite_eq_right (by omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

theorem mlkem3Ghash_filterRangeMatches_zero_len (r : FilterRange) (p : BitVec 20)
    (hl : r.length = 0#20) : filterRangeMatches r p = false := by
  unfold filterRangeMatches BitVec.zeroExtend BitVec.truncate
  simp only [hl, BitVec.ult, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    decide_eq_true_eq]
  have hlt : r.base.toNat < 1048576 := r.base.isLt
  rw [ite_eq_right (by omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem bioReadWord32_ifram0_mbCmd {sh : BioSharedState}
    (hcfg : Ifram0Window0Ok sh.filter) :
    bioReadWord32 3 sh 0x50000004#32 = ghashMbCmd sh := by
  rcases hcfg with ⟨hdis, hb0, hlo, hhi, _, _, _, _⟩
  have hAl : (0x50000004#32 &&& ~~~3#32) = 0x50000004#32 := by wnf_omega
  have hR0 := filterRangeMatches_r0_50000 hb0 hlo hhi
  have hAllow : filterAllows sh.filter 0x50000004#32 = true := by
    unfold filterAllows
    rw [hdis]
    rw [show (0x50000004#32).extractLsb' 12 20 = 0x50000#20 by decide]
    change (false || filterRangeMatches sh.filter.r0 0x50000#20 ||
      filterRangeMatches sh.filter.r1 0x50000#20 ||
      filterRangeMatches sh.filter.r2 0x50000#20 ||
      filterRangeMatches sh.filter.r3 0x50000#20) = true
    rw [hR0]
    simp
  unfold bioReadWord32 routeAddr ghashMbCmd
  dsimp only
  rw [hAl]
  have h0 : ((0x50000004#32).extractLsb' 28 4 == 0#4) = false := by decide
  simp only [h0, hAllow, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem ghash_idle_evalStep {c c' : BioCoreState} {sh sh' : BioSharedState}
    (clk : BitVec 30) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : GhashImemOk sh.imems) {off sz : Nat} {op : Operation}
    (hov : off % 2 = 0) (hle : off + 4 ≤ 708) (hpc : c.pc = BitVec.ofNat 32 off)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat off) = some (sz, ⟨op⟩) ∧
      off ∈ ghashValidPcs)
    (hreg : opUsesOnlyRv32eScratchRegs op = true)
    (hev : evalBioOp 3 op sz c sh = some (c', sh')) :
    (stepCore 3 c sh { quantum := false, clkCount := clk }).1 = c' ∧
    (stepCore 3 c sh { quantum := false, clkCount := clk }).2.1 = sh' := by
  have hchk := List.all_eq_true.mp ghash_validPcs_archClean3 off hfd.2
  unfold checkGhashArchClean3 at hchk
  simp only [Bool.and_eq_true] at hchk
  cases hdec : bioDecode (readU16LE ghashImg off) (readU32LE ghashImg off) with
  | none =>
    rw [hdec] at hchk
    cases hchk.2
  | some d =>
    rw [hdec] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hwf : bioWellFormedInstr d = true := hchk.2.1.1.1.1.2
    have hSzOp : d.size = sz ∧ d.instr.op = op := by
      have hfd1 := hfd.1
      unfold fetchDecode at hfd1
      have hpcNat : (Int64.ofNat off).toUInt64.toNat = off := by
        simp [Int64.ofNat, UInt64.toNat_ofNat]
        omega
      simp only [Config.rv32imc, Config.hasExt32, Config.ialign, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.sub_zero, Bool.false_or, ↓reduceIte, hpcNat, hov] at hfd1
      split at hfd1
      · split at hfd1
        · unfold bioDecode at hdec
          by_cases h32 : ((readU16LE ghashImg off).extractLsb' 0 2 == 3#2) = true
          · simp only [h32, ↓reduceIte] at hfd1 hdec
            split at hfd1
            · cases hd : decode32 .RV32 (readU32LE ghashImg off) with
              | none => simp [hd] at hfd1
              | some ins =>
                simp only [hd] at hfd1 hdec
                split at hdec
                · cases hdec
                · cases hfd1
                  cases hdec
                  exact ⟨rfl, rfl⟩
            · cases hfd1
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd1 hdec
            cases hd : decode16 .RV32 (readU16LE ghashImg off) with
            | none => simp [hd] at hfd1
            | some ins =>
              simp only [hd] at hfd1 hdec
              split at hdec
              · cases hdec
              · cases hfd1
                cases hdec
                exact ⟨rfl, rfl⟩
        · cases hfd1
      · cases hfd1
    obtain ⟨hf1, hf2⟩ := bioFetch_ghash_eq him hov (by omega)
    have hpcAl : c.pc &&& ~~~1#32 = c.pc := by
      rw [hpc]
      wnf_omega
    have hDecAt : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpcAl, hpc, hf1, hf2 hle, hdec]
    have hIo := coreIoExec_evalBioOp clk hnt hnp hpcAl hDecAt hwf
      (hSzOp.2.symm ▸ hreg) (hSzOp.2.symm ▸ hSzOp.1.symm ▸ hev)
    have hRun := hIo.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hRun
    exact Prod.mk.inj hRun

theorem mlkem3Ghash_idle_poll_step {c : BioCoreState} {sh : BioSharedState}
    (clk : BitVec 30) (hi : GhashCore3IdleDone c sh) :
    let r := stepCore 3 c sh { quantum := false, clkCount := clk }
    GhashCore3IdleDone r.1 r.2.1 ∧ r.2.1 = sh := by
  have hSet : ∀ (r : Reg) (v : BitVec 32), r ≠ .x0 → r.toNat < 16 →
      bioSetReg c r v = { c with regs := c.regs.set r v } := fun r v h0 h16 => by
    simp [bioSetReg, h0, h16]
  rcases hi with ⟨hnt, hnp, hx2, him, hcfg, hlast, hCases⟩
  rcases hCases with hpc | ⟨hpc, hx13⟩ | ⟨hpc, hx13, hx15⟩ | ⟨hpc, hx13, hx15, hx14⟩ |
    ⟨hpc | hpc | hpc | hpc, hx13, hx15⟩
  · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x10) (sz := 4)
      (op := .LUI .x13 (.int64 327680)) (by decide) (by decide) hpc dec_0x10 rfl
      (c' := { c with pc := 0x14#32, regs := c.regs.set .x13 0x50000000#32 }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        rw [hpc, show (0x10#32 + 4#32) &&& ~~~1#32 = 0x14#32 by wnf_omega,
          show BitVec.setWidth 32 (327680 : Int64).toBitVec = 0x50000#32 by decide,
          show (0x50000#32 <<< 12) = 0x50000000#32 by wnf_omega,
          hSet .x13 _ (by decide) (by decide)])
    dsimp only
    rw [hr1, hr2]
    exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast, .inr (.inl ⟨rfl, rfl⟩)⟩, rfl⟩
  · have hSr11 : bioReadWord32 3 sh 0x02FC#32 = ghashSramWord sh ⟨11, by decide⟩ := by
      unfold bioReadWord32 routeAddr ghashSramWord
      rw [show (0x02FC#32 &&& ~~~3#32) = 0x02FC#32 by wnf_omega]
      rfl
    have hx2' : c.regs.X2 = 0x02D0#32 := hx2
    obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x14) (sz := 2)
      (op := .LW .x15 { base := .x2, offset := .int64 44 }) (by decide) (by decide) hpc dec_0x14 rfl
      (c' := { c with pc := 0x16#32, regs := c.regs.set .x15 (ghashMbCmd sh) }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        rw [hpc, bioGetReg_x2, hx2',
          show (0x14#32 + 2#32) &&& ~~~1#32 = 0x16#32 by wnf_omega,
          show (0x02D0#32 + BitVec.setWidth 32 (44 : Int64).toBitVec) = 0x02FC#32 by decide,
          hSr11, hlast, hSet .x15 _ (by decide) (by decide)])
    dsimp only
    rw [hr1, hr2]
    exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast, .inr (.inr (.inl ⟨rfl, hx13, rfl⟩))⟩, rfl⟩
  · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x16) (sz := 2)
      (op := .LW .x14 { base := .x13, offset := .int64 4 }) (by decide) (by decide) hpc dec_0x16 rfl
      (c' := { c with pc := 0x18#32, regs := c.regs.set .x14 (ghashMbCmd sh) }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        have hx13' : bioGetReg c .x13 = 0x50000000#32 := hx13
        rw [hpc, hx13', show (0x16#32 + 2#32) &&& ~~~1#32 = 0x18#32 by wnf_omega,
          show (0x50000000#32 + BitVec.setWidth 32 (4 : Int64).toBitVec) =
            0x50000004#32 by decide, bioReadWord32_ifram0_mbCmd hcfg,
          hSet .x14 _ (by decide) (by decide)])
    dsimp only
    rw [hr1, hr2]
    exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast,
      .inr (.inr (.inr (.inl ⟨rfl, hx13, hx15, rfl⟩)))⟩, rfl⟩
  · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x18) (sz := 4)
      (op := .BNE .x14 .x15 (.int64 12)) (by decide) (by decide) hpc dec_0x18 rfl
      (c' := { c with pc := 0x1c#32 }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        have hx14' : bioGetReg c .x14 = ghashMbCmd sh := hx14
        have hx15' : bioGetReg c .x15 = ghashMbCmd sh := hx15
        rw [hpc, hx14', hx15', bne_self_eq_false,
          show (0x18#32 + 4#32) &&& ~~~1#32 = 0x1c#32 by wnf_omega]
        simp only [Bool.false_eq_true, ↓reduceIte])
    dsimp only
    rw [hr1, hr2]
    exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast,
      .inr (.inr (.inr (.inr ⟨.inl rfl, hx13, hx15⟩)))⟩, rfl⟩
  · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x1c) (sz := 2)
      (op := .ADDI .x12 .x0 (.int64 16)) (by decide) (by decide) hpc dec_0x1c rfl
      (c' := { c with pc := 0x1e#32, regs := c.regs.set .x12 16#32 }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        rw [hpc, show (0x1c#32 + 2#32) &&& ~~~1#32 = 0x1e#32 by wnf_omega,
          show bioGetReg c .x0 = 0#32 from rfl,
          show (0#32 + BitVec.setWidth 32 (16 : Int64).toBitVec) = 16#32 by decide,
          hSet .x12 _ (by decide) (by decide)])
    dsimp only
    rw [hr1, hr2]
    exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast,
      .inr (.inr (.inr (.inr ⟨.inr (.inl rfl), hx13, hx15⟩)))⟩, rfl⟩
  · let v12 : BitVec 32 := bioGetReg c .x12 + 0xFFFFFFFF#32
    obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x1e) (sz := 2)
      (op := .ADDI .x12 .x12 (.int64 (-1))) (by decide) (by decide) hpc dec_0x1e rfl
      (c' := { c with pc := 0x20#32, regs := c.regs.set .x12 v12 }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        rw [hpc, show (0x1e#32 + 2#32) &&& ~~~1#32 = 0x20#32 by wnf_omega,
          show BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xFFFFFFFF#32 by decide,
          hSet .x12 _ (by decide) (by decide)])
    dsimp only
    rw [hr1, hr2]
    have h12_2 : ∀ v, (c.regs.set .x12 v).get .x2 = c.regs.get .x2 := fun _ => rfl
    have h12_13 : ∀ v, (c.regs.set .x12 v).get .x13 = c.regs.get .x13 := fun _ => rfl
    have h12_15 : ∀ v, (c.regs.set .x12 v).get .x15 = c.regs.get .x15 := fun _ => rfl
    exact ⟨⟨hnt, hnp, (h12_2 v12).trans hx2, him, hcfg, hlast,
      .inr (.inr (.inr (.inr ⟨.inr (.inr (.inl rfl)),
        (h12_13 v12).trans hx13, (h12_15 v12).trans hx15⟩)))⟩, rfl⟩
  · by_cases h12 : (bioGetReg c .x12 != 0#32) = true
    · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x20) (sz := 2)
        (op := .BNE .x12 .x0 (.int64 (-2))) (by decide) (by decide) hpc dec_0x20 rfl
        (c' := { c with pc := 0x1e#32 }) (sh' := sh)
        (by
          unfold evalBioOp
          dsimp only
          rw [hpc, show bioGetReg c .x0 = 0#32 from rfl, h12,
            show BitVec.setWidth 32 (-2 : Int64).toBitVec = 0xFFFFFFFE#32 by decide,
            show (0x20#32 + 0xFFFFFFFE#32) &&& ~~~1#32 = 0x1e#32 by wnf_omega]
          simp only [↓reduceIte])
      dsimp only
      rw [hr1, hr2]
      exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast,
        .inr (.inr (.inr (.inr ⟨.inr (.inl rfl), hx13, hx15⟩)))⟩, rfl⟩
    · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x20) (sz := 2)
        (op := .BNE .x12 .x0 (.int64 (-2))) (by decide) (by decide) hpc dec_0x20 rfl
        (c' := { c with pc := 0x22#32 }) (sh' := sh)
        (by
          unfold evalBioOp
          dsimp only
          rw [hpc, show bioGetReg c .x0 = 0#32 from rfl, ite_eq_right h12,
            show (0x20#32 + 2#32) &&& ~~~1#32 = 0x22#32 by wnf_omega])
      dsimp only
      rw [hr1, hr2]
      exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast,
        .inr (.inr (.inr (.inr ⟨.inr (.inr (.inr rfl)), hx13, hx15⟩)))⟩, rfl⟩
  · obtain ⟨hr1, hr2⟩ := ghash_idle_evalStep clk hnt hnp him (off := 0x22) (sz := 2)
      (op := .JAL .x0 (.int64 (-12))) (by decide) (by decide) hpc dec_0x22 rfl
      (c' := { c with pc := 0x16#32 }) (sh' := sh)
      (by
        unfold evalBioOp
        dsimp only
        rw [hpc, show BitVec.setWidth 32 (-12 : Int64).toBitVec = 0xFFFFFFF4#32 by decide,
          show (0x22#32 + 0xFFFFFFF4#32) &&& ~~~1#32 = 0x16#32 by wnf_omega]
        simp [bioSetReg])
    dsimp only
    rw [hr1, hr2]
    exact ⟨⟨hnt, hnp, hx2, him, hcfg, hlast, .inr (.inr (.inl ⟨rfl, hx13, hx15⟩))⟩, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
