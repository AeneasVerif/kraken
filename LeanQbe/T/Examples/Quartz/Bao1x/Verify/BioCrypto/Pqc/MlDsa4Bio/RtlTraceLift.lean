/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.KahnHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StreamingSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core

/-!
# Unified All-76 `qPicoRv32` Hardware-Reset Lift & `w6_uncached_1bio` End-to-End
(`BioCrypto.Pqc.MlDsa4Bio.RtlTraceLift`)

1. **Generic `evalDsaTrace` → `CoreObsExec` Bridge (`evalDsaTrace_coreObsExec`):**
   Lifts any certified `evalDsaTrace` into exact `CoreObsExec` (`bioCoreSteps`, `CoreIoExec`,
   exact `(pc, memAccess, status)` `bioCoreObsTrace`, `DsaSymMatches`, drained FIFO, and SRAM
   framing).
2. **Unified All-76 `qPicoRv32` Hardware-Reset Lift (`mldsa4Bio_all76_qPicoRv32_from_reset`):**
   Lifts EVERY ONE of the **76** SHA-256-pinned Baochip-1x 4-BIO ML-DSA binaries directly from
   active-low hardware reset (`rstInp.resetn = 0#1`) onto fabricated `1,202`-FF Quartz
   `qPicoRv32.stepFn` (`runPicoCoreStream` + `CoreBoundaryRel`) under arbitrary `BusLive readys`
   wait states and arbitrary non-quantum `envs`.
3. **`w6_uncached_1bio` Reset-to-Halt + CT (`uncached1Bio_end_to_end_core`).**
4. **All-76 Hardware-Reset `NoQuantaRdAt` Witness (`all76_noQuantaRdAt_pc0`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Generic `evalDsaTrace` → `CoreObsExec` Bridge -/

theorem vec4_get_set_ne {α : Type} (v : Vec4 α) (i j : CoreId) (x : α) (hne : j ≠ i) :
    (v.set i x).get j = v.get j := by
  rcases v with ⟨a, b, c, d⟩
  rcases coreId_cases4 i with rfl | rfl | rfl | rfl <;>
    rcases coreId_cases4 j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | rfl

theorem applyBioIoOps_fifoEvents (sh : BioSharedState) (os : List BioIoOp) :
    (applyBioIoOps sh os).fifoEvents = sh.fifoEvents := by
  induction os generalizing sh with
  | nil => rfl
  | cons op rest ih =>
    dsimp only [applyBioIoOps, List.foldl]
    cases op <;> exact ih _

/-- Whether a symbolic trace contains any outgoing FIFO push instruction. -/
def recsHasPush (recs : List (DsaSymState × DsaStepIo × BioObsStep)) : Bool :=
  recs.any fun r => match r.2.1 with | .fifoPush _ _ => true | _ => false

/-- Reflective checker for a standalone single-core trace's FIFO & event-bit soundness. -/
def checkSingleCoreRecs (cid : CoreId)
    (recs : List (DsaSymState × DsaStepIo × BioObsStep))
    (pops : List (BitVec 32)) (ev : BitVec 24) (pushed : Nat) : Bool :=
  match recs with
  | [] => pops.isEmpty
  | (_, io, _) :: rest =>
    match io with
    | .pure | .clkRead | .halt => checkSingleCoreRecs cid rest pops ev pushed
    | .fifoPop f v =>
      match pops with
      | w :: ws => (f == cid) && (w == v) && checkSingleCoreRecs cid rest ws ev pushed
      | [] => false
    | .fifoPush f _ =>
      (f != cid) && decide (pushed < bioFifoDepth) &&
        checkSingleCoreRecs cid rest pops ev (pushed + 1)
    | .evSet m24 => checkSingleCoreRecs cid rest pops (ev ||| m24) pushed
    | .evClr m24 => checkSingleCoreRecs cid rest pops (ev &&& ~~~m24) pushed
    | .evWait m32 =>
      (m32 == 0#32 || (m32 &&& (0#8 ++ ev)) != 0#32) &&
        checkSingleCoreRecs cid rest pops ev pushed

/-- Generic induction lifting ANY certified `evalDsaTrace` into exact `CoreObsExec`. -/
theorem evalDsaTrace_coreObsExec {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
    (hfit : img.imageBytes ≤ 4096) (h1024 : maxWrW ≤ 1024) :
    ∀ {n : Nat} {s0 sf : DsaSymState} {pops : List (BitVec 32)}
      {recs : List (DsaSymState × DsaStepIo × BioObsStep)}
      {ev : BitVec 24} {pushed : Nat} {c : BioCoreState} {sh : BioSharedState}
      {clks : List (BitVec 30)},
      evalDsaTrace img minWrW maxWrW n s0 pops = some (sf, recs) →
      checkSingleCoreRecs cid recs pops ev pushed = true →
      DsaSymMatches img minWrW maxWrW s0 c (sh.imems.get cid) →
      (sh.fifos.get cid).entries = pops →
      (recsHasPush recs = true → ∀ f : FifoId, f ≠ cid → (sh.fifos.get f).entries.length ≤ pushed) →
      sh.eventBits = ev → sh.fifoEvents = {} → clks.length = n →
      ∃ c' sh' ops pcs,
        CoreObsExec cid c sh clks c' sh' ops pcs (recs.map (·.2.2)) ∧
        DsaSymMatches img minWrW maxWrW sf c' (sh'.imems.get cid) ∧
        (sh'.fifos.get cid).entries = [] ∧
        (∀ w, (w < minWrW ∨ maxWrW ≤ w) → w < 1024 →
          (sh'.imems.get cid).readWord (BitVec.ofNat 10 w) =
            (sh.imems.get cid).readWord (BitVec.ofNat 10 w))
  | 0, s0, sf, pops, recs, ev, pushed, c, sh, clks, htr, hchk, hm, hf, _, _, _, hlen => by
    simp only [evalDsaTrace, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl⟩
    cases clks with
    | nil =>
      simp only [checkSingleCoreRecs, List.isEmpty_iff] at hchk
      exact ⟨c, sh, [], [], CoreObsExec.refl cid c sh, hm, hf.trans hchk, fun _ _ _ => rfl⟩
    | cons _ _ => cases hlen
  | n + 1, s0, sf, pops, recs, ev, pushed, c, sh, clks,
      htr, hchk, hm, hf, hoth, hev, hfe, hlen => by
    cases clks with
    | nil => cases hlen
    | cons clk restClks =>
      unfold evalDsaTrace at htr
      dsimp only at htr
      split at htr
      · cases htr
      · rename_i s1 io obs hst
        split at htr
        · cases htr
        · rename_i sf' restRecs htr2
          simp only [Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          have hres := evalDsaStep_sound hfit h1024 hst hm
          have hlenR : restClks.length = n := by
            simp at hlen
            omega
          have hfeOf : ∀ {c1 sh1 ops1 pcs1 obs1},
              CoreObsExec cid c sh [clk] c1 sh1 ops1 pcs1 obs1 →
              sh1.fifoEvents = {} := fun hco => by
            rw [hco.io.comm_eq.2.2.1, applyBioIoOps_fifoEvents, hfe]
          have hpRest : recsHasPush restRecs = true →
              recsHasPush ((s0, io, obs) :: restRecs) = true := fun hr => by
            simp [recsHasPush] at hr ⊢
            exact .inr hr
          cases io with
          | pure =>
            dsimp only [checkSingleCoreRecs] at hchk
            dsimp only [DsaStepResult] at hres
            obtain ⟨c1, sh1, hco1, hm1, hsram1, _, hff1, hev1⟩ := hres clk
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchk hm1 (hff1.symm ▸ hf)
                (fun hr f hne => hff1.symm ▸ hoth (hpRest hr) f hne)
                (hev1.trans hev) (hfeOf hco1) hlenR
            exact ⟨c', sh', [] ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (hsram1 w hout hw)⟩
          | clkRead =>
            dsimp only [checkSingleCoreRecs] at hchk
            dsimp only [DsaStepResult] at hres
            obtain ⟨c1, sh1, hco1, hm1, him1, hff1, hev1⟩ := hres clk
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchk hm1 (hff1.symm ▸ hf)
                (fun hr f hne => hff1.symm ▸ hoth (hpRest hr) f hne)
                (hev1.trans hev) (hfeOf hco1) hlenR
            exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩
          | halt =>
            dsimp only [checkSingleCoreRecs] at hchk
            dsimp only [DsaStepResult] at hres
            obtain ⟨c1, sh1, hco1, hm1, him1, hff1, hev1⟩ := hres clk
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchk hm1 (hff1.symm ▸ hf)
                (fun hr f hne => hff1.symm ▸ hoth (hpRest hr) f hne)
                (hev1.trans hev) (hfeOf hco1) hlenR
            exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩
          | fifoPop fid v =>
            dsimp only [checkSingleCoreRecs] at hchk
            cases pops with
            | nil => cases hchk
            | cons w ws =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              rcases hchk with ⟨⟨rfl, rfl⟩, hchkR⟩
              dsimp only [DsaStepResult] at hres
              obtain ⟨c1, sh1, hco1, hm1, him1, hev1, hff1⟩ := hres.2 ws hf clk
              have hpopE : (sh1.fifos.get fid).entries = ws := by
                rw [hff1, Vec4.get_set_same]
                unfold BioFifo.pop
                rw [hf]
              have hoth1 : recsHasPush restRecs = true →
                  ∀ f, f ≠ fid → (sh1.fifos.get f).entries.length ≤ pushed := fun hr f hne => by
                rw [hff1, vec4_get_set_ne _ _ _ _ hne]
                exact hoth (hpRest hr) f hne
              obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
                evalDsaTrace_coreObsExec hfit h1024 htr2 hchkR hm1 hpopE hoth1
                  (hev1.trans hev) (hfeOf hco1) hlenR
              exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
                fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩
          | fifoPush fid v =>
            dsimp only [checkSingleCoreRecs] at hchk
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hchk
            rcases hchk with ⟨⟨hne, hcap⟩, hchkR⟩
            dsimp only [DsaStepResult] at hres
            have hhp : recsHasPush ((s0, .fifoPush fid v, obs) :: restRecs) = true := by
              simp [recsHasPush]
            have hwr : (sh.fifos.get fid).writable = true := by
              unfold BioFifo.writable
              have hle := hoth hhp fid hne
              exact decide_eq_true (by omega)
            obtain ⟨c1, sh1, hco1, hm1, him1, hev1, hff1⟩ := hres.2 hwr clk
            have hf1 : (sh1.fifos.get cid).entries = pops := by
              rw [hff1, vec4_get_set_ne _ _ _ _ hne.symm]
              exact hf
            have hoth1 : recsHasPush restRecs = true →
                ∀ f, f ≠ cid → (sh1.fifos.get f).entries.length ≤ pushed + 1 :=
              fun _ f hneF => by
                by_cases hfeq : f = fid
                · subst hfeq
                  rw [hff1, Vec4.get_set_same]
                  unfold BioFifo.push
                  simp only [hwr, ↓reduceIte, List.length_append, List.length_singleton]
                  have := hoth hhp f hneF
                  omega
                · rw [hff1, vec4_get_set_ne _ _ _ _ hfeq]
                  have := hoth hhp f hneF
                  omega
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchkR hm1 hf1 hoth1
                (hev1.trans hev) (hfeOf hco1) hlenR
            exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩
          | evSet m24 =>
            dsimp only [checkSingleCoreRecs] at hchk
            dsimp only [DsaStepResult] at hres
            obtain ⟨c1, sh1, hco1, hm1, him1, hff1, hev1⟩ := hres clk
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchk hm1 (hff1.symm ▸ hf)
                (fun hr f hne => hff1.symm ▸ hoth (hpRest hr) f hne)
                (by rw [hev1, hev]) (hfeOf hco1) hlenR
            exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩
          | evClr m24 =>
            dsimp only [checkSingleCoreRecs] at hchk
            dsimp only [DsaStepResult] at hres
            obtain ⟨c1, sh1, hco1, hm1, him1, hff1, hev1⟩ := hres clk
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchk hm1 (hff1.symm ▸ hf)
                (fun hr f hne => hff1.symm ▸ hoth (hpRest hr) f hne)
                (by rw [hev1, hev]) (hfeOf hco1) hlenR
            exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩
          | evWait m32 =>
            dsimp only [checkSingleCoreRecs] at hchk
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
            rcases hchk with ⟨hready, hchkR⟩
            dsimp only [DsaStepResult] at hres
            have hagg : sh.aggregatedEvents = 0#8 ++ ev := by
              rw [aggEvents_of_fifoEvents_empty sh hfe, hev]
            obtain ⟨c1, sh1, hco1, hm1, him1, hff1, hev1⟩ := hres.2 (by rwa [hagg]) clk
            obtain ⟨c', sh', opsR, pcsR, hcoR, hm', hf', hsramR⟩ :=
              evalDsaTrace_coreObsExec hfit h1024 htr2 hchkR hm1 (hff1.symm ▸ hf)
                (fun hr f hne => hff1.symm ▸ hoth (hpRest hr) f hne)
                (hev1.trans hev) (hfeOf hco1) hlenR
            exact ⟨c', sh', _ ++ opsR, [c.pc] ++ pcsR, hco1.trans hcoR, hm', hf',
              fun w hout hw => (hsramR w hout hw).trans (by rw [him1])⟩

/-! ## 2. Unified All-76 `qPicoRv32` Hardware-Reset Lift -/

def binInitSym (b : MlDsa4BioBinary) : DsaSymState :=
  match b with
  | .single .ovlProbe => { x10 := some 0#32, x11 := some 0#32 }
  | _ => {}

def checkBinPostSym (b : MlDsa4BioBinary) (sf : DsaSymState) : Bool :=
  match b with
  | .broadcast fam c =>
    sf.x2 == some (bcastExpectedSp fam) &&
    (!bcastPinsQ fam || sf.x26 == some mldsa4Q32) &&
    (c == 0 || sf.trapped)
  | .overlay _ => sf.trapped
  | .sign fam _ => sf.trapped && sf.x2 == some (signExpectedSp fam) && sf.x26 == some mldsa4Q32
  | .rowMajor _ _ => sf.x26 == some mldsa4Q32
  | .ver _ _ => sf.x26 == some mldsa4Q32
  | .nttc fam _ =>
    sf.x2 == some 0x0ce0#32 &&
    sf.x3 == some (match fam with | .fnt257 => 257#32 | .ntt769 => 769#32)
  | .single .ovlProbe => sf.pc == 0x0eb8
  | .single .uncached1Bio =>
    sf.trapped && sf.x2 == some 0x0bc0#32 && sf.x26 == some mldsa4Q32 && sf.x27 == some mldsa4QInv32
  | .single .fnt257Fused => sf.x2 == some 0x07b0#32 && sf.x27 == some 257#32
  | .single .ntt769Fused => sf.x2 == some 0x07b0#32 && sf.x27 == some 769#32

private def checkBinLiftOne (b : MlDsa4BioBinary) : Bool :=
  match evalDsaTrace b.image (binLiftMinWrW b) (binLiftMaxWrW b) (binLiftLen b)
      (binInitSym b) (binLiftInitFifo b) with
  | none => false
  | some (sf, recs) =>
    (b.image.imageBytes / 4 ≤ binLiftMinWrW b || binLiftMaxWrW b == 0) &&
    decide (binLiftMaxWrW b ≤ 1024) &&
    checkSingleCoreRecs b.coreId recs (binLiftInitFifo b) (binLiftInitEv b) 0 &&
    checkBinPostSym b sf

private theorem all76_binLift_cert (b : MlDsa4BioBinary) : checkBinLiftOne b = true := by
  have hAll : allMlDsa4BioBinaries.all checkBinLiftOne = true := by decide +kernel
  have hmem : b ∈ allMlDsa4BioBinaries := by
    cases b with
    | broadcast fam c =>
      cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | overlay c => rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | sign fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | rowMajor fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | ver fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | nttc fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | single r => cases r <;> decide
  exact List.all_eq_true.mp hAll b hmem

private theorem binPost_of_symMatches (b : MlDsa4BioBinary) {sf : DsaSymState}
    {c' : BioCoreState} {sh' : BioSharedState}
    (hdisj : b.image.imageBytes / 4 ≤ binLiftMinWrW b ∨ binLiftMaxWrW b = 0)
    (hpost : checkBinPostSym b sf = true)
    (hm : DsaSymMatches b.image (binLiftMinWrW b) (binLiftMaxWrW b) sf c' (sh'.imems.get b.coreId))
    (hf : (sh'.fifos.get b.coreId).entries = []) :
    BinLiftPost b c' sh' := by
  refine ⟨imemMatchesDsaImg_of_symMatches hdisj hm, ?_⟩
  cases b with
  | broadcast fam cid =>
    simp only [checkBinPostSym, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hpost
    exact ⟨hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1.1,
      fun hq => hm.2.2.2.2.2.2.2.1 _ (hpost.1.2.resolve_left (by simp [hq])),
      hf, fun hne => hm.2.2.2.2.1.trans (hpost.2.resolve_left hne)⟩
  | overlay cid =>
    exact ⟨hm.2.2.2.2.1.trans hpost, hf⟩
  | sign fam cid =>
    simp only [checkBinPostSym, Bool.and_eq_true, beq_iff_eq] at hpost
    exact ⟨hm.2.2.2.2.1.trans hpost.1.1, hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1.2,
      hm.2.2.2.2.2.2.2.1 _ hpost.2, hf⟩
  | rowMajor fam cid =>
    exact hm.2.2.2.2.2.2.2.1 _ (beq_iff_eq.mp hpost)
  | ver fam cid =>
    exact hm.2.2.2.2.2.2.2.1 _ (beq_iff_eq.mp hpost)
  | nttc fam cid =>
    simp only [checkBinPostSym, Bool.and_eq_true, beq_iff_eq] at hpost
    exact ⟨hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1, hm.2.2.2.2.2.2.1 .x3 (by decide) _ hpost.2⟩
  | single role =>
    cases role with
    | ovlProbe =>
      have hpc := beq_iff_eq.mp hpost
      rw [hm.2.2.1, hpc]
    | uncached1Bio =>
      simp only [checkBinPostSym, Bool.and_eq_true, beq_iff_eq] at hpost
      exact ⟨hm.2.2.2.2.1.trans hpost.1.1.1, hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1.1.2,
        hm.2.2.2.2.2.2.2.1 _ hpost.1.2, hm.2.2.2.2.2.2.2.2 _ hpost.2, hf⟩
    | fnt257Fused =>
      simp only [checkBinPostSym, Bool.and_eq_true, beq_iff_eq] at hpost
      exact ⟨hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1, hm.2.2.2.2.2.2.2.2 _ hpost.2⟩
    | ntt769Fused =>
      simp only [checkBinPostSym, Bool.and_eq_true, beq_iff_eq] at hpost
      exact ⟨hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1, hm.2.2.2.2.2.2.2.2 _ hpost.2⟩

/-- **Unified Direct `1,202`-FF Fabricated `qPicoRv32` Hardware-Reset Lift (All 76 Binaries):**
Lifts EVERY ONE of the **76** SHA-256-pinned 4-BIO ML-DSA binaries directly from active-low
hardware reset (`rstInp.resetn = 0#1`) onto `runPicoCoreStream` + `CoreBoundaryRel` under
arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`. -/
theorem mldsa4Bio_all76_qPicoRv32_from_reset (b : MlDsa4BioBinary)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hprobe0 : b = .single .ovlProbe → core0.regs.X10 = 0#32 ∧ core0.regs.X11 = 0#32)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt b.coreId shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesDsaImg b.image (shared.imems.get b.coreId))
    (hfifo : (shared.fifos.get b.coreId).entries = binLiftInitFifo b)
    (hoth : ∀ f : FifoId, f ≠ b.coreId → (shared.fifos.get f).entries = [])
    (hev : shared.eventBits = binLiftInitEv b)
    (hfev : shared.fifoEvents = {})
    (hPre : ∀ c sh t,
      (∃ es : List BioCoreEnv,
        bioCoreSteps b.coreId (BioCoreState.reset core0) shared es = (c, sh)) →
      StepPrecondStream b.coreId c sh (envs t)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let n := binLiftLen b
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps b.coreId (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream b.coreId qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel b.coreId q' core' shared' ∧
      BinLiftPost b core' shared' := by
  have hc := all76_binLift_cert b
  unfold checkBinLiftOne at hc
  cases htr : evalDsaTrace b.image (binLiftMinWrW b) (binLiftMaxWrW b) (binLiftLen b)
      (binInitSym b) (binLiftInitFifo b) with
  | none =>
    rw [htr] at hc
    cases hc
  | some res =>
    rcases res with ⟨sf, recs⟩
    rw [htr] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hdisj, h1024⟩, hchk⟩, hpost⟩ := hc
    have hfit : b.image.imageBytes ≤ 4096 := by
      have h := (mldsa4Bio_layout_cert b).1
      omega
    have hm0 : DsaSymMatches b.image (binLiftMinWrW b) (binLiftMaxWrW b) (binInitSym b)
        (BioCoreState.reset core0) (shared.imems.get b.coreId) := by
      cases b with
      | single role =>
        cases role with
        | ovlProbe =>
          obtain ⟨hx10, hx11⟩ := hprobe0 rfl
          refine ⟨fun w hw _ => him w hw, fun _ _ h => ?_, rfl, by decide, rfl, rfl,
            fun r _ v hv => ?_, fun _ h => ?_, fun _ h => ?_⟩
          · cases h
          · cases r with
            | x0 =>
              simp only [DsaSymState.getReg, Option.some.injEq] at hv
              subst hv
              rfl
            | x10 =>
              simp only [binInitSym, DsaSymState.getReg, Option.some.injEq] at hv
              subst hv
              exact hx10
            | x11 =>
              simp only [binInitSym, DsaSymState.getReg, Option.some.injEq] at hv
              subst hv
              exact hx11
            | _ => simp [binInitSym, DsaSymState.getReg] at hv
          · cases h
          · cases h
        | _ => exact symMatches_init him rfl rfl rfl
      | _ => exact symMatches_init him rfl rfl rfl
    have hBioStepsApp : ∀ (c : BioCoreState) (sh : BioSharedState) (e1 e2 : List BioCoreEnv),
        let (c1, sh1) := bioCoreSteps b.coreId c sh e1
        bioCoreSteps b.coreId c sh (e1 ++ e2) = bioCoreSteps b.coreId c1 sh1 e2 := by
      intro c sh e1 e2
      induction e1 generalizing c sh with
      | nil => rfl
      | cons e r ih =>
        simp only [List.cons_append, bioCoreSteps]
        rcases stepCore b.coreId c sh e with ⟨c', sh', _⟩
        exact ih c' sh'
    exact coreIoExec_from_reset_to_qPicoRv32 b.coreId q0 core0 shared rstInp envs readys t0
      (binLiftLen b) hlive hregs0 hnqr0 hrst hnqrPc0 hNoQEnv
      (Inv := fun c sh => ∃ es : List BioCoreEnv,
        bioCoreSteps b.coreId (BioCoreState.reset core0) shared es = (c, sh))
      (Post := BinLiftPost b) ⟨[], rfl⟩ hPre
      (fun c sh tRd tWb ⟨es, hes⟩ => by
        let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
        refine ⟨es ++ [e], ?_⟩
        have ha := hBioStepsApp (BioCoreState.reset core0) shared es [e]
        rw [hes] at ha
        rw [ha]
        rfl)
      fun clks hlen => by
        obtain ⟨c', sh', ops, pcs, hco, hm', hf', _⟩ :=
          evalDsaTrace_coreObsExec hfit h1024 htr hchk hm0 hfifo
            (fun _ f hne => by
              rw [hoth f hne]
              exact Nat.le_refl 0) hev hfev hlen
        exact ⟨c', sh', ops, pcs, hco.io, binPost_of_symMatches b hdisj hpost hm' hf'⟩

/-! ## 3. Full Single-Core `w6_uncached_1bio` Session (`bioCoreSteps` + CT) -/

private theorem uncached1Bio_noPush_cert :
    (match evalDsaTrace w6_uncached_1bio 760 761 13 {} [canonicalHaltCmd] with
      | none => false
      | some (_, recs) => !recsHasPush recs) = true := by
  decide +kernel

/-- **Full End-to-End Single-Core `w6_uncached_1bio` Theorem:**
Proves 13-step reset-to-halt `bioCoreSteps` (`sp = 0x0bc0`, `x26 = mldsa4Q32`, `x27 = mldsa4QInv32`,
trapped halt, drained `fifo0`, intact IMEM, secret SRAM framing outside word `760`), AND full
`(pc, memAccess, status)` CT across arbitrary secret SRAM payloads & arbitrary clocks! -/
theorem uncached1Bio_end_to_end_core {c0₁ c0₂ : BioCoreState} {sh0₁ sh0₂ : BioSharedState}
    (clks₁ clks₂ : List (BitVec 30)) (hl₁ : clks₁.length = 13) (hl₂ : clks₂.length = 13)
    (hR₁ : c0₁.pc = 0#32 ∧ c0₁.trapped = false ∧ c0₁.pendingWb = none)
    (hR₂ : c0₂.pc = 0#32 ∧ c0₂.trapped = false ∧ c0₂.pendingWb = none)
    (hIm₁ : ImemMatchesDsaImg w6_uncached_1bio (sh0₁.imems.get 0))
    (hIm₂ : ImemMatchesDsaImg w6_uncached_1bio (sh0₂.imems.get 0))
    (hF₁ : (sh0₁.fifos.get 0).entries = [canonicalHaltCmd])
    (hF₂ : (sh0₂.fifos.get 0).entries = [canonicalHaltCmd])
    (hFe₁ : sh0₁.fifoEvents = {}) (hFe₂ : sh0₂.fifoEvents = {}) :
    let (c₁, sh₁) := bioCoreSteps 0 c0₁ sh0₁ (nonQuantumEnvs clks₁)
    let (c₂, _) := bioCoreSteps 0 c0₂ sh0₂ (nonQuantumEnvs clks₂)
    ImemMatchesDsaImg w6_uncached_1bio (sh₁.imems.get 0) ∧
    c₁.trapped = true ∧ c₁.regs.X2 = 0x0bc0#32 ∧
    c₁.gpioMask = mldsa4Q32 ∧ c₁.eventMask = mldsa4QInv32 ∧
    (sh₁.fifos.get 0).entries = [] ∧
    (∀ w, (w < 760 ∨ 761 ≤ w) → w < 1024 →
      (sh₁.imems.get 0).readWord (BitVec.ofNat 10 w) =
        (sh0₁.imems.get 0).readWord (BitVec.ofNat 10 w)) ∧
    bioCoreObsTrace 0 c0₁ sh0₁ (nonQuantumEnvs clks₁) =
      bioCoreObsTrace 0 c0₂ sh0₂ (nonQuantumEnvs clks₂) ∧
    c₂.trapped = true := by
  have hc := all76_binLift_cert (.single .uncached1Bio)
  have hnp := uncached1Bio_noPush_cert
  unfold checkBinLiftOne at hc
  cases htr : evalDsaTrace w6_uncached_1bio 760 761 13 {} [canonicalHaltCmd] with
  | none =>
    rw [htr] at hnp
    cases hnp
  | some res =>
    rcases res with ⟨sf, recs⟩
    rw [htr] at hnp
    have hnoP : recsHasPush recs = false := Bool.eq_false_iff.mpr (by simp_all)
    have htr' : evalDsaTrace (MlDsa4BioBinary.single .uncached1Bio).image
        (binLiftMinWrW (.single .uncached1Bio)) (binLiftMaxWrW (.single .uncached1Bio))
        (binLiftLen (.single .uncached1Bio)) (binInitSym (.single .uncached1Bio))
        (binLiftInitFifo (.single .uncached1Bio)) = some (sf, recs) := htr
    rw [htr'] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hdisj, h1024⟩, hchk⟩, hpost⟩ := hc
    have hfit : w6_uncached_1bio.imageBytes ≤ 4096 := by
      have h := (mldsa4Bio_layout_cert (.single .uncached1Bio)).1
      dsimp [MlDsa4BioBinary.image, singleImg] at h
      omega
    have hchkEv : ∀ ev : BitVec 24,
        checkSingleCoreRecs 0 recs [canonicalHaltCmd] ev 0 = true := by
      have hnoEv : recs.all (fun r => match r.2.1 with
          | .evSet _ | .evClr _ | .evWait _ => false | _ => true) = true := by
        have h : (match evalDsaTrace w6_uncached_1bio 760 761 13 {} [canonicalHaltCmd] with
          | none => false
          | some (_, rs) => rs.all fun r => match r.2.1 with
              | .evSet _ | .evClr _ | .evWait _ => false | _ => true) = true := by decide +kernel
        rw [htr] at h
        exact h
      have hgen : ∀ (rs : List (DsaSymState × DsaStepIo × BioObsStep)) (ps : List (BitVec 32))
          (e1 e2 : BitVec 24) (k : Nat),
          rs.all (fun r => match r.2.1 with
            | .evSet _ | .evClr _ | .evWait _ => false | _ => true) = true →
          checkSingleCoreRecs 0 rs ps e1 k = true →
          checkSingleCoreRecs 0 rs ps e2 k = true := by
        intro rs
        induction rs with
        | nil =>
          intro _ _ _ _ _ h
          exact h
        | cons r rest ih =>
          intro ps e1 e2 k hall h1
          simp only [List.all_cons, Bool.and_eq_true] at hall
          rcases r with ⟨s, io, obs⟩
          cases io with
          | pure | clkRead | halt => exact ih ps e1 e2 k hall.2 h1
          | fifoPop f v =>
            cases ps with
            | nil => cases h1
            | cons w ws =>
              simp only [checkSingleCoreRecs, Bool.and_eq_true] at h1 ⊢
              exact ⟨h1.1, ih ws e1 e2 k hall.2 h1.2⟩
          | fifoPush f v =>
            simp only [checkSingleCoreRecs, Bool.and_eq_true] at h1 ⊢
            exact ⟨h1.1, ih ps e1 e2 (k + 1) hall.2 h1.2⟩
          | evSet _ | evClr _ | evWait _ => cases hall.1
      intro ev
      exact hgen recs [canonicalHaltCmd] 0#24 ev 0 hnoEv hchk
    obtain ⟨c₁', sh₁', ops₁, pcs₁, hco₁, hm₁, hf₁, hsram₁⟩ :=
      evalDsaTrace_coreObsExec (pushed := 0) hfit h1024 htr (hchkEv sh0₁.eventBits)
        (symMatches_init hIm₁ hR₁.1 hR₁.2.1 hR₁.2.2) hF₁
        (fun hr => by cases hnoP.symm.trans hr) rfl hFe₁ hl₁
    obtain ⟨c₂', sh₂', ops₂, pcs₂, hco₂, hm₂, hf₂, _⟩ :=
      evalDsaTrace_coreObsExec (pushed := 0) hfit h1024 htr (hchkEv sh0₂.eventBits)
        (symMatches_init hIm₂ hR₂.1 hR₂.2.1 hR₂.2.2) hF₂
        (fun hr => by cases hnoP.symm.trans hr) rfl hFe₂ hl₂
    have hp₁ := binPost_of_symMatches (.single .uncached1Bio) hdisj hpost hm₁ hf₁
    have hp₂ := binPost_of_symMatches (.single .uncached1Bio) hdisj hpost hm₂ hf₂
    dsimp only
    rw [hco₁.io.run_eq, hco₂.io.run_eq]
    exact ⟨hp₁.1, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.1, hp₁.2.2.2.2.1, hp₁.2.2.2.2.2,
      hsram₁, hco₁.obs_eq.trans hco₂.obs_eq.symm, hp₂.2.1⟩

/-! ## 4. All-76 Hardware-Reset `NoQuantaRdAt` Witness -/

private def checkFirstWordAllowed (b : MlDsa4BioBinary) : Bool :=
  let w0 := dsaImgWordAt b.image 0
  decide (0 < b.image.imageBytes / 4) &&
  (w0 == 0x00001137#32 || w0 == 0x00001637#32 || w0 == 0x6b90006f#32)

private theorem all76_firstWord_cert (b : MlDsa4BioBinary) : checkFirstWordAllowed b = true := by
  have hAll : allMlDsa4BioBinaries.all checkFirstWordAllowed = true := by decide +kernel
  have hmem : b ∈ allMlDsa4BioBinaries := by
    cases b with
    | broadcast fam c =>
      cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | overlay c => rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | sign fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | rowMajor fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | ver fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | nttc fam c => cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    | single r => cases r <;> decide
  exact List.all_eq_true.mp hAll b hmem

/-- **All-76 Hardware-Reset `NoQuantaRdAt` Witness:**
Every binary `b : MlDsa4BioBinary` loaded into `shared.imems.get b.coreId` satisfies
`NoQuantaRdAt b.coreId shared 0#32`. -/
theorem all76_noQuantaRdAt_pc0 (b : MlDsa4BioBinary) {shared : BioSharedState}
    (him : ImemMatchesDsaImg b.image (shared.imems.get b.coreId)) :
    NoQuantaRdAt b.coreId shared 0#32 := by
  have hc := all76_firstWord_cert b
  unfold checkFirstWordAllowed at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨hpos, hwVal⟩ := hc
  have h0w : (shared.imems.get b.coreId).readWord 0#10 = dsaImgWordAt b.image 0 := him 0 hpos
  have hw0 : bioReadWord32 b.coreId shared 0#32 = dsaImgWordAt b.image 0 := by
    unfold bioReadWord32 routeAddr
    have h0 : ((0#32 &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by decide
    dsimp only
    rw [h0]
    exact h0w
  have hw2 : bioReadWord32 b.coreId shared (0#32 + 2#32) = dsaImgWordAt b.image 0 := by
    rw [← hw0]
    unfold bioReadWord32 routeAddr
    rfl
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  rw [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold bioFetchWord32 bioReadHalf
  rw [hw0, hw2]
  rcases hwVal with (heq | heq) | heq
  all_goals
    rw [heq, picoDecodeAll_eq_direct]
    exact ⟨by decide, by decide⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
