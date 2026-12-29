/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.RtlTraceLift

/-!
# 4-Core Streaming Boot Composition & Full `(pc, memAccess, status)` CT (44 Binaries)
(`BioCrypto.Pqc.MlDsa4Bio.StreamingCompose`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

private def checkPureRecs (recs : List (DsaSymState × DsaStepIo × BioObsStep)) : Bool :=
  recs.all fun r => match r.2.1 with | .pure | .clkRead => true | _ => false

private theorem applyBioIoOps_ext_flt (sh : BioSharedState) (os : List BioIoOp) :
    (applyBioIoOps sh os).extMem = sh.extMem ∧ (applyBioIoOps sh os).filter = sh.filter := by
  induction os generalizing sh with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    dsimp only [applyBioIoOps, List.foldl]
    cases op <;> exact ih _

private theorem evalDsaTrace_pure_sysWave {img : BioCryptoImage} {minWrW maxWrW : Nat}
    (cid : CoreId) (hfit : img.imageBytes ≤ 4096) (h1024 : maxWrW ≤ 1024) :
    ∀ {n : Nat} {s0 sf : DsaSymState} {recs : List (DsaSymState × DsaStepIo × BioObsStep)}
      {bio : BioSystem} (clk : BitVec 30),
      evalDsaTrace img minWrW maxWrW n s0 [] = some (sf, recs) →
      checkPureRecs recs = true →
      bio.coreEnabled.get cid = true →
      DsaSymMatches img minWrW maxWrW s0 (bio.cores.get cid) (bio.shared.imems.get cid) →
      let evs := List.replicate n (BioEvent.coreStep cid clk)
      let bio' := runTrace bio evs
      BioSystemSteps evs bio bio' ∧
      bio'.coreEnabled = bio.coreEnabled ∧
      bio'.shared.fifos = bio.shared.fifos ∧
      bio'.shared.eventBits = bio.shared.eventBits ∧
      bio'.shared.fifoEvents = bio.shared.fifoEvents ∧
      (∀ o, o ≠ cid → bio'.cores.get o = bio.cores.get o ∧
        bio'.shared.imems.get o = bio.shared.imems.get o) ∧
      DsaSymMatches img minWrW maxWrW sf (bio'.cores.get cid) (bio'.shared.imems.get cid) ∧
      bioSysObsTrace cid bio evs = recs.map (·.2.2) ∧
      (∀ o, o ≠ cid → bioSysObsTrace o bio evs =
        List.replicate n
          { pc := (bio.cores.get o).pc
            memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
            status := none })
  | 0, s0, sf, recs, bio, clk, htr, _, _, hm => by
    simp only [evalDsaTrace, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl⟩
    exact ⟨BioSystemSteps.nil bio, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, hm, rfl, fun _ _ =>
      rfl⟩
  | n + 1, s0, sf, recs, bio, clk, htr, hpure, hEn, hm => by
    unfold evalDsaTrace at htr
    dsimp only at htr
    split at htr
    · cases htr
    rename_i s1 io obs hst
    split at htr
    · cases htr
    rename_i sf' restRecs htr2
    simp only [Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl⟩
    simp only [checkPureRecs, List.all_cons, Bool.and_eq_true] at hpure
    rcases hpure with ⟨hioPure, hrestPure⟩
    have hres := evalDsaStep_sound hfit h1024 hst hm
    have hPack : ∀ {c1 sh1 ops},
        CoreObsExec cid
          (bio.cores.get cid) bio.shared [clk] c1 sh1 ops [(bio.cores.get cid).pc] [obs] →
        DsaSymMatches img minWrW maxWrW s1 c1 (sh1.imems.get cid) →
        sh1.fifos = bio.shared.fifos → sh1.eventBits = bio.shared.eventBits →
        (∀ o, o ≠ cid → sh1.imems.get o = bio.shared.imems.get o) →
        ∃ c1 sh1 st1,
          stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk } = (c1, sh1, st1) ∧
          DsaSymMatches img minWrW maxWrW s1 c1 (sh1.imems.get cid) ∧
          sh1.fifos = bio.shared.fifos ∧ sh1.eventBits = bio.shared.eventBits ∧
          sh1.fifoEvents = bio.shared.fifoEvents ∧ sh1.extMem = bio.shared.extMem ∧
          sh1.filter = bio.shared.filter ∧
          (∀ o, o ≠ cid → sh1.imems.get o = bio.shared.imems.get o) ∧
          ({ pc := (bio.cores.get cid).pc
             memAccess := bioCoreMemAccess cid (bio.cores.get cid) bio.shared
             status := some st1 } : BioObsStep) = obs := fun {_ _ ops} hco hm1 hff hev hoth => by
      have hrun := hco.io.run_eq
      have hobs := hco.obs_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps,
        bioCoreObsTrace, List.cons.injEq] at hrun hobs
      rcases hsc : stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk } with ⟨c', sh',
        st'⟩
      rw [hsc] at hrun hobs
      rcases Prod.mk.inj hrun with ⟨rfl, rfl⟩
      have hef := applyBioIoOps_ext_flt bio.shared ops
      exact ⟨c', sh', st', rfl, hm1, hff, hev,
        by rw [hco.io.comm_eq.2.2.1, applyBioIoOps_fifoEvents],
        by rw [hco.io.comm_eq.2.2.2.1, hef.1], by rw [hco.io.comm_eq.2.2.2.2.1, hef.2], hoth,
          hobs.1⟩
    obtain ⟨c1, sh1, st1, hsc, hm1, hff1, hev1, hfe1, hex1, hfl1, hoth1, hobs1⟩ :=
      match io, hres, hioPure with
      | .pure, hres, _ =>
        let ⟨_, _, hco, hm1, _, hoth, hff, hev⟩ := hres clk
        hPack hco hm1 hff hev hoth
      | .clkRead, hres, _ =>
        let ⟨_, _, hco, hm1, him1, hff, hev⟩ := hres clk
        hPack hco hm1 hff hev (fun _ _ => by rw [him1])
    have hsys1 : stepSystem bio (.coreStep cid clk) =
        ({ cores := bio.cores.set cid c1, coreEnabled := bio.coreEnabled,
           quantumEpoch := bio.quantumEpoch, shared := sh1 }, some st1) := by
      unfold stepSystem
      simp only [hEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsc]
    let bio1 := (stepSystem bio (.coreStep cid clk)).1
    have hbio1 : bio1 =
        { cores := bio.cores.set cid c1, coreEnabled := bio.coreEnabled,
          quantumEpoch := bio.quantumEpoch, shared := sh1 } := congrArg Prod.fst hsys1
    have htr2' : evalDsaTrace img minWrW maxWrW n s1 [] = some (sf', restRecs) := by cases io <;>
      exact htr2
    have hih := evalDsaTrace_pure_sysWave cid hfit h1024 (bio := bio1) clk htr2' hrestPure
      (hbio1.symm ▸ hEn) (by
          rw [hbio1, Vec4.get_set_same]
          exact hm1)
    refine ⟨BioSystemSteps.cons rfl hih.1, hih.2.1.trans (by rw [hbio1]),
      hih.2.2.1.trans (hbio1.symm ▸ hff1), hih.2.2.2.1.trans (hbio1.symm ▸ hev1),
      hih.2.2.2.2.1.trans (hbio1.symm ▸ hfe1), fun o hne =>
        let ⟨hcO, hiO⟩ := hih.2.2.2.2.2.1 o hne
        ⟨hcO.trans (hbio1.symm ▸ vec4_get_set_ne _ _ _ _ hne),
          hiO.trans (hbio1.symm ▸ hoth1 o hne)⟩,
      hih.2.2.2.2.2.2.1, by
        simp only [List.replicate_succ, bioSysObsTrace, hsys1, ↓reduceIte, List.map_cons]
        congr 1
        rw [← hbio1]
        exact hih.2.2.2.2.2.2.2.1,
      fun o hne => by
        simp only [List.replicate_succ, bioSysObsTrace, hsys1]
        have hco : bio1.cores.get o = bio.cores.get o := hbio1.symm ▸ vec4_get_set_ne _ _ _ _ hne
        have him : bio1.shared.imems.get o = bio.shared.imems.get o := hbio1.symm ▸ hoth1 o hne
        have hma1 : bioCoreMemAccess o (bio1.cores.get o) bio1.shared =
            bioCoreMemAccess o (bio.cores.get o) bio.shared := by
          unfold bioCoreMemAccess bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
          rw [hco, him,
            show bio1.shared.extMem = bio.shared.extMem by
              rw [hbio1]
              exact hex1,
            show bio1.shared.filter = bio.shared.filter by
              rw [hbio1]
              exact hfl1]
        rw [← hbio1, hih.2.2.2.2.2.2.2.2 o hne, congrArg BioCoreState.pc hco, hma1,
          ite_eq_right (fun heq => hne heq.symm)]⟩

private theorem bioSysObsTrace_append (o : CoreId) (bio : BioSystem) (evs₁ evs₂ : List BioEvent) :
    bioSysObsTrace o bio (evs₁ ++ evs₂) =
      bioSysObsTrace o bio evs₁ ++ bioSysObsTrace o (runTrace bio evs₁) evs₂ := by
  induction evs₁ generalizing bio with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, bioSysObsTrace, runTrace]
    rw [ih]
    rfl

private def allStreaming4Fams : List Streaming4Fam :=
  [.rowMajor .rm44I32, .rowMajor .rm44Ovl, .rowMajor .rm65I32, .rowMajor .rm65Ovl,
   .rowMajor .rm87I32, .rowMajor .rm87Ovl, .ver .ver44, .ver .ver65, .ver .ver87,
   .nttc .fnt257, .nttc .ntt769]

private def checkStreamingEndObs (img : BioCryptoImage) (stf : DsaSymState) : Bool :=
  !stf.trapped && stf.pc % 2 == 0 && stf.pc + 4 ≤ 4 * (img.imageBytes / 4) &&
  (match decodeMemAccessSpec (dsaImgHalfAt img stf.pc) (dsaImgWord32At img stf.pc) with
   | none => true
   | some (_, rs1, _, _) => rs1 == 10#5 && stf.x10 == some 0x0f80#32)

private def checkStreamingCore (sf : Streaming4Fam) (c : CoreId) : Bool :=
  let b := streaming4Bin sf c
  match evalDsaTrace b.image (b.image.imageBytes / 4) 1024 (streaming4BootLen sf c) {} [] with
  | none => false
  | some (stf, recs) =>
    checkPureRecs recs && checkBinPostSym b stf && checkStreamingEndObs b.image stf &&
    (decodeMemAccessSpec (dsaImgHalfAt b.image 0) (dsaImgWord32At b.image 0) == none) &&
    decide (0 < b.image.imageBytes / 4)

private theorem all44_streaming_cert (sf : Streaming4Fam) (c : CoreId) :
    checkStreamingCore sf c = true :=
  List.all_eq_true.mp (List.all_eq_true.mp
    (by decide +kernel : allStreaming4Fams.all (fun s =>
      ([0, 1, 2, 3] : List CoreId).all (checkStreamingCore s)) = true)
    sf (by cases sf with | rowMajor f | ver f | nttc f => cases f <;> decide))
    c (by rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide)

private theorem streaming_end_memAccess {img : BioCryptoImage} {c : CoreId}
    {stf : DsaSymState} {core : BioCoreState} {sh : BioSharedState}
    (hfit : img.imageBytes ≤ 4096) (hend : checkStreamingEndObs img stf = true)
    (hm : DsaSymMatches img (img.imageBytes / 4) 1024 stf core (sh.imems.get c)) :
    bioCoreMemAccess c core sh =
      (decodeMemAccessSpec (dsaImgHalfAt img stf.pc) (dsaImgWord32At img stf.pc)).map
        fun (isWr, _, off, sz) => (isWr, 0x0f80#32 + off, sz) := by
  unfold checkStreamingEndObs at hend
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hend
  obtain ⟨⟨⟨hnt, heven⟩, hbd⟩, hspec⟩ := hend
  have him := imemMatchesDsaImg_of_symMatches (.inl (Nat.le_refl _)) hm
  have hpcAl : core.pc &&& ~~~1#32 = BitVec.ofNat 32 stf.pc :=
    hm.2.2.1 ▸ pc32_of_even_nat stf.pc heven hm.2.2.2.1
  have hw0 := him (stf.pc / 4) (by omega)
  have hw1 := him ((stf.pc + 2) / 4) (by omega)
  have hfh : bioFetchHalf c sh (core.pc &&& ~~~1#32) = dsaImgHalfAt img stf.pc :=
    hpcAl ▸ bioFetchHalf_of_word heven (by omega) hw0
  have hfw : bioFetchWord32 c sh (core.pc &&& ~~~1#32) = dsaImgWord32At img stf.pc :=
    hpcAl ▸ bioFetchWord32_of_words heven (by omega) hw0 hw1
  unfold bioCoreMemAccess
  rw [hm.2.2.2.2.1, hnt]
  simp only [Bool.false_eq_true, ↓reduceIte, hfh, hfw]
  cases hdm : decodeMemAccessSpec (dsaImgHalfAt img stf.pc) (dsaImgWord32At img stf.pc) with
  | none => rfl
  | some spec =>
    rcases spec with ⟨isWr, rs1, off, sz⟩
    rw [hdm] at hspec
    simp only [Bool.and_eq_true, beq_iff_eq] at hspec
    obtain ⟨rfl, hx10⟩ := hspec
    have hread : bioGprVal core 10#5 = 0x0f80#32 := hm.2.2.2.2.2.2.1 .x10 (by decide) 0x0f80#32 hx10
    simp [hread]

private theorem streaming_boot_post_core (sf : Streaming4Fam) (c : CoreId)
    {stf : DsaSymState} {core : BioCoreState} {im : Imem}
    (hpost : checkBinPostSym (streaming4Bin sf c) stf = true)
    (hm : DsaSymMatches (streaming4Img sf c) ((streaming4Img sf c).imageBytes / 4) 1024
      stf core im) :
    ImemMatchesDsaImg (streaming4Img sf c) im ∧
    match sf with
    | .rowMajor _ | .ver _ => core.gpioMask = mldsa4Q32
    | .nttc fam =>
      core.regs.X2 = 0x0ce0#32 ∧
      core.regs.X3 = match fam with | .fnt257 => 257#32 | .ntt769 => 769#32 := by
  refine ⟨imemMatchesDsaImg_of_symMatches (.inl (Nat.le_refl _)) hm, ?_⟩
  cases sf with
  | rowMajor _ | ver _ => exact hm.2.2.2.2.2.2.2.1 _ (beq_iff_eq.mp hpost)
  | nttc _ =>
    simp only [streaming4Bin, checkBinPostSym, Bool.and_eq_true, beq_iff_eq] at hpost
    exact ⟨hm.2.2.2.2.2.2.1 .x2 (by decide) _ hpost.1, hm.2.2.2.2.2.2.1 .x3 (by decide) _ hpost.2⟩

/-- **All 11 Streaming 4-Core Families (`44` Binaries: `rowMajor`, `ver`, `nttc`) Boot & CT.** -/
theorem streaming4_boot_compose (sf : Streaming4Fam)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf)) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf)) bio0₂) :
    let evs₁ := streaming4CanonicalEvs sf clk₁
    let evs₂ := streaming4CanonicalEvs sf clk₂
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ bio0₁ (runTrace bio0₁ evs₁) ∧
    BioSystemSteps evs₂ bio0₂ (runTrace bio0₂ evs₂) ∧
    Streaming4BootPost sf (runTrace bio0₁ evs₁) ∧
    Streaming4BootPost sf (runTrace bio0₂ evs₂) ∧
    (∀ cid : CoreId, bioSysObsTrace cid bio0₁ evs₁ = bioSysObsTrace cid bio0₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  have hspec : ∀ c : CoreId, ∃ stf recs,
      evalDsaTrace (streaming4Img sf c) ((streaming4Img sf c).imageBytes / 4) 1024
        (streaming4BootLen sf c) {} [] = some (stf, recs) ∧
      checkPureRecs recs = true ∧ checkBinPostSym (streaming4Bin sf c) stf = true ∧
      checkStreamingEndObs (streaming4Img sf c) stf = true ∧
      decodeMemAccessSpec (dsaImgHalfAt (streaming4Img sf c) 0)
        (dsaImgWord32At (streaming4Img sf c) 0) = none ∧
      0 < (streaming4Img sf c).imageBytes / 4 ∧
      (streaming4Img sf c).imageBytes ≤ 4096 := fun c => by
    have hc := all44_streaming_cert sf c
    unfold checkStreamingCore at hc
    have himEq : (streaming4Bin sf c).image = streaming4Img sf c := by cases sf <;> rfl
    dsimp only at hc
    rw [himEq] at hc
    cases htr : evalDsaTrace (streaming4Img sf c) ((streaming4Img sf c).imageBytes / 4) 1024
        (streaming4BootLen sf c) {} [] with
    | none =>
      rw [htr] at hc
      cases hc
    | some res =>
      rcases res with ⟨stf, recs⟩
      rw [htr] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have hfit : (streaming4Img sf c).imageBytes ≤ 4096 := by
        have h := (mldsa4Bio_layout_cert (streaming4Bin sf c)).1
        rw [himEq] at h
        omega
      exact ⟨stf, recs, rfl, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2, hfit⟩
  obtain ⟨st0, recs0, htr0, hp0, hpost0, hend0, _, _, hfit0⟩ := hspec 0
  obtain ⟨st1, recs1, htr1, hp1, hpost1, hend1, _, _, hfit1⟩ := hspec 1
  obtain ⟨st2, recs2, htr2, hp2, hpost2, hend2, _, _, hfit2⟩ := hspec 2
  obtain ⟨st3, recs3, htr3, hp3, hpost3, hend3, _, _, hfit3⟩ := hspec 3
  have hmaAt0 : ∀ {b0 b : BioSystem}
    (hR : CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf)) b0)
      (c : CoreId), b.cores.get c = b0.cores.get c → b.shared.imems.get c = b0.shared.imems.get c →
      (b.cores.get c).pc = 0#32 ∧ bioCoreMemAccess c (b.cores.get c) b.shared = none := by
    intro b0 b hR c hcEq hiEq
    have hmc : (15#4 : BitVec 4).getLsbD c.val = true := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hpc0, htr0', _, _, _⟩ := hR.2.1 c hmc
    have ⟨_, _, _, _, _, _, hnone, hpos, hfit⟩ := hspec c
    have hpc : (b.cores.get c).pc = 0#32 := (congrArg BioCoreState.pc hcEq).trans hpc0
    have htr : (b.cores.get c).trapped = false := (congrArg BioCoreState.trapped hcEq).trans htr0'
    have hw0 : (b.shared.imems.get c).readWord 0#10 = dsaImgWordAt (streaming4Img sf c) 0 :=
      hiEq ▸ hR.2.2.2.2.2.2 c 0 hpos
    have hfh : bioFetchHalf c b.shared 0#32 = dsaImgHalfAt (streaming4Img sf c) 0 :=
      bioFetchHalf_of_word (by decide) (by omega) hw0
    have hfw : bioFetchWord32 c b.shared 0#32 = dsaImgWord32At (streaming4Img sf c) 0 :=
      bioFetchWord32_of_words (by decide) (by omega) hw0 hw0
    refine ⟨hpc, ?_⟩
    unfold bioCoreMemAccess
    simp only [htr, Bool.false_eq_true, ↓reduceIte, hpc, show (0#32 &&& ~~~1#32) = 0#32 by decide,
      hfh, hfw, hnone]
  let endObs (c : CoreId) (stf : DsaSymState) : BioObsStep :=
    { pc := BitVec.ofNat 32 stf.pc
      memAccess := (decodeMemAccessSpec (dsaImgHalfAt (streaming4Img sf c) stf.pc)
        (dsaImgWord32At (streaming4Img sf c) stf.pc)).map
        fun (isWr, _, off, sz) => (isWr, 0x0f80#32 + off, sz)
      status := none }
  let initObs : BioObsStep := { pc := 0#32, memAccess := none, status := none }
  have hrun : ∀ {b0} (clk : BitVec 30),
      CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf)) b0 →
      let evs := streaming4CanonicalEvs sf clk
      BioSystemSteps evs b0 (runTrace b0 evs) ∧
      Streaming4BootPost sf (runTrace b0 evs) ∧
      (∀ cid : CoreId, bioSysObsTrace cid b0 evs =
        match cid.val with
        | 0 => recs0.map (·.2.2) ++
            List.replicate (streaming4BootLen sf 1) (endObs 0 st0) ++
            List.replicate (streaming4BootLen sf 2) (endObs 0 st0) ++
            List.replicate (streaming4BootLen sf 3) (endObs 0 st0)
        | 1 => List.replicate (streaming4BootLen sf 0) initObs ++
            recs1.map (·.2.2) ++
            List.replicate (streaming4BootLen sf 2) (endObs 1 st1) ++
            List.replicate (streaming4BootLen sf 3) (endObs 1 st1)
        | 2 => List.replicate (streaming4BootLen sf 0) initObs ++
            List.replicate (streaming4BootLen sf 1) initObs ++
            recs2.map (·.2.2) ++
            List.replicate (streaming4BootLen sf 3) (endObs 2 st2)
        | _ => List.replicate (streaming4BootLen sf 0) initObs ++
            List.replicate (streaming4BootLen sf 1) initObs ++
            List.replicate (streaming4BootLen sf 2) initObs ++
            recs3.map (·.2.2)) := by
    intro b0 clk hR
    have hEn : ∀ c : CoreId, b0.coreEnabled.get c = true := fun c => by
      rw [hR.1 c]
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    have hInitM : ∀ c : CoreId,
        DsaSymMatches (streaming4Img sf c) ((streaming4Img sf c).imageBytes / 4) 1024 {}
          (b0.cores.get c) (b0.shared.imems.get c) := fun c =>
      let ⟨hpc, htr, hpw, _, _⟩ :=
        hR.2.1 c (by rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide)
      symMatches_init (hR.2.2.2.2.2.2 c) hpc htr hpw
    have w0 := evalDsaTrace_pure_sysWave 0 hfit0 (Nat.le_refl _) clk htr0 hp0 (hEn 0) (hInitM 0)
    let b1 := runTrace b0 (List.replicate (streaming4BootLen sf 0) (.coreStep 0 clk))
    have e01 := w0.2.2.2.2.2.1 1 (by decide)
    have w1 := evalDsaTrace_pure_sysWave 1 hfit1 (Nat.le_refl _) (bio := b1) clk htr1 hp1
      (w0.2.1.symm ▸ hEn 1) (e01.1.symm ▸ e01.2.symm ▸ hInitM 1)
    let b2 := runTrace b1 (List.replicate (streaming4BootLen sf 1) (.coreStep 1 clk))
    have e12 := w1.2.2.2.2.2.1 2 (by decide)
    have e02 := w0.2.2.2.2.2.1 2 (by decide)
    have w2 := evalDsaTrace_pure_sysWave 2 hfit2 (Nat.le_refl _) (bio := b2) clk htr2 hp2
      ((w1.2.1.trans w0.2.1).symm ▸ hEn 2)
        ((e12.1.trans e02.1).symm ▸ (e12.2.trans e02.2).symm ▸ hInitM 2)
    let b3 := runTrace b2 (List.replicate (streaming4BootLen sf 2) (.coreStep 2 clk))
    have e23 := w2.2.2.2.2.2.1 3 (by decide)
    have e13 := w1.2.2.2.2.2.1 3 (by decide)
    have e03 := w0.2.2.2.2.2.1 3 (by decide)
    have w3 := evalDsaTrace_pure_sysWave 3 hfit3 (Nat.le_refl _) (bio := b3) clk htr3 hp3
      (((w2.2.1.trans w1.2.1).trans w0.2.1).symm ▸ hEn 3)
      (((e23.1.trans e13.1).trans e03.1).symm ▸ ((e23.2.trans e13.2).trans e03.2).symm ▸ hInitM 3)
    have hm0_b1 := w0.2.2.2.2.2.2.1
    have f10 := w1.2.2.2.2.2.1 0 (by decide)
    have hm0_b2 := f10.1.symm ▸ f10.2.symm ▸ hm0_b1
    have f20 := w2.2.2.2.2.2.1 0 (by decide)
    have hm0_b3 := f20.1.symm ▸ f20.2.symm ▸ hm0_b2
    have f30 := w3.2.2.2.2.2.1 0 (by decide)
    have hm0_b4 := f30.1.symm ▸ f30.2.symm ▸ hm0_b3
    have hm1_b2 := w1.2.2.2.2.2.2.1
    have f21 := w2.2.2.2.2.2.1 1 (by decide)
    have hm1_b3 := f21.1.symm ▸ f21.2.symm ▸ hm1_b2
    have f31 := w3.2.2.2.2.2.1 1 (by decide)
    have hm1_b4 := f31.1.symm ▸ f31.2.symm ▸ hm1_b3
    have hm2_b3 := w2.2.2.2.2.2.2.1
    have f32 := w3.2.2.2.2.2.1 2 (by decide)
    have hm2_b4 := f32.1.symm ▸ f32.2.symm ▸ hm2_b3
    have hm3_b4 := w3.2.2.2.2.2.2.1
    have hma2_b1 := hmaAt0 hR 2 e02.1 e02.2
    have hma3_b1 := hmaAt0 hR 3 e03.1 e03.2
    have hma3_b2 := hmaAt0 hR 3 (e13.1.trans e03.1) (e13.2.trans e03.2)
    have hp0_4 := streaming_boot_post_core sf 0 hpost0 hm0_b4
    have hp1_4 := streaming_boot_post_core sf 1 hpost1 hm1_b4
    have hp2_4 := streaming_boot_post_core sf 2 hpost2 hm2_b4
    have hp3_4 := streaming_boot_post_core sf 3 hpost3 hm3_b4
    refine ⟨by
        unfold streaming4CanonicalEvs
        rw [runTrace_append, runTrace_append, runTrace_append]
        exact bioSystemSteps_append
          (bioSystemSteps_append (bioSystemSteps_append w0.1 w1.1) w2.1) w3.1,
      by
        unfold streaming4CanonicalEvs
        rw [runTrace_append, runTrace_append, runTrace_append]
        refine ⟨fun cid => by
            rcases coreId_cases4 cid with rfl | rfl | rfl | rfl
            · exact hp0_4.1
            · exact hp1_4.1
            · exact hp2_4.1
            · exact hp3_4.1,
          fun cid => by
            rcases coreId_cases4 cid with rfl | rfl | rfl | rfl
            · exact hp0_4.2
            · exact hp1_4.2
            · exact hp2_4.2
            · exact hp3_4.2⟩,
      fun cid => ?_⟩
    unfold streaming4CanonicalEvs
    rw [bioSysObsTrace_append, bioSysObsTrace_append, bioSysObsTrace_append,
      runTrace_append, runTrace_append, runTrace_append]
    rcases coreId_cases4 cid with rfl | rfl | rfl | rfl
    · rw [w0.2.2.2.2.2.2.2.1, w1.2.2.2.2.2.2.2.2 0 (by decide),
        w2.2.2.2.2.2.2.2.2 0 (by decide), w3.2.2.2.2.2.2.2.2 0 (by decide),
        hm0_b1.2.2.1, hm0_b2.2.2.1, hm0_b3.2.2.1,
        streaming_end_memAccess hfit0 hend0 hm0_b1, streaming_end_memAccess hfit0 hend0 hm0_b2,
        streaming_end_memAccess hfit0 hend0 hm0_b3]
      rfl
    · rw [w0.2.2.2.2.2.2.2.2 1 (by decide), w1.2.2.2.2.2.2.2.1,
        w2.2.2.2.2.2.2.2.2 1 (by decide), w3.2.2.2.2.2.2.2.2 1 (by decide),
        (hmaAt0 hR 1 rfl rfl).1, (hmaAt0 hR 1 rfl rfl).2, hm1_b2.2.2.1, hm1_b3.2.2.1,
        streaming_end_memAccess hfit1 hend1 hm1_b2, streaming_end_memAccess hfit1 hend1 hm1_b3]
      rfl
    · rw [w0.2.2.2.2.2.2.2.2 2 (by decide), w1.2.2.2.2.2.2.2.2 2 (by decide),
        w2.2.2.2.2.2.2.2.1, w3.2.2.2.2.2.2.2.2 2 (by decide),
        (hmaAt0 hR 2 rfl rfl).1, (hmaAt0 hR 2 rfl rfl).2, hma2_b1.1, hma2_b1.2,
        hm2_b3.2.2.1, streaming_end_memAccess hfit2 hend2 hm2_b3]
      rfl
    · rw [w0.2.2.2.2.2.2.2.2 3 (by decide), w1.2.2.2.2.2.2.2.2 3 (by decide),
        w2.2.2.2.2.2.2.2.2 3 (by decide), w3.2.2.2.2.2.2.2.1,
        (hmaAt0 hR 3 rfl rfl).1, (hmaAt0 hR 3 rfl rfl).2, hma3_b1.1, hma3_b1.2,
        hma3_b2.1, hma3_b2.2]
      rfl
  have hr₁ := hrun clk₁ hR₁
  have hr₂ := hrun clk₂ hR₂
  exact ⟨fun ev hev => by
      unfold streaming4CanonicalEvs at hev
      simp only [List.mem_append, List.mem_replicate] at hev
      rcases hev with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> trivial,
    hr₁.1, hr₂.1, hr₁.2.1, hr₂.2.1, fun cid => (hr₁.2.2 cid).trans (hr₂.2.2 cid).symm,
    fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
