/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.SuiteSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.Ovl3Exec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.Lane3FusedExec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.KahnCompose
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.KahnDz3
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.RtlLift
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.ThreePlusOneLiveness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne

/-!
# End-to-End 3-BIO ML-DSA Verification Across ALL 15 Binaries (`Pqc.MlDsa3Bio.EndToEnd`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Architectural Isolation & Reload Spec Predicates -/

/-- Pure zero-Kraken-TCB Core `3` partition preservation. -/
def Core3Untouched (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores.get 3 = s₂.cores.get 3 ∧
  s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 ∧
  s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
  s₁.shared.fifos.get 3 = s₂.shared.fifos.get 3 ∧
  s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter

/-- Pure zero-Kraken-TCB BDMA filter protection predicate for external-memory word `widx`. -/
def ProtectedExtWord (cfg : FilterConfig) (widx : BitVec 30) : Prop :=
  cfg.disableFilterMem = false ∧
  let page := widx.extractLsb' 10 20
  filterRangeMatches cfg.r0 page = false ∧
  filterRangeMatches cfg.r1 page = false ∧
  filterRangeMatches cfg.r2 page = false ∧
  filterRangeMatches cfg.r3 page = false ∧
  widx ≠ cfg.periGutter.extractLsb' 2 30 ∧
  widx ≠ cfg.memGutter.extractLsb' 2 30

/-- Pure zero-Kraken-TCB host reload sequence loading `im0..im2` onto Cores `0..2`. -/
def mldsa3BioHostReload012Evs (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) : List BioEvent :=
  [ .host (.setCoreCtrl (if en3 then 0b1000#4 else 0b0000#4) 0b0111#4),
    .host (.loadImem 0 0#10 im0),
    .host (.loadImem 1 0#10 im1),
    .host (.loadImem 2 0#10 im2),
    .host (.setCoreCtrl (if en3 then 0b1111#4 else 0b0111#4) 0b0000#4) ]

/-- Post-load Cluster-`012` readiness for dynamic `w5_ovl3_probe` execution at `pc = 0#32`. -/
def Ovl3ProbeLoadedReady (s : BioSystem) : Prop :=
  (∀ c : Lane3, s.coreEnabled.get (laneCoreId c) = true) ∧
  (∀ c : Lane3, (s.shared.fifos.get (laneCoreId c)).entries = []) ∧
  (∀ c : Lane3,
    ImemMatchesImage (s.shared.imems.get (laneCoreId c)) w5_ovl3_probe ∧
    (s.cores.get (laneCoreId c)).pendingWb = none ∧
    (s.cores.get (laneCoreId c)).trapped = false ∧
    (s.cores.get (laneCoreId c)).pc = 0#32)

private theorem ovl3ProbeClusterInv012_of_loaded {s : BioSystem} (h : Ovl3ProbeLoadedReady s) :
    Ovl3ProbeClusterInv012 s :=
  ⟨h.1, h.2.1, fun c => ⟨(h.2.2 c).1, (h.2.2 c).2.1, .inr ⟨(h.2.2 c).2.2.1, .inl (h.2.2 c).2.2.2⟩⟩⟩

/-! ## 2. Headline 1 — All 15 Binaries Static Certification & FIPS 204 `.rodata` Spec -/

theorem mldsa_3bio_all15_static_and_fips204_cert (c : Lane3) (dv : Dz3Variant)
    (fv : FusedKronVariant) :
    allMlDsa3BioImages = allMlDsaW53BioConvergedImages ∧
    allMlDsa3BioImages.length = 15 ∧
    (checkPqcCryptoImage (lane3Img c) = true ∧
      bioImgByteLen (lane3Img c) = (lane3Layout c).imgBytes ∧
      (lane3Layout c).imgBytes < (lane3Layout c).spBase.toNat ∧
      (lane3Layout c).imgBytes + (lane3Layout c).stackBytes ≤ 4096 ∧
      (bioRodataWords (lane3Img c)).drop 129 = lane3DcTblExpected ∧
      bioRodataWords (lane3Img c) = bioRodataWords lane3_v5_c0) ∧
    ((lane3DcTblExpected.getD 0 0#32).toNat = mldsa44.gamma2 - 1 ∧
      (lane3DcTblExpected.getD 2 0#32).toNat = mldsa65.gamma2 - 1 ∧
      ((lane3DcTblExpected.getD 3 0#32) >>> 24).toNat = mldsa65.w1Div ∧
      2 * ((lane3DcTblExpected.getD 1 0#32) >>> 24).toNat = mldsa44.w1Div) ∧
    (checkPqcCryptoImage (dz3Img dv c) = true ∧
      bioImgByteLen (dz3Img dv c) = (dz3Layout dv c).imgBytes ∧
      (dz3Layout dv c).imgBytes < (dz3Layout dv c).spBase.toNat ∧
      (dz3Layout dv c).imgBytes + (dz3Layout dv c).stackBytes ≤ 4096) ∧
    (checkPqcCryptoImage (ovl3Img c) = true ∧
      checkPqcCryptoImage w5_ovl3_probe = true ∧
      bioImgByteLen (ovl3Img c) = (ovl3Layout c).imgBytes ∧
      (ovl3Layout c).imgBytes ≤ 4096 ∧
      imemWordsOfImage w5_ovl3_probe = w5Ovl3ProbeWords) ∧
    (checkPqcCryptoImage (fusedKronImg fv) = true ∧
      checkBioHalfwords (fusedKronImg fv).textHalfwords = true ∧
      checkBlep001RawHalfwords (fusedKronImg fv).textHalfwords = true ∧
      checkNoDivRemRawHalfwords (fusedKronImg fv).textHalfwords = true ∧
      bioImgByteLen (fusedKronImg fv) = (fusedKronLayout fv).imgBytes ∧
      (fusedKronLayout fv).imgBytes < (fusedKronLayout fv).spBase.toNat ∧
      (fusedKronLayout fv).imgBytes + (fusedKronLayout fv).stackBytes ≤ 4096) := by
  obtain ⟨hl1, hl2, hl3, hl4, _, hl6, hl7⟩ := all_lane3_static_cert c
  obtain ⟨ho1, ho2, ho3, ho4, _⟩ := all_ovl3_static_cert c
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, _⟩ := all_fusedKron_static_cert fv
  exact ⟨rfl, rfl, ⟨hl1, hl2, hl3, hl4, hl6, hl7⟩, lane3DcTbl_matches_fips204,
    all_dz3_static_cert dv c, ⟨ho1, ho2, ho3, ho4, w5Ovl3ProbeWords_eq_imem⟩,
    ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩⟩

/-! ## 3. Headlines 2–5 — Concrete Multi-Core Kahn & Single-Core `BioIsa` Executions -/

theorem mldsa_3bio_ovl3_kahn_selfdma_and_probe_exec (w0 w1 w2 w3 w0' w1' w2' w3' : BitVec 32)
    (bio0 : BioSystem) (hR : Cluster012ResetReady ovl3Img bio0) :
    (∃ (evsL : List BioEvent) (sL sL' : BioSystem),
      evsL.length = 59 ∧
      (∀ ev ∈ evsL, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evsL (feedFifo0 (ovl3PayloadPacket w0 w1 w2 w3) bio0) sL ∧
      BioSystemSteps evsL (feedFifo0 (ovl3PayloadPacket w0' w1' w2' w3') bio0) sL' ∧
      Core3Untouched bio0 sL ∧
      Core3Untouched bio0 sL' ∧
      (∀ c : Lane3,
        (sL.cores.get (laneCoreId c)).pc = 0#32 ∧
        (sL.cores.get (laneCoreId c)).trapped = false ∧
        (sL.shared.fifos.get (laneCoreId c)).entries = []) ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedFifo0 (ovl3PayloadPacket w0 w1 w2 w3) bio0) evsL =
          corePcTrace cid (feedFifo0 (ovl3PayloadPacket w0' w1' w2' w3') bio0) evsL)) ∧
    (∃ (evsP : List BioEvent) (sDone : BioSystem),
      evsP.length = 71 ∧
      (∀ ev ∈ evsP, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evsP (feedFifo0 ovl3ProbePacket bio0) sDone ∧
      Ovl3ProbeDone sDone ∧
      Core3Untouched bio0 sDone) := by
  obtain ⟨sL, hL, hStL, _, hLaneL, hPc1⟩ := ovl3_kahn_load_exec w0 w1 w2 w3 bio0 hR
  obtain ⟨sL', hL', hStL', _, _, hPc2⟩ := ovl3_kahn_load_exec w0' w1' w2' w3' bio0 hR
  obtain ⟨sDone, hP, hDone, hStP⟩ := ovl3_kahn_probe_exec bio0 hR
  exact ⟨⟨ovl3LoadEvs, sL, sL', by simp [ovl3LoadEvs, coreRunEvs], ovl3LoadEvs_all_crypto,
      hL, hL', hStL, hStL', fun c => ⟨(hLaneL c).1, (hLaneL c).2.1, (hLaneL c).2.2.2.1⟩,
      fun cid => (hPc1 cid).trans (hPc2 cid).symm⟩,
    ⟨ovl3ProbeEvs, sDone, by simp [ovl3ProbeEvs, ovl3LoadEvs, coreRunEvs],
      ovl3ProbeEvs_all_crypto, hP, hDone, hStP⟩⟩

theorem mldsa_3bio_lane3_kahn_halt_exec (flags : Lane3 → BitVec 24) (bio0 : BioSystem)
    (hR : Cluster012ResetReady lane3Img bio0) :
    ∃ (evs : List BioEvent) (sDone : BioSystem),
      evs.length = 156 ∧
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedLane3Halt flags bio0) sDone ∧
      Lane3HaltDone sDone ∧
      Core3Untouched bio0 sDone := by
  obtain ⟨sDone, hSteps, hDone, hSt⟩ := lane3_kahn_halt_exec flags bio0 hR
  exact ⟨lane3HaltEvs, sDone, by simp [lane3HaltEvs, lane3BarrierEvs, coreRunEvs],
    lane3HaltEvs_all_crypto, hSteps, hDone, hSt⟩

theorem mldsa_3bio_dz3_kahn_halt_exec (v : Dz3Variant) (arg : BitVec 24) (bio0 : BioSystem)
    (hR : Cluster012ResetReady (dz3Img v) bio0) :
    ∃ (evs : List BioEvent) (sDone : BioSystem),
      evs.length = 164 ∧
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedFifo0 [dz3HaltWord arg] bio0) sDone ∧
      Dz3HaltDone v sDone ∧
      Core3Untouched bio0 sDone := by
  obtain ⟨sDone, hSteps, hDone, hSt⟩ := dz3_kahn_halt_exec v arg bio0 hR
  exact ⟨dz3HaltEvs, sDone, by simp [dz3HaltEvs, dz3BarrierEvs, coreRunEvs],
    dz3HaltEvs_all_crypto, hSteps, hDone, hSt⟩

theorem mldsa_3bio_fusedKron_bioCore_exec (v : FusedKronVariant) (cid : CoreId) :
    (∀ (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30)),
      clks.length = 9 → c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0#32 →
      ImemMatchesImage (sh₀.imems.get cid) (fusedKronImg v) →
      let envs := clks.map fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv)
      let (c', sh') := bioCoreSteps cid c₀ sh₀ envs
      c'.pc = 0x00e4#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = 0x07e0#32 ∧ c'.regs.get .ra = 0x0022#32 ∧
      ImemMatchesImage (sh'.imems.get cid) (fusedKronImg v) ∧
      sh'.fifos = sh₀.fifos ∧
      (∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh₀.imems.get o)) ∧
    (∀ (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30)),
      clks.length = 8 → c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0x0022#32 →
      ImemMatchesImage (sh₀.imems.get cid) (fusedKronImg v) →
      let envs := clks.map fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv)
      let (c', sh') := bioCoreSteps cid c₀ sh₀ envs
      c'.pc = 0x0040#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      ImemMatchesImage (sh'.imems.get cid) (fusedKronImg v) ∧
      sh'.fifos = sh₀.fifos ∧
      (∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh₀.imems.get o)) ∧
    (∀ (c₀ : BioCoreState) (sh₀ : BioSharedState) (clk : BitVec 30),
      c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0x0040#32 →
      ImemMatchesImage (sh₀.imems.get cid) (fusedKronImg v) →
      bioCoreSteps cid c₀ sh₀ [{ quantum := false, clkCount := clk }] = (c₀, sh₀)) := by
  refine ⟨fun c₀ sh₀ clks hl hnt hnp hpc him => ?_, fun c₀ sh₀ clks hl hnt hnp hpc him => ?_,
    fun c₀ sh₀ clk hnt hnp hpc him =>
      (w5_fused_haltSpin_exec v cid c₀ sh₀ clk hnt hnp hpc him).run_eq⟩
  · obtain ⟨c', hIo, hpc', hnt', hnp', hsp', hra', him'⟩ :=
      w5_fused_prologue_exec v cid c₀ sh₀ clks hl hnt hnp hpc him
    dsimp only
    rw [show (clks.map fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv)) =
      nonQuantumEnvs clks from rfl, hIo.run_eq]
    exact ⟨hpc', hnt', hnp', hsp', hra', him', rfl, fun o ho => Vec4.get_set_of_ne _ ho.symm _⟩
  · obtain ⟨c', hIo, hpc', hnt', hnp', him'⟩ :=
      w5_fused_epilogue_exec v cid c₀ sh₀ clks hl hnt hnp hpc him
    dsimp only
    rw [show (clks.map fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv)) =
      nonQuantumEnvs clks from rfl, hIo.run_eq]
    exact ⟨hpc', hnt', hnp', him', rfl, fun o ho => Vec4.get_set_of_ne _ ho.symm _⟩

/-! ## 4. Headline 6 — Timing/Obs-CT & Pure 3-Core `CoreFair` Liveness -/

theorem mldsa_3bio_timing_ct_and_coreFair_liveness :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ (sA sB : BioSystem) (evs : List BioEvent),
      Ovl3ProbeLoadedReady sA → Ovl3ProbeLoadedReady sB →
      (sA.cores.get 3).pc = (sB.cores.get 3).pc →
      (∀ ev ∈ evs, ∃ cid : Lane3, ∃ clk : BitVec 30, ev = .coreStep (laneCoreId cid) clk) →
      ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) ∧
    (∀ (s0 : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      Ovl3ProbeLoadedReady s0 → s0.coreEnabled.get 3 = false →
      tr 0 = s0 → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
      ActiveCoresFair evs 7#4 →
      Kraken.LeadsTo (fun _ => True) (fun i => Ovl3ProbeDone (tr i))) :=
  ⟨qImemRam_obs_irrelevant,
    fun sA sB evs hA hB hPc3 hevs =>
      (ovl3_probe_universal_obs_ct sA sB evs (ovl3ProbeClusterInv012_of_loaded hA)
        (ovl3ProbeClusterInv012_of_loaded hB)
        (fun c => ⟨(hA.2.2 c).2.2.1.trans (hB.2.2 c).2.2.1.symm,
          (hA.2.2 c).2.2.2.trans (hB.2.2 c).2.2.2.symm⟩)
        hPc3 hevs).2,
    fun s0 tr evs h0R hDis3 h0 hEv hStep hFair =>
      ovl3_probe_coreFair_terminates s0 tr evs (ovl3ProbeClusterInv012_of_loaded h0R)
        hDis3 h0 hEv hStep hFair⟩

/-! ## 5. Headline 7 — Fabricated `1,202`-FF `qPicoRv32` From-Reset Lift & Exact RTL Cycles -/

theorem mldsa_3bio_qPicoRv32_from_reset_and_rtl_cycles (c : Lane3) (fv : FusedKronVariant) :
    (∀ (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
        (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → absBioRegs q0.cpuregs.regs = core0.regs → FetchNoQuantaRd q0.core.dec →
      rstInp.resetn = 0#1 → (∀ t, (envs t).quantum = false) →
      ImemMatchesImage (shared.imems.get (laneCoreId c)) (lane3Img c) →
      let cid := laneCoreId c
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 7 ∧ stepEnvs.length = 7 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
        let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
        runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
        CoreBoundaryRel cid q' core' shared' ∧
        core'.pc = 0x01d4#32 ∧ core'.regs.get .sp = 0x0bc8#32 ∧
        core'.gpioMask = 8380417#32 ∧ core'.eventMask = 58728449#32 ∧
        shared' = shared) ∧
    (∀ (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
        (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → absBioRegs q0.cpuregs.regs = core0.regs → FetchNoQuantaRd q0.core.dec →
      rstInp.resetn = 0#1 → (∀ t, (envs t).quantum = false) →
      ImemMatchesImage (shared.imems.get cid) w5_ovl3_probe →
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 4 ∧ stepEnvs.length = 4 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
        let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
        runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
        CoreBoundaryRel cid q' core' shared' ∧
        core'.pc = 0x000c#32 ∧ core'.trapped = true ∧
        ImemMatchesImage (shared'.imems.get cid) w5_ovl3_probe) ∧
    picoTraceCyclesImg (lane3Img c)
      [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0016#32]
      0x01d4#32 = 21 ∧
    picoTraceCyclesImg w5_ovl3_probe [0x0000#32, 0x0004#32, 0x0008#32] 0x000c#32 = 11 ∧
    picoTraceCyclesImg (fusedKronImg fv)
      [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0018#32,
       0x001c#32, 0x0020#32] 0x00e4#32 = 29 ∧
    picoTraceCyclesImg (fusedKronImg fv)
      [0x0022#32, 0x0024#32, 0x0028#32, 0x002c#32, 0x0030#32, 0x0034#32, 0x0038#32,
       0x003c#32] 0x0040#32 = 30 :=
  ⟨lane3_qPicoRv32_from_reset c, ovl3_probe_qPicoRv32_from_reset,
    lane3_start_picoTraceCycles_eq c, ovl3_probe_picoTraceCycles_eq,
    fusedKron_prologue_picoTraceCycles_eq fv, fusedKron_epilogue_picoTraceCycles_eq fv⟩

/-! ## 6. Headlines 8 & 9 — Host Reload, BDMA Filter Isolation, & Non-Vacuity Witness -/

theorem mldsa_3bio_hostReload_and_filter_isolation (en3 : Bool) (sys : BioSystem)
    (img012 : Lane3 → BioCryptoImage) (widx : BitVec 30)
    (hen3 : sys.coreEnabled.get 3 = en3)
    (hprot : ProtectedExtWord sys.shared.filter widx) :
    let evsRel := mldsa3BioHostReload012Evs en3
      (imemWordsOfImage (img012 0)) (imemWordsOfImage (img012 1)) (imemWordsOfImage (img012 2))
    Core3Untouched sys (runTrace sys evsRel) ∧
    (∀ evs, (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      (runTrace sys evs).shared.extMem.readWord widx = sys.shared.extMem.readWord widx ∧
      (runTrace sys evs).shared.filter = sys.shared.filter) :=
  mldsa3Bio_hostReload_and_filter_isolation en3 sys img012 widx hen3 hprot

theorem mldsa_3bio_init_exists (dv : Dz3Variant) (fv : FusedKronVariant) (cid : CoreId) :
    (∃ (bioL bioD bioO sProbe : BioSystem) (q0 : PicoRv32State) (core0 : BioCoreState)
        (rstInp : PicoRv32In) (shF : BioSharedState),
      Cluster012ResetReady lane3Img bioL ∧
      Cluster012ResetReady (dz3Img dv) bioD ∧
      Cluster012ResetReady ovl3Img bioO ∧
      Ovl3ProbeLoadedReady sProbe ∧
      sProbe.coreEnabled.get 3 = false ∧
      ImemMatchesImage (shF.imems.get cid) (fusedKronImg fv) ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1) := by
  let q0 : PicoRv32State := witnessQ0
  let core0 : BioCoreState := { regs := absBioRegs q0.cpuregs.regs }
  let mkCluster : (Lane3 → BioCryptoImage) → BioSystem := fun imgs =>
    { coreEnabled := ⟨true, true, true, false⟩
      cores := Vec4.replicate (BioCoreState.reset core0)
      shared :=
        { imems :=
            ⟨imemOfWords (imemWordsOfImage (imgs 0)),
             imemOfWords (imemWordsOfImage (imgs 1)),
             imemOfWords (imemWordsOfImage (imgs 2)), {}⟩
          fifos := Vec4.replicate {}
          eventBits := 0#24 } }
  have hmkReady : ∀ (imgs : Lane3 → BioCryptoImage),
      (∀ c : Lane3, imgs c ∈ allMlDsa3BioImages) →
      Cluster012ResetReady imgs (mkCluster imgs) := fun imgs hmem =>
    ⟨fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl,
     fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl,
       rfl⟩,
     fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl,
     rfl,
     fun c => by
       rcases lane3_three_cases c with rfl | rfl | rfl <;>
         exact imemMatchesImage_imemOfWords _ (allMlDsa3BioImages_words_le_1024 _ (hmem _))⟩
  have hcl := hmkReady (fun _ => w5_ovl3_probe) (fun _ => by decide)
  let shF : BioSharedState :=
    { imems := Vec4.replicate (imemOfWords (imemWordsOfImage (fusedKronImg fv))) }
  refine ⟨mkCluster lane3Img, mkCluster (dz3Img dv), mkCluster ovl3Img,
    mkCluster (fun _ => w5_ovl3_probe), q0, core0, witnessRstInp, shF,
    hmkReady lane3Img (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> decide),
    hmkReady (dz3Img dv) (fun c => by
      cases dv <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide),
    hmkReady ovl3Img (fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> decide),
    ⟨hcl.1, hcl.2.2.1, fun c => ⟨hcl.2.2.2.2 c, (hcl.2.1 c).2.2.1, (hcl.2.1 c).2.1, (hcl.2.1 c).1⟩⟩,
    rfl, ?_, rfl, ⟨by decide, by decide⟩, rfl⟩
  have hfit : (imemWordsOfImage (fusedKronImg fv)).length ≤ 1024 :=
    allMlDsa3BioImages_words_le_1024 _ (by cases fv <;> decide)
  rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
    exact imemMatchesImage_imemOfWords _ hfit

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
