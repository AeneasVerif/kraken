/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.FourCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core0Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1BootWave
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.BioIoAux
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# 4-Core P-256 ECDSA Constant-Time, `qPicoRv32` RTL Lifts, `RtlCycleSoundness`, & Non-Vacuity
(`P256.Ecdsa4Bio.FourCoreRtl`)

**ZERO-Kraken-TCB** hardware RTL refinement, side-channel constant-time, and constructive
non-vacuity layer for the flagship 4-BIO NIST P-256 ECDSA firmware (`p256_4core_c{0,1,2,3}`):
1. `ecdsa4bio_all4_qPicoRv32_boot_lift`: fabricated `1,202`-FF Quartz `qPicoRv32.stepFn`
   from-reset hardware lifts (`runPicoCoreStream` + `CoreBoundaryRel` + `StreamSampleAligned`)
   across ALL 4 cores `cid ∈ {0, 1, 2, 3}` under arbitrary `BusLive readys` wait states.
2. `ecdsa4bio_aux3_qPicoRv32_park_lift`: unconditional (zero `StepPrecondStream` hypothesis)
   fabricated `qPicoRv32` park-loop lifts on Cores 1, 2, and 3 (`0x0a04`, `0x09fc`, `0x0a48`).
3. `ecdsa4bio_term_4core_obs_ct`: full `(pc, memAccess, status)` `BioObsStep` CT across
   arbitrary secret outputs `(r₁, s₁)` vs `(r₂, s₂)` and arbitrary non-host interleavings on all
   4 cores.
4. `ecdsa4bio_boot_4core_ct_and_rtl_cycles`: 4-core `corePcTrace` CT, `RtlCycleSoundness`
   exact `qPicoRv32` cycle equality, address-independent `O1_LUT8` private-SRAM load timing,
   and `ImemRam.qImemRam_obs_irrelevant` framing.
5. `ecdsa4bio_init_witness`: constructive non-vacuity witness with all 4 linked binaries loaded,
   valid ECDSA input, and concrete hardware-reset `qPicoRv32` states satisfying `CoreBoundaryRel`
   and `NoQuantaRdAt` on all 4 cores.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi

/-! ## 1. Hardware-Reset `NoQuantaRdAt` & Park-Loop Helpers (All 4 Cores) -/

private theorem ecdsa4_word0_val (cid : CoreId) :
    (ecdsa4ImemWords cid)[0]'(by
      rw [ecdsa4ImemWords_length]
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> decide) = 0x00001137#32 := by
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every core `cid ∈ {0, 1, 2, 3}` with `p256_4core_c{0,1,2,3}` loaded satisfies
`NoQuantaRdAt cid sh 0#32` unconditionally (word 0 is `0x00001137: lui sp, 1`). -/
public theorem ecdsa4bio_all4_noQuantaRdAt_pc0 (cid : CoreId) {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4BioImg cid)) :
    NoQuantaRdAt cid sh 0#32 := by
  have him' : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid) := by
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> exact him
  have hw0 : bioReadWord32 cid sh 0#32 = 0x00001137#32 := by
    have h := ecdsa4_readWord_eq him' (idx := 0) (by
      rw [ecdsa4ImemWords_length]
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> decide)
    exact h.trans (ecdsa4_word0_val cid)
  have hw2 : bioReadWord32 cid sh (0#32 + 2#32) = 0x00001137#32 := by
    rw [← hw0]
    unfold bioReadWord32 routeAddr
    rfl
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  rw [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold bioFetchWord32 bioReadHalf
  rw [hw0, hw2, picoDecodeAll_eq_direct]
  exact ⟨by decide, by decide⟩

private theorem noQuantaRdAt_unaligned_of_word {cid : CoreId} {sh : BioSharedState}
    {pc w0 w2 : BitVec 32} (hhi : pc.getLsbD 1 = true) (hlo2 : (pc + 2#32).getLsbD 1 = false)
    (hw0 : bioReadWord32 cid sh pc = w0) (hw2 : bioReadWord32 cid sh (pc + 2#32) = w2)
    (hok : let lo16 := w0.extractLsb' 16 16
           let w := if lo16.extractLsb' 0 2 != 3#2 then 0#16 ++ lo16
             else w2.extractLsb' 0 16 ++ lo16
           (picoDecodeAll w).decoded_rs1 ≠ 20#5 ∧ (picoDecodeAll w).decoded_rs2 ≠ 20#5) :
    NoQuantaRdAt cid sh pc := by
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  have hfh : bioFetchHalf cid sh pc = w0.extractLsb' 16 16 := by
    unfold bioFetchHalf bioReadHalf
    rw [hhi, hw0]
    rfl
  have hfw : bioFetchWord32 cid sh pc = w2.extractLsb' 0 16 ++ w0.extractLsb' 16 16 := by
    unfold bioFetchWord32 bioReadHalf
    rw [hhi, hlo2, hw0, hw2]
    rfl
  rw [hhi, Bool.true_and, hfh, hfw]
  cases hc : ((w0.extractLsb' 16 16).extractLsb' 0 2 != 3#2)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact hok
  · simp only [hc, ↓reduceIte, BitVec.cast_eq] at hok ⊢
    exact hok

private theorem ecdsa4_readWord_aligned_eq {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid))
    {pc : BitVec 32} {idx : Nat} (hidx : idx < (ecdsa4ImemWords cid).length)
    (halign : (pc &&& ~~~3#32) = (BitVec.ofNat 32 (4 * idx) &&& ~~~3#32)) :
    bioReadWord32 cid sh pc = (ecdsa4ImemWords cid)[idx]'hidx := by
  have heq : bioReadWord32 cid sh pc = bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) := by
    unfold bioReadWord32 routeAddr
    rw [halign]
  rw [heq]
  exact ecdsa4_readWord_eq him hidx

private theorem park_noQuantaRdAt_c1 {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get 1) p256_4core_c1) :
    NoQuantaRdAt 1 sh (0x0a04#32 + 2#32) := by
  have hw0 := ecdsa4_readWord_aligned_eq (cid := 1) him (pc := 0x0a06#32) (idx := 641)
    (by rw [ecdsa4ImemWords_length]; decide) (by decide)
  have hw2 := ecdsa4_readWord_aligned_eq (cid := 1) him (pc := 0x0a08#32) (idx := 642)
    (by rw [ecdsa4ImemWords_length]; decide) (by decide)
  refine noQuantaRdAt_unaligned_of_word (pc := 0x0a06#32) (by decide) (by decide) hw0 hw2 ?_
  decide +kernel

private theorem park_noQuantaRdAt_c2 {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get 2) p256_4core_c2) :
    NoQuantaRdAt 2 sh (0x09fc#32 + 2#32) := by
  have hw0 := ecdsa4_readWord_aligned_eq (cid := 2) him (pc := 0x09fe#32) (idx := 639)
    (by rw [ecdsa4ImemWords_length]; decide) (by decide)
  have hw2 := ecdsa4_readWord_aligned_eq (cid := 2) him (pc := 0x0a00#32) (idx := 640)
    (by rw [ecdsa4ImemWords_length]; decide) (by decide)
  refine noQuantaRdAt_unaligned_of_word (pc := 0x09fe#32) (by decide) (by decide) hw0 hw2 ?_
  decide +kernel

private theorem park_noQuantaRdAt_c3 {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get 3) p256_4core_c3) :
    NoQuantaRdAt 3 sh (0x0a48#32 + 2#32) := by
  have hw0 := ecdsa4_readWord_aligned_eq (cid := 3) him (pc := 0x0a4a#32) (idx := 658)
    (by rw [ecdsa4ImemWords_length]; decide) (by decide)
  have hw2 := ecdsa4_readWord_aligned_eq (cid := 3) him (pc := 0x0a4c#32) (idx := 659)
    (by rw [ecdsa4ImemWords_length]; decide) (by decide)
  refine noQuantaRdAt_unaligned_of_word (pc := 0x0a4a#32) (by decide) (by decide) hw0 hw2 ?_
  decide +kernel

private theorem park_fetchHalf_at {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid))
    {pc : BitVec 32} {idx : Nat} (hidx : idx < (ecdsa4ImemWords cid).length)
    (hlo : pc.getLsbD 1 = false) (haddr : pc = BitVec.ofNat 32 (4 * idx))
    (hw16 : ((ecdsa4ImemWords cid)[idx]'hidx).extractLsb' 0 16 = 0xa001#16) :
    bioFetchHalf cid sh pc = 0xa001#16 := by
  have hw := ecdsa4_readWord_eq him hidx
  unfold bioFetchHalf bioReadHalf
  rw [hlo]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [haddr, hw]
  exact hw16

private theorem park_fetchHalf_aux {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4BioImg cid)) (hne0 : cid ≠ 0) :
    bioFetchHalf cid sh
      (match cid.val with | 1 => 0x0a04#32 | 2 => 0x09fc#32 | _ => 0x0a48#32) = 0xa001#16 := by
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
  · exact absurd rfl hne0
  · exact park_fetchHalf_at (cid := 1) him (idx := 641) (by rw [ecdsa4ImemWords_length]; decide)
      (by decide) rfl (by decide +kernel)
  · exact park_fetchHalf_at (cid := 2) him (idx := 639) (by rw [ecdsa4ImemWords_length]; decide)
      (by decide) rfl (by decide +kernel)
  · exact park_fetchHalf_at (cid := 3) him (idx := 658) (by rw [ecdsa4ImemWords_length]; decide)
      (by decide) rfl (by decide +kernel)

private theorem park_step_aux {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (env : BioCoreEnv) (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4BioImg cid))
    (hne0 : cid ≠ 0) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = match cid.val with | 1 => 0x0a04#32 | 2 => 0x09fc#32 | _ => 0x0a48#32) :
    stepCore cid c sh env = (c, sh, .stepped) := by
  have heven : c.pc &&& ~~~1#32 = c.pc := by
    rw [hpc]
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
    · exact absurd rfl hne0
    · decide
    · decide
    · decide
  exact stepCore_park_cJ_zero cid c sh env hnt hnp heven (hpc ▸ park_fetchHalf_aux him hne0)

@[expose] public section

/-! ## 2. Fabricated `1,202`-FF `qPicoRv32` Hardware-Reset & Park Lifts (ALL 4 Cores!) -/

/-- Architectural boot step count for core `cid ∈ {0, 1, 2, 3}` of `p256_4core_c{0,1,2,3}`. -/
noncomputable def ecdsa4BioBootLen : CoreId → Nat
  | ⟨0, _⟩ => 41
  | ⟨1, _⟩ => 41
  | ⟨2, _⟩ => c2Wave0Trace.length
  | ⟨3, _⟩ => c3Wave0Trace.length

/-- Architectural boot postcondition achieved by core `cid` after `ecdsa4BioBootLen cid` steps. -/
def Ecdsa4BioBootPost (cid : CoreId) (z : List (BitVec 32))
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  match cid.val with
  | 0 => c.pc = 0x081a#32 ∧ c.trapped = false ∧ (sh.fifos.get 0).entries = []
  | 1 => c.pc = 0x08c8#32 ∧ c.trapped = false ∧ (sh.fifos.get 1).entries = [] ∧
      ImemMatchesImage (sh.imems.get 1) p256_4core_c1
  | 2 => C2AtP12 c sh 1105 z none ∧ (sh.fifos.get 2).entries = [] ∧
      ImemMatchesImage (sh.imems.get 2) p256_4core_c2
  | _ => C3AtEv5 c sh ∧ (sh.fifos.get 3).entries = c3ConstNWords ∧
      ImemMatchesImage (sh.imems.get 3) p256_4core_c3

/-- **Fabricated `1,202`-FF Quartz `qPicoRv32` Hardware-Reset Lift Across ALL 4 Cores
(`ecdsa4bio_all4_qPicoRv32_boot_lift`, ZERO Kraken TCB):**
Directly from active-low hardware reset (`rstInp.resetn = 0#1`) on fabricated `1,202`-FF
`qPicoRv32.stepFn`, lifts EVERY SINGLE ONE of the 4 linked firmware binaries `p256_4core_c{0..3}`
onto `runPicoCoreStream` + `CoreBoundaryRel` + `StreamSampleAligned` + `Ecdsa4BioBootPost` under
arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`. -/
theorem ecdsa4bio_all4_qPicoRv32_boot_lift (cid : CoreId)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (k d z : List (BitVec 32))
    (hk : k.length = 8) (hd : d.length = 8) (hz : z.length = 8)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get cid) (ecdsa4BioImg cid))
    (hf0 : cid = 0 → (shared.fifos.get 0).entries = k)
    (hf1 : cid = 1 → (shared.fifos.get 1).entries = d)
    (hf2 : cid = 2 → (shared.fifos.get 2).entries = z)
    (hf3 : cid = 3 → (shared.fifos.get 3).entries = [])
    (hPre : ∀ c sh t,
      (∃ es : List BioCoreEnv,
        bioCoreSteps cid (BioCoreState.reset core0) shared es = (c, sh)) →
      StepPrecondStream cid c sh (envs t)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let n := ecdsa4BioBootLen cid
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Ecdsa4BioBootPost cid z core' shared' := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ es : List BioCoreEnv, bioCoreSteps cid (BioCoreState.reset core0) shared es = (c, sh)
  have hInv0 : Inv (BioCoreState.reset core0) shared := ⟨[], rfl⟩
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨es, hes⟩
    dsimp only
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [e], ?_⟩
    rw [bioCoreSteps_append, hes]
    rfl
  refine coreIoExec_from_reset_to_qPicoRv32 cid q0 core0 shared rstInp envs readys t0
    (ecdsa4BioBootLen cid) hlive hregs0 hnqr0 hrst
    (ecdsa4bio_all4_noQuantaRdAt_pc0 cid him) hNoQEnv Inv (Ecdsa4BioBootPost cid z)
    hInv0 hPre hInvNext ?_
  intro clks hlen
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
  · have h41 : clks.length = 41 := hlen
    have hdL : (clks.drop 39).length = 2 := by simp [h41]
    match hdr : clks.drop 39, hdL with
    | [a, b], _ =>
      have hsp : clks = clks.take 39 ++ [a, b] := by
        rw [← hdr]
        exact (List.take_append_drop 39 clks).symm
      obtain ⟨c', sh', hE, hpc', hnt', _, _, hf', _, _, _, _⟩ :=
        core0_boot_popK_wave_exact (BioCoreState.reset core0) shared k [] a
          him rfl rfl rfl hk (by rw [hf0 rfl, List.append_nil])
      refine ⟨c', sh', k.map (.fifoPop 0) ++ [.clkRead ((0#2) ++ a)], c0BootPopKPcs, ?_,
        hpc', hnt', by rw [hf', Vec4.get_set_same]⟩
      rw [hsp]
      exact hE (clks.take 39) b (by rw [List.length_take, h41]; decide)
  · have h41 : clks.length = 41 := hlen
    obtain ⟨c', sh', hE, hpc', hnt', _, _, hf', _, _, hIm', _⟩ :=
      core1_boot_popD_setEv0_exact (BioCoreState.reset core0) shared d [] him rfl rfl rfl hd
        (by rw [hf1 rfl, List.append_nil])
    exact ⟨c', sh', _, c1BootPopDEv0Pcs,
      hE clks (h41.trans c1BootPopDEv0Pcs_length.symm),
      hpc', hnt', by rw [hf', Vec4.get_set_same], hIm'⟩
  · obtain ⟨c', sh', hE, hC2, hf', _, _, hIm'⟩ :=
      c2_wave0_bootPopZ (core₀ := BioCoreState.reset core0) (shared₀ := shared)
        rfl rfl rfl him hz (by rw [hf2 rfl, List.append_nil])
    exact ⟨c', sh', _, c2Wave0Trace, hE clks hlen, hC2, hf', hIm'⟩
  · obtain ⟨c', sh', hE, hC3, hf', _, _, hIm'⟩ :=
      c3_wave0_bootPushN (core₀ := BioCoreState.reset core0) (shared₀ := shared)
        rfl rfl rfl him (hf3 rfl)
    exact ⟨c', sh', _, c3Wave0Trace, hE clks hlen, hC3, hf', hIm'⟩

/-- **Unconditional Fabricated `1,202`-FF `qPicoRv32` Park-Loop Lift on ALL 3 Auxiliary Cores
(`ecdsa4bio_aux3_qPicoRv32_park_lift`, ZERO Kraken TCB, ZERO `StepPrecondStream` Hypothesis):**
Lifts arbitrary `n`-step parked execution of Core 1 (`0x0a04`), Core 2 (`0x09fc`), and Core 3
(`0x0a48`) directly onto fabricated `1,202`-FF `runPicoCoreStream` under arbitrary `BusLive readys`
wait states and arbitrary `envs`. -/
theorem ecdsa4bio_aux3_qPicoRv32_park_lift (cid : CoreId) (hne0 : cid ≠ 0)
    (q : PicoRv32State) (c : BioCoreState) (sh : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q c sh)
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4BioImg cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = match cid.val with | 1 => 0x0a04#32 | 2 => 0x09fc#32 | _ => 0x0a48#32) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream cid q sh envs readys t0 K = (q', sh) ∧
      CoreBoundaryRel cid q' c sh := by
  have hfetch : bioFetchHalf cid sh c.pc = 0xa001#16 := hpc ▸ park_fetchHalf_aux him hne0
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
  · exact absurd rfl hne0
  · exact core1_park_qPicoRv32_lift q c sh envs readys t0 n hlive hrel him hnt hnp hpc
      (hpc ▸ park_noQuantaRdAt_c1 him)
  · exact qPicoRv32_park_cJ_zero_lift 2 q c sh envs readys t0 n hlive hrel hnt hnp
      (by rw [hpc]; decide) hfetch (hpc ▸ park_noQuantaRdAt_c2 him)
  · exact qPicoRv32_park_cJ_zero_lift 3 q c sh envs readys t0 n hlive hrel hnt hnp
      (by rw [hpc]; decide) hfetch (hpc ▸ park_noQuantaRdAt_c3 him)

/-! ## 3. Full 4-Core `(pc, memAccess, status)` Observation CT & `RtlCycleSoundness` -/

end

private theorem decodeMemAccessSpec_0000 (full32 : BitVec 32) :
    decodeMemAccessSpec 0x0000#16 full32 = none := by
  unfold decodeMemAccessSpec
  simp [show (0x0000#16 : BitVec 16).extractLsb' 0 2 = 0#2 by decide,
    show (0x0000#16 : BitVec 16).extractLsb' 13 3 = 0#3 by decide]

private theorem decodeMemAccessSpec_a001 (full32 : BitVec 32) :
    decodeMemAccessSpec 0xa001#16 full32 = none := by
  unfold decodeMemAccessSpec
  simp [show (0xa001#16 : BitVec 16).extractLsb' 0 2 = 1#2 by decide,
    show (0xa001#16 : BitVec 16).extractLsb' 13 3 = 5#3 by decide]

private theorem bioCoreMemAccess_c0_halt {c : BioCoreState} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get 0) p256_4core_c0) (hpc : c.pc = 0x0a42#32) :
    bioCoreMemAccess 0 c sh = none := by
  unfold bioCoreMemAccess
  cases c.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpc32 : c.pc &&& ~~~1#32 = 0x0a42#32 := by rw [hpc]; decide
    have hlo : bioFetchHalf 0 sh 0x0a42#32 = 0x0000#16 := by
      have hw := ecdsa4_readWord_aligned_eq (cid := 0) him (pc := 0x0a42#32) (idx := 656)
        (by rw [ecdsa4ImemWords_length]; decide) (by decide)
      unfold bioFetchHalf bioReadHalf
      have hhi : (0x0a42#32 : BitVec 32).getLsbD 1 = true := by decide
      rw [hhi, hw]
      decide +kernel
    rw [hpc32, hlo, decodeMemAccessSpec_0000]
  · rfl

private theorem bioCoreMemAccess_aux_park {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4BioImg cid))
    (hne0 : cid ≠ 0)
    (hpc : c.pc = match cid.val with | 1 => 0x0a04#32 | 2 => 0x09fc#32 | _ => 0x0a48#32) :
    bioCoreMemAccess cid c sh = none := by
  unfold bioCoreMemAccess
  cases c.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpc32 : c.pc &&& ~~~1#32 = c.pc := by
      rw [hpc]
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
      · exact absurd rfl hne0
      · decide
      · decide
      · decide
    have hfh : bioFetchHalf cid sh c.pc = 0xa001#16 := hpc ▸ park_fetchHalf_aux him hne0
    rw [hpc32, hfh, decodeMemAccessSpec_a001]
  · rfl

private theorem termInv_noQuantum_rtl {r s : List (BitVec 32)} {b : BioSystem}
    (hb : Ecdsa4BioTermInv r s b) (cid : CoreId) :
    isWaitingQuantum cid (b.cores.get cid) b.shared = false := by
  unfold isWaitingQuantum
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
  · cases ht : (b.cores.get 0).trapped
    · rw [core0_halt_trap_exact _ _ {} (hb.2.1 0) ht hb.2.2.2.1 hb.2.2.1]
    · rw [stepCore_trapped_idempotent 0 _ _ {} ht]
  · rw [park_step_aux {} (hb.2.1 1) (by decide) hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.1]
  · rw [park_step_aux {} (hb.2.1 2) (by decide) hb.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1]
  · rw [park_step_aux {} (hb.2.1 3) (by decide) hb.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1]

private theorem termInv_step_exact {r s : List (BitVec 32)} {b : BioSystem} {ev : BioEvent}
    (hb : Ecdsa4BioTermInv r s b) (hEv : IsCryptoEnvBioEvent ev) :
    Ecdsa4BioTermInv r s (stepSystem b ev).1 ∧
    (stepSystem b ev).2 =
      (match ev with
       | .coreStep cid _ =>
         if cid = 0 then
           if (b.cores.get 0).trapped then some (.blocked .trapped) else some .trapped
         else some .stepped
       | _ => none) ∧
    ((stepSystem b ev).1.cores.get 0).trapped =
      (match ev with
       | .coreStep cid _ => if cid = 0 then true else (b.cores.get 0).trapped
       | _ => (b.cores.get 0).trapped) := by
  rcases hb with ⟨hEn, hIm, h0p, h0w, h1p, h1t, h1w, h2p, h2t, h2w, h3p, h3t, h3w,
    hF0, hF2, hF3⟩
  have hb : Ecdsa4BioTermInv r s b :=
    ⟨hEn, hIm, h0p, h0w, h1p, h1t, h1w, h2p, h2t, h2w, h3p, h3t, h3w, hF0, hF2, hF3⟩
  cases ev with
  | coreStep cid clk =>
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
    · cases ht : (b.cores.get 0).trapped
      · rw [stepSystem_coreStep_of_stepCore b 0 clk _ _ _ (hEn 0)
          (core0_halt_trap_exact _ _ _ (hIm 0) ht h0w h0p)]
        exact ⟨⟨hEn, hIm, by simp [Vec4.get_set_same, h0p], by simp [Vec4.get_set_same, h0w],
          by simp [Vec4.get_set_of_ne, h1p], by simp [Vec4.get_set_of_ne, h1t],
          by simp [Vec4.get_set_of_ne, h1w], by simp [Vec4.get_set_of_ne, h2p],
          by simp [Vec4.get_set_of_ne, h2t], by simp [Vec4.get_set_of_ne, h2w],
          by simp [Vec4.get_set_of_ne, h3p], by simp [Vec4.get_set_of_ne, h3t],
          by simp [Vec4.get_set_of_ne, h3w], hF0, hF2, hF3⟩, rfl, by simp [Vec4.get_set_same]⟩
      · rw [stepSystem_coreStep_of_stepCore b 0 clk _ _ _ (hEn 0)
          (stepCore_trapped_idempotent 0 _ _ _ ht), vec4_set_get_same]
        exact ⟨hb, rfl, by simp [ht]⟩
    · rw [stepSystem_coreStep_of_stepCore b 1 clk _ _ _ (hEn 1)
        (park_step_aux _ (hIm 1) (by decide) h1t h1w h1p), vec4_set_get_same]
      exact ⟨hb, rfl, rfl⟩
    · rw [stepSystem_coreStep_of_stepCore b 2 clk _ _ _ (hEn 2)
        (park_step_aux _ (hIm 2) (by decide) h2t h2w h2p), vec4_set_get_same]
      exact ⟨hb, rfl, rfl⟩
    · rw [stepSystem_coreStep_of_stepCore b 3 clk _ _ _ (hEn 3)
        (park_step_aux _ (hIm 3) (by decide) h3t h3w h3p), vec4_set_get_same]
      exact ⟨hb, rfl, rfl⟩
  | quantumTick mask clks =>
    obtain ⟨hC, hE, hI, hF, _, _, _, _, _⟩ :=
      stepSystem_quantumTick_viewEq b mask clks (fun cid _ => termInv_noQuantum_rtl hb cid)
    exact ⟨⟨fun c => hE ▸ hEn c, hI ▸ hIm, hC ▸ h0p, hC ▸ h0w, hC ▸ h1p, hC ▸ h1t, hC ▸ h1w,
      hC ▸ h2p, hC ▸ h2t, hC ▸ h2w, hC ▸ h3p, hC ▸ h3t, hC ▸ h3w, hF ▸ hF0, hF ▸ hF2, hF ▸ hF3⟩,
      rfl, by rw [← hC]⟩
  | pinChange _ => exact ⟨hb, rfl, rfl⟩
  | dmaReqSet _ => exact False.elim hEv
  | host _ => exact False.elim hEv

@[expose] public section

/-- **Full 4-Core `(pc, memAccess, status)` Observation CT Under Arbitrary Interleavings
(`ecdsa4bio_term_4core_obs_ct`, ZERO Kraken TCB):**
Across arbitrary secret outputs `(r₁, s₁)` vs `(r₂, s₂)` and ANY arbitrary non-host event
interleaving `evs`, the complete `(pc, memAccess, status)` `bioSysObsTrace` is **bit-for-bit
identical** on ALL 4 cores `cid ∈ {0, 1, 2, 3}`! -/
theorem ecdsa4bio_term_4core_obs_ct {r₁ s₁ r₂ s₂ : List (BitVec 32)} {b₁ b₂ : BioSystem}
    (evs : List BioEvent) (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (h1 : Ecdsa4BioTermInv r₁ s₁ b₁) (h2 : Ecdsa4BioTermInv r₂ s₂ b₂)
    (htr : (b₁.cores.get 0).trapped = (b₂.cores.get 0).trapped) :
    ∀ cid : CoreId, bioSysObsTrace cid b₁ evs = bioSysObsTrace cid b₂ evs := by
  induction evs generalizing b₁ b₂ with
  | nil => intro _; rfl
  | cons ev rest ih =>
    intro cid
    have hE0 := hEv ev (List.mem_cons_self ..)
    obtain ⟨h1', hSt1, hTr1⟩ := termInv_step_exact h1 hE0
    obtain ⟨h2', hSt2, hTr2⟩ := termInv_step_exact h2 hE0
    have hStEq : (stepSystem b₁ ev).2 = (stepSystem b₂ ev).2 := by rw [hSt1, hSt2, htr]
    have hTrEq : ((stepSystem b₁ ev).1.cores.get 0).trapped =
        ((stepSystem b₂ ev).1.cores.get 0).trapped := by rw [hTr1, hTr2, htr]
    have hPcEq : (b₁.cores.get cid).pc = (b₂.cores.get cid).pc := by
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
      · exact h1.2.2.1.trans h2.2.2.1.symm
      · exact h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm
      · exact h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1.symm
      · exact h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1.symm
    have hMaEq : bioCoreMemAccess cid (b₁.cores.get cid) b₁.shared =
        bioCoreMemAccess cid (b₂.cores.get cid) b₂.shared := by
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
      · rw [bioCoreMemAccess_c0_halt (h1.2.1 0) h1.2.2.1,
          bioCoreMemAccess_c0_halt (h2.2.1 0) h2.2.2.1]
      · rw [bioCoreMemAccess_aux_park (h1.2.1 1) (by decide) h1.2.2.2.2.1,
          bioCoreMemAccess_aux_park (h2.2.1 1) (by decide) h2.2.2.2.2.1]
      · rw [bioCoreMemAccess_aux_park (h1.2.1 2) (by decide) h1.2.2.2.2.2.2.2.1,
          bioCoreMemAccess_aux_park (h2.2.1 2) (by decide) h2.2.2.2.2.2.2.2.1]
      · rw [bioCoreMemAccess_aux_park (h1.2.1 3) (by decide) h1.2.2.2.2.2.2.2.2.2.2.1,
          bioCoreMemAccess_aux_park (h2.2.1 3) (by decide) h2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [bioSysObsTrace, hPcEq, hMaEq, hStEq]
    exact congrArg _ (ih (fun e he => hEv e (List.mem_cons_of_mem _ he)) h1' h2' hTrEq cid)

/-- **4-Core Constant-Time & `RtlCycleSoundness` + `qImemRam` Framing Bundle
(`ecdsa4bio_boot_4core_ct_and_rtl_cycles`, ZERO Kraken TCB):**
Pairs 4-core secret-independent `corePcTrace` (across arbitrary secret nonces `k₁, k₂`, secret
keys `d₁, d₂`, and hashes `z₁, z₂`) with:
1. Hardware-proved `RtlCycleSoundness` exact `qPicoRv32` cycle equality (`picoTraceCyclesImg` →
   identical `runPicoCore ... K` clock ticks on fabricated `1,202`-FF `qPicoRv32`),
2. `ImemRam.qImemRam_obs_irrelevant` single-cycle `RAM_SP_1024_32` private-SRAM framing. -/
theorem ecdsa4bio_boot_4core_ct_and_rtl_cycles {inp₁ inp₂ : Ecdsa4BioInput} {bio0 : BioSystem}
    (clk : BitVec 30) (hI1 : Ecdsa4BioValidInput inp₁) (hI2 : Ecdsa4BioValidInput inp₂)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    let evs := ecdsa4BioBootEvs clk
    (∀ cid : CoreId,
      corePcTrace cid (feedEcdsa4BioInputs inp₁ bio0) evs =
        corePcTrace cid (feedEcdsa4BioInputs inp₂ bio0) evs) ∧
    (∀ (cid : CoreId) (env : BioCoreEnv) (pcs₁ pcs₂ : List (BitVec 32))
        (c₁ c₁' c₂ c₂' : BioCoreState) (sh₁ sh₁' sh₂ sh₂' : BioSharedState)
        (q₁ q₂ : PicoRv32State),
      ReadyBoundary cid q₁ c₁ sh₁ → ReadyBoundary cid q₂ c₂ sh₂ →
      ExactCycleTrace cid (ecdsa4BioImg cid) env pcs₁ c₁ sh₁ c₁' sh₁' →
      ExactCycleTrace cid (ecdsa4BioImg cid) env pcs₂ c₂ sh₂ c₂' sh₂' →
      picoTraceCyclesImg (ecdsa4BioImg cid) pcs₁ c₁'.pc =
        picoTraceCyclesImg (ecdsa4BioImg cid) pcs₂ c₂'.pc →
      let K := picoTraceCyclesImg (ecdsa4BioImg cid) pcs₁ c₁'.pc
      ∃ q₁' q₂' : PicoRv32State,
        runPicoCore cid q₁ sh₁ env K = (q₁', sh₁') ∧
        runPicoCore cid q₂ sh₂ env K = (q₂', sh₂') ∧
        ReadyBoundary cid q₁' c₁' sh₁' ∧
        ReadyBoundary cid q₂' c₂' sh₂') ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) :=
  ⟨(ecdsa4bio_boot_4core_wave clk hI1 hI2 hR).2.2,
   fun cid env _ _ _ _ _ _ _ _ _ _ _ _ hr1 hr2 ht1 ht2 hEq =>
     qPicoRv32_equal_cycles_of_trace_cycles_eq cid (ecdsa4BioImg cid) env hr1 hr2 ht1 ht2 hEq,
   qImemRam_obs_irrelevant⟩

/-! ## 4. Constructive Non-Vacuity Witness (ALL 4 Linked Binaries + `qPicoRv32`!) -/

/-- Concrete fresh 4-core `BioSystem` loaded with all 4 exact linked `p256_4core_c{0,1,2,3}`
binaries, all 4 cores enabled & reset at `pc = 0#32`, FIFOs empty, and events cleared. -/
noncomputable def ecdsa4BioInitSystem : BioSystem :=
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  let cRst := BioCoreState.reset preCore
  { cores := Vec4.replicate cRst
    coreEnabled := Vec4.replicate true
    quantumEpoch := Vec4.replicate 0
    shared :=
      { imems := ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage p256_4core_c0),
                  ({} : Imem).loadWords 0#10 (imemWordsOfImage p256_4core_c1),
                  ({} : Imem).loadWords 0#10 (imemWordsOfImage p256_4core_c2),
                  ({} : Imem).loadWords 0#10 (imemWordsOfImage p256_4core_c3)⟩ } }

/-- Concrete valid ECDSA input triple `(k = 1, d = 1, z = 0)` for non-vacuity witnessing. -/
def ecdsa4BioWitnessInput : Ecdsa4BioInput :=
  (ecdsa4BioNatToWords32 8 1, ecdsa4BioNatToWords32 8 1, ecdsa4BioNatToWords32 8 0)

theorem ecdsa4BioWitnessInput_valid : Ecdsa4BioValidInput ecdsa4BioWitnessInput := by
  have h1 : ecdsa4BioWordsVal (ecdsa4BioNatToWords32 8 1) = 1 :=
    ecdsa4BioWordsVal_natToWords32 8 1 (by decide)
  refine ⟨ecdsa4BioNatToWords32_length 8 1, ecdsa4BioNatToWords32_length 8 1,
    ecdsa4BioNatToWords32_length 8 0, h1 ▸ Nat.le_refl 1, ?_, h1 ▸ Nat.le_refl 1, ?_⟩
  · change ecdsa4BioWordsVal (ecdsa4BioNatToWords32 8 1) < n256
    rw [h1]
    decide
  · change ecdsa4BioWordsVal (ecdsa4BioNatToWords32 8 1) < n256
    rw [h1]
    decide

theorem ecdsa4BioInitSystem_ready :
    CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded ecdsa4BioInitSystem := by
  have hfit : ∀ cid : CoreId, (imemWordsOfImage (ecdsa4BioImg cid)).length ≤ 2 ^ 10 := fun cid => by
    have hl : (imemWordsOfImage (ecdsa4BioImg cid)).length = (ecdsa4ImemWords cid).length := by
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> rfl
    rw [hl, ecdsa4ImemWords_length]
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro cid
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> rfl
  · intro cid _
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro cid hfalse
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;>
      exact absurd hfalse (by decide)
  · intro fid
    rcases ecdsa4Bio_coreId_cases fid with rfl | rfl | rfl | rfl <;> rfl
  · intro cid i hi
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
    · dsimp only [ecdsa4BioInitSystem, ecdsa4BioImg, Vec4.get]
      have h := wordMem_readWord_loadWords_in ({} : Imem) 0#10 (imemWordsOfImage p256_4core_c0)
        (hfit 0) hi
      rw [BitVec.zero_add] at h
      exact h
    · dsimp only [ecdsa4BioInitSystem, ecdsa4BioImg, Vec4.get]
      have h := wordMem_readWord_loadWords_in ({} : Imem) 0#10 (imemWordsOfImage p256_4core_c1)
        (hfit 1) hi
      rw [BitVec.zero_add] at h
      exact h
    · dsimp only [ecdsa4BioInitSystem, ecdsa4BioImg, Vec4.get]
      have h := wordMem_readWord_loadWords_in ({} : Imem) 0#10 (imemWordsOfImage p256_4core_c2)
        (hfit 2) hi
      rw [BitVec.zero_add] at h
      exact h
    · dsimp only [ecdsa4BioInitSystem, ecdsa4BioImg, Vec4.get]
      have h := wordMem_readWord_loadWords_in ({} : Imem) 0#10 (imemWordsOfImage p256_4core_c3)
        (hfit 3) hi
      rw [BitVec.zero_add] at h
      exact h

/-- **Constructive Non-Vacuity Witness (`ecdsa4bio_init_witness`, ZERO Kraken TCB):**
Exhibits concrete `BioSystem` (`ecdsa4BioInitSystem`), concrete valid ECDSA input
(`ecdsa4BioWitnessInput`), and concrete hardware-reset `1,202`-FF `qPicoRv32` states satisfying
`Ecdsa4BioValidInput`, `CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded`, `NoQuantaRdAt`, and
`CoreBoundaryRel` simultaneously across ALL 4 cores `cid ∈ {0, 1, 2, 3}`! -/
theorem ecdsa4bio_init_witness :
    ∃ (bio0 : BioSystem) (inp : Ecdsa4BioInput) (q0 : PicoRv32State)
      (core0 : BioCoreState) (rstInp : PicoRv32In),
      Ecdsa4BioValidInput inp ∧
      CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0 ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 ∧
      (∀ cid : CoreId,
        let shFed := (feedEcdsa4BioInputs inp bio0).shared
        NoQuantaRdAt cid shFed 0#32 ∧
        ∃ qRst : PicoRv32State, CoreBoundaryRel cid qRst (bio0.cores.get cid) shFed) := by
  let core0 : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  have hregs0 : absBioRegs witnessQ0.cpuregs.regs = core0.regs := by
    have hZero : ∀ n i : Nat, (zeroQVec32 n).getD 0#32 i = 0#32 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro i
        cases i with
        | zero => rfl
        | succ j => exact ih j
    dsimp only [witnessQ0, core0, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg]
    simp only [hZero]
  have hImFed : Ecdsa4BioImemsLoaded
      (feedEcdsa4BioInputs ecdsa4BioWitnessInput ecdsa4BioInitSystem).shared.imems := by
    have hEq : ∀ (bio : BioSystem) (fid : FifoId) (ws : List (BitVec 32)),
        (hostPushFifoWords bio fid ws).shared.imems = bio.shared.imems := fun bio fid ws => by
      induction ws generalizing bio with
      | nil => rfl
      | cons w rest ih =>
        simpa [hostPushFifoWords, hostPushFifo, stepSystem, applyHostAction] using ih _
    unfold feedEcdsa4BioInputs
    rw [hEq, hEq, hEq]
    exact ecdsa4BioInitSystem_ready.2.2.2.2.2.2
  refine ⟨ecdsa4BioInitSystem, ecdsa4BioWitnessInput, witnessQ0, core0, witnessRstInp,
    ecdsa4BioWitnessInput_valid, ecdsa4BioInitSystem_ready, hregs0, ⟨by decide, by decide⟩, rfl,
    fun cid => ?_⟩
  have hnqr := ecdsa4bio_all4_noQuantaRdAt_pc0 cid (hImFed cid)
  obtain ⟨qRst, _, hRel⟩ := qPicoRv32_reset_establishes_rel cid witnessQ0 core0
    (feedEcdsa4BioInputs ecdsa4BioWitnessInput ecdsa4BioInitSystem).shared {} witnessRstInp
    hregs0 ⟨by decide, by decide⟩ rfl hnqr
  have hCoreEq : ecdsa4BioInitSystem.cores.get cid = BioCoreState.reset core0 := by
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl <;> rfl
  exact ⟨hnqr, qRst, hCoreEq ▸ hRel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
