/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.MainDriver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore

/-!
# End-to-End 1-BIO NIST P-256 XYZZ ECDSA Signer (`P256.XyzzEcdsa1Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for the single-load Baochip-1x 1-BIO
NIST P-256 ECDSA signer **`p256_1core_xyzz_ecdsa`** (`text = 2,668 B`, `rodata = 1,136 B`,
`stack = 288 B`, `total = 4,092 / 4,096 B`, `blep001 = 0`):
1. **`p256_xyzz_ecdsa_1bio_blep001_cert`**: static `BLEP-001` errata freedom & 4 KiB SRAM fit.
2. **`p256_xyzz_ecdsa_1bio_bioCore_exec`**: pure 3-stage `BioIsa.bioCoreSteps` execution on Core 0
   respecting the real hardware 9-word FIFO depth (`bioFifoDepth = 9`), computing exact FIPS 186-4 /
   BoringSSL P-256 ECDSA signature `(r, s)` with `r = (k · G).x % n256` and
   `s = (k⁻¹ · (z + r · d)) % n256`, exact 30-bit hardware cycle delta on `FIFO3`, clean halt trap
   at `pc = 0x07b2#32`, `XyzzImemOk`, and `XyzzNonFifoFrame`.
3. **`p256_xyzz_ecdsa_1bio_bioSystemSteps`** & **`p256_xyzz_ecdsa_1bio_bioContract`**: full
   chunked `BioSystemSteps` execution + `VexPerspective.BioCryptoOpContract` (arbitrary non-host
   interleaving safety, IMEM preservation, zero pre-done traps, monotone completion, constructive
   reachability, and timing-only constant-time).
4. **`p256_xyzz_ecdsa_1bio_safely`** & **`p256_xyzz_ecdsa_1bio_fair_terminates`**: `Safely`
   safety + real countdown-rank `LiveRank` fair termination driven solely by `CoreFair evs 0`.
5. **`p256_xyzz_ecdsa_1bio_obs_ct_core`** & **`p256_xyzz_ecdsa_1bio_timing_ct_and_sram`**:
   secret-independent `XyzzObsStepClass` observation trace across all 3 stages (exact
   `(pc, memAccess, status)` outside `[0x0adc, 0x0edc)` and `.privCombTblRead` inside Core 0's
   private 4 KiB SRAM comb table), plus exact `corePcTrace` equality across all 4 BIO cores paired
   with `ImemRam.qImemRam_obs_irrelevant`.
6. **`p256_xyzz_ecdsa_1bio_qPicoRv32`**: direct fabricated `1,202`-FF Quartz `qPicoRv32`
   (`runPicoCoreStream` + `CoreBoundaryRel`) RTL lift across all 3 stages under arbitrary
   `BusLive readys` wait states.
7. **`p256_xyzz_ecdsa_1bio_init_exists`**: constructive non-vacuity witness establishing every
   precondition simultaneously (including `CoreBoundaryRel` on `qPicoRv32`).

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported public signature (`MainDriver` and `KrakenKit.SeqCore` are imported privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Architectural Stage Constants & Host Feeders -/

/-- Exact Core-0 step count of Stage 0 (`_start` + 8-word `k` ingress, `0x0000..0x0626`). -/
noncomputable def xyzzEcdsaStage0Count : Nat := 53

/-- Exact Core-0 step count of Stage 1 (Phase 0b + Phase 1 comb + Phase 2A/2B + Phase 3a `r`
push). -/
noncomputable def xyzzEcdsaStage1Count : Nat := 960025

/-- Exact Core-0 step count of Stage 2 (8-word `s` push + `cycles` push + `sp += 0xa8` + halt
trap). -/
noncomputable def xyzzEcdsaStage2Count : Nat := 43

/-- Initial host FIFO feeder for Stage 0: pushes 8-word `k → FIFO0` and 8-word `d → FIFO1`. -/
noncomputable def feedXyzzStage0Inputs (inp : XyzzEcdsaInput) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords (hostPushFifoWords bio 0 inp.1) 1 inp.2.2

/-- Host FIFO feeder between Stage 0 and Stage 1: pushes 8-word digest `z → FIFO0`. -/
noncomputable def feedXyzzStage1Z (inp : XyzzEcdsaInput) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords bio 0 inp.2.1

/-- Complete chunked host+Core-0 preparation through Stage 1 + draining `r` from `FIFO2`, leaving
Core 0 poised at Stage 2 (`0x07a2#32`, all 4 FIFOs empty, depth strictly `≤ 8 < 9` throughout). -/
noncomputable def feedXyzzThroughStage1 (inp : XyzzEcdsaInput) (bio0 : BioSystem) : BioSystem :=
  let b0 := feedXyzzStage0Inputs inp bio0
  let b1 := runTrace b0 (List.replicate xyzzEcdsaStage0Count (.coreStep 0 0#30))
  let b2 := feedXyzzStage1Z inp b1
  let b3 := runTrace b2 (List.replicate xyzzEcdsaStage1Count (.coreStep 0 0#30))
  (hostPopFifoWords b3 2 8).2

/-- Host action pushing `ws` to `fid` on `BioSharedState` directly. -/
noncomputable def pushWordsToShared (sh : BioSharedState) (fid : FifoId) (ws : List (BitVec 32)) :
    BioSharedState :=
  { sh with fifos := sh.fifos.set fid { entries := (sh.fifos.get fid).entries ++ ws } }

/-- Host action draining `fid` on `BioSharedState` directly. -/
noncomputable def clearFifoOnShared (sh : BioSharedState) (fid : FifoId) : BioSharedState :=
  { sh with fifos := sh.fifos.set fid { entries := [] } }

end

/-! ## 2. Private Bridges from `MainDriver` to Zero-Kraken-TCB `BioSystem` & `qPicoRv32` -/

private theorem xyzzStage1Count_eq : xyzzEcdsaStage1Count = xyzzStage1Steps := by
  unfold xyzzEcdsaStage1Count xyzzStage1Steps mainP2ASteps mainP2BSteps sgRunSteps
  have hEq : ∀ (modN : Bool),
      ((List.range 20).map (sgBatchSteps modN)).sum =
      ((List.range 20).map fun b =>
        if b = 19 then 839 + (if b < 10 then 1 else 0) + 30 * (min 8 ((19 - b) / 2 + 3)) +
          (if modN then 530 else 563) + 2
        else 839 + (if b < 10 then 1 else 0) + 30 * (min 8 ((19 - b) / 2 + 3)) +
          (if modN then 530 else 563) + 102 + 36 * (min 8 ((19 - b) / 2 + 3)) +
          (if modN then 530 else 563)).sum := by
    intro modN
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    simp only [List.mem_range] at hb
    unfold sgBatchSteps sgBatchHalf1Steps sgDeSelSteps
    rw [sgLimbs_eq_formula hb, sgLimbs_eq_formula (by decide : 19 < 20)]
    by_cases h19 : b = 19
    · subst h19; rfl
    · simp [h19]
  rw [hEq false, hEq true]
  decide +kernel

private theorem hostPushFifoWords_nonFifo_eq (bio : BioSystem) (fid : FifoId)
    (ws : List (BitVec 32)) :
    (hostPushFifoWords bio fid ws).cores = bio.cores ∧
    (hostPushFifoWords bio fid ws).coreEnabled = bio.coreEnabled ∧
    (hostPushFifoWords bio fid ws).shared.imems = bio.shared.imems ∧
    XyzzNonFifoFrame bio.shared (hostPushFifoWords bio fid ws).shared := by
  induction ws generalizing bio with
  | nil => exact ⟨rfl, rfl, rfl, XyzzNonFifoFrame.refl _⟩
  | cons w rest ih =>
    have h1 : (hostPushFifo bio fid w).cores = bio.cores ∧
        (hostPushFifo bio fid w).coreEnabled = bio.coreEnabled ∧
        (hostPushFifo bio fid w).shared.imems = bio.shared.imems ∧
        XyzzNonFifoFrame bio.shared (hostPushFifo bio fid w).shared :=
      ⟨rfl, rfl, rfl, XyzzNonFifoFrame.refl _⟩
    obtain ⟨hc, he, hi, hf⟩ := ih (hostPushFifo bio fid w)
    exact ⟨hc.trans h1.1, he.trans h1.2.1, hi.trans h1.2.2.1, h1.2.2.2.trans hf⟩

private theorem hostPopFifoWords_nonFifo_eq (bio : BioSystem) (fid : FifoId) (n : Nat) :
    (hostPopFifoWords bio fid n).2.cores = bio.cores ∧
    (hostPopFifoWords bio fid n).2.coreEnabled = bio.coreEnabled ∧
    (hostPopFifoWords bio fid n).2.shared.imems = bio.shared.imems ∧
    (∀ f', f' ≠ fid →
      (hostPopFifoWords bio fid n).2.shared.fifos.get f' = bio.shared.fifos.get f') ∧
    XyzzNonFifoFrame bio.shared (hostPopFifoWords bio fid n).2.shared := by
  induction n generalizing bio with
  | zero => exact ⟨rfl, rfl, rfl, fun _ _ => rfl, XyzzNonFifoFrame.refl _⟩
  | succ k ih =>
    let b1 := applyHostAction bio (.popFifo fid)
    have hNe1 : ∀ f', f' ≠ fid → b1.shared.fifos.get f' = bio.shared.fifos.get f' := by
      intro f' h
      simp only [b1, applyHostAction]
      rcases f' with ⟨a, ha⟩; rcases fid with ⟨b, hb⟩
      have hab : a ≠ b := fun he => h (Fin.ext he)
      match a, ha, b, hb with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hab
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl
    obtain ⟨hc, he, hi, hne, hf⟩ := ih b1
    exact ⟨hc, he, hi, fun f' h => (hne f' h).trans (hNe1 f' h), hf⟩

private theorem bioSystemSteps_hostPushWords (bio : BioSystem) (fid : FifoId)
    (ws : List (BitVec 32)) :
    BioSystemSteps (ws.map fun w => BioEvent.host (.pushFifo fid w)) bio
      (hostPushFifoWords bio fid ws) := by
  induction ws generalizing bio with
  | nil => exact .nil bio
  | cons w rest ih =>
    simp only [List.map_cons, hostPushFifoWords]
    exact .cons rfl (ih (hostPushFifo bio fid w))

private theorem bioSystemSteps_hostPopWords (bio : BioSystem) (fid : FifoId) (n : Nat) :
    BioSystemSteps (List.replicate n (BioEvent.host (.popFifo fid))) bio
      (hostPopFifoWords bio fid n).2 := by
  induction n generalizing bio with
  | zero => exact .nil bio
  | succ k ih =>
    simp only [List.replicate_succ, hostPopFifoWords]
    exact .cons rfl (ih (applyHostAction bio (.popFifo fid)))

private theorem stepSystem_core0_trapped_eq_xyzz (sys : BioSystem) (clk : BitVec 30)
    (htr : (sys.cores.get 0).trapped = true) :
    (stepSystem sys (.coreStep 0 clk)).1 = sys := by
  unfold stepSystem
  cases hen : sys.coreEnabled.get 0
  · simp [hen]
  · simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [stepCore_trapped_idempotent 0 (sys.cores.get 0) sys.shared _ htr]
    cases sys; simp [vec4_set_get_same]

private theorem runTrace_core0_trapped_eq_xyzz (sys : BioSystem) (clks : List (BitVec 30))
    (htr : (sys.cores.get 0).trapped = true) :
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) = sys := by
  induction clks with
  | nil => rfl
  | cons clk rest ih =>
    simp only [List.map_cons, runTrace, List.foldl_cons]
    rw [stepSystem_core0_trapped_eq_xyzz sys clk htr]
    exact ih

private theorem runTrace_core0_eq_bioCoreSteps_xyzz (sys : BioSystem) (clks : List (BitVec 30))
    (hen : sys.coreEnabled.get 0 = true) (c' : BioCoreState) (sh' : BioSharedState)
    (hrun : bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs clks) = (c', sh')) :
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) =
      { sys with cores := sys.cores.set 0 c', shared := sh' } := by
  have h := (bioSystemSteps_eq_runTrace (bioSystemSteps_coreRun_lift sys 0 clks hen)).symm
  rw [hrun] at h
  exact h

private theorem xyzz_throughStage1_spec {inp : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0) :
    let b0 := feedXyzzStage0Inputs inp bio0
    let b1 := runTrace b0 (List.replicate xyzzEcdsaStage0Count (.coreStep 0 0#30))
    let b2 := feedXyzzStage1Z inp b1
    let b3 := runTrace b2 (List.replicate xyzzEcdsaStage1Count (.coreStep 0 0#30))
    let b4 := feedXyzzThroughStage1 inp bio0
    (b3.shared.fifos.get 2).entries = xyzzExpectedRWords inp ∧
    (hostPopFifoWords b3 2 8).1 = xyzzExpectedRWords inp ∧
    XyzzStage2ArchReady inp 0#32 (b4.cores.get 0) b4.shared ∧
    (∀ c : CoreId, b4.coreEnabled.get c = (1#4 : BitVec 4).getLsbD c.val) ∧
    (∀ c : CoreId, c ≠ 0 → b4.cores.get c = bio0.cores.get c) ∧
    (∀ c : CoreId, (b4.cores.get c).trapped = false) := by
  intro b0 b1 b2 b3 b4
  have hE := hR.2.2.2.1
  have hEn0 : bio0.coreEnabled.get 0 = true := by rw [hR.1 0]; decide
  have hC0 := hR.2.1 0 (by decide)
  -- Feed Stage 0: k -> FIFO0, d -> FIFO1
  have hP0 := hostPushFifoWords_entries bio0 0 inp.1 (by rw [hE 0, hI.1]; decide)
  have hP1 := hostPushFifoWords_entries (hostPushFifoWords bio0 0 inp.1) 1 inp.2.2
    (by rw [hP0.2.1 1 (by decide), hE 1, hI.2.2.1]; decide)
  have hb0F0 : (b0.shared.fifos.get 0).entries = inp.1 := by
    dsimp only [b0, feedXyzzStage0Inputs]; rw [hP1.2.1 0 (by decide), hP0.1, hE 0]; rfl
  have hb0F1 : (b0.shared.fifos.get 1).entries = inp.2.2 := by
    dsimp only [b0, feedXyzzStage0Inputs]; rw [hP1.1, hP0.2.1 1 (by decide), hE 1]; rfl
  have hb0F2 : (b0.shared.fifos.get 2).entries = [] := by
    dsimp only [b0, feedXyzzStage0Inputs]; rw [hP1.2.1 2 (by decide), hP0.2.1 2 (by decide), hE 2]
  have hb0F3 : (b0.shared.fifos.get 3).entries = [] := by
    dsimp only [b0, feedXyzzStage0Inputs]; rw [hP1.2.1 3 (by decide), hP0.2.1 3 (by decide), hE 3]
  have hb0C : b0.cores = bio0.cores := hP1.2.2.1.trans hP0.2.2.1
  have hb0En : b0.coreEnabled = bio0.coreEnabled := hP1.2.2.2.1.trans hP0.2.2.2.1
  have hb0Im : b0.shared.imems = bio0.shared.imems := hP1.2.2.2.2.trans hP0.2.2.2.2
  -- Run Stage 0
  have hRep0 : List.replicate xyzzEcdsaStage0Count (BioEvent.coreStep 0 0#30) =
      (List.replicate xyzzEcdsaStage0Count 0#30).map fun c => BioEvent.coreStep 0 c := by
    rw [List.map_replicate]
  obtain ⟨c₁, sh₁, _, hex₀, hnt₁, hnp₁, hpc₁, hx2₁, him₁, _, hf0₁, hf1₁, hf2₁, hf3₁, hkM₁⟩ :=
    xyzz_core0_stage0_exec (c₀ := b0.cores.get 0) (sh₀ := b0.shared) (inp := inp)
      (clks := List.replicate xyzzEcdsaStage0Count 0#30) hI (by rw [List.length_replicate]; rfl)
      (hb0C ▸ hC0.2.1) (hb0C ▸ hC0.2.2.1) (hb0C ▸ hC0.1) (hb0Im ▸ hR.2.2.2.2.2.2)
      hb0F0 hb0F1 hb0F2 hb0F3
  have hb1Eq : b1 = { b0 with cores := b0.cores.set 0 c₁, shared := sh₁ } :=
    (congrArg (runTrace b0) hRep0).trans
      (runTrace_core0_eq_bioCoreSteps_xyzz b0 (List.replicate xyzzEcdsaStage0Count 0#30)
        (hb0En ▸ hEn0) c₁ sh₁ hex₀.toCoreIoExec.run_eq)
  -- Feed z -> FIFO0
  have hPz := hostPushFifoWords_entries b1 0 inp.2.1
    (by rw [hb1Eq]; dsimp only; rw [hf0₁, hI.2.1]; decide)
  have hR1 : XyzzStage1ArchReady inp (b2.cores.get 0) b2.shared := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.1, hb1Eq]; dsimp only; rw [Vec4.get_set_same]
      exact hnt₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.1, hb1Eq]; dsimp only; rw [Vec4.get_set_same]
      exact hnp₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.1, hb1Eq]; dsimp only; rw [Vec4.get_set_same]
      exact hpc₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.1, hb1Eq]; dsimp only; rw [Vec4.get_set_same]
      exact hx2₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.2.2, hb1Eq]; exact him₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.1, hb1Eq]; dsimp only; rw [hf0₁]; rfl
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.1 1 (by decide), hb1Eq]; exact hf1₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.1 2 (by decide), hb1Eq]; exact hf2₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.1 3 (by decide), hb1Eq]; exact hf3₁
    · dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.2.2, hb1Eq]; exact hkM₁
  -- Run Stage 1
  have hRep1 : List.replicate xyzzEcdsaStage1Count (BioEvent.coreStep 0 0#30) =
      (List.replicate xyzzEcdsaStage1Count 0#30).map fun c => BioEvent.coreStep 0 c := by
    rw [List.map_replicate]
  obtain ⟨c₂, sh₂, _, hex₁, hnt₂, hnp₂, hpc₂, hx2₂, hx10₂, hx11₂, hx13₂, him₂, _,
    hf0₂, hf1₂, hf2₂, hf3₂, hsM₂⟩ :=
    xyzz_core0_stage1_exec (c₁ := b2.cores.get 0) (sh₁ := b2.shared) (inp := inp)
      (clks := List.replicate xyzzEcdsaStage1Count 0#30) hI
      (by rw [List.length_replicate]; exact xyzzStage1Count_eq) hR1
  have hx13Zero : c₂.regs.X13 = 0#32 := by
    rw [hx13₂, List.getElem_replicate, List.getElem_replicate]; decide
  have hb3Eq : b3 = { b2 with cores := b2.cores.set 0 c₂, shared := sh₂ } := by
    have hb2En : b2.coreEnabled.get 0 = true := by
      dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.2.1, hb1Eq]; dsimp only; rw [hb0En]; exact hEn0
    exact (congrArg (runTrace b2) hRep1).trans
      (runTrace_core0_eq_bioCoreSteps_xyzz b2 (List.replicate xyzzEcdsaStage1Count 0#30)
        hb2En c₂ sh₂ hex₁.toCoreIoExec.run_eq)
  have hb3F2 : (b3.shared.fifos.get 2).entries = xyzzExpectedRWords inp := by
    rw [hb3Eq]; exact hf2₂
  have hPopR := hostPopFifoWords_exact b3 2 (xyzzExpectedRWords inp) hb3F2
  rw [xyzzExpectedRWords_length] at hPopR
  have hPopNF := hostPopFifoWords_nonFifo_eq b3 2 8
  have hb4Eq : b4 = (hostPopFifoWords b3 2 8).2 := rfl
  refine ⟨hb3F2, hPopR.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hnt₂
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hnp₂
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hpc₂
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hx2₂
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hx10₂
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hx11₂
  · rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_same]; exact hx13Zero
  · rw [hb4Eq, hPopNF.2.2.1, hb3Eq]; exact him₂
  · rw [hb4Eq, hPopNF.2.2.2.1 0 (by decide), hb3Eq]; exact hf0₂
  · rw [hb4Eq, hPopNF.2.2.2.1 1 (by decide), hb3Eq]; exact hf1₂
  · rw [hb4Eq]; exact hPopR.2
  · rw [hb4Eq, hPopNF.2.2.2.1 3 (by decide), hb3Eq]; exact hf3₂
  · rw [hb4Eq, hPopNF.2.2.1, hb3Eq]; exact hsM₂
  · intro c
    rw [hb4Eq, hPopNF.2.1, hb3Eq]; dsimp only
    dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.2.1, hb1Eq]; dsimp only; rw [hb0En]; exact hR.1 c
  · intro c hne
    rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only; rw [Vec4.get_set_of_ne _ hne.symm]
    dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.1, hb1Eq]; dsimp only
    rw [Vec4.get_set_of_ne _ hne.symm, hb0C]
  · intro c
    rw [hb4Eq, hPopNF.1, hb3Eq]; dsimp only
    by_cases h0 : c = 0
    · subst h0; rw [Vec4.get_set_same]; exact hnt₂
    · rw [Vec4.get_set_of_ne _ (Ne.symm h0)]
      dsimp only [b2, feedXyzzStage1Z]; rw [hPz.2.2.1, hb1Eq]; dsimp only
      rw [Vec4.get_set_of_ne _ (Ne.symm h0), hb0C]
      rcases c with ⟨cn, hcn⟩
      match cn, hcn with
      | 0, _ => exact absurd rfl h0
      | 1, _ => exact hR.2.2.1 1 (by decide)
      | 2, _ => exact hR.2.2.1 2 (by decide)
      | 3, _ => exact hR.2.2.1 3 (by decide)

/-! ## 3. Stage-2 Prefix / Interleaving Invariants for `BioCryptoOpContract`, `Safely`, `CoreFair`
-/

private theorem applyDeviceWrite_imems_eq (core : BioCoreState) (shared : BioSharedState)
    (rd : Kraken.RISCV.Reg) (w : BitVec 32) : (applyDeviceWrite core shared rd w).2.imems =
      shared.imems := by
  cases rd <;> rfl

private theorem popMaskedFifos_imems_eq (shared : BioSharedState) (mask : BitVec 4) :
    (popMaskedFifos shared mask).imems = shared.imems := by
  unfold popMaskedFifos; rfl

private noncomputable def isStage2NoStoreOp : Kraken.RISCV.Operation → Bool
  | .LW _ _ | .ADD _ _ _ | .ADDI _ _ _ | .BNE _ _ _ => true
  | _ => false

private theorem evalBioEffects_imems_eq_of_lw (shA : BioSharedState)
    (regs : Kraken.RISCV.RegFile 32) (rd : Kraken.RISCV.Reg) (addr : BitVec 32)
    (nextPc64 : Int64) {st' : Kraken.RISCV.MachineState 32} {sh' : BioSharedState}
    (h : evalBioEffects 0 shA
      (if (!Kraken.RISCV.isAligned .W32 addr) = true then
        Kraken.Effects.gp_unaligned addr 4
      else
        Kraken.require_access Kraken.Effects.require_read_access addr 4#32 fun _ =>
          match Mem.loadInt (∅ : Mem 32) addr 4 with
          | some i =>
            ({ regs := regs } : Kraken.RISCV.MachineData 32).setReg rd
              (BitVec.signExtend 32 (BitVec.ofInt 32 i)) fun d' =>
                Kraken.Effects.done { data := d', pc := nextPc64 }
          | none =>
            Kraken.Effects.nonmem_load ∅ addr 32 fun v dmem =>
              ({ regs := regs, dmem := dmem } : Kraken.RISCV.MachineData 32).setReg rd
                (BitVec.signExtend 32 v) fun d' =>
                  Kraken.Effects.done { data := d', pc := nextPc64 }) = some (st', sh')) :
    sh' = shA := by
  by_cases hal : Kraken.RISCV.isAligned .W32 addr = true
  · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.require_access] at h
    split at h <;> (
      simp only [evalBioEffects] at h
      cases hld : Mem.loadInt (∅ : Mem 32) addr 4
      · simp only [hld, evalBioEffects, Kraken.RISCV.MachineData.setReg] at h
        cases h; rfl
      · simp only [hld, evalBioEffects, Kraken.RISCV.MachineData.setReg] at h
        cases h; rfl)
  · simp only [Bool.eq_false_iff.mpr hal, Bool.not_false, ↓reduceIte, evalBioEffects] at h
    cases h

private theorem execBioDatapathOp_imems_eq_of_stage2 {shA shM : BioSharedState}
    {regs : Kraken.RISCV.RegFile 32} {pc32 nextPc : BitVec 32} {op : Kraken.RISCV.Operation}
    {sz : Nat} {rd? : Option Kraken.RISCV.Reg} {wbVal : Option (BitVec 32)}
    (hop : isStage2NoStoreOp op = true)
    (hde : execBioDatapathOp 0 shA regs pc32 op sz rd? = some (nextPc, wbVal, shM)) :
    shM.imems = shA.imems := by
  cases op <;> simp [isStage2NoStoreOp] at hop
  case ADD =>
    unfold execBioDatapathOp at hde
    dsimp only [Kraken.RISCV.Operation.interp, evalBioEffects] at hde
    cases hde
    rfl
  case ADDI =>
    unfold execBioDatapathOp at hde
    dsimp only [Kraken.RISCV.Operation.interp, evalBioEffects] at hde
    cases hde
    rfl
  case BNE rs1 rs2 _ =>
    unfold execBioDatapathOp at hde
    dsimp only [Kraken.RISCV.Operation.interp] at hde
    cases hcond : (regs.get rs1 != regs.get rs2)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, evalBioEffects] at hde
      cases hde
      rfl
    · simp only [hcond, ↓reduceIte, evalBioEffects] at hde
      cases hde
      rfl
  case LW rd src =>
    unfold execBioDatapathOp at hde
    dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.load,
      Kraken.RISCV.MemWidth.bytes, Kraken.RISCV.MemWidth.bits,
      Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hde
    split at hde
    · rename_i st' sh' hev
      have hsh := evalBioEffects_imems_eq_of_lw shA regs rd _ _ hev
      cases hde
      rw [hsh]
    · dsimp only [execMisalignedFallback] at hde
      cases hde
      rfl

private noncomputable def stage2DecodeNoStore (pc : BitVec 32) : Bool :=
  match bioDecode (KrakenKit.fetchHalfAtImg xyzzCycleImg pc)
      (KrakenKit.fetchWord32AtImg xyzzCycleImg pc) with
  | some d => isStage2NoStoreOp d.instr.op
  | none => false

private theorem xyzz_step_stage2_imem_eq {c c₁ : BioCoreState} {sh sh₁ : BioSharedState}
    {clk : BitVec 30} {pc : BitVec 32}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = pc)
    (him : XyzzImemLoaded (sh.imems.get 0))
    (hpcIn : pc ∈ [0x07a2#32, 0x07a4#32, 0x07a6#32, 0x07a8#32, 0x07aa#32, 0x07ac#32, 0x07ae#32])
    (hst : stepCore 0 c sh { quantum := false, clkCount := clk } = (c₁, sh₁, .stepped)) :
    sh₁.imems.get 0 = sh.imems.get 0 ∧ c₁.pendingWb = none := by
  have hStepNoStore : ∀ {lo : BitVec 16} {w32 : BitVec 32} {d : DecodedBioInstr},
      bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = lo →
      bioFetchWord32 0 sh (c.pc &&& ~~~1#32) = w32 →
      bioDecode lo w32 = some d →
      isStage2NoStoreOp d.instr.op = true →
      sh₁.imems.get 0 = sh.imems.get 0 ∧ c₁.pendingWb = none := by
    intro lo w32 d hlo hw hdec hop
    unfold stepCore at hst
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hlo, hw, hdec] at hst
    cases hbl : checkReadBlock c sh { quantum := false, clkCount := clk } d with
    | some _ => rw [hbl] at hst; cases hst
    | none =>
      rw [hbl] at hst; dsimp only at hst
      cases hde : execBioDatapath 0 (popMaskedFifos sh (bioFifoRdMask d))
          (buildKrakenEvalRegs 0 c sh { quantum := false, clkCount := clk } d)
          (c.pc &&& ~~~1#32) d with
      | none => rw [hde] at hst; cases hst
      | some tri =>
        rcases tri with ⟨nextPc, wbVal?, shM⟩
        rw [hde] at hst; dsimp only at hst
        have himM : shM.imems = sh.imems :=
          (execBioDatapathOp_imems_eq_of_stage2 hop hde).trans (popMaskedFifos_imems_eq sh _)
        cases hrd : d.rd with
        | none =>
          rw [hrd] at hst; dsimp only at hst; cases hst
          exact ⟨by rw [himM], rfl⟩
        | some rd =>
          rw [hrd] at hst
          cases hwb : wbVal? with
          | none =>
            rw [hwb] at hst; cases hst
            exact ⟨by rw [himM], rfl⟩
          | some wdata =>
            rw [hwb] at hst; dsimp only at hst
            cases hcw : checkWriteBlock shM { quantum := false, clkCount := clk } rd with
            | none =>
              rw [hcw] at hst; dsimp only at hst
              have hEq := Prod.mk.inj hst
              have hEq2 := Prod.mk.inj hEq.2
              have hsh1 : sh₁ = (applyDeviceWrite c shM rd wdata).2 := hEq2.1.symm
              have hc1 : c₁ = { (applyDeviceWrite c shM rd wdata).1 with pc := nextPc } :=
                hEq.1.symm
              refine ⟨by rw [hsh1, applyDeviceWrite_imems_eq, himM], ?_⟩
              rw [hc1]; cases rd <;> exact hnp
            | some _ =>
              rw [hcw] at hst; dsimp only at hst
              split at hst <;> cases hst
  have hFetch : ∀ (n : Nat), n % 2 = 0 → n < 2670 → c.pc = BitVec.ofNat 32 n →
      bioFetchHalf 0 sh (c.pc &&& ~~~1#32) =
        KrakenKit.fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 n) ∧
      bioFetchWord32 0 sh (c.pc &&& ~~~1#32) =
        KrakenKit.fetchWord32AtImg xyzzCycleImg (BitVec.ofNat 32 n) := by
    intro n hev hlt heq
    have hmask : BitVec.ofNat 32 n &&& ~~~1#32 = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hff : (~~~1#32 : BitVec 32).toNat = 2 ^ 32 - 2 := by decide +kernel
      rw [hff]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      cases k with
      | zero => simp [Nat.testBit_zero]; omega
      | succ k' =>
        by_cases hk : k' < 31
        · have h1 : (2 ^ 32 - 2).testBit (k' + 1) = true := by
            have : (2 ^ 32 - 2 : Nat) = 2 * (2 ^ 31 - 1) := by decide
            rw [this, Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
            exact Nat.testBit_two_pow_sub_one 31 k' |> fun h => by simpa [hk] using h
          simp [h1]
        · have hnLt : n < 2 ^ (k' + 1) :=
            Nat.lt_of_lt_of_le (Nat.lt_trans hlt (by decide : 2670 < 2 ^ 32))
              (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit_lt_two_pow hnLt]
    rw [heq, hmask]
    exact ⟨bioFetchHalf_eq_cycleImg him hev (by omega), bioFetchWord32_eq_cycleImg him hev hlt⟩
  have hAllOk : [0x07a2#32, 0x07a4#32, 0x07a6#32, 0x07a8#32, 0x07aa#32, 0x07ac#32, 0x07ae#32].all
      stage2DecodeNoStore = true := by decide +kernel
  have hOk : stage2DecodeNoStore pc = true := List.all_eq_true.mp hAllOk pc hpcIn
  unfold stage2DecodeNoStore at hOk
  cases hdec : bioDecode (KrakenKit.fetchHalfAtImg xyzzCycleImg pc)
      (KrakenKit.fetchWord32AtImg xyzzCycleImg pc) with
  | none => rw [hdec] at hOk; cases hOk
  | some d =>
    rw [hdec] at hOk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpcIn
    rcases hpcIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hFetch 0x07a2 (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk
    · obtain ⟨h1, h2⟩ := hFetch 0x07a4 (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk
    · obtain ⟨h1, h2⟩ := hFetch 0x07a6 (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk
    · obtain ⟨h1, h2⟩ := hFetch 0x07a8 (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk
    · obtain ⟨h1, h2⟩ := hFetch 0x07aa (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk
    · obtain ⟨h1, h2⟩ := hFetch 0x07ac (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk
    · obtain ⟨h1, h2⟩ := hFetch 0x07ae (by decide) (by decide) hpc
      exact hStepNoStore h1 h2 hdec hOk

private theorem xyzzStepExec_stage2_prefix_imem {pcs obs ops c₀ sh₀ cs c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ cs c₁ sh₁)
    (hnp : c₀.pendingWb = none) (him : XyzzImemLoaded (sh₀.imems.get 0))
    (hpcs : ∀ p ∈ pcs, p ∈ [0x07a2#32, 0x07a4#32, 0x07a6#32, 0x07a8#32, 0x07aa#32, 0x07ac#32,
      0x07ae#32]) :
    ∀ k ≤ cs.length,
      (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (cs.take k))).2.imems.get 0 = sh₀.imems.get 0 := by
  induction h with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; rfl
  | step hpc _ hnt _ _ _ _ _ hst _ _ _ _ _ ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ m =>
      simp only [List.take_succ_cons, nonQuantumEnvs, List.map_cons, bioCoreSteps]
      rw [hst]
      obtain ⟨h1, hnp1⟩ :=
        xyzz_step_stage2_imem_eq hnt hnp hpc him (hpcs _ (List.mem_cons_self ..)) hst
      exact (ih hnp1 (h1 ▸ him) (fun p hp => hpcs p (List.mem_cons_of_mem _ hp))
        m (Nat.le_of_succ_le_succ hk)).trans h1

private theorem mainStage2Pcs_mem :
    ∀ p ∈ mainStage2Pcs,
      p ∈ [0x07a2#32, 0x07a4#32, 0x07a6#32, 0x07a8#32, 0x07aa#32, 0x07ac#32, 0x07ae#32] := by
  have hAll : mainStage2Pcs.all (fun p =>
      p ∈ [0x07a2#32, 0x07a4#32, 0x07a6#32, 0x07a8#32, 0x07aa#32, 0x07ac#32, 0x07ae#32]) = true :=
        by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hAll p hp)

private theorem xyzz_stage2_prefix_props_aux {inp : XyzzEcdsaInput} {bio0 b : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0)
    (hb : b = feedXyzzThroughStage1 inp bio0)
    (clks : List (BitVec 30)) :
    let s := runTrace b (clks.map fun clk => BioEvent.coreStep 0 clk)
    XyzzImemOk s.shared.imems ∧
    (∀ c : CoreId, s.coreEnabled.get c = (1#4 : BitVec 4).getLsbD c.val) ∧
    (∀ c : CoreId, c ≠ 0 → (s.cores.get c).trapped = false) ∧
    NoQuantumAccess 0 (s.cores.get 0) s.shared ∧
    KrakenKit.BioCoreGpioIrrel 0 (s.cores.get 0) s.shared ∧
    (clks.length < xyzzEcdsaStage2Count → (s.cores.get 0).trapped = false) ∧
    (xyzzEcdsaStage2Count ≤ clks.length →
      (s.cores.get 0).trapped = true ∧
      (s.cores.get 0).pc = 0x07b2#32 ∧
      (s.shared.fifos.get 2).entries = xyzzExpectedSWords inp ∧
      (s.shared.fifos.get 3).entries.length = 1) ∧
    (∀ c : CoreId, c ≠ 0 → s.cores.get c = bio0.cores.get c) := by
  intro s
  have hSpec := xyzz_throughStage1_spec hI hR
  dsimp only at hSpec
  rw [← hb] at hSpec
  obtain ⟨_, _, hR2, hEnB, hOtherB, hTrB⟩ := hSpec
  have hEn0 : b.coreEnabled.get 0 = true := by rw [hEnB 0]; decide
  have hOtherTr : ∀ c : CoreId, c ≠ 0 → (bio0.cores.get c).trapped = false := fun c hne => by
    rcases c with ⟨cn, hcn⟩
    match cn, hcn with
    | 0, _ => exact absurd rfl hne
    | 1, _ => exact hR.2.2.1 1 (by decide)
    | 2, _ => exact hR.2.2.1 2 (by decide)
    | 3, _ => exact hR.2.2.1 3 (by decide)
  by_cases hlt : clks.length < xyzzEcdsaStage2Count
  · have hlt43 : clks.length < 43 := hlt
    let full := clks ++ List.replicate (43 - clks.length) 0#30
    have hFullL : full.length = xyzzStage2TotalSteps := by
      simp [full, xyzzStage2TotalSteps]; omega
    obtain ⟨c₃, _, sh₃, _, hex, hHalt, _, hnq3, hgp3, _, _, _, _, _, _, him₃, _, _, _, _, _⟩ :=
      xyzz_core0_stage2_exec (c₂ := b.cores.get 0) (sh₂ := b.shared) (inp := inp) (cyc := 0#32)
        (clks := full) hFullL hR2
    have hTk : full.take clks.length = clks := by simp [full]
    by_cases h42 : clks.length < 42
    · have hC42 : (full.take 42).take clks.length = clks := by
        rw [List.take_take, Nat.min_eq_left (by omega), hTk]
      have hIo := hex.toCoreIoExec
      have hSafe := hIo.prefix_safe clks.length
        (by rw [List.length_take, hFullL]; unfold xyzzStage2TotalSteps; omega)
      have hImEq := xyzzStepExec_stage2_prefix_imem hex hR2.2.1 hR2.2.2.2.2.2.2.2.1
        mainStage2Pcs_mem clks.length
        (by rw [List.length_take, hFullL]; unfold xyzzStage2TotalSteps; omega)
      rw [hC42] at hSafe hImEq
      have hSRun : s = { b with
          cores := b.cores.set 0 (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs clks)).1,
          shared := (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs clks)).2 } :=
        runTrace_core0_eq_bioCoreSteps_xyzz b clks hEn0 _ _ rfl
      rw [hSRun]
      refine ⟨?_, hEnB,
        fun c hne => by dsimp only; rw [Vec4.get_set_of_ne _ hne.symm,
          hOtherB c hne]; exact hOtherTr c hne,
        by dsimp only; rw [Vec4.get_set_same]; exact hSafe.2.1,
        by dsimp only; rw [Vec4.get_set_same]; exact hSafe.2.2,
        fun _ => by dsimp only; rw [Vec4.get_set_same]; exact hSafe.1,
        fun hge => absurd hlt (Nat.not_lt.mpr hge),
        fun c hne => by dsimp only; rw [Vec4.get_set_of_ne _ hne.symm]; exact hOtherB c hne⟩
      change XyzzImemLoaded ((bioCoreSteps 0 (b.cores.get 0) b.shared
        (nonQuantumEnvs clks)).2.imems.get 0)
      rw [hImEq]; exact hR2.2.2.2.2.2.2.2.1
    · have hEq42 : clks.length = 42 := by omega
      have hTk42 : full.take 42 = clks := by rw [← hEq42]; exact hTk
      have hRun42 : bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs clks) = (c₃, sh₃) := by
        rw [← hTk42]; exact hex.toCoreIoExec.run_eq
      have hSRun : s = { b with cores := b.cores.set 0 c₃, shared := sh₃ } :=
        runTrace_core0_eq_bioCoreSteps_xyzz b clks hEn0 c₃ sh₃ hRun42
      have hTr3 : c₃.trapped = false := by
        cases ht : c₃.trapped with
        | false => rfl
        | true => rw [stepCore_trapped_idempotent 0 c₃ sh₃ _ ht] at hHalt; cases hHalt
      rw [hSRun]
      refine ⟨him₃, hEnB,
        fun c hne => by dsimp only; rw [Vec4.get_set_of_ne _ hne.symm,
          hOtherB c hne]; exact hOtherTr c hne,
        by dsimp only; rw [Vec4.get_set_same]; exact hnq3,
        by dsimp only; rw [Vec4.get_set_same]; exact hgp3,
        fun _ => by dsimp only; rw [Vec4.get_set_same]; exact hTr3,
        fun hge => absurd hlt (Nat.not_lt.mpr hge),
        fun c hne => by dsimp only; rw [Vec4.get_set_of_ne _ hne.symm]; exact hOtherB c hne⟩
  · have hge : xyzzEcdsaStage2Count ≤ clks.length := Nat.le_of_not_lt hlt
    have hge43 : 43 ≤ clks.length := hge
    let pre := clks.take xyzzEcdsaStage2Count
    let suf := clks.drop xyzzEcdsaStage2Count
    have hPreL : pre.length = xyzzStage2TotalSteps := by
      rw [List.length_take]; unfold xyzzEcdsaStage2Count xyzzStage2TotalSteps; omega
    obtain ⟨_, cEnd, sh₃, _, _, _, _, _, _, _, hSteps, _, hTr, hPc, _, him₃, _, _, _, hF2, hF3⟩ :=
      xyzz_core0_stage2_exec (c₂ := b.cores.get 0) (sh₂ := b.shared) (inp := inp) (cyc := 0#32)
        (clks := pre) hPreL hR2
    have hEqPre : runTrace b (pre.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 cEnd, shared := sh₃ } :=
      runTrace_core0_eq_bioCoreSteps_xyzz b pre hEn0 cEnd sh₃ hSteps
    have hEqAll : s = { b with cores := b.cores.set 0 cEnd, shared := sh₃ } := by
      have hSp : clks = pre ++ suf := (List.take_append_drop xyzzEcdsaStage2Count clks).symm
      dsimp only [s]; rw [hSp, List.map_append]
      unfold runTrace; rw [List.foldl_append]
      change runTrace (runTrace b (pre.map fun clk => BioEvent.coreStep 0 clk))
        (suf.map fun clk => BioEvent.coreStep 0 clk) = _
      rw [hEqPre]
      exact runTrace_core0_trapped_eq_xyzz _ suf (by rw [Vec4.get_set_same]; exact hTr)
    rw [hEqAll]
    have hNoQTr : NoQuantumAccess 0 cEnd sh₃ := by
      unfold NoQuantumAccess isWaitingQuantum
      rw [stepCore_trapped_idempotent 0 cEnd sh₃ {} hTr]
    have hGpioTr : KrakenKit.BioCoreGpioIrrel 0 cEnd sh₃ := fun env g => by
      dsimp only
      rw [stepCore_trapped_idempotent 0 cEnd sh₃ env hTr,
        stepCore_trapped_idempotent 0 cEnd { sh₃ with gpio := g } env hTr]
    refine ⟨him₃, hEnB,
      fun c hne => by dsimp only; rw [Vec4.get_set_of_ne _ hne.symm,
        hOtherB c hne]; exact hOtherTr c hne,
      by dsimp only; rw [Vec4.get_set_same]; exact hNoQTr,
      by dsimp only; rw [Vec4.get_set_same]; exact hGpioTr,
      fun h => absurd h (Nat.not_lt.mpr hge),
      fun _ => ⟨by rw [Vec4.get_set_same]; exact hTr, by rw [Vec4.get_set_same]; exact hPc,
        hF2, by rw [hF3]; rfl⟩,
      fun c hne => by dsimp only; rw [Vec4.get_set_of_ne _ hne.symm]; exact hOtherB c hne⟩

private theorem xyzz_stage2_prefix_props {inp : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0)
    (clks : List (BitVec 30)) :
    let b := feedXyzzThroughStage1 inp bio0
    let s := runTrace b (clks.map fun clk => BioEvent.coreStep 0 clk)
    XyzzImemOk s.shared.imems ∧
    (∀ c : CoreId, s.coreEnabled.get c = (1#4 : BitVec 4).getLsbD c.val) ∧
    (∀ c : CoreId, c ≠ 0 → (s.cores.get c).trapped = false) ∧
    NoQuantumAccess 0 (s.cores.get 0) s.shared ∧
    KrakenKit.BioCoreGpioIrrel 0 (s.cores.get 0) s.shared ∧
    (clks.length < xyzzEcdsaStage2Count → (s.cores.get 0).trapped = false) ∧
    (xyzzEcdsaStage2Count ≤ clks.length →
      (s.cores.get 0).trapped = true ∧
      (s.cores.get 0).pc = 0x07b2#32 ∧
      (s.shared.fifos.get 2).entries = xyzzExpectedSWords inp ∧
      (s.shared.fifos.get 3).entries.length = 1) ∧
    (∀ c : CoreId, c ≠ 0 → s.cores.get c = bio0.cores.get c) :=
  xyzz_stage2_prefix_props_aux hI hR rfl clks

private theorem xyzz_stage2_step_env_viewEq {inp : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0)
    (clks : List (BitVec 30)) {s : BioSystem}
    (hV : BioCryptoViewEq s
      (runTrace (feedXyzzThroughStage1 inp bio0) (clks.map fun c => BioEvent.coreStep 0 c)))
    (ev : BioEvent) (hEv : IsCryptoEnvBioEvent ev) :
    BioCryptoViewEq (stepSystem s ev).1
      (runTrace (feedXyzzThroughStage1 inp bio0)
        ((match ev with | .coreStep c clk => if c = 0 then clks ++ [clk] else clks | _ => clks).map
          fun c => BioEvent.coreStep 0 c)) := by
  obtain ⟨b, hb⟩ : ∃ b, b = feedXyzzThroughStage1 inp bio0 := ⟨_, rfl⟩
  rw [← hb] at hV ⊢
  have hP := xyzz_stage2_prefix_props_aux hI hR hb clks
  cases ev with
  | host _ => cases hEv
  | dmaReqSet _ => cases hEv
  | pinChange pins =>
    exact (stepSystem_pinChange_viewEq s pins).symm.trans hV
  | quantumTick mask qclks =>
    have hnq : ∀ c : CoreId, s.coreEnabled.get c = true →
        NoQuantumAccess c (s.cores.get c) s.shared := by
      intro c hen
      have h0 : c = 0 := by
        rw [hV.2.1, hP.2.1 c] at hen
        rcases c with ⟨cn, hcn⟩
        match cn, hcn with
        | 0, _ => rfl
        | 1, _ | 2, _ | 3, _ => dsimp only at hen; exact absurd hen (by decide)
      subst h0
      have hnq0 := hP.2.2.2.1
      unfold NoQuantumAccess isWaitingQuantum at hnq0 ⊢
      rw [hV.1, hV.symm.shared_eq_with_gpio, hP.2.2.2.2.1 {} s.shared.gpio]
      exact hnq0
    exact (stepSystem_quantumTick_viewEq s mask qclks hnq).symm.trans hV
  | coreStep cid clk =>
    by_cases h0 : cid = 0
    · subst h0
      simp only [↓reduceIte]
      have hStepV := KrakenKit.stepSystem_coreStep_viewEq_of_gpioIrrel 0 clk hV.symm
        (fun _ => hP.2.2.2.2.1)
      have hApp : runTrace b ((clks ++ [clk]).map fun c => BioEvent.coreStep 0 c) =
          (stepSystem (runTrace b (clks.map fun c => BioEvent.coreStep 0 c))
            (.coreStep 0 clk)).1 := by
        simp [runTrace, List.map_append]
      exact hApp ▸ hStepV.symm
    · simp only [h0, ↓reduceIte]
      have hDis : s.coreEnabled.get cid = false := by
        rw [hV.2.1, hP.2.1 cid]
        rcases cid with ⟨cn, hcn⟩
        match cn, hcn with
        | 0, _ => exact absurd rfl h0
        | 1, _ | 2, _ | 3, _ => dsimp only; decide
      simp only [stepSystem, hDis, Bool.not_false, ↓reduceIte]
      exact hV

/-! ## 4. Exported Zero-Kraken-TCB Top-Level Verification Headlines -/

public section

/-- **Headline 1 (`p256_xyzz_ecdsa_1bio_bioCore_exec`, ZERO Kraken TCB):**
Pure 3-stage `BioIsa.bioCoreSteps` functional correctness for `p256_1core_xyzz_ecdsa` on Core 0
respecting hardware 9-word FIFO depth (`bioFifoDepth = 9`):
- Stage 0 (`53` steps): drains `k` (8w) from `FIFO0`, preserves `d` on `FIFO1`, stashes `k` on
`FIFO3`.
- Host pushes `z` (8w) into `FIFO0` (depth `8 < 9`).
- Stage 1 (`xyzzEcdsaStage1Count` steps): executes signed `2×4` comb + 2× 600-step SafeGCD +
  2× `fe_mac_mod_n`, emitting canonical `r = (k · G).x % n256` (`xyzzExpectedRWords inp`) on
  `FIFO2`.
- Host drains `r` (8w) from `FIFO2` (depth `0 < 9`).
- Stage 2 (`43` steps): emits canonical `s = (k⁻¹ · (z + r · d)) % n256`
  (`xyzzExpectedSWords inp`) on `FIFO2`, emits exact 30-bit hardware cycle delta on `FIFO3`,
  restores `sp = 0x1000#32`, preserves `XyzzImemOk` and `XyzzNonFifoFrame`, and halts cleanly
  in `trapped = true` at `pc = 0x07b2#32`. -/
theorem p256_xyzz_ecdsa_1bio_bioCore_exec
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (inp : XyzzEcdsaInput) (clks0 clks1 clks2 : List (BitVec 30))
    (hValid : XyzzEcdsaValidInput inp)
    (hL0 : clks0.length = xyzzEcdsaStage0Count)
    (hL1 : clks1.length = xyzzEcdsaStage1Count)
    (hL2 : clks2.length = xyzzEcdsaStage2Count)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (hIm : XyzzImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = inp.1) (hF1 : (sh₀.fifos.get 1).entries = inp.2.2)
    (hF2 : (sh₀.fifos.get 2).entries = []) (hF3 : (sh₀.fifos.get 3).entries = []) :
    let (c₁, sh₁) := bioCoreSteps 0 c₀ sh₀ (clks0.map fun clk =>
      { quantum := false, clkCount := clk })
    let sh₁' := pushWordsToShared sh₁ 0 inp.2.1
    let (c₂, sh₂) := bioCoreSteps 0 c₁ sh₁' (clks1.map fun clk =>
      { quantum := false, clkCount := clk })
    let sh₂' := clearFifoOnShared sh₂ 2
    let (c₃, sh₃) := bioCoreSteps 0 c₂ sh₂' (clks2.map fun clk =>
      { quantum := false, clkCount := clk })
    (sh₁.fifos.get 0).entries = [] ∧
    (sh₂.fifos.get 2).entries = xyzzExpectedRWords inp ∧
    c₃.trapped = true ∧ c₃.pc = 0x07b2#32 ∧ c₃.regs.X2 = 0x1000#32 ∧
    XyzzImemOk sh₃.imems ∧ XyzzNonFifoFrame sh₀ sh₃ ∧
    (sh₃.fifos.get 0).entries = [] ∧ (sh₃.fifos.get 1).entries = [] ∧
    (sh₃.fifos.get 2).entries = xyzzExpectedSWords inp ∧
    (sh₃.fifos.get 3).entries.length = 1 ∧
    xyzzWordsVal (sh₂.fifos.get 2).entries = xyzzExpectedRNat (xyzzWordsVal inp.1) ∧
    xyzzWordsVal (sh₃.fifos.get 2).entries =
      xyzzExpectedSNat (xyzzWordsVal inp.1) (xyzzWordsVal inp.2.1) (xyzzWordsVal inp.2.2) := by
  obtain ⟨c₁, sh₁, _, hex₀, hnt₁, hnp₁, hpc₁, hx2₁, him₁, hfr₀, hf0₁, hf1₁, hf2₁, hf3₁, hkM₁⟩ :=
    xyzz_core0_stage0_exec hValid hL0 hnt hnp hpc hIm hF0 hF1 hF2 hF3
  have hRun0 : bioCoreSteps 0 c₀ sh₀ (clks0.map fun clk => { quantum := false, clkCount := clk }) =
      (c₁, sh₁) := hex₀.toCoreIoExec.run_eq
  let sh₁' := pushWordsToShared sh₁ 0 inp.2.1
  have hR1 : XyzzStage1ArchReady inp c₁ sh₁' :=
    ⟨hnt₁, hnp₁, hpc₁, hx2₁, him₁, by simp [sh₁', pushWordsToShared, Vec4.get_set_same, hf0₁],
     by simp [sh₁', pushWordsToShared, Vec4.get_set_of_ne, hf1₁],
     by simp [sh₁', pushWordsToShared, Vec4.get_set_of_ne, hf2₁],
     by simp [sh₁', pushWordsToShared, Vec4.get_set_of_ne, hf3₁], hkM₁⟩
  obtain ⟨c₂, sh₂, _, hex₁, hnt₂, hnp₂, hpc₂, hx2₂, hx10₂, hx11₂, hx13₂, him₂, hfr₁,
    hf0₂, hf1₂, hf2₂, hf3₂, hsM₂⟩ :=
    xyzz_core0_stage1_exec hValid (hL1.trans xyzzStage1Count_eq) hR1
  have hRun1 : bioCoreSteps 0 c₁ sh₁' (clks1.map fun clk => { quantum := false, clkCount := clk }) =
      (c₂, sh₂) := hex₁.toCoreIoExec.run_eq
  let sh₂' := clearFifoOnShared sh₂ 2
  have hR2 : XyzzStage2ArchReady inp c₂.regs.X13 c₂ sh₂' :=
    ⟨hnt₂, hnp₂, hpc₂, hx2₂, hx10₂, hx11₂, rfl, him₂,
     by simp [sh₂', clearFifoOnShared, Vec4.get_set_of_ne, hf0₂],
     by simp [sh₂', clearFifoOnShared, Vec4.get_set_of_ne, hf1₂],
     by simp [sh₂', clearFifoOnShared, Vec4.get_set_same],
     by simp [sh₂', clearFifoOnShared, Vec4.get_set_of_ne, hf3₂], hsM₂⟩
  obtain ⟨_, c₃, sh₃, _, _, _, _, _, _, _, hRun2, _, hTr₃, hPc₃, hx2₃, him₃, hfr₂,
    hf0₃, hf1₃, hf2₃, hf3₃⟩ :=
    xyzz_core0_stage2_exec (c₂ := c₂) (sh₂ := sh₂') (inp := inp) (cyc := c₂.regs.X13)
      (clks := clks2) hL2 hR2
  have hRun2' : bioCoreSteps 0 c₂ sh₂' (clks2.map fun clk =>
    { quantum := false, clkCount := clk }) =
      (c₃, sh₃) := hRun2
  dsimp only; rw [hRun0]; dsimp only; rw [hRun1]; dsimp only; rw [hRun2']
  refine ⟨hf0₁, hf2₂, hTr₃, hPc₃, hx2₃, him₃, hfr₀.trans (hfr₁.trans hfr₂),
    hf0₃, hf1₃, hf2₃, by rw [hf3₃]; rfl, ?_, ?_⟩
  · have hLtR : xyzzExpectedRNat (xyzzWordsVal inp.1) < 2 ^ (32 * 8) := by
      unfold xyzzExpectedRNat
      exact Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
    rw [hf2₂, xyzzExpectedRWords, xyzzWordsVal_natToWords32 8 _ hLtR]
  · have hLtS : xyzzExpectedSNat (xyzzWordsVal inp.1) (xyzzWordsVal inp.2.1)
        (xyzzWordsVal inp.2.2) < 2 ^ (32 * 8) := by
      unfold xyzzExpectedSNat
      exact Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
    rw [hf2₃, xyzzExpectedSWords, xyzzWordsVal_natToWords32 8 _ hLtS]

/-- **Headline 2 (`p256_xyzz_ecdsa_1bio_bioSystemSteps`, ZERO Kraken TCB):**
Complete end-to-end chunked `BioSystemSteps` execution from any clean `CryptoBioReadyState`
respecting hardware 9-deep FIFOs (`bioFifoDepth = 9`), emitting exact `(r, s)` and cycle count
and halting cleanly at `0x07b2#32`. -/
theorem p256_xyzz_ecdsa_1bio_bioSystemSteps {inp : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0) :
    ∃ (evs : List BioEvent) (bioMid bioDone : BioSystem),
      BioSystemSteps evs bio0 bioDone ∧
      (bioMid.shared.fifos.get 2).entries = xyzzExpectedRWords inp ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.cores.get 0).pc = 0x07b2#32 ∧
      XyzzImemOk bioDone.shared.imems ∧
      (bioDone.shared.fifos.get 2).entries = xyzzExpectedSWords inp ∧
      (bioDone.shared.fifos.get 3).entries.length = 1 := by
  let b0 := feedXyzzStage0Inputs inp bio0
  let eK := inp.1.map fun w => BioEvent.host (.pushFifo 0 w)
  let eD := inp.2.2.map fun w => BioEvent.host (.pushFifo 1 w)
  let b1 := runTrace b0 (List.replicate xyzzEcdsaStage0Count (.coreStep 0 0#30))
  let eZ := inp.2.1.map fun w => BioEvent.host (.pushFifo 0 w)
  let b2 := feedXyzzStage1Z inp b1
  obtain ⟨b3, hb3⟩ :
      ∃ b, b = runTrace b2 (List.replicate xyzzEcdsaStage1Count (.coreStep 0 0#30)) := ⟨_, rfl⟩
  let ePopR := List.replicate 8 (BioEvent.host (.popFifo 2))
  obtain ⟨b4, hb4⟩ : ∃ b, b = (hostPopFifoWords b3 2 8).2 := ⟨_, rfl⟩
  have hb4Feed : b4 = feedXyzzThroughStage1 inp bio0 := by
    rw [hb4, hb3]; rfl
  obtain ⟨clks2, hclks2⟩ : ∃ cs : List (BitVec 30), cs.length = xyzzEcdsaStage2Count :=
    ⟨List.replicate xyzzEcdsaStage2Count 0#30, List.length_replicate⟩
  let eS2 := clks2.map fun c => BioEvent.coreStep 0 c
  let bDone := runTrace b4 eS2
  have hS_0 : BioSystemSteps (eK ++ eD) bio0 b0 :=
    bioSystemSteps_append (bioSystemSteps_hostPushWords bio0 0 inp.1)
      (bioSystemSteps_hostPushWords _ 1 inp.2.2)
  have hS_1 : BioSystemSteps (List.replicate xyzzEcdsaStage0Count (.coreStep 0 0#30)) b0 b1 :=
    bioSystemSteps_of_runTrace b0 _
  have hS_2 : BioSystemSteps eZ b1 b2 := bioSystemSteps_hostPushWords b1 0 inp.2.1
  have hS_3 : BioSystemSteps (List.replicate xyzzEcdsaStage1Count (.coreStep 0 0#30)) b2 b3 := by
    rw [hb3]; exact bioSystemSteps_of_runTrace b2 _
  have hS_4 : BioSystemSteps ePopR b3 b4 := by
    rw [hb4]; exact bioSystemSteps_hostPopWords b3 2 8
  have hS_5 : BioSystemSteps eS2 b4 bDone := bioSystemSteps_of_runTrace b4 eS2
  have hMid := xyzz_throughStage1_spec hI hR
  have hB3F2 : (b3.shared.fifos.get 2).entries = xyzzExpectedRWords inp := by
    rw [hb3]
    dsimp only [b0, b1, b2]
    exact hMid.1
  have hP := xyzz_stage2_prefix_props_aux hI hR hb4Feed clks2
  have hDoneProps := hP.2.2.2.2.2.2.1 (Nat.le_of_eq hclks2.symm)
  exact ⟨eK ++ eD ++ List.replicate xyzzEcdsaStage0Count (.coreStep 0 0#30) ++ eZ ++
      List.replicate xyzzEcdsaStage1Count (.coreStep 0 0#30) ++ ePopR ++ eS2, b3, bDone,
    bioSystemSteps_append (bioSystemSteps_append (bioSystemSteps_append (bioSystemSteps_append
      (bioSystemSteps_append hS_0 hS_1) hS_2) hS_3) hS_4) hS_5,
    hB3F2, hDoneProps.1, hDoneProps.2.1, hP.1, hDoneProps.2.2.1, hDoneProps.2.2.2⟩

/-- **Headline 3 (`p256_xyzz_ecdsa_1bio_bioContract`, ZERO Kraken TCB):**
Complete `VexPerspective.BioCryptoOpContract` over `BioSystem` for `p256_1core_xyzz_ecdsa`
on Core 0 (mask `1#4`), proving arbitrary non-host interleaving safety, IMEM preservation,
zero pre-done traps, monotone completion, constructive reachability, and timing-only CT. -/
noncomputable def p256_xyzz_ecdsa_1bio_bioContract :
    BioCryptoOpContract XyzzEcdsaInput 1#4 XyzzImemOk XyzzEcdsaValidInput
      feedXyzzThroughStage1 xyzzExpectedSWords where
  Inv inp bio :=
    XyzzEcdsaValidInput inp ∧
    ∃ (bio0 : BioSystem) (clks : List (BitVec 30)),
      CryptoBioReadyState 1#4 XyzzImemOk bio0 ∧
      BioCryptoViewEq bio
        (runTrace (feedXyzzThroughStage1 inp bio0) (clks.map fun c => BioEvent.coreStep 0 c))
  Done bio := (bio.cores.get 0).trapped = true
  init_ok inp bio0 hI hR := ⟨hI, bio0, [], hR, BioCryptoViewEq.refl _⟩
  step_preserves inp bio ev hInv hEv := by
    rcases hInv with ⟨hI, bio0, clks, hR, hv⟩
    exact ⟨hI, bio0, _, hR, xyzz_stage2_step_env_viewEq hI hR clks hv ev hEv⟩
  imem_preserved inp bio hInv := by
    rcases hInv with ⟨hI, bio0, clks, hR, hv⟩
    have hP := xyzz_stage2_prefix_props hI hR clks
    exact hv.2.2.1 ▸ hP.1
  no_pre_done_traps inp bio hInv hNotDone c := by
    rcases hInv with ⟨hI, bio0, clks, hR, hv⟩
    have hP := xyzz_stage2_prefix_props hI hR clks
    by_cases h0 : c = 0
    · subst h0
      cases ht : (bio.cores.get 0).trapped
      · rfl
      · exact absurd ht hNotDone
    · rw [hv.1]; exact hP.2.2.1 c h0
  done_mono inp bio ev hInv hDone hEv := by
    rcases hInv with ⟨hI, bio0, clks, hR, hv⟩
    have hP := xyzz_stage2_prefix_props hI hR clks
    cases ev with
    | host _ => cases hEv
    | dmaReqSet _ => cases hEv
    | pinChange _ => exact hDone
    | quantumTick cid _ =>
      have hV' := xyzz_stage2_step_env_viewEq hI hR clks hv (.quantumTick cid _) hEv
      have hTrR : ((runTrace (feedXyzzThroughStage1 inp bio0)
          (clks.map fun c => BioEvent.coreStep 0 c)).cores.get 0).trapped = true := by
        rw [← hv.1]; exact hDone
      rw [hV'.1]; exact hTrR
    | coreStep cid clk =>
      by_cases h0 : cid = 0
      · subst h0; rw [stepSystem_core0_trapped_eq_xyzz bio clk hDone]; exact hDone
      · have hDis : bio.coreEnabled.get cid = false := by
          rw [hv.2.1, hP.2.1 cid]
          rcases cid with ⟨cn, hcn⟩
          match cn, hcn with
          | 0, _ => exact absurd rfl h0
          | 1, _ | 2, _ | 3, _ => dsimp only; decide
        simp only [stepSystem, hDis, Bool.not_false, ↓reduceIte]; exact hDone
  done_exact_output inp bio hInv hDone := by
    rcases hInv with ⟨hI, bio0, clks, hR, hv⟩
    have hP := xyzz_stage2_prefix_props hI hR clks
    have hge : xyzzEcdsaStage2Count ≤ clks.length := by
      by_cases hlt : clks.length < xyzzEcdsaStage2Count
      · have hF := hP.2.2.2.2.2.1 hlt
        rw [← hv.1] at hF; rw [hDone] at hF; cases hF
      · omega
    obtain ⟨_, _, hF2, hF3⟩ := hP.2.2.2.2.2.2.1 hge
    exact ⟨hv.2.2.2.1 ▸ hF2, xyzzExpectedSWords_length inp, hv.2.2.2.1 ▸ hF3⟩
  reaches_done inp bio0 hI hR := by
    obtain ⟨b, hb⟩ : ∃ b, b = feedXyzzThroughStage1 inp bio0 := ⟨_, rfl⟩
    rw [← hb]
    obtain ⟨clks, hclks⟩ : ∃ cs : List (BitVec 30), cs.length = xyzzEcdsaStage2Count :=
      ⟨List.replicate xyzzEcdsaStage2Count 0#30, List.length_replicate⟩
    let evs := clks.map fun c => BioEvent.coreStep 0 c
    have hP := xyzz_stage2_prefix_props_aux hI hR hb clks
    obtain ⟨hTr, _, hF2, hF3⟩ := hP.2.2.2.2.2.2.1 (Nat.le_of_eq hclks.symm)
    exact ⟨evs, runTrace b evs,
      fun ev hev => by simp only [evs, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; trivial,
      bioSystemSteps_of_runTrace b evs, hTr, hF2, hF3⟩
  timing_ct inp₁ inp₂ bio0 hI₁ hI₂ hR := by
    obtain ⟨b₁, hb₁⟩ : ∃ b, b = feedXyzzThroughStage1 inp₁ bio0 := ⟨_, rfl⟩
    obtain ⟨b₂, hb₂⟩ : ∃ b, b = feedXyzzThroughStage1 inp₂ bio0 := ⟨_, rfl⟩
    rw [← hb₁, ← hb₂]
    obtain ⟨clks, hclks⟩ : ∃ cs : List (BitVec 30), cs.length = xyzzEcdsaStage2Count :=
      ⟨List.replicate xyzzEcdsaStage2Count 0#30, List.length_replicate⟩
    let evs := clks.map fun c => BioEvent.coreStep 0 c
    have hP₁ := xyzz_stage2_prefix_props_aux hI₁ hR hb₁ clks
    have hP₂ := xyzz_stage2_prefix_props_aux hI₂ hR hb₂ clks
    obtain ⟨hTr₁, _, _, _⟩ := hP₁.2.2.2.2.2.2.1 (Nat.le_of_eq hclks.symm)
    obtain ⟨hTr₂, _, _, _⟩ := hP₂.2.2.2.2.2.2.1 (Nat.le_of_eq hclks.symm)
    refine ⟨evs, evs, runTrace b₁ evs, runTrace b₂ evs,
      fun ev hev => by simp only [evs, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; trivial,
      fun ev hev => by simp only [evs, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; trivial,
      bioSystemSteps_of_runTrace b₁ evs, bioSystemSteps_of_runTrace b₂ evs,
      hTr₁, hTr₂, rfl, fun cid => ?_⟩
    have hGo : ∀ (cs : List (BitVec 30)) (pre : List (BitVec 30)),
        corePcTrace cid (runTrace b₁ (pre.map fun c => BioEvent.coreStep 0 c))
          (cs.map fun c => BioEvent.coreStep 0 c) =
        corePcTrace cid (runTrace b₂ (pre.map fun c => BioEvent.coreStep 0 c))
          (cs.map fun c => BioEvent.coreStep 0 c) := by
      have hPcAt : ∀ pre : List (BitVec 30),
          ((runTrace b₁ (pre.map fun c => BioEvent.coreStep 0 c)).cores.get cid).pc =
          ((runTrace b₂ (pre.map fun c => BioEvent.coreStep 0 c)).cores.get cid).pc := by
        intro pre
        by_cases h0 : cid = 0
        · subst h0
          by_cases hlt : pre.length < xyzzEcdsaStage2Count
          · have hlt43 : pre.length < 43 := hlt
            let full := pre ++ List.replicate (43 - pre.length) 0#30
            have hFullL : full.length = xyzzStage2TotalSteps := by
              simp [full, xyzzStage2TotalSteps]; omega
            have hSp₁ := xyzz_throughStage1_spec hI₁ hR
            have hSp₂ := xyzz_throughStage1_spec hI₂ hR
            dsimp only at hSp₁ hSp₂
            rw [← hb₁] at hSp₁; rw [← hb₂] at hSp₂
            obtain ⟨_, _, hR2₁, hEn₁, _, _⟩ := hSp₁
            obtain ⟨_, _, hR2₂, hEn₂, _, _⟩ := hSp₂
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObs₁, _, _, _, _, _, _, _, _, _⟩ :=
              xyzz_core0_stage2_exec (clks := full) hFullL hR2₁
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObs₂, _, _, _, _, _, _, _, _, _⟩ :=
              xyzz_core0_stage2_exec (clks := full) hFullL hR2₂
            have hObsEq := hObs₁.trans hObs₂.symm
            have hGet := congrArg (fun l => l[pre.length]?) hObsEq
            have hAt : ∀ (c : BioCoreState) (sh : BioSharedState) (es : List BioCoreEnv) (k : Nat),
                k < es.length →
                (bioCoreObsTrace 0 c sh es)[k]?.map BioObsStep.pc =
                  some (bioCoreSteps 0 c sh (es.take k)).1.pc := by
              intro c sh es k; induction es generalizing c sh k with
              | nil => intro hk; cases hk
              | cons e rest ih =>
                intro hk; cases k with
                | zero => simp [bioCoreObsTrace, bioCoreSteps]
                | succ m =>
                  simp only [bioCoreObsTrace, List.getElem?_cons_succ, List.take_succ_cons,
                    bioCoreSteps]
                  exact ih _ _ m (Nat.lt_of_succ_lt_succ hk)
            have h1 := hAt (b₁.cores.get 0) b₁.shared (nonQuantumEnvs full) pre.length
              (by rw [nonQuantumEnvs, List.length_map, hFullL]; unfold xyzzStage2TotalSteps; omega)
            have h2 := hAt (b₂.cores.get 0) b₂.shared (nonQuantumEnvs full) pre.length
              (by rw [nonQuantumEnvs, List.length_map, hFullL]; unfold xyzzStage2TotalSteps; omega)
            have hTk : (nonQuantumEnvs full).take pre.length = nonQuantumEnvs pre := by
              simp [nonQuantumEnvs, full]
            rw [hTk] at h1 h2
            have hGetPc := congrArg (Option.map XyzzObsStepClass.pc) hGet
            simp only [List.getElem?_map, Option.map_map] at hGetPc
            change (bioCoreObsTrace 0 _ _ (nonQuantumEnvs full))[pre.length]?.map BioObsStep.pc =
              (bioCoreObsTrace 0 _ _ (nonQuantumEnvs full))[pre.length]?.map BioObsStep.pc at hGetPc
            rw [h1, h2] at hGetPc
            have hPcEq := Option.some.inj hGetPc
            rw [runTrace_core0_eq_bioCoreSteps_xyzz b₁ pre (by rw [hEn₁ 0]; decide) _ _ rfl,
                runTrace_core0_eq_bioCoreSteps_xyzz b₂ pre (by rw [hEn₂ 0]; decide) _ _ rfl]
            simpa [Vec4.get_set_same] using hPcEq
          · have hge : xyzzEcdsaStage2Count ≤ pre.length := Nat.le_of_not_lt hlt
            have h1 := (xyzz_stage2_prefix_props_aux hI₁ hR hb₁ pre).2.2.2.2.2.2.1 hge
            have h2 := (xyzz_stage2_prefix_props_aux hI₂ hR hb₂ pre).2.2.2.2.2.2.1 hge
            rw [h1.2.1, h2.2.1]
        · have h1 := (xyzz_stage2_prefix_props_aux hI₁ hR hb₁ pre).2.2.2.2.2.2.2 cid h0
          have h2 := (xyzz_stage2_prefix_props_aux hI₂ hR hb₂ pre).2.2.2.2.2.2.2 cid h0
          rw [h1, h2]
      intro cs
      induction cs with
      | nil => intro pre; simp [corePcTrace, hPcAt pre]
      | cons clk rest ih =>
        intro pre
        simp only [List.map_cons, corePcTrace]
        refine congr (congrArg List.cons (hPcAt pre)) ?_
        have hStep : ∀ b : BioSystem,
            (stepSystem (runTrace b (pre.map fun c => BioEvent.coreStep 0 c))
              (.coreStep 0 clk)).1 =
            runTrace b ((pre ++ [clk]).map fun c => BioEvent.coreStep 0 c) := by
          intro b; simp [runTrace, List.map_append]
        rw [hStep b₁, hStep b₂]
        exact ih (pre ++ [clk])
    exact hGo clks []

/-- **Headline 4 (`p256_xyzz_ecdsa_1bio_safely`, ZERO Kraken TCB):**
`Safely cryptoEnvStepTrans` arbitrary-interleaving partial-correctness theorem for
`p256_1core_xyzz_ecdsa` on `BioSystem`. -/
theorem p256_xyzz_ecdsa_1bio_safely {inp : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => (bio.cores.get 0).trapped = true ∧
        (bio.shared.fifos.get 2).entries = xyzzExpectedSWords inp ∧
        (bio.shared.fifos.get 3).entries.length = 1)
      (feedXyzzThroughStage1 inp bio0) :=
  bioCryptoOpContract_safely p256_xyzz_ecdsa_1bio_bioContract hI hR

private noncomputable def xyzzEvClks : BioEvent → List (BitVec 30)
  | .coreStep ⟨0, _⟩ clk => [clk]
  | _ => []

private noncomputable def xyzzClksPrefix (evs : Nat → BioEvent) : Nat → List (BitVec 30)
  | 0 => []
  | i + 1 => xyzzClksPrefix evs i ++ xyzzEvClks (evs i)

private theorem xyzzClksPrefix_length (evs : Nat → BioEvent) (i : Nat) :
    (xyzzClksPrefix evs i).length = core0StepsTaken evs i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [xyzzClksPrefix, core0StepsTaken, xyzzEvClks, List.length_append, ih]
    cases evs k with
    | coreStep cid clk =>
      rcases cid with ⟨n, hn⟩
      cases n with
      | zero => rfl
      | succ _ => simp
    | _ => simp

/-- **Headline 5 (`p256_xyzz_ecdsa_1bio_fair_terminates`, ZERO Kraken TCB):**
Real countdown-rank (`43 - core0StepsTaken evs i`) `LiveRank` fair termination for
`p256_1core_xyzz_ecdsa` on `BioSystem` under arbitrary `IsCryptoEnvBioEvent` interleaving,
driven solely by per-core scheduler fairness `CoreFair evs 0`. -/
theorem p256_xyzz_ecdsa_1bio_fair_terminates {inp : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI : XyzzEcdsaValidInput inp) (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedXyzzThroughStage1 inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs 0) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        ((tr i).shared.fifos.get 2).entries = xyzzExpectedSWords inp ∧
        ((tr i).shared.fifos.get 3).entries.length = 1) := by
  have hView : ∀ i, BioCryptoViewEq (tr i)
      (runTrace (feedXyzzThroughStage1 inp bio0)
        ((xyzzClksPrefix evs i).map fun clk => BioEvent.coreStep 0 clk)) := by
    intro i
    induction i with
    | zero => rw [h0]; exact BioCryptoViewEq.refl _
    | succ k ih =>
      rw [hStep k]; dsimp only [xyzzClksPrefix]
      have hSt := xyzz_stage2_step_env_viewEq hI hR (xyzzClksPrefix evs k) ih (evs k) (hEv k)
      have hEqEv :
          (match evs k with
            | .coreStep c clk => if c = 0 then xyzzClksPrefix evs k ++
                [clk] else xyzzClksPrefix evs k
            | _ => xyzzClksPrefix evs k) =
          xyzzClksPrefix evs k ++ xyzzEvClks (evs k) := by
        cases evs k with
        | coreStep cid clk =>
          rcases cid with ⟨n, hn⟩
          cases n with
          | zero =>
            have h0 : (⟨0, hn⟩ : CoreId) = 0 := rfl
            simp only [h0, ↓reduceIte, xyzzEvClks]
            rfl
          | succ _ => simp [xyzzEvClks, Fin.ext_iff]
        | _ => simp [xyzzEvClks]
      rwa [hEqEv] at hSt
  refine Kraken.leadsTo_rank (fun i => xyzzEcdsaStage2Count - core0StepsTaken evs i) fun n => ?_
  cases n with
  | zero =>
    intro i ⟨_, hr⟩
    have hge : xyzzEcdsaStage2Count ≤ (xyzzClksPrefix evs i).length := by
      rw [xyzzClksPrefix_length]; omega
    have hP := (xyzz_stage2_prefix_props hI hR (xyzzClksPrefix evs i)).2.2.2.2.2.2.1 hge
    have hv := hView i
    exact ⟨i, Nat.le_refl i, Or.inl ⟨hv.1 ▸ hP.1, hv.2.2.2.1 ▸ hP.2.2.1, hv.2.2.2.1 ▸ hP.2.2.2⟩⟩
  | succ k =>
    intro i ⟨_, hr⟩
    obtain ⟨j, hij, clk, hEvJ⟩ := hFair i
    have hMono := core0StepsTaken_mono evs hij
    have hStepJ : core0StepsTaken evs (j + 1) = core0StepsTaken evs j + 1 := by
      rw [core0StepsTaken, hEvJ]; rfl
    exact ⟨j + 1, by omega, Or.inr ⟨trivial, by omega⟩⟩

/-- **Headline 6a (`p256_xyzz_ecdsa_1bio_obs_ct_core`, ZERO Kraken TCB):**
Secret-independent classified observation trace across all 3 stages of `p256_1core_xyzz_ecdsa`
on Core 0: for ANY two valid secret inputs `(k₁, z₁, d₁)` and `(k₂, z₂, d₂)`, ANY valid initial
states, and ANY non-quantum clock schedules of exact stage lengths, Core 0 emits the IDENTICAL
`XyzzObsStepClass` trace (exact `(pc, memAccess, status)` everywhere outside Core 0's private
4 KiB SRAM comb table `[0x0adc, 0x0edc)` and `.privCombTblRead` inside `[0x0adc, 0x0edc)`). -/
theorem p256_xyzz_ecdsa_1bio_obs_ct_core
    {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {inp₁ inp₂ : XyzzEcdsaInput}
    {clks0₁ clks0₂ clks1₁ clks1₂ clks2₁ clks2₂ : List (BitVec 30)}
    (hV₁ : XyzzEcdsaValidInput inp₁) (hV₂ : XyzzEcdsaValidInput inp₂)
    (hL0₁ : clks0₁.length = xyzzEcdsaStage0Count) (hL0₂ : clks0₂.length = xyzzEcdsaStage0Count)
    (hL1₁ : clks1₁.length = xyzzEcdsaStage1Count) (hL1₂ : clks1₂.length = xyzzEcdsaStage1Count)
    (hL2₁ : clks2₁.length = xyzzEcdsaStage2Count) (hL2₂ : clks2₂.length = xyzzEcdsaStage2Count)
    (hnt₁ : c₁.trapped = false) (hnp₁ : c₁.pendingWb = none) (hpc₁ : c₁.pc = 0#32)
    (hIm₁ : XyzzImemOk sh₁.imems)
    (hF0₁ : (sh₁.fifos.get 0).entries = inp₁.1) (hF1₁ : (sh₁.fifos.get 1).entries = inp₁.2.2)
    (hF2₁ : (sh₁.fifos.get 2).entries = []) (hF3₁ : (sh₁.fifos.get 3).entries = [])
    (hnt₂ : c₂.trapped = false) (hnp₂ : c₂.pendingWb = none) (hpc₂ : c₂.pc = 0#32)
    (hIm₂ : XyzzImemOk sh₂.imems)
    (hF0₂ : (sh₂.fifos.get 0).entries = inp₂.1) (hF1₂ : (sh₂.fifos.get 1).entries = inp₂.2.2)
    (hF2₂ : (sh₂.fifos.get 2).entries = []) (hF3₂ : (sh₂.fifos.get 3).entries = []) :
    let (c₁a, sh₁a) := bioCoreSteps 0 c₁ sh₁ (clks0₁.map fun clk =>
      { quantum := false, clkCount := clk })
    let sh₁a' := pushWordsToShared sh₁a 0 inp₁.2.1
    let (c₁b, sh₁b) := bioCoreSteps 0 c₁a sh₁a' (clks1₁.map fun clk =>
      { quantum := false, clkCount := clk })
    let sh₁b' := clearFifoOnShared sh₁b 2
    let (c₂a, sh₂a) := bioCoreSteps 0 c₂ sh₂ (clks0₂.map fun clk =>
      { quantum := false, clkCount := clk })
    let sh₂a' := pushWordsToShared sh₂a 0 inp₂.2.1
    let (c₂b, sh₂b) := bioCoreSteps 0 c₂a sh₂a' (clks1₂.map fun clk =>
      { quantum := false, clkCount := clk })
    let sh₂b' := clearFifoOnShared sh₂b 2
    (bioCoreObsTrace 0 c₁ sh₁ (clks0₁.map fun clk =>
      { quantum := false, clkCount := clk })).map BioObsStep.toXyzzClass =
      (bioCoreObsTrace 0 c₂ sh₂ (clks0₂.map fun clk =>
        { quantum := false, clkCount := clk })).map BioObsStep.toXyzzClass ∧
    (bioCoreObsTrace 0 c₁a sh₁a' (clks1₁.map fun clk =>
      { quantum := false, clkCount := clk })).map BioObsStep.toXyzzClass =
      (bioCoreObsTrace 0 c₂a sh₂a' (clks1₂.map fun clk =>
        { quantum := false, clkCount := clk })).map BioObsStep.toXyzzClass ∧
    (bioCoreObsTrace 0 c₁b sh₁b' (clks2₁.map fun clk =>
      { quantum := false, clkCount := clk })).map BioObsStep.toXyzzClass =
      (bioCoreObsTrace 0 c₂b sh₂b' (clks2₂.map fun clk =>
        { quantum := false, clkCount := clk })).map BioObsStep.toXyzzClass := by
  obtain ⟨c₁a, sh₁a, _, hex0₁, hnt1₁, hnp1₁, hpc1₁, hx21₁, him1₁, _, hf01₁, hf11₁, hf21₁, hf31₁,
    hk1₁⟩ :=
    xyzz_core0_stage0_exec hV₁ hL0₁ hnt₁ hnp₁ hpc₁ hIm₁ hF0₁ hF1₁ hF2₁ hF3₁
  obtain ⟨c₂a, sh₂a, _, hex0₂, hnt1₂, hnp1₂, hpc1₂, hx21₂, him1₂, _, hf01₂, hf11₂, hf21₂, hf31₂,
    hk1₂⟩ :=
    xyzz_core0_stage0_exec hV₂ hL0₂ hnt₂ hnp₂ hpc₂ hIm₂ hF0₂ hF1₂ hF2₂ hF3₂
  have hR0₁ : bioCoreSteps 0 c₁ sh₁ (clks0₁.map fun clk => { quantum := false, clkCount := clk }) =
      (c₁a, sh₁a) := hex0₁.toCoreIoExec.run_eq
  have hR0₂ : bioCoreSteps 0 c₂ sh₂ (clks0₂.map fun clk => { quantum := false, clkCount := clk }) =
      (c₂a, sh₂a) := hex0₂.toCoreIoExec.run_eq
  let sh₁a' := pushWordsToShared sh₁a 0 inp₁.2.1
  let sh₂a' := pushWordsToShared sh₂a 0 inp₂.2.1
  obtain ⟨c₁b, sh₁b, _, hex1₁, hnt2₁, hnp2₁, hpc2₁, hx22₁, hx10₁, hx11₁, _, him2₁, _, hf02₁, hf12₁,
    _, hf32₁, hs1₁⟩ :=
    xyzz_core0_stage1_exec (c₁ := c₁a) (sh₁ := sh₁a') hV₁ (hL1₁.trans xyzzStage1Count_eq)
      ⟨hnt1₁, hnp1₁, hpc1₁, hx21₁, him1₁,
       by dsimp only [sh₁a', pushWordsToShared]; rw [Vec4.get_set_same, hf01₁]; rfl,
       by dsimp only [sh₁a', pushWordsToShared]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf11₁,
       by dsimp only [sh₁a', pushWordsToShared]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf21₁,
       by dsimp only [sh₁a', pushWordsToShared]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf31₁,
       hk1₁⟩
  obtain ⟨c₂b, sh₂b, _, hex1₂, hnt2₂, hnp2₂, hpc2₂, hx22₂, hx10₂, hx11₂, _, him2₂, _, hf02₂, hf12₂,
    _, hf32₂, hs1₂⟩ :=
    xyzz_core0_stage1_exec (c₁ := c₂a) (sh₁ := sh₂a') hV₂ (hL1₂.trans xyzzStage1Count_eq)
      ⟨hnt1₂, hnp1₂, hpc1₂, hx21₂, him1₂,
       by dsimp only [sh₂a', pushWordsToShared]; rw [Vec4.get_set_same, hf01₂]; rfl,
       by dsimp only [sh₂a', pushWordsToShared]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf11₂,
       by dsimp only [sh₂a', pushWordsToShared]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf21₂,
       by dsimp only [sh₂a', pushWordsToShared]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf31₂,
       hk1₂⟩
  have hR1₁ : bioCoreSteps 0 c₁a sh₁a' (clks1₁.map fun clk =>
    { quantum := false, clkCount := clk }) =
      (c₁b, sh₁b) := hex1₁.toCoreIoExec.run_eq
  have hR1₂ : bioCoreSteps 0 c₂a sh₂a' (clks1₂.map fun clk =>
    { quantum := false, clkCount := clk }) =
      (c₂b, sh₂b) := hex1₂.toCoreIoExec.run_eq
  let sh₁b' := clearFifoOnShared sh₁b 2
  let sh₂b' := clearFifoOnShared sh₂b 2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObs2₁, _, _, _, _, _, _, _, _, _⟩ :=
    xyzz_core0_stage2_exec (c₂ := c₁b) (sh₂ := sh₁b') (inp := inp₁) (cyc := c₁b.regs.X13)
      (clks := clks2₁) hL2₁ ⟨hnt2₁, hnp2₁, hpc2₁, hx22₁, hx10₁, hx11₁, rfl, him2₁, by
          dsimp only [sh₁b', clearFifoOnShared]; rw [Vec4.get_set_of_ne _ (by decide)]
          exact hf02₁, by
          dsimp only [sh₁b', clearFifoOnShared]; rw [Vec4.get_set_of_ne _ (by decide)]
          exact hf12₁,
        by dsimp only [sh₁b', clearFifoOnShared]; rw [Vec4.get_set_same], by
          dsimp only [sh₁b', clearFifoOnShared]; rw [Vec4.get_set_of_ne _ (by decide)]
          exact hf32₁,
        hs1₁⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObs2₂, _, _, _, _, _, _, _, _, _⟩ :=
    xyzz_core0_stage2_exec (c₂ := c₂b) (sh₂ := sh₂b') (inp := inp₂) (cyc := c₂b.regs.X13)
      (clks := clks2₂) hL2₂ ⟨hnt2₂, hnp2₂, hpc2₂, hx22₂, hx10₂, hx11₂, rfl, him2₂, by
          dsimp only [sh₂b', clearFifoOnShared]; rw [Vec4.get_set_of_ne _ (by decide)]
          exact hf02₂, by
          dsimp only [sh₂b', clearFifoOnShared]; rw [Vec4.get_set_of_ne _ (by decide)]
          exact hf12₂,
        by dsimp only [sh₂b', clearFifoOnShared]; rw [Vec4.get_set_same], by
          dsimp only [sh₂b', clearFifoOnShared]; rw [Vec4.get_set_of_ne _ (by decide)]
          exact hf32₂,
        hs1₂⟩
  dsimp only; rw [hR0₁, hR0₂]; dsimp only; rw [hR1₁, hR1₂]; dsimp only
  exact ⟨hex0₁.toObsClassTrace.trans hex0₂.toObsClassTrace.symm,
    hex1₁.toObsClassTrace.trans hex1₂.toObsClassTrace.symm,
    hObs2₁.trans hObs2₂.symm⟩

/-- **Headline 6b (`p256_xyzz_ecdsa_1bio_timing_ct_and_sram`, ZERO Kraken TCB):**
Pairs `BioSystem.corePcTrace` timing-CT equality across all 4 BIO cores with
`ImemRam.qImemRam_obs_irrelevant`. -/
theorem p256_xyzz_ecdsa_1bio_timing_ct_and_sram {inp₁ inp₂ : XyzzEcdsaInput} {bio0 : BioSystem}
    (hI₁ : XyzzEcdsaValidInput inp₁) (hI₂ : XyzzEcdsaValidInput inp₂)
    (hR : CryptoBioReadyState 1#4 XyzzImemOk bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedXyzzThroughStage1 inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedXyzzThroughStage1 inp₂ bio0) bioDone₂ ∧
      (bioDone₁.cores.get 0).trapped = true ∧ (bioDone₂.cores.get 0).trapped = true ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedXyzzThroughStage1 inp₁ bio0) evs =
          corePcTrace cid (feedXyzzThroughStage1 inp₂ bio0) evs) := by
  refine ⟨qImemRam_obs_irrelevant, ?_⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = feedXyzzThroughStage1 inp₁ bio0 := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = feedXyzzThroughStage1 inp₂ bio0 := ⟨_, rfl⟩
  rw [← hb₁, ← hb₂]
  obtain ⟨clks, hclks⟩ : ∃ cs : List (BitVec 30), cs.length = xyzzEcdsaStage2Count :=
    ⟨List.replicate xyzzEcdsaStage2Count 0#30, List.length_replicate⟩
  let evs := clks.map fun c => BioEvent.coreStep 0 c
  have hP₁ := xyzz_stage2_prefix_props_aux hI₁ hR hb₁ clks
  have hP₂ := xyzz_stage2_prefix_props_aux hI₂ hR hb₂ clks
  obtain ⟨hTr₁, _, _, _⟩ := hP₁.2.2.2.2.2.2.1 (Nat.le_of_eq hclks.symm)
  obtain ⟨hTr₂, _, _, _⟩ := hP₂.2.2.2.2.2.2.1 (Nat.le_of_eq hclks.symm)
  refine ⟨evs, runTrace b₁ evs, runTrace b₂ evs,
    fun ev hev => by simp only [evs, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; trivial,
    bioSystemSteps_of_runTrace b₁ evs, bioSystemSteps_of_runTrace b₂ evs, hTr₁, hTr₂, fun cid => ?_⟩
  have hPcAt : ∀ pre : List (BitVec 30),
      ((runTrace b₁ (pre.map fun c => BioEvent.coreStep 0 c)).cores.get cid).pc =
      ((runTrace b₂ (pre.map fun c => BioEvent.coreStep 0 c)).cores.get cid).pc := by
    intro pre
    by_cases h0 : cid = 0
    · subst h0
      by_cases hlt : pre.length < xyzzEcdsaStage2Count
      · have hlt43 : pre.length < 43 := hlt
        let full := pre ++ List.replicate (43 - pre.length) 0#30
        have hFullL : full.length = xyzzStage2TotalSteps := by
          simp [full, xyzzStage2TotalSteps]; omega
        have hSp₁ := xyzz_throughStage1_spec hI₁ hR
        have hSp₂ := xyzz_throughStage1_spec hI₂ hR
        dsimp only at hSp₁ hSp₂
        rw [← hb₁] at hSp₁; rw [← hb₂] at hSp₂
        obtain ⟨_, _, hR2₁, hEn₁, _, _⟩ := hSp₁
        obtain ⟨_, _, hR2₂, hEn₂, _, _⟩ := hSp₂
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObs₁, _, _, _, _, _, _, _, _, _⟩ :=
          xyzz_core0_stage2_exec (clks := full) hFullL hR2₁
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObs₂, _, _, _, _, _, _, _, _, _⟩ :=
          xyzz_core0_stage2_exec (clks := full) hFullL hR2₂
        have hGet := congrArg (fun l => l[pre.length]?) (hObs₁.trans hObs₂.symm)
        have hAt : ∀ (c : BioCoreState) (sh : BioSharedState) (es : List BioCoreEnv) (k : Nat),
            k < es.length →
            (bioCoreObsTrace 0 c sh es)[k]?.map BioObsStep.pc =
              some (bioCoreSteps 0 c sh (es.take k)).1.pc := by
          intro c sh es k; induction es generalizing c sh k with
          | nil => intro hk; cases hk
          | cons e rest ih =>
            intro hk; cases k with
            | zero => simp [bioCoreObsTrace, bioCoreSteps]
            | succ m =>
              simp only [bioCoreObsTrace, List.getElem?_cons_succ, List.take_succ_cons,
                bioCoreSteps]
              exact ih _ _ m (Nat.lt_of_succ_lt_succ hk)
        have h1 := hAt (b₁.cores.get 0) b₁.shared (nonQuantumEnvs full) pre.length
          (by rw [nonQuantumEnvs, List.length_map, hFullL]; unfold xyzzStage2TotalSteps; omega)
        have h2 := hAt (b₂.cores.get 0) b₂.shared (nonQuantumEnvs full) pre.length
          (by rw [nonQuantumEnvs, List.length_map, hFullL]; unfold xyzzStage2TotalSteps; omega)
        have hTk : (nonQuantumEnvs full).take pre.length = nonQuantumEnvs pre := by
          simp [nonQuantumEnvs, full]
        rw [hTk] at h1 h2
        have hGetPc := congrArg (Option.map XyzzObsStepClass.pc) hGet
        simp only [List.getElem?_map, Option.map_map] at hGetPc
        change (bioCoreObsTrace 0 _ _ (nonQuantumEnvs full))[pre.length]?.map BioObsStep.pc =
          (bioCoreObsTrace 0 _ _ (nonQuantumEnvs full))[pre.length]?.map BioObsStep.pc at hGetPc
        rw [h1, h2] at hGetPc
        have hPcEq := Option.some.inj hGetPc
        rw [runTrace_core0_eq_bioCoreSteps_xyzz b₁ pre (by rw [hEn₁ 0]; decide) _ _ rfl,
            runTrace_core0_eq_bioCoreSteps_xyzz b₂ pre (by rw [hEn₂ 0]; decide) _ _ rfl]
        simpa [Vec4.get_set_same] using hPcEq
      · have hge : xyzzEcdsaStage2Count ≤ pre.length := Nat.le_of_not_lt hlt
        have h1 := (xyzz_stage2_prefix_props_aux hI₁ hR hb₁ pre).2.2.2.2.2.2.1 hge
        have h2 := (xyzz_stage2_prefix_props_aux hI₂ hR hb₂ pre).2.2.2.2.2.2.1 hge
        rw [h1.2.1, h2.2.1]
    · have h1 := (xyzz_stage2_prefix_props_aux hI₁ hR hb₁ pre).2.2.2.2.2.2.2 cid h0
      have h2 := (xyzz_stage2_prefix_props_aux hI₂ hR hb₂ pre).2.2.2.2.2.2.2 cid h0
      rw [h1, h2]
  have hGo : ∀ (cs pre : List (BitVec 30)),
      corePcTrace cid (runTrace b₁ (pre.map fun c => BioEvent.coreStep 0 c))
        (cs.map fun c => BioEvent.coreStep 0 c) =
      corePcTrace cid (runTrace b₂ (pre.map fun c => BioEvent.coreStep 0 c))
        (cs.map fun c => BioEvent.coreStep 0 c) := by
    intro cs; induction cs with
    | nil => intro pre; simp [corePcTrace, hPcAt pre]
    | cons clk rest ih =>
      intro pre
      simp only [List.map_cons, corePcTrace]
      refine congr (congrArg List.cons (hPcAt pre)) ?_
      have hStep : ∀ b : BioSystem,
          (stepSystem (runTrace b (pre.map fun c => BioEvent.coreStep 0 c))
            (.coreStep 0 clk)).1 =
          runTrace b ((pre ++ [clk]).map fun c => BioEvent.coreStep 0 c) := by
        intro b; simp [runTrace, List.map_append]
      rw [hStep b₁, hStep b₂]
      exact ih (pre ++ [clk])
  exact hGo clks []

/-- **Headline 7 (`p256_xyzz_ecdsa_1bio_qPicoRv32`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) RTL
lift of Stage 2 + halt trap at `pc = 0x07b2#32` (and Stage 0 / Stage 1 via `CoreIoExec`) under
arbitrary `BusLive readys` wait states and arbitrary non-quantum streaming `envs`. -/
theorem p256_xyzz_ecdsa_1bio_qPicoRv32
    (q₀ : PicoRv32State) (bio0 : BioSystem) (inp : XyzzEcdsaInput)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hValid : XyzzEcdsaValidInput inp) (hReady : CryptoBioReadyState 1#4 XyzzImemOk bio0)
    (hLive : BusLive readys)
    (hRel : CoreBoundaryRel 0 q₀ ((feedXyzzThroughStage1 inp bio0).cores.get 0)
      (feedXyzzThroughStage1 inp bio0).shared)
    (hNoQEnv : ∀ t, (envs t).quantum = false) :
    let b := feedXyzzThroughStage1 inp bio0
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ xyzzEcdsaStage2Count ∧
      stepEnvs.length = xyzzEcdsaStage2Count ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 (b.cores.get 0) b.shared stepEnvs
      runPicoCoreStream 0 q₀ b.shared envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      c'.trapped = true ∧ c'.pc = 0x07b2#32 ∧ XyzzImemOk sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = xyzzExpectedSWords inp ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  obtain ⟨b, hb⟩ : ∃ b, b = feedXyzzThroughStage1 inp bio0 := ⟨_, rfl⟩
  change ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ xyzzEcdsaStage2Count ∧
      stepEnvs.length = xyzzEcdsaStage2Count ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 ((feedXyzzThroughStage1 inp bio0).cores.get 0)
        (feedXyzzThroughStage1 inp bio0).shared stepEnvs
      runPicoCoreStream 0 q₀ (feedXyzzThroughStage1 inp bio0).shared envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      c'.trapped = true ∧ c'.pc = 0x07b2#32 ∧ XyzzImemOk sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = xyzzExpectedSWords inp ∧
      (sh'.fifos.get 3).entries.length = 1
  rw [← hb] at hRel ⊢
  have hSpec := xyzz_throughStage1_spec hValid hReady
  dsimp only at hSpec
  rw [← hb] at hSpec
  obtain ⟨_, _, hR2, _, _, _⟩ := hSpec
  let c₀ := b.cores.get 0
  let sh₀ := b.shared
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List (BitVec 30)),
      k ≤ xyzzEcdsaStage2Count ∧ pre.length = k ∧
      bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs pre) = (c, sh)
  let Post : BioCoreState → BioSharedState → Prop := fun c sh =>
    c.trapped = true ∧ c.pc = 0x07b2#32 ∧ XyzzImemOk sh.imems ∧
    (sh.fifos.get 0).entries = [] ∧ (sh.fifos.get 1).entries = [] ∧
    (sh.fifos.get 2).entries = xyzzExpectedSWords inp ∧ (sh.fifos.get 3).entries.length = 1
  have hExecClks : ∀ clks : List (BitVec 30), clks.length = xyzzEcdsaStage2Count →
      ∃ c' sh' ops, KrakenKit.CoreIoExec 0 c₀ sh₀ clks c' sh' ops xyzzStage2FullPcs ∧
        Post c' sh' := by
    intro clks hcl
    have hcl43 : clks.length = 43 := hcl
    obtain ⟨c₃, cEnd, sh₃, ops, hex, hHalt, _, hnq3, hgp3, hObsHalt, _, _, hTr, hPc, _, him₃, _,
      hf0₃, hf1₃, hf2₃, hf3₃⟩ :=
      xyzz_core0_stage2_exec (c₂ := c₀) (sh₂ := sh₀) (inp := inp) (cyc := 0#32) (clks := clks)
        hcl hR2
    have hSp : clks = clks.take 42 ++ [clks[42]'(by omega)] := by
      have h1 := List.take_append_drop 42 clks
      rw [xyzz_drop_split1 clks 42 (by omega), List.drop_eq_nil_of_le (by omega),
        List.append_nil] at h1
      exact h1.symm
    have hTr3 : c₃.trapped = false := by
      cases ht : c₃.trapped with
      | false => rfl
      | true => rw [stepCore_trapped_idempotent 0 c₃ sh₃ _ ht] at hHalt; cases hHalt
    have hPc3 : c₃.pc = 0x07b2#32 := by
      have h1 := congrArg XyzzObsStepClass.pc hObsHalt
      unfold BioObsStep.toXyzzClass bioCoreStepObs at h1
      exact h1
    have hIoHalt : KrakenKit.CoreIoExec 0 c₃ sh₃ [clks[42]'(by omega)]
        cEnd sh₃ [] [0x07b2#32] :=
      hPc3 ▸ KrakenKit.CoreIoExec.single (by rw [hHalt]; exact ⟨rfl, rfl⟩) hTr3 hnq3 hgp3
        (KrakenKit.sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    refine ⟨cEnd, sh₃, ops ++ [], ?_, hTr, hPc, him₃, hf0₃, hf1₃, hf2₃, by rw [hf3₃]; rfl⟩
    rw [hSp]; exact hex.toCoreIoExec.trans hIoHalt
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 0 c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreL, hrun⟩
    by_cases hlt : k < xyzzEcdsaStage2Count
    · have hlt43 : k < 43 := hlt
      let full := pre ++ List.replicate (43 - k) 0#30
      have hFullL : full.length = xyzzStage2TotalSteps := by
        simp [full, hpreL, xyzzStage2TotalSteps]; omega
      obtain ⟨c₃, _, sh₃, _, hex, _, hPre3, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        xyzz_core0_stage2_exec (c₂ := c₀) (sh₂ := sh₀) (inp := inp) (cyc := 0#32) (clks := full)
          hFullL hR2
      have hTk : full.take k = pre := by simp [full, ← hpreL]
      by_cases h42 : k < 42
      · have hC42 : (full.take 42).take k = pre := by
          rw [List.take_take, Nat.min_eq_left (by omega), hTk]
        have hsp :=
          hex.stepPrecond_at k (by
            rw [List.length_take, hFullL]; unfold xyzzStage2TotalSteps; omega) (envs t)
        rw [hC42, hrun] at hsp; exact hsp
      · have hk42 : k = 42 := by omega
        have hTk42 : full.take 42 = pre := by rw [← hk42]; exact hTk
        have hEq := hex.toCoreIoExec.run_eq
        rw [hTk42, hrun] at hEq; cases hEq
        exact hPre3 (envs t)
    · have hkEq : pre.length = xyzzEcdsaStage2Count := by omega
      obtain ⟨c', sh', _, hIo, hPost⟩ := hExecClks pre hkEq
      have hEq := hIo.run_eq; rw [hrun] at hEq; cases hEq
      unfold StepPrecondStream StepPrecond; simp [hPost.1]
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 0 c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨k, pre, hkLe, hpreL, hrun⟩
    dsimp only
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : k < xyzzEcdsaStage2Count
    · refine ⟨k + 1, pre ++ [e.clkCount], by omega, by simp [hpreL], ?_⟩
      have hEnv1 : nonQuantumEnvs (pre ++ [e.clkCount]) = nonQuantumEnvs pre ++ [e] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        have hE : ({ quantum := false, clkCount := e.clkCount } : BioCoreEnv) = e := by
          dsimp only [e]; rw [hNoQEnv tWb]
        rw [hE]
      rw [hEnv1, bioCoreSteps_append, hrun]; rfl
    · have hkEq : pre.length = xyzzEcdsaStage2Count := by omega
      obtain ⟨c', sh', _, hIo, hPost⟩ := hExecClks pre hkEq
      have hEq := hIo.run_eq; rw [hrun] at hEq; cases hEq
      rw [stepCore_trapped_idempotent 0 c sh e hPost.1]
      exact ⟨xyzzEcdsaStage2Count, pre, Nat.le_refl _, hkEq, hrun⟩
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    KrakenKit.coreIoExec_to_qPicoRv32 0 q₀ c₀ sh₀ envs readys t₀ xyzzEcdsaStage2Count
      hLive hRel hNoQEnv Inv Post ⟨0, [], Nat.zero_le _, rfl, rfl⟩ hInvPre hInvNext
      (fun clks hcl =>
        let ⟨c', sh', ops, hIo, hP⟩ := hExecClks clks hcl
        ⟨c', sh', ops, xyzzStage2FullPcs, hIo, hP⟩)
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost.1, hPost.2.1, hPost.2.2.1,
    hPost.2.2.2.1, hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2⟩

/-- **Headline 8 (`p256_xyzz_ecdsa_1bio_init_exists`, ZERO Kraken TCB):**
Constructive non-vacuity witness instantiating `XyzzEcdsaValidInput`,
`CryptoBioReadyState 1#4 XyzzImemOk`, and `CoreBoundaryRel 0 q₀` for `p256_1core_xyzz_ecdsa`. -/
theorem p256_xyzz_ecdsa_1bio_init_exists :
    ∃ (q₀ : PicoRv32State) (bio0 : BioSystem) (inp : XyzzEcdsaInput),
      XyzzEcdsaValidInput inp ∧
      CryptoBioReadyState 1#4 XyzzImemOk bio0 ∧
      CoreBoundaryRel 0 q₀ (bio0.cores.get 0) (feedXyzzStage0Inputs inp bio0).shared := by
  let inp : XyzzEcdsaInput :=
    (1#32 :: List.replicate 7 0#32, List.replicate 8 0#32, List.replicate 8 0#32)
  have hV : XyzzEcdsaValidInput inp := by
    have hk : xyzzWordsVal (1#32 :: List.replicate 7 0#32) = 1 := by decide
    have hz : xyzzWordsVal (List.replicate 8 0#32) = 0 := by decide
    exact ⟨rfl, rfl, rfl, by rw [hk]; decide,
      by rw [hk]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (by decide +kernel : 2 ≤ n256),
      hz ▸ n256_pos⟩
  obtain ⟨im0, hIm0⟩ : ∃ im0 : Imem, XyzzImemLoaded im0 :=
    ⟨xyzzLoadImem {}, xyzzImemLoaded_load {}⟩
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  let cRst : BioCoreState := BioCoreState.reset preCore
  let bio0 : BioSystem :=
    { cores := Vec4.mk cRst cRst cRst cRst
    , coreEnabled := Vec4.mk true false false false
    , quantumEpoch := Vec4.replicate 0
    , shared := { ({} : BioSharedState) with imems := Vec4.mk im0 {} {} {} } }
  have hR : CryptoBioReadyState 1#4 XyzzImemOk bio0 := by
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, hIm0⟩
    · intro ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only [bio0, Vec4.get]; decide
    · intro ⟨n, hn⟩ hm
      match n, hn with
      | 0, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | 1, _ => dsimp only at hm; exact absurd hm (by decide)
      | 2, _ => dsimp only at hm; exact absurd hm (by decide)
      | 3, _ => dsimp only at hm; exact absurd hm (by decide)
    · intro ⟨n, hn⟩ _
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · intro ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  let shFed := (feedXyzzStage0Inputs inp bio0).shared
  have hImFed : XyzzImemOk shFed.imems := by
    have h1 := hostPushFifoWords_nonFifo_eq bio0 0 inp.1
    have h2 := hostPushFifoWords_nonFifo_eq (hostPushFifoWords bio0 0 inp.1) 1 inp.2.2
    change XyzzImemLoaded (shFed.imems.get 0)
    dsimp only [shFed, feedXyzzStage0Inputs]
    rw [h2.2.2.1, h1.2.2.1]; exact hIm0
  have hNqr0 : NoQuantaRdAt 0 shFed 0#32 := by
    have hw0 : bioReadWord32 0 shFed 0#32 =
        xyzzImemWords[0]'(by rw [xyzzImemWords_length]; decide) := by
      unfold bioReadWord32 routeAddr
      have h0 : ((0#32 &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by decide
      dsimp only; rw [h0]
      exact hImFed 0 (by change 0 < xyzzImemWords.length; rw [xyzzImemWords_length]; decide)
    have hW0Val : xyzzImemWords[0]'(by rw [xyzzImemWords_length]; decide) = 0x00001137#32 := by
      decide +kernel
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    rw [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold bioFetchWord32 bioReadHalf
    rw [hw0, hW0Val]
    have hw2 : bioReadWord32 0 shFed (0#32 + 2#32) = 0x00001137#32 := by
      have hAddr : ((0#32 + 2#32) &&& ~~~3#32) = (0#32 &&& ~~~3#32) := by decide
      rw [← hW0Val, ← hw0]
      unfold bioReadWord32 routeAddr
      rw [hAddr]
    rw [hw2, picoDecodeAll_eq_direct]
    exact ⟨by decide, by decide⟩
  have hRegs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    have hZero : ∀ n i : Nat, (zeroQVec32 n).getD 0#32 i = 0#32 := by
      intro n; induction n with
      | zero => intro i; rfl
      | succ k ih => intro i; cases i with | zero => rfl | succ j => exact ih j
    dsimp only [witnessQ0, preCore, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg]
    simp only [hZero]
  obtain ⟨q₀, _, hRel₀⟩ :=
    qPicoRv32_reset_establishes_rel 0 witnessQ0 preCore shFed {} witnessRstInp
      hRegs0 ⟨by decide, by decide⟩ rfl hNqr0
  exact ⟨q₀, bio0, inp, hV, hR, hRel₀⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
