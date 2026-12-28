/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine

/-!
# End-to-End Verification of `p256_1core_phase_b_ecdsa` (`P256.PhaseB.EndToEnd`)

Top-level **ZERO-Kraken-TCB** end-to-end formal verification of Baochip-1x's 1-BIO P-256 ECDSA
Phase-B signing firmware (`p256_1core_phase_b_ecdsa`, `0x0000..0x0efc`, 3,788 B `.text` + 48 B
`.rodata` + 256 B stack):
1. `p256_phaseB_bioCoreExec`: pure `BioIsa.stepCore` (`CoreIoExec 0`) end-to-end refinement to
   `BoringSsl.Ref.EcdsaP256` (`ecdsaP256PhaseBSpec k r d z`) with exact 30-bit cycle delta.
2. `p256_phaseB_bioContract`, `p256_phaseB_safely`, `p256_phaseB_fair_terminates`:
   `BioCryptoOpContract` (`mask = 1#4`, ZERO `.host _` events), `Safely` safety, and `LiveRank`
   fair termination with real step-countdown rank `singleCoreRem`.
3. `p256_phaseB_constant_time`: full secret-independent PC trace across all 4 cores paired with
   `ImemRam.qImemRam_obs_irrelevant` (zero address-dependent private-SRAM timing leakage).
4. `p256_phaseB_qPicoRv32_end_to_end` & `p256_phaseB_qPicoRv32_from_reset`: fabricated `1,202`-FF
   Quartz `qPicoRv32` streaming RTL lifts **unconditionally discharging `StepPrecondStream`** and
   `NoQuantaRdAt`.
5. `p256_phaseB_non_vacuity`: concrete non-vacuity witness (`k = r = d = z = 1`, `s = 2`) with
   a concrete `CryptoBioReadyState 1#4 PhaseBImemLoaded` system state.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear in any public theorem
signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam (ImemRamState ImemRamIn qImemRam
  qImemRam_obs_irrelevant)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State PicoRv32In)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core (qPicoRv32)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open Kraken (WeakFairOn LeadsTo leadsTo_rank leadsTo_wf1)

@[expose] public section

/-! ## 1. Pure Word Encoding & Input/Contract Definitions -/

/-- Canonical little-endian 8-word (`8 × 32`-bit) encoding of a 256-bit natural number. -/
def words8OfNat (x : Nat) : List (BitVec 32) :=
  List.ofFn fun i : Fin 8 => BitVec.ofNat 32 (x / 2 ^ (32 * i.val))

theorem words8OfNat_length (x : Nat) : (words8OfNat x).length = 8 := by
  simp [words8OfNat]

private theorem evalWords32_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → evalWords32 xs = evalWords32 ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [evalWords32_cons] at heq
    have hx := x.isLt
    have hy := y.isLt
    rw [BitVec.eq_of_toNat_eq (show x.toNat = y.toNat by omega),
      evalWords32_inj (Nat.succ.inj hlen) (by omega)]

private theorem evalWords32_words8OfNat {x : Nat} (hx : x < 2 ^ 256) :
    evalWords32 (words8OfNat x) = x := by
  have haux : ∀ (n y : Nat), y < (2 ^ 32) ^ n →
      evalWords32 (List.ofFn fun i : Fin n => BitVec.ofNat 32 (y / (2 ^ 32) ^ i.val)) = y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simp only [List.ofFn_zero, evalWords32_nil, Nat.pow_zero] at hy ⊢
      omega
    | succ k ih =>
      intro y hy
      rw [List.ofFn_succ, evalWords32_cons]
      have hdiv : (fun i : Fin k => BitVec.ofNat 32 (y / (2 ^ 32) ^ i.succ.val)) =
          (fun i : Fin k => BitVec.ofNat 32 ((y / 2 ^ 32) / (2 ^ 32) ^ i.val)) := by
        funext i
        congr 1
        rw [Fin.val_succ, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hdiv]
      have hlt : y / 2 ^ 32 < (2 ^ 32) ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at hy
        exact Nat.div_lt_of_lt_mul hy
      rw [ih (y / 2 ^ 32) hlt]
      simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
      have hdm := Nat.div_add_mod y (2 ^ 32)
      omega
  have hpowEq : ∀ i : Fin 8, 2 ^ (32 * i.val) = (2 ^ 32) ^ i.val := fun i => Nat.pow_mul 2 32 i.val
  have hfn : (fun i : Fin 8 => BitVec.ofNat 32 (x / 2 ^ (32 * i.val))) =
      (fun i : Fin 8 => BitVec.ofNat 32 (x / (2 ^ 32) ^ i.val)) := by
    funext i
    rw [hpowEq i]
  unfold words8OfNat
  rw [hfn]
  exact haux 8 x (by rwa [← Nat.pow_mul])

theorem words8_eq_words8OfNat {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < 2 ^ 256) (hval : evalWords32 ws = x) :
    ws = words8OfNat x :=
  evalWords32_inj (hlen.trans (words8OfNat_length x).symm)
    (hval.trans (evalWords32_words8OfNat hx).symm)

/-- 4-FIFO input bundle `(k, r, d, z)` for `p256_1core_phase_b_ecdsa` (8 LE 32-bit words each). -/
structure PhaseBInput where
  kWs : List (BitVec 32)
  rWs : List (BitVec 32)
  dWs : List (BitVec 32)
  zWs : List (BitVec 32)

/-- Validity predicate for `p256_1core_phase_b_ecdsa` inputs: 8 words per FIFO, `1 ≤ k < n256`,
`d < n256` (`r, z < 2^256` holds unconditionally for any 8 words). -/
def phaseBValidInp (inp : PhaseBInput) : Prop :=
  inp.kWs.length = 8 ∧ inp.rWs.length = 8 ∧ inp.dWs.length = 8 ∧ inp.zWs.length = 8 ∧
  1 ≤ evalWords32 inp.kWs ∧ evalWords32 inp.kWs < n256 ∧ evalWords32 inp.dWs < n256

/-- Feed `(kWs, rWs, dWs, zWs)` into hardware FIFOs `0..3` of `bio`. -/
def phaseBFeedInputs (inp : PhaseBInput) (bio : BioSystem) : BioSystem :=
  { bio with
    shared := { bio.shared with
      fifos := Vec4.mk { entries := inp.kWs } { entries := inp.rWs }
        { entries := inp.dWs } { entries := inp.zWs } } }

/-- Canonical 8-word little-endian expected output `s = k⁻¹ · (z + r · d) mod n256`. -/
def phaseBExpectedOut (inp : PhaseBInput) : List (BitVec 32) :=
  words8OfNat (ecdsaP256PhaseBSpec (evalWords32 inp.kWs) (evalWords32 inp.rWs)
    (evalWords32 inp.dWs) (evalWords32 inp.zWs))

/-! ## 2. Headline 1: Pure `BioIsa.stepCore` (`CoreIoExec 0`) End-to-End Refinement -/

/-- **Headline 1 (`p256_phaseB_bioCoreExec`, ZERO Kraken types):**
For ANY valid `(kWs, rWs, dWs, zWs)` (`1 ≤ k < n256`, `d < n256`), ANY initial Core-0 state
at `pc = 0#32` with `PhaseBImemLoaded sh₀.imems`, and ANY clock stream `clks` of length
`phaseBTotalPcs.length`, `p256_1core_phase_b_ecdsa` executes deterministically along the exact
secret-independent PC trace `phaseBTotalPcs`, drains FIFOs `0..3`, writes canonical
`s = ecdsaP256PhaseBSpec k r d z < n256` (`(k * s) % n256 = (z + r * d) % n256`) to FIFO 2,
writes the exact 30-bit hardware cycle delta to FIFO 3, preserves `PhaseBImemLoaded`, and halts
cleanly in `trapped = true` at `pc = 0x0eca#32`. -/
theorem p256_phaseB_bioCoreExec
    {core₀ : BioCoreState} {sh₀ : BioSharedState} {inp : PhaseBInput}
    (hInp : phaseBValidInp inp)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : PhaseBImemLoaded sh₀.imems)
    (hf0 : (sh₀.fifos.get 0).entries = inp.kWs)
    (hf1 : (sh₀.fifos.get 1).entries = inp.rWs)
    (hf2 : (sh₀.fifos.get 2).entries = inp.dWs)
    (hf3 : (sh₀.fifos.get 3).entries = inp.zWs)
    (clks : List (BitVec 30)) (hlen : clks.length = phaseBTotalPcs.length) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ops : List BioIoOp),
      CoreIoExec 0 core₀ sh₀ clks core' sh' ops phaseBTotalPcs ∧
      PhaseBImemLoaded sh'.imems ∧
      core'.trapped = true ∧ core'.pc = 0x0eca#32 ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = phaseBExpectedOut inp ∧
      evalWords32 (sh'.fifos.get 2).entries < n256 ∧
      (evalWords32 inp.kWs * evalWords32 (sh'.fifos.get 2).entries) % n256 =
        (evalWords32 inp.zWs + evalWords32 inp.rWs * evalWords32 inp.dWs) % n256 ∧
      (sh'.fifos.get 3).entries =
        [(0#2 : BitVec 2) ++ (clks.getD phaseBEndClkIdx 0#30 - clks.getD phaseBStartClkIdx 0#30)]
          := by
  rcases hInp with ⟨hkL, hrL, hdL, hzL, hk1, hklt, hdlt⟩
  obtain ⟨core', sh', ops, sWs, hEx, htr, hpc', hsL, hsSpec, hsLt, hks, hf0', hf1', hf2', hf3'⟩ :=
    phaseB_full_exec hkL hrL hdL hzL hk1 hklt hdlt hnt hnp hpc him hf0 hf1 hf2 hf3 clks hlen
  have him' : PhaseBImemLoaded sh'.imems := by
    have h := hEx.imem_all clks.length (Nat.le_refl _)
    rw [List.take_length, hEx.io.run_eq] at h
    exact h
  have hsEq : sWs = phaseBExpectedOut inp :=
    words8_eq_words8OfNat hsL (Nat.lt_trans (hsSpec ▸ hsLt) n256_lt_pow256) hsSpec
  rw [hsEq] at hf2' hsLt hks
  exact ⟨core', sh', ops, hEx.io, him', htr, hpc', hf0', hf1', hf2',
    by
      rw [hf2']
      exact hsLt,
    by
      rw [hf2']
      exact hks, hf3'⟩

/-! ## 3. Headlines 2–4: `KahnMultiCoreSpec`, `BioCryptoOpContract`, `Safely`, `LiveRank`, & CT -/

private theorem mask1_ne0_local {c : CoreId} (hne : c ≠ 0) : (1#4).getLsbD c.val = false := by
  rcases c with ⟨_ | _ | _ | _ | _, _⟩ <;> simp_all

/-- Inductive view-invariant reachable state predicate for Core 0 running
`p256_1core_phase_b_ecdsa`. -/
def PhaseBKahnInv (inp : PhaseBInput) (bio : BioSystem) : Prop :=
  ∃ (bio0 : BioSystem) (clks : List (BitVec 30)),
    phaseBValidInp inp ∧ CryptoBioReadyState 1#4 PhaseBImemLoaded bio0 ∧
    clks.length ≤ phaseBTotalPcs.length ∧
    let bioInit := phaseBFeedInputs inp bio0
    let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs clks)
    BioCryptoViewEq bio { bioInit with cores := bioInit.cores.set 0 c', shared := sh' }

theorem phaseB_prefix_props {inp : PhaseBInput} {bio0 : BioSystem}
    (hInp : phaseBValidInp inp) (hReady : CryptoBioReadyState 1#4 PhaseBImemLoaded bio0)
    (clks : List (BitVec 30)) (hle : clks.length ≤ phaseBTotalPcs.length) :
    let bioInit := phaseBFeedInputs inp bio0
    let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs clks)
    PhaseBImemLoaded sh'.imems ∧
    (clks.length < phaseBTotalPcs.length →
      c'.trapped = false ∧ NoQuantumAccess 0 c' sh' ∧ BioCoreGpioIrrel 0 c' sh') ∧
    (clks.length = phaseBTotalPcs.length →
      c'.trapped = true ∧ (sh'.fifos.get 2).entries = phaseBExpectedOut inp ∧
      (phaseBExpectedOut inp).length = 8 ∧ (sh'.fifos.get 3).entries.length = 1) := by
  rcases hInp with ⟨hkL, hrL, hdL, hzL, hk1, hklt, hdlt⟩
  have h0en : (1#4 : BitVec 4).getLsbD (0 : CoreId).val = true := by decide
  have hc0 := hReady.2.1 0 h0en
  let pad := List.replicate (phaseBTotalPcs.length - clks.length) 0#30
  let clksFull := clks ++ pad
  have hfullLen : clksFull.length = phaseBTotalPcs.length := by
    simp [clksFull, pad]
    omega
  have htake : clksFull.take clks.length = clks := by
    simp only [clksFull, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  obtain ⟨core', sh', ops, sWs, hEx, htr, _, hsL, hsSpec, hsLt, _, _, _, hf2', hf3'⟩ :=
    phaseB_full_exec (sh₀ := (phaseBFeedInputs inp bio0).shared)
      hkL hrL hdL hzL hk1 hklt hdlt hc0.2.1 hc0.2.2.1 hc0.1 hReady.2.2.2.2.2.2
      rfl rfl rfl rfl clksFull hfullLen
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have him := hEx.imem_all clks.length (by omega)
    rwa [htake] at him
  · intro hlt
    have hs := hEx.io.prefix_safe clks.length (by omega)
    rwa [htake] at hs
  · intro heq
    have hpad0 : pad = [] := by simp [pad, heq]
    have hEqFull : clksFull = clks := by simp [clksFull, hpad0]
    have hrun := hEx.io.run_eq
    rw [hEqFull] at hrun
    dsimp only [phaseBFeedInputs] at hrun ⊢
    rw [hrun]
    have hsEq : sWs = phaseBExpectedOut inp :=
      words8_eq_words8OfNat hsL (Nat.lt_trans (hsSpec ▸ hsLt) n256_lt_pow256) hsSpec
    rw [hsEq] at hf2'
    exact ⟨htr, hf2', words8OfNat_length _, (by
      rw [hf3']
      rfl)⟩

/-- Single-segment Kahn execution plan descriptor for Core 0 running `p256_1core_phase_b_ecdsa`. -/
noncomputable def phaseBPlanSeg : KahnSegDesc :=
  { cid := 0, clks := List.replicate phaseBTotalPcs.length 0#30,
    pcs := phaseBTotalPcs, postPc := 0x0eca#32 }

/-- **Headline 2 (`p256_phaseB_kahnSpec`, ZERO Kraken types):**
Packages `p256_1core_phase_b_ecdsa` as a complete `KahnMultiCoreSpec` (`mask = 1#4`) with
fixed single-segment `CoreIoExec` schedule (`plan`) and view-invariant safety `PhaseBKahnInv`. -/
noncomputable def p256_phaseB_kahnSpec :
    KahnMultiCoreSpec PhaseBInput 1#4 PhaseBImemLoaded phaseBValidInp
      phaseBFeedInputs phaseBExpectedOut where
  KInv := PhaseBKahnInv
  KDone := SingleCoreDone
  inv_viewEq := fun _ _ _ hv ⟨bio0, cs, hI, hR, hLe, hV⟩ =>
    ⟨bio0, cs, hI, hR, hLe, hv.symm.trans hV⟩
  done_viewEq := fun _ _ hv hd => by simpa [SingleCoreDone, ← hv.1] using hd
  no_quantum := fun inp bio ⟨bio0, cs, hI, hR, hLe, hV⟩ cid hen => by
    have hc0 : cid = 0 := Classical.byContradiction fun hne => by
      have : bio.coreEnabled.get cid = false := by
        rw [hV.2.1]
        dsimp only [phaseBFeedInputs]
        rw [hR.1 cid, mask1_ne0_local hne]
      grind
    subst hc0
    have hP := phaseB_prefix_props hI hR cs hLe
    dsimp only at hV hP
    rw [show bio.cores.get 0 = _ by rw [hV.1, Vec4.get_set_same],
      hV.symm.shared_eq_with_gpio, noQuantumAccess_withGpio]
    exact if hlt : cs.length < phaseBTotalPcs.length then (hP.2.1 hlt).2.1
      else noQuantumAccess_of_trapped _ _ _ (hP.2.2 (by omega)).1
  feed_pcs_eq := fun _ _ _ _ _ _ _ => rfl
  init_ok := fun inp bio0 hI hR =>
    ⟨bio0, [], hI, hR, Nat.zero_le _, by
      simpa [nonQuantumEnvs, bioCoreSteps, vec4_set_get_same] using BioCryptoViewEq.refl _⟩
  coreStep_preserves := fun inp bio cid clk ⟨bio0, cs, hI, hR, hLe, hV⟩ hen => by
    have hc0 : cid = 0 := Classical.byContradiction fun hne => by
      have : bio.coreEnabled.get cid = false := by
        rw [hV.2.1]
        dsimp only [phaseBFeedInputs]
        rw [hR.1 cid, mask1_ne0_local hne]
      grind
    subst hc0
    have hP := phaseB_prefix_props hI hR cs hLe
    by_cases hlt : cs.length < phaseBTotalPcs.length
    · refine ⟨bio0, cs ++ [clk], hI, hR, (by
      simp
      omega), ?_⟩
      dsimp only at hV hP ⊢
      rcases hRun : bioCoreSteps 0 ((phaseBFeedInputs inp bio0).cores.get 0)
          (phaseBFeedInputs inp bio0).shared (nonQuantumEnvs cs) with ⟨c', sh'⟩
      rw [hRun] at hV hP
      have hV' := stepSystem_coreStep_viewEq_of_gpioIrrel 0 clk hV.symm
        (fun _ => by simpa [Vec4.get_set_same] using (hP.2.1 hlt).2.2)
      have henRef : (phaseBFeedInputs inp bio0).coreEnabled.get 0 = true := hR.1 0
      rw [show nonQuantumEnvs (cs ++ [clk]) = nonQuantumEnvs cs ++ [{ clkCount := clk }] by
          simp [nonQuantumEnvs], bioCoreSteps_append, hRun]
      dsimp only [bioCoreSteps]
      rcases hst : stepCore 0 c' sh' { clkCount := clk } with ⟨c2, sh2, _⟩
      simpa [stepSystem, henRef, Vec4.get_set_same, hst, vec4_set_set_same] using hV'.symm
    · have hTrap : (bio.cores.get 0).trapped = true := by
        rw [hV.1, Vec4.get_set_same]
        exact (hP.2.2 (by omega)).1
      exact (stepSystem_coreStep_trapped_eq bio 0 clk hTrap).symm ▸ ⟨bio0, cs, hI, hR, hLe, hV⟩
  imem_preserved := fun _ _ ⟨bio0, cs, hI, hR, hLe, hV⟩ =>
    hV.2.2.1 ▸ (phaseB_prefix_props hI hR cs hLe).1
  no_pre_done_traps := fun _ _ ⟨bio0, _, _, hR, _, hV⟩ hNotDone cid => by
    by_cases h0 : cid = 0
    · exact h0 ▸ Bool.eq_false_iff.mpr hNotDone
    · rw [hV.1, Vec4.get_set_of_ne _ (Ne.symm h0)]
      exact hR.2.2.1 cid (mask1_ne0_local h0)
  done_coreStep_mono := fun _ bio cid clk ⟨bio0, _, _, hR, _, hV⟩ hd hen => by
    have hc0 : cid = 0 := Classical.byContradiction fun hne => by
      have : bio.coreEnabled.get cid = false := by
        rw [hV.2.1]
        dsimp only [phaseBFeedInputs]
        rw [hR.1 cid, mask1_ne0_local hne]
      grind
    subst hc0
    simpa [stepSystem_coreStep_trapped_eq bio 0 clk hd] using hd
  done_exact_output := fun _ _ ⟨bio0, cs, hI, hR, hLe, hV⟩ hd => by
    have hP := phaseB_prefix_props hI hR cs hLe
    by_cases hlt : cs.length < phaseBTotalPcs.length
    · simp [SingleCoreDone, hV.1, Vec4.get_set_same, (hP.2.1 hlt).1] at hd
    · exact hV.2.2.2.1 ▸ (hP.2.2 (by omega)).2
  plan := [phaseBPlanSeg]
  plan_exec := fun inp bio0 hI hR => by
    have h0en : (1#4 : BitVec 4).getLsbD (0 : CoreId).val = true := by decide
    have hc0 := hR.2.1 0 h0en
    have hclksLen : phaseBPlanSeg.clks.length = phaseBTotalPcs.length := by
      dsimp only [phaseBPlanSeg]
      generalize phaseBTotalPcs.length = n
      exact List.length_replicate
    obtain ⟨c', sh', ops, hIo, _, htr, hpc', _⟩ :=
      p256_phaseB_bioCoreExec (sh₀ := (phaseBFeedInputs inp bio0).shared)
        hI hc0.2.1 hc0.2.2.1 hc0.1 hR.2.2.2.2.2.2 rfl rfl rfl rfl
        phaseBPlanSeg.clks hclksLen
    let bioInit := phaseBFeedInputs inp bio0
    let bioDone : BioSystem := { bioInit with cores := bioInit.cores.set 0 c', shared := sh' }
    have hen0 : bioInit.coreEnabled.get 0 = true := by
      dsimp only [bioInit, phaseBFeedInputs]
      rw [hR.1 0]
      decide
    have hIo' : CoreIoExec phaseBPlanSeg.cid (bioInit.cores.get phaseBPlanSeg.cid) bioInit.shared
        phaseBPlanSeg.clks c' sh' ops phaseBPlanSeg.pcs := hIo
    refine ⟨bioDone, KahnPlanExec.cons hen0 hIo' hpc' (KahnPlanExec.nil bioDone), ?_⟩
    simpa [SingleCoreDone, bioDone, Vec4.get_set_same] using htr

/-- **Headline 3 (`p256_phaseB_bioContract`, ZERO Kraken types):**
Complete `BioCryptoOpContract` (`mask = 1#4`, ZERO `.host _` events). -/
noncomputable def p256_phaseB_bioContract :
    BioCryptoOpContract PhaseBInput 1#4 PhaseBImemLoaded phaseBValidInp
      phaseBFeedInputs phaseBExpectedOut :=
  p256_phaseB_kahnSpec.toBioContract

/-- **Headline 4a (`p256_phaseB_safely`, ZERO Kraken types):**
`Safely` safety theorem over `cryptoEnvStepTrans`. -/
theorem p256_phaseB_safely {inp : PhaseBInput} {bio0 : BioSystem}
    (hI : phaseBValidInp inp) (hR : CryptoBioReadyState 1#4 PhaseBImemLoaded bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => SingleCoreDone bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = phaseBExpectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (phaseBFeedInputs inp bio0) :=
  p256_phaseB_kahnSpec.safely hI hR

private noncomputable def phaseBClks (evs : Nat → BioEvent) : Nat → List (BitVec 30)
  | 0 => []
  | i + 1 =>
    let acc := phaseBClks evs i
    match evs i with
    | .coreStep cid clk =>
      if cid = 0 ∧ acc.length < phaseBTotalPcs.length then acc ++ [clk] else acc
    | _ => acc

/-- **Headline 4b (`p256_phaseB_fair_terminates`, ZERO Kraken types):**
`LiveRank` fair termination under weak fairness on Core 0 (`WeakFairOn`) with the real
step-countdown rank `singleCoreRem phaseBTotalPcs.length evs`. -/
theorem p256_phaseB_fair_terminates {inp : PhaseBInput} {bio0 : BioSystem}
    (hI : phaseBValidInp inp) (hR : CryptoBioReadyState 1#4 PhaseBImemLoaded bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = phaseBFeedInputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => ¬ SingleCoreDone (tr i))
      (fun i => ∃ clk, evs i = .coreStep 0 clk)) :
    LeadsTo (fun _ => True)
      (fun i => SingleCoreDone (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = phaseBExpectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let cs := phaseBClks evs
  let rem := singleCoreRem phaseBTotalPcs.length evs
  have hSum : ∀ i, (cs i).length + rem i = phaseBTotalPcs.length := fun i => by
    induction i with
    | zero => simp [cs, rem, phaseBClks, singleCoreRem]
    | succ i ih => cases evs i <;> grind [phaseBClks, singleCoreRem]
  have hMono : ∀ i, rem (i + 1) ≤ rem i := fun i => by cases evs i <;> grind [singleCoreRem]
  have hTrack : ∀ i,
      let bioInit := phaseBFeedInputs inp bio0
      let (c', sh') := bioCoreSteps 0 (bioInit.cores.get 0) bioInit.shared (nonQuantumEnvs (cs i))
      BioCryptoViewEq (tr i) { bioInit with cores := bioInit.cores.set 0 c', shared := sh' } := by
    intro i
    induction i with
    | zero =>
      simpa [cs, phaseBClks, nonQuantumEnvs, bioCoreSteps, vec4_set_get_same, h0]
        using BioCryptoViewEq.refl _
    | succ i ih =>
      have hLe : (cs i).length ≤ phaseBTotalPcs.length :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (hSum i))
      rw [hStep i]
      cases hEvI : evs i with
      | pinChange p =>
        simpa [cs, phaseBClks, hEvI] using (stepSystem_pinChange_viewEq _ p).symm.trans ih
      | quantumTick m qclks =>
        have hNoQ := p256_phaseB_kahnSpec.no_quantum inp (tr i) ⟨bio0, _, hI, hR, hLe, ih⟩
        simpa [cs, phaseBClks, hEvI] using
          (stepSystem_quantumTick_viewEq _ m qclks hNoQ).symm.trans ih
      | coreStep cid clk =>
        by_cases hc0 : cid = 0
        · subst hc0
          have hP := phaseB_prefix_props hI hR (cs i) hLe
          by_cases hlt : (cs i).length < phaseBTotalPcs.length
          · dsimp only [cs, phaseBClks] at hlt ih hP ⊢
            rw [hEvI]
            simp only [hlt, and_self, ↓reduceIte]
            rcases hRun : bioCoreSteps 0 ((phaseBFeedInputs inp bio0).cores.get 0)
                (phaseBFeedInputs inp bio0).shared (nonQuantumEnvs (phaseBClks evs i)) with ⟨c',
                sh'⟩
            rw [hRun] at ih hP
            have hV' := stepSystem_coreStep_viewEq_of_gpioIrrel 0 clk ih.symm
              (fun _ => by simpa [Vec4.get_set_same] using (hP.2.1 hlt).2.2)
            have henRef : (phaseBFeedInputs inp bio0).coreEnabled.get 0 = true := hR.1 0
            rw [show nonQuantumEnvs (phaseBClks evs i ++ [clk]) =
                nonQuantumEnvs (phaseBClks evs i) ++ [{ clkCount := clk }] by
                simp [nonQuantumEnvs], bioCoreSteps_append, hRun]
            dsimp only [bioCoreSteps]
            rcases hst : stepCore 0 c' sh' { clkCount := clk } with ⟨c2, sh2, _⟩
            simpa [stepSystem, henRef, Vec4.get_set_same, hst, vec4_set_set_same] using hV'.symm
          · have hTrap : ((tr i).cores.get 0).trapped = true := by
              rw [ih.1, Vec4.get_set_same]
              exact (hP.2.2 (by omega)).1
            simpa [cs, phaseBClks, hEvI, hlt, stepSystem_coreStep_trapped_eq _ 0 clk hTrap] using ih
        · have hdis : (tr i).coreEnabled.get cid = false := by
            rw [ih.2.1]
            dsimp only [phaseBFeedInputs]
            rw [hR.1 cid, mask1_ne0_local hc0]
          simpa [cs, phaseBClks, hEvI, hc0, stepSystem, hdis] using ih
      | dmaReqSet _ => exact absurd (hEvI ▸ hEv i) (by simp [IsCryptoEnvBioEvent])
      | host _ => exact absurd (hEvI ▸ hEv i) (by simp [IsCryptoEnvBioEvent])
  have hTerm : LeadsTo (fun _ => True) (fun i => rem i = 0) := by
    refine leadsTo_rank rem fun n => ?_
    by_cases hn0 : n = 0
    · intro i ⟨_, hr⟩
      exact ⟨i, Nat.le_refl i, Or.inl (hr.trans hn0)⟩
    · refine leadsTo_wf1 hFair ?_ ?_ ?_
      · intro i ⟨_, hr⟩
        have hm := hMono i
        by_cases hlt : rem (i + 1) < n
        · exact Or.inl (Or.inr ⟨trivial, hlt⟩)
        · exact Or.inr ⟨trivial, by omega⟩
      · intro i ⟨_, hr⟩
        have hlt : (cs i).length < phaseBTotalPcs.length := by
          have := hSum i
          omega
        have hP := phaseB_prefix_props hI hR (cs i) (Nat.le_of_lt hlt)
        simp [SingleCoreDone, (hTrack i).1, Vec4.get_set_same, (hP.2.1 hlt).1]
      · intro i ⟨_, hr⟩ ⟨clk, hev⟩
        have hlt : (cs i).length < phaseBTotalPcs.length := by
          have := hSum i
          omega
        have hstep : rem (i + 1) = rem i - 1 := by simp [rem, singleCoreRem, hev]
        exact Or.inr ⟨trivial, by omega⟩
  refine hTerm.mono (fun _ h => h) fun i hr0 => ?_
  have hEq : (cs i).length = phaseBTotalPcs.length := by
    have := hSum i
    omega
  have hP := phaseB_prefix_props hI hR (cs i) (Nat.le_of_eq hEq)
  have hV := hTrack i
  have hOut := hP.2.2 hEq
  exact ⟨by simpa [SingleCoreDone, hV.1, Vec4.get_set_same] using hOut.1,
    hV.2.2.2.1 ▸ hOut.2.1, hV.2.2.2.1 ▸ hOut.2.2.2⟩

/-- Per-step `Option StepStatus` trace recorded along a `BioEvent` schedule from `sys0`. -/
def systemStatusTrace : BioSystem → List BioEvent → List (Option StepStatus)
  | _, [] => []
  | sys, ev :: rest =>
    let r := stepSystem sys ev
    r.2 :: systemStatusTrace r.1 rest

private theorem stepSystem_coreStep0 (sys : BioSystem) (hen : sys.coreEnabled.get 0 = true)
    (clk : BitVec 30) :
    stepSystem sys (.coreStep 0 clk) =
      let r := stepCore 0 (sys.cores.get 0) sys.shared { clkCount := clk }
      ({ sys with cores := sys.cores.set 0 r.1, shared := r.2.1 }, some r.2.2) := by
  simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem runTrace_coreStep0_eq (sys : BioSystem) (hen : sys.coreEnabled.get 0 = true)
    (clks : List (BitVec 30)) :
    let (c', sh') := bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs clks)
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) =
      { sys with cores := sys.cores.set 0 c', shared := sh' } := by
  induction clks generalizing sys with
  | nil =>
    simp only [List.map_nil, runTrace, List.foldl_nil, nonQuantumEnvs, bioCoreSteps,
      vec4_set_get_same]
  | cons clk rest ih =>
    rw [List.map_cons, runTrace, List.foldl_cons, stepSystem_coreStep0 sys hen clk]
    have hstep : bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs (clk :: rest)) =
        let r := stepCore 0 (sys.cores.get 0) sys.shared { clkCount := clk }
        bioCoreSteps 0 r.1 r.2.1 (nonQuantumEnvs rest) := rfl
    dsimp only at hstep ⊢
    rw [hstep]
    let r := stepCore 0 (sys.cores.get 0) sys.shared { clkCount := clk }
    let s1 : BioSystem := { sys with cores := sys.cores.set 0 r.1, shared := r.2.1 }
    have htail := ih s1 hen
    dsimp only [s1] at htail
    rw [Vec4.get_set_same] at htail
    simpa only [runTrace, s1, vec4_set_set_same] using htail

private theorem systemStatusTrace_coreStep0_length (sys : BioSystem) (clks : List (BitVec 30)) :
    (systemStatusTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk)).length = clks.length := by
  induction clks generalizing sys with
  | nil => rfl
  | cons clk rest ih => simp [systemStatusTrace, ih]

private theorem systemStatusTrace_coreStep0_getElem (sys : BioSystem)
    (hen : sys.coreEnabled.get 0 = true) (clks : List (BitVec 30)) :
    ∀ (k : Nat) (hk : k < clks.length),
      (systemStatusTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk))[k]'(by
          rw [systemStatusTrace_coreStep0_length]
          exact hk) =
        let (ck, shk) := bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs (clks.take k))
        some (stepCore 0 ck shk { clkCount := clks[k] }).2.2 := by
  induction clks generalizing sys with
  | nil =>
    intro _ hk
    exact nomatch hk
  | cons clk rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [List.map_cons, systemStatusTrace, List.getElem_cons_zero, List.take_zero,
        nonQuantumEnvs, List.map_nil, bioCoreSteps, stepSystem_coreStep0 sys hen clk]
    | succ k' =>
      simp only [List.map_cons, systemStatusTrace, List.getElem_cons_succ, List.take_succ_cons,
        nonQuantumEnvs, bioCoreSteps, stepSystem_coreStep0 sys hen clk]
      let r := stepCore 0 (sys.cores.get 0) sys.shared { clkCount := clk }
      let s1 : BioSystem := { sys with cores := sys.cores.set 0 r.1, shared := r.2.1 }
      have hrec := ih s1 hen k' (Nat.lt_of_succ_lt_succ hk)
      dsimp only [s1] at hrec
      rw [Vec4.get_set_same] at hrec
      exact hrec

private theorem phaseB_ct_status_and_extMem {inp : PhaseBInput} {bio0 : BioSystem}
    (hI : phaseBValidInp inp) (hR : CryptoBioReadyState 1#4 PhaseBImemLoaded bio0)
    (clks : List (BitVec 30)) (hclksLen : clks.length = phaseBTotalPcs.length) :
    let evs := clks.map fun clk => BioEvent.coreStep 0 clk
    (∀ k, k ≤ evs.length →
      (runTrace (phaseBFeedInputs inp bio0) (evs.take k)).shared.extMem = bio0.shared.extMem) ∧
    systemStatusTrace (phaseBFeedInputs inp bio0) evs =
      List.ofFn fun k : Fin phaseBTotalPcs.length =>
        some (if k.val + 1 = phaseBTotalPcs.length then StepStatus.trapped else .stepped) := by
  rcases hI with ⟨hkL, hrL, hdL, hzL, hk1, hklt, hdlt⟩
  have h0en : (1#4 : BitVec 4).getLsbD (0 : CoreId).val = true := by decide
  have hc0 := hR.2.1 0 h0en
  have hen0 : (phaseBFeedInputs inp bio0).coreEnabled.get 0 = true := by
    dsimp only [phaseBFeedInputs]
    rw [hR.1 0]
    decide
  obtain ⟨core', sh', _, _, hEx, htr, _⟩ :=
    phaseB_full_exec (sh₀ := (phaseBFeedInputs inp bio0).shared)
      hkL hrL hdL hzL hk1 hklt hdlt hc0.2.1 hc0.2.2.1 hc0.1 hR.2.2.2.2.2.2
      rfl rfl rfl rfl clks hclksLen
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [List.length_map] at hk
    rw [← List.map_take]
    have hrun := runTrace_coreStep0_eq (phaseBFeedInputs inp bio0) hen0 (clks.take k)
    dsimp only [phaseBFeedInputs] at hrun ⊢
    rw [hrun]
    exact hEx.extMem_all k hk
  · generalize phaseBTotalPcs.length = n at hclksLen ⊢
    apply List.ext_getElem
    · rw [systemStatusTrace_coreStep0_length, List.length_ofFn, hclksLen]
    · intro k hk1' hk2'
      rw [systemStatusTrace_coreStep0_length] at hk1'
      rw [systemStatusTrace_coreStep0_getElem _ hen0 _ k hk1', List.getElem_ofFn]
      have hst := hEx.status_all k hk1'
      have hc0Eq : (phaseBFeedInputs inp bio0).cores.get 0 = bio0.cores.get 0 := rfl
      dsimp only
      rw [hc0Eq, hst]
      by_cases hlast : k + 1 = n
      · have htakeAll : clks.take (k + 1) = clks := List.take_of_length_le (by omega)
        rw [htakeAll, hEx.io.run_eq, htr]
        simp only [hlast, ↓reduceIte]
      · have hlt : k + 1 < clks.length := by omega
        have hnt := (hEx.io.prefix_safe (k + 1) hlt).1
        simp only [hnt, hlast, Bool.false_eq_true, ↓reduceIte]

/-- **Headline 5 (`p256_phaseB_constant_time`, ZERO Kraken types):**
Full `(pc, memAccess, status)` + private-SRAM constant-time theorem:
- `ImemRam.qImemRam_obs_irrelevant`: zero address-dependent timing on Core 0's single-cycle
  private `RAM_SP_1024_32`,
- Identical step count and `corePcTrace` on ALL 4 cores across ANY two valid secret inputs
  `(inp₁, inp₂)`,
- Identical per-step `systemStatusTrace` (`Option StepStatus`) at EVERY step, and
- Zero external memory/bus accesses (`extMem` strictly unchanged at EVERY prefix `0..evs.length`;
  100% of memory accesses stay inside Core 0's private timing-irrelevant `qImemRam`). -/
theorem p256_phaseB_constant_time {inp₁ inp₂ : PhaseBInput} {bio0 : BioSystem}
    (hI1 : phaseBValidInp inp₁) (hI2 : phaseBValidInp inp₂)
    (hR : CryptoBioReadyState 1#4 PhaseBImemLoaded bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (phaseBFeedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (phaseBFeedInputs inp₂ bio0) bioDone₂ ∧
      SingleCoreDone bioDone₁ ∧ SingleCoreDone bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (phaseBFeedInputs inp₁ bio0) evs =
          corePcTrace cid (phaseBFeedInputs inp₂ bio0) evs) ∧
      systemStatusTrace (phaseBFeedInputs inp₁ bio0) evs =
        systemStatusTrace (phaseBFeedInputs inp₂ bio0) evs ∧
      (∀ k, k ≤ evs.length →
        (runTrace (phaseBFeedInputs inp₁ bio0) (evs.take k)).shared.extMem = bio0.shared.extMem) ∧
      (∀ k, k ≤ evs.length →
        (runTrace (phaseBFeedInputs inp₂ bio0) (evs.take k)).shared.extMem =
          bio0.shared.extMem) := by
  obtain ⟨bioDone₁, hExec1, hDone1⟩ := p256_phaseB_kahnSpec.plan_exec inp₁ bio0 hI1 hR
  obtain ⟨bioDone₂, hExec2, hDone2⟩ := p256_phaseB_kahnSpec.plan_exec inp₂ bio0 hI2 hR
  have hEvsEq : kahnPlanEvs p256_phaseB_kahnSpec.plan =
      phaseBPlanSeg.clks.map fun clk => BioEvent.coreStep 0 clk := by
    rw [show p256_phaseB_kahnSpec.plan = [phaseBPlanSeg] from rfl, kahnPlanEvs_cons,
      kahnPlanEvs_nil, List.append_nil]
    rfl
  have hclksLen : phaseBPlanSeg.clks.length = phaseBTotalPcs.length := by
    dsimp only [phaseBPlanSeg]
    generalize phaseBTotalPcs.length = n
    exact List.length_replicate
  have h1 := phaseB_ct_status_and_extMem hI1 hR phaseBPlanSeg.clks hclksLen
  have h2 := phaseB_ct_status_and_extMem hI2 hR phaseBPlanSeg.clks hclksLen
  refine ⟨qImemRam_obs_irrelevant, kahnPlanEvs p256_phaseB_kahnSpec.plan, bioDone₁, bioDone₂,
    fun ev hm => by
      obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep p256_phaseB_kahnSpec.plan ev hm
      trivial,
    hExec1.toBioSystemSteps, hExec2.toBioSystemSteps, hDone1, hDone2,
    hExec1.pcTrace_eq hExec2 (fun _ => rfl),
    by rw [hEvsEq, h1.2, h2.2],
    by
      rw [hEvsEq]
      exact h1.1,
    by
      rw [hEvsEq]
      exact h2.1⟩

/-! ## 4. Headlines 6–7: Fabricated `1,202`-FF Quartz `qPicoRv32` Streaming RTL Lifts -/

private theorem stepPrecondStream_of_trapped {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} (htr : c.trapped = true) :
    StepPrecondStream cid c sh env := by
  unfold StepPrecondStream StepPrecond
  simp [htr]

private theorem phaseB_noQuantaRdAt_pc0 {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems) :
    NoQuantaRdAt 0 sh 0#32 := by
  have hchk : checkNoQuantaWord (phaseBLatchedAt 0) = true := by decide
  have hword : picoLatchedWord 0 sh 0#32 = phaseBLatchedAt 0 := by
    have h0 := phaseBWordFast_eq_imem him (idx := 0) (by decide)
    have htop : ((0#32 : BitVec 32) &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by decide
    have hidx : ((0#32 : BitVec 32) &&& ~~~3#32).extractLsb' 2 10 = 0#10 := by decide
    have hrw0 : bioReadWord32 0 sh 0#32 = phaseBWordFast 0 := by
      unfold bioReadWord32 routeAddr
      dsimp only
      rw [htop, hidx]
      exact h0
    have hlo : bioFetchHalf 0 sh 0#32 = phaseBHalfFast 0 := by
      unfold bioFetchHalf bioReadHalf
      rw [hrw0]
      simpa using (phaseBWordFast_extract_half (off := 0) (by decide))
    have hhi : bioReadHalf 0 sh 2#32 = phaseBHalfFast 1 := by
      have htop2 : ((2#32 : BitVec 32) &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by decide
      have hidx2 : ((2#32 : BitVec 32) &&& ~~~3#32).extractLsb' 2 10 = 0#10 := by decide
      have hrw2 : bioReadWord32 0 sh 2#32 = phaseBWordFast 0 := by
        unfold bioReadWord32 routeAddr
        dsimp only
        rw [htop2, hidx2]
        exact h0
      unfold bioReadHalf
      rw [hrw2]
      simpa using (phaseBWordFast_extract_half (off := 2) (by decide))
    unfold picoLatchedWord phaseBLatchedAt
    simp only [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, show (0 : Nat) % 4 ≥ 2 ↔ False by decide, decide_false]
    unfold bioFetchWord32 phaseBFetch32Fast
    rw [show (0#32 : BitVec 32) + 2#32 = 2#32 by decide, hhi,
      show bioReadHalf 0 sh 0#32 = bioFetchHalf 0 sh 0#32 from rfl, hlo]
  unfold NoQuantaRdAt
  rw [hword]
  exact noQuantaRdWord_of_check hchk

/-- **Headline 6 (`p256_phaseB_qPicoRv32_end_to_end`, ZERO Kraken types, ZERO `hPre` assumption):**
Lifts `p256_1core_phase_b_ecdsa` directly onto the fabricated `1,202`-FF Quartz `qPicoRv32` model
under arbitrary `BusLive readys` wait states and arbitrary non-quantum per-cycle `envs`,
unconditionally discharging `StepPrecondStream` at every step via `PhaseBExec.precond_all`. -/
theorem p256_phaseB_qPicoRv32_end_to_end
    {inp : PhaseBInput} (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 0 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hInp : phaseBValidInp inp)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : PhaseBImemLoaded sh₀.imems)
    (hf0 : (sh₀.fifos.get 0).entries = inp.kWs)
    (hf1 : (sh₀.fifos.get 1).entries = inp.rWs)
    (hf2 : (sh₀.fifos.get 2).entries = inp.dWs)
    (hf3 : (sh₀.fifos.get 3).entries = inp.zWs) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ phaseBTotalPcs.length ∧
      stepEnvs.length = phaseBTotalPcs.length ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 c₀ sh₀ stepEnvs
      runPicoCoreStream 0 q₀ sh₀ envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      PhaseBImemLoaded sh'.imems ∧
      c'.trapped = true ∧ c'.pc = 0x0eca#32 ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = phaseBExpectedOut inp ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  rcases hInp with ⟨hkL, hrL, hdL, hzL, hk1, hklt, hdlt⟩
  let Inv (c : BioCoreState) (sh : BioSharedState) : Prop :=
    ∃ clks : List (BitVec 30), clks.length ≤ phaseBTotalPcs.length ∧
      bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs clks) = (c, sh)
  let Post (c' : BioCoreState) (sh' : BioSharedState) : Prop :=
    PhaseBImemLoaded sh'.imems ∧ c'.trapped = true ∧ c'.pc = 0x0eca#32 ∧
    (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
    (sh'.fifos.get 2).entries = phaseBExpectedOut inp ∧ (sh'.fifos.get 3).entries.length = 1
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 0 c sh (envs t) := by
    rintro c sh t ⟨clks, hle, hrun⟩
    let clksFull := clks ++ List.replicate (phaseBTotalPcs.length - clks.length) 0#30
    have hfullLen : clksFull.length = phaseBTotalPcs.length := by
      simp [clksFull]
      omega
    have htake : clksFull.take clks.length = clks := by
      simp only [clksFull, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    obtain ⟨c', sh', _, _, hEx, htr, _⟩ :=
      phaseB_full_exec hkL hrL hdL hzL hk1 hklt hdlt hnt hnp hpc him hf0 hf1 hf2 hf3
        clksFull hfullLen
    by_cases hlt : clks.length < phaseBTotalPcs.length
    · have hp := hEx.precond_all clks.length (by omega) (envs t)
      rw [htake, hrun] at hp
      exact hp
    · have hlenEq : clks.length = phaseBTotalPcs.length := by omega
      have hfullEq : clksFull = clks := by simp [clksFull, hlenEq]
      have hEq : (c, sh) = (c', sh') := hrun.symm.trans (hfullEq ▸ hEx.io.run_eq)
      have hcEq : c = c' := congrArg Prod.fst hEq
      exact stepPrecondStream_of_trapped (hcEq ▸ htr)
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 0 c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨clks, hle, hrun⟩
    have hq : (envs tWb).quantum = false := hNoQEnv tWb
    by_cases hlt : clks.length < phaseBTotalPcs.length
    · dsimp only
      rcases hst : stepCore 0 c sh
          { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } with ⟨c', sh', _⟩
      refine ⟨clks ++ [(envs tRd).clkCount], (by
        simp
        omega), ?_⟩
      rw [show nonQuantumEnvs (clks ++ [(envs tRd).clkCount]) =
          nonQuantumEnvs clks ++ [{ clkCount := (envs tRd).clkCount, quantum := false }] by
          simp [nonQuantumEnvs], bioCoreSteps_append, hrun]
      dsimp only [bioCoreSteps]
      rw [hq] at hst
      rw [hst]
    · have hlenEq : clks.length = phaseBTotalPcs.length := by omega
      obtain ⟨c', sh', _, _, hEx, htr, _⟩ :=
        phaseB_full_exec hkL hrL hdL hzL hk1 hklt hdlt hnt hnp hpc him hf0 hf1 hf2 hf3
          clks hlenEq
      have hcEq : c = c' := congrArg Prod.fst (hrun.symm.trans hEx.io.run_eq)
      have hcTr : c.trapped = true := hcEq ▸ htr
      have hst : stepCore 0 c sh { clkCount := (envs tRd).clkCount, quantum :=
        (envs tWb).quantum } =
          (c, sh, .blocked .trapped) := by simp [stepCore, hcTr]
      dsimp only
      rw [hst]
      exact ⟨clks, hle, hrun⟩
  have hExec : ∀ clks : List (BitVec 30), clks.length = phaseBTotalPcs.length →
      ∃ c' sh' ops pcs, CoreIoExec 0 c₀ sh₀ clks c' sh' ops pcs ∧ Post c' sh' := by
    intro clks hlen
    obtain ⟨c', sh', ops, hIo, him', htr, hpc', hf0', hf1', hf2', _, _, hf3'⟩ :=
      p256_phaseB_bioCoreExec ⟨hkL, hrL, hdL, hzL, hk1, hklt, hdlt⟩
        hnt hnp hpc him hf0 hf1 hf2 hf3 clks hlen
    exact ⟨c', sh', ops, phaseBTotalPcs, hIo, him', htr, hpc', hf0', hf1', hf2', (by
      rw [hf3']
      rfl)⟩
  exact coreIoExec_to_qPicoRv32 0 q₀ c₀ sh₀ envs readys t0 phaseBTotalPcs.length
    hlive hrel hNoQEnv Inv Post ⟨[], Nat.zero_le _, rfl⟩ hInvPre hInvNext hExec

/-- **Headline 7 (`p256_phaseB_qPicoRv32_from_reset`, ZERO Kraken types, ZERO `hPre`/`hnqrPc0`):**
From-reset (`rstInp.resetn = 0#1`) lift of `p256_1core_phase_b_ecdsa` onto the fabricated
`1,202`-FF Quartz `qPicoRv32.stepFn` (`1 + K` cycles), unconditionally discharging BOTH
`NoQuantaRdAt 0 sh₀ 0#32` and `StepPrecondStream`. -/
theorem p256_phaseB_qPicoRv32_from_reset
    {inp : PhaseBInput} (q0 : PicoRv32State) (core0 : BioCoreState) (sh₀ : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hInp : phaseBValidInp inp)
    (him : PhaseBImemLoaded sh₀.imems)
    (hf0 : (sh₀.fifos.get 0).entries = inp.kWs)
    (hf1 : (sh₀.fifos.get 1).entries = inp.rWs)
    (hf2 : (sh₀.fifos.get 2).entries = inp.dWs)
    (hf3 : (sh₀.fifos.get 3).entries = inp.zWs) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ phaseBTotalPcs.length ∧
      stepEnvs.length = phaseBTotalPcs.length ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 (BioCoreState.reset core0) sh₀ stepEnvs
      runPicoCoreStream 0 qRst sh₀ envs readys t0 (1 + K) = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      PhaseBImemLoaded sh'.imems ∧
      c'.trapped = true ∧ c'.pc = 0x0eca#32 ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = phaseBExpectedOut inp ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  intro qRst
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 0 q0 core0 sh₀ (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst (phaseB_noQuantaRdAt_pc0 him)
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel', hpost⟩ :=
    p256_phaseB_qPicoRv32_end_to_end qPost (BioCoreState.reset core0) sh₀ envs readys (t0 + 1)
      hlive hRel1 hNoQEnv hInp rfl rfl rfl him hf0 hf1 hf2 hf3
  have hRunAll : runPicoCoreStream 0 qRst sh₀ envs readys t0 (1 + K) =
      runPicoCoreStream 0 qPost sh₀ envs readys (t0 + 1) K := by
    rw [runPicoCoreStream_add]
    change runPicoCoreStream 0 (stepPicoCore 0 qRst sh₀ (envs t0) (readys t0)).1
      (stepPicoCore 0 qRst sh₀ (envs t0) (readys t0)).2 envs readys (t0 + 1) K = _
    rw [hStep1]
  exact ⟨K, stepEnvs, q', hK, hlen, halign, hRunAll.trans hrun, hrel', hpost⟩

/-! ## 5. Headline 8: Concrete Non-Vacuity Witness -/

/-- Concrete `Imem` populated with all 959 words of `p256_1core_phase_b_ecdsa`. -/
def phaseBConcreteImem : Imem :=
  ⟨(imemWordsOfImage p256_1core_phase_b_ecdsa).zipIdx.map fun (w, i) => (BitVec.ofNat 10 i, w)⟩

private theorem lookup_zipIdx_bv10 : ∀ (ws : List (BitVec 32)) (base i : Nat),
    base + ws.length ≤ 1024 → (hi : i < ws.length) →
    List.lookup (BitVec.ofNat 10 (base + i))
      ((ws.zipIdx base).map fun (w, j) => (BitVec.ofNat 10 j, w)) = some ws[i]
  | [], _, _, _, hi => nomatch hi
  | w :: rest, base, i, hfit, hi => by
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    cases i with
    | zero =>
      simp only [Nat.add_zero, beq_self_eq_true, List.getElem_cons_zero]
    | succ i' =>
      have hne : (BitVec.ofNat 10 (base + (i' + 1)) == BitVec.ofNat 10 base) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, List.length_cons] at hn hfit hi
        omega
      rw [hne, show base + (i' + 1) = (base + 1) + i' by omega]
      exact lookup_zipIdx_bv10 rest (base + 1) i' (by
        simp at hfit
        omega) (by
          simp at hi
          omega)

/-- Concrete `BioSystem` satisfying `CryptoBioReadyState 1#4 PhaseBImemLoaded`. -/
def phaseBConcreteReadyBio : BioSystem :=
  { cores := Vec4.mk {} {} {} {}
    coreEnabled := Vec4.mk true false false false
    shared := { imems := Vec4.mk phaseBConcreteImem {} {} {} } }

/-- Concrete valid input `(k = 1, r = 1, d = 1, z = 1)` with expected output `s = 2`. -/
def phaseBConcreteInput : PhaseBInput :=
  { kWs := words8OfNat 1, rWs := words8OfNat 1, dWs := words8OfNat 1, zWs := words8OfNat 1 }

/-- **Headline 8 (`p256_phaseB_non_vacuity`, ZERO Kraken types):**
Concrete non-vacuity witness certifying that the preconditions of every headline theorem above
(`phaseBValidInp` and `CryptoBioReadyState 1#4 PhaseBImemLoaded`) are jointly satisfiable, with
concrete expected ECDSA scalar `evalWords32 (phaseBExpectedOut phaseBConcreteInput) = 2`. -/
theorem p256_phaseB_non_vacuity :
    phaseBValidInp phaseBConcreteInput ∧
    CryptoBioReadyState 1#4 PhaseBImemLoaded phaseBConcreteReadyBio ∧
    evalWords32 (phaseBExpectedOut phaseBConcreteInput) = 2 := by
  have h1 : evalWords32 (words8OfNat 1) = 1 := evalWords32_words8OfNat (by decide)
  have hInp : phaseBValidInp phaseBConcreteInput :=
    ⟨words8OfNat_length 1, words8OfNat_length 1, words8OfNat_length 1, words8OfNat_length 1,
     by
       dsimp only [phaseBConcreteInput]
       rw [h1]
       decide,
     by
       dsimp only [phaseBConcreteInput]
       rw [h1]
       decide,
     by
       dsimp only [phaseBConcreteInput]
       rw [h1]
       decide⟩
  have hIm : PhaseBImemLoaded phaseBConcreteReadyBio.shared.imems := by
    intro i hi
    have hlen : (imemWordsOfImage p256_1core_phase_b_ecdsa).length = 959 := phaseB_imemWords_len
    change (phaseBConcreteImem).readWord (BitVec.ofNat 10 i) = _
    unfold WordMem.readWord phaseBConcreteImem
    have hlu := lookup_zipIdx_bv10 (imemWordsOfImage p256_1core_phase_b_ecdsa) 0 i
      (by omega) hi
    simp only [Nat.zero_add] at hlu
    rw [hlu]
  have h14 : ∀ c : CoreId, (1#4 : BitVec 4).getLsbD c.val = (c.val == 0) := by decide
  have hReady : CryptoBioReadyState 1#4 PhaseBImemLoaded phaseBConcreteReadyBio := by
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, hIm⟩
    · intro c
      rw [h14 c]
      rcases c with ⟨i, hi⟩
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · intro c hc
      rw [h14 c] at hc
      rcases c with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | 1, _ | 2, _ | 3, _ => simp at hc
    · intro c hc
      rw [h14 c] at hc
      rcases c with ⟨i, hi⟩
      match i, hi with
      | 0, _ => simp at hc
      | 1, _ | 2, _ | 3, _ => rfl
    · intro f
      rcases f with ⟨i, hi⟩
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hInv1 : ∀ a : Nat, a = 1 → BoringSsl.Ref.ordInv a = 1 := by
    intro a ha
    unfold BoringSsl.Ref.ordInv
    rw [ha, Nat.one_pow]
    exact Nat.mod_eq_of_lt (by decide)
  have hSpec2 : ecdsaP256PhaseBSpec 1 1 1 1 = 2 := by
    dsimp only [ecdsaP256PhaseBSpec]
    rw [hInv1 1 rfl]
    decide
  have hOut : evalWords32 (phaseBExpectedOut phaseBConcreteInput) = 2 := by
    dsimp only [phaseBExpectedOut, phaseBConcreteInput]
    rw [h1, hSpec2]
    exact evalWords32_words8OfNat (by decide)
  exact ⟨hInp, hReady, hOut⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
