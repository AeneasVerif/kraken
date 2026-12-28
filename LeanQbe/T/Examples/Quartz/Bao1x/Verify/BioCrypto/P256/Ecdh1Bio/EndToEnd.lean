/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsEcdh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.P256JacBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.StepCounts
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# End-to-End 1-BIO NIST P-256 ECDH Verification (`P256.Ecdh1Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for the shipped zero-overlay Baochip-1x
1-BIO NIST P-256 ECDH firmware binary **`p256_ecdh_1core`**:
1. **`p256_ecdh_1core_blep001_cert`**: strict `BLEP-001` errata freedom & 4 KiB SRAM fit.
2. **`p256_ecdh_1core_bioCore_exec`**: exact `BioIsa.bioCoreSteps` execution on Core 0 from
   `pc = 0#32` to clean halt trap at `pc = 0x0264#32` (`3,369,585` steps), draining `(k, Px, Py)`
   from `FIFO0..2`, emitting canonical `x(k · P) = (p256ScalarMul k Px Py).1 < p256` (8 LE words)
   to `FIFO2` and exact 30-bit hardware cycle delta `(clk[3369578] - clk[3]).zeroExtend 32` to
   `FIFO3`, preserving `ImemMatchesImage` and all non-FIFO shared state.
3. **`p256_ecdh_1core_dh_symmetry`**: pure Diffie-Hellman shared-secret agreement corollary
   (`a · (b · P) = b · (a · P)`) between Alice's and Bob's `p256_ecdh_1core` outputs.
4. **`p256_ecdh_1core_bioContract`**: full `VexPerspective.BioCryptoOpContract` over
   `BioSystem` (arbitrary non-host interleaving safety, IMEM preservation, zero pre-done traps,
   constructive reachability, and timing-only constant-time).
5. **`p256_ecdh_1core_safely`** & **`p256_ecdh_1core_fair_terminates`**: `Safely` safety +
   real countdown-rank (`3369585 - core0StepsTaken evs i`) `LiveRank` fair termination driven by
   per-core scheduler fairness `CoreFair evs 0` under arbitrary interleaving.
6. **`p256_ecdh_1core_full_obs_ct_core`** & **`p256_ecdh_1core_full_obs_ct_system`**:
   full zero-Kraken-TCB constant-time erasure of `Kraken.RISCV.CT` `CtProfile.bao1x` `LeakTrace`
   establishing secret-independent `(pc, memAccess, status)` (`BioObsStep` — instruction PC,
   data-memory load/store effective address & byte width, and step status) across all 3,369,585
   steps, all 4 BIO cores, and all arbitrary non-host `IsCryptoEnvBioEvent` interleavings; plus
   **`p256_ecdh_1core_timing_ct_and_sram`** pairing `corePcTrace` equality with `qImemRam`'s
   ATPG observability-mux wrapper-flop irrelevance (`ImemRam.qImemRam_obs_irrelevant`).
7. **`p256_ecdh_1core_qPicoRv32`**: direct fabricated `1,202`-FF Quartz `qPicoRv32`
   (`runPicoCoreStream` + `CoreBoundaryRel`) lift under arbitrary `BusLive readys` wait states.
8. **`p256_ecdh_1core_init_exists`**: constructive non-vacuity witness instantiating
   `EcdhValidInput` (at NIST P-256 generator `G`), `CryptoBioReadyState 1#4 EcdhImemOk`, and
   `CoreBoundaryRel`.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported signature (`StepCounts` / `DriverFinalize` are imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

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

/-! ## 1. Zero-Kraken-TCB Architectural Spec Definitions -/

/-- Exact total instruction step count of `p256_ecdh_1core` (`pc = 0#32` to halt `0x0264`). -/
def ecdhFullStepCount : Nat := 3369585

/-- Exact step index of the start hardware cycle counter read (`0x000a`). -/
def ecdhClkStartStep : Nat := 3

/-- Exact step index of the end hardware cycle counter read (`0x0258`). -/
def ecdhClkEndStep : Nat := 3369578

/-- Core 0 IMEM holds every 32-bit word of `p256_ecdh_1core` (zero-Kraken-TCB alias). -/
abbrev EcdhImemOk (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_ecdh_1core

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
def ecdhWordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * ecdhWordsVal ws

/-- Little-endian `n`-word 32-bit encoding of a natural number `x`. -/
def ecdhNatToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: ecdhNatToWords32 n (x / 2 ^ 32)

/-- Input tuple `(k, Px, Py)` for `p256_ecdh_1core` (8 LE 32-bit words each). -/
abbrev EcdhInput :=
  List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

/-- Valid NIST P-256 ECDH input: 8 LE words each, `k < n256`, on-curve point `(Px, Py)` of
subgroup order `n256`. -/
def EcdhValidInput (inp : EcdhInput) : Prop :=
  inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.length = 8 ∧
  ecdhWordsVal inp.1 < n256 ∧
  (AffPt.pt (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)).onCurve ∧
  affScalarMul n256 (.pt (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)) = .inf

/-- Host FIFO input feeder for `p256_ecdh_1core`:
`k → FIFO0`, `Px → FIFO1`, `Py → FIFO2` (`FIFO3` remains empty). -/
def feedEcdhInputs (inp : EcdhInput) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords
    (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inp.1) ⟨1, by decide⟩ inp.2.1)
    ⟨2, by decide⟩ inp.2.2

/-- Exact canonical 8-word output `x(k · P) = (p256ScalarMul k Px Py).1` pushed to `FIFO2`. -/
noncomputable def ecdhExpectedOut (inp : EcdhInput) : List (BitVec 32) :=
  ecdhNatToWords32 8
    (p256ScalarMul (ecdhWordsVal inp.1) (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)).1

theorem ecdhNatToWords32_length (n x : Nat) : (ecdhNatToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [ecdhNatToWords32, ih]

theorem ecdhExpectedOut_length (inp : EcdhInput) : (ecdhExpectedOut inp).length = 8 :=
  ecdhNatToWords32_length 8 _

theorem ecdhWordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    ecdhWordsVal (ecdhNatToWords32 n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [ecdhNatToWords32, ecdhWordsVal]
    omega
  | succ k ih =>
    simp only [ecdhNatToWords32, ecdhWordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have hdiv : x / 2 ^ 32 < 2 ^ (32 * k) := by omega
    rw [ih (x / 2 ^ 32) hdiv]
    omega

theorem ecdhWordsVal_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → ecdhWordsVal xs = ecdhWordsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [ecdhWordsVal] at heq
    have hx := x.isLt
    have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    have htl : ecdhWordsVal xs = ecdhWordsVal ys := by omega
    rw [hxy, ecdhWordsVal_inj (Nat.succ.inj hlen) htl]

theorem ecdhWords8_eq_natToWords32 {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < p256) (hval : ecdhWordsVal ws = x) :
    ws = ecdhNatToWords32 8 x := by
  have hlt256 : x < 2 ^ (32 * 8) := Nat.lt_trans hx p256_lt_pow256
  exact ecdhWordsVal_inj (hlen.trans (ecdhNatToWords32_length 8 x).symm)
    (hval.trans (ecdhWordsVal_natToWords32 8 x hlt256).symm)

/-! ## 2. Headline 1: Static `BLEP-001` Errata Freedom & 4 KiB SRAM Fit -/

/-- **Headline 1 (`p256_ecdh_1core_blep001_cert`, ZERO Kraken TCB):**
The exact linked `p256_ecdh_1core` firmware binary passes Tier-2 `BioIsa.checkBioHalfwords`,
strict `BLEP-001` raw errata validation (`checkBlep001RawHalfwords`: zero `BUG1`/`EXT-rs1`,
`BUG2`, `PHANTOM-X30`, `C-BUG2`, `BUG3`, `FENCE`), zero inline pools, exact `.text`/`.rodata`
lengths, word alignment, and fits inside 4 KiB BIO SRAM (`imageBytes + peakStackBytes ≤ 4096`). -/
theorem p256_ecdh_1core_blep001_cert :
    checkBioHalfwords p256_ecdh_1core.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_ecdh_1core.execHalfwords = true ∧
    p256_ecdh_1core.textRegions.all checkP256TextRegion = true ∧
    p256_ecdh_1core.textHalfwords.length * 2 = p256_ecdh_1core.textBytes ∧
    p256_ecdh_1core.rodataWords.length * 4 =
      ((p256_ecdh_1core.rodataBytes + 3) / 4) * 4 ∧
    p256_ecdh_1core.imageBytes + p256_ecdh_1core.peakStackBytes ≤ 4096 ∧
    p256_ecdh_1core.rodataBase % 4 = 0 ∧
    p256_ecdh_1core.imageBytes % 4 = 0 :=
  checkP256CryptoImage_sound p256_ecdh_1core p256_ecdh_1core_cert

end

/-! ## 3. Private Bridges from `DriverFinalize` to Zero-Kraken `BioSystem` & `qPicoRv32` -/

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem ecdhWordsVal_eq_evalWords32 (ws : List (BitVec 32)) :
    ecdhWordsVal ws = evalWords32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [ecdhWordsVal, evalWords32_cons, ih]

private theorem fe8_toList_length (x : Subr.Fe8) : x.toList.length = 8 := by
  rcases x with ⟨_, _, _, _, _, _, _, _⟩
  rfl

private theorem fe8_val_eq_ecdhWordsVal (x : Subr.Fe8) : x.val = ecdhWordsVal x.toList := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  unfold Subr.Fe8.val Subr.Fe8.toList
  simp only [ecdhWordsVal]
  omega

private theorem hostPushFifoWords_filter_ext_eq (bio : BioSystem) (fid : FifoId)
    (ws : List (BitVec 32)) :
    (hostPushFifoWords bio fid ws).shared.filter = bio.shared.filter ∧
    (hostPushFifoWords bio fid ws).shared.extMem = bio.shared.extMem := by
  induction ws generalizing bio with
  | nil => exact ⟨rfl, rfl⟩
  | cons w rest ih =>
    have h1 : (hostPushFifo bio fid w).shared.filter = bio.shared.filter ∧
        (hostPushFifo bio fid w).shared.extMem = bio.shared.extMem := ⟨rfl, rfl⟩
    exact ⟨(ih _).1.trans h1.1, (ih _).2.trans h1.2⟩

private theorem feedEcdhInputs_spec {inp : EcdhInput} {bio0 : BioSystem}
    (hI : EcdhValidInput inp) (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0) :
    let bio := feedEcdhInputs inp bio0
    (bio.shared.fifos.get 0).entries = inp.1 ∧
    (bio.shared.fifos.get 1).entries = inp.2.1 ∧
    (bio.shared.fifos.get 2).entries = inp.2.2 ∧
    (bio.shared.fifos.get 3).entries = [] ∧
    bio.cores = bio0.cores ∧ bio.coreEnabled = bio0.coreEnabled ∧
    bio.shared.imems = bio0.shared.imems ∧
    bio.shared.filter = bio0.shared.filter ∧
    bio.shared.extMem = bio0.shared.extMem := by
  have hE := hR.2.2.2.1
  have h0 := hostPushFifoWords_entries bio0 0 inp.1 (by rw [hE 0, hI.1]; decide)
  let b1 := hostPushFifoWords bio0 0 inp.1
  have h1 := hostPushFifoWords_entries b1 1 inp.2.1
    (by rw [h0.2.1 1 (by decide), hE 1, hI.2.1]; decide)
  let b2 := hostPushFifoWords b1 1 inp.2.1
  have h2 := hostPushFifoWords_entries b2 2 inp.2.2
    (by rw [h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2, hI.2.2.1]; decide)
  have hf0 := hostPushFifoWords_filter_ext_eq bio0 0 inp.1
  have hf1 := hostPushFifoWords_filter_ext_eq b1 1 inp.2.1
  have hf2 := hostPushFifoWords_filter_ext_eq b2 2 inp.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 0).entries = inp.1
    rw [h2.2.1 0 (by decide), h1.2.1 0 (by decide), h0.1, hE 0]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 1).entries = inp.2.1
    rw [h2.2.1 1 (by decide), h1.1, h0.2.1 1 (by decide), hE 1]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 2).entries = inp.2.2
    rw [h2.1, h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 3).entries = []
    rw [h2.2.1 3 (by decide), h1.2.1 3 (by decide), h0.2.1 3 (by decide), hE 3]
  · exact h2.2.2.1.trans (h1.2.2.1.trans h0.2.2.1)
  · exact h2.2.2.2.1.trans (h1.2.2.2.1.trans h0.2.2.2.1)
  · exact h2.2.2.2.2.trans (h1.2.2.2.2.trans h0.2.2.2.2)
  · exact hf2.1.trans (hf1.1.trans hf0.1)
  · exact hf2.2.trans (hf1.2.trans hf0.2)

private theorem stepSystem_core0_trapped_eq (sys : BioSystem) (clk : BitVec 30)
    (htr : (sys.cores.get 0).trapped = true) :
    (stepSystem sys (.coreStep 0 clk)).1 = sys := by
  unfold stepSystem
  cases hen : sys.coreEnabled.get 0
  · simp [hen]
  · simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [stepCore_trapped_idempotent 0 (sys.cores.get 0) sys.shared _ htr]
    cases sys
    simp [vec4_set_get_same]

private theorem runTrace_core0_trapped_eq (sys : BioSystem) (clks : List (BitVec 30))
    (htr : (sys.cores.get 0).trapped = true) :
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) = sys := by
  induction clks with
  | nil => rfl
  | cons clk rest ih =>
    simp only [List.map_cons, runTrace, List.foldl_cons]
    rw [stepSystem_core0_trapped_eq sys clk htr]
    exact ih

private theorem runTrace_core0_eq_bioCoreSteps (sys : BioSystem) (clks : List (BitVec 30))
    (hen : sys.coreEnabled.get 0 = true) :
    let (c', sh') := bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs clks)
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) =
      { sys with cores := sys.cores.set 0 c', shared := sh' } :=
  (bioSystemSteps_eq_runTrace (bioSystemSteps_coreRun_lift sys 0 clks hen)).symm

private theorem bioCoreObsTrace_append_steps' (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (es₁ es₂ : List BioCoreEnv) :
    let (c₁, sh₁) := bioCoreSteps cid c sh es₁
    bioCoreObsTrace cid c sh (es₁ ++ es₂) =
      bioCoreObsTrace cid c sh es₁ ++ bioCoreObsTrace cid c₁ sh₁ es₂ := by
  induction es₁ generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreObsTrace, bioCoreSteps]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact congrArg _ (ih c' sh')

private theorem ecdh_core0_full_exec_valid {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {inp : EcdhInput} {clks : List (BitVec 30)}
    (hI : EcdhValidInput inp)
    (hL : clks.length = ecdhFullPcs.length)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : EcdhImemOk sh₀.imems)
    (hf0 : (sh₀.fifos.get 0).entries = inp.1) (hf1 : (sh₀.fifos.get 1).entries = inp.2.1)
    (hf2 : (sh₀.fifos.get 2).entries = inp.2.2) (hf3 : (sh₀.fifos.get 3).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ops : List KrakenKit.BioIoOp),
      EcdhFullExec c₀ sh₀ clks c' sh' ops ecdhFullPcs ecdhFullObs ∧
      c'.trapped = true ∧ c'.pc = 0x0264#32 ∧ EcdhImemOk sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = ecdhExpectedOut inp ∧
      (p256ScalarMul (ecdhWordsVal inp.1) (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)).1 < p256 ∧
      (sh'.fifos.get 3).entries =
        [(clks.getD ecdhClkEndStep 0#30 - clks.getD ecdhClkStartStep 0#30).zeroExtend 32] ∧
      sh'.gpio = sh₀.gpio ∧ sh'.eventBits = sh₀.eventBits ∧
      sh'.fifoEvents = sh₀.fifoEvents ∧ sh'.filter = sh₀.filter ∧ sh'.irqCfg = sh₀.irqCfg := by
  have hk : KrakenKit.evalWords32 inp.1 < n256 := by
    rw [← ecdhWordsVal_eq_evalWords32]
    exact hI.2.2.2.1
  have hP : (AffPt.pt (KrakenKit.evalWords32 inp.2.1)
      (KrakenKit.evalWords32 inp.2.2)).onCurve := by
    rw [← ecdhWordsVal_eq_evalWords32, ← ecdhWordsVal_eq_evalWords32]
    exact hI.2.2.2.2.1
  have hOrd : affScalarMul n256
      (.pt (KrakenKit.evalWords32 inp.2.1) (KrakenKit.evalWords32 inp.2.2)) = .inf := by
    rw [← ecdhWordsVal_eq_evalWords32, ← ecdhWordsVal_eq_evalWords32]
    exact hI.2.2.2.2.2
  obtain ⟨c', sh', ops, outFe, hEx, hTr, hPc', hIm', hF0', hF1', hF2', hOutEq, hOutLt, hF3',
      hg', hev', hfe', hfl', hir'⟩ :=
    ecdh_core0_full_exec hnt hnp hpc him hI.1 hI.2.1 hI.2.2.1 hk hP hOrd hf0 hf1 hf2 hf3 hL
  rw [← ecdhWordsVal_eq_evalWords32, ← ecdhWordsVal_eq_evalWords32,
      ← ecdhWordsVal_eq_evalWords32] at hOutEq
  have hOutWords : outFe.toList = ecdhExpectedOut inp :=
    ecdhWords8_eq_natToWords32 (fe8_toList_length outFe) (hOutEq ▸ hOutLt)
      ((fe8_val_eq_ecdhWordsVal outFe).symm.trans hOutEq)
  have hF3'' : (sh'.fifos.get 3).entries =
      [(clks.getD ecdhClkEndStep 0#30 - clks.getD ecdhClkStartStep 0#30).zeroExtend 32] := by
    rw [hF3', ecdhClkEndIdx_eq]
    rfl
  exact ⟨c', sh', ops, hEx, hTr, hPc', hIm', hF0', hF1', hF2'.trans hOutWords,
    hOutEq ▸ hOutLt, hF3'', hg', hev', hfe', hfl', hir'⟩

private theorem ecdh_core0_prefix_props {inp : EcdhInput} {bio0 : BioSystem}
    (hI : EcdhValidInput inp) (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0)
    (clks : List (BitVec 30)) :
    let s := runTrace (feedEcdhInputs inp bio0) (clks.map fun clk => BioEvent.coreStep 0 clk)
    EcdhImemOk s.shared.imems ∧
    (∀ c : CoreId, s.coreEnabled.get c = (1#4 : BitVec 4).getLsbD c.val) ∧
    (∀ c : CoreId, c ≠ 0 → (s.cores.get c).trapped = false) ∧
    NoQuantumAccess 0 (s.cores.get 0) s.shared ∧
    KrakenKit.BioCoreGpioIrrel 0 (s.cores.get 0) s.shared ∧
    (clks.length < ecdhFullStepCount → (s.cores.get 0).trapped = false) ∧
    (ecdhFullStepCount ≤ clks.length →
      (s.cores.get 0).trapped = true ∧
      (s.cores.get 0).pc = 0x0264#32 ∧
      (s.shared.fifos.get 2).entries = ecdhExpectedOut inp ∧
      (s.shared.fifos.get 3).entries.length = 1) ∧
    (∀ c : CoreId, c ≠ 0 → s.cores.get c = bio0.cores.get c) := by
  have hF := feedEcdhInputs_spec hI hR
  let b := feedEcdhInputs inp bio0
  have hEn0 : b.coreEnabled.get 0 = true := by
    rw [hF.2.2.2.2.2.1, hR.1 0]
    decide
  have hC0 := hR.2.1 0 (by decide)
  have hRun (cs : List (BitVec 30)) :
      runTrace b (cs.map fun clk => BioEvent.coreStep 0 clk) =
        { b with
          cores := b.cores.set 0 (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs cs)).1,
          shared := (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs cs)).2 } :=
    runTrace_core0_eq_bioCoreSteps b cs hEn0
  have hFull (full : List (BitVec 30)) (hL : full.length = ecdhFullPcs.length) :
      ∃ c' sh' ops,
        EcdhFullExec (b.cores.get 0) b.shared full c' sh' ops ecdhFullPcs ecdhFullObs ∧
        c'.trapped = true ∧ c'.pc = 0x0264#32 ∧ EcdhImemOk sh'.imems ∧
        (sh'.fifos.get 2).entries = ecdhExpectedOut inp ∧
        (sh'.fifos.get 3).entries.length = 1 := by
    obtain ⟨c', sh', ops, hEx, hTr, hPc', hIm', _, _, hF2', _, hF3', _⟩ :=
      ecdh_core0_full_exec_valid (c₀ := b.cores.get 0) (sh₀ := b.shared) hI hL
        (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2.1 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    exact ⟨c', sh', ops, hEx, hTr, hPc', hIm', hF2', by rw [hF3']; rfl⟩
  by_cases hlt : clks.length < ecdhFullStepCount
  · let full := clks ++ List.replicate (ecdhFullStepCount - clks.length) 0#30
    have hFL : full.length = ecdhFullPcs.length := by
      rw [List.length_append, List.length_replicate, ecdhFullPcs_length]
      dsimp only [ecdhFullStepCount] at hlt ⊢
      omega
    obtain ⟨_, _, _, hEx, _, _, _, _, _⟩ := hFull full hFL
    have htk : full.take clks.length = clks := by simp [full]
    have hImK := hEx.imem_at clks.length
      (by rw [hFL, ecdhFullPcs_length]; dsimp only [ecdhFullStepCount] at hlt; omega)
    have hSafeK := hEx.io.prefix_safe clks.length
      (by rw [hFL, ecdhFullPcs_length]; dsimp only [ecdhFullStepCount] at hlt; exact hlt)
    rw [htk] at hImK hSafeK
    dsimp only at hSafeK
    rw [hRun clks]
    refine ⟨hImK, fun c => by rw [hF.2.2.2.2.2.1, hR.1 c], fun c hne => ?_, ?_, ?_, fun _ => ?_,
      fun hge => absurd hlt (Nat.not_lt.mpr hge),
      fun c hne => by rw [Vec4.get_set_of_ne _ hne.symm, hF.2.2.2.2.1]⟩
    · rw [Vec4.get_set_of_ne _ hne.symm, hF.2.2.2.2.1]
      exact hR.2.2.1 c (by
        rcases c with ⟨n, hn⟩
        have : n = 1 ∨ n = 2 ∨ n = 3 := by
          have : n ≠ 0 := fun h => hne (Fin.ext h)
          omega
        rcases this with rfl | rfl | rfl <;> (dsimp only; decide))
    · rw [Vec4.get_set_same]
      exact hSafeK.2.1
    · rw [Vec4.get_set_same]
      exact hSafeK.2.2
    · rw [Vec4.get_set_same]
      exact hSafeK.1
  · have hge : ecdhFullStepCount ≤ clks.length := Nat.le_of_not_lt hlt
    let pre := clks.take ecdhFullStepCount
    let suf := clks.drop ecdhFullStepCount
    have hPreL : pre.length = ecdhFullPcs.length := by
      rw [List.length_take, ecdhFullPcs_length]
      dsimp only [ecdhFullStepCount] at hge ⊢
      omega
    obtain ⟨c', sh', _, hEx, hTr, hPc', hIm', hF2', hF3'⟩ := hFull pre hPreL
    have hEqPre : runTrace b (pre.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 c', shared := sh' } := by
      rw [hRun pre, hEx.io.run_eq]
    have hEqAll : runTrace b (clks.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 c', shared := sh' } := by
      have hSp : clks = pre ++ suf := (List.take_append_drop ecdhFullStepCount clks).symm
      rw [hSp, List.map_append]
      unfold runTrace
      rw [List.foldl_append]
      change runTrace (runTrace b (pre.map fun clk => BioEvent.coreStep 0 clk))
        (suf.map fun clk => BioEvent.coreStep 0 clk) = _
      rw [hEqPre]
      exact runTrace_core0_trapped_eq _ suf (by rw [Vec4.get_set_same]; exact hTr)
    rw [hEqAll]
    have hNoQTr : NoQuantumAccess 0 c' sh' := by
      unfold NoQuantumAccess isWaitingQuantum
      rw [stepCore_trapped_idempotent 0 c' sh' {} hTr]
    have hGpioTr : KrakenKit.BioCoreGpioIrrel 0 c' sh' := fun env g => by
      dsimp only
      rw [stepCore_trapped_idempotent 0 c' sh' env hTr,
        stepCore_trapped_idempotent 0 c' { sh' with gpio := g } env hTr]
    refine ⟨hIm', fun c => by rw [hF.2.2.2.2.2.1, hR.1 c], fun c hne => ?_, ?_, ?_,
      fun hlt' => absurd hlt' hlt, fun _ => ⟨?_, ?_, hF2', hF3'⟩,
      fun c hne => by rw [Vec4.get_set_of_ne _ hne.symm, hF.2.2.2.2.1]⟩
    · rw [Vec4.get_set_of_ne _ hne.symm, hF.2.2.2.2.1]
      exact hR.2.2.1 c (by
        rcases c with ⟨n, hn⟩
        have : n = 1 ∨ n = 2 ∨ n = 3 := by
          have : n ≠ 0 := fun h => hne (Fin.ext h)
          omega
        rcases this with rfl | rfl | rfl <;> (dsimp only; decide))
    · rw [Vec4.get_set_same]
      exact hNoQTr
    · rw [Vec4.get_set_same]
      exact hGpioTr
    · rw [Vec4.get_set_same]
      exact hTr
    · rw [Vec4.get_set_same]
      exact hPc'

private theorem ecdh_core0_step_obs {inp : EcdhInput} {bio0 : BioSystem}
    (hI : EcdhValidInput inp) (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0)
    (clks : List (BitVec 30)) (clk : BitVec 30) :
    let s := runTrace (feedEcdhInputs inp bio0) (clks.map fun c => BioEvent.coreStep 0 c)
    bioCoreStepObs 0 (s.cores.get 0) s.shared { quantum := false, clkCount := clk } =
      if clks.length < ecdhFullStepCount then
        ecdhFullObs.getD clks.length
          { pc := 0x0264#32, memAccess := none, status := some (.blocked .trapped) }
      else
        { pc := 0x0264#32, memAccess := none, status := some (.blocked .trapped) } := by
  have hF := feedEcdhInputs_spec hI hR
  let b := feedEcdhInputs inp bio0
  have hEn0 : b.coreEnabled.get 0 = true := by
    rw [hF.2.2.2.2.2.1, hR.1 0]
    decide
  have hC0 := hR.2.1 0 (by decide)
  by_cases hlt : clks.length < ecdhFullStepCount
  · simp only [hlt, ↓reduceIte]
    let pad := List.replicate (ecdhFullStepCount - clks.length - 1) 0#30
    let full := clks ++ (clk :: pad)
    have hFL : full.length = ecdhFullPcs.length := by
      rw [List.length_append, List.length_cons, List.length_replicate, ecdhFullPcs_length]
      dsimp only [ecdhFullStepCount] at hlt ⊢
      omega
    obtain ⟨_, _, _, hEx, _⟩ :=
      ecdh_core0_full_exec_valid (c₀ := b.cores.get 0) (sh₀ := b.shared) (clks := full) hI hFL
        (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2.1 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    have hObs := hEx.obs_eq
    have hEnvSplit : nonQuantumEnvs full =
        nonQuantumEnvs clks ++ ({ quantum := false, clkCount := clk } :: nonQuantumEnvs pad) := by
      simp [full, nonQuantumEnvs]
    rw [hEnvSplit, bioCoreObsTrace_append_steps'] at hObs
    have hLenPre : (bioCoreObsTrace 0 (b.cores.get 0) b.shared (nonQuantumEnvs clks)).length =
        clks.length := by
      rw [bioCoreObsTrace_length]
      simp [nonQuantumEnvs]
    have hGet := congrArg (fun l => l.getD clks.length
      { pc := 0x0264#32, memAccess := none, status := some (.blocked .trapped) }) hObs
    simp only [List.getD_eq_getElem?_getD] at hGet ⊢
    rw [List.getElem?_append_right (by omega), hLenPre, Nat.sub_self] at hGet
    dsimp only [bioCoreObsTrace] at hGet
    rw [runTrace_core0_eq_bioCoreSteps b clks hEn0]
    dsimp only [bioCoreStepObs]
    rw [Vec4.get_set_same]
    rcases hStep : stepCore 0 (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs clks)).1
        (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs clks)).2
        { quantum := false, clkCount := clk } with ⟨c1, sh1, st1⟩
    rw [hStep] at hGet
    simpa using hGet
  · simp only [hlt, ↓reduceIte]
    have hP := ecdh_core0_prefix_props hI hR clks
    obtain ⟨hTr, hPc, _, _⟩ := hP.2.2.2.2.2.2.1 (Nat.le_of_not_lt hlt)
    unfold bioCoreStepObs bioCoreMemAccess
    dsimp only
    rw [hTr, hPc, stepCore_trapped_idempotent 0 _ _ { quantum := false, clkCount := clk } hTr]
    rfl

private noncomputable def core0EvClks : BioEvent → List (BitVec 30)
  | .coreStep ⟨0, _⟩ clk => [clk]
  | _ => []

private noncomputable def core0ClksPrefix (evs : Nat → BioEvent) : Nat → List (BitVec 30)
  | 0 => []
  | i + 1 => core0ClksPrefix evs i ++ core0EvClks (evs i)

private theorem core0ClksPrefix_length (evs : Nat → BioEvent) (i : Nat) :
    (core0ClksPrefix evs i).length = core0StepsTaken evs i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [core0ClksPrefix, core0StepsTaken, core0EvClks, List.length_append, ih]
    cases evs k with
    | coreStep cid clk =>
      rcases cid with ⟨n, hn⟩
      cases n with
      | zero => rfl
      | succ _ => simp
    | _ => simp

private theorem ecdh_step_env_viewEq {inp : EcdhInput} {bio0 s : BioSystem}
    (hI : EcdhValidInput inp) (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0)
    (clks : List (BitVec 30))
    (hv : BioCryptoViewEq s
      (runTrace (feedEcdhInputs inp bio0) (clks.map fun c => BioEvent.coreStep 0 c)))
    (ev : BioEvent) (hEv : IsCryptoEnvBioEvent ev) :
    BioCryptoViewEq (stepSystem s ev).1
      (runTrace (feedEcdhInputs inp bio0)
        ((clks ++ core0EvClks ev).map fun c => BioEvent.coreStep 0 c)) := by
  have hP := ecdh_core0_prefix_props hI hR clks
  cases ev with
  | host _ => cases hEv
  | dmaReqSet _ => cases hEv
  | pinChange rawPins =>
    simpa [core0EvClks] using (stepSystem_pinChange_viewEq s rawPins).symm.trans hv
  | quantumTick mask qclks =>
    have hNoQ : ∀ cid : CoreId, s.coreEnabled.get cid = true →
        NoQuantumAccess cid (s.cores.get cid) s.shared := by
      intro cid hen
      have hCid0 : cid = 0 := by
        have h1 : (runTrace (feedEcdhInputs inp bio0)
            (clks.map fun c => BioEvent.coreStep 0 c)).coreEnabled.get cid = true :=
          hv.2.1 ▸ hen
        rw [hP.2.1 cid] at h1
        rcases cid with ⟨n, hn⟩
        match n, hn with
        | 0, _ => rfl
        | 1, _ | 2, _ | 3, _ =>
          dsimp only at h1
          exact absurd h1 (by decide)
      subst hCid0
      have hnq := hP.2.2.2.1
      unfold NoQuantumAccess isWaitingQuantum at hnq ⊢
      rw [hv.1, hv.symm.shared_eq_with_gpio, hP.2.2.2.2.1 {} s.shared.gpio]
      exact hnq
    simpa [core0EvClks] using (stepSystem_quantumTick_viewEq s mask qclks hNoQ).symm.trans hv
  | coreStep cid clk =>
    rcases cid with ⟨n, hn⟩
    cases n with
    | zero =>
      have hStepV := KrakenKit.stepSystem_coreStep_viewEq_of_gpioIrrel 0 clk hv.symm
        (fun _ => hP.2.2.2.2.1)
      have hApp : runTrace (feedEcdhInputs inp bio0)
            ((clks ++ [clk]).map fun c => BioEvent.coreStep 0 c) =
          (stepSystem
            (runTrace (feedEcdhInputs inp bio0) (clks.map fun c => BioEvent.coreStep 0 c))
            (.coreStep 0 clk)).1 := by
        simp [runTrace, List.map_append]
      exact hApp ▸ hStepV.symm
    | succ m =>
      have hDis : s.coreEnabled.get ⟨m + 1, hn⟩ = false := by
        rw [hv.2.1, hP.2.1 ⟨m + 1, hn⟩]
        match m, hn with
        | 0, _ | 1, _ | 2, _ =>
          dsimp only
          decide
      have hNoop : (stepSystem s (.coreStep ⟨m + 1, hn⟩ clk)).1 = s := by
        unfold stepSystem
        simp [hDis]
      rw [hNoop]
      simpa [core0EvClks] using hv

private noncomputable def ecdhKahnSpec :
    KrakenKit.KahnMultiCoreSpec EcdhInput 1#4 EcdhImemOk EcdhValidInput
      feedEcdhInputs ecdhExpectedOut where
  KInv := fun inp bio =>
    EcdhValidInput inp ∧
    ∃ bio0, CryptoBioReadyState 1#4 EcdhImemOk bio0 ∧
      ∃ clks : List (BitVec 30),
        BioCryptoViewEq bio
          (runTrace (feedEcdhInputs inp bio0) (clks.map fun clk => BioEvent.coreStep 0 clk))
  KDone := fun bio => (bio.cores.get 0).trapped = true
  inv_viewEq := fun _ _ _ hv ⟨hI, bio0, hR, clks, hv0⟩ => ⟨hI, bio0, hR, clks, hv.symm.trans hv0⟩
  done_viewEq := fun _ _ hv hd => hv.1 ▸ hd
  no_quantum := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ cid hen => by
    have hP := ecdh_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 : (runTrace (feedEcdhInputs inp bio0)
          (clks.map fun clk => BioEvent.coreStep 0 clk)).coreEnabled.get cid = true :=
        hv.2.1 ▸ hen
      rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ =>
        dsimp only at h1
        exact absurd h1 (by decide)
    subst hCid0
    have hnq := hP.2.2.2.1
    unfold NoQuantumAccess isWaitingQuantum at hnq ⊢
    rw [hv.1, hv.symm.shared_eq_with_gpio, hP.2.2.2.2.1 {} bio.shared.gpio]
    exact hnq
  feed_pcs_eq := fun inp₁ inp₂ bio0 hI1 hI2 hR cid => by
    have h1 := feedEcdhInputs_spec hI1 hR
    have h2 := feedEcdhInputs_spec hI2 hR
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
  init_ok := fun inp bio0 hI hR => ⟨hI, bio0, hR, [], BioCryptoViewEq.refl _⟩
  coreStep_preserves := fun inp bio cid clk ⟨hI, bio0, hR, clks, hv⟩ hen => by
    have hP := ecdh_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 := hv.2.1 ▸ hen
      rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ =>
        dsimp only at h1
        exact absurd h1 (by decide)
    subst hCid0
    exact ⟨hI, bio0, hR, clks ++ [clk],
      ecdh_step_env_viewEq hI hR clks hv (.coreStep 0 clk) trivial⟩
  imem_preserved := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ => by
    rw [hv.2.2.1]
    exact (ecdh_core0_prefix_props hI hR clks).1
  no_pre_done_traps := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ hnd cid => by
    have hP := ecdh_core0_prefix_props hI hR clks
    rw [hv.1]
    by_cases h0 : cid = 0
    · subst h0
      by_cases hlt : clks.length < ecdhFullStepCount
      · exact hP.2.2.2.2.2.1 hlt
      · exact absurd (hv.1 ▸ (hP.2.2.2.2.2.2.1 (Nat.le_of_not_lt hlt)).1) hnd
    · exact hP.2.2.1 cid h0
  done_coreStep_mono := fun inp bio cid clk ⟨hI, bio0, hR, clks, hv⟩ hdone hen => by
    have hP := ecdh_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 := hv.2.1 ▸ hen
      rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ =>
        dsimp only at h1
        exact absurd h1 (by decide)
    subst hCid0
    rw [stepSystem_core0_trapped_eq bio clk hdone]
    exact hdone
  done_exact_output := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ hdone => by
    have hP := ecdh_core0_prefix_props hI hR clks
    have hge : ecdhFullStepCount ≤ clks.length := by
      by_cases hlt : clks.length < ecdhFullStepCount
      · have hF := hP.2.2.2.2.2.1 hlt
        rw [← hv.1] at hF
        rw [hdone] at hF
        cases hF
      · omega
    obtain ⟨_, _, hF2, hF3⟩ := hP.2.2.2.2.2.2.1 hge
    exact ⟨hv.2.2.2.1 ▸ hF2, ecdhExpectedOut_length inp, hv.2.2.2.1 ▸ hF3⟩
  plan := [{ cid := 0, clks := List.replicate ecdhFullStepCount 0#30,
             pcs := ecdhFullPcs, postPc := 0x0264#32 }]
  plan_exec := fun inp bio0 hI hR => by
    have hF := feedEcdhInputs_spec hI hR
    let b := feedEcdhInputs inp bio0
    have hEn0 : b.coreEnabled.get 0 = true := by
      rw [hF.2.2.2.2.2.1, hR.1 0]
      decide
    have hC0 := hR.2.1 0 (by decide)
    obtain ⟨c', sh', _, hEx, hTr, hPc', _⟩ :=
      ecdh_core0_full_exec_valid (c₀ := b.cores.get 0) (sh₀ := b.shared)
        (clks := List.replicate ecdhFullStepCount 0#30) hI
        (by rw [List.length_replicate, ecdhFullPcs_length]; rfl)
        (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2.1 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    let bioDone : BioSystem := { b with cores := b.cores.set 0 c', shared := sh' }
    refine ⟨bioDone, .cons hEn0 hEx.io hPc' (.nil bioDone), ?_⟩
    dsimp only [bioDone]
    rw [Vec4.get_set_same]
    exact hTr

/-! ## 4. Exported Zero-Kraken-TCB Top-Level Verification Headlines -/

public section

/-- **Headline 2 (`p256_ecdh_1core_bioCore_exec`, ZERO Kraken TCB):**
For ANY valid NIST P-256 ECDH input `inp = (k, Px, Py)` (`0 ≤ k < n256`, on-curve `P = (Px, Py)`
of order `n256`) and ANY non-quantum clock schedule `clks` of length `ecdhFullStepCount = 3369585`,
executing `p256_ecdh_1core` on BIO Core 0 via `BioIsa.bioCoreSteps`:
- halts cleanly in `trapped = true` at `pc = 0x0264#32`,
- preserves `ImemMatchesImage (sh'.imems.get 0) p256_ecdh_1core` and all non-FIFO shared state,
- drains `FIFO0` and `FIFO1` to `[]`,
- emits exact canonical `x(k · P) = (p256ScalarMul k Px Py).1 = (affScalarMul k P).toPair.1 < p256`
  (`ecdhExpectedOut inp`, 8 LE words) into `FIFO2`, and
- emits the exact 30-bit hardware cycle delta
  `(clks.getD 3369578 0#30 - clks.getD 3 0#30).zeroExtend 32` into `FIFO3`. -/
theorem p256_ecdh_1core_bioCore_exec
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (inp : EcdhInput) (clks : List (BitVec 30))
    (hValid : EcdhValidInput inp)
    (hLen : clks.length = ecdhFullStepCount)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : EcdhImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = inp.1) (hF1 : (sh₀.fifos.get 1).entries = inp.2.1)
    (hF2 : (sh₀.fifos.get 2).entries = inp.2.2) (hF3 : (sh₀.fifos.get 3).entries = []) :
    let (c', sh') :=
      bioCoreSteps 0 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    let xVal := ecdhWordsVal (sh'.fifos.get 2).entries
    c'.trapped = true ∧
    c'.pc = 0x0264#32 ∧
    EcdhImemOk sh'.imems ∧
    (sh'.fifos.get 0).entries = [] ∧
    (sh'.fifos.get 1).entries = [] ∧
    (sh'.fifos.get 2).entries = ecdhExpectedOut inp ∧
    xVal = (p256ScalarMul (ecdhWordsVal inp.1) (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)).1 ∧
    xVal = (affScalarMul (ecdhWordsVal inp.1)
      (.pt (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2))).toPair.1 ∧
    xVal < p256 ∧
    (sh'.fifos.get 3).entries =
      [(clks.getD ecdhClkEndStep 0#30 - clks.getD ecdhClkStartStep 0#30).zeroExtend 32] ∧
    sh'.gpio = sh₀.gpio ∧ sh'.eventBits = sh₀.eventBits ∧
    sh'.fifoEvents = sh₀.fifoEvents ∧ sh'.filter = sh₀.filter ∧ sh'.irqCfg = sh₀.irqCfg := by
  obtain ⟨c', sh', _, hEx, hTr, hPc', hIm', hF0', hF1', hF2', hLt, hF3',
      hg', hev', hfe', hfl', hir'⟩ :=
    ecdh_core0_full_exec_valid hValid
      (hLen.trans ecdhFullPcs_length.symm) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hRun := hEx.io.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]
  dsimp only
  have hValEq : ecdhWordsVal (ecdhExpectedOut inp) =
      (p256ScalarMul (ecdhWordsVal inp.1) (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)).1 :=
    ecdhWordsVal_natToWords32 8 _ (Nat.lt_trans hLt p256_lt_pow256)
  have hAffEq :
      (p256ScalarMul (ecdhWordsVal inp.1) (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2)).1 =
      (affScalarMul (ecdhWordsVal inp.1)
        (.pt (ecdhWordsVal inp.2.1) (ecdhWordsVal inp.2.2))).toPair.1 :=
    congrArg Prod.fst
      (p256ScalarMul_eq_affScalarMul
        (Nat.lt_trans hValid.2.2.2.1 n256_lt_pow256) hValid.2.2.2.2.1).1
  refine ⟨hTr, hPc', hIm', hF0', hF1', hF2', hF2' ▸ hValEq,
    hF2' ▸ (hValEq.trans hAffEq), hF2' ▸ (hValEq ▸ hLt), hF3',
    hg', hev', hfe', hfl', hir'⟩

/-- **Headline 2b (`p256_ecdh_1core_dh_symmetry`, ZERO Kraken TCB):**
Diffie-Hellman shared-secret agreement: for ANY scalars `a, b < n256` and base point `P` on
NIST P-256 of order `n256`, if Alice's public key `Qa = a · P = (ax, ay)` and Bob's public key
`Qb = b · P = (bx, by)` are finite points, then Alice's `p256_ecdh_1core` output on `(a, bx, by)`
equals Bob's `p256_ecdh_1core` output on `(b, ax, ay)` (both equal to the canonical 8-word
encoding of `x((a · b) · P)`). -/
theorem p256_ecdh_1core_dh_symmetry
    {a b ax ay bx by_ : Nat} {P : AffPt}
    (ha : a < n256) (hb : b < n256) (hP : P.onCurve)
    (hQa : affScalarMul a P = .pt ax ay) (hQb : affScalarMul b P = .pt bx by_) :
    ecdhExpectedOut (ecdhNatToWords32 8 a, ecdhNatToWords32 8 bx, ecdhNatToWords32 8 by_) =
      ecdhExpectedOut (ecdhNatToWords32 8 b, ecdhNatToWords32 8 ax, ecdhNatToWords32 8 ay) ∧
    ecdhExpectedOut (ecdhNatToWords32 8 a, ecdhNatToWords32 8 bx, ecdhNatToWords32 8 by_) =
      ecdhNatToWords32 8 (affScalarMul (a * b) P).toPair.1 := by
  have hQaC : (AffPt.pt ax ay).onCurve := hQa ▸ affScalarMul_onCurve a hP
  have hQbC : (AffPt.pt bx by_).onCurve := hQb ▸ affScalarMul_onCurve b hP
  have haW : ecdhWordsVal (ecdhNatToWords32 8 a) = a :=
    ecdhWordsVal_natToWords32 8 a (Nat.lt_trans ha n256_lt_pow256)
  have hbW : ecdhWordsVal (ecdhNatToWords32 8 b) = b :=
    ecdhWordsVal_natToWords32 8 b (Nat.lt_trans hb n256_lt_pow256)
  have haxW : ecdhWordsVal (ecdhNatToWords32 8 ax) = ax :=
    ecdhWordsVal_natToWords32 8 ax (Nat.lt_trans hQaC.1 p256_lt_pow256)
  have hayW : ecdhWordsVal (ecdhNatToWords32 8 ay) = ay :=
    ecdhWordsVal_natToWords32 8 ay (Nat.lt_trans hQaC.2.1 p256_lt_pow256)
  have hbxW : ecdhWordsVal (ecdhNatToWords32 8 bx) = bx :=
    ecdhWordsVal_natToWords32 8 bx (Nat.lt_trans hQbC.1 p256_lt_pow256)
  have hbyW : ecdhWordsVal (ecdhNatToWords32 8 by_) = by_ :=
    ecdhWordsVal_natToWords32 8 by_ (Nat.lt_trans hQbC.2.1 p256_lt_pow256)
  have hA : (p256ScalarMul a bx by_).1 = (affScalarMul (a * b) P).toPair.1 := by
    rw [(p256ScalarMul_eq_affScalarMul (Nat.lt_trans ha n256_lt_pow256) hQbC).1, ← hQb,
      ← affScalarMul_mul a b hP]
  have hB : (p256ScalarMul b ax ay).1 = (affScalarMul (a * b) P).toPair.1 := by
    rw [(p256ScalarMul_eq_affScalarMul (Nat.lt_trans hb n256_lt_pow256) hQaC).1, ← hQa,
      ← affScalarMul_mul b a hP, Nat.mul_comm]
  simp only [ecdhExpectedOut, haW, hbW, haxW, hayW, hbxW, hbyW, hA, hB, and_self]

/-- **Headline 3 (`p256_ecdh_1core_bioContract`, ZERO Kraken TCB):**
Complete `VexPerspective.BioCryptoOpContract` for `p256_ecdh_1core` on BIO Core 0 (mask `1#4`),
proving arbitrary non-host interleaving safety, IMEM preservation, zero pre-done traps, monotone
completion, constructive reachability, and timing-only constant-time. -/
noncomputable def p256_ecdh_1core_bioContract :
    BioCryptoOpContract EcdhInput 1#4 EcdhImemOk EcdhValidInput
      feedEcdhInputs ecdhExpectedOut :=
  ecdhKahnSpec.toBioContract

/-- **Headline 4 (`p256_ecdh_1core_safely`, ZERO Kraken TCB):**
`Safely cryptoEnvStepTrans` arbitrary-interleaving partial-correctness theorem for
`p256_ecdh_1core` on `BioSystem`. -/
theorem p256_ecdh_1core_safely {inp : EcdhInput} {bio0 : BioSystem}
    (hI : EcdhValidInput inp) (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => (bio.cores.get 0).trapped = true ∧
        (bio.shared.fifos.get 2).entries = ecdhExpectedOut inp ∧
        (bio.shared.fifos.get 3).entries.length = 1)
      (feedEcdhInputs inp bio0) :=
  ecdhKahnSpec.safely hI hR

/-- **Headline 5 (`p256_ecdh_1core_fair_terminates`, ZERO Kraken TCB):**
Real countdown-rank (`3369585 - core0StepsTaken evs i`) `LiveRank` fair termination for
`p256_ecdh_1core` on `BioSystem` under arbitrary `IsCryptoEnvBioEvent` interleaving, driven
solely by per-core scheduler fairness `CoreFair evs 0`
(`∀ n, ∃ j ≥ n, ∃ clk, evs j = .coreStep 0 clk`). -/
theorem p256_ecdh_1core_fair_terminates {inp : EcdhInput} {bio0 : BioSystem}
    (hI : EcdhValidInput inp) (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedEcdhInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs 0) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        ((tr i).shared.fifos.get 2).entries = ecdhExpectedOut inp ∧
        ((tr i).shared.fifos.get 3).entries.length = 1) := by
  have hView : ∀ i, BioCryptoViewEq (tr i)
      (runTrace (feedEcdhInputs inp bio0)
        ((core0ClksPrefix evs i).map fun clk => BioEvent.coreStep 0 clk)) := by
    intro i
    induction i with
    | zero =>
      rw [h0]
      exact BioCryptoViewEq.refl _
    | succ k ih =>
      rw [hStep k]
      dsimp only [core0ClksPrefix]
      exact ecdh_step_env_viewEq hI hR (core0ClksPrefix evs k) ih (evs k) (hEv k)
  refine Kraken.leadsTo_rank (fun i => ecdhFullStepCount - core0StepsTaken evs i) fun n => ?_
  cases n with
  | zero =>
    intro i ⟨_, hr⟩
    have hge : ecdhFullStepCount ≤ (core0ClksPrefix evs i).length := by
      rw [core0ClksPrefix_length]
      omega
    have hP := (ecdh_core0_prefix_props hI hR (core0ClksPrefix evs i)).2.2.2.2.2.2.1 hge
    have hv := hView i
    exact ⟨i, Nat.le_refl i, Or.inl ⟨hv.1 ▸ hP.1, hv.2.2.2.1 ▸ hP.2.2.1, hv.2.2.2.1 ▸ hP.2.2.2⟩⟩
  | succ k =>
    intro i ⟨_, hr⟩
    obtain ⟨j, hij, clk, hEvJ⟩ := hFair i
    have hMono := core0StepsTaken_mono evs hij
    have hStepJ : core0StepsTaken evs (j + 1) = core0StepsTaken evs j + 1 := by
      rw [core0StepsTaken, hEvJ]
      rfl
    exact ⟨j + 1, by omega, Or.inr ⟨trivial, by omega⟩⟩

/-- **Headline 6a (`p256_ecdh_1core_full_obs_ct_core`, ZERO Kraken TCB):**
Full zero-Kraken-TCB erasure of `Kraken.RISCV.CT` (`CtProfile.bao1x`) `LeakTrace`: for ANY two
valid secret inputs `inp₁, inp₂`, ANY valid initial core/shared states, and ANY two non-quantum
clock schedules `clks₁, clks₂` of length `ecdhFullStepCount = 3369585`, Core 0 emits the exact
same 3,369,585-step `BioObsStep` trace (`pc`, data-memory load/store effective address & byte
width, and `StepStatus`). -/
theorem p256_ecdh_1core_full_obs_ct_core
    {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {inp₁ inp₂ : EcdhInput} {clks₁ clks₂ : List (BitVec 30)}
    (hV₁ : EcdhValidInput inp₁) (hV₂ : EcdhValidInput inp₂)
    (hL₁ : clks₁.length = ecdhFullStepCount) (hL₂ : clks₂.length = ecdhFullStepCount)
    (hnt₁ : c₁.trapped = false) (hnp₁ : c₁.pendingWb = none) (hpc₁ : c₁.pc = 0#32)
    (hIm₁ : EcdhImemOk sh₁.imems)
    (hF0₁ : (sh₁.fifos.get 0).entries = inp₁.1) (hF1₁ : (sh₁.fifos.get 1).entries = inp₁.2.1)
    (hF2₁ : (sh₁.fifos.get 2).entries = inp₁.2.2) (hF3₁ : (sh₁.fifos.get 3).entries = [])
    (hnt₂ : c₂.trapped = false) (hnp₂ : c₂.pendingWb = none) (hpc₂ : c₂.pc = 0#32)
    (hIm₂ : EcdhImemOk sh₂.imems)
    (hF0₂ : (sh₂.fifos.get 0).entries = inp₂.1) (hF1₂ : (sh₂.fifos.get 1).entries = inp₂.2.1)
    (hF2₂ : (sh₂.fifos.get 2).entries = inp₂.2.2) (hF3₂ : (sh₂.fifos.get 3).entries = []) :
    bioCoreObsTrace 0 c₁ sh₁ (clks₁.map fun clk => { quantum := false, clkCount := clk }) =
      bioCoreObsTrace 0 c₂ sh₂ (clks₂.map fun clk => { quantum := false, clkCount := clk }) := by
  obtain ⟨_, _, _, hEx₁, _⟩ :=
    ecdh_core0_full_exec_valid hV₁ (hL₁.trans ecdhFullPcs_length.symm)
      hnt₁ hnp₁ hpc₁ hIm₁ hF0₁ hF1₁ hF2₁ hF3₁
  obtain ⟨_, _, _, hEx₂, _⟩ :=
    ecdh_core0_full_exec_valid hV₂ (hL₂.trans ecdhFullPcs_length.symm)
      hnt₂ hnp₂ hpc₂ hIm₂ hF0₂ hF1₂ hF2₂ hF3₂
  exact hEx₁.obs_eq.trans hEx₂.obs_eq.symm

/-- **Headline 6b (`p256_ecdh_1core_full_obs_ct_system`, ZERO Kraken TCB):**
Universal system-level full-observation constant-time non-interference: for ANY two valid secret
inputs `inp₁, inp₂`, ANY ready `BioSystem` `bio0`, and ANY arbitrary finite sequence of non-host
environment events `evs` (`∀ ev ∈ evs, IsCryptoEnvBioEvent ev`), Core 0's full `(pc, memAccess,
status)` observation trace `bioSysObsTrace 0` AND all 4 cores' `corePcTrace cid` are identical. -/
theorem p256_ecdh_1core_full_obs_ct_system {inp₁ inp₂ : EcdhInput} {bio0 : BioSystem}
    (hI₁ : EcdhValidInput inp₁) (hI₂ : EcdhValidInput inp₂)
    (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0)
    (evs : List BioEvent) (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    bioSysObsTrace 0 (feedEcdhInputs inp₁ bio0) evs =
      bioSysObsTrace 0 (feedEcdhInputs inp₂ bio0) evs ∧
    ∀ cid : CoreId,
      corePcTrace cid (feedEcdhInputs inp₁ bio0) evs =
        corePcTrace cid (feedEcdhInputs inp₂ bio0) evs := by
  suffices ∀ (es : List BioEvent) (s₁ s₂ : BioSystem) (clks : List (BitVec 30)),
      (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
      BioCryptoViewEq s₁
        (runTrace (feedEcdhInputs inp₁ bio0) (clks.map fun c => BioEvent.coreStep 0 c)) →
      BioCryptoViewEq s₂
        (runTrace (feedEcdhInputs inp₂ bio0) (clks.map fun c => BioEvent.coreStep 0 c)) →
      bioSysObsTrace 0 s₁ es = bioSysObsTrace 0 s₂ es ∧
      ∀ cid : CoreId, corePcTrace cid s₁ es = corePcTrace cid s₂ es from
    this evs _ _ [] hEvs (BioCryptoViewEq.refl _) (BioCryptoViewEq.refl _)
  intro es
  induction es with
  | nil =>
    intro s₁ s₂ clks _ hv₁ hv₂
    refine ⟨rfl, fun cid => ?_⟩
    simp only [corePcTrace]
    congr 1
    by_cases h0 : cid = 0
    · subst h0
      rw [hv₁.1, hv₂.1]
      exact congrArg BioObsStep.pc
        ((ecdh_core0_step_obs hI₁ hR clks 0#30).trans
          (ecdh_core0_step_obs hI₂ hR clks 0#30).symm)
    · have hP₁ := ecdh_core0_prefix_props hI₁ hR clks
      have hP₂ := ecdh_core0_prefix_props hI₂ hR clks
      rw [hv₁.1, hv₂.1, hP₁.2.2.2.2.2.2.2 cid h0, hP₂.2.2.2.2.2.2.2 cid h0]
  | cons ev rest ih =>
    intro s₁ s₂ clks hEv hv₁ hv₂
    have hEv0 := hEv ev (List.mem_cons_self ..)
    have hEvR : ∀ e ∈ rest, IsCryptoEnvBioEvent e := fun e he => hEv e (List.mem_cons_of_mem _ he)
    let r₁ := runTrace (feedEcdhInputs inp₁ bio0) (clks.map fun c => BioEvent.coreStep 0 c)
    let r₂ := runTrace (feedEcdhInputs inp₂ bio0) (clks.map fun c => BioEvent.coreStep 0 c)
    have hP₁ := ecdh_core0_prefix_props hI₁ hR clks
    have hP₂ := ecdh_core0_prefix_props hI₂ hR clks
    have hObsEq0 :
        bioCoreStepObs 0 (r₁.cores.get 0) r₁.shared { quantum := false, clkCount := 0#30 } =
          bioCoreStepObs 0 (r₂.cores.get 0) r₂.shared { quantum := false, clkCount := 0#30 } :=
      (ecdh_core0_step_obs hI₁ hR clks 0#30).trans
        (ecdh_core0_step_obs hI₂ hR clks 0#30).symm
    have hPc0 : (s₁.cores.get 0).pc = (s₂.cores.get 0).pc := by
      rw [hv₁.1, hv₂.1]
      exact congrArg BioObsStep.pc hObsEq0
    have hMem0 : bioCoreMemAccess 0 (s₁.cores.get 0) s₁.shared =
        bioCoreMemAccess 0 (s₂.cores.get 0) s₂.shared := by
      have hMa₁ : bioCoreMemAccess 0 (s₁.cores.get 0) s₁.shared =
          bioCoreMemAccess 0 (r₁.cores.get 0) r₁.shared := by
        rw [hv₁.1]
        exact bioCoreMemAccess_eq_of_mem hv₁.2.2.1 hv₁.2.2.2.2.2.2.2.1 hv₁.2.2.2.2.2.2.1
      have hMa₂ : bioCoreMemAccess 0 (s₂.cores.get 0) s₂.shared =
          bioCoreMemAccess 0 (r₂.cores.get 0) r₂.shared := by
        rw [hv₂.1]
        exact bioCoreMemAccess_eq_of_mem hv₂.2.2.1 hv₂.2.2.2.2.2.2.2.1 hv₂.2.2.2.2.2.2.1
      rw [hMa₁, hMa₂]
      exact congrArg BioObsStep.memAccess hObsEq0
    let evSt := fun (s : BioSystem) =>
      match ev with
      | .coreStep c' _ => if c' = 0 then (stepSystem s ev).2 else none
      | _ => none
    have hSt0 : evSt s₁ = evSt s₂ := by
      dsimp only [evSt]
      cases ev with
      | coreStep c' clk =>
        by_cases hc' : c' = 0
        · subst hc'
          simp only [↓reduceIte, stepSystem]
          have he₁ : s₁.coreEnabled.get 0 = true := by
            rw [hv₁.2.1, hP₁.2.1 0]
            decide
          have he₂ : s₂.coreEnabled.get 0 = true := by
            rw [hv₂.2.1, hP₂.2.1 0]
            decide
          simp only [he₁, he₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hS₁ :
              (stepCore 0 (s₁.cores.get 0) s₁.shared
                { quantum := false, clkCount := clk }).2.2 =
              (stepCore 0 (r₁.cores.get 0) r₁.shared
                { quantum := false, clkCount := clk }).2.2 := by
            rw [hv₁.1, hv₁.symm.shared_eq_with_gpio]
            exact stepCore_status_gpio_clk_irrel 0 (r₁.cores.get 0) r₁.shared false clk clk _
          have hS₂ :
              (stepCore 0 (s₂.cores.get 0) s₂.shared
                { quantum := false, clkCount := clk }).2.2 =
              (stepCore 0 (r₂.cores.get 0) r₂.shared
                { quantum := false, clkCount := clk }).2.2 := by
            rw [hv₂.1, hv₂.symm.shared_eq_with_gpio]
            exact stepCore_status_gpio_clk_irrel 0 (r₂.cores.get 0) r₂.shared false clk clk _
          rw [hS₁, hS₂]
          exact (congrArg BioObsStep.status (ecdh_core0_step_obs hI₁ hR clks clk)).trans
            (congrArg BioObsStep.status (ecdh_core0_step_obs hI₂ hR clks clk)).symm
        · simp [hc']
      | _ => rfl
    have hTail := ih (stepSystem s₁ ev).1 (stepSystem s₂ ev).1 _ hEvR
      (ecdh_step_env_viewEq hI₁ hR clks hv₁ ev hEv0)
      (ecdh_step_env_viewEq hI₂ hR clks hv₂ ev hEv0)
    refine ⟨?_, fun cid => ?_⟩
    · simp only [bioSysObsTrace]
      change { pc := (s₁.cores.get 0).pc,
               memAccess := bioCoreMemAccess 0 (s₁.cores.get 0) s₁.shared,
               status := evSt s₁ } :: bioSysObsTrace 0 (stepSystem s₁ ev).1 rest =
             { pc := (s₂.cores.get 0).pc,
               memAccess := bioCoreMemAccess 0 (s₂.cores.get 0) s₂.shared,
               status := evSt s₂ } :: bioSysObsTrace 0 (stepSystem s₂ ev).1 rest
      rw [hTail.1, hPc0, hMem0, hSt0]
    · simp only [corePcTrace]
      rw [hTail.2 cid]
      congr 1
      by_cases h0 : cid = 0
      · subst h0
        exact hPc0
      · rw [hv₁.1, hv₂.1, hP₁.2.2.2.2.2.2.2 cid h0, hP₂.2.2.2.2.2.2.2 cid h0]

/-- **Headline 6c (`p256_ecdh_1core_timing_ct_and_sram`, ZERO Kraken TCB):**
Pairs constructive `BioSystem.corePcTrace` equality across ALL 4 BIO cores for ANY two valid
secret inputs `inp₁, inp₂` with `ImemRam.qImemRam_obs_irrelevant` (ATPG observability-mux
`rbmux.undft_q` wrapper-flop irrelevance of the `qImemRam` wrapper when `cmatpg = 0` — NOT a
claim about SRAM data confidentiality; full cryptographic PC + data-memory load/store address
& width + status non-interference is proved by `p256_ecdh_1core_full_obs_ct_core` and
`p256_ecdh_1core_full_obs_ct_system`). -/
theorem p256_ecdh_1core_timing_ct_and_sram {inp₁ inp₂ : EcdhInput} {bio0 : BioSystem}
    (hI1 : EcdhValidInput inp₁) (hI2 : EcdhValidInput inp₂)
    (hR : CryptoBioReadyState 1#4 EcdhImemOk bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedEcdhInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedEcdhInputs inp₂ bio0) bioDone₂ ∧
      (bioDone₁.cores.get 0).trapped = true ∧ (bioDone₂.cores.get 0).trapped = true ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedEcdhInputs inp₁ bio0) evs =
          corePcTrace cid (feedEcdhInputs inp₂ bio0) evs) :=
  ecdhKahnSpec.timing_ct_with_private_sram hI1 hI2 hR

/-- **Headline 7 (`p256_ecdh_1core_qPicoRv32`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift
of the entire `p256_ecdh_1core` binary from `pc = 0#32` to clean halt at `0x0264#32` under
arbitrary `BusLive readys` wait states and arbitrary non-quantum streaming `envs`. -/
theorem p256_ecdh_1core_qPicoRv32
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (inp : EcdhInput) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hValid : EcdhValidInput inp)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 0 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : EcdhImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = inp.1) (hF1 : (sh₀.fifos.get 1).entries = inp.2.1)
    (hF2 : (sh₀.fifos.get 2).entries = inp.2.2) (hF3 : (sh₀.fifos.get 3).entries = []) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ ecdhFullStepCount ∧
      stepEnvs.length = ecdhFullStepCount ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 c₀ sh₀ stepEnvs
      runPicoCoreStream 0 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x0264#32 ∧
      EcdhImemOk sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = ecdhExpectedOut inp ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List (BitVec 30)),
      k ≤ ecdhFullStepCount ∧ pre.length = k ∧
      bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs pre) = (c, sh)
  let Post : BioCoreState → BioSharedState → Prop := fun c sh =>
    c.trapped = true ∧ c.pc = 0x0264#32 ∧ EcdhImemOk sh.imems ∧
    (sh.fifos.get 0).entries = [] ∧ (sh.fifos.get 1).entries = [] ∧
    (sh.fifos.get 2).entries = ecdhExpectedOut inp ∧ (sh.fifos.get 3).entries.length = 1
  have hExecClks : ∀ clks : List (BitVec 30), clks.length = ecdhFullStepCount →
      ∃ c' sh' ops, EcdhFullExec c₀ sh₀ clks c' sh' ops ecdhFullPcs ecdhFullObs ∧
        Post c' sh' := by
    intro clks hcl
    obtain ⟨c', sh', ops, hEx, hTr, hPc', hIm', hF0', hF1', hF2', _, hF3', _⟩ :=
      ecdh_core0_full_exec_valid hValid (hcl.trans ecdhFullPcs_length.symm)
        hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
    exact ⟨c', sh', ops, hEx, hTr, hPc', hIm', hF0', hF1', hF2', by rw [hF3']; rfl⟩
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 0 c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreL, hrun⟩
    by_cases hlt : k < ecdhFullStepCount
    · let full := pre ++ List.replicate (ecdhFullStepCount - k) 0#30
      obtain ⟨_, _, _, hEx, _⟩ := hExecClks full (by simp [full, hpreL]; omega)
      have htk : full.take k = pre := by simp [full, ← hpreL]
      have hsp := hEx.pre_at k (by simp [full, hpreL]; omega) (envs t)
      rw [htk, hrun] at hsp
      exact hsp
    · have hkEq : pre.length = ecdhFullStepCount := by omega
      obtain ⟨c', sh', _, hEx, hPost⟩ := hExecClks pre hkEq
      have hEq := hEx.io.run_eq
      rw [hrun] at hEq
      cases hEq
      unfold StepPrecondStream StepPrecond
      simp [hPost.1]
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 0 c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨k, pre, hkLe, hpreL, hrun⟩
    dsimp only
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : k < ecdhFullStepCount
    · refine ⟨k + 1, pre ++ [e.clkCount], by omega, by simp [hpreL], ?_⟩
      have hEnv1 : nonQuantumEnvs (pre ++ [e.clkCount]) = nonQuantumEnvs pre ++ [e] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        congr 2
        dsimp only [e]
        rw [hNoQEnv tWb]
      rw [hEnv1, bioCoreSteps_append, hrun]
      rfl
    · have hkEq : pre.length = ecdhFullStepCount := by omega
      obtain ⟨c', sh', _, hEx, hPost⟩ := hExecClks pre hkEq
      have hEq := hEx.io.run_eq
      rw [hrun] at hEq
      cases hEq
      rw [stepCore_trapped_idempotent 0 c sh e hPost.1]
      exact ⟨ecdhFullStepCount, pre, Nat.le_refl _, hkEq, hrun⟩
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    KrakenKit.coreIoExec_to_qPicoRv32 0 q₀ c₀ sh₀ envs readys t₀ ecdhFullStepCount
      hLive hRel hNoQEnv Inv Post ⟨0, [], Nat.zero_le _, rfl, rfl⟩ hInvPre hInvNext
      (fun clks hcl =>
        let ⟨c', sh', ops, hEx, hP⟩ := hExecClks clks hcl
        ⟨c', sh', ops, ecdhFullPcs, hEx.io, hP⟩)
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost.1, hPost.2.1, hPost.2.2.1,
    hPost.2.2.2.1, hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2⟩

/-- **Headline 8 (`p256_ecdh_1core_init_exists`, ZERO Kraken TCB):**
Constructive non-vacuity witness establishing that every precondition of
`p256_ecdh_1core_bioCore_exec`, `p256_ecdh_1core_bioContract`,
`p256_ecdh_1core_fair_terminates`, `p256_ecdh_1core_full_obs_ct_*`, and
`p256_ecdh_1core_qPicoRv32` is simultaneously satisfiable (at NIST P-256 generator `G` and
scalar `k = 1`, including `CoreBoundaryRel` for the fabricated `1,202`-FF Quartz `qPicoRv32`). -/
theorem p256_ecdh_1core_init_exists :
    ∃ (q₀ : PicoRv32State) (bio0 : BioSystem) (inp : EcdhInput),
      EcdhValidInput inp ∧
      CryptoBioReadyState 1#4 EcdhImemOk bio0 ∧
      CoreBoundaryRel 0 q₀ (bio0.cores.get 0) (feedEcdhInputs inp bio0).shared := by
  let inp : EcdhInput := (ecdhNatToWords32 8 1, ecdhNatToWords32 8 Gx, ecdhNatToWords32 8 Gy)
  have h1V : ecdhWordsVal inp.1 = 1 := ecdhWordsVal_natToWords32 8 1 (by decide)
  have hGxV : ecdhWordsVal inp.2.1 = Gx :=
    ecdhWordsVal_natToWords32 8 Gx (Nat.lt_trans (by decide) p256_lt_pow256)
  have hGyV : ecdhWordsVal inp.2.2 = Gy :=
    ecdhWordsVal_natToWords32 8 Gy (Nat.lt_trans (by decide) p256_lt_pow256)
  have hV : EcdhValidInput inp := by
    refine ⟨ecdhNatToWords32_length 8 1, ecdhNatToWords32_length 8 Gx,
      ecdhNatToWords32_length 8 Gy, ?_, ?_, ?_⟩
    · rw [h1V]
      decide
    · rw [hGxV, hGyV]
      exact ⟨by decide, by decide, by decide⟩
    · rw [hGxV, hGyV]
      exact affScalarMul_n256_G
  have hImEx : ∃ im0 : Imem, ImemMatchesImage im0 p256_ecdh_1core := by
    refine ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage p256_ecdh_1core), fun i hi => ?_⟩
    have hFit : (imemWordsOfImage p256_ecdh_1core).length ≤ 2 ^ 10 := by
      change ecdhImemWords.length ≤ 2 ^ 10
      rw [ecdhImemWords_length]
      decide
    simpa [BitVec.zero_add] using
      KrakenKit.wordMem_readWord_loadWords_in ({} : Imem) 0#10
        (imemWordsOfImage p256_ecdh_1core) hFit hi
  obtain ⟨im0, hIm0⟩ := hImEx
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  let cRst : BioCoreState := BioCoreState.reset preCore
  let bio0 : BioSystem :=
    { cores := Vec4.mk cRst cRst cRst cRst
    , coreEnabled := Vec4.mk true false false false
    , quantumEpoch := Vec4.replicate 0
    , shared := { ({} : BioSharedState) with imems := Vec4.mk im0 {} {} {} } }
  have hR : CryptoBioReadyState 1#4 EcdhImemOk bio0 := by
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, hIm0⟩
    · intro ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        dsimp only [bio0, Vec4.get]
        decide
    · intro ⟨n, hn⟩ hm
      match n, hn with
      | 0, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | 1, _ | 2, _ | 3, _ =>
        dsimp only at hm
        exact absurd hm (by decide)
    · intro ⟨n, hn⟩ _
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · intro ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  let shFed := (feedEcdhInputs inp bio0).shared
  have hImFed : EcdhImemOk shFed.imems := by
    rw [(feedEcdhInputs_spec hV hR).2.2.2.2.2.2.1]
    exact hIm0
  have hNqr0 : NoQuantaRdAt 0 shFed 0#32 :=
    noQuantaRdAt_of_validPc hImFed (by decide)
  have hRegs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    have hZero : ∀ n i : Nat, (zeroQVec32 n).getD 0#32 i = 0#32 := by
      intro n
      induction n with
      | zero =>
        intro i
        rfl
      | succ k ih =>
        intro i
        cases i with
        | zero => rfl
        | succ j => exact ih j
    dsimp only [witnessQ0, preCore, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg]
    simp only [hZero]
  obtain ⟨q₀, _, hRel₀⟩ :=
    qPicoRv32_reset_establishes_rel 0 witnessQ0 preCore shFed {} witnessRstInp
      hRegs0 ⟨by decide, by decide⟩ rfl hNqr0
  exact ⟨q₀, bio0, inp, hV, hR, hRel₀⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
