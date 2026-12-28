/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsSingle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MainPhase2
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# End-to-End 1-BIO NIST P-256 Keygen (`p256_1core_xyzz_kg`) Verification (`XyzzKg1Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for the shipped zero-overlay Baochip-1x
1-BIO NIST P-256 `k * G -> x_affine` keygen binary **`p256_1core_xyzz_kg`**:
1. **`p256_1core_xyzz_kg_blep001_cert`**: strict `BLEP-001` errata freedom & 4 KiB SRAM fit.
2. **`p256_1core_xyzz_kg_bioCore_exec`**: exact `BioIsa.bioCoreSteps` execution on Core 0 from
   `pc = 0#32` to clean halt trap at `pc = 0x0924#32` (`825,175` steps), draining secret scalar
   `k` (`1 ≤ k < n256`) from `FIFO0`, emitting canonical `x_affine(k * G) < p256` (8 LE words)
   to `FIFO2` and exact 30-bit hardware cycle delta to `FIFO3`, preserving `ImemMatchesImage`.
3. **`p256_1core_xyzz_kg_bioContract`**: full `VexPerspective.BioCryptoOpContract` over
   `BioSystem` (arbitrary non-host interleaving safety, IMEM preservation, zero pre-done traps,
   constructive reachability, and timing-only constant-time).
4. **`p256_1core_xyzz_kg_safely`** & **`p256_1core_xyzz_kg_fair_terminates`**: `Safely` safety +
   `LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination under arbitrary interleaving.
5. **`p256_1core_xyzz_kg_timing_ct_and_sram`**: secret-independent `corePcTrace` equality across
   all 4 BIO cores (erasing `Kraken.RISCV.CT.byteStepCT` `CtProfile.bao1x`), paired with
   `ImemRam.qImemRam_obs_irrelevant`.
6. **`p256_1core_xyzz_kg_qPicoRv32`**: direct fabricated `1,202`-FF Quartz `qPicoRv32`
   (`runPicoCoreStream` + `CoreBoundaryRel`) lift under arbitrary `BusLive readys` wait states.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported signature (`MainPhase2` is imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Architectural Spec Definitions -/

/-- Exact total instruction step count of `p256_1core_xyzz_kg` (`pc = 0#32` to halt `0x0924`). -/
def xyzzKgFullStepCount : Nat := 825175

/-- Core 0 IMEM holds every 32-bit word of `p256_1core_xyzz_kg` (zero-Kraken-TCB alias). -/
abbrev XyzzKgImemOk (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_1core_xyzz_kg

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
def xyzzKgWordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * xyzzKgWordsVal ws

/-- Little-endian `n`-word 32-bit encoding of a natural number `x`. -/
def natToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: natToWords32 n (x / 2 ^ 32)

/-- Valid secret scalar input for `p256_1core_xyzz_kg`: 8 LE 32-bit words, `1 ≤ k < n256`. -/
def XyzzKgValidInput (kWords : List (BitVec 32)) : Prop :=
  kWords.length = 8 ∧ 1 ≤ xyzzKgWordsVal kWords ∧ xyzzKgWordsVal kWords < n256

/-- Host FIFO input feeder for `p256_1core_xyzz_kg`: pushes 8-word secret scalar `k` into `FIFO0`.
-/
def feedXyzzKgInput (kWords : List (BitVec 32)) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords bio 0 kWords

/-- Exact canonical 8-word output `x_affine(k * G) = (p256ScalarMul k Gx Gy).1` pushed to `FIFO2`.
-/
def xyzzKgExpectedOut (kWords : List (BitVec 32)) : List (BitVec 32) :=
  natToWords32 8 (p256ScalarMul (xyzzKgWordsVal kWords) Gx Gy).1

theorem natToWords32_length (n x : Nat) : (natToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [natToWords32, ih]

theorem xyzzKgExpectedOut_length (kWords : List (BitVec 32)) :
    (xyzzKgExpectedOut kWords).length = 8 :=
  natToWords32_length 8 _

theorem xyzzKgWordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    xyzzKgWordsVal (natToWords32 n x) = x := by
  induction n generalizing x with
  | zero => simp [natToWords32, xyzzKgWordsVal]; omega
  | succ k ih =>
    simp only [natToWords32, xyzzKgWordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have hdiv : x / 2 ^ 32 < 2 ^ (32 * k) := by omega
    rw [ih (x / 2 ^ 32) hdiv]; omega

theorem xyzzKgWordsVal_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → xyzzKgWordsVal xs = xyzzKgWordsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [xyzzKgWordsVal] at heq
    have hx := x.isLt; have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    have htl : xyzzKgWordsVal xs = xyzzKgWordsVal ys := by omega
    rw [hxy, xyzzKgWordsVal_inj (Nat.succ.inj hlen) htl]

theorem words8_eq_natToWords32 {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < p256) (hval : xyzzKgWordsVal ws = x) :
    ws = natToWords32 8 x := by
  have hlt256 : x < 2 ^ (32 * 8) := Nat.lt_trans hx p256_lt_pow256
  exact xyzzKgWordsVal_inj (hlen.trans (natToWords32_length 8 x).symm)
    (hval.trans (xyzzKgWordsVal_natToWords32 8 x hlt256).symm)

/-! ## 2. Headline 1: Static `BLEP-001` Errata Freedom & 4 KiB SRAM Fit -/

/-- **Headline 1 (`p256_1core_xyzz_kg_blep001_cert`, ZERO Kraken TCB):**
The exact linked `p256_1core_xyzz_kg` firmware binary passes Tier-2 `BioIsa.checkBioHalfwords`,
strict `BLEP-001` raw errata validation (`checkBlep001RawHalfwords`: zero `BUG1`/`EXT-rs1`,
`BUG2`, `PHANTOM-X30`, `C-BUG2`, `BUG3`, `FENCE`), zero inline pools, exact `.text`/`.rodata`
lengths, word alignment, and fits inside 4 KiB BIO SRAM (`imageBytes + peakStackBytes ≤ 4096`). -/
theorem p256_1core_xyzz_kg_blep001_cert :
    checkBioHalfwords p256_1core_xyzz_kg.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_1core_xyzz_kg.execHalfwords = true ∧
    p256_1core_xyzz_kg.textRegions.all checkP256TextRegion = true ∧
    p256_1core_xyzz_kg.textHalfwords.length * 2 = p256_1core_xyzz_kg.textBytes ∧
    p256_1core_xyzz_kg.rodataWords.length * 4 =
      ((p256_1core_xyzz_kg.rodataBytes + 3) / 4) * 4 ∧
    p256_1core_xyzz_kg.imageBytes + p256_1core_xyzz_kg.peakStackBytes ≤ 4096 ∧
    p256_1core_xyzz_kg.rodataBase % 4 = 0 ∧
    p256_1core_xyzz_kg.imageBytes % 4 = 0 :=
  checkP256CryptoImage_sound p256_1core_xyzz_kg p256_1core_xyzz_kg_cert

end

/-! ## 3. Private Bridges from `MainPhase2` to Zero-Kraken `BioSystem` & `qPicoRv32` -/

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem xyzzKgWordsVal_eq_evalWords32 (ws : List (BitVec 32)) :
    xyzzKgWordsVal ws = evalWords32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [xyzzKgWordsVal, evalWords32_cons, ih]

private theorem feedXyzzKgInput_spec {kWords : List (BitVec 32)} {bio0 : BioSystem}
    (hI : XyzzKgValidInput kWords) (hR : CryptoBioReadyState 1#4 XyzzKgImemOk bio0) :
    let bio := feedXyzzKgInput kWords bio0
    (bio.shared.fifos.get 0).entries = kWords ∧
    (bio.shared.fifos.get 1).entries = [] ∧
    (bio.shared.fifos.get 2).entries = [] ∧
    (bio.shared.fifos.get 3).entries = [] ∧
    bio.cores = bio0.cores ∧ bio.coreEnabled = bio0.coreEnabled ∧
    bio.shared.imems = bio0.shared.imems := by
  have hE := hR.2.2.2.1
  have h0 := hostPushFifoWords_entries bio0 0 kWords (by rw [hE 0, hI.1]; decide)
  dsimp only [feedXyzzKgInput]
  refine ⟨by rw [h0.1, hE 0]; rfl, by rw [h0.2.1 1 (by decide), hE 1],
    by rw [h0.2.1 2 (by decide), hE 2], by rw [h0.2.1 3 (by decide), hE 3],
    h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩

private theorem stepSystem_core0_trapped_eq (sys : BioSystem) (clk : BitVec 30)
    (htr : (sys.cores.get 0).trapped = true) :
    (stepSystem sys (.coreStep 0 clk)).1 = sys := by
  unfold stepSystem
  cases hen : sys.coreEnabled.get 0
  · simp [hen]
  · simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [stepCore_trapped_idempotent 0 (sys.cores.get 0) sys.shared _ htr]
    cases sys; simp [vec4_set_get_same]

private theorem runTrace_core0_trapped_eq (sys : BioSystem) (clks : List (BitVec 30))
    (htr : (sys.cores.get 0).trapped = true) :
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) = sys := by
  induction clks with
  | nil => rfl
  | cons clk rest ih =>
    simp only [List.map_cons, runTrace, List.foldl_cons]
    rw [stepSystem_core0_trapped_eq sys clk htr]; exact ih

private theorem runTrace_core0_eq_bioCoreSteps (sys : BioSystem) (clks : List (BitVec 30))
    (hen : sys.coreEnabled.get 0 = true) :
    let (c', sh') := bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs clks)
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) =
      { sys with cores := sys.cores.set 0 c', shared := sh' } :=
  (bioSystemSteps_eq_runTrace (bioSystemSteps_coreRun_lift sys 0 clks hen)).symm

private theorem xyzzKg_core0_prefix_props {kWords : List (BitVec 32)} {bio0 : BioSystem}
    (hI : XyzzKgValidInput kWords) (hR : CryptoBioReadyState 1#4 XyzzKgImemOk bio0)
    (clks : List (BitVec 30)) :
    let s := runTrace (feedXyzzKgInput kWords bio0) (clks.map fun clk => BioEvent.coreStep 0 clk)
    XyzzKgImemOk s.shared.imems ∧
    (∀ c : CoreId, s.coreEnabled.get c = (1#4 : BitVec 4).getLsbD c.val) ∧
    (∀ c : CoreId, c ≠ 0 → (s.cores.get c).trapped = false) ∧
    NoQuantumAccess 0 (s.cores.get 0) s.shared ∧
    KrakenKit.BioCoreGpioIrrel 0 (s.cores.get 0) s.shared ∧
    (clks.length < xyzzKgFullStepCount → (s.cores.get 0).trapped = false) ∧
    (xyzzKgFullStepCount ≤ clks.length →
      (s.cores.get 0).trapped = true ∧
      (s.shared.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧
      (s.shared.fifos.get 3).entries.length = 1) := by
  have hF := feedXyzzKgInput_spec hI hR
  let b := feedXyzzKgInput kWords bio0
  have hEn0 : b.coreEnabled.get 0 = true := by rw [hF.2.2.2.2.2.1, hR.1 0]; decide
  have hC0 := hR.2.1 0 (by decide)
  have hRun (cs : List (BitVec 30)) :
      runTrace b (cs.map fun clk => BioEvent.coreStep 0 clk) =
        { b with
          cores := b.cores.set 0 (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs cs)).1,
          shared := (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs cs)).2 } :=
    runTrace_core0_eq_bioCoreSteps b cs hEn0
  have hFull (full : List (BitVec 30)) (hL : full.length = xyzzKgFullPcs.length) :
      ∃ c' sh' ops,
        XyzzExec (b.cores.get 0) b.shared full c' sh' ops xyzzKgFullPcs ∧
        c'.trapped = true ∧ XyzzKgImemLoaded sh'.imems ∧
        (sh'.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧
        (sh'.fifos.get 3).entries.length = 1 := by
    have ⟨c', sh', ops, xOut, hEx, hTr, _, hIm', _, _, hF2', hXL, hXV, hXlt, hF3'⟩ :=
      xyzzKg_core0_full_exec (c₀ := b.cores.get 0) (sh₀ := b.shared)
        hI.1 (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hI.2.1)
        (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hI.2.2)
        hL (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    have hEqOut : xOut = xyzzKgExpectedOut kWords := by
      refine words8_eq_natToWords32 hXL
        (by rw [xyzzKgWordsVal_eq_evalWords32, ← hXV]; exact hXlt) ?_
      rw [xyzzKgWordsVal_eq_evalWords32, hXV, xyzzKgWordsVal_eq_evalWords32]
    exact ⟨c', sh', ops, hEx, hTr, hIm', hEqOut ▸ hF2', by rw [hF3']; rfl⟩
  by_cases hlt : clks.length < xyzzKgFullStepCount
  · let full := clks ++ List.replicate (xyzzKgFullStepCount - clks.length) 0#30
    have hFL : full.length = xyzzKgFullPcs.length := by
      rw [List.length_append, List.length_replicate, xyzzKgFullPcs_length]
      dsimp only [xyzzKgFullStepCount] at hlt ⊢; omega
    obtain ⟨_, _, _, hEx, _, _, _, _⟩ := hFull full hFL
    have htk : full.take clks.length = clks := by simp [full]
    have hImK := hEx.imem_at clks.length
      (by rw [hFL, xyzzKgFullPcs_length]; dsimp only [xyzzKgFullStepCount] at hlt; omega)
    have hSafeK := hEx.io.prefix_safe clks.length
      (by rw [hFL, xyzzKgFullPcs_length]; dsimp only [xyzzKgFullStepCount] at hlt; exact hlt)
    rw [htk] at hImK hSafeK; dsimp only at hSafeK; rw [hRun clks]
    refine ⟨hImK, fun c => by rw [hF.2.2.2.2.2.1, hR.1 c], fun c hne => ?_, ?_, ?_, fun _ => ?_,
      fun hge => absurd hlt (Nat.not_lt.mpr hge)⟩
    · rw [Vec4.get_set_of_ne _ hne.symm, hF.2.2.2.2.1]
      exact hR.2.2.1 c (by
        rcases c with ⟨n, hn⟩; have : n = 1 ∨ n = 2 ∨ n = 3 := by
          have : n ≠ 0 := fun h => hne (Fin.ext h); omega
        rcases this with rfl | rfl | rfl <;> (dsimp only; decide))
    · rw [Vec4.get_set_same]; exact hSafeK.2.1
    · rw [Vec4.get_set_same]; exact hSafeK.2.2
    · rw [Vec4.get_set_same]; exact hSafeK.1
  · have hge : xyzzKgFullStepCount ≤ clks.length := Nat.le_of_not_lt hlt
    let pre := clks.take xyzzKgFullStepCount
    let suf := clks.drop xyzzKgFullStepCount
    have hPreL : pre.length = xyzzKgFullPcs.length := by
      rw [List.length_take, xyzzKgFullPcs_length]; dsimp only [xyzzKgFullStepCount] at hge ⊢; omega
    obtain ⟨c', sh', _, hEx, hTr, hIm', hF2', hF3'⟩ := hFull pre hPreL
    have hEqPre : runTrace b (pre.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 c', shared := sh' } := by
      rw [hRun pre, hEx.io.run_eq]
    have hEqAll : runTrace b (clks.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 c', shared := sh' } := by
      have hSp : clks = pre ++ suf := (List.take_append_drop xyzzKgFullStepCount clks).symm
      rw [hSp, List.map_append]; unfold runTrace; rw [List.foldl_append]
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
      fun hlt' => absurd hlt' hlt, fun _ => ⟨?_, hF2', hF3'⟩⟩
    · rw [Vec4.get_set_of_ne _ hne.symm, hF.2.2.2.2.1]
      exact hR.2.2.1 c (by
        rcases c with ⟨n, hn⟩; have : n = 1 ∨ n = 2 ∨ n = 3 := by
          have : n ≠ 0 := fun h => hne (Fin.ext h); omega
        rcases this with rfl | rfl | rfl <;> (dsimp only; decide))
    · rw [Vec4.get_set_same]; exact hNoQTr
    · rw [Vec4.get_set_same]; exact hGpioTr
    · rw [Vec4.get_set_same]; exact hTr

private noncomputable def xyzzKgKahnSpec :
    KrakenKit.KahnMultiCoreSpec (List (BitVec 32)) 1#4 XyzzKgImemOk XyzzKgValidInput
      feedXyzzKgInput xyzzKgExpectedOut where
  KInv := fun kWords bio =>
    XyzzKgValidInput kWords ∧
    ∃ bio0, CryptoBioReadyState 1#4 XyzzKgImemOk bio0 ∧
      ∃ clks : List (BitVec 30),
        BioCryptoViewEq bio
          (runTrace (feedXyzzKgInput kWords bio0) (clks.map fun clk => BioEvent.coreStep 0 clk))
  KDone := fun bio => (bio.cores.get 0).trapped = true
  inv_viewEq := fun _ _ _ hv ⟨hI, bio0, hR, clks, hv0⟩ => ⟨hI, bio0, hR, clks, hv.symm.trans hv0⟩
  done_viewEq := fun _ _ hv hd => hv.1 ▸ hd
  no_quantum := fun kWords bio ⟨hI, bio0, hR, clks, hv⟩ cid hen => by
    have hP := xyzzKg_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 : (runTrace (feedXyzzKgInput kWords bio0)
          (clks.map fun clk => BioEvent.coreStep 0 clk)).coreEnabled.get cid = true :=
        hv.2.1 ▸ hen
      rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ => dsimp only at h1; exact absurd h1 (by decide)
    subst hCid0
    have hnq := hP.2.2.2.1
    unfold NoQuantumAccess isWaitingQuantum at hnq ⊢
    rw [hv.1, hv.symm.shared_eq_with_gpio, hP.2.2.2.2.1 {} bio.shared.gpio]
    exact hnq
  feed_pcs_eq := fun k1 k2 bio0 hI1 hI2 hR _ => by
    have h1 := feedXyzzKgInput_spec hI1 hR
    have h2 := feedXyzzKgInput_spec hI2 hR
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
  init_ok := fun kWords bio0 hI hR => ⟨hI, bio0, hR, [], BioCryptoViewEq.refl _⟩
  coreStep_preserves := fun kWords bio cid clk ⟨hI, bio0, hR, clks, hv⟩ hen => by
    have hP := xyzzKg_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 := hv.2.1 ▸ hen; rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ => dsimp only at h1; exact absurd h1 (by decide)
    subst hCid0
    have hStepV := KrakenKit.stepSystem_coreStep_viewEq_of_gpioIrrel 0 clk hv.symm
      (fun _ => hP.2.2.2.2.1)
    have hApp : runTrace (feedXyzzKgInput kWords bio0)
          ((clks ++ [clk]).map fun c => BioEvent.coreStep 0 c) =
        (stepSystem
          (runTrace (feedXyzzKgInput kWords bio0) (clks.map fun c => BioEvent.coreStep 0 c))
          (.coreStep 0 clk)).1 := by
      simp [runTrace, List.map_append]
    exact ⟨hI, bio0, hR, clks ++ [clk], hApp ▸ hStepV.symm⟩
  imem_preserved := fun kWords bio ⟨hI, bio0, hR, clks, hv⟩ => by
    rw [hv.2.2.1]; exact (xyzzKg_core0_prefix_props hI hR clks).1
  no_pre_done_traps := fun kWords bio ⟨hI, bio0, hR, clks, hv⟩ hnd cid => by
    have hP := xyzzKg_core0_prefix_props hI hR clks
    rw [hv.1]
    by_cases h0 : cid = 0
    · subst h0
      by_cases hlt : clks.length < xyzzKgFullStepCount
      · exact hP.2.2.2.2.2.1 hlt
      · exact absurd (hv.1 ▸ (hP.2.2.2.2.2.2 (Nat.le_of_not_lt hlt)).1) hnd
    · exact hP.2.2.1 cid h0
  done_coreStep_mono := fun kWords bio cid clk ⟨hI, bio0, hR, clks, hv⟩ hdone hen => by
    have hP := xyzzKg_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 := hv.2.1 ▸ hen; rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ => dsimp only at h1; exact absurd h1 (by decide)
    subst hCid0
    rw [stepSystem_core0_trapped_eq bio clk hdone]; exact hdone
  done_exact_output := fun kWords bio ⟨hI, bio0, hR, clks, hv⟩ hdone => by
    have hP := xyzzKg_core0_prefix_props hI hR clks
    have hge : xyzzKgFullStepCount ≤ clks.length := by
      by_cases hlt : clks.length < xyzzKgFullStepCount
      · have hF := hP.2.2.2.2.2.1 hlt
        rw [← hv.1] at hF; rw [hdone] at hF; cases hF
      · omega
    obtain ⟨_, hF2, hF3⟩ := hP.2.2.2.2.2.2 hge
    exact ⟨hv.2.2.2.1 ▸ hF2, xyzzKgExpectedOut_length kWords, hv.2.2.2.1 ▸ hF3⟩
  plan := [{ cid := 0, clks := List.replicate xyzzKgFullStepCount 0#30,
             pcs := xyzzKgFullPcs, postPc := 0x0924#32 }]
  plan_exec := fun kWords bio0 hI hR => by
    have hF := feedXyzzKgInput_spec hI hR
    let b := feedXyzzKgInput kWords bio0
    have hEn0 : b.coreEnabled.get 0 = true := by rw [hF.2.2.2.2.2.1, hR.1 0]; decide
    have hC0 := hR.2.1 0 (by decide)
    obtain ⟨c', sh', _, _, hEx, hTr, hPc', _, _, _, _, _, _, _, _⟩ :=
      xyzzKg_core0_full_exec (c₀ := b.cores.get 0) (sh₀ := b.shared)
        (clks := List.replicate xyzzKgFullStepCount 0#30)
        hI.1 (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hI.2.1)
        (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hI.2.2)
        (by rw [List.length_replicate, xyzzKgFullPcs_length]; rfl)
        (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    let bioDone : BioSystem := { b with cores := b.cores.set 0 c', shared := sh' }
    refine ⟨bioDone, .cons hEn0 hEx.io hPc' (.nil bioDone), ?_⟩
    dsimp only [bioDone]; rw [Vec4.get_set_same]; exact hTr

/-! ## 4. Exported Zero-Kraken-TCB Top-Level Verification Headlines -/

public section

/-- **Headline 2 (`p256_1core_xyzz_kg_bioCore_exec`, ZERO Kraken TCB):**
For ANY valid secret scalar `kWords` (`kWords.length = 8`, `1 ≤ k < n256`) and ANY non-quantum
clock schedule `clks` of length `xyzzKgFullStepCount = 825175`, executing `p256_1core_xyzz_kg`
on BIO Core 0 via `BioIsa.bioCoreSteps`:
- halts cleanly in `trapped = true` at `pc = 0x0924#32`,
- preserves `ImemMatchesImage (sh'.imems.get 0) p256_1core_xyzz_kg`,
- drains `FIFO0` and `FIFO1` to `[]`,
- emits exact canonical `x_affine(k * G) = (p256ScalarMul k Gx Gy).1 < p256`
  (`xyzzKgExpectedOut kWords`, 8 LE words) into `FIFO2`, and
- emits the exact 30-bit hardware cycle delta `0#2 ++ (clks[825123] - clks[4])` into `FIFO3`. -/
theorem p256_1core_xyzz_kg_bioCore_exec
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (kWords : List (BitVec 32)) (clks : List (BitVec 30))
    (hValid : XyzzKgValidInput kWords)
    (hLen : clks.length = xyzzKgFullStepCount)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : XyzzKgImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = kWords) (hF1 : (sh₀.fifos.get 1).entries = [])
    (hF2 : (sh₀.fifos.get 2).entries = []) (hF3 : (sh₀.fifos.get 3).entries = []) :
    let (c', sh') :=
      bioCoreSteps 0 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    let xVal := xyzzKgWordsVal (sh'.fifos.get 2).entries
    c'.trapped = true ∧
    c'.pc = 0x0924#32 ∧
    XyzzKgImemOk sh'.imems ∧
    (sh'.fifos.get 0).entries = [] ∧
    (sh'.fifos.get 1).entries = [] ∧
    (sh'.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧
    xVal = (p256ScalarMul (xyzzKgWordsVal kWords) Gx Gy).1 ∧
    xVal < p256 ∧
    (sh'.fifos.get 3).entries =
      [0#2 ++ (clks.getD 825123 0#30 - clks.getD 4 0#30)] := by
  obtain ⟨c', sh', _, xOut, hEx, hTr, hPc', hIm', hF0', hF1', hF2', hXL, hXV, hXlt, hF3'⟩ :=
    xyzzKg_core0_full_exec hValid.1
      (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hValid.2.1)
      (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hValid.2.2)
      (hLen.trans xyzzKgFullPcs_length.symm) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hRun := hEx.io.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]; dsimp only
  have hValEq : xyzzKgWordsVal xOut = (p256ScalarMul (xyzzKgWordsVal kWords) Gx Gy).1 := by
    rw [xyzzKgWordsVal_eq_evalWords32, hXV, xyzzKgWordsVal_eq_evalWords32]
  have hXOut : xOut = xyzzKgExpectedOut kWords :=
    words8_eq_natToWords32 hXL (by rw [← hValEq, xyzzKgWordsVal_eq_evalWords32]; exact hXlt) hValEq
  exact ⟨hTr, hPc', hIm', hF0', hF1', hF2'.trans hXOut, hF2' ▸ hValEq,
    hF2' ▸ (xyzzKgWordsVal_eq_evalWords32 xOut ▸ hXlt), hF3'⟩

/-- **Headline 3 (`p256_1core_xyzz_kg_bioContract`, ZERO Kraken TCB):**
Complete `VexPerspective.BioCryptoOpContract` for `p256_1core_xyzz_kg` on BIO Core 0 (mask `1#4`),
proving arbitrary non-host interleaving safety, IMEM preservation, zero pre-done traps, monotone
completion, constructive reachability, and timing-only constant-time. -/
noncomputable def p256_1core_xyzz_kg_bioContract :
    BioCryptoOpContract (List (BitVec 32)) 1#4 XyzzKgImemOk XyzzKgValidInput
      feedXyzzKgInput xyzzKgExpectedOut :=
  xyzzKgKahnSpec.toBioContract

/-- **Headline 4 (`p256_1core_xyzz_kg_safely`, ZERO Kraken TCB):**
`Safely cryptoEnvStepTrans` arbitrary-interleaving partial-correctness theorem for
`p256_1core_xyzz_kg` on `BioSystem`. -/
theorem p256_1core_xyzz_kg_safely {kWords : List (BitVec 32)} {bio0 : BioSystem}
    (hI : XyzzKgValidInput kWords) (hR : CryptoBioReadyState 1#4 XyzzKgImemOk bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => (bio.cores.get 0).trapped = true ∧
        (bio.shared.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧
        (bio.shared.fifos.get 3).entries.length = 1)
      (feedXyzzKgInput kWords bio0) :=
  xyzzKgKahnSpec.safely hI hR

/-- **Headline 5 (`p256_1core_xyzz_kg_fair_terminates`, ZERO Kraken TCB):**
`LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination for `p256_1core_xyzz_kg` on `BioSystem`
under arbitrary `IsCryptoEnvBioEvent` interleaving. -/
theorem p256_1core_xyzz_kg_fair_terminates {kWords : List (BitVec 32)} {bio0 : BioSystem}
    (hI : XyzzKgValidInput kWords) (hR : CryptoBioReadyState 1#4 XyzzKgImemOk bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedXyzzKgInput kWords bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : Kraken.WeakFairOn
      (fun i => 0 < (if ((tr i).cores.get 0).trapped then 0 else 1))
      (fun i => (if ((tr (i + 1)).cores.get 0).trapped then 0 else 1) <
        (if ((tr i).cores.get 0).trapped then 0 else 1))) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        ((tr i).shared.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧
        ((tr i).shared.fifos.get 3).entries.length = 1) :=
  xyzzKgKahnSpec.fair_terminates hI hR (fun bio => if (bio.cores.get 0).trapped then 0 else 1)
    (fun _ _ hv => by rw [hv.1])
    (fun bio cid clk hInv hen => by
      by_cases htr : (bio.cores.get 0).trapped = true
      · have htr' := xyzzKgKahnSpec.done_coreStep_mono kWords bio cid clk hInv htr hen
        dsimp only [xyzzKgKahnSpec] at htr'
        simp [htr, htr']
      · simp only [htr, Bool.false_eq_true, ↓reduceIte]; split <;> omega)
    (fun bio _ hz => by
      by_cases htr : (bio.cores.get 0).trapped = true
      · exact htr
      · simp [htr] at hz)
    tr evs h0 hEv hStep hFair

/-- **Headline 6 (`p256_1core_xyzz_kg_timing_ct_and_sram`, ZERO Kraken TCB):**
Erases `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) into exact `BioSystem.corePcTrace`
equality across ALL 4 BIO cores for ANY two valid secret scalars `k₁, k₂` (using ONLY
`.coreStep 0` events), paired with `ImemRam.qImemRam_obs_irrelevant` for private SRAM. -/
theorem p256_1core_xyzz_kg_timing_ct_and_sram {k1 k2 : List (BitVec 32)} {bio0 : BioSystem}
    (hI1 : XyzzKgValidInput k1) (hI2 : XyzzKgValidInput k2)
    (hR : CryptoBioReadyState 1#4 XyzzKgImemOk bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedXyzzKgInput k1 bio0) bioDone₁ ∧
      BioSystemSteps evs (feedXyzzKgInput k2 bio0) bioDone₂ ∧
      (bioDone₁.cores.get 0).trapped = true ∧ (bioDone₂.cores.get 0).trapped = true ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedXyzzKgInput k1 bio0) evs =
          corePcTrace cid (feedXyzzKgInput k2 bio0) evs) :=
  xyzzKgKahnSpec.timing_ct_with_private_sram hI1 hI2 hR

/-- **Headline 7 (`p256_1core_xyzz_kg_qPicoRv32`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift
of the entire `p256_1core_xyzz_kg` binary from `pc = 0#32` to clean halt at `0x0924#32` under
arbitrary `BusLive readys` wait states and arbitrary non-quantum streaming `envs`. -/
theorem p256_1core_xyzz_kg_qPicoRv32
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (kWords : List (BitVec 32)) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hValid : XyzzKgValidInput kWords)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 0 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : XyzzKgImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = kWords) (hF1 : (sh₀.fifos.get 1).entries = [])
    (hF2 : (sh₀.fifos.get 2).entries = []) (hF3 : (sh₀.fifos.get 3).entries = []) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ xyzzKgFullStepCount ∧
      stepEnvs.length = xyzzKgFullStepCount ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 c₀ sh₀ stepEnvs
      runPicoCoreStream 0 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x0924#32 ∧
      XyzzKgImemOk sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List (BitVec 30)),
      k ≤ xyzzKgFullStepCount ∧ pre.length = k ∧
      bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs pre) = (c, sh)
  let Post : BioCoreState → BioSharedState → Prop := fun c sh =>
    c.trapped = true ∧ c.pc = 0x0924#32 ∧ XyzzKgImemOk sh.imems ∧
    (sh.fifos.get 0).entries = [] ∧ (sh.fifos.get 1).entries = [] ∧
    (sh.fifos.get 2).entries = xyzzKgExpectedOut kWords ∧ (sh.fifos.get 3).entries.length = 1
  have hExecClks : ∀ clks : List (BitVec 30), clks.length = xyzzKgFullStepCount →
      ∃ c' sh' ops, XyzzExec c₀ sh₀ clks c' sh' ops xyzzKgFullPcs ∧ Post c' sh' := by
    intro clks hcl
    obtain ⟨c', sh', ops, xOut, hEx, hTr, hPc', hIm', hF0', hF1', hF2', hXL, hXV, hXlt, hF3'⟩ :=
      xyzzKg_core0_full_exec hValid.1
        (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hValid.2.1)
        (by rw [← xyzzKgWordsVal_eq_evalWords32]; exact hValid.2.2)
        (hcl.trans xyzzKgFullPcs_length.symm) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
    have hValEq : xyzzKgWordsVal xOut = (p256ScalarMul (xyzzKgWordsVal kWords) Gx Gy).1 := by
      rw [xyzzKgWordsVal_eq_evalWords32, hXV, xyzzKgWordsVal_eq_evalWords32]
    have hXOut : xOut = xyzzKgExpectedOut kWords :=
      words8_eq_natToWords32 hXL (by rw [← hValEq,
        xyzzKgWordsVal_eq_evalWords32]; exact hXlt) hValEq
    exact ⟨c', sh', ops, hEx, hTr, hPc', hIm', hF0', hF1', hF2'.trans hXOut, by rw [hF3']; rfl⟩
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 0 c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreL, hrun⟩
    by_cases hlt : k < xyzzKgFullStepCount
    · let full := pre ++ List.replicate (xyzzKgFullStepCount - k) 0#30
      obtain ⟨_, _, _, hEx, _⟩ := hExecClks full (by simp [full, hpreL]; omega)
      have htk : full.take k = pre := by simp [full, ← hpreL]
      have hsp := hEx.pre_at k (by simp [full, hpreL]; omega) (envs t)
      rw [htk, hrun] at hsp; exact hsp
    · have hkEq : pre.length = xyzzKgFullStepCount := by omega
      obtain ⟨c', sh', _, hEx, hPost⟩ := hExecClks pre hkEq
      have hEq := hEx.io.run_eq; rw [hrun] at hEq; cases hEq
      unfold StepPrecondStream StepPrecond; simp [hPost.1]
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 0 c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨k, pre, hkLe, hpreL, hrun⟩
    dsimp only
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : k < xyzzKgFullStepCount
    · refine ⟨k + 1, pre ++ [e.clkCount], by omega, by simp [hpreL], ?_⟩
      have hEnv1 : nonQuantumEnvs (pre ++ [e.clkCount]) = nonQuantumEnvs pre ++ [e] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        congr 2; dsimp only [e]; rw [hNoQEnv tWb]
      rw [hEnv1, bioCoreSteps_append, hrun]; rfl
    · have hkEq : pre.length = xyzzKgFullStepCount := by omega
      obtain ⟨c', sh', _, hEx, hPost⟩ := hExecClks pre hkEq
      have hEq := hEx.io.run_eq; rw [hrun] at hEq; cases hEq
      rw [stepCore_trapped_idempotent 0 c sh e hPost.1]
      exact ⟨xyzzKgFullStepCount, pre, Nat.le_refl _, hkEq, hrun⟩
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    KrakenKit.coreIoExec_to_qPicoRv32 0 q₀ c₀ sh₀ envs readys t₀ xyzzKgFullStepCount
      hLive hRel hNoQEnv Inv Post ⟨0, [], Nat.zero_le _, rfl, rfl⟩ hInvPre hInvNext
      (fun clks hcl =>
        let ⟨c', sh', ops, hEx, hP⟩ := hExecClks clks hcl
        ⟨c', sh', ops, xyzzKgFullPcs, hEx.io, hP⟩)
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost.1, hPost.2.1, hPost.2.2.1,
    hPost.2.2.2.1, hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
