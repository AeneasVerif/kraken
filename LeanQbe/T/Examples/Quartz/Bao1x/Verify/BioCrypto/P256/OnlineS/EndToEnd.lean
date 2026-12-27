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
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# End-to-End 1-BIO NIST P-256 Online-`s` Verification (`P256.OnlineS.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for the shipped zero-overlay Baochip-1x
1-BIO NIST P-256 ECDSA Phase-B firmware binary **`p256_1core_online_s`**:
1. **`p256_1core_online_s_blep001_cert`**: strict `BLEP-001` errata freedom & 4 KiB SRAM fit.
2. **`p256_1core_online_s_bioCore_exec`**: exact `BioIsa.bioCoreSteps` execution on Core 0 from
   `pc = 0#32` to clean halt trap at `pc = 0x0d8c#32` (`3,070` steps), draining `(r, d, z, k⁻¹)`
   from `FIFO0..3`, emitting canonical `s = k⁻¹ · (z + r · d) mod n256` (8 LE words) to `FIFO2`
   and exact 30-bit hardware cycle delta to `FIFO3`, preserving `ImemMatchesImage`.
3. **`p256_1core_online_s_bioContract`**: full `VexPerspective.BioCryptoOpContract` over
   `BioSystem` (arbitrary non-host interleaving safety, IMEM preservation, zero pre-done traps,
   constructive reachability, and timing-only constant-time).
4. **`p256_1core_online_s_safely`** & **`p256_1core_online_s_fair_terminates`**: `Safely`
   safety + `LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination under arbitrary interleaving.
5. **`p256_1core_online_s_timing_ct_and_sram`**: secret-independent `corePcTrace` equality
   across all 4 BIO cores (erasing `Kraken.RISCV.CT.byteStepCT` `CtProfile.bao1x`), paired with
   `ImemRam.qImemRam_obs_irrelevant`.
6. **`p256_1core_online_s_qPicoRv32`**: direct fabricated `1,202`-FF Quartz `qPicoRv32`
   (`runPicoCoreStream` + `CoreBoundaryRel`) lift under arbitrary `BusLive readys` wait states.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported signature (`Driver` is imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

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

/-- Exact total instruction step count of `p256_1core_online_s` (`pc = 0#32` to halt `0x0d8c`). -/
def onlineSFullStepCount : Nat := 3070

/-- Core 0 IMEM holds every 32-bit word of `p256_1core_online_s` (zero-Kraken-TCB alias). -/
abbrev OnlineSImemOk (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_1core_online_s

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
def onlineSWordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * onlineSWordsVal ws

/-- Little-endian `n`-word 32-bit encoding of a natural number `x`. -/
def natToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: natToWords32 n (x / 2 ^ 32)

/-- Input tuple `(r, d, z, kInv)` for `p256_1core_online_s` (8 LE 32-bit words each). -/
abbrev OnlineSInput :=
  List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

/-- Valid ECDSA Phase-B input: 8 words each, `r, d, kInv < n256`, arbitrary 256-bit `z`. -/
def OnlineSValidInput (inp : OnlineSInput) : Prop :=
  inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.1.length = 8 ∧ inp.2.2.2.length = 8 ∧
  onlineSWordsVal inp.1 < n256 ∧ onlineSWordsVal inp.2.1 < n256 ∧ onlineSWordsVal inp.2.2.2 < n256

/-- Host FIFO input feeder for `p256_1core_online_s`:
`r → FIFO0`, `d → FIFO1`, `z → FIFO2`, `kInv → FIFO3`. -/
def feedOnlineSInputs (inp : OnlineSInput) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords
    (hostPushFifoWords
      (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inp.1) ⟨1, by decide⟩ inp.2.1)
      ⟨2, by decide⟩ inp.2.2.1)
    ⟨3, by decide⟩ inp.2.2.2

/-- Exact canonical 8-word output `s = kInv · (z + r · d) mod n256` pushed to `FIFO2`. -/
def onlineSExpectedOut (inp : OnlineSInput) : List (BitVec 32) :=
  natToWords32 8
    ((onlineSWordsVal inp.2.2.2 *
      (onlineSWordsVal inp.2.2.1 + onlineSWordsVal inp.1 * onlineSWordsVal inp.2.1)) % n256)

theorem natToWords32_length (n x : Nat) : (natToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [natToWords32, ih]

theorem onlineSExpectedOut_length (inp : OnlineSInput) :
    (onlineSExpectedOut inp).length = 8 :=
  natToWords32_length 8 _

theorem onlineSWordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    onlineSWordsVal (natToWords32 n x) = x := by
  induction n generalizing x with
  | zero => simp [natToWords32, onlineSWordsVal]; omega
  | succ k ih =>
    simp only [natToWords32, onlineSWordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have hdiv : x / 2 ^ 32 < 2 ^ (32 * k) := by omega
    rw [ih (x / 2 ^ 32) hdiv]
    omega

theorem onlineSWordsVal_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → onlineSWordsVal xs = onlineSWordsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [onlineSWordsVal] at heq
    have hx := x.isLt; have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    have htl : onlineSWordsVal xs = onlineSWordsVal ys := by omega
    rw [hxy, onlineSWordsVal_inj (Nat.succ.inj hlen) htl]

theorem words8_eq_natToWords32 {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < n256) (hval : onlineSWordsVal ws = x) :
    ws = natToWords32 8 x := by
  have hlt256 : x < 2 ^ (32 * 8) := Nat.lt_trans hx n256_lt_pow256
  exact onlineSWordsVal_inj (hlen.trans (natToWords32_length 8 x).symm)
    (hval.trans (onlineSWordsVal_natToWords32 8 x hlt256).symm)

/-! ## 2. Headline 1: Static `BLEP-001` Errata Freedom & 4 KiB SRAM Fit -/

/-- **Headline 1 (`p256_1core_online_s_blep001_cert`, ZERO Kraken TCB):**
The exact linked `p256_1core_online_s` firmware binary passes Tier-2 `BioIsa.checkBioHalfwords`,
strict `BLEP-001` raw errata validation (`checkBlep001RawHalfwords`: zero `BUG1`/`EXT-rs1`,
`BUG2`, `PHANTOM-X30`, `C-BUG2`, `BUG3`, `FENCE`), zero inline pools, exact `.text`/`.rodata`
lengths, word alignment, and fits inside 4 KiB BIO SRAM (`imageBytes + peakStackBytes ≤ 4096`). -/
theorem p256_1core_online_s_blep001_cert :
    checkBioHalfwords p256_1core_online_s.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_1core_online_s.execHalfwords = true ∧
    p256_1core_online_s.textRegions.all checkP256TextRegion = true ∧
    p256_1core_online_s.textHalfwords.length * 2 = p256_1core_online_s.textBytes ∧
    p256_1core_online_s.rodataWords.length * 4 =
      ((p256_1core_online_s.rodataBytes + 3) / 4) * 4 ∧
    p256_1core_online_s.imageBytes + p256_1core_online_s.peakStackBytes ≤ 4096 ∧
    p256_1core_online_s.rodataBase % 4 = 0 ∧
    p256_1core_online_s.imageBytes % 4 = 0 :=
  checkP256CryptoImage_sound p256_1core_online_s p256_1core_online_s_cert

end

/-! ## 3. Private Bridges from `OnlineS.Driver` to Zero-Kraken `BioSystem` & `qPicoRv32` -/

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem onlineSWordsVal_eq_evalWords32 (ws : List (BitVec 32)) :
    onlineSWordsVal ws = evalWords32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [onlineSWordsVal, evalWords32_cons, ih]

private theorem feedOnlineSInputs_spec {inp : OnlineSInput} {bio0 : BioSystem}
    (hI : OnlineSValidInput inp) (hR : CryptoBioReadyState 1#4 OnlineSImemOk bio0) :
    let bio := feedOnlineSInputs inp bio0
    (bio.shared.fifos.get 0).entries = inp.1 ∧
    (bio.shared.fifos.get 1).entries = inp.2.1 ∧
    (bio.shared.fifos.get 2).entries = inp.2.2.1 ∧
    (bio.shared.fifos.get 3).entries = inp.2.2.2 ∧
    bio.cores = bio0.cores ∧ bio.coreEnabled = bio0.coreEnabled ∧
    bio.shared.imems = bio0.shared.imems := by
  have hE := hR.2.2.2.1
  have h0 := hostPushFifoWords_entries bio0 0 inp.1 (by rw [hE 0, hI.1]; decide)
  let b1 := hostPushFifoWords bio0 0 inp.1
  have h1 := hostPushFifoWords_entries b1 1 inp.2.1
    (by rw [h0.2.1 1 (by decide), hE 1, hI.2.1]; decide)
  let b2 := hostPushFifoWords b1 1 inp.2.1
  have h2 := hostPushFifoWords_entries b2 2 inp.2.2.1
    (by rw [h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2, hI.2.2.1]; decide)
  let b3 := hostPushFifoWords b2 2 inp.2.2.1
  have h3 := hostPushFifoWords_entries b3 3 inp.2.2.2
    (by
      rw [h2.2.1 3 (by decide), h1.2.1 3 (by decide), h0.2.1 3 (by decide), hE 3, hI.2.2.2.1]
      decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((hostPushFifoWords b3 3 inp.2.2.2).shared.fifos.get 0).entries = inp.1
    rw [h3.2.1 0 (by decide), h2.2.1 0 (by decide), h1.2.1 0 (by decide), h0.1, hE 0]; rfl
  · change ((hostPushFifoWords b3 3 inp.2.2.2).shared.fifos.get 1).entries = inp.2.1
    rw [h3.2.1 1 (by decide), h2.2.1 1 (by decide), h1.1, h0.2.1 1 (by decide), hE 1]; rfl
  · change ((hostPushFifoWords b3 3 inp.2.2.2).shared.fifos.get 2).entries = inp.2.2.1
    rw [h3.2.1 2 (by decide), h2.1, h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2]; rfl
  · change ((hostPushFifoWords b3 3 inp.2.2.2).shared.fifos.get 3).entries = inp.2.2.2
    rw [h3.1, h2.2.1 3 (by decide), h1.2.1 3 (by decide), h0.2.1 3 (by decide), hE 3]; rfl
  · exact h3.2.2.1.trans (h2.2.2.1.trans (h1.2.2.1.trans h0.2.2.1))
  · exact h3.2.2.2.1.trans (h2.2.2.2.1.trans (h1.2.2.2.1.trans h0.2.2.2.1))
  · exact h3.2.2.2.2.trans (h2.2.2.2.2.trans (h1.2.2.2.2.trans h0.2.2.2.2))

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
    rw [stepSystem_core0_trapped_eq sys clk htr]
    exact ih

private theorem runTrace_core0_eq_bioCoreSteps (sys : BioSystem) (clks : List (BitVec 30))
    (hen : sys.coreEnabled.get 0 = true) :
    let (c', sh') := bioCoreSteps 0 (sys.cores.get 0) sys.shared (nonQuantumEnvs clks)
    runTrace sys (clks.map fun clk => BioEvent.coreStep 0 clk) =
      { sys with cores := sys.cores.set 0 c', shared := sh' } := by
  exact (bioSystemSteps_eq_runTrace (bioSystemSteps_coreRun_lift sys 0 clks hen)).symm

private theorem onlineS_core0_prefix_props {inp : OnlineSInput} {bio0 : BioSystem}
    (hI : OnlineSValidInput inp) (hR : CryptoBioReadyState 1#4 OnlineSImemOk bio0)
    (clks : List (BitVec 30)) :
    let s := runTrace (feedOnlineSInputs inp bio0) (clks.map fun clk => BioEvent.coreStep 0 clk)
    OnlineSImemOk s.shared.imems ∧
    (∀ c : CoreId, s.coreEnabled.get c = (1#4 : BitVec 4).getLsbD c.val) ∧
    (∀ c : CoreId, c ≠ 0 → (s.cores.get c).trapped = false) ∧
    NoQuantumAccess 0 (s.cores.get 0) s.shared ∧
    KrakenKit.BioCoreGpioIrrel 0 (s.cores.get 0) s.shared ∧
    (clks.length < onlineSFullStepCount → (s.cores.get 0).trapped = false) ∧
    (onlineSFullStepCount ≤ clks.length →
      (s.cores.get 0).trapped = true ∧
      (s.shared.fifos.get 2).entries = onlineSExpectedOut inp ∧
      (s.shared.fifos.get 3).entries.length = 1) := by
  have hF := feedOnlineSInputs_spec hI hR
  let b := feedOnlineSInputs inp bio0
  have hEn0 : b.coreEnabled.get 0 = true := by rw [hF.2.2.2.2.2.1, hR.1 0]; decide
  have hC0 := hR.2.1 0 (by decide)
  have hRun (cs : List (BitVec 30)) :
      runTrace b (cs.map fun clk => BioEvent.coreStep 0 clk) =
        { b with
          cores := b.cores.set 0 (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs cs)).1,
          shared := (bioCoreSteps 0 (b.cores.get 0) b.shared (nonQuantumEnvs cs)).2 } :=
    runTrace_core0_eq_bioCoreSteps b cs hEn0
  have hFull (full : List (BitVec 30)) (hL : full.length = onlineSFullPcs.length) :
      ∃ c' sh' ops,
        OnlineSExec (b.cores.get 0) b.shared full c' sh' ops onlineSFullPcs ∧
        c'.trapped = true ∧ OnlineSImemLoaded sh'.imems ∧
        (sh'.fifos.get 2).entries = onlineSExpectedOut inp ∧
        (sh'.fifos.get 3).entries.length = 1 := by
    have ⟨c', sh', ops, sWords, hEx, hTr, _, hIm', _, _, hF2', hSL, hSV, _, hF3'⟩ :=
      onlineS_core0_full_exec (c₀ := b.cores.get 0) (sh₀ := b.shared)
        hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hI.2.2.2.2.1)
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hI.2.2.2.2.2.1)
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hI.2.2.2.2.2.2)
        hL (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    have hEqOut : sWords = onlineSExpectedOut inp := by
      refine words8_eq_natToWords32 hSL (Nat.mod_lt _ n256_pos) ?_
      rw [onlineSWordsVal_eq_evalWords32, hSV,
        onlineSWordsVal_eq_evalWords32, onlineSWordsVal_eq_evalWords32,
        onlineSWordsVal_eq_evalWords32, onlineSWordsVal_eq_evalWords32]
    exact ⟨c', sh', ops, hEx, hTr, hIm', hEqOut ▸ hF2', by rw [hF3']; rfl⟩
  by_cases hlt : clks.length < onlineSFullStepCount
  · let full := clks ++ List.replicate (onlineSFullStepCount - clks.length) 0#30
    have hFL : full.length = onlineSFullPcs.length := by
      rw [List.length_append, List.length_replicate, onlineSFullPcs_length]
      dsimp only [onlineSFullStepCount] at hlt ⊢; omega
    obtain ⟨_, _, _, hEx, _, _, _, _⟩ := hFull full hFL
    have htk : full.take clks.length = clks := by simp [full]
    have hImK := hEx.imem_at clks.length
      (by rw [hFL, onlineSFullPcs_length]; dsimp only [onlineSFullStepCount] at hlt; omega)
    have hSafeK := hEx.io.prefix_safe clks.length
      (by rw [hFL, onlineSFullPcs_length]; dsimp only [onlineSFullStepCount] at hlt; exact hlt)
    rw [htk] at hImK hSafeK
    dsimp only at hSafeK
    rw [hRun clks]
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
  · have hge : onlineSFullStepCount ≤ clks.length := Nat.le_of_not_lt hlt
    let pre := clks.take onlineSFullStepCount
    let suf := clks.drop onlineSFullStepCount
    have hPreL : pre.length = onlineSFullPcs.length := by
      rw [List.length_take, onlineSFullPcs_length]
      dsimp only [onlineSFullStepCount] at hge ⊢
      omega
    obtain ⟨c', sh', _, hEx, hTr, hIm', hF2', hF3'⟩ := hFull pre hPreL
    have hEqPre : runTrace b (pre.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 c', shared := sh' } := by
      rw [hRun pre, hEx.io.run_eq]
    have hEqAll : runTrace b (clks.map fun clk => BioEvent.coreStep 0 clk) =
        { b with cores := b.cores.set 0 c', shared := sh' } := by
      have hSp : clks = pre ++ suf := (List.take_append_drop onlineSFullStepCount clks).symm
      rw [hSp, List.map_append]
      unfold runTrace; rw [List.foldl_append]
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

private noncomputable def onlineSKahnSpec :
    KrakenKit.KahnMultiCoreSpec OnlineSInput 1#4 OnlineSImemOk OnlineSValidInput
      feedOnlineSInputs onlineSExpectedOut where
  KInv := fun inp bio =>
    OnlineSValidInput inp ∧
    ∃ bio0, CryptoBioReadyState 1#4 OnlineSImemOk bio0 ∧
      ∃ clks : List (BitVec 30),
        BioCryptoViewEq bio
          (runTrace (feedOnlineSInputs inp bio0) (clks.map fun clk => BioEvent.coreStep 0 clk))
  KDone := fun bio => (bio.cores.get 0).trapped = true
  inv_viewEq := fun _ _ _ hv ⟨hI, bio0, hR, clks, hv0⟩ => ⟨hI, bio0, hR, clks, hv.symm.trans hv0⟩
  done_viewEq := fun _ _ hv hd => hv.1 ▸ hd
  no_quantum := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ cid hen => by
    have hP := onlineS_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 : (runTrace (feedOnlineSInputs inp bio0)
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
  feed_pcs_eq := fun inp₁ inp₂ bio0 hI1 hI2 hR cid => by
    have h1 := feedOnlineSInputs_spec hI1 hR
    have h2 := feedOnlineSInputs_spec hI2 hR
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
  init_ok := fun inp bio0 hI hR => ⟨hI, bio0, hR, [], BioCryptoViewEq.refl _⟩
  coreStep_preserves := fun inp bio cid clk ⟨hI, bio0, hR, clks, hv⟩ hen => by
    have hP := onlineS_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 := hv.2.1 ▸ hen; rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ => dsimp only at h1; exact absurd h1 (by decide)
    subst hCid0
    have hStepV := KrakenKit.stepSystem_coreStep_viewEq_of_gpioIrrel 0 clk hv.symm
      (fun _ => hP.2.2.2.2.1)
    have hApp : runTrace (feedOnlineSInputs inp bio0)
          ((clks ++ [clk]).map fun c => BioEvent.coreStep 0 c) =
        (stepSystem
          (runTrace (feedOnlineSInputs inp bio0) (clks.map fun c => BioEvent.coreStep 0 c))
          (.coreStep 0 clk)).1 := by
      simp [runTrace, List.map_append]
    exact ⟨hI, bio0, hR, clks ++ [clk], hApp ▸ hStepV.symm⟩
  imem_preserved := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ => by
    rw [hv.2.2.1]; exact (onlineS_core0_prefix_props hI hR clks).1
  no_pre_done_traps := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ hnd cid => by
    have hP := onlineS_core0_prefix_props hI hR clks
    rw [hv.1]
    by_cases h0 : cid = 0
    · subst h0
      by_cases hlt : clks.length < onlineSFullStepCount
      · exact hP.2.2.2.2.2.1 hlt
      · exact absurd (hv.1 ▸ (hP.2.2.2.2.2.2 (Nat.le_of_not_lt hlt)).1) hnd
    · exact hP.2.2.1 cid h0
  done_coreStep_mono := fun inp bio cid clk ⟨hI, bio0, hR, clks, hv⟩ hdone hen => by
    have hP := onlineS_core0_prefix_props hI hR clks
    have hCid0 : cid = 0 := by
      have h1 := hv.2.1 ▸ hen; rw [hP.2.1 cid] at h1
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ => dsimp only at h1; exact absurd h1 (by decide)
    subst hCid0
    rw [stepSystem_core0_trapped_eq bio clk hdone]; exact hdone
  done_exact_output := fun inp bio ⟨hI, bio0, hR, clks, hv⟩ hdone => by
    have hP := onlineS_core0_prefix_props hI hR clks
    have hge : onlineSFullStepCount ≤ clks.length := by
      by_cases hlt : clks.length < onlineSFullStepCount
      · have hF := hP.2.2.2.2.2.1 hlt
        rw [← hv.1] at hF; rw [hdone] at hF; cases hF
      · omega
    obtain ⟨_, hF2, hF3⟩ := hP.2.2.2.2.2.2 hge
    exact ⟨hv.2.2.2.1 ▸ hF2, onlineSExpectedOut_length inp, hv.2.2.2.1 ▸ hF3⟩
  plan := [{ cid := 0, clks := List.replicate onlineSFullStepCount 0#30,
             pcs := onlineSFullPcs, postPc := 0x0d8c#32 }]
  plan_exec := fun inp bio0 hI hR => by
    have hF := feedOnlineSInputs_spec hI hR
    let b := feedOnlineSInputs inp bio0
    have hEn0 : b.coreEnabled.get 0 = true := by rw [hF.2.2.2.2.2.1, hR.1 0]; decide
    have hC0 := hR.2.1 0 (by decide)
    obtain ⟨c', sh', _, _, hEx, hTr, hPc', _, _, _, _, _, _, _, _⟩ :=
      onlineS_core0_full_exec (c₀ := b.cores.get 0) (sh₀ := b.shared)
        (clks := List.replicate onlineSFullStepCount 0#30)
        hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hI.2.2.2.2.1)
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hI.2.2.2.2.2.1)
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hI.2.2.2.2.2.2)
        (by rw [List.length_replicate, onlineSFullPcs_length]; rfl)
        (hF.2.2.2.2.1 ▸ hC0.2.1) (hF.2.2.2.2.1 ▸ hC0.2.2.1) (hF.2.2.2.2.1 ▸ hC0.1)
        (hF.2.2.2.2.2.2 ▸ hR.2.2.2.2.2.2) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    let bioDone : BioSystem := { b with cores := b.cores.set 0 c', shared := sh' }
    refine ⟨bioDone, .cons hEn0 hEx.io hPc' (.nil bioDone), ?_⟩
    dsimp only [bioDone]; rw [Vec4.get_set_same]; exact hTr

/-! ## 4. Exported Zero-Kraken-TCB Top-Level Verification Headlines -/

public section

/-- **Headline 2 (`p256_1core_online_s_bioCore_exec`, ZERO Kraken TCB):**
For ANY valid ECDSA Phase-B input `inp = (r, d, z, kInv)` (arbitrary 256-bit `z`, zero
pre-reduction) and ANY non-quantum clock schedule `clks` of length `onlineSFullStepCount = 3070`,
executing `p256_1core_online_s` on BIO Core 0 via `BioIsa.bioCoreSteps`:
- halts cleanly in `trapped = true` at `pc = 0x0d8c#32`,
- preserves `ImemMatchesImage (sh'.imems.get 0) p256_1core_online_s`,
- drains `FIFO0` and `FIFO1` to `[]`,
- emits exact canonical `s = kInv · (z + r · d) mod n256 < n256` (`onlineSExpectedOut inp`,
  8 LE words) into `FIFO2`, satisfying `(k · s) mod n256 = (z + r · d) mod n256` whenever
  `(k · kInv) mod n256 = 1`, and
- emits the exact 30-bit hardware cycle delta `0#2 ++ (clks[3020] - clks[93])` into `FIFO3`. -/
theorem p256_1core_online_s_bioCore_exec
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (inp : OnlineSInput) (clks : List (BitVec 30))
    (hValid : OnlineSValidInput inp)
    (hLen : clks.length = onlineSFullStepCount)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : OnlineSImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = inp.1) (hF1 : (sh₀.fifos.get 1).entries = inp.2.1)
    (hF2 : (sh₀.fifos.get 2).entries = inp.2.2.1) (hF3 : (sh₀.fifos.get 3).entries = inp.2.2.2) :
    let (c', sh') :=
      bioCoreSteps 0 c₀ sh₀ (clks.map fun clk => { quantum := false, clkCount := clk })
    let sVal := onlineSWordsVal (sh'.fifos.get 2).entries
    c'.trapped = true ∧
    c'.pc = 0x0d8c#32 ∧
    OnlineSImemOk sh'.imems ∧
    (sh'.fifos.get 0).entries = [] ∧
    (sh'.fifos.get 1).entries = [] ∧
    (sh'.fifos.get 2).entries = onlineSExpectedOut inp ∧
    sVal = (onlineSWordsVal inp.2.2.2 *
      (onlineSWordsVal inp.2.2.1 + onlineSWordsVal inp.1 * onlineSWordsVal inp.2.1)) % n256 ∧
    sVal < n256 ∧
    (∀ k : Nat, (k * onlineSWordsVal inp.2.2.2) % n256 = 1 →
      (k * sVal) % n256 =
        (onlineSWordsVal inp.2.2.1 + onlineSWordsVal inp.1 * onlineSWordsVal inp.2.1) % n256) ∧
    (sh'.fifos.get 3).entries =
      [0#2 ++ (clks.getD 3020 0#30 - clks.getD 93 0#30)] := by
  obtain ⟨c', sh', _, sWords, hEx, hTr, hPc', hIm', hF0', hF1', hF2', hSL, hSV, hSlt, hF3'⟩ :=
    onlineS_core0_full_exec hValid.1 hValid.2.1 hValid.2.2.1 hValid.2.2.2.1
      (by rw [← onlineSWordsVal_eq_evalWords32]; exact hValid.2.2.2.2.1)
      (by rw [← onlineSWordsVal_eq_evalWords32]; exact hValid.2.2.2.2.2.1)
      (by rw [← onlineSWordsVal_eq_evalWords32]; exact hValid.2.2.2.2.2.2)
      (hLen.trans onlineSFullPcs_length.symm) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hRun := hEx.io.run_eq
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun]
  dsimp only
  have hValEq : onlineSWordsVal sWords =
      (onlineSWordsVal inp.2.2.2 *
        (onlineSWordsVal inp.2.2.1 + onlineSWordsVal inp.1 * onlineSWordsVal inp.2.1)) % n256 := by
    rw [onlineSWordsVal_eq_evalWords32, hSV,
      onlineSWordsVal_eq_evalWords32, onlineSWordsVal_eq_evalWords32,
      onlineSWordsVal_eq_evalWords32, onlineSWordsVal_eq_evalWords32]
  have hSOut : sWords = onlineSExpectedOut inp :=
    words8_eq_natToWords32 hSL (Nat.mod_lt _ n256_pos) hValEq
  refine ⟨hTr, hPc', hIm', hF0', hF1', hF2'.trans hSOut, hF2' ▸ hValEq,
    hF2' ▸ (onlineSWordsVal_eq_evalWords32 sWords ▸ hSlt), fun k hinv => ?_, ?_⟩
  · rw [hF2', hValEq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_mod (k * onlineSWordsVal inp.2.2.2), hinv, Nat.one_mul, Nat.mod_mod]
  · simpa [onlineSComputeLeak_pcs_length] using hF3'

/-- **Headline 3 (`p256_1core_online_s_bioContract`, ZERO Kraken TCB):**
Complete `VexPerspective.BioCryptoOpContract` for `p256_1core_online_s` on BIO Core 0
(mask `1#4`), proving arbitrary non-host interleaving safety, IMEM preservation, zero pre-done
traps, monotone completion, constructive reachability, and timing-only constant-time. -/
noncomputable def p256_1core_online_s_bioContract :
    BioCryptoOpContract OnlineSInput 1#4 OnlineSImemOk OnlineSValidInput
      feedOnlineSInputs onlineSExpectedOut :=
  onlineSKahnSpec.toBioContract

/-- **Headline 4 (`p256_1core_online_s_safely`, ZERO Kraken TCB):**
`Safely cryptoEnvStepTrans` arbitrary-interleaving partial-correctness theorem for
`p256_1core_online_s` on `BioSystem`. -/
theorem p256_1core_online_s_safely {inp : OnlineSInput} {bio0 : BioSystem}
    (hI : OnlineSValidInput inp) (hR : CryptoBioReadyState 1#4 OnlineSImemOk bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => (bio.cores.get 0).trapped = true ∧
        (bio.shared.fifos.get 2).entries = onlineSExpectedOut inp ∧
        (bio.shared.fifos.get 3).entries.length = 1)
      (feedOnlineSInputs inp bio0) :=
  onlineSKahnSpec.safely hI hR

/-- **Headline 5 (`p256_1core_online_s_fair_terminates`, ZERO Kraken TCB):**
`LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination for `p256_1core_online_s` on `BioSystem`
under arbitrary `IsCryptoEnvBioEvent` interleaving. -/
theorem p256_1core_online_s_fair_terminates {inp : OnlineSInput} {bio0 : BioSystem}
    (hI : OnlineSValidInput inp) (hR : CryptoBioReadyState 1#4 OnlineSImemOk bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedOnlineSInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : Kraken.WeakFairOn
      (fun i => 0 < (if ((tr i).cores.get 0).trapped then 0 else 1))
      (fun i => (if ((tr (i + 1)).cores.get 0).trapped then 0 else 1) <
        (if ((tr i).cores.get 0).trapped then 0 else 1))) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        ((tr i).shared.fifos.get 2).entries = onlineSExpectedOut inp ∧
        ((tr i).shared.fifos.get 3).entries.length = 1) :=
  onlineSKahnSpec.fair_terminates hI hR (fun bio => if (bio.cores.get 0).trapped then 0 else 1)
    (fun _ _ hv => by rw [hv.1])
    (fun bio cid clk hInv hen => by
      by_cases htr : (bio.cores.get 0).trapped = true
      · have htr' := onlineSKahnSpec.done_coreStep_mono inp bio cid clk hInv htr hen
        dsimp only [onlineSKahnSpec] at htr'
        simp [htr, htr']
      · simp only [htr, Bool.false_eq_true, ↓reduceIte]; split <;> omega)
    (fun bio _ hz => by
      by_cases htr : (bio.cores.get 0).trapped = true
      · exact htr
      · simp [htr] at hz)
    tr evs h0 hEv hStep hFair

/-- **Headline 6 (`p256_1core_online_s_timing_ct_and_sram`, ZERO Kraken TCB):**
Erases `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) into exact `BioSystem.corePcTrace`
equality across ALL 4 BIO cores for ANY two valid secret inputs `inp₁, inp₂` (using ONLY
`.coreStep 0` events), paired with `ImemRam.qImemRam_obs_irrelevant` for private SRAM. -/
theorem p256_1core_online_s_timing_ct_and_sram {inp₁ inp₂ : OnlineSInput} {bio0 : BioSystem}
    (hI1 : OnlineSValidInput inp₁) (hI2 : OnlineSValidInput inp₂)
    (hR : CryptoBioReadyState 1#4 OnlineSImemOk bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedOnlineSInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedOnlineSInputs inp₂ bio0) bioDone₂ ∧
      (bioDone₁.cores.get 0).trapped = true ∧ (bioDone₂.cores.get 0).trapped = true ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedOnlineSInputs inp₁ bio0) evs =
          corePcTrace cid (feedOnlineSInputs inp₂ bio0) evs) :=
  onlineSKahnSpec.timing_ct_with_private_sram hI1 hI2 hR

/-- **Headline 7 (`p256_1core_online_s_qPicoRv32`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift
of the entire `p256_1core_online_s` binary from `pc = 0#32` to clean halt at `0x0d8c#32` under
arbitrary `BusLive readys` wait states and arbitrary non-quantum streaming `envs`. -/
theorem p256_1core_online_s_qPicoRv32
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (inp : OnlineSInput) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hValid : OnlineSValidInput inp)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel 0 q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : OnlineSImemOk sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = inp.1) (hF1 : (sh₀.fifos.get 1).entries = inp.2.1)
    (hF2 : (sh₀.fifos.get 2).entries = inp.2.2.1) (hF3 : (sh₀.fifos.get 3).entries = inp.2.2.2) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ onlineSFullStepCount ∧
      stepEnvs.length = onlineSFullStepCount ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps 0 c₀ sh₀ stepEnvs
      runPicoCoreStream 0 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x0d8c#32 ∧
      OnlineSImemOk sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = onlineSExpectedOut inp ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List (BitVec 30)),
      k ≤ onlineSFullStepCount ∧ pre.length = k ∧
      bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs pre) = (c, sh)
  let Post : BioCoreState → BioSharedState → Prop := fun c sh =>
    c.trapped = true ∧ c.pc = 0x0d8c#32 ∧ OnlineSImemOk sh.imems ∧
    (sh.fifos.get 0).entries = [] ∧ (sh.fifos.get 1).entries = [] ∧
    (sh.fifos.get 2).entries = onlineSExpectedOut inp ∧ (sh.fifos.get 3).entries.length = 1
  have hExecClks : ∀ clks : List (BitVec 30), clks.length = onlineSFullStepCount →
      ∃ c' sh' ops, OnlineSExec c₀ sh₀ clks c' sh' ops onlineSFullPcs ∧ Post c' sh' := by
    intro clks hcl
    obtain ⟨c', sh', ops, sWords, hEx, hTr, hPc', hIm', hF0', hF1', hF2', hSL, hSV, _, hF3'⟩ :=
      onlineS_core0_full_exec hValid.1 hValid.2.1 hValid.2.2.1 hValid.2.2.2.1
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hValid.2.2.2.2.1)
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hValid.2.2.2.2.2.1)
        (by rw [← onlineSWordsVal_eq_evalWords32]; exact hValid.2.2.2.2.2.2)
        (hcl.trans onlineSFullPcs_length.symm) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
    have hValEq : onlineSWordsVal sWords =
        (onlineSWordsVal inp.2.2.2 *
          (onlineSWordsVal inp.2.2.1 +
            onlineSWordsVal inp.1 * onlineSWordsVal inp.2.1)) % n256 := by
      rw [onlineSWordsVal_eq_evalWords32, hSV,
        onlineSWordsVal_eq_evalWords32, onlineSWordsVal_eq_evalWords32,
        onlineSWordsVal_eq_evalWords32, onlineSWordsVal_eq_evalWords32]
    have hSOut : sWords = onlineSExpectedOut inp :=
      words8_eq_natToWords32 hSL (Nat.mod_lt _ n256_pos) hValEq
    exact ⟨c', sh', ops, hEx, hTr, hPc', hIm', hF0', hF1', hF2'.trans hSOut, by rw [hF3']; rfl⟩
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 0 c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreL, hrun⟩
    by_cases hlt : k < onlineSFullStepCount
    · let full := pre ++ List.replicate (onlineSFullStepCount - k) 0#30
      obtain ⟨_, _, _, hEx, _⟩ := hExecClks full (by simp [full, hpreL]; omega)
      have htk : full.take k = pre := by simp [full, ← hpreL]
      have hsp := hEx.pre_at k (by simp [full, hpreL]; omega) (envs t)
      rw [htk, hrun] at hsp; exact hsp
    · have hkEq : pre.length = onlineSFullStepCount := by omega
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
    have hqF : e.quantum = false := hNoQEnv tWb
    by_cases hlt : k < onlineSFullStepCount
    · refine ⟨k + 1, pre ++ [e.clkCount], by omega, by simp [hpreL], ?_⟩
      have hEnv1 : nonQuantumEnvs (pre ++ [e.clkCount]) =
          nonQuantumEnvs pre ++ [e] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        congr 2; dsimp only [e]; rw [hNoQEnv tWb]
      rw [hEnv1, bioCoreSteps_append, hrun]; rfl
    · have hkEq : pre.length = onlineSFullStepCount := by omega
      obtain ⟨c', sh', _, hEx, hPost⟩ := hExecClks pre hkEq
      have hEq := hEx.io.run_eq; rw [hrun] at hEq; cases hEq
      rw [stepCore_trapped_idempotent 0 c sh e hPost.1]
      exact ⟨onlineSFullStepCount, pre, Nat.le_refl _, hkEq, hrun⟩
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    KrakenKit.coreIoExec_to_qPicoRv32 0 q₀ c₀ sh₀ envs readys t₀ onlineSFullStepCount
      hLive hRel hNoQEnv Inv Post ⟨0, [], Nat.zero_le _, rfl, rfl⟩ hInvPre hInvNext
      (fun clks hcl =>
        let ⟨c', sh', ops, hEx, hP⟩ := hExecClks clks hcl
        ⟨c', sh', ops, onlineSFullPcs, hEx.io, hP⟩)
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost.1, hPost.2.1, hPost.2.2.1,
    hPost.2.2.2.1, hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
