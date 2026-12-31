/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsSingle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Shared Zero-Kraken-TCB Foundation for 1-BIO P-256 XYZZ ECDSA (`P256.XyzzEcdsa1Bio.Common`)

Zero-Kraken-TCB foundation for the linked 3,804-byte Baochip-1x 1-BIO NIST P-256 ECDSA signer
**`p256_1core_xyzz_ecdsa`** (`text = 2,668 B`, `rodata = 1,136 B`, `stack = 288 B`,
`total = 4,092 / 4,096 B`, `blep001 = 0`):
1. Image halfword/word layout (`xyzzTextHws`, `xyzzRodataWords`, `xyzzImemWords`), `XyzzImemLoaded`
   / `XyzzImemOk`, and static SRAM + `BLEP-001` certificate (`p256_xyzz_ecdsa_1bio_blep001_cert`).
2. Local 4 KiB SRAM word-array read/write primitives (`xyzzReadWords`, `xyzzWriteWords`) with
   disjoint-interval frame lemmas and stack-write preservation of `XyzzImemLoaded`.
3. Little-endian radix-`2^32` word-list decoding/encoding (`xyzzWordsVal`, `xyzzNatToWords32`),
   32-bit carry/borrow arithmetic helpers, and shared-state frame predicates (`XyzzNonFifoFrame`,
   `XyzzFullFrame`).
4. Side-channel observation classification (`XyzzMemAccessClass`, `XyzzObsStepClass`): exact
   `(isStore, addr, width)` everywhere outside the private-SRAM `tbl_2x4` table `[0x0adc, 0x0edc)`
   and exact `(isStore = false, width = 4, privTblRead)` inside `[0x0adc, 0x0edc)`.
5. Architectural input/output specification (`XyzzEcdsaInput`, `XyzzEcdsaValidInput`,
   `xyzzExpectedR`, `xyzzExpectedS`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Linked Image Layout, `XyzzImemLoaded`, & Static `BLEP-001` Certificate -/

/-- Exact linked `.text` halfword stream of `p256_1core_xyzz_ecdsa` (`1,334` halfwords = `2,668 B`).
-/
noncomputable def xyzzTextHws : List (BitVec 16) :=
  p256_1core_xyzz_ecdsa.textHalfwords

/-- Exact linked `.rodata` 32-bit word stream of `p256_1core_xyzz_ecdsa` (`284` words = `1,136 B`).
-/
noncomputable def xyzzRodataWords : List (BitVec 32) :=
  p256_1core_xyzz_ecdsa.rodataWords

/-- Exact 951-word 32-bit IMEM image of `p256_1core_xyzz_ecdsa` (`667` `.text` + `284` `.rodata`).
-/
noncomputable def xyzzImemWords : List (BitVec 32) :=
  imemWordsOfImage p256_1core_xyzz_ecdsa

/-- Core 0's 4 KiB local SRAM holds every 32-bit word (`0..950`) of `p256_1core_xyzz_ecdsa`. -/
abbrev XyzzImemLoaded (im : Imem) : Prop :=
  ImemMatchesImage im p256_1core_xyzz_ecdsa

/-- `Vec4 Imem` alias: Core 0's IMEM matches `p256_1core_xyzz_ecdsa`. -/
abbrev XyzzImemOk (imems : Vec4 Imem) : Prop :=
  XyzzImemLoaded (imems.get 0)

theorem xyzz_static_sizes :
    p256_1core_xyzz_ecdsa.textBytes = 2668 ∧
    p256_1core_xyzz_ecdsa.rodataBytes = 1136 ∧
    p256_1core_xyzz_ecdsa.rodataBase = 0x0a6c ∧
    p256_1core_xyzz_ecdsa.imageBytes = 3804 ∧
    p256_1core_xyzz_ecdsa.peakStackBytes = 288 ∧
    p256_1core_xyzz_ecdsa.imageBytes + p256_1core_xyzz_ecdsa.peakStackBytes = 4092 := by
  decide

/-- **Static `BLEP-001` & 4 KiB SRAM Fit Certificate (`p256_xyzz_ecdsa_1bio_blep001_cert`):**
`p256_1core_xyzz_ecdsa` passes Tier-2 `checkBioHalfwords`, strict `checkBlep001RawHalfwords`
(`blep001 = 0`), text-region validation, exact `.text`/`.rodata` sizing (`3,804 + 288 = 4,092 B
≤ 4,096 B`), and 4-byte alignment. -/
theorem p256_xyzz_ecdsa_1bio_blep001_cert :
    checkBioHalfwords p256_1core_xyzz_ecdsa.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_1core_xyzz_ecdsa.execHalfwords = true ∧
    p256_1core_xyzz_ecdsa.textRegions.all checkP256TextRegion = true ∧
    p256_1core_xyzz_ecdsa.textHalfwords.length * 2 = p256_1core_xyzz_ecdsa.textBytes ∧
    p256_1core_xyzz_ecdsa.rodataWords.length * 4 =
      ((p256_1core_xyzz_ecdsa.rodataBytes + 3) / 4) * 4 ∧
    p256_1core_xyzz_ecdsa.imageBytes + p256_1core_xyzz_ecdsa.peakStackBytes ≤ 4096 ∧
    p256_1core_xyzz_ecdsa.rodataBase % 4 = 0 ∧
    p256_1core_xyzz_ecdsa.imageBytes % 4 = 0 :=
  checkP256CryptoImage_sound p256_1core_xyzz_ecdsa p256_1core_xyzz_ecdsa_cert

theorem xyzzTextHws_length : xyzzTextHws.length = 1334 := by
  have h := p256_xyzz_ecdsa_1bio_blep001_cert.2.2.2.1
  have hb := xyzz_static_sizes.1
  unfold xyzzTextHws
  omega

theorem xyzzRodataWords_length : xyzzRodataWords.length = 284 := by
  have h := p256_xyzz_ecdsa_1bio_blep001_cert.2.2.2.2.1
  have hb := xyzz_static_sizes.2.1
  unfold xyzzRodataWords
  omega

theorem xyzzTextWords_length :
    (packHalfwordsToWords32 p256_1core_xyzz_ecdsa.textHalfwords).length = 667 := by
  rw [packHalfwordsToWords32_length]
  have h := xyzzTextHws_length
  unfold xyzzTextHws at h
  omega

theorem xyzzImemWords_length : xyzzImemWords.length = 951 := by
  simp only [xyzzImemWords, imemWordsOfImage, List.length_append, xyzzTextWords_length]
  have hr := xyzzRodataWords_length
  unfold xyzzRodataWords at hr
  omega

theorem xyzzImemWords_rodata_eq (i : Nat) (hi : i < 284) :
    xyzzImemWords[667 + i]'(by rw [xyzzImemWords_length]; omega) =
      xyzzRodataWords[i]'(by rw [xyzzRodataWords_length]; exact hi) := by
  have hge : (packHalfwordsToWords32 p256_1core_xyzz_ecdsa.textHalfwords).length ≤ 667 + i := by
    rw [xyzzTextWords_length]
    omega
  simp only [xyzzImemWords, imemWordsOfImage]
  rw [List.getElem_append_right hge]
  simp only [xyzzTextWords_length, Nat.add_sub_cancel_left, xyzzRodataWords]

/-- Writing to any stack word (`idx ≥ 951`, byte address `[0x0edc, 0x1000)`) preserves
`XyzzImemLoaded`. -/
theorem xyzzImemLoaded_writeWord_stack {im : Imem} (him : XyzzImemLoaded im)
    {idx : BitVec 10} (hge : 951 ≤ idx.toNat) (v : BitVec 32) :
    XyzzImemLoaded (im.writeWord idx v) := by
  intro i hi
  have hlt : i < 951 := by
    change i < xyzzImemWords.length at hi
    rw [xyzzImemWords_length] at hi
    exact hi
  have hne : idx ≠ BitVec.ofNat 10 i := by
    intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hn
    omega
  rw [WordMem.readWord_writeWord_ne im hne v]
  exact him i hi

/-- Load `p256_1core_xyzz_ecdsa` at word `0` of an `Imem`. -/
noncomputable def xyzzLoadImem (im : Imem) : Imem :=
  im.loadWords 0#10 xyzzImemWords

private theorem loadWords_go_pres_xyzz {n : Nat} {base : BitVec n} {idx : Nat} :
    ∀ (xs : List (BitVec 32)) (j : Nat) (m : WordMem n),
      idx < j → j + xs.length ≤ 2 ^ n →
      (WordMem.loadWords.go base j m xs).readWord (base + BitVec.ofNat n idx) =
        m.readWord (base + BitVec.ofNat n idx)
  | [], _, _, _, _ => rfl
  | x :: xs, j, m, hlt, hbd => by
    simp only [WordMem.loadWords.go, List.length_cons] at hbd ⊢
    rw [loadWords_go_pres_xyzz xs (j + 1) _ (by omega) (by omega)]
    refine WordMem.readWord_writeWord_ne m (fun heq => ?_) x
    have h1 : BitVec.ofNat n j = BitVec.ofNat n idx := by
      simpa [BitVec.add_comm base] using congrArg (· - base) heq
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega

private theorem readWord_loadWords_go_xyzz {n : Nat} :
    ∀ (ws : List (BitVec 32)) (idx : Nat) (m : WordMem n) (base : BitVec n) (k : Nat)
      (hk : k < ws.length), idx + ws.length ≤ 2 ^ n →
      (WordMem.loadWords.go base idx m ws).readWord (base + BitVec.ofNat n (idx + k)) = ws[k]'hk
  | [], _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: ws, idx, m, base, 0, _, hle => by
    simp only [WordMem.loadWords.go, Nat.add_zero, List.getElem_cons_zero,
      List.length_cons] at hle ⊢
    rw [loadWords_go_pres_xyzz ws (idx + 1) _ (by omega) (by omega),
      WordMem.readWord_writeWord_same]
  | _ :: ws, idx, m, base, k + 1, hk, hle => by
    simp only [WordMem.loadWords.go, List.getElem_cons_succ, List.length_cons] at hk hle ⊢
    rw [show idx + (k + 1) = (idx + 1) + k by omega]
    exact readWord_loadWords_go_xyzz ws (idx + 1) _ base k (by omega) (by omega)

theorem xyzzImemLoaded_load (im : Imem) : XyzzImemLoaded (xyzzLoadImem im) := by
  intro i hi
  change i < xyzzImemWords.length at hi
  change (xyzzLoadImem im).readWord (BitVec.ofNat 10 i) = xyzzImemWords[i]'hi
  simpa [xyzzLoadImem, WordMem.loadWords, BitVec.zero_add] using
    readWord_loadWords_go_xyzz xyzzImemWords 0 im 0#10 i hi
      (by rw [xyzzImemWords_length]; decide)

/-! ## 2. Local 4 KiB SRAM Word-Array Read/Write & Frame Lemmas -/

/-- Read `n` contiguous 32-bit words from `im` starting at word index `wIdx`. -/
noncomputable def xyzzReadWords (im : Imem) (wIdx : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => im.readWord (BitVec.ofNat 10 wIdx) :: xyzzReadWords im (wIdx + 1) n

/-- Write a list of 32-bit words into `im` starting at word index `wIdx`. -/
noncomputable def xyzzWriteWords (im : Imem) (wIdx : Nat) : List (BitVec 32) → Imem
  | [] => im
  | v :: vs => xyzzWriteWords (im.writeWord (BitVec.ofNat 10 wIdx) v) (wIdx + 1) vs

theorem xyzzReadWords_length (im : Imem) (wIdx n : Nat) :
    (xyzzReadWords im wIdx n).length = n := by
  induction n generalizing wIdx with
  | zero => rfl
  | succ k ih => simp [xyzzReadWords, ih]

theorem xyzzReadWords_getElem (im : Imem) (wIdx n k : Nat) (hk : k < n) :
    (xyzzReadWords im wIdx n)[k]'(by rw [xyzzReadWords_length]; exact hk) =
      im.readWord (BitVec.ofNat 10 (wIdx + k)) := by
  induction n generalizing wIdx k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [xyzzReadWords]
    | succ j =>
      simp only [xyzzReadWords, List.getElem_cons_succ]
      rw [ih (wIdx + 1) j (by omega), show wIdx + 1 + j = wIdx + (j + 1) by omega]

theorem xyzzReadWords_append (im : Imem) (wIdx n₁ n₂ : Nat) :
    xyzzReadWords im wIdx (n₁ + n₂) =
      xyzzReadWords im wIdx n₁ ++ xyzzReadWords im (wIdx + n₁) n₂ := by
  induction n₁ generalizing wIdx with
  | zero => simp [xyzzReadWords]
  | succ k ih =>
    rw [show k + 1 + n₂ = (k + n₂) + 1 by omega]
    simp only [xyzzReadWords, List.cons_append]
    congr 1
    rw [ih (wIdx + 1), show wIdx + 1 + k = wIdx + (k + 1) by omega]

theorem xyzzReadWords_writeWord_out {im : Imem} {wIdx n : Nat} {addr : BitVec 10} {v : BitVec 32}
    (hfit : wIdx + n ≤ 1024) (hout : addr.toNat < wIdx ∨ wIdx + n ≤ addr.toNat) :
    xyzzReadWords (im.writeWord addr v) wIdx n = xyzzReadWords im wIdx n := by
  induction n generalizing wIdx with
  | zero => rfl
  | succ k ih =>
    have hne : addr ≠ BitVec.ofNat 10 wIdx := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn
      omega
    simp only [xyzzReadWords, WordMem.readWord_writeWord_ne im hne v]
    congr 1
    exact ih (by omega) (by omega)

theorem xyzzReadWords_writeWords_disjoint {im : Imem} {rIdx n wIdx : Nat} {vs : List (BitVec 32)}
    (hr : rIdx + n ≤ 1024) (hw : wIdx + vs.length ≤ 1024)
    (hdisj : wIdx + vs.length ≤ rIdx ∨ rIdx + n ≤ wIdx) :
    xyzzReadWords (xyzzWriteWords im wIdx vs) rIdx n = xyzzReadWords im rIdx n := by
  induction vs generalizing im wIdx with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.length_cons] at hw hdisj
    simp only [xyzzWriteWords]
    rw [ih (by omega) (by omega)]
    exact xyzzReadWords_writeWord_out hr (by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wIdx < 1024)]
      omega)

theorem xyzzReadWord_writeWords_out {im : Imem} {wIdx : Nat} {vs : List (BitVec 32)}
    {addr : BitVec 10} (hw : wIdx + vs.length ≤ 1024)
    (hout : addr.toNat < wIdx ∨ wIdx + vs.length ≤ addr.toNat) :
    (xyzzWriteWords im wIdx vs).readWord addr = im.readWord addr := by
  induction vs generalizing im wIdx with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.length_cons] at hw hout
    simp only [xyzzWriteWords]
    rw [ih (by omega) (by omega)]
    have hne : BitVec.ofNat 10 wIdx ≠ addr := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn
      omega
    exact WordMem.readWord_writeWord_ne im hne v

theorem xyzzReadWords_writeWords_same {im : Imem} {wIdx : Nat} {vs : List (BitVec 32)}
    (hw : wIdx + vs.length ≤ 1024) :
    xyzzReadWords (xyzzWriteWords im wIdx vs) wIdx vs.length = vs := by
  induction vs generalizing im wIdx with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.length_cons] at hw ⊢
    simp only [xyzzWriteWords, xyzzReadWords]
    congr 1
    · rw [xyzzReadWord_writeWords_out (by omega) (by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wIdx < 1024)]
        omega)]
      exact WordMem.readWord_writeWord_same im _ v
    · exact ih (by omega)

theorem xyzzImemLoaded_writeWords_stack {im : Imem} (him : XyzzImemLoaded im)
    {wIdx : Nat} {vs : List (BitVec 32)} (hlo : 951 ≤ wIdx) (hhi : wIdx + vs.length ≤ 1024) :
    XyzzImemLoaded (xyzzWriteWords im wIdx vs) := by
  induction vs generalizing im wIdx with
  | nil => exact him
  | cons v rest ih =>
    simp only [List.length_cons] at hhi
    simp only [xyzzWriteWords]
    refine ih (xyzzImemLoaded_writeWord_stack him ?_ v) (by omega) (by omega)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wIdx < 1024)]
    exact hlo

/-- Reading `n` words from `.rodata` (`667 + off .. 667 + off + n`) under `XyzzImemLoaded`. -/
theorem xyzzReadWords_rodata {im : Imem} (him : XyzzImemLoaded im) (off n : Nat)
    (hfit : off + n ≤ 284) :
    xyzzReadWords im (667 + off) n = (xyzzRodataWords.drop off).take n := by
  apply List.ext_getElem
  · rw [xyzzReadWords_length, List.length_take, List.length_drop, xyzzRodataWords_length]
    omega
  · intro k hk _
    rw [xyzzReadWords_length] at hk
    rw [xyzzReadWords_getElem im (667 + off) n k hk]
    rw [show 667 + off + k = 667 + (off + k) by omega]
    have hi : 667 + (off + k) < (imemWordsOfImage p256_1core_xyzz_ecdsa).length := by
      change 667 + (off + k) < xyzzImemWords.length
      rw [xyzzImemWords_length]
      omega
    have hrd := him (667 + (off + k)) hi
    rw [hrd]
    have hro := xyzzImemWords_rodata_eq (off + k) (by omega)
    dsimp only [xyzzImemWords] at hro
    exact hro.trans (by simp [List.getElem_take, List.getElem_drop])

/-! ## 3. Little-Endian Word-List Value & Shared-State Framing -/

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
noncomputable def xyzzWordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * xyzzWordsVal ws

/-- Little-endian `n`-word 32-bit encoding of a natural number `x`. -/
noncomputable def xyzzNatToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: xyzzNatToWords32 n (x / 2 ^ 32)

theorem xyzzNatToWords32_length (n x : Nat) : (xyzzNatToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [xyzzNatToWords32, ih]

theorem xyzzWordsVal_append (xs ys : List (BitVec 32)) :
    xyzzWordsVal (xs ++ ys) = xyzzWordsVal xs + 2 ^ (32 * xs.length) * xyzzWordsVal ys := by
  induction xs with
  | nil => simp [xyzzWordsVal]
  | cons x rest ih =>
    simp only [List.cons_append, xyzzWordsVal, List.length_cons, ih]
    rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

theorem xyzzWordsVal_lt (ws : List (BitVec 32)) : xyzzWordsVal ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [xyzzWordsVal]
  | cons w rest ih =>
    simp only [xyzzWordsVal, List.length_cons]
    have hw := w.isLt
    have hp : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add]
    rw [hp]
    have hmul : 2 ^ 32 * xyzzWordsVal rest + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * rest.length) := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 ^ 32) ih
    omega

theorem xyzzWordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    xyzzWordsVal (xyzzNatToWords32 n x) = x := by
  induction n generalizing x with
  | zero =>
    simp [xyzzNatToWords32, xyzzWordsVal]
    omega
  | succ k ih =>
    simp only [xyzzNatToWords32, xyzzWordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have hdiv : x / 2 ^ 32 < 2 ^ (32 * k) := by omega
    rw [ih (x / 2 ^ 32) hdiv]
    omega

theorem xyzzWordsVal_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → xyzzWordsVal xs = xyzzWordsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [xyzzWordsVal] at heq
    have hx := x.isLt
    have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    have htl : xyzzWordsVal xs = xyzzWordsVal ys := by omega
    rw [hxy, xyzzWordsVal_inj (Nat.succ.inj hlen) htl]

theorem xyzzWords8_eq_natToWords32 {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < n256) (hval : xyzzWordsVal ws = x) :
    ws = xyzzNatToWords32 8 x := by
  have hlt256 : x < 2 ^ (32 * 8) := Nat.lt_trans hx n256_lt_pow256
  exact xyzzWordsVal_inj (hlen.trans (xyzzNatToWords32_length 8 x).symm)
    (hval.trans (xyzzWordsVal_natToWords32 8 x hlt256).symm)

/-- Signed radix-`2^32` value of a non-empty word list (top word interpreted as signed 32-bit
two's complement, lower words unsigned). -/
noncomputable def xyzzSignedWordsVal : List (BitVec 32) → Int
  | [] => 0
  | [w] => w.toInt
  | w :: ws => (w.toNat : Int) + (2 ^ 32 : Int) * xyzzSignedWordsVal ws

/-- Non-FIFO shared-state frame: preserves GPIO, events, FIFO-events, BDMA filter, IRQ config,
external memory, and Cores 1–3 IMEMs. -/
def XyzzNonFifoFrame (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.gpio = sh₀.gpio ∧
  sh₁.eventBits = sh₀.eventBits ∧
  sh₁.fifoEvents = sh₀.fifoEvents ∧
  sh₁.filter = sh₀.filter ∧
  sh₁.irqCfg = sh₀.irqCfg ∧
  sh₁.extMem = sh₀.extMem ∧
  ∀ c' : CoreId, c' ≠ 0 → sh₁.imems.get c' = sh₀.imems.get c'

/-- Full shared-state frame (including all 4 FIFOs). -/
def XyzzFullFrame (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.fifos = sh₀.fifos ∧ XyzzNonFifoFrame sh₀ sh₁

theorem XyzzNonFifoFrame.refl (sh : BioSharedState) : XyzzNonFifoFrame sh sh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem XyzzNonFifoFrame.trans {a b c : BioSharedState}
    (h1 : XyzzNonFifoFrame a b) (h2 : XyzzNonFifoFrame b c) : XyzzNonFifoFrame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   fun cid hne => (h2.2.2.2.2.2.2 cid hne).trans (h1.2.2.2.2.2.2 cid hne)⟩

theorem XyzzFullFrame.refl (sh : BioSharedState) : XyzzFullFrame sh sh :=
  ⟨rfl, XyzzNonFifoFrame.refl sh⟩

theorem XyzzFullFrame.trans {a b c : BioSharedState}
    (h1 : XyzzFullFrame a b) (h2 : XyzzFullFrame b c) : XyzzFullFrame a c :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-! ## 4. Side-Channel Observation Classification (Private-SRAM Comb Table) -/

/-- Private-SRAM comb-table memory-access projection:
- For any 32-bit read (`isStore = false, width = 4`) inside Core 0's private 4 KiB SRAM comb table
  `[0x0adc, 0x0edc)` (`tbl_2x4_lo` / `tbl_2x4_hi`), abstracts only the intra-table offset as
  `.privCombTblRead` (single-cycle uncached SRAM, certified zero timing/bus dependence via
  `RtlCycleSoundness.qPicoRv32_load_cycles_addr_independent` & `ImemRam.qImemRam_obs_irrelevant`).
- For EVERY other memory access (all stack loads/stores, all `.rodata` constants `const_P`,
  `const_N`, `const_KN_lo4`, `const_e0_n_r2`, all of Phases 0, 2A, 2B, 3), preserves the **EXACT**
  `(isStore, addr, width)` triple. -/
inductive XyzzMemAccessClass where
  | none
  | exact (isStore : Bool) (addr : BitVec 32) (width : Nat)
  | privCombTblRead
  deriving DecidableEq, Repr

/-- Project raw `Option (Bool × BitVec 32 × Nat)` memory access into `XyzzMemAccessClass`. -/
noncomputable def classifyXyzzMemAccess : Option (Bool × BitVec 32 × Nat) → XyzzMemAccessClass
  | Option.none => .none
  | Option.some (false, addr, 4) =>
    if 0x0adc ≤ addr.toNat ∧ addr.toNat < 0x0edc then .privCombTblRead
    else .exact false addr 4
  | Option.some (isStore, addr, width) => .exact isStore addr width

/-- Single-step observation classifying private-SRAM comb-table reads while keeping exact `pc`,
exact `status`, and exact `(isStore, addr, width)` everywhere outside `[0x0adc, 0x0edc)`. -/
structure XyzzObsStepClass where
  pc : BitVec 32
  memClass : XyzzMemAccessClass
  status : Option StepStatus
  deriving DecidableEq, Repr

/-- Project `BioObsStep` to `XyzzObsStepClass`. -/
noncomputable def BioObsStep.toXyzzClass (o : BioObsStep) : XyzzObsStepClass :=
  { pc := o.pc, memClass := classifyXyzzMemAccess o.memAccess, status := o.status }

/-! ## 5. Architectural FIPS 186-4 / BoringSSL P-256 ECDSA Input/Output Spec -/

/-- Input tuple `(k, z, d)` for `p256_1core_xyzz_ecdsa` (8 little-endian 32-bit words each). -/
abbrev XyzzEcdsaInput :=
  List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

/-- Valid FIPS 186-4 P-256 ECDSA signing input:
8 LE words each, `1 ≤ k < n256`, `d < n256`, arbitrary 256-bit digest `z < 2^256`. -/
def XyzzEcdsaValidInput (inp : XyzzEcdsaInput) : Prop :=
  inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.length = 8 ∧
  1 ≤ xyzzWordsVal inp.1 ∧ xyzzWordsVal inp.1 < n256 ∧
  xyzzWordsVal inp.2.2 < n256

/-- Exact mathematical P-256 ECDSA `r = (k · G).x % n256` (matching `BoringSsl.Ref.EcdsaP256`). -/
noncomputable def xyzzExpectedRNat (k : Nat) : Nat :=
  (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 % n256

/-- Exact mathematical P-256 ECDSA `s = (k⁻¹ · (z + r · d)) % n256`. -/
noncomputable def xyzzExpectedSNat (k z d : Nat) : Nat :=
  (ordInvChain k * (z + xyzzExpectedRNat k * d)) % n256

/-- Exact 8-word little-endian encoding of `r` pushed to `FIFO2`. -/
noncomputable def xyzzExpectedRWords (inp : XyzzEcdsaInput) : List (BitVec 32) :=
  xyzzNatToWords32 8 (xyzzExpectedRNat (xyzzWordsVal inp.1))

/-- Exact 8-word little-endian encoding of `s` pushed to `FIFO2`. -/
noncomputable def xyzzExpectedSWords (inp : XyzzEcdsaInput) : List (BitVec 32) :=
  xyzzNatToWords32 8
    (xyzzExpectedSNat (xyzzWordsVal inp.1) (xyzzWordsVal inp.2.1) (xyzzWordsVal inp.2.2))

theorem xyzzExpectedRWords_length (inp : XyzzEcdsaInput) :
    (xyzzExpectedRWords inp).length = 8 :=
  xyzzNatToWords32_length 8 _

theorem xyzzExpectedSWords_length (inp : XyzzEcdsaInput) :
    (xyzzExpectedSWords inp).length = 8 :=
  xyzzNatToWords32_length 8 _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
