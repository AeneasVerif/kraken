/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataEd25519

/-!
# Static Errata, Alignment & SRAM Budget Certificates (`BioCrypto.StaticCerts`)

Kernel-checked static certificates (`by decide` / `by rfl`, zero `native_decide`, zero `sorry`,
strictly `<= [propext, Classical.choice, Quot.sound]`) for all 17 finalized Baochip-1x BIO
Curve25519 firmware binaries (8 X25519 + 9 Ed25519):

- Every executable instruction across all 17 binaries satisfies `BioIsa.checkBioHalfwords`
  (`bioWellFormedInstr`, covering silicon errata E1, E2, E3, E4, E5, E9.2a, E9.2b, and
  RV32IMC + Zmmul instruction legality).
- For the 9 trap-free, pool-free worker cores, `checkBioHalfwords img.textHalfwords = true` holds
  directly on the raw linked `.text` stream.
- For the 8 binaries containing intentional `0x0000#16` (`c.unimp`) BIO halt traps and/or the
  32-byte SafeGCD constant `e0 = 2^-590 mod (2^255 - 19)`, every non-executable halfword in
  `img.textHalfwords` is accounted for as either `0x0000#16` or `safeGcdE0Words`.
- Every binary satisfies `imageBytes + peakStackBytes ≤ 4096`, `rodataBase % 4 = 0`,
  `imageBytes % 4 = 0`, `textHalfwords.length * 2 = textBytes`, and
  `rodataWords.length * 4 = rodataBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Compositional Soundness of `checkBioHalfwords` & Region Validators -/

/-- Concatenation of two instruction-aligned valid halfword streams remains valid under
`checkBioHalfwordsWith`. -/
theorem checkBioHalfwordsWith_append {p : DecodedBioInstr → Bool} :
    ∀ (a b : List (BitVec 16)),
      checkBioHalfwordsWith p a = true →
      checkBioHalfwordsWith p b = true →
      checkBioHalfwordsWith p (a ++ b) = true
  | [], _, _, hb => hb
  | [lo], [], ha, _ => by simpa using ha
  | [lo], hi :: rest, ha, hb => by
    unfold checkBioHalfwordsWith at ha
    cases h3 : (lo.extractLsb' 0 2 == 3#2)
    · have hdec : bioDecode lo (hi ++ lo) = bioDecode lo (0#16 ++ lo) := by simp [bioDecode, h3]
      simp_all [checkBioHalfwordsWith]
    · simp [h3] at ha
  | lo :: hi :: rest, b, ha, hb => by
    unfold checkBioHalfwordsWith at ha
    cases h3 : (lo.extractLsb' 0 2 == 3#2)
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha
      simp only [List.cons_append, checkBioHalfwordsWith, h3, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true]
      exact ⟨ha.1, checkBioHalfwordsWith_append (hi :: rest) b ha.2 hb⟩
    · simp only [h3, ↓reduceIte, Bool.and_eq_true] at ha
      simp only [List.cons_append, checkBioHalfwordsWith, h3, ↓reduceIte, Bool.and_eq_true]
      exact ⟨ha.1, checkBioHalfwordsWith_append rest b ha.2 hb⟩

/-- Flattening a list of instruction-aligned valid halfword chunks preserves `checkBioHalfwords`. -/
theorem checkBioHalfwords_flatten :
    ∀ (cs : List (List (BitVec 16))),
      cs.all checkBioHalfwords = true →
      checkBioHalfwords cs.flatten = true
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact checkBioHalfwordsWith_append c rest.flatten h.1 (checkBioHalfwords_flatten rest h.2)

/-- Halfword count of a single `BioTextRegion` (computed without flattening). -/
def BioTextRegion.hwLen : BioTextRegion → Nat
  | .exec chunks => (chunks.map List.length).sum
  | .haltTrap n => n
  | .inlinePool ws => ws.length * 2

/-- Halfword count of a region list (computed without flattening). -/
def regionsHwLen (rs : List BioTextRegion) : Nat :=
  (rs.map BioTextRegion.hwLen).sum

private theorem region_toHalfwords_length (r : BioTextRegion) :
    r.toHalfwords.length = r.hwLen := by
  cases r with
  | exec cs => exact List.length_flatten
  | haltTrap n => simp [BioTextRegion.toHalfwords, BioTextRegion.hwLen]
  | inlinePool ws =>
    induction ws with
    | nil => rfl
    | cons _ _ ih =>
      simp only [BioTextRegion.toHalfwords, BioTextRegion.hwLen, List.map_cons, List.flatten_cons,
        List.length_append, word32ToHalfwords, List.length_cons, List.length_nil] at ih ⊢
      omega

theorem regionsToHalfwords_length (rs : List BioTextRegion) :
    (regionsToHalfwords rs).length = regionsHwLen rs := by
  simp only [regionsToHalfwords, regionsHwLen, List.length_flatten, List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => region_toHalfwords_length r

/-- Static validator for a single `.text` region:
- `.exec chunks`: every chunk passes `BioIsa.checkBioHalfwords` (`bioWellFormedInstr`),
- `.haltTrap n`: `n > 0` halfwords of intentional `0x0000#16` (`c.unimp`) BIO trap,
- `.inlinePool ws`: exact 8-word SafeGCD constant `e0 = 2^-590 mod (2^255 - 19)`. -/
def checkBioTextRegion : BioTextRegion → Bool
  | .exec chunks => chunks.all checkBioHalfwords
  | .haltTrap n => n > 0
  | .inlinePool ws => ws == safeGcdE0Words

/-- Combined kernel-decidable static certificate check for one Baochip-1x BIO crypto binary. -/
def checkBioCryptoImage (img : BioCryptoImage) : Bool :=
  img.textRegions.all checkBioTextRegion &&
  (regionsHwLen img.textRegions * 2 == img.textBytes) &&
  ((img.rodataChunks.map List.length).sum * 4 == img.rodataBytes) &&
  (img.imageBytes + img.peakStackBytes <= 4096) &&
  (img.rodataBase % 4 == 0) &&
  (img.imageBytes % 4 == 0) &&
  ((img.rodataBytes == 0 && img.rodataBase == 0) ||
    (img.rodataBytes > 0 && img.rodataBase == img.textBytes + img.padBytes))

private theorem regionsExecChunks_all_check (rs : List BioTextRegion)
    (h : rs.all checkBioTextRegion = true) :
    (regionsExecChunks rs).all checkBioHalfwords = true := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases r with
    | exec chunks =>
      simp only [regionsExecChunks, List.map_cons, List.flatten_cons, List.all_append,
        Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩
    | haltTrap _ | inlinePool _ => simpa [regionsExecChunks] using ih h.2

/-- Soundness of `checkBioCryptoImage`: extracts `checkBioHalfwords img.execHalfwords = true`,
region validity, exact section lengths, 4 KiB SRAM fit, and 4-byte alignment. -/
theorem checkBioCryptoImage_sound (img : BioCryptoImage) (h : checkBioCryptoImage img = true) :
    checkBioHalfwords img.execHalfwords = true ∧
    img.textRegions.all checkBioTextRegion = true ∧
    img.textHalfwords.length * 2 = img.textBytes ∧
    img.rodataWords.length * 4 = img.rodataBytes ∧
    img.imageBytes + img.peakStackBytes ≤ 4096 ∧
    img.rodataBase % 4 = 0 ∧
    img.imageBytes % 4 = 0 := by
  simp only [checkBioCryptoImage, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hreg, htxt⟩, hro⟩, hsram⟩, hro4⟩, himg4⟩, _⟩ := h
  exact ⟨checkBioHalfwords_flatten _ (regionsExecChunks_all_check img.textRegions hreg), hreg,
    by rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]; exact htxt,
    by rw [BioCryptoImage.rodataWords, List.length_flatten]; exact hro, hsram, hro4, himg4⟩

/-- For pure-executable worker binaries (`textRegions = [.exec cs]`), `execHalfwords` is
identical to `textHalfwords`, yielding `checkBioHalfwords img.textHalfwords = true` directly. -/
theorem checkBioHalfwords_textHalfwords_of_pureExec (img : BioCryptoImage)
    (cs : List (List (BitVec 16))) (hpure : img.textRegions = [.exec cs])
    (h : checkBioCryptoImage img = true) :
    checkBioHalfwords img.textHalfwords = true := by
  simpa [BioCryptoImage.textHalfwords, BioCryptoImage.execHalfwords, BioCryptoImage.execChunks,
    regionsToHalfwords, regionsExecChunks, BioTextRegion.toHalfwords, hpure] using
    (checkBioCryptoImage_sound img h).1

/-! ## 2. All 17 Binary Certificates (8 X25519 + 9 Ed25519) -/

/-- All 17 finalized Baochip-1x BIO Curve25519 binary images. -/
def allBioCryptoImages : List BioCryptoImage :=
  allX25519Images ++ allEd25519Images

/-- The 9 trap-free, pool-free worker cores whose raw `.text` satisfies `checkBioHalfwords`. -/
def pureExecWorkerImages : List BioCryptoImage :=
  [ x25519_3core_c1, x25519_3core_c2, x25519_4core_c1, x25519_4core_c3
  , ed25519_3core_c1, ed25519_3core_c2, ed25519_4core_c1, ed25519_4core_c2, ed25519_4core_c3 ]

theorem x25519_tput_1core_sg_cert : checkBioCryptoImage x25519_tput_1core_sg = true := by decide
theorem x25519_3core_c0_cert : checkBioCryptoImage x25519_3core_c0 = true := by decide
theorem x25519_3core_c1_cert : checkBioCryptoImage x25519_3core_c1 = true := by decide
theorem x25519_3core_c2_cert : checkBioCryptoImage x25519_3core_c2 = true := by decide
theorem x25519_4core_c0_cert : checkBioCryptoImage x25519_4core_c0 = true := by decide
theorem x25519_4core_c1_cert : checkBioCryptoImage x25519_4core_c1 = true := by decide
theorem x25519_4core_c2_cert : checkBioCryptoImage x25519_4core_c2 = true := by decide
theorem x25519_4core_c3_cert : checkBioCryptoImage x25519_4core_c3 = true := by decide

theorem ed25519_1core_cert : checkBioCryptoImage ed25519_1core = true := by decide
theorem ed25519_3core_c0_cert : checkBioCryptoImage ed25519_3core_c0 = true := by decide
theorem ed25519_3core_c1_cert : checkBioCryptoImage ed25519_3core_c1 = true := by decide
theorem ed25519_3core_c2_cert : checkBioCryptoImage ed25519_3core_c2 = true := by decide
theorem ed25519_4core_c0_cert : checkBioCryptoImage ed25519_4core_c0 = true := by decide
theorem ed25519_4core_c1_cert : checkBioCryptoImage ed25519_4core_c1 = true := by decide
theorem ed25519_4core_c2_cert : checkBioCryptoImage ed25519_4core_c2 = true := by decide
theorem ed25519_4core_c3_cert : checkBioCryptoImage ed25519_4core_c3 = true := by decide
theorem ed25519_4core_scalar_s_cert : checkBioCryptoImage ed25519_4core_scalar_s = true := by decide

/-- Direct raw-`.text` `checkBioHalfwords` certificates for all 9 pure-executable worker cores. -/
theorem x25519_3core_c1_errata_free :
    checkBioHalfwords x25519_3core_c1.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl x25519_3core_c1_cert

theorem x25519_3core_c2_errata_free :
    checkBioHalfwords x25519_3core_c2.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl x25519_3core_c2_cert

theorem x25519_4core_c1_errata_free :
    checkBioHalfwords x25519_4core_c1.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl x25519_4core_c1_cert

theorem x25519_4core_c3_errata_free :
    checkBioHalfwords x25519_4core_c3.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl x25519_4core_c3_cert

theorem ed25519_3core_c1_errata_free :
    checkBioHalfwords ed25519_3core_c1.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl ed25519_3core_c1_cert

theorem ed25519_3core_c2_errata_free :
    checkBioHalfwords ed25519_3core_c2.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl ed25519_3core_c2_cert

theorem ed25519_4core_c1_errata_free :
    checkBioHalfwords ed25519_4core_c1.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl ed25519_4core_c1_cert

theorem ed25519_4core_c2_errata_free :
    checkBioHalfwords ed25519_4core_c2.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl ed25519_4core_c2_cert

theorem ed25519_4core_c3_errata_free :
    checkBioHalfwords ed25519_4core_c3.textHalfwords = true :=
  checkBioHalfwords_textHalfwords_of_pureExec _ _ rfl ed25519_4core_c3_cert

/-! ## 3. Combined Headline Certificates -/

private theorem pureExecWorkerImages_all_check :
    pureExecWorkerImages.all (fun img => checkBioHalfwords img.textHalfwords) = true := by
  simp only [pureExecWorkerImages, List.all_cons, List.all_nil, Bool.and_true,
    x25519_3core_c1_errata_free, x25519_3core_c2_errata_free, x25519_4core_c1_errata_free,
    x25519_4core_c3_errata_free, ed25519_3core_c1_errata_free, ed25519_3core_c2_errata_free,
    ed25519_4core_c1_errata_free, ed25519_4core_c2_errata_free, ed25519_4core_c3_errata_free]

private theorem allBioCryptoImages_all_check :
    allBioCryptoImages.all checkBioCryptoImage = true := by
  simp only [allBioCryptoImages, allX25519Images, allEd25519Images, List.cons_append,
    List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
    x25519_tput_1core_sg_cert, x25519_3core_c0_cert, x25519_3core_c1_cert, x25519_3core_c2_cert,
    x25519_4core_c0_cert, x25519_4core_c1_cert, x25519_4core_c2_cert, x25519_4core_c3_cert,
    ed25519_1core_cert, ed25519_3core_c0_cert, ed25519_3core_c1_cert, ed25519_3core_c2_cert,
    ed25519_4core_c0_cert, ed25519_4core_c1_cert, ed25519_4core_c2_cert, ed25519_4core_c3_cert,
    ed25519_4core_scalar_s_cert]

/-- All 9 pure-executable worker binaries pass raw `BioIsa.checkBioHalfwords` on their full
linked `.text` stream. -/
theorem all_9_pure_exec_worker_binaries_errata_free :
    pureExecWorkerImages.length = 9 ∧
    ∀ img ∈ pureExecWorkerImages, checkBioHalfwords img.textHalfwords = true :=
  ⟨rfl, fun img hmem => List.all_eq_true.mp pureExecWorkerImages_all_check img hmem⟩

/-- **Headline Certificate (All 17 Baochip-1x BIO Curve25519 Firmware Binaries):**
Every binary in `allBioCryptoImages` (8 X25519 + 9 Ed25519) satisfies:
1. `BioIsa.checkBioHalfwords img.execHalfwords = true` (zero silicon errata across all executable
   instructions, strictly stronger than `bio_errata_check.py`),
2. `img.textRegions.all checkBioTextRegion = true` (every non-executable halfword in `.text` is
   solely an intentional `0x0000#16` BIO halt trap or the 32-byte SafeGCD constant `e0`),
3. exact `.text` and `.rodata` section byte lengths,
4. `img.imageBytes + img.peakStackBytes ≤ 4096` (fits inside 4 KiB per-core BIO SRAM),
5. `img.rodataBase % 4 = 0` and `img.imageBytes % 4 = 0` (word-aligned `.rodata` & image). -/
theorem all_17_bao1x_crypto_binaries_errata_free_and_sram_fit :
    allBioCryptoImages.length = 17 ∧
    ∀ img ∈ allBioCryptoImages,
      checkBioHalfwords img.execHalfwords = true ∧
      img.textRegions.all checkBioTextRegion = true ∧
      img.textHalfwords.length * 2 = img.textBytes ∧
      img.rodataWords.length * 4 = img.rodataBytes ∧
      img.imageBytes + img.peakStackBytes ≤ 4096 ∧
      img.rodataBase % 4 = 0 ∧
      img.imageBytes % 4 = 0 :=
  ⟨rfl, fun img hmem =>
    checkBioCryptoImage_sound img (List.all_eq_true.mp allBioCryptoImages_all_check img hmem)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
