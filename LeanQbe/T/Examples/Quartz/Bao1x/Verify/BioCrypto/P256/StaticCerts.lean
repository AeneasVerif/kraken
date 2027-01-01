/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsSingle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsEcdh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsVerify

/-!
# NIST P-256 Static `BLEP-001` Errata, Alignment & SRAM Certificates (`BioCrypto.P256.StaticCerts`)

Kernel-checked static certificates (`by decide` / `by rfl`, zero `native_decide`, zero `sorry`,
strictly `<= [propext, Classical.choice, Quot.sound]`, zero Kraken TCB types in headline
signatures) for all 24 zero-overlay Baochip-1x BIO NIST P-256 firmware binaries across 11 targets:
- Every executable instruction satisfies both `BioIsa.checkBioHalfwords` (`bioWellFormedInstr`)
  and the full raw-encoding `BLEP-001` silicon errata gate (`checkBlep001RawHalfwords`):
  zero `BUG1`/`EXT-rs1`, zero `BUG2`, zero `PHANTOM-X30`, zero `C-BUG2`, zero `BUG3`, zero `FENCE`.
- Every non-executable halfword in `.text` is solely an intentional `0x0000#16` (`c.unimp`) BIO
  halt trap (zero inline pools).
- All 10 trap-free worker cores satisfy raw-`.text` `checkBioHalfwords` and
  `checkBlep001RawHalfwords` directly on `img.textHalfwords`.
- Every binary satisfies `imageBytes + peakStackBytes ≤ 4096`, `rodataBase % 4 = 0`,
  `imageBytes % 4 = 0`, and exact `.text`/`.rodata` lengths.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-- The 10 trap-free, pool-free P-256 worker cores whose raw `.text` satisfies `BLEP-001`. -/
def pureExecP256WorkerImages : List BioCryptoImage :=
  [ p256_4core_c1, p256_4core_c2, p256_4core_c3
  , p256_3core_c1, p256_3core_c2
  , p256_ecdh_3core_c1, p256_ecdh_3core_c2
  , p256_ecdh_4core_c1, p256_ecdh_4core_c2, p256_ecdh_4core_c3 ]

private theorem pureExecP256WorkerImages_all_check :
    pureExecP256WorkerImages.all
      (fun img => checkBioHalfwords img.textHalfwords && checkBlep001RawHalfwords img.textHalfwords)
      = true := by
  simp only [pureExecP256WorkerImages, List.all_cons, List.all_nil, Bool.and_true,
    p256_4core_c1_blep001_free, p256_4core_c2_blep001_free, p256_4core_c3_blep001_free,
    p256_3core_c1_blep001_free, p256_3core_c2_blep001_free,
    p256_ecdh_3core_c1_blep001_free, p256_ecdh_3core_c2_blep001_free,
    p256_ecdh_4core_c1_blep001_free, p256_ecdh_4core_c2_blep001_free,
    p256_ecdh_4core_c3_blep001_free]

private theorem allP256Images_all_check :
    allP256Images.all checkP256CryptoImage = true := by
  simp only [allP256Images, allP256MultiEcdsaImages, allP256SingleEcdsaImages, allP256EcdhImages,
    allP256VerifyImages, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true,
    p256_4core_c0_cert, p256_4core_c1_cert, p256_4core_c2_cert, p256_4core_c3_cert,
    p256_3core_c0_cert, p256_3core_c1_cert, p256_3core_c2_cert,
    p256_1core_xyzz_kg_cert, p256_1core_xyzz_ecdsa_cert, p256_1core_online_s_cert,
    p256_1core_phase_b_ecdsa_cert,
    p256_ecdh_1core_cert, p256_ecdh_3core_c0_cert, p256_ecdh_3core_c1_cert, p256_ecdh_3core_c2_cert,
    p256_ecdh_4core_c0_cert, p256_ecdh_4core_c1_cert,
    p256_ecdh_4core_c2_cert, p256_ecdh_4core_c3_cert,
    p256_verify_1core_cert, p256_verify_mega_c0_cert, p256_verify_mega_c1_cert,
    p256_verify_mega_c2_cert, p256_verify_mega_c3_cert]

/-- **Headline Certificate (10 Trap-Free P-256 Worker Binaries):**
All 10 pure-executable worker binaries pass both `BioIsa.checkBioHalfwords` and strict
`BLEP-001` errata validation directly on their raw linked `.text` halfword stream. -/
theorem all_10_p256_pure_exec_worker_binaries_blep001_free :
    pureExecP256WorkerImages.length = 10 ∧
    ∀ img ∈ pureExecP256WorkerImages,
      checkBioHalfwords img.textHalfwords = true ∧
      checkBlep001RawHalfwords img.textHalfwords = true :=
  ⟨rfl, fun img hmem =>
    Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp pureExecP256WorkerImages_all_check img hmem)⟩

/-- **Headline Certificate (All 24 Zero-Overlay Baochip-1x BIO NIST P-256 Firmware Binaries):**
Every binary in `allP256Images` (7 multi-core ECDSA sign + 4 single-core ECDSA/`mul_base` +
8 ECDH + 5 ECDSA verify) satisfies:
1. `BioIsa.checkBioHalfwords img.execHalfwords = true` (Tier-2 BIO ISA errata-free),
2. `checkBlep001RawHalfwords img.execHalfwords = true` (strict `BLEP-001`: zero `BUG1`/`EXT-rs1`,
   zero `BUG2`, zero `PHANTOM-X30`, zero `C-BUG2`, zero `BUG3`, zero `FENCE`),
3. `img.textRegions.all checkP256TextRegion = true` (zero inline pools; only intentional `0x0000`
   halt traps outside executable code),
4. exact `.text` and 4-byte-padded `.rodata` lengths,
5. `img.imageBytes + img.peakStackBytes ≤ 4096` (fits inside 4 KiB per-core BIO SRAM),
6. `img.rodataBase % 4 = 0` and `img.imageBytes % 4 = 0` (word-aligned `.rodata` & image). -/
theorem all_24_p256_zero_overlay_binaries_blep001_free_and_sram_fit :
    allP256Images.length = 24 ∧
    ∀ img ∈ allP256Images,
      checkBioHalfwords img.execHalfwords = true ∧
      checkBlep001RawHalfwords img.execHalfwords = true ∧
      img.textRegions.all checkP256TextRegion = true ∧
      img.textHalfwords.length * 2 = img.textBytes ∧
      img.rodataWords.length * 4 = ((img.rodataBytes + 3) / 4) * 4 ∧
      img.imageBytes + img.peakStackBytes ≤ 4096 ∧
      img.rodataBase % 4 = 0 ∧
      img.imageBytes % 4 = 0 :=
  ⟨rfl, fun img hmem =>
    checkP256CryptoImage_sound img (List.all_eq_true.mp allP256Images_all_check img hmem)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
