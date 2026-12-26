/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO NIST P-256 Firmware Images (`BioCrypto.P256.ImageDataP256`)

Canonical linked binary data for all 24 zero-overlay static-binary Baochip-1x BIO NIST P-256
firmware images across 11 targets:
- 4-core & 3-core ECDSA Sign (`p256_4core_c{0..3}`, `p256_3core_c{0..2}`)
- 1-core ECDSA / `mul_base` / `online_s` / `phase_b`
  (`p256_1core_xyzz_kg`, `p256_1core_xyzz_ecdsa`, `p256_1core_online_s`,
   `p256_1core_phase_b_ecdsa`)
- 1/3/4-core ECDH (`p256_ecdh_1core`, `p256_ecdh_3core_c{0..2}`, `p256_ecdh_4core_c{0..3}`)
- 1/4-core ECDSA Verify (`p256_verify_1core`, `p256_verify_mega_c{0..3}`)

All 24 images are assembled in-process during `lake build` via the pure-Lean
`Kraken.RISCV.GasAssembler` (`bio_p256_image!`, zero checked-in binaries or hex dumps) and
SHA-256 locked against `bao1x_p256_manifest.json` by `scripts/check_bao1x_bio_p256_sha256.py`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. 4-Core & 3-Core Zero-Overlay ECDSA Sign (7 binaries) -/

bio_p256_image! p256_4core_c0 "kern_multi_ecdsa/p256_4core_c0.S" 300
  "61264c798a3109102f54697871071f3b0cb95bc370158944f0745d717d9a942f"

bio_p256_image! p256_4core_c1 "kern_multi_ecdsa/p256_4core_c1.S" 324
  "d79754545a0308083310d6101692604a5c69bed51571d853756766e5ebd794b3"

bio_p256_image! p256_4core_c2 "kern_multi_ecdsa/p256_4core_c2.S" 324
  "2a3db565c4cad6c434e7fbb007eb20c90deb70db3886edf761343b7ba3a35c99"

bio_p256_image! p256_4core_c3 "kern_multi_ecdsa/p256_4core_c3.S" 324
  "6613c85765ce4f866ec5869494327d6ff089448e5ef9a70492bd698dc0158e38"

bio_p256_image! p256_3core_c0 "kern_multi_ecdsa/p256_3core_c0.S" 300
  "ef7f4df6f1c493f056e07573ec5930200a606462a40799d37d3f0b3880602209"

bio_p256_image! p256_3core_c1 "kern_multi_ecdsa/p256_3core_c1.S" 324
  "3ab7d326ecfc0b59a3906d1c6c9fec2a07ec9dee8874874bf140f03e73d55285"

bio_p256_image! p256_3core_c2 "kern_multi_ecdsa/p256_3core_c2.S" 400
  "557e13f233fe1ebfb58efba7b550718bd9a1fb8cea2bf9ef0364a3af0989a922"

/-! ## 2. 1-Core ECDSA / `mul_base` / `online_s` / `phase_b` (4 binaries) -/

bio_p256_image! p256_1core_xyzz_kg "exp_1core_xyzz_fast/p256_1core_xyzz_kg.S" 260
  "ceb3f8baa8cea812cfc1cf6a9dc70fb339b86bee9bc9a701c42bad81b370cc6b"

bio_p256_image! p256_1core_xyzz_ecdsa "exp_1core_xyzz_fast/p256_1core_xyzz_ecdsa.S" 288
  "bc2c36153534fab96107864b9921708a6de4603a310b382c080d8b73de814732"

bio_p256_image! p256_1core_online_s "kern_1core_ecdsa/p256_1core_online_s.S" 304
  "708aca9d454aaf58638d020224f1b375ef1b1c028f77ccfe3ea4decfa1dc7cc9"

bio_p256_image! p256_1core_phase_b_ecdsa "kern_1core_ecdsa/p256_1core_phase_b_ecdsa.S" 256
  "b3f29c6bd424fec1d435155229839f46626ce99b8d5873a64703a7819c4d4f72"

/-! ## 3. 1/3/4-Core Zero-Overlay ECDH (8 binaries) -/

bio_p256_image! p256_ecdh_1core "kern_ecdh/p256_ecdh_1core.S" 720
  "ebe48d44b847d30be99b84971be28df0a2c9b41269ee2ea692d1b5cc7d2b0b99"

bio_p256_image! p256_ecdh_3core_c0 "kern_ecdh/p256_ecdh_3core_c0.S" 560
  "a587f5a0b3e7957db903706ea89b8a8a8fd4547a8bf20b2e3530782558d9aa8b"

bio_p256_image! p256_ecdh_3core_c1 "kern_ecdh/p256_ecdh_3core_c1.S" 560
  "d82a901f890341ea63aa97563f3a8018aee1c2ca69fe8bb3ae876a7f1f0d888e"

bio_p256_image! p256_ecdh_3core_c2 "kern_ecdh/p256_ecdh_3core_c2.S" 528
  "b58b37da18af31c700140ffabaedf457ba0aad363b6b73f7fb20f7dc7d6b39eb"

bio_p256_image! p256_ecdh_4core_c0 "kern_ecdh/p256_ecdh_4core_c0.S" 624
  "76fd10b27d476cf96810fae8037393573f973bdf415446213182f1b04b135e22"

bio_p256_image! p256_ecdh_4core_c1 "kern_ecdh/p256_ecdh_4core_c1.S" 560
  "9fa9b7c6d6f298bcc031402a93fca8859955934999bfae76c3e3cf10f15e9442"

bio_p256_image! p256_ecdh_4core_c2 "kern_ecdh/p256_ecdh_4core_c2.S" 208
  "cafe038d73aa92eb838f563515dcb199b4db5871f521c6cb142ab0f65bc4df85"

bio_p256_image! p256_ecdh_4core_c3 "kern_ecdh/p256_ecdh_4core_c3.S" 496
  "0024a13c74845dc7da35476e98562498d1ca73fb172769b65d6a6979b8a24256"

/-! ## 4. 1/4-Core Zero-Overlay ECDSA Verify (5 binaries) -/

bio_p256_image! p256_verify_1core "kern_verify/p256_verify_1core.S" 640
  "6df101e8294c979a24bd837654675b5b0639a3721c41aca741684dea5aec45c9"

bio_p256_image! p256_verify_mega_c0 "exp_verify_4c_mega/p256_verify_mega_c0.S" 384
  "fc3b5b77c60647311d1f04042c32ec90d41c5da7f7159cf02f32babd623a661a"

bio_p256_image! p256_verify_mega_c1 "exp_verify_4c_mega/p256_verify_mega_c1.S" 640
  "914186223b5019863e016650eb052b94840f220f6fdd9745d18e11718ef3692f"

bio_p256_image! p256_verify_mega_c2 "exp_verify_4c_mega/p256_verify_mega_c2.S" 416
  "92409b3c115004029e70588f4417b34e541aadb1595be7186e50c1f8bb2c7e1b"

bio_p256_image! p256_verify_mega_c3 "exp_verify_4c_mega/p256_verify_mega_c3.S" 384
  "57547dc8953c48d958361bf0aef5effbcdcacaa9b6b201d3972f0496657e72ff"

/-! ## 5. Grouped Target Collections -/

/-- All 7 multi-core zero-overlay P-256 ECDSA Sign binary images (`4core` + `3core`). -/
def allP256MultiEcdsaImages : List BioCryptoImage :=
  [ p256_4core_c0, p256_4core_c1, p256_4core_c2, p256_4core_c3
  , p256_3core_c0, p256_3core_c1, p256_3core_c2 ]

/-- All 4 single-core zero-overlay P-256 ECDSA / `mul_base` binary images. -/
def allP256SingleEcdsaImages : List BioCryptoImage :=
  [ p256_1core_xyzz_kg, p256_1core_xyzz_ecdsa, p256_1core_online_s, p256_1core_phase_b_ecdsa ]

/-- All 8 zero-overlay P-256 ECDH binary images (`1core` + `3core` + `4core`). -/
def allP256EcdhImages : List BioCryptoImage :=
  [ p256_ecdh_1core
  , p256_ecdh_3core_c0, p256_ecdh_3core_c1, p256_ecdh_3core_c2
  , p256_ecdh_4core_c0, p256_ecdh_4core_c1, p256_ecdh_4core_c2, p256_ecdh_4core_c3 ]

/-- All 5 zero-overlay P-256 ECDSA Verify binary images (`1core` + `4core_mega`). -/
def allP256VerifyImages : List BioCryptoImage :=
  [ p256_verify_1core
  , p256_verify_mega_c0, p256_verify_mega_c1, p256_verify_mega_c2, p256_verify_mega_c3 ]

/-- All 24 finalized zero-overlay Baochip-1x BIO NIST P-256 binary images. -/
def allP256Images : List BioCryptoImage :=
  allP256MultiEcdsaImages ++ allP256SingleEcdsaImages ++ allP256EcdhImages ++ allP256VerifyImages

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
