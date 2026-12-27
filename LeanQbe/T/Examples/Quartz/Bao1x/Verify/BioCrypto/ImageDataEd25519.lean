/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataX25519
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO Ed25519 Firmware Images (`BioCrypto.ImageDataEd25519`)

Canonical linked binary data for all 9 finalized Baochip-1x BIO Ed25519 firmware images
(`ed25519_1core`, `ed25519_3core_c{0,1,2}`, `ed25519_4core_c{0,1,2,3}`, `ed25519_4core_scalar_s`),
assembled at build time from `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519/*.S` via
`clang` and SHA-256 locked against `bao1x_crypto_manifest.json` by
`scripts/check_bao1x_bio_crypto_sha256.py`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

bio_crypto_image! ed25519_1core "ed25519_1core.S" 208
  "c04cf2a4ffbbe8e36cf0826057f9ad01d5d5978534ea224fcdd27587a3104171"

bio_crypto_image! (symOrder := elf) ed25519_3core_c0 "ed25519_3core_c0.S" 176
  "0e802b9890e0cf4c3a54bf4114f455a7cf567f3bf8995e365483c37da0e195a0"

bio_crypto_image! (symOrder := elf) ed25519_3core_c1 "ed25519_3core_c1.S" 208
  "9c20364a262cab7e846bf0fec7a213ceadabead628ca11ca1236d604a27a8e89"

bio_crypto_image! (symOrder := elf) ed25519_3core_c2 "ed25519_3core_c2.S" 176
  "a67385625eac185fec6a480f8e740c27d785acb7d41c11f4a8081fb0ed325563"

bio_crypto_image! ed25519_4core_c0 "ed25519_4core_c0.S" 144
  "318a63cbf8be9d6ea785b8dd21b2a66d2158dc109654d4c47eb575da48e8b92d"

bio_crypto_image! ed25519_4core_c1 "ed25519_4core_c1.S" 144
  "f613e600a715c5baff0554dc98c9493aed54ee3931805dd609fd004d11cca3fd"

bio_crypto_image! ed25519_4core_c2 "ed25519_4core_c2.S" 264
  "b53c817ede51a944e6b6426ce737534911c0b41e90ea5beac4baf07e717c80b1"

bio_crypto_image! ed25519_4core_c3 "ed25519_4core_c3.S" 136
  "69c0ae6aa9a4634017d54520aaf7273e816bad7bf856da1a04d6141b121e32d3"

bio_crypto_image! ed25519_4core_scalar_s "ed25519_4core_scalar_s.S" 272
  "9fa2149fe0b19faff5ed50f7debc1f2c31edf52cb82531e0576e6832d6a87742"

/-- All 9 finalized Baochip-1x BIO Ed25519 binary images. -/
def allEd25519Images : List BioCryptoImage :=
  [ ed25519_1core
  , ed25519_3core_c0
  , ed25519_3core_c1
  , ed25519_3core_c2
  , ed25519_4core_c0
  , ed25519_4core_c1
  , ed25519_4core_c2
  , ed25519_4core_c3
  , ed25519_4core_scalar_s ]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
