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
  "3773b40d380a2fc128feff275b247510ef67539c13df496dcd9708db94623cae"

bio_crypto_image! (symOrder := elf) ed25519_3core_c1 "ed25519_3core_c1.S" 208
  "1bce506da125922a1fa08926d6edbcb0f0b7b3c90002679a3fddb0f50bc66bc7"

bio_crypto_image! (symOrder := elf) ed25519_3core_c2 "ed25519_3core_c2.S" 176
  "a40c055fbc64e94acc9ecd810c5730e7fb60a032968cc40545b79a8baec5a02a"

bio_crypto_image! ed25519_4core_c0 "ed25519_4core_c0.S" 144
  "0d8c8b4c7997b7b901f60699770353ccb1004134579feac0fa40ed5db21ae927"

bio_crypto_image! ed25519_4core_c1 "ed25519_4core_c1.S" 144
  "bc0a66248618e06257242ae9895325a0244f0129a754100ecada05fffc200d80"

bio_crypto_image! ed25519_4core_c2 "ed25519_4core_c2.S" 264
  "766a4441c4e132111aaa04ed891f3b960cdf3ccbccfbedb8b6ff6a18c3518ead"

bio_crypto_image! ed25519_4core_c3 "ed25519_4core_c3.S" 136
  "2297d75478887faf603ba93094997f9a03241b37bf83babbde5db601980e6c50"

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
