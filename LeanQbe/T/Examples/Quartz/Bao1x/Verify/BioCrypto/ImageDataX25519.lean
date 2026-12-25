/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO X25519 Firmware Images (`BioCrypto.ImageDataX25519`)

Canonical linked binary data for all 8 finalized Baochip-1x BIO X25519 firmware images
(`x25519_tput_1core_sg`, `x25519_3core_c{0,1,2}`, `x25519_4core_c{0,1,2,3}`), assembled at build
time from `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519/*.S` via `clang` and SHA-256
locked against `bao1x_crypto_manifest.json` by `scripts/check_bao1x_bio_crypto_sha256.py`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

bio_crypto_image! x25519_tput_1core_sg "x25519_tput_1core_sg.S" 240
  "e18dc20727d478ade4a283812068f94a4460fedff2a8df45527caaa0f0dba8e0"

bio_crypto_image! x25519_3core_c0 "x25519_3core_c0.S" 208
  "da8064cdb19d03bce227f21ef91ea3ed809c0762c7bab825279eb4ff57056c7f"

bio_crypto_image! x25519_3core_c1 "x25519_3core_c1.S" 156
  "a5fabe652fc4030465fe50f487d458752b7c3cb1397106a1c8095310c0bb19e6"

bio_crypto_image! x25519_3core_c2 "x25519_3core_c2.S" 196
  "0a7bcdbfb2f60a02fb1fd5d769246907934c81230f4d674fae2943d1f92de7e0"

bio_crypto_image! x25519_4core_c0 "x25519_4core_c0.S" 204
  "b6039fd47e6c0acf96a25752a010586caa66a7d2218ad11930e44a8f6176a90d"

bio_crypto_image! x25519_4core_c1 "x25519_4core_c1.S" 236
  "e52790b52f732f674d922538bffac70979037697c08883f153e41e1992278f26"

bio_crypto_image! x25519_4core_c2 "x25519_4core_c2.S" 200
  "f5774161c17d7a0dc8fe063a099b8ec63c9c7fd7e7fdeb483b8ac5906579966e"

bio_crypto_image! x25519_4core_c3 "x25519_4core_c3.S" 156
  "773380b466fabf7b38ee17e6527a592f7c41dfed10aefef90172e319c36d10db"

/-- All 8 finalized Baochip-1x BIO X25519 binary images. -/
def allX25519Images : List BioCryptoImage :=
  [ x25519_tput_1core_sg
  , x25519_3core_c0
  , x25519_3core_c1
  , x25519_3core_c2
  , x25519_4core_c0
  , x25519_4core_c1
  , x25519_4core_c2
  , x25519_4core_c3 ]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
