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
  "a75c944a228f18fec71f9431bea6a9511fc9824cf88d2b324af52ecedc7e3801"

bio_crypto_image! x25519_3core_c1 "x25519_3core_c1.S" 156
  "a5fabe652fc4030465fe50f487d458752b7c3cb1397106a1c8095310c0bb19e6"

bio_crypto_image! x25519_3core_c2 "x25519_3core_c2.S" 196
  "f1ee81eca79b71217eef251c7f7f236607fa1dfa71490bbf6139d96a3b8195a9"

bio_crypto_image! x25519_4core_c0 "x25519_4core_c0.S" 204
  "49bd1df893ec9df7b309ff3c3ed3aa964fec72d8d10b476793eb0bd307bae7c2"

bio_crypto_image! x25519_4core_c1 "x25519_4core_c1.S" 236
  "26a2d7e332a371aef6ff0fd49a926e822d722cb9221aca2d74a41e7bb5f5a51f"

bio_crypto_image! x25519_4core_c2 "x25519_4core_c2.S" 200
  "9fe6e6c22393737955e5e51a9f4ae1364488e12ceab7c5e9bd8b6116c168c038"

bio_crypto_image! x25519_4core_c3 "x25519_4core_c3.S" 156
  "2ad02e8660f9e52154ee896cc205c2aa9b9af0e27b22e9f2d2dc25abbd33eaed"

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
