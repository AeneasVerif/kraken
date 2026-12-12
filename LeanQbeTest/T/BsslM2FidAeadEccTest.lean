/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.PrintC
import LeanQbe.T.Examples.Crypto.X25519.Spec
import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
import LeanQbe.T.Examples.Crypto.AesGcm.Spec
import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
import LeanQbeTest.T.Common.BsslM2FidAllX64Ct
import LeanQbeTest.T.Common.BsslM2FidAllArm64Ct
import LeanQbeTest.T.Common.BsslM2FidStd3Audit
meta import Lean
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.Crypto.X25519.Spec
meta import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
meta import LeanQbe.T.Examples.Crypto.AesGcm.Spec
meta import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram

/-!
# End-to-End Arch-Free BoringSSL Fidelity Suite: AEAD In-Place, X25519, P-256 & Dual-Arch CT

Strict `[M6]` private-import leaf test (`0` `Amd64` / `Arm64` imports, `<= std3`, `0` `sorry`):
1. Architecture-isolation guard verifying zero ISA imports even while importing all 10 dual-arch
   machine-level `ctOpCleanProg` certificate leaves.
2. Umbrella theorem asserting `ctOpCleanProg = true` on BOTH x86-64 and AArch64 across all 5
   cryptographic modules (`AesBitsliced`, `AesGcm`, `ChaChaPoly`, `X25519`, `P256Ecc`).
3. `PrintC.ppTModule` + `cc -std=c99 -O1 -Wall -Werror -fsanitize=undefined` live UBSan execution
   covering:
   - `P256Ecc` (`p256BsslMod`): RFC 5903 + Wycheproof positive/negative (invalid curve, infinity,
     non-canonical coordinates, bad SEC1 prefixes, out-of-range scalars, output zeroization).
   - `X25519` (`x25519BsslMod`): RFC 7748 pubkey/DH + all 10 low-order points rejected (`rc = 0`).
   - `AesGcm` (`aesGcmBsslMod`): NIST TC4/TC16 variable `tag_len ∈ {16,12,4,1}`, exact in-place
     `out == in` seal/open + tampered-tag rejection & zeroization, partial-overlap rejection,
     and early-error zeroization.
   - `ChaChaPoly` (`chaChaPolyBsslMod`): RFC 8439 §2.8.2 disjoint + exact in-place `out == in`
     seal/open + tampered-tag rejection & zeroization, partial-overlap rejection, and early-error
     zeroization.
4. Kernel `#assert_std3` axiom audit across `CtKit`, all 4 `BoringSsl` proof/CT suites, and all
   10 dual-arch machine-level `ctOpCleanProg` certificates.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BsslM2FidAeadEccTest

open LeanQbe.T
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto
open LeanQbeTest.T.Common.BsslM2FidAllX64Ct
open LeanQbeTest.T.Common.BsslM2FidAllArm64Ct
open LeanQbeTest.T.Common.BsslM2FidStd3Audit

/-! ## 1. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "BsslM2FidAeadEccTest leaked arch imports: {archMods.toList}"

/-! ## 2. Dual-Arch Machine-Level `ctOpCleanProg` Umbrella (`5/5` Modules × `2` ISAs) -/

private theorem bsslM2Fid_all5_dualArch_ctOpClean :
    (LeanQbeTest.T.Common.BsslM2FidAesBitslicedX64Ct.aesBitslicedX64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidAesGcmX64Ct.aesGcmBsslX64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidChaChaX64Ct.chaChaPolyBsslX64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidX25519X64Ct.x25519BsslX64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidP256X64Ct.p256BsslX64CtOpClean = true) ∧
    (LeanQbeTest.T.Common.BsslM2FidAesBitslicedArm64Ct.aesBitslicedArm64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidAesGcmArm64Ct.aesGcmBsslArm64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidChaChaArm64Ct.chaChaPolyBsslArm64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidX25519Arm64Ct.x25519BsslArm64CtOpClean = true ∧
      LeanQbeTest.T.Common.BsslM2FidP256Arm64Ct.p256BsslArm64CtOpClean = true) ∧
    True :=
  ⟨bsslM2Fid_all5_x64_ctOpClean, bsslM2Fid_all5_arm64_ctOpClean, bsslM2Fid_std3_audited⟩

/-! ## 3. `PrintC.ppTModule` + UBSan Live Execution Parity & Security Tests -/

private def cHexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  s!"0x{digits.getD (b.toNat / 16) '0'}{digits.getD (b.toNat % 16) '0'}"

private def cHexArray (nm : String) (bs : List UInt8) : String :=
  if bs.isEmpty then s!"  static const uint8_t {nm}[1] = \{0};\n"
  else s!"  static const uint8_t {nm}[{bs.length}] = \{" ++
    String.intercalate ", " (bs.map cHexByte) ++ "};\n"

private def runPrintCUbsan (dir : System.FilePath) (cc label : String) (mod : Module)
    (mainBody : String) : IO Unit := do
  let cSrc ← match PrintC.ppTModule mod, PrintC.ppTHeader mod with
    | .ok c, .ok _ => pure c
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule {label} failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader {label} failed: {e}"
  let fullC := cSrc ++ "\n#include <stdio.h>\n#include <string.h>\nint main(void) {\n" ++
    mainBody ++ "\n  return 0;\n}\n"
  let cPath := dir / s!"{label}.c"
  let binPath := dir / s!"{label}.bin"
  IO.FS.writeFile cPath fullC
  let flags := #[
    "-std=c99", "-O1", "-Wall", "-Werror", "-ILeanQbe/T/Runtime",
    "-fsanitize=undefined", "-fno-sanitize-recover=all",
    cPath.toString, "-o", binPath.toString
  ]
  let comp ← IO.Process.output { cmd := cc, args := flags }
  unless comp.exitCode == 0 do
    throw <| IO.userError s!"{cc} UBSan compile failed ({label}):\n{comp.stderr}"
  let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
  unless runOut.exitCode == 0 do
    throw <| IO.userError s!"UBSan binary failed ({label}, rc={runOut.exitCode}):\n{runOut.stderr}"

private def x25519HarnessC : String :=
  let lowArrs := (X25519.x25519LowOrderPoints.zipIdx).foldl
    (fun acc (pt, idx) => acc ++ cHexArray s!"low_{idx}" pt) ""
  let lowChecks := (List.range X25519.x25519LowOrderPoints.length).foldl
    (fun acc idx =>
      acc ++
      "  memset(out32, 0xAA, 32);\n" ++
      s!"  if (X25519((uint64_t)(uintptr_t)out32, (uint64_t)(uintptr_t)a_priv, " ++
        s!"(uint64_t)(uintptr_t)low_{idx}) != 0) return {20 + idx};\n" ++
      s!"  if (memcmp(out32, z32, 32) != 0) return {40 + idx};\n") ""
  cHexArray "a_priv" X25519.rfc7748_alice_priv ++
  cHexArray "a_pub" X25519.rfc7748_alice_pub ++
  cHexArray "b_priv" X25519.rfc7748_bob_priv ++
  cHexArray "b_pub" X25519.rfc7748_bob_pub ++
  cHexArray "shared" X25519.rfc7748_shared_secret ++
  lowArrs ++
  "  uint8_t out32[32] = {0}; uint8_t z32[32] = {0};\n" ++
  "  X25519_public_from_private((uint64_t)(uintptr_t)out32, (uint64_t)(uintptr_t)a_priv);\n" ++
  "  if (memcmp(out32, a_pub, 32) != 0) return 1;\n" ++
  "  X25519_public_from_private((uint64_t)(uintptr_t)out32, (uint64_t)(uintptr_t)b_priv);\n" ++
  "  if (memcmp(out32, b_pub, 32) != 0) return 2;\n" ++
  "  if (x25519_public_from_private_bytes((uint64_t)(uintptr_t)a_priv, 32, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 1) return 3;\n" ++
  "  if (memcmp(out32, a_pub, 32) != 0) return 4;\n" ++
  "  if (x25519_public_from_private_bytes((uint64_t)(uintptr_t)a_priv, 31, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 0) return 5;\n" ++
  "  if (X25519((uint64_t)(uintptr_t)out32, (uint64_t)(uintptr_t)a_priv, " ++
    "(uint64_t)(uintptr_t)b_pub) != 1) return 6;\n" ++
  "  if (memcmp(out32, shared, 32) != 0) return 7;\n" ++
  "  if (X25519((uint64_t)(uintptr_t)out32, (uint64_t)(uintptr_t)b_priv, " ++
    "(uint64_t)(uintptr_t)a_pub) != 1) return 8;\n" ++
  "  if (memcmp(out32, shared, 32) != 0) return 9;\n" ++
  "  if (x25519_ecdh_bytes((uint64_t)(uintptr_t)a_priv, 32, (uint64_t)(uintptr_t)b_pub, 32, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 1) return 10;\n" ++
  "  if (memcmp(out32, shared, 32) != 0) return 11;\n" ++
  "  if (x25519_ecdh_bytes((uint64_t)(uintptr_t)a_priv, 32, (uint64_t)(uintptr_t)b_pub, 31, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 0) return 12;\n" ++
  "  memset(out32, 0xAA, 32);\n" ++
  "  if (x25519_ecdh_bytes((uint64_t)(uintptr_t)a_priv, 32, (uint64_t)(uintptr_t)low_0, 32, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 0) return 13;\n" ++
  "  if (memcmp(out32, z32, 32) != 0) return 14;\n" ++
  lowChecks

private def chachaHarnessC : String :=
  let key := ChaChaPoly.rfc8439_aead_key
  let nonce := ChaChaPoly.rfc8439_aead_nonce
  let aad := ChaChaPoly.rfc8439_aead_aad
  let pt := ChaChaPoly.rfc8439_aead_plaintext
  let ct := ChaChaPoly.rfc8439_aead_expected_ct
  let tag := ChaChaPoly.rfc8439_aead_expected_tag
  let badTag := match tag with | b :: rest => (b ^^^ 0x01) :: rest | [] => []
  let ctTag := ct ++ tag
  let badCtTag := ct ++ badTag
  let nPt := pt.length
  let nCtTag := ctTag.length
  let cfgSeal := ChaChaPoly.chachaBsslCfg key nonce 12 nCtTag
  let cfgOpen := ChaChaPoly.chachaBsslCfg key nonce 12 nPt
  let cfgOpenInpl := ChaChaPoly.chachaBsslCfg key nonce 12 nCtTag
  let cfgBadNonce := ChaChaPoly.chachaBsslCfg key nonce 8 nCtTag
  let cfgShortOut := ChaChaPoly.chachaBsslCfg key nonce 12 10
  cHexArray "aad" aad ++
  cHexArray "pt" pt ++
  cHexArray "ct_tag" ctTag ++
  cHexArray "bad_ct_tag" badCtTag ++
  cHexArray "cfg_seal" cfgSeal ++
  cHexArray "cfg_open" cfgOpen ++
  cHexArray "cfg_open_inpl" cfgOpenInpl ++
  cHexArray "cfg_bad_nonce" cfgBadNonce ++
  cHexArray "cfg_short_out" cfgShortOut ++
  s!"  uint8_t out[{nCtTag + 16}] = \{0}; uint8_t buf[{nCtTag + 16}] = \{0};\n" ++
  s!"  uint8_t z[{nCtTag + 16}] = \{0}; uint8_t cc[{nCtTag + 16}];\n" ++
  s!"  memset(cc, 0xCC, sizeof(cc));\n" ++
  -- Disjoint seal + valid open + tampered open
  "  if (aead_chacha20_poly1305_bssl_seal((uint64_t)(uintptr_t)out, " ++
    "(uint64_t)(uintptr_t)cfg_seal, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)pt, {nPt}) != 1) return 1;\n" ++
  s!"  if (memcmp(out, ct_tag, {nCtTag}) != 0) return 2;\n" ++
  "  if (aead_chacha20_poly1305_bssl_open((uint64_t)(uintptr_t)out, " ++
    "(uint64_t)(uintptr_t)cfg_open, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)ct_tag, {nCtTag}) != 1) return 3;\n" ++
  s!"  if (memcmp(out, pt, {nPt}) != 0) return 4;\n" ++
  s!"  memset(out, 0xAA, {nPt});\n" ++
  "  if (aead_chacha20_poly1305_bssl_open((uint64_t)(uintptr_t)out, " ++
    "(uint64_t)(uintptr_t)cfg_open, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)bad_ct_tag, {nCtTag}) != 0) return 5;\n" ++
  s!"  if (memcmp(out, z, {nPt}) != 0) return 6;\n" ++
  -- Exact in-place (out == in) seal + valid open + tampered-tag open (P0 fix!)
  s!"  memcpy(buf, pt, {nPt});\n" ++
  "  if (aead_chacha20_poly1305_bssl_seal((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)cfg_seal, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)buf, {nPt}) != 1) return 7;\n" ++
  s!"  if (memcmp(buf, ct_tag, {nCtTag}) != 0) return 8;\n" ++
  "  if (aead_chacha20_poly1305_bssl_open((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)cfg_open_inpl, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)buf, {nCtTag}) != 1) return 9;\n" ++
  s!"  if (memcmp(buf, pt, {nPt}) != 0) return 10;\n" ++
  s!"  memcpy(buf, bad_ct_tag, {nCtTag});\n" ++
  "  if (aead_chacha20_poly1305_bssl_open((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)cfg_open_inpl, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)buf, {nCtTag}) != 0) return 11;\n" ++
  s!"  if (memcmp(buf, z, {nCtTag}) != 0) return 12;\n" ++
  -- In-place harness entry valid & tampered
  "  if (aead_chacha20_poly1305_bssl_open_inplace_entry((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)cfg_open_inpl, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)ct_tag, {nCtTag}) != 1) return 13;\n" ++
  s!"  if (memcmp(buf, pt, {nPt}) != 0) return 14;\n" ++
  "  if (aead_chacha20_poly1305_bssl_open_inplace_entry((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)cfg_open_inpl, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)bad_ct_tag, {nCtTag}) != 0) return 15;\n" ++
  s!"  if (memcmp(buf, z, {nCtTag}) != 0) return 16;\n" ++
  -- Partial-overlap rejection (both directions, leaving buffer untouched)
  s!"  memset(buf, 0xCC, {nCtTag + 4});\n" ++
  "  if (aead_chacha20_poly1305_bssl_open((uint64_t)(uintptr_t)(buf + 1), " ++
    "(uint64_t)(uintptr_t)cfg_open_inpl, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)buf, {nCtTag}) != 0) return 17;\n" ++
  s!"  if (memcmp(buf, cc, {nCtTag + 4}) != 0) return 18;\n" ++
  "  if (aead_chacha20_poly1305_bssl_seal((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)cfg_seal, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)(buf + 1), {nPt}) != 0) return 19;\n" ++
  s!"  if (memcmp(buf, cc, {nCtTag + 4}) != 0) return 20;\n" ++
  -- Early-error zeroization (bad nonce_len, short max_out_len, short ct_tag_len)
  s!"  memset(out, 0xBB, {nCtTag});\n" ++
  "  if (aead_chacha20_poly1305_bssl_seal((uint64_t)(uintptr_t)out, " ++
    "(uint64_t)(uintptr_t)cfg_bad_nonce, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)pt, {nPt}) != 0) return 21;\n" ++
  s!"  if (memcmp(out, z, {nCtTag}) != 0) return 22;\n" ++
  "  memset(out, 0xBB, 10);\n" ++
  "  if (aead_chacha20_poly1305_bssl_seal((uint64_t)(uintptr_t)out, " ++
    "(uint64_t)(uintptr_t)cfg_short_out, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)pt, {nPt}) != 0) return 23;\n" ++
  "  if (memcmp(out, z, 10) != 0) return 24;\n" ++
  s!"  memset(out, 0xBB, {nPt});\n" ++
  "  if (aead_chacha20_poly1305_bssl_open((uint64_t)(uintptr_t)out, " ++
    "(uint64_t)(uintptr_t)cfg_open, (uint64_t)(uintptr_t)aad, " ++
    s!"{aad.length}, (uint64_t)(uintptr_t)ct_tag, 15) != 0) return 25;\n" ++
  s!"  if (memcmp(out, z, {nPt}) != 0) return 26;\n"

private def aesGcmTagCaseC (tagPrefix sealFn openFn : String) (cfgSeal cfgOpen : List UInt8)
    (ctFull tagFull : List UInt8) (tl rcBase : Nat) : String :=
  let tagTrunc := tagFull.take tl
  let badTag := match tagTrunc.reverse with
    | b :: rest => ((b ^^^ 0x80) :: rest).reverse
    | [] => []
  let ctTag := ctFull ++ tagTrunc
  let badCtTag := ctFull ++ badTag
  let nPt := ctFull.length
  let nCtTag := ctTag.length
  cHexArray s!"{tagPrefix}_cs" cfgSeal ++
  cHexArray s!"{tagPrefix}_co" cfgOpen ++
  cHexArray s!"{tagPrefix}_ct" ctTag ++
  cHexArray s!"{tagPrefix}_bad" badCtTag ++
  s!"  if ({sealFn}((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t){tagPrefix}_cs, " ++
    s!"(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)pt, {nPt}) != 1) return {rcBase};\n" ++
  s!"  if (memcmp(out, {tagPrefix}_ct, {nCtTag}) != 0) return {rcBase + 1};\n" ++
  s!"  if ({openFn}((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t){tagPrefix}_co, " ++
    s!"(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t){tagPrefix}_ct, {nCtTag}) != 1) " ++
    s!"return {rcBase + 2};\n" ++
  s!"  if (memcmp(out, pt, {nPt}) != 0) return {rcBase + 3};\n" ++
  s!"  memset(out, 0xAA, {nPt});\n" ++
  s!"  if ({openFn}((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t){tagPrefix}_co, " ++
    s!"(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t){tagPrefix}_bad, {nCtTag}) != 0) " ++
    s!"return {rcBase + 4};\n" ++
  s!"  if (memcmp(out, z, {nPt}) != 0) return {rcBase + 5};\n"

private def aesGcmHarnessC : String :=
  let k128 := AesGcm.nistGcmTc3Key128
  let k256 := AesGcm.nistGcmTc15Key
  let iv := AesGcm.nistGcmTc3Iv
  let aad := AesGcm.nistGcmTc4Aad
  let pt := AesGcm.nistGcmTc4Pt
  let ct128 := AesGcm.nistGcmTc4Ct128
  let tag128 := AesGcm.nistGcmTc4Tag128
  let ct256 := AesGcm.nistGcmTc16Ct
  let tag256 := AesGcm.nistGcmTc16Tag
  let ctTag128 := ct128 ++ tag128
  let bad128 := ct128 ++ AesGcm.tamperTag0 tag128
  let ctTag256 := ct256 ++ tag256
  let bad256 := ct256 ++ AesGcm.tamperTag0 tag256
  cHexArray "aad" aad ++
  cHexArray "pt" pt ++
  cHexArray "ct128_16" ctTag128 ++
  cHexArray "bad128_16" bad128 ++
  cHexArray "ct256_16" ctTag256 ++
  cHexArray "bad256_16" bad256 ++
  cHexArray "c128_inpl" (AesGcm.aes128GcmBsslCfg k128 iv 12 16 76) ++
  cHexArray "c256_inpl" (AesGcm.aes256GcmBsslCfg k256 iv 12 16 76) ++
  cHexArray "c128_badnl" (AesGcm.aes128GcmBsslCfg k128 iv 16 16 76) ++
  cHexArray "c128_tl0" (AesGcm.aes128GcmBsslCfg k128 iv 12 0 76) ++
  cHexArray "c128_tl17" (AesGcm.aes128GcmBsslCfg k128 iv 12 17 76) ++
  cHexArray "c256_short" (AesGcm.aes256GcmBsslCfg k256 iv 12 16 12) ++
  "  uint8_t out[128] = {0}; uint8_t buf[128] = {0}; uint8_t z[128] = {0};\n" ++
  "  uint8_t cc[128]; memset(cc, 0xCC, sizeof(cc));\n" ++
  -- Variable tag_len in {16, 12, 4, 1} for AES-128 & AES-256
  aesGcmTagCaseC "a128_16" "aes128_gcm_bssl_seal" "aes128_gcm_bssl_open"
    (AesGcm.aes128GcmBsslCfg k128 iv 12 16 76) (AesGcm.aes128GcmBsslCfg k128 iv 12 16 60)
    ct128 tag128 16 1 ++
  aesGcmTagCaseC "a128_12" "aes128_gcm_bssl_seal" "aes128_gcm_bssl_open"
    (AesGcm.aes128GcmBsslCfg k128 iv 12 12 72) (AesGcm.aes128GcmBsslCfg k128 iv 12 12 60)
    ct128 tag128 12 10 ++
  aesGcmTagCaseC "a128_4" "aes128_gcm_bssl_seal" "aes128_gcm_bssl_open"
    (AesGcm.aes128GcmBsslCfg k128 iv 12 4 64) (AesGcm.aes128GcmBsslCfg k128 iv 12 4 60)
    ct128 tag128 4 20 ++
  aesGcmTagCaseC "a128_1" "aes128_gcm_bssl_seal" "aes128_gcm_bssl_open"
    (AesGcm.aes128GcmBsslCfg k128 iv 12 1 61) (AesGcm.aes128GcmBsslCfg k128 iv 12 1 60)
    ct128 tag128 1 30 ++
  aesGcmTagCaseC "a256_16" "aes256_gcm_bssl_seal" "aes256_gcm_bssl_open"
    (AesGcm.aes256GcmBsslCfg k256 iv 12 16 76) (AesGcm.aes256GcmBsslCfg k256 iv 12 16 60)
    ct256 tag256 16 40 ++
  aesGcmTagCaseC "a256_12" "aes256_gcm_bssl_seal" "aes256_gcm_bssl_open"
    (AesGcm.aes256GcmBsslCfg k256 iv 12 12 72) (AesGcm.aes256GcmBsslCfg k256 iv 12 12 60)
    ct256 tag256 12 50 ++
  aesGcmTagCaseC "a256_1" "aes256_gcm_bssl_seal" "aes256_gcm_bssl_open"
    (AesGcm.aes256GcmBsslCfg k256 iv 12 1 61) (AesGcm.aes256GcmBsslCfg k256 iv 12 1 60)
    ct256 tag256 1 60 ++
  -- Critical P0 in-place (out == in) seal + valid open + tampered-tag open for AES-128 & AES-256
  "  memcpy(buf, pt, 60);\n" ++
  "  if (aes128_gcm_bssl_seal((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c128_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 60) != 1) return 70;\n" ++
  "  if (memcmp(buf, ct128_16, 76) != 0) return 71;\n" ++
  "  if (aes128_gcm_bssl_open((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c128_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 76) != 1) return 72;\n" ++
  "  if (memcmp(buf, pt, 60) != 0) return 73;\n" ++
  "  memcpy(buf, bad128_16, 76);\n" ++
  "  if (aes128_gcm_bssl_open((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c128_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 76) != 0) return 74;\n" ++
  "  if (memcmp(buf, z, 76) != 0) return 75;\n" ++
  "  if (aes128_gcm_bssl_open_inplace_entry((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)c128_inpl, (uint64_t)(uintptr_t)aad, 20, " ++
    "(uint64_t)(uintptr_t)ct128_16, 76) != 1) return 76;\n" ++
  "  if (memcmp(buf, pt, 60) != 0) return 77;\n" ++
  "  if (aes128_gcm_bssl_open_inplace_entry((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)c128_inpl, (uint64_t)(uintptr_t)aad, 20, " ++
    "(uint64_t)(uintptr_t)bad128_16, 76) != 0) return 78;\n" ++
  "  if (memcmp(buf, z, 76) != 0) return 79;\n" ++
  "  memcpy(buf, pt, 60);\n" ++
  "  if (aes256_gcm_bssl_seal((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c256_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 60) != 1) return 80;\n" ++
  "  if (memcmp(buf, ct256_16, 76) != 0) return 81;\n" ++
  "  if (aes256_gcm_bssl_open((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c256_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 76) != 1) return 82;\n" ++
  "  if (memcmp(buf, pt, 60) != 0) return 83;\n" ++
  "  memcpy(buf, bad256_16, 76);\n" ++
  "  if (aes256_gcm_bssl_open((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c256_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 76) != 0) return 84;\n" ++
  "  if (memcmp(buf, z, 76) != 0) return 85;\n" ++
  "  if (aes256_gcm_bssl_open_inplace_entry((uint64_t)(uintptr_t)buf, " ++
    "(uint64_t)(uintptr_t)c256_inpl, (uint64_t)(uintptr_t)aad, 20, " ++
    "(uint64_t)(uintptr_t)bad256_16, 76) != 0) return 86;\n" ++
  "  if (memcmp(buf, z, 76) != 0) return 87;\n" ++
  -- Partial-overlap rejection (both directions, leaving buffer untouched)
  "  memset(buf, 0xCC, 80);\n" ++
  "  if (aes128_gcm_bssl_open((uint64_t)(uintptr_t)(buf + 1), (uint64_t)(uintptr_t)c128_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)buf, 76) != 0) return 88;\n" ++
  "  if (memcmp(buf, cc, 80) != 0) return 89;\n" ++
  "  if (aes256_gcm_bssl_seal((uint64_t)(uintptr_t)buf, (uint64_t)(uintptr_t)c256_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)(buf + 1), 60) != 0) return 90;\n" ++
  "  if (memcmp(buf, cc, 80) != 0) return 91;\n" ++
  -- Early-error zeroization (bad nonce_len, tag_len=0, tag_len=17, short max_out_len, short ct)
  "  memset(out, 0xBB, 76);\n" ++
  "  if (aes128_gcm_bssl_seal((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t)c128_badnl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)pt, 60) != 0) return 92;\n" ++
  "  if (memcmp(out, z, 76) != 0) return 93;\n" ++
  "  memset(out, 0xBB, 76);\n" ++
  "  if (aes128_gcm_bssl_open((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t)c128_tl0, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)ct128_16, 76) != 0) return 94;\n" ++
  "  if (memcmp(out, z, 76) != 0) return 95;\n" ++
  "  memset(out, 0xBB, 76);\n" ++
  "  if (aes128_gcm_bssl_seal((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t)c128_tl17, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)pt, 60) != 0) return 96;\n" ++
  "  if (memcmp(out, z, 76) != 0) return 97;\n" ++
  "  memset(out, 0xBB, 12);\n" ++
  "  if (aes256_gcm_bssl_open((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t)c256_short, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)ct256_16, 76) != 0) return 98;\n" ++
  "  if (memcmp(out, z, 12) != 0) return 99;\n" ++
  "  memset(out, 0xBB, 76);\n" ++
  "  if (aes128_gcm_bssl_open((uint64_t)(uintptr_t)out, (uint64_t)(uintptr_t)c128_inpl, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)ct128_16, 15) != 0) return 100;\n" ++
  "  if (memcmp(out, z, 76) != 0) return 101;\n"

private def p256HarnessC : String :=
  let iPriv := P256Ecc.encodeBE32 P256Ecc.rfc5903_i_priv
  let iPub := P256Ecc.sec1EncodeUncompressed P256Ecc.rfc5903_i_pubx P256Ecc.rfc5903_i_puby
  let rPriv := P256Ecc.encodeBE32 P256Ecc.rfc5903_r_priv
  let rPub := P256Ecc.sec1EncodeUncompressed P256Ecc.rfc5903_r_pubx P256Ecc.rfc5903_r_puby
  let shared := P256Ecc.encodeBE32 P256Ecc.rfc5903_shared_x
  let wp1Priv := P256Ecc.encodeBE32 P256Ecc.wycheproof1_priv
  let wp1Pub := P256Ecc.sec1EncodeUncompressed P256Ecc.wycheproof1_pubx P256Ecc.wycheproof1_puby
  let wp1Shared := P256Ecc.encodeBE32 P256Ecc.wycheproof1_shared_x
  let badOffCurve1 := P256Ecc.sec1EncodeUncompressed P256Ecc.Gx (P256Ecc.Gy + 1)
  let badOffCurve2 := P256Ecc.sec1EncodeUncompressed 1 1
  let badInf := P256Ecc.sec1EncodeUncompressed 0 0
  let badXp := P256Ecc.sec1EncodeUncompressed P256Ecc.p256 P256Ecc.Gy
  let badYp := P256Ecc.sec1EncodeUncompressed P256Ecc.Gx P256Ecc.p256
  let badTag00 := 0x00 :: P256Ecc.encodeBE32 P256Ecc.Gx ++ P256Ecc.encodeBE32 P256Ecc.Gy
  let badTag02 := 0x02 :: P256Ecc.encodeBE32 P256Ecc.Gx ++ P256Ecc.encodeBE32 P256Ecc.Gy
  let badTag03 := 0x03 :: P256Ecc.encodeBE32 P256Ecc.Gx ++ P256Ecc.encodeBE32 P256Ecc.Gy
  let dZero := P256Ecc.encodeBE32 0
  let dN := P256Ecc.encodeBE32 P256Ecc.n256
  let dN1 := P256Ecc.encodeBE32 (P256Ecc.n256 + 1)
  let leG := (P256Ecc.encodeBE32 P256Ecc.Gx).reverse ++ (P256Ecc.encodeBE32 P256Ecc.Gy).reverse
  let leOff := (P256Ecc.encodeBE32 P256Ecc.Gx).reverse ++
    (P256Ecc.encodeBE32 (P256Ecc.Gy + 1)).reverse
  let leD1 := (P256Ecc.encodeBE32 1).reverse
  let leDN := (P256Ecc.encodeBE32 P256Ecc.n256).reverse
  cHexArray "i_priv" iPriv ++
  cHexArray "i_pub" iPub ++
  cHexArray "r_priv" rPriv ++
  cHexArray "r_pub" rPub ++
  cHexArray "shared" shared ++
  cHexArray "wp1_priv" wp1Priv ++
  cHexArray "wp1_pub" wp1Pub ++
  cHexArray "wp1_shared" wp1Shared ++
  cHexArray "bad_off1" badOffCurve1 ++
  cHexArray "bad_off2" badOffCurve2 ++
  cHexArray "bad_inf" badInf ++
  cHexArray "bad_xp" badXp ++
  cHexArray "bad_yp" badYp ++
  cHexArray "bad_t00" badTag00 ++
  cHexArray "bad_t02" badTag02 ++
  cHexArray "bad_t03" badTag03 ++
  cHexArray "d_zero" dZero ++
  cHexArray "d_n" dN ++
  cHexArray "d_n1" dN1 ++
  cHexArray "le_g" leG ++
  cHexArray "le_off" leOff ++
  cHexArray "le_d1" leD1 ++
  cHexArray "le_dn" leDN ++
  "  uint8_t out32[32] = {0}; uint8_t out65[65] = {0}; uint8_t le_ws[768] = {0};\n" ++
  "  uint8_t z65[65] = {0};\n" ++
  -- Positive RFC 5903 + Wycheproof #1
  "  if (p256_keygen_sec1((uint64_t)(uintptr_t)i_priv, 32, " ++
    "(uint64_t)(uintptr_t)out65, 65) != 1) return 1;\n" ++
  "  if (memcmp(out65, i_pub, 65) != 0) return 2;\n" ++
  "  if (p256_keygen_sec1((uint64_t)(uintptr_t)r_priv, 32, " ++
    "(uint64_t)(uintptr_t)out65, 65) != 1) return 3;\n" ++
  "  if (memcmp(out65, r_pub, 65) != 0) return 4;\n" ++
  "  if (p256_ecdh_sec1((uint64_t)(uintptr_t)i_priv, 32, (uint64_t)(uintptr_t)r_pub, 65, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 1) return 5;\n" ++
  "  if (memcmp(out32, shared, 32) != 0) return 6;\n" ++
  "  if (p256_ecdh_sec1((uint64_t)(uintptr_t)r_priv, 32, (uint64_t)(uintptr_t)i_pub, 65, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 1) return 7;\n" ++
  "  if (memcmp(out32, shared, 32) != 0) return 8;\n" ++
  "  if (p256_ecdh_sec1((uint64_t)(uintptr_t)wp1_priv, 32, (uint64_t)(uintptr_t)wp1_pub, 65, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 1) return 9;\n" ++
  "  if (memcmp(out32, wp1_shared, 32) != 0) return 10;\n" ++
  -- Negative Wycheproof peer rejections (invalid curve, infinity, >= p256, bad SEC1 prefix)
  "  const uint8_t *bad_peers[8] = { bad_off1, bad_off2, bad_inf, bad_xp, bad_yp, " ++
    "bad_t00, bad_t02, bad_t03 };\n" ++
  "  for (int i = 0; i < 8; ++i) {\n" ++
  "    memset(out32, 0xAA, 32);\n" ++
  "    if (p256_ecdh_sec1((uint64_t)(uintptr_t)i_priv, 32, " ++
    "(uint64_t)(uintptr_t)bad_peers[i], 65, (uint64_t)(uintptr_t)out32, 32) != 0) " ++
    "return 20 + i;\n" ++
  "    if (memcmp(out32, z65, 32) != 0) return 30 + i;\n" ++
  "  }\n" ++
  -- Negative scalar range rejections (d = 0, d = n256, d = n256 + 1) in ECDH & Keygen
  "  const uint8_t *bad_ds[3] = { d_zero, d_n, d_n1 };\n" ++
  "  for (int i = 0; i < 3; ++i) {\n" ++
  "    memset(out32, 0xAA, 32);\n" ++
  "    if (p256_ecdh_sec1((uint64_t)(uintptr_t)bad_ds[i], 32, " ++
    "(uint64_t)(uintptr_t)r_pub, 65, (uint64_t)(uintptr_t)out32, 32) != 0) return 40 + i;\n" ++
  "    if (memcmp(out32, z65, 32) != 0) return 45 + i;\n" ++
  "    memset(out65, 0xAA, 65);\n" ++
  "    if (p256_keygen_sec1((uint64_t)(uintptr_t)bad_ds[i], 32, " ++
    "(uint64_t)(uintptr_t)out65, 65) != 0) return 50 + i;\n" ++
  "    if (memcmp(out65, z65, 65) != 0) return 55 + i;\n" ++
  "  }\n" ++
  -- Length guards + hardened LE wrapper
  "  memset(out32, 0xAA, 32);\n" ++
  "  if (p256_ecdh_sec1((uint64_t)(uintptr_t)i_priv, 31, (uint64_t)(uintptr_t)r_pub, 65, " ++
    "(uint64_t)(uintptr_t)out32, 32) != 0) return 60;\n" ++
  "  if (memcmp(out32, z65, 32) != 0) return 61;\n" ++
  "  if (p256_scalarmult_bytes_checked((uint64_t)(uintptr_t)le_d1, 32, " ++
    "(uint64_t)(uintptr_t)le_g, 64, (uint64_t)(uintptr_t)le_ws, 768) != 1) return 62;\n" ++
  "  if (memcmp(le_ws, le_g, 64) != 0) return 63;\n" ++
  "  memset(le_ws, 0xAA, 64);\n" ++
  "  if (p256_scalarmult_bytes_checked((uint64_t)(uintptr_t)le_d1, 32, " ++
    "(uint64_t)(uintptr_t)le_off, 64, (uint64_t)(uintptr_t)le_ws, 768) != 0) return 64;\n" ++
  "  if (memcmp(le_ws, z65, 64) != 0) return 65;\n" ++
  "  memset(le_ws, 0xAA, 64);\n" ++
  "  if (p256_scalarmult_bytes_checked((uint64_t)(uintptr_t)le_d1, 32, " ++
    "(uint64_t)(uintptr_t)z65, 64, (uint64_t)(uintptr_t)le_ws, 768) != 0) return 66;\n" ++
  "  if (memcmp(le_ws, z65, 64) != 0) return 67;\n" ++
  "  memset(le_ws, 0xAA, 64);\n" ++
  "  if (p256_scalarmult_bytes_checked((uint64_t)(uintptr_t)le_dn, 32, " ++
    "(uint64_t)(uintptr_t)le_g, 64, (uint64_t)(uintptr_t)le_ws, 768) != 0) return 68;\n" ++
  "  if (memcmp(le_ws, z65, 64) != 0) return 69;\n"

#eval show IO Unit from do
  let cc := "cc"
  IO.FS.withTempDir fun dir => do
    runPrintCUbsan dir cc "x25519_bssl" X25519.x25519BsslMod x25519HarnessC
    runPrintCUbsan dir cc "chacha_bssl" ChaChaPoly.chaChaPolyBsslMod chachaHarnessC
    runPrintCUbsan dir cc "aesgcm_bssl" AesGcm.aesGcmBsslMod aesGcmHarnessC
    runPrintCUbsan dir cc "p256_bssl" P256Ecc.p256BsslMod p256HarnessC

/-! ## 4. Summary of Kernel `#assert_std3` Audits

All deliverables are kernel-audited via `#assert_std3` in single-context modules (avoiding
dual-ISA private-environment mixing during `Std3Guard` private-env loading):
- `LeanQbeTest.T.Common.BsslM2FidAllX64Ct`: `#assert_std3` across all 5 x86-64 `ctOpCleanProg`
  machine certificates.
- `LeanQbeTest.T.Common.BsslM2FidAllArm64Ct`: `#assert_std3` across all 5 AArch64 `ctOpCleanProg`
  machine certificates.
- `LeanQbeTest.T.Common.BsslM2FidStd3Audit`: `#assert_std3` across `CtKit`, `X25519`, `ChaChaPoly`,
  `AesGcm`, and `P256Ecc` functional, DOIT CT, `IsCT`, noninterference, and KAT theorems.
-/

end LeanQbeTest.T.BsslM2FidAeadEccTest
