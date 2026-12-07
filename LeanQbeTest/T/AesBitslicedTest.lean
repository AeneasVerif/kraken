/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.PrintC
import LeanQbe.T.Examples.Crypto.AesBitsliced.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization, Official NIST KATs, UBSan, & Benchmarks (`AesBitslicedTest`)

Arch-isolated (`0` AArch64 imports), `<= std3`, `0` custom axioms:
1. **`aesX64Cert` / `aesX64Img` / `aesX64Real`**: closed host-free x86-64 realization
   (`Realization Amd64.Native.byteSem aesBitslicedUnit`) exporting all three entry points
   `["aes128_bs4_entry", "aes256_bs4_entry", "ghash_entry"]` with `abiClean` and
   `noBareRelLabelProg` proved by kernel reduction.
2. **`#assert_std3` & `Lean.collectAxioms` guards** across `aesX64Real`, x86-64 soundness/totality
   theorems, and `aesVerifiedMod` / `aes128Verified` / `aes256Verified` / `ghashVerified`.
3. **Official NIST FIPS-197, SP 800-38A, & SP 800-38D KAT Vectors** verified 5 ways:
   - Pure mathematical `Spec` (`#guard`),
   - Verified fuel-free `FastInterp` (`Fuse` + `Pack64`, `runVerifiedPackedWith`),
   - `PrintC` ISO C99 compiled with `clang -fsanitize=undefined -fsanitize-trap=undefined` (UBSan),
   - `PrintC` ISO C99 compiled with `clang -O3`,
   - Native LeanQbe x86-64 assembly (`Kraken.X64.toATT` of `compileModuleFlat`),
   plus invalid-length rejection tests, 256-round differential fuzzing, and pinned x86-64 `rdtsc`
   cycles/byte benchmarks vs `clang -O3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AesBitslicedTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.PrintC
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 Realization (`aesX64Real : Realization byteSem aesBitslicedUnit`) -/

abbrev aesExports : List Sym := ["aes128_bs4_entry", "aes256_bs4_entry", "ghash_entry"]

open scoped LeanQbe.T in
linked_seg_cert! aesX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean aesBitslicedFlatMod
  (hints := live) (chunkSize := 1) (staged := true)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image aesX64Img := aesX64Cert.code
  exports ["aes128_bs4_entry", "aes256_bs4_entry", "ghash_entry"]

theorem aesX64_abiClean : abiClean aesX64Cert.code = true := by
  t_kernel_rfl

private theorem aesX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + aesX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (aesX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck aesX64Img.check base).prog = true
  rw [(checkImage_loaded aesX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def aesX64RealRaw : Realization byteSem aesBitslicedUnit :=
  realizeLinked aesBitslicedUnit aesX64Cert (by decide)
    aesX64Img aesExports (ImageOk.of_checkValidNat aesX64Img.valid)
    aesX64Img.hostOf aesX64Img.loaded aesX64_abiClean aesX64_noBareRelLabel

private theorem aesX64Real_lift :
    ∀ {fn abi dom post}, fn ∈ aesExports →
      QbeCallSpec aesBitslicedUnit fn abi dom post →
      aesX64Img.Spec byteSem dom fn abi post :=
  aesX64RealRaw.lift

/-- Closed host-free x86-64 realization of `aesBitslicedUnit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def aesX64Real : Realization byteSem aesBitslicedUnit :=
  Realization.mk aesX64Img aesExports aesX64Real_lift

theorem aesX64_entries_len : aesX64Img.entries.length = 3 := by decide

theorem aesX64_has_aes128 :
    ∃ off, aesX64Img.entry? "aes128_bs4_entry" = some off ∧ off < aesX64Img.text.size :=
  (ImageOk.of_checkValidNat aesX64Img.valid).entry_ok "aes128_bs4_entry" (by decide)

theorem aesX64_has_aes256 :
    ∃ off, aesX64Img.entry? "aes256_bs4_entry" = some off ∧ off < aesX64Img.text.size :=
  (ImageOk.of_checkValidNat aesX64Img.valid).entry_ok "aes256_bs4_entry" (by decide)

theorem aesX64_has_ghash :
    ∃ off, aesX64Img.entry? "ghash_entry" = some off ∧ off < aesX64Img.text.size :=
  (ImageOk.of_checkValidNat aesX64Img.valid).entry_ok "ghash_entry" (by decide)

theorem aes128Bs4_x64_spec :
    aesX64Img.Spec byteSem aes128Bs4Dom "aes128_bs4_entry" aes128Bs4Abi aes128Bs4Post :=
  aesX64Real.lift (by decide) aes128Bs4_callSpec

theorem aes256Bs4_x64_spec :
    aesX64Img.Spec byteSem aes256Bs4Dom "aes256_bs4_entry" aes256Bs4Abi aes256Bs4Post :=
  aesX64Real.lift (by decide) aes256Bs4_callSpec

theorem ghash_x64_spec :
    aesX64Img.Spec byteSem ghashDom "ghash_entry" ghashAbi ghashPost :=
  aesX64Real.lift (by decide) ghash_callSpec

/-- **Top-level x86-64 `byteSem` Soundness for 4-Block Bitsliced AES-128 (`<= std3`)**. -/
theorem aes128Bs4_x64_sound {key16 pt64 : List UInt8} {obs : NativeObs}
    (hkl : key16.length = 16) (hpl : pt64.length = 64)
    (hret : aesX64Real.image.Returns byteSem "aes128_bs4_entry"
      aes128Bs4Abi #[key16, pt64] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes128Encrypt4Bytes key16 pt64 :=
  aes128Bs4_realized_sound aesX64Real (by decide) hkl hpl hret

/-- **Top-level x86-64 `byteSem` Soundness for 4-Block Bitsliced AES-256 (`<= std3`)**. -/
theorem aes256Bs4_x64_sound {key32 pt64 : List UInt8} {obs : NativeObs}
    (hkl : key32.length = 32) (hpl : pt64.length = 64)
    (hret : aesX64Real.image.Returns byteSem "aes256_bs4_entry"
      aes256Bs4Abi #[key32, pt64] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes256Encrypt4Bytes key32 pt64 :=
  aes256Bs4_realized_sound aesX64Real (by decide) hkl hpl hret

/-- **Top-level x86-64 `byteSem` Soundness for Constant-Time SP 800-38D GHASH (`<= std3`)**. -/
theorem ghash_x64_sound {h16 dataBs : List UInt8} {obs : NativeObs}
    (hhl : h16.length = 16) (hdmod : dataBs.length % 16 = 0)
    (hfit : 16 + dataBs.length + 16 ≤ maxNativeArenaBytes)
    (hret : aesX64Real.image.Returns byteSem "ghash_entry"
      ghashAbi #[h16, dataBs] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = ghashBytes h16 dataBs :=
  ghash_realized_sound aesX64Real (by decide) hhl hdmod hfit hret

/-- Consistency on x86-64: none of the three procedures has a vacuous contract. -/
theorem aes_x64_all_three_consistent :
    (¬ QbeCallSpec aesBitslicedUnit "aes128_bs4_entry" aes128Bs4Abi aes128Bs4Dom
        (fun _ _ => False)) ∧
    (¬ QbeCallSpec aesBitslicedUnit "aes256_bs4_entry" aes256Bs4Abi aes256Bs4Dom
        (fun _ _ => False)) ∧
    (¬ QbeCallSpec aesBitslicedUnit "ghash_entry" ghashAbi ghashDom
        (fun _ _ => False)) := by
  have hd128 : aes128Bs4Dom #[ [], [] ] = true :=
    aesBsDom_of_len_le (by decide) (by decide)
  have hd256 : aes256Bs4Dom #[ [], [] ] = true :=
    aesBsDom_of_len_le (by decide) (by decide)
  have hdgh : ghashDom #[ [], [] ] = true :=
    aesBsDom_of_len_le (by decide) (by decide)
  exact ⟨fun h => CodeImage.domOk_not_spec_false hd128 (aesX64Real.lift (by decide) h),
         fun h => CodeImage.domOk_not_spec_false hd256 (aesX64Real.lift (by decide) h),
         fun h => CodeImage.domOk_not_spec_false hdgh (aesX64Real.lift (by decide) h)⟩

/-- Totality on x86-64 for `aes128_bs4_entry`. -/
theorem aes128Bs4_x64_exists_returns {key16 pt64 : List UInt8}
    (hkl : key16.length = 16) (hpl : pt64.length = 64) :
    ∃ obs, aesX64Img.Returns byteSem "aes128_bs4_entry" aes128Bs4Abi #[key16, pt64] obs ∧
      obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes128Encrypt4Bytes key16 pt64 := by
  have hdom : aes128Bs4Dom #[key16, pt64] = true :=
    aesBsDom_of_len_le (by decide) (by unfold maxNativeArenaBytes; omega)
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec aes128Bs4_x64_spec hdom
  exact ⟨obs, hret, aes128Bs4_x64_sound hkl hpl hret⟩

/-- Totality on x86-64 for `aes256_bs4_entry`. -/
theorem aes256Bs4_x64_exists_returns {key32 pt64 : List UInt8}
    (hkl : key32.length = 32) (hpl : pt64.length = 64) :
    ∃ obs, aesX64Img.Returns byteSem "aes256_bs4_entry" aes256Bs4Abi #[key32, pt64] obs ∧
      obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes256Encrypt4Bytes key32 pt64 := by
  have hdom : aes256Bs4Dom #[key32, pt64] = true :=
    aesBsDom_of_len_le (by decide) (by unfold maxNativeArenaBytes; omega)
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec aes256Bs4_x64_spec hdom
  exact ⟨obs, hret, aes256Bs4_x64_sound hkl hpl hret⟩

/-- Totality on x86-64 for `ghash_entry`. -/
theorem ghash_x64_exists_returns {h16 dataBs : List UInt8}
    (hhl : h16.length = 16) (hdmod : dataBs.length % 16 = 0)
    (hfit : 16 + dataBs.length + 16 ≤ maxNativeArenaBytes) :
    ∃ obs, aesX64Img.Returns byteSem "ghash_entry" ghashAbi #[h16, dataBs] obs ∧
      obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = ghashBytes h16 dataBs := by
  have hdom : ghashDom #[h16, dataBs] = true :=
    aesBsDom_of_len_le (by decide) (by omega)
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec ghash_x64_spec hdom
  exact ⟨obs, hret, ghash_x64_sound hhl hdmod hfit hret⟩

/-! ## 2. `#assert_std3` & `collectAxioms` Kernel Audits -/

#assert_std3 aesX64_abiClean
#assert_std3 aesX64Real
#assert_std3 aesX64_entries_len
#assert_std3 aesX64_has_aes128
#assert_std3 aesX64_has_aes256
#assert_std3 aesX64_has_ghash
#assert_std3 aes128Bs4_x64_spec
#assert_std3 aes256Bs4_x64_spec
#assert_std3 ghash_x64_spec
#assert_std3 aes128Bs4_x64_sound
#assert_std3 aes256Bs4_x64_sound
#assert_std3 ghash_x64_sound
#assert_std3 aes_x64_all_three_consistent
#assert_std3 aes128Bs4_x64_exists_returns
#assert_std3 aes256Bs4_x64_exists_returns
#assert_std3 ghash_x64_exists_returns

run_meta do
  for thm in [``aesVerifiedMod, ``aes128Verified, ``aes256Verified, ``ghashVerified] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 3. Official NIST FIPS-197, SP 800-38A, & SP 800-38D Pure `Spec` KAT Vectors -/

private theorem aesFiPre_mk (scrBytes : Nat) (in0 in1 : List UInt8)
    (h0 : in0.length ≤ maxNativeArenaBytes) (h1 : in1.length ≤ maxNativeArenaBytes) :
    AesFiPre scrBytes (canonAes5Args scrBytes in0.length in1.length)
      (ByteArray.mk (List.replicate scrBytes 0 ++ in0 ++ in1).toArray).data.toList :=
  ⟨in0, in1, h0, h1, by simp, rfl⟩

meta section

private def hexNib (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then UInt8.ofNat (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then UInt8.ofNat (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then UInt8.ofNat (c.toNat - 'A'.toNat + 10)
  else 0

private def hexPairs : List Char → List UInt8
  | c1 :: c2 :: rest => ((hexNib c1 <<< 4) ||| hexNib c2) :: hexPairs rest
  | _ => []

private def hexBytes (s : String) : List UInt8 :=
  hexPairs s.toList

private def rep4 (b16 : List UInt8) : List UInt8 :=
  b16 ++ b16 ++ b16 ++ b16

-- Official NIST FIPS-197 Appendix B (AES-128)
private def k128AppB : List UInt8 := hexBytes "2b7e151628aed2a6abf7158809cf4f3c"
private def ptAppB   : List UInt8 := hexBytes "3243f6a8885a308d313198a2e0370734"
private def ctAppB   : List UInt8 := hexBytes "3925841d02dc09fbdc118597196a0b32"

-- Official NIST FIPS-197 Appendix C.1 (AES-128)
private def k128AppC1 : List UInt8 := hexBytes "000102030405060708090a0b0c0d0e0f"
private def ptAppC    : List UInt8 := hexBytes "00112233445566778899aabbccddeeff"
private def ct128AppC : List UInt8 := hexBytes "69c4e0d86a7b0430d8cdb78070b4c55a"

-- Official NIST SP 800-38A §F.1.1 (AES-128 ECB 4 distinct parallel blocks)
private def pt38a4 : List UInt8 :=
  hexBytes ("6bc1bee22e409f96e93d7e117393172a" ++ "ae2d8a571e03ac9c9eb76fac45af8e51" ++
            "30c81c46a35ce411e5fbc1191a0a52ef" ++ "f69f2445df4f9b17ad2b417be66c3710")
private def ct128Sp38a4 : List UInt8 :=
  hexBytes ("3ad77bb40d7a3660a89ecaf32466ef97" ++ "f5d3d58503b9699de785895a96fdbaaf" ++
            "43b1cd7f598ece23881b00e3ed030688" ++ "7b0c785e27e8ad3f8223207104725dd4")

-- Official NIST FIPS-197 Appendix C.3 (AES-256)
private def k256AppC3 : List UInt8 :=
  hexBytes ("000102030405060708090a0b0c0d0e0f" ++ "101112131415161718191a1b1c1d1e1f")
private def ct256AppC : List UInt8 := hexBytes "8ea2b7ca516745bfeafc49904b496089"

-- Official NIST SP 800-38A §F.1.5 (AES-256 ECB 4 distinct parallel blocks)
private def k256Sp38a : List UInt8 :=
  hexBytes ("603deb1015ca71be2b73aef0857d7781" ++ "1f352c073b6108d72d9810a30914dff4")
private def ct256Sp38a4 : List UInt8 :=
  hexBytes ("f3eed1bdb5d2a03c064b5a7e3db181f8" ++ "591ccb10d410ed26dc5ba74a31362870" ++
            "b6ed21b99ca6f4f9f153e7b1beafed1d" ++ "23304b7a39f9f3ff067d8d8f9e24ecc7")

-- Official NIST SP 800-38D Appendix B GCM Hash Subkeys & GHASH Test Cases (TC1..TC4, TC15, TC16)
private def z16     : List UInt8 := List.replicate 16 0
private def z32     : List UInt8 := List.replicate 32 0
private def kGcmTc3 : List UInt8 := hexBytes "feffe9928665731c6d6a8f9467308308"
private def kGcmTc16 : List UInt8 :=
  hexBytes ("feffe9928665731c6d6a8f9467308308" ++ "feffe9928665731c6d6a8f9467308308")
private def hGcmTc1  : List UInt8 := hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e"
private def hGcmTc3  : List UInt8 := hexBytes "b83b533708bf535d0aa6e52980d53b78"
private def hGcmTc15 : List UInt8 := hexBytes "dc95c078a2408989ad48a21492842087"
private def hGcmTc16 : List UInt8 := hexBytes "acbef20579b4b8ebce889bac8732dad7"

private def ghInTc2 : List UInt8 :=
  hexBytes ("0388dace60b6a392f328c2b971b2fe78" ++ "00000000000000000000000000000080")
private def ghTagTc2 : List UInt8 := hexBytes "f38cbb1ad69223dcc3457ae5b6b0f885"

private def ghInTc3 : List UInt8 :=
  hexBytes ("42831ec2217774244b7221b784d0d49c" ++ "e3aa212f2c02a4e035c17e2329aca12e" ++
            "21d514b25466931c7d8f6a5aac84aa05" ++ "1ba30b396a0aac973d58e091473f5985" ++
            "00000000000000000000000000000200")
private def ghTagTc3 : List UInt8 := hexBytes "7f1b32b81b820d02614f8895ac1d4eac"

private def ghInTc4 : List UInt8 :=
  hexBytes ("feedfacedeadbeeffeedfacedeadbeef" ++ "abaddad2000000000000000000000000" ++
            "42831ec2217774244b7221b784d0d49c" ++ "e3aa212f2c02a4e035c17e2329aca12e" ++
            "21d514b25466931c7d8f6a5aac84aa05" ++ "1ba30b396a0aac973d58e09100000000" ++
            "00000000000000a000000000000001e0")
private def ghTagTc4 : List UInt8 := hexBytes "698e57f70e6ecc7fd9463b7260a9ae5f"

private def ghInTc15 : List UInt8 :=
  hexBytes ("cea7403d4d606b6e074ec5d3baf39d18" ++ "00000000000000000000000000000080")
private def ghTagTc15 : List UInt8 := hexBytes "83de425c5edc5d498f382c441041ca92"

private def ghInTc16 : List UInt8 :=
  hexBytes ("feedfacedeadbeeffeedfacedeadbeef" ++ "abaddad2000000000000000000000000" ++
            "522dc1f099567d07f47f37a32a84427d" ++ "643a8cdcbfe5c0c97598a2bd2555d1aa" ++
            "8cb08e48590dbb3da7b08b1056828838" ++ "c5f61e6393ba7a0abcc9f66200000000" ++
            "00000000000000a000000000000001e0")
private def ghTagTc16 : List UInt8 := hexBytes "8bd0c4d8aacd391e67cca447e8c38f65"

-- Pure `Spec` `#guard` checks on all official NIST vectors
#guard aes128Encrypt4Bytes k128AppB (rep4 ptAppB) == rep4 ctAppB
#guard aes128Encrypt4Bytes k128AppC1 (rep4 ptAppC) == rep4 ct128AppC
#guard aes128Encrypt4Bytes k128AppB pt38a4 == ct128Sp38a4
#guard aes256Encrypt4Bytes k256AppC3 (rep4 ptAppC) == rep4 ct256AppC
#guard aes256Encrypt4Bytes k256Sp38a pt38a4 == ct256Sp38a4

-- NIST SP 800-38D GCM Hash Subkey derivation H = AES_K(0^128)
#guard aes128Encrypt4Bytes z16 (rep4 z16) == rep4 hGcmTc1
#guard aes128Encrypt4Bytes kGcmTc3 (rep4 z16) == rep4 hGcmTc3
#guard aes256Encrypt4Bytes z32 (rep4 z16) == rep4 hGcmTc15
#guard aes256Encrypt4Bytes kGcmTc16 (rep4 z16) == rep4 hGcmTc16

-- NIST SP 800-38D GHASH vectors (0-block, TC1, TC2, TC3, TC4, TC15, TC16)
#guard ghashBytes hGcmTc1 [] == z16
#guard ghashBytes hGcmTc1 z16 == z16
#guard ghashBytes hGcmTc1 ghInTc2 == ghTagTc2
#guard ghashBytes hGcmTc3 ghInTc3 == ghTagTc3
#guard ghashBytes hGcmTc3 ghInTc4 == ghTagTc4
#guard ghashBytes hGcmTc15 ghInTc15 == ghTagTc15
#guard ghashBytes hGcmTc16 ghInTc16 == ghTagTc16

-- `PrintC` translation unit & header sanity guards
#guard (ppTModule aesBitslicedMod).isOk && (ppTHeader aesBitslicedMod).isOk
#guard (ppTModulePrefixed "ub_" "ub_" aesBitslicedMod).isOk
#guard (ppTModulePrefixed "c3_" "c3_" aesBitslicedMod).isOk

/-! ## 4. Verified Fuel-Free `FastInterp` (`Fuse` + `Pack64`) KAT Parity -/

private def runAesFiEntry (V : Verified [i64, i64, i64, i64, i64]) (pp : PackedProg)
    (scrBytes outBytes : Nat) (hVPre : V.Pre = AesFiPre scrBytes)
    (in0 in1 : List UInt8) : Lean.MetaM (UInt64 × List UInt8) := do
  let mem0 : ByteArray := ByteArray.mk (List.replicate scrBytes 0 ++ in0 ++ in1).toArray
  let args := canonAes5Args scrBytes in0.length in1.length
  if h0 : in0.length ≤ maxNativeArenaBytes then
    if h1 : in1.length ≤ maxNativeArenaBytes then
      if hFit : mem0.size < USize.size then
        have hPre : V.Pre args mem0.data.toList := by
          rw [hVPre]
          exact aesFiPre_mk scrBytes in0 in1 h0 h1
        return runVerifiedPackedWith V pp args mem0 hPre hFit fun rc mem' =>
          (rc, (mem'.extract 0 outBytes).data.toList)
      else
        throwError "FastInterp mem0 exceeds USize.size"
    else
      throwError "in1 exceeds maxNativeArenaBytes"
  else
    throwError "in0 exceeds maxNativeArenaBytes"

private def assertFiEq (label : String) (got : UInt64 × List UInt8)
    (expRc : UInt64) (expOut : Option (List UInt8)) : Lean.MetaM Unit := do
  unless got.1 == expRc do
    throwError "FastInterp '{label}': got rc={got.1}, expected rc={expRc}"
  if let some want := expOut then
    unless got.2 == want do
      throwError "FastInterp '{label}': output bytes mismatch"

run_meta do
  match hC : FastInterp.compile aesBitslicedMod with
  | .error e => throwError "FastInterp.compile aesBitslicedMod failed: {repr e}"
  | .ok _ =>
    let V128 := aes128Verified hC
    let V256 := aes256Verified hC
    let Vgh  := ghashVerified hC
    let pp128 := V128.pack64
    let pp256 := V256.pack64
    let ppGh  := Vgh.pack64
    unless checkPacked V128.P pp128 && checkPacked V256.P pp256 && checkPacked Vgh.P ppGh do
      throwError "checkPacked failed on aesBitslicedMod"
    -- AES-128 official NIST KATs
    assertFiEq "FIPS-197 App.B" (← runAesFiEntry V128 pp128 768 64 rfl k128AppB (rep4 ptAppB))
      1 (some (rep4 ctAppB))
    assertFiEq "FIPS-197 App.C.1" (← runAesFiEntry V128 pp128 768 64 rfl k128AppC1 (rep4 ptAppC))
      1 (some (rep4 ct128AppC))
    assertFiEq "SP800-38A F.1.1" (← runAesFiEntry V128 pp128 768 64 rfl k128AppB pt38a4)
      1 (some ct128Sp38a4)
    assertFiEq "SP800-38D H_TC1" (← runAesFiEntry V128 pp128 768 64 rfl z16 (rep4 z16))
      1 (some (rep4 hGcmTc1))
    assertFiEq "SP800-38D H_TC3" (← runAesFiEntry V128 pp128 768 64 rfl kGcmTc3 (rep4 z16))
      1 (some (rep4 hGcmTc3))
    -- AES-256 official NIST KATs
    assertFiEq "FIPS-197 App.C.3" (← runAesFiEntry V256 pp256 1024 64 rfl k256AppC3 (rep4 ptAppC))
      1 (some (rep4 ct256AppC))
    assertFiEq "SP800-38A F.1.5" (← runAesFiEntry V256 pp256 1024 64 rfl k256Sp38a pt38a4)
      1 (some ct256Sp38a4)
    assertFiEq "SP800-38D H_TC15" (← runAesFiEntry V256 pp256 1024 64 rfl z32 (rep4 z16))
      1 (some (rep4 hGcmTc15))
    assertFiEq "SP800-38D H_TC16" (← runAesFiEntry V256 pp256 1024 64 rfl kGcmTc16 (rep4 z16))
      1 (some (rep4 hGcmTc16))
    -- SP 800-38D GHASH official NIST KATs
    assertFiEq "GHASH empty" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc1 []) 1 (some z16)
    assertFiEq "GHASH TC1" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc1 z16) 1 (some z16)
    assertFiEq "GHASH TC2" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc1 ghInTc2) 1 (some ghTagTc2)
    assertFiEq "GHASH TC3" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc3 ghInTc3) 1 (some ghTagTc3)
    assertFiEq "GHASH TC4" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc3 ghInTc4) 1 (some ghTagTc4)
    assertFiEq "GHASH TC15" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc15 ghInTc15)
      1 (some ghTagTc15)
    assertFiEq "GHASH TC16" (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc16 ghInTc16)
      1 (some ghTagTc16)
    -- Invalid-length rejection checks (rc = 0)
    assertFiEq "AES128 bad key15"
      (← runAesFiEntry V128 pp128 768 64 rfl (List.replicate 15 0) (rep4 z16)) 0 none
    assertFiEq "AES128 bad pt48"
      (← runAesFiEntry V128 pp128 768 64 rfl z16 (List.replicate 48 0)) 0 none
    assertFiEq "AES256 bad key16"
      (← runAesFiEntry V256 pp256 1024 64 rfl z16 (rep4 z16)) 0 none
    assertFiEq "GHASH bad H15"
      (← runAesFiEntry Vgh ppGh 16 16 rfl (List.replicate 15 0) z16) 0 none
    assertFiEq "GHASH bad len17"
      (← runAesFiEntry Vgh ppGh 16 16 rfl hGcmTc1 (List.replicate 17 0)) 0 none

/-! ## 5. Native x86-64 + `PrintC` UBSan + `clang -O3` Parity & Pinned Cycles/Byte Benchmark -/

private def aesHarnessHdrC : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <sched.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "uint64_t aes128_bs4_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t aes256_bs4_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t ghash_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "void aes128_expand_key(uint64_t,uint64_t);\n" ++
  "void aes256_expand_key(uint64_t,uint64_t);\n" ++
  "void aes128_encrypt_4blocks(uint64_t,uint64_t,uint64_t);\n" ++
  "void aes256_encrypt_4blocks(uint64_t,uint64_t,uint64_t);\n" ++
  "void ghash_blocks(uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t ub_aes128_bs4_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t ub_aes256_bs4_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t ub_ghash_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t c3_aes128_bs4_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t c3_aes256_bs4_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "uint64_t c3_ghash_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "void c3_aes128_expand_key(uint64_t,uint64_t);\n" ++
  "void c3_aes256_expand_key(uint64_t,uint64_t);\n" ++
  "void c3_aes128_encrypt_4blocks(uint64_t,uint64_t,uint64_t);\n" ++
  "void c3_aes256_encrypt_4blocks(uint64_t,uint64_t,uint64_t);\n" ++
  "void c3_ghash_blocks(uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "static int hex_val(char c) {\n" ++
  "  if (c >= '0' && c <= '9') return c - '0';\n" ++
  "  if (c >= 'a' && c <= 'f') return c - 'a' + 10;\n" ++
  "  if (c >= 'A' && c <= 'F') return c - 'A' + 10;\n" ++
  "  return 0;\n" ++
  "}\n" ++
  "static size_t unhex(const char *s, uint8_t *out) {\n" ++
  "  size_t n = strlen(s) / 2;\n" ++
  "  for (size_t i = 0; i < n; i++)\n" ++
  "    out[i] = (uint8_t)((hex_val(s[2*i]) << 4) | hex_val(s[2*i+1]));\n" ++
  "  return n;\n" ++
  "}\n" ++
  "static void rep4(const uint8_t *b16, uint8_t *out64) {\n" ++
  "  for (int i = 0; i < 4; i++) memcpy(out64 + 16*i, b16, 16);\n" ++
  "}\n" ++
  "static inline uint64_t rdtsc_begin(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"lfence\\n\\trdtsc\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "}\n" ++
  "static inline uint64_t rdtsc_end(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"rdtscp\\n\\tlfence\"\n" ++
  "    : \"=a\"(lo), \"=d\"(hi) :: \"rcx\", \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "}\n" ++
  "static int cmp_u64(const void *a, const void *b) {\n" ++
  "  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;\n" ++
  "  return (x > y) - (x < y);\n" ++
  "}\n"

private def aesHarnessKatsC : String :=
  "static int chk_aes128(const uint8_t *k, const uint8_t *pt, const uint8_t *exp) {\n" ++
  "  uint8_t s1[768]={0}, s2[768]={0}, s3[768]={0};\n" ++
  "  uint64_t r1 = aes128_bs4_entry((uint64_t)s1,(uint64_t)k,16,(uint64_t)pt,64);\n" ++
  "  uint64_t r2 = ub_aes128_bs4_entry((uint64_t)s2,(uint64_t)k,16,(uint64_t)pt,64);\n" ++
  "  uint64_t r3 = c3_aes128_bs4_entry((uint64_t)s3,(uint64_t)k,16,(uint64_t)pt,64);\n" ++
  "  if (r1 != 1 || r2 != 1 || r3 != 1) return 0;\n" ++
  "  if (memcmp(s1, s2, 64) != 0 || memcmp(s1, s3, 64) != 0) return 0;\n" ++
  "  if (exp && memcmp(s1, exp, 64) != 0) return 0;\n" ++
  "  return 1;\n" ++
  "}\n" ++
  "static int chk_aes256(const uint8_t *k, const uint8_t *pt, const uint8_t *exp) {\n" ++
  "  uint8_t s1[1024]={0}, s2[1024]={0}, s3[1024]={0};\n" ++
  "  uint64_t r1 = aes256_bs4_entry((uint64_t)s1,(uint64_t)k,32,(uint64_t)pt,64);\n" ++
  "  uint64_t r2 = ub_aes256_bs4_entry((uint64_t)s2,(uint64_t)k,32,(uint64_t)pt,64);\n" ++
  "  uint64_t r3 = c3_aes256_bs4_entry((uint64_t)s3,(uint64_t)k,32,(uint64_t)pt,64);\n" ++
  "  if (r1 != 1 || r2 != 1 || r3 != 1) return 0;\n" ++
  "  if (memcmp(s1, s2, 64) != 0 || memcmp(s1, s3, 64) != 0) return 0;\n" ++
  "  if (exp && memcmp(s1, exp, 64) != 0) return 0;\n" ++
  "  return 1;\n" ++
  "}\n" ++
  "static int chk_ghash(const uint8_t *h, const uint8_t *d, size_t n, const uint8_t *exp) {\n" ++
  "  uint8_t s1[16]={0}, s2[16]={0}, s3[16]={0};\n" ++
  "  uint64_t r1 = ghash_entry((uint64_t)s1,(uint64_t)h,16,(uint64_t)d,(uint64_t)n);\n" ++
  "  uint64_t r2 = ub_ghash_entry((uint64_t)s2,(uint64_t)h,16,(uint64_t)d,(uint64_t)n);\n" ++
  "  uint64_t r3 = c3_ghash_entry((uint64_t)s3,(uint64_t)h,16,(uint64_t)d,(uint64_t)n);\n" ++
  "  if (r1 != 1 || r2 != 1 || r3 != 1) return 0;\n" ++
  "  if (memcmp(s1, s2, 16) != 0 || memcmp(s1, s3, 16) != 0) return 0;\n" ++
  "  if (exp && memcmp(s1, exp, 16) != 0) return 0;\n" ++
  "  return 1;\n" ++
  "}\n" ++
  "static int run_all_kats(void) {\n" ++
  "  uint8_t k[32], b16[16], c16[16], pt64[64], ct64[64], h[16], d[256], tag[16];\n" ++
  "  unhex(\"2b7e151628aed2a6abf7158809cf4f3c\", k);\n" ++
  "  unhex(\"3243f6a8885a308d313198a2e0370734\", b16); rep4(b16, pt64);\n" ++
  "  unhex(\"3925841d02dc09fbdc118597196a0b32\", c16); rep4(c16, ct64);\n" ++
  "  if (!chk_aes128(k, pt64, ct64)) return 1;\n" ++
  "  unhex(\"6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51\"\n" ++
  "        \"30c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710\", pt64);\n" ++
  "  unhex(\"3ad77bb40d7a3660a89ecaf32466ef97f5d3d58503b9699de785895a96fdbaaf\"\n" ++
  "        \"43b1cd7f598ece23881b00e3ed0306887b0c785e27e8ad3f8223207104725dd4\", ct64);\n" ++
  "  if (!chk_aes128(k, pt64, ct64)) return 2;\n" ++
  "  unhex(\"000102030405060708090a0b0c0d0e0f\", k);\n" ++
  "  unhex(\"00112233445566778899aabbccddeeff\", b16); rep4(b16, pt64);\n" ++
  "  unhex(\"69c4e0d86a7b0430d8cdb78070b4c55a\", c16); rep4(c16, ct64);\n" ++
  "  if (!chk_aes128(k, pt64, ct64)) return 3;\n" ++
  "  unhex(\"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f\", k);\n" ++
  "  unhex(\"8ea2b7ca516745bfeafc49904b496089\", c16); rep4(c16, ct64);\n" ++
  "  if (!chk_aes256(k, pt64, ct64)) return 4;\n" ++
  "  unhex(\"603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4\", k);\n" ++
  "  unhex(\"6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51\"\n" ++
  "        \"30c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710\", pt64);\n" ++
  "  unhex(\"f3eed1bdb5d2a03c064b5a7e3db181f8591ccb10d410ed26dc5ba74a31362870\"\n" ++
  "        \"b6ed21b99ca6f4f9f153e7b1beafed1d23304b7a39f9f3ff067d8d8f9e24ecc7\", ct64);\n" ++
  "  if (!chk_aes256(k, pt64, ct64)) return 5;\n" ++
  "  unhex(\"66e94bd4ef8a2c3b884cfa59ca342b2e\", h);\n" ++
  "  memset(d, 0, 16); memset(tag, 0, 16);\n" ++
  "  if (!chk_ghash(h, d, 0, tag) || !chk_ghash(h, d, 16, tag)) return 6;\n" ++
  "  size_t n2 = unhex(\n" ++
  "    \"0388dace60b6a392f328c2b971b2fe7800000000000000000000000000000080\", d);\n" ++
  "  unhex(\"f38cbb1ad69223dcc3457ae5b6b0f885\", tag);\n" ++
  "  if (!chk_ghash(h, d, n2, tag)) return 7;\n" ++
  "  unhex(\"b83b533708bf535d0aa6e52980d53b78\", h);\n" ++
  "  size_t n3 = unhex(\n" ++
  "    \"42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\"\n" ++
  "    \"21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985\"\n" ++
  "    \"00000000000000000000000000000200\", d);\n" ++
  "  unhex(\"7f1b32b81b820d02614f8895ac1d4eac\", tag);\n" ++
  "  if (!chk_ghash(h, d, n3, tag)) return 16;\n" ++
  "  size_t n4 = unhex(\n" ++
  "    \"feedfacedeadbeeffeedfacedeadbeefabaddad2000000000000000000000000\"\n" ++
  "    \"42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\"\n" ++
  "    \"21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e09100000000\"\n" ++
  "    \"00000000000000a000000000000001e0\", d);\n" ++
  "  unhex(\"698e57f70e6ecc7fd9463b7260a9ae5f\", tag);\n" ++
  "  if (!chk_ghash(h, d, n4, tag)) return 8;\n" ++
  "  unhex(\"dc95c078a2408989ad48a21492842087\", h);\n" ++
  "  size_t n15 = unhex(\n" ++
  "    \"cea7403d4d606b6e074ec5d3baf39d1800000000000000000000000000000080\", d);\n" ++
  "  unhex(\"83de425c5edc5d498f382c441041ca92\", tag);\n" ++
  "  if (!chk_ghash(h, d, n15, tag)) return 17;\n" ++
  "  unhex(\"acbef20579b4b8ebce889bac8732dad7\", h);\n" ++
  "  size_t n16 = unhex(\n" ++
  "    \"feedfacedeadbeeffeedfacedeadbeefabaddad2000000000000000000000000\"\n" ++
  "    \"522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa\"\n" ++
  "    \"8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f66200000000\"\n" ++
  "    \"00000000000000a000000000000001e0\", d);\n" ++
  "  unhex(\"8bd0c4d8aacd391e67cca447e8c38f65\", tag);\n" ++
  "  if (!chk_ghash(h, d, n16, tag)) return 9;\n" ++
  "  uint8_t scr[1024]={0};\n" ++
  "  if (aes128_bs4_entry((uint64_t)scr,(uint64_t)k,15,(uint64_t)pt64,64) != 0) return 10;\n" ++
  "  if (aes256_bs4_entry((uint64_t)scr,(uint64_t)k,16,(uint64_t)pt64,64) != 0) return 11;\n" ++
  "  if (ghash_entry((uint64_t)scr,(uint64_t)h,16,(uint64_t)d,17) != 0) return 12;\n" ++
  "  uint64_t rng = 0x9e3779b97f4a7c15ULL;\n" ++
  "  for (int it = 0; it < 256; it++) {\n" ++
  "    for (int j = 0; j < 256; j++) {\n" ++
  "      rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;\n" ++
  "      d[j] = (uint8_t)((rng * 0x2545F4914F6CDD1DULL) >> 56);\n" ++
  "    }\n" ++
  "    memcpy(k, d, 32); memcpy(pt64, d + 32, 64); memcpy(h, d + 96, 16);\n" ++
  "    if (!chk_aes128(k, pt64, NULL)) return 13;\n" ++
  "    if (!chk_aes256(k, pt64, NULL)) return 14;\n" ++
  "    if (!chk_ghash(h, d, (size_t)((it % 16) * 16), NULL)) return 15;\n" ++
  "  }\n" ++
  "  return 0;\n" ++
  "}\n"

private def aesHarnessBenchC : String :=
  "int main(void) {\n" ++
  "  cpu_set_t mask; CPU_ZERO(&mask); CPU_SET(0, &mask);\n" ++
  "  (void)sched_setaffinity(0, sizeof(mask), &mask);\n" ++
  "  int rc = run_all_kats();\n" ++
  "  if (rc != 0) { fprintf(stderr, \"KAT/fuzz failure rc=%d\\n\", rc); return rc; }\n" ++
  "  uint8_t k32[32]={0x2b,0x7e,0x15,0x16}, rk128[704]={0}, rk256[960]={0};\n" ++
  "  uint8_t rk128_c[704]={0}, rk256_c[960]={0};\n" ++
  "  uint8_t pt[64]={1,2,3,4}, out_q[64]={0}, out_c[64]={0};\n" ++
  "  uint8_t h16[16]={0x66,0xe9,0x4b,0xd4}, gdata[1024]={0x42}, gt_q[16]={0}, gt_c[16]={0};\n" ++
  "  aes128_expand_key((uint64_t)rk128, (uint64_t)k32);\n" ++
  "  c3_aes128_expand_key((uint64_t)rk128_c, (uint64_t)k32);\n" ++
  "  aes256_expand_key((uint64_t)rk256, (uint64_t)k32);\n" ++
  "  c3_aes256_expand_key((uint64_t)rk256_c, (uint64_t)k32);\n" ++
  "  const int N_AES = 4096, N_GH = 512, TRIALS = 9;\n" ++
  "  uint64_t t_q128[9], t_c128[9], t_q256[9], t_c256[9], t_qgh[9], t_cgh[9];\n" ++
  "  for (int w = 0; w < 256; w++) {\n" ++
  "    aes128_encrypt_4blocks((uint64_t)out_q, (uint64_t)rk128, (uint64_t)pt);\n" ++
  "    c3_aes128_encrypt_4blocks((uint64_t)out_c, (uint64_t)rk128_c, (uint64_t)pt);\n" ++
  "    ghash_blocks((uint64_t)gt_q, (uint64_t)h16, (uint64_t)gdata, 64);\n" ++
  "  }\n" ++
  "  for (int tr = 0; tr < TRIALS; tr++) {\n" ++
  "    uint64_t t0 = rdtsc_begin();\n" ++
  "    for (int i = 0; i < N_AES; i++) {\n" ++
  "      aes128_encrypt_4blocks((uint64_t)out_q, (uint64_t)rk128, (uint64_t)pt);\n" ++
  "      pt[0] ^= out_q[0];\n" ++
  "    }\n" ++
  "    t_q128[tr] = rdtsc_end() - t0;\n" ++
  "    t0 = rdtsc_begin();\n" ++
  "    for (int i = 0; i < N_AES; i++) {\n" ++
  "      c3_aes128_encrypt_4blocks((uint64_t)out_c, (uint64_t)rk128_c, (uint64_t)pt);\n" ++
  "      pt[0] ^= out_c[0];\n" ++
  "    }\n" ++
  "    t_c128[tr] = rdtsc_end() - t0;\n" ++
  "    t0 = rdtsc_begin();\n" ++
  "    for (int i = 0; i < N_AES; i++) {\n" ++
  "      aes256_encrypt_4blocks((uint64_t)out_q, (uint64_t)rk256, (uint64_t)pt);\n" ++
  "      pt[0] ^= out_q[0];\n" ++
  "    }\n" ++
  "    t_q256[tr] = rdtsc_end() - t0;\n" ++
  "    t0 = rdtsc_begin();\n" ++
  "    for (int i = 0; i < N_AES; i++) {\n" ++
  "      c3_aes256_encrypt_4blocks((uint64_t)out_c, (uint64_t)rk256_c, (uint64_t)pt);\n" ++
  "      pt[0] ^= out_c[0];\n" ++
  "    }\n" ++
  "    t_c256[tr] = rdtsc_end() - t0;\n" ++
  "    t0 = rdtsc_begin();\n" ++
  "    for (int i = 0; i < N_GH; i++) {\n" ++
  "      ghash_blocks((uint64_t)gt_q, (uint64_t)h16, (uint64_t)gdata, 64);\n" ++
  "      gdata[0] ^= gt_q[0];\n" ++
  "    }\n" ++
  "    t_qgh[tr] = rdtsc_end() - t0;\n" ++
  "    t0 = rdtsc_begin();\n" ++
  "    for (int i = 0; i < N_GH; i++) {\n" ++
  "      c3_ghash_blocks((uint64_t)gt_c, (uint64_t)h16, (uint64_t)gdata, 64);\n" ++
  "      gdata[0] ^= gt_c[0];\n" ++
  "    }\n" ++
  "    t_cgh[tr] = rdtsc_end() - t0;\n" ++
  "  }\n" ++
  "  qsort(t_q128, TRIALS, 8, cmp_u64); qsort(t_c128, TRIALS, 8, cmp_u64);\n" ++
  "  qsort(t_q256, TRIALS, 8, cmp_u64); qsort(t_c256, TRIALS, 8, cmp_u64);\n" ++
  "  qsort(t_qgh, TRIALS, 8, cmp_u64);  qsort(t_cgh, TRIALS, 8, cmp_u64);\n" ++
  "  double b_aes = (double)(N_AES * 64), b_gh = (double)(N_GH * 1024);\n" ++
  "  printf(\"BENCH AES128-BS4(64B) LeanQbe=%.2f cpb clang-O3=%.2f cpb (%.2fx) | \"\n" ++
  "         \"AES256-BS4(64B) LeanQbe=%.2f cpb clang-O3=%.2f cpb (%.2fx) | \"\n" ++
  "         \"GHASH-CT(1KB) LeanQbe=%.2f cpb clang-O3=%.2f cpb (%.2fx)\\n\",\n" ++
  "         t_q128[4]/b_aes, t_c128[4]/b_aes, (double)t_q128[4]/(double)t_c128[4],\n" ++
  "         t_q256[4]/b_aes, t_c256[4]/b_aes, (double)t_q256[4]/(double)t_c256[4],\n" ++
  "         t_qgh[4]/b_gh,   t_cgh[4]/b_gh,   (double)t_qgh[4]/(double)t_cgh[4]);\n" ++
  "  return (gt_q[0] == 0xff && out_q[0] == 0xff && out_c[0] == 0xfe) ? 99 : 0;\n" ++
  "}\n"

private def runCmdChecked (label cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed ({out.exitCode}): {out.stderr}"
  return out.stdout

#eval show IO Unit from do
  let ubSrc ← match ppTModulePrefixed "ub_" "ub_" aesBitslicedMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModulePrefixed ub_ failed: {e}"
  let c3Src ← match ppTModulePrefixed "c3_" "c3_" aesBitslicedMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModulePrefixed c3_ failed: {e}"
  let flatFns := aesFlatSeg.flatFns
  let hints := flatFns.map fun f =>
    spillHintsFn x64Target.toIsa (midStageFlat x64LegalTarget (earlyOptFlat f)).toFn
  let x64Code ← match compileModuleFlat x64Target.toIsa x64LegalTarget
      x64Target.frame.raBytes [] [] 0 flatFns hints with
    | .ok (p, _) => pure p
    | .error e => throw <| IO.userError s!"compileModuleFlat x64 failed: {e}"
  let asmSrc := ".text\n" ++
    String.join (flatFns.map fun f => s!".globl {f.name}\n") ++
    Kraken.X64.toATT x64Code ++ "\n"
  let appClang := (← IO.appDir) / "clang"
  let clangCmd := if (← appClang.pathExists) then appClang.toString else "clang"
  let gccInc := (← runCmdChecked "cc include" "cc" #["--print-file-name=include"])
    |>.trimAscii.toString
  IO.FS.withTempDir fun dir => do
    let asmPath := dir / "leanqbe_aes.s"
    let ubPath  := dir / "ubsan_aes.c"
    let c3Path  := dir / "o3_aes.c"
    let drvPath := dir / "driver.c"
    let ubObj   := dir / "ubsan_aes.o"
    let c3Obj   := dir / "o3_aes.o"
    let binPath := dir / "aes_kat_bench"
    IO.FS.writeFile asmPath asmSrc
    IO.FS.writeFile ubPath ubSrc
    IO.FS.writeFile c3Path c3Src
    IO.FS.writeFile drvPath (aesHarnessHdrC ++ aesHarnessKatsC ++ aesHarnessBenchC)
    discard <| runCmdChecked "clang UBSan compile" "timeout"
      #["30", clangCmd, "-isystem", gccInc, "-std=c99", "-O1",
        "-fsanitize=undefined", "-fsanitize-trap=undefined",
        "-ILeanQbe/T/Runtime", "-c", ubPath.toString, "-o", ubObj.toString]
    discard <| runCmdChecked "clang -O3 compile" "timeout"
      #["30", clangCmd, "-isystem", gccInc, "-std=c99", "-O3",
        "-ILeanQbe/T/Runtime", "-c", c3Path.toString, "-o", c3Obj.toString]
    discard <| runCmdChecked "cc link+UBSan" "timeout"
      #["30", "cc", "-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all",
        "-o", binPath.toString, drvPath.toString, asmPath.toString,
        ubObj.toString, c3Obj.toString]
    let benchOut ← runCmdChecked "native x86-64 KAT+UBSan+bench" "timeout"
      #["30", binPath.toString]
    IO.println benchOut.trimAscii.toString

end

end LeanQbeTest.T.AesBitslicedTest
