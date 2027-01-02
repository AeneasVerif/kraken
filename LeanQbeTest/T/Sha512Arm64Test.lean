/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.Sha512.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.Sha512.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization & `ctOpCleanProg` for `Sha512` (`Sha512Arm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 4-shard `arm64_chain_image` certificate and `sha512Arm64Real : Realization byteSem sha512Unit`
   exporting `sha512Exports` (`"sha512_hash"`, `"hmac_sha512"`, `"hmac_sha512_verify"`,
   `"hkdf_extract_sha512"`, `"hkdf_extract_sha512_bssl"`, `"hkdf_expand_sha512"`).
2. Machine-level `abiClean` and `ctOpCleanProg sha512Arm64Cert.code = true` verified in kernel.
3. Closed AArch64 `byteSem` soundness, totality (`exists_returns`), consistency, tamper-reject,
   and BoringSSL HKDF-SHA512 extract-expand (including short `prk_len = 16 < 64`!).
4. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Sha512Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "Sha512Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `sha512Unit` 4-Shard AAPCS64 Realization & Machine-Level `ctOpCleanProg` -/

open scoped LeanQbe.T in
linked_seg_cert! sha512Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean sha512Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def shaCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha512Arm64Cert.aux.c0_ext, sha512Arm64Cert.aux.c0_fns,
      sha512Arm64Cert.aux.c0_hints, 4096, sha512Arm64Cert.aux.c0_compiled⟩
  , ⟨sha512Arm64Cert.aux.c1_ext, sha512Arm64Cert.aux.c1_fns,
      sha512Arm64Cert.aux.c1_hints, 4096, sha512Arm64Cert.aux.c1_compiled⟩
  , ⟨sha512Arm64Cert.aux.c2_ext, sha512Arm64Cert.aux.c2_fns,
      sha512Arm64Cert.aux.c2_hints, 4096, sha512Arm64Cert.aux.c2_compiled⟩
  , ⟨sha512Arm64Cert.aux.c3_ext, sha512Arm64Cert.aux.c3_fns,
      sha512Arm64Cert.aux.c3_hints, 4096, sha512Arm64Cert.aux.c3_compiled⟩
  , ⟨sha512Arm64Cert.aux.c4_ext, sha512Arm64Cert.aux.c4_fns,
      sha512Arm64Cert.aux.c4_hints, 4096, sha512Arm64Cert.aux.c4_compiled⟩
  , ⟨sha512Arm64Cert.aux.c5_ext, sha512Arm64Cert.aux.c5_fns,
      sha512Arm64Cert.aux.c5_hints, 4096, sha512Arm64Cert.aux.c5_compiled⟩ ]

private noncomputable def shaCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha512Arm64Cert.aux.c6_ext, sha512Arm64Cert.aux.c6_fns,
      sha512Arm64Cert.aux.c6_hints, 4096, sha512Arm64Cert.aux.c6_compiled⟩
  , ⟨sha512Arm64Cert.aux.c7_ext, sha512Arm64Cert.aux.c7_fns,
      sha512Arm64Cert.aux.c7_hints, 4096, sha512Arm64Cert.aux.c7_compiled⟩
  , ⟨sha512Arm64Cert.aux.c8_ext, sha512Arm64Cert.aux.c8_fns,
      sha512Arm64Cert.aux.c8_hints, 4096, sha512Arm64Cert.aux.c8_compiled⟩
  , ⟨sha512Arm64Cert.aux.c9_ext, sha512Arm64Cert.aux.c9_fns,
      sha512Arm64Cert.aux.c9_hints, 4096, sha512Arm64Cert.aux.c9_compiled⟩
  , ⟨sha512Arm64Cert.aux.c10_ext, sha512Arm64Cert.aux.c10_fns,
      sha512Arm64Cert.aux.c10_hints, 4096, sha512Arm64Cert.aux.c10_compiled⟩
  , ⟨sha512Arm64Cert.aux.c11_ext, sha512Arm64Cert.aux.c11_fns,
      sha512Arm64Cert.aux.c11_hints, 4096, sha512Arm64Cert.aux.c11_compiled⟩ ]

private noncomputable def shaCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha512Arm64Cert.aux.c12_ext, sha512Arm64Cert.aux.c12_fns,
      sha512Arm64Cert.aux.c12_hints, 4096, sha512Arm64Cert.aux.c12_compiled⟩
  , ⟨sha512Arm64Cert.aux.c13_ext, sha512Arm64Cert.aux.c13_fns,
      sha512Arm64Cert.aux.c13_hints, 4096, sha512Arm64Cert.aux.c13_compiled⟩
  , ⟨sha512Arm64Cert.aux.c14_ext, sha512Arm64Cert.aux.c14_fns,
      sha512Arm64Cert.aux.c14_hints, 4096, sha512Arm64Cert.aux.c14_compiled⟩
  , ⟨sha512Arm64Cert.aux.c15_ext, sha512Arm64Cert.aux.c15_fns,
      sha512Arm64Cert.aux.c15_hints, 4096, sha512Arm64Cert.aux.c15_compiled⟩
  , ⟨sha512Arm64Cert.aux.c16_ext, sha512Arm64Cert.aux.c16_fns,
      sha512Arm64Cert.aux.c16_hints, 4096, sha512Arm64Cert.aux.c16_compiled⟩
  , ⟨sha512Arm64Cert.aux.c17_ext, sha512Arm64Cert.aux.c17_fns,
      sha512Arm64Cert.aux.c17_hints, 4096, sha512Arm64Cert.aux.c17_compiled⟩ ]

private noncomputable def shaCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha512Arm64Cert.aux.c18_ext, sha512Arm64Cert.aux.c18_fns,
      sha512Arm64Cert.aux.c18_hints, 4096, sha512Arm64Cert.aux.c18_compiled⟩
  , ⟨sha512Arm64Cert.aux.c19_ext, sha512Arm64Cert.aux.c19_fns,
      sha512Arm64Cert.aux.c19_hints, 4096, sha512Arm64Cert.aux.c19_compiled⟩
  , ⟨sha512Arm64Cert.aux.c20_ext, sha512Arm64Cert.aux.c20_fns,
      sha512Arm64Cert.aux.c20_hints, 4096, sha512Arm64Cert.aux.c20_compiled⟩
  , ⟨sha512Arm64Cert.aux.c21_ext, sha512Arm64Cert.aux.c21_fns,
      sha512Arm64Cert.aux.c21_hints, 4096, sha512Arm64Cert.aux.c21_compiled⟩
  , ⟨sha512Arm64Cert.aux.c22_ext, sha512Arm64Cert.aux.c22_fns,
      sha512Arm64Cert.aux.c22_hints, 4096, sha512Arm64Cert.aux.c22_compiled⟩ ]

private noncomputable def shaDs0 : Kraken.AArch64.Program := chunksCode shaCs0
private noncomputable def shaDs1 : Kraken.AArch64.Program := chunksCode shaCs1
private noncomputable def shaDs2 : Kraken.AArch64.Program := chunksCode shaCs2
private noncomputable def shaDs3 : Kraken.AArch64.Program := chunksCode shaCs3

private theorem sha512Arm64Chunks_eq :
    sha512Arm64Cert.chunks = shaCs0 ++ (shaCs1 ++ (shaCs2 ++ shaCs3)) := rfl

private theorem sha512Arm64Code_eq_flatten :
    sha512Arm64Cert.code = [shaDs0, shaDs1, shaDs2, shaDs3].flatten := by
  change chunksCode sha512Arm64Cert.chunks = shaDs0 ++ (shaDs1 ++ (shaDs2 ++ (shaDs3 ++ [])))
  rw [sha512Arm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [shaDs0, shaDs1, shaDs2, shaDs3, List.append_nil]

private theorem sha512Arm64Code_unique : ∀ (i j : Nat) (l : String),
    sha512Arm64Cert.code[i]? = some (.label l) →
    sha512Arm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts sha512Arm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    sha512Arm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard shaSk0 := shaDs0
arm64_meta_shard shaSk1 := shaDs1
arm64_meta_shard shaSk2 := shaDs2
arm64_meta_shard shaSk3 := shaDs3

arm64_img_meta sha512Arm64Meta := [shaSk0, shaSk1, shaSk2, shaSk3]
  exports [
    "sha512_hash", "hmac_sha512", "hmac_sha512_verify",
    "hkdf_extract_sha512", "hkdf_extract_sha512_bssl", "hkdf_expand_sha512"
  ]
  allowDup

arm64_encode_shard shaEnc0 := shaDs0 from sha512Arm64Meta at 0
arm64_encode_shard shaEnc1 := shaDs1 from sha512Arm64Meta at 1
arm64_encode_shard shaEnc2 := shaDs2 from sha512Arm64Meta at 2
arm64_encode_shard shaEnc3 := shaDs3 from sha512Arm64Meta at 3

arm64_img_lit sha512Arm64Img := sha512Arm64Meta
  with [shaEnc0, shaEnc1, shaEnc2, shaEnc3]
  exports [
    "sha512_hash", "hmac_sha512", "hmac_sha512_verify",
    "hkdf_extract_sha512", "hkdf_extract_sha512_bssl", "hkdf_expand_sha512"
  ]

arm64_walk_shard shaWk0 := shaDs0 on sha512Arm64Img using sha512Arm64Meta at 0
arm64_walk_shard shaWk1 := shaDs1 on sha512Arm64Img using sha512Arm64Meta at 1
arm64_walk_shard shaWk2 := shaDs2 on sha512Arm64Img using sha512Arm64Meta at 2
arm64_walk_shard shaWk3 := shaDs3 on sha512Arm64Img using sha512Arm64Meta at 3

arm64_chain_image sha512Arm64Img := sha512Arm64Cert.code
  from [shaDs0, shaDs1, shaDs2, shaDs3]
  with [shaWk0, shaWk1, shaWk2, shaWk3]
  unique sha512Arm64Code_unique
  proof sha512Arm64Code_eq_flatten

private theorem ctOpCleanProg_append (a b : Kraken.AArch64.Program)
    (ha : ctOpCleanProg a = true) (hb : ctOpCleanProg b = true) :
    ctOpCleanProg (a ++ b) = true := by
  unfold ctOpCleanProg at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private theorem shaDs0_ct : ctOpCleanProg shaDs0 = true := by t_kernel_rfl
private theorem shaDs1_ct : ctOpCleanProg shaDs1 = true := by t_kernel_rfl
private theorem shaDs2_ct : ctOpCleanProg shaDs2 = true := by t_kernel_rfl
private theorem shaDs3_ct : ctOpCleanProg shaDs3 = true := by t_kernel_rfl

theorem sha512Arm64_ctOpClean : ctOpCleanProg sha512Arm64Cert.code = true := by
  rw [sha512Arm64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact ctOpCleanProg_append _ _ shaDs0_ct
    (ctOpCleanProg_append _ _ shaDs1_ct (ctOpCleanProg_append _ _ shaDs2_ct shaDs3_ct))

theorem sha512Arm64_abiClean : abiClean sha512Arm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ sha512Arm64_ctOpClean

private theorem sha512Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + sha512Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf sha512Arm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def sha512Arm64RealRaw : Realization byteSem sha512Unit :=
  realizeLinked sha512Unit sha512Arm64Cert (by decide)
    sha512Arm64Img.image sha512Exports
    (ImageOk.of_checkValidNat (checkImageCore_validNat sha512Arm64Img.core))
    (imageHostOf sha512Arm64Img.core) sha512Arm64Img.hosts
    sha512Arm64_abiClean sha512Arm64_noLitAddr

private theorem sha512Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ sha512Exports →
      QbeCallSpec sha512Unit fn abi dom post →
      sha512Arm64Img.image.Spec byteSem dom fn abi post :=
  sha512Arm64RealRaw.lift

/-- Closed host-free AArch64 realization of `sha512Unit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def sha512Arm64Real : Realization byteSem sha512Unit :=
  Realization.mk sha512Arm64Img.image sha512Exports sha512Arm64Real_lift

/-! ## 2. Closed AArch64 `byteSem` Soundness, Totality, Consistency, Tamper-Reject, & HKDF -/

theorem sha512Hash_arm64_sound {ins : NativeInputs} (hdom : sha512HashDom ins = true)
    {obs : NativeObs} (hrun : sha512Arm64Real.image.Returns byteSem "sha512_hash"
      sha512HashAbi ins obs) : sha512HashPost ins obs :=
  sha512Hash_realized_sound sha512Arm64Real (by decide) hdom hrun

theorem hmacSha512_arm64_sound {ins : NativeInputs} (hdom : hmacSha512Dom ins = true)
    {obs : NativeObs} (hrun : sha512Arm64Real.image.Returns byteSem "hmac_sha512"
      hmacSha512Abi ins obs) : hmacSha512Post ins obs :=
  hmacSha512_realized_sound sha512Arm64Real (by decide) hdom hrun

theorem hmacSha512Verify_arm64_sound {ins : NativeInputs} (hdom : hmacSha512VerifyDom ins = true)
    {obs : NativeObs} (hrun : sha512Arm64Real.image.Returns byteSem "hmac_sha512_verify"
      hmacSha512VerifyAbi ins obs) : hmacSha512VerifyPost ins obs :=
  hmacSha512Verify_realized_sound sha512Arm64Real (by decide) hdom hrun

theorem hmacSha512Verify_arm64_tamper_reject {tag key msg : List UInt8}
    (ht : tag.length = 64) (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30)
    (hne : tag ≠ hmacSha512 key msg) {obs : NativeObs}
    (hrun : sha512Arm64Real.image.Returns byteSem "hmac_sha512_verify"
      hmacSha512VerifyAbi #[tag, key, msg] obs) : obs.rc = 0#64 := by
  have hp := hmacSha512Verify_arm64_sound (hmacSha512VerifyDom_of_bytes tag key msg ht hk hm) hrun
  simpa [hne] using hp.2 (by simp)

theorem hkdfExtractSha512Bssl_arm64_sound {ins : NativeInputs} (hdom : hmacSha512Dom ins = true)
    {obs : NativeObs} (hrun : sha512Arm64Real.image.Returns byteSem "hkdf_extract_sha512_bssl"
      hmacSha512Abi ins obs) : hkdfExtractSha512BsslPost ins obs :=
  hkdfExtractSha512Bssl_realized_sound sha512Arm64Real (by decide) hdom hrun

theorem hkdfExpandSha512_arm64_sound (okmLen : Nat) {ins : NativeInputs}
    (hdom : hkdfExpandSha512Dom okmLen ins = true) {obs : NativeObs}
    (hrun : sha512Arm64Real.image.Returns byteSem "hkdf_expand_sha512"
      (hkdfExpandSha512Abi okmLen) ins obs) : hkdfExpandSha512Post okmLen ins obs :=
  hkdfExpandSha512_realized_sound sha512Arm64Real okmLen (by decide) hdom hrun

theorem sha512Hash_arm64_exists_returns {msg : List UInt8} (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, sha512Arm64Real.image.Returns byteSem "sha512_hash" sha512HashAbi #[msg] obs ∧
      sha512HashProc.Returns #[msg] obs ∧ sha512HashPost #[msg] obs :=
  sha512Hash_exists_returns sha512Arm64Real (by decide) hm

theorem hmacSha512Verify_arm64_exists_returns {tag key msg : List UInt8}
    (ht : tag.length = 64) (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, sha512Arm64Real.image.Returns byteSem "hmac_sha512_verify" hmacSha512VerifyAbi
        #[tag, key, msg] obs ∧
      hmacSha512VerifyProc.Returns #[tag, key, msg] obs ∧
      hmacSha512VerifyPost #[tag, key, msg] obs :=
  hmacSha512Verify_exists_returns sha512Arm64Real (by decide) ht hk hm

theorem hkdfExpandSha512_arm64_short_prk_exists_returns :
    ∃ obs, sha512Arm64Real.image.Returns byteSem "hkdf_expand_sha512"
        (hkdfExpandSha512Abi 80) #[hkdfShortPrk16, hkdfShortPrkInfo] obs ∧
      (hkdfExpandSha512Proc 80).Returns #[hkdfShortPrk16, hkdfShortPrkInfo] obs ∧
      hkdfExpandSha512Post 80 #[hkdfShortPrk16, hkdfShortPrkInfo] obs :=
  hkdfExpandSha512_exists_returns sha512Arm64Real 80 (by decide) (by decide) (by decide) (by decide)

theorem sha512Hash_arm64_consistent (bs : List UInt8) (h : bs.length ≤ 2 ^ 30) :
    ¬ QbeCallSpec sha512Unit "sha512_hash" sha512HashAbi sha512HashDom (fun _ _ => False) :=
  sha512Arm64Real.consistent (P := sha512HashProc) (ins := #[bs]) (by decide)
    (sha512HashDom_of_bytes bs h)

theorem hkdf512_arm64_extract_expand {secret salt info : List UInt8} {okmLen : Nat}
    {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha512Dom #[secret, salt] = true)
    (hrunExt : sha512Arm64Real.image.Returns byteSem "hkdf_extract_sha512_bssl"
      hmacSha512Abi #[secret, salt] obsExt)
    (hdomExp : hkdfExpandSha512Dom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : sha512Arm64Real.image.Returns byteSem "hkdf_expand_sha512"
      (hkdfExpandSha512Abi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha512Bssl secret salt ∧
    obsExp.outs[0]! = hkdfSha512 salt secret info okmLen :=
  realization_hkdf_extract_expand512 sha512Arm64Real sha512Arm64Real
    (by decide) (by decide) hdomExt hrunExt hdomExp hrunExp

/-! ## 3. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

private noncomputable def sha512Arm64_std3_bundle :=
  PProd.mk sha512Arm64_abiClean <| PProd.mk sha512Arm64_ctOpClean <| PProd.mk sha512Arm64Real <|
  PProd.mk (@sha512Hash_arm64_sound) <| PProd.mk (@hmacSha512_arm64_sound) <|
  PProd.mk (@hmacSha512Verify_arm64_sound) <| PProd.mk (@hmacSha512Verify_arm64_tamper_reject) <|
  PProd.mk (@hkdfExtractSha512Bssl_arm64_sound) <| PProd.mk (@hkdfExpandSha512_arm64_sound) <|
  PProd.mk (@sha512Hash_arm64_exists_returns) <|
  PProd.mk (@hmacSha512Verify_arm64_exists_returns) <|
  PProd.mk hkdfExpandSha512_arm64_short_prk_exists_returns <|
  PProd.mk (@sha512Hash_arm64_consistent) (@hkdf512_arm64_extract_expand)

#assert_std3 sha512Arm64_std3_bundle

end LeanQbeTest.T.Sha512Arm64Test
