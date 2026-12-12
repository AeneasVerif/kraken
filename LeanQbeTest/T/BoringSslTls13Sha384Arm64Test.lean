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
import LeanQbe.T.Examples.Crypto.Sha384.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.Sha384.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `Sha384` (`BoringSslTls13Sha384Arm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 4-shard `arm64_chain_image` certificate and `sha384Arm64Real : Realization byteSem sha384Unit`
   (`"sha384_hash"`, `"hmac_sha384"`, `"hkdf_extract_sha384"`, `"hkdf_expand_sha384"`).
2. AArch64 `byteSem` soundness, totality, and HKDF-SHA384 extract-then-expand composition.
3. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Sha384Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.Sha384.Spec

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslTls13Sha384Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `sha384Unit` 4-Shard AAPCS64 Realization, Soundness, & Totality -/

open scoped LeanQbe.T in
linked_seg_cert! sha384Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean sha384Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def shaCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha384Arm64Cert.aux.c0_ext, sha384Arm64Cert.aux.c0_fns,
      sha384Arm64Cert.aux.c0_hints, 4096, sha384Arm64Cert.aux.c0_compiled⟩
  , ⟨sha384Arm64Cert.aux.c1_ext, sha384Arm64Cert.aux.c1_fns,
      sha384Arm64Cert.aux.c1_hints, 4096, sha384Arm64Cert.aux.c1_compiled⟩
  , ⟨sha384Arm64Cert.aux.c2_ext, sha384Arm64Cert.aux.c2_fns,
      sha384Arm64Cert.aux.c2_hints, 4096, sha384Arm64Cert.aux.c2_compiled⟩
  , ⟨sha384Arm64Cert.aux.c3_ext, sha384Arm64Cert.aux.c3_fns,
      sha384Arm64Cert.aux.c3_hints, 4096, sha384Arm64Cert.aux.c3_compiled⟩
  , ⟨sha384Arm64Cert.aux.c4_ext, sha384Arm64Cert.aux.c4_fns,
      sha384Arm64Cert.aux.c4_hints, 4096, sha384Arm64Cert.aux.c4_compiled⟩ ]

private noncomputable def shaCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha384Arm64Cert.aux.c5_ext, sha384Arm64Cert.aux.c5_fns,
      sha384Arm64Cert.aux.c5_hints, 4096, sha384Arm64Cert.aux.c5_compiled⟩
  , ⟨sha384Arm64Cert.aux.c6_ext, sha384Arm64Cert.aux.c6_fns,
      sha384Arm64Cert.aux.c6_hints, 4096, sha384Arm64Cert.aux.c6_compiled⟩
  , ⟨sha384Arm64Cert.aux.c7_ext, sha384Arm64Cert.aux.c7_fns,
      sha384Arm64Cert.aux.c7_hints, 4096, sha384Arm64Cert.aux.c7_compiled⟩
  , ⟨sha384Arm64Cert.aux.c8_ext, sha384Arm64Cert.aux.c8_fns,
      sha384Arm64Cert.aux.c8_hints, 4096, sha384Arm64Cert.aux.c8_compiled⟩
  , ⟨sha384Arm64Cert.aux.c9_ext, sha384Arm64Cert.aux.c9_fns,
      sha384Arm64Cert.aux.c9_hints, 4096, sha384Arm64Cert.aux.c9_compiled⟩ ]

private noncomputable def shaCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha384Arm64Cert.aux.c10_ext, sha384Arm64Cert.aux.c10_fns,
      sha384Arm64Cert.aux.c10_hints, 4096, sha384Arm64Cert.aux.c10_compiled⟩
  , ⟨sha384Arm64Cert.aux.c11_ext, sha384Arm64Cert.aux.c11_fns,
      sha384Arm64Cert.aux.c11_hints, 4096, sha384Arm64Cert.aux.c11_compiled⟩
  , ⟨sha384Arm64Cert.aux.c12_ext, sha384Arm64Cert.aux.c12_fns,
      sha384Arm64Cert.aux.c12_hints, 4096, sha384Arm64Cert.aux.c12_compiled⟩
  , ⟨sha384Arm64Cert.aux.c13_ext, sha384Arm64Cert.aux.c13_fns,
      sha384Arm64Cert.aux.c13_hints, 4096, sha384Arm64Cert.aux.c13_compiled⟩
  , ⟨sha384Arm64Cert.aux.c14_ext, sha384Arm64Cert.aux.c14_fns,
      sha384Arm64Cert.aux.c14_hints, 4096, sha384Arm64Cert.aux.c14_compiled⟩ ]

private noncomputable def shaCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨sha384Arm64Cert.aux.c15_ext, sha384Arm64Cert.aux.c15_fns,
      sha384Arm64Cert.aux.c15_hints, 4096, sha384Arm64Cert.aux.c15_compiled⟩
  , ⟨sha384Arm64Cert.aux.c16_ext, sha384Arm64Cert.aux.c16_fns,
      sha384Arm64Cert.aux.c16_hints, 4096, sha384Arm64Cert.aux.c16_compiled⟩
  , ⟨sha384Arm64Cert.aux.c17_ext, sha384Arm64Cert.aux.c17_fns,
      sha384Arm64Cert.aux.c17_hints, 4096, sha384Arm64Cert.aux.c17_compiled⟩
  , ⟨sha384Arm64Cert.aux.c18_ext, sha384Arm64Cert.aux.c18_fns,
      sha384Arm64Cert.aux.c18_hints, 4096, sha384Arm64Cert.aux.c18_compiled⟩
  , ⟨sha384Arm64Cert.aux.c19_ext, sha384Arm64Cert.aux.c19_fns,
      sha384Arm64Cert.aux.c19_hints, 4096, sha384Arm64Cert.aux.c19_compiled⟩
  , ⟨sha384Arm64Cert.aux.c20_ext, sha384Arm64Cert.aux.c20_fns,
      sha384Arm64Cert.aux.c20_hints, 4096, sha384Arm64Cert.aux.c20_compiled⟩ ]

private noncomputable def shaDs0 : _root_.Program := chunksCode shaCs0
private noncomputable def shaDs1 : _root_.Program := chunksCode shaCs1
private noncomputable def shaDs2 : _root_.Program := chunksCode shaCs2
private noncomputable def shaDs3 : _root_.Program := chunksCode shaCs3

private theorem sha384Arm64Chunks_eq :
    sha384Arm64Cert.chunks = shaCs0 ++ (shaCs1 ++ (shaCs2 ++ shaCs3)) := rfl

private theorem sha384Arm64Code_eq_flatten :
    sha384Arm64Cert.code = [shaDs0, shaDs1, shaDs2, shaDs3].flatten := by
  change chunksCode sha384Arm64Cert.chunks = shaDs0 ++ (shaDs1 ++ (shaDs2 ++ (shaDs3 ++ [])))
  rw [sha384Arm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [shaDs0, shaDs1, shaDs2, shaDs3, List.append_nil]

private theorem sha384Arm64Code_unique : ∀ (i j : Nat) (l : String),
    sha384Arm64Cert.code[i]? = some (.label l) →
    sha384Arm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts sha384Arm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    sha384Arm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard shaSk0 := shaDs0
arm64_meta_shard shaSk1 := shaDs1
arm64_meta_shard shaSk2 := shaDs2
arm64_meta_shard shaSk3 := shaDs3

arm64_img_meta sha384Arm64Meta := [shaSk0, shaSk1, shaSk2, shaSk3]
  exports ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
    "hkdf_extract_sha384", "hkdf_expand_sha384"]
  allowDup

arm64_encode_shard shaEnc0 := shaDs0 from sha384Arm64Meta at 0
arm64_encode_shard shaEnc1 := shaDs1 from sha384Arm64Meta at 1
arm64_encode_shard shaEnc2 := shaDs2 from sha384Arm64Meta at 2
arm64_encode_shard shaEnc3 := shaDs3 from sha384Arm64Meta at 3

arm64_img_lit sha384Arm64Img := sha384Arm64Meta
  with [shaEnc0, shaEnc1, shaEnc2, shaEnc3]
  exports ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
    "hkdf_extract_sha384", "hkdf_expand_sha384"]

arm64_walk_shard shaWk0 := shaDs0 on sha384Arm64Img using sha384Arm64Meta at 0
arm64_walk_shard shaWk1 := shaDs1 on sha384Arm64Img using sha384Arm64Meta at 1
arm64_walk_shard shaWk2 := shaDs2 on sha384Arm64Img using sha384Arm64Meta at 2
arm64_walk_shard shaWk3 := shaDs3 on sha384Arm64Img using sha384Arm64Meta at 3

arm64_chain_image sha384Arm64Img := sha384Arm64Cert.code
  from [shaDs0, shaDs1, shaDs2, shaDs3]
  with [shaWk0, shaWk1, shaWk2, shaWk3]
  unique sha384Arm64Code_unique
  proof sha384Arm64Code_eq_flatten

private theorem ctOpCleanProg_append (a b : _root_.Program)
    (ha : ctOpCleanProg a = true) (hb : ctOpCleanProg b = true) :
    ctOpCleanProg (a ++ b) = true := by
  unfold ctOpCleanProg at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private theorem shaDs0_ct : ctOpCleanProg shaDs0 = true := by t_kernel_rfl
private theorem shaDs1_ct : ctOpCleanProg shaDs1 = true := by t_kernel_rfl
private theorem shaDs2_ct : ctOpCleanProg shaDs2 = true := by t_kernel_rfl
private theorem shaDs3_ct : ctOpCleanProg shaDs3 = true := by t_kernel_rfl

theorem sha384Arm64_ctOpClean : ctOpCleanProg sha384Arm64Cert.code = true := by
  rw [sha384Arm64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact ctOpCleanProg_append _ _ shaDs0_ct
    (ctOpCleanProg_append _ _ shaDs1_ct (ctOpCleanProg_append _ _ shaDs2_ct shaDs3_ct))

theorem sha384Arm64_abiClean : abiClean sha384Arm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ sha384Arm64_ctOpClean

private theorem sha384Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + sha384Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf sha384Arm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def sha384Arm64RealRaw : Realization byteSem sha384Unit :=
  realizeLinked sha384Unit sha384Arm64Cert (by decide)
    sha384Arm64Img.image sha384Exports
    (ImageOk.of_checkValidNat (checkImageCore_validNat sha384Arm64Img.core))
    (imageHostOf sha384Arm64Img.core) sha384Arm64Img.hosts
    sha384Arm64_abiClean sha384Arm64_noLitAddr

private theorem sha384Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ sha384Exports →
      QbeCallSpec sha384Unit fn abi dom post →
      sha384Arm64Img.image.Spec byteSem dom fn abi post :=
  sha384Arm64RealRaw.lift

/-- Closed host-free AArch64 realization of `sha384Unit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def sha384Arm64Real : Realization byteSem sha384Unit :=
  Realization.mk sha384Arm64Img.image sha384Exports sha384Arm64Real_lift

theorem sha384Hash_arm64_sound {ins : NativeInputs}
    (hdom : sha384HashDom ins = true) {obs : NativeObs}
    (hrun : sha384Arm64Real.image.Returns byteSem "sha384_hash" sha384HashAbi ins obs) :
    sha384HashPost ins obs :=
  sha384Hash_realized_sound sha384Arm64Real (by decide) hdom hrun

theorem hmacSha384_arm64_sound {ins : NativeInputs}
    (hdom : hmacSha384Dom ins = true) {obs : NativeObs}
    (hrun : sha384Arm64Real.image.Returns byteSem "hmac_sha384" hmacSha384Abi ins obs) :
    hmacSha384Post ins obs :=
  hmacSha384_realized_sound sha384Arm64Real (by decide) hdom hrun

theorem hmacSha384Verify_arm64_sound {ins : NativeInputs}
    (hdom : hmacSha384VerifyDom ins = true) {obs : NativeObs}
    (hrun : sha384Arm64Real.image.Returns byteSem "hmac_sha384_verify" hmacSha384VerifyAbi
      ins obs) :
    hmacSha384VerifyPost ins obs :=
  hmacSha384Verify_realized_sound sha384Arm64Real (by decide) hdom hrun

theorem hmacSha384Verify_arm64_tamper_reject {badTag key msg : List UInt8} {obs : NativeObs}
    (hne : badTag ≠ hmacSha384 key msg)
    (hdom : hmacSha384VerifyDom #[badTag, key, msg] = true)
    (hrun : sha384Arm64Real.image.Returns byteSem "hmac_sha384_verify" hmacSha384VerifyAbi
      #[badTag, key, msg] obs) :
    obs.rc = 0#64 :=
  realization_hmac384_verify_tamper_reject sha384Arm64Real (by decide) hne hdom hrun

theorem hkdfExtractSha384_arm64_sound {ins : NativeInputs}
    (hdom : hmacSha384Dom ins = true) {obs : NativeObs}
    (hrun : sha384Arm64Real.image.Returns byteSem "hkdf_extract_sha384"
      hmacSha384Abi ins obs) :
    hkdfExtractSha384Post ins obs :=
  hkdfExtractSha384_realized_sound sha384Arm64Real (by decide) hdom hrun

theorem hkdfExpandSha384_arm64_sound (okmLen : Nat) {ins : NativeInputs}
    (hdom : hkdfExpandSha384Dom okmLen ins = true) {obs : NativeObs}
    (hrun : sha384Arm64Real.image.Returns byteSem "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) ins obs) :
    hkdfExpandSha384Post okmLen ins obs :=
  hkdfExpandSha384_realized_sound sha384Arm64Real okmLen (by decide) hdom hrun

theorem sha384Hash_arm64_exists_returns {msg : List UInt8} (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, sha384Arm64Real.image.Returns byteSem "sha384_hash" sha384HashAbi #[msg] obs ∧
      sha384HashProc.Returns #[msg] obs ∧ sha384HashPost #[msg] obs :=
  sha384Hash_exists_returns sha384Arm64Real (by decide) hm

theorem hkdf384_arm64_extract_expand {salt ikm info : List UInt8} {okmLen : Nat}
    {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha384Dom #[salt, ikm] = true)
    (hrunExt : sha384Arm64Real.image.Returns byteSem "hkdf_extract_sha384"
      hmacSha384Abi #[salt, ikm] obsExt)
    (hdomExp : hkdfExpandSha384Dom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : sha384Arm64Real.image.Returns byteSem "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha384 salt ikm ∧
    obsExp.outs[0]! = hkdfSha384 salt ikm info okmLen :=
  realization_hkdf_extract_expand384 sha384Arm64Real sha384Arm64Real
    (by decide) (by decide) hdomExt hrunExt hdomExp hrunExp

/-! ## 2. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

private noncomputable def sha384Arm64_std3_bundle :=
  PProd.mk sha384Arm64_abiClean <| PProd.mk sha384Arm64_ctOpClean <| PProd.mk sha384Arm64Real <|
  PProd.mk (@sha384Hash_arm64_sound) <| PProd.mk (@hmacSha384_arm64_sound) <|
  PProd.mk (@hmacSha384Verify_arm64_sound) <| PProd.mk (@hmacSha384Verify_arm64_tamper_reject) <|
  PProd.mk (@hkdfExtractSha384_arm64_sound) <| PProd.mk (@hkdfExpandSha384_arm64_sound) <|
  PProd.mk (@sha384Hash_arm64_exists_returns) (@hkdf384_arm64_extract_expand)

#assert_std3 sha384Arm64_std3_bundle

end LeanQbeTest.T.BoringSslTls13Sha384Arm64Test
