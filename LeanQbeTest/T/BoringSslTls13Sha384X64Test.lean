/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.Sha384.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.Sha384.Cert

/-!
# SysV x86-64 `byteSem` Realization: FIPS 180-4 SHA-384 / HMAC-SHA384 / HKDF-SHA384

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 4-shard `x64_chain_image` + `sha384X64Real : Realization byteSem sha384Unit` exporting
  `["sha384_hash", "hmac_sha384", "hkdf_extract_sha384", "hkdf_expand_sha384"]`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Sha384X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.Sha384.Spec
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslTls13Sha384X64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 4-Shard `x64_chain_image` & `sha384X64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! sha384X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean sha384Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def s384Cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨sha384X64Cert.aux.c0_ext, sha384X64Cert.aux.c0_fns,
      sha384X64Cert.aux.c0_hints, 4096, sha384X64Cert.aux.c0_compiled⟩
  , ⟨sha384X64Cert.aux.c1_ext, sha384X64Cert.aux.c1_fns,
      sha384X64Cert.aux.c1_hints, 4096, sha384X64Cert.aux.c1_compiled⟩
  , ⟨sha384X64Cert.aux.c2_ext, sha384X64Cert.aux.c2_fns,
      sha384X64Cert.aux.c2_hints, 4096, sha384X64Cert.aux.c2_compiled⟩
  , ⟨sha384X64Cert.aux.c3_ext, sha384X64Cert.aux.c3_fns,
      sha384X64Cert.aux.c3_hints, 4096, sha384X64Cert.aux.c3_compiled⟩
  , ⟨sha384X64Cert.aux.c4_ext, sha384X64Cert.aux.c4_fns,
      sha384X64Cert.aux.c4_hints, 4096, sha384X64Cert.aux.c4_compiled⟩ ]

private noncomputable def s384Cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨sha384X64Cert.aux.c5_ext, sha384X64Cert.aux.c5_fns,
      sha384X64Cert.aux.c5_hints, 4096, sha384X64Cert.aux.c5_compiled⟩
  , ⟨sha384X64Cert.aux.c6_ext, sha384X64Cert.aux.c6_fns,
      sha384X64Cert.aux.c6_hints, 4096, sha384X64Cert.aux.c6_compiled⟩
  , ⟨sha384X64Cert.aux.c7_ext, sha384X64Cert.aux.c7_fns,
      sha384X64Cert.aux.c7_hints, 4096, sha384X64Cert.aux.c7_compiled⟩
  , ⟨sha384X64Cert.aux.c8_ext, sha384X64Cert.aux.c8_fns,
      sha384X64Cert.aux.c8_hints, 4096, sha384X64Cert.aux.c8_compiled⟩
  , ⟨sha384X64Cert.aux.c9_ext, sha384X64Cert.aux.c9_fns,
      sha384X64Cert.aux.c9_hints, 4096, sha384X64Cert.aux.c9_compiled⟩ ]

private noncomputable def s384Cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨sha384X64Cert.aux.c10_ext, sha384X64Cert.aux.c10_fns,
      sha384X64Cert.aux.c10_hints, 4096, sha384X64Cert.aux.c10_compiled⟩
  , ⟨sha384X64Cert.aux.c11_ext, sha384X64Cert.aux.c11_fns,
      sha384X64Cert.aux.c11_hints, 4096, sha384X64Cert.aux.c11_compiled⟩
  , ⟨sha384X64Cert.aux.c12_ext, sha384X64Cert.aux.c12_fns,
      sha384X64Cert.aux.c12_hints, 4096, sha384X64Cert.aux.c12_compiled⟩
  , ⟨sha384X64Cert.aux.c13_ext, sha384X64Cert.aux.c13_fns,
      sha384X64Cert.aux.c13_hints, 4096, sha384X64Cert.aux.c13_compiled⟩
  , ⟨sha384X64Cert.aux.c14_ext, sha384X64Cert.aux.c14_fns,
      sha384X64Cert.aux.c14_hints, 4096, sha384X64Cert.aux.c14_compiled⟩ ]

private noncomputable def s384Cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨sha384X64Cert.aux.c15_ext, sha384X64Cert.aux.c15_fns,
      sha384X64Cert.aux.c15_hints, 4096, sha384X64Cert.aux.c15_compiled⟩
  , ⟨sha384X64Cert.aux.c16_ext, sha384X64Cert.aux.c16_fns,
      sha384X64Cert.aux.c16_hints, 4096, sha384X64Cert.aux.c16_compiled⟩
  , ⟨sha384X64Cert.aux.c17_ext, sha384X64Cert.aux.c17_fns,
      sha384X64Cert.aux.c17_hints, 4096, sha384X64Cert.aux.c17_compiled⟩
  , ⟨sha384X64Cert.aux.c18_ext, sha384X64Cert.aux.c18_fns,
      sha384X64Cert.aux.c18_hints, 4096, sha384X64Cert.aux.c18_compiled⟩
  , ⟨sha384X64Cert.aux.c19_ext, sha384X64Cert.aux.c19_fns,
      sha384X64Cert.aux.c19_hints, 4096, sha384X64Cert.aux.c19_compiled⟩
  , ⟨sha384X64Cert.aux.c20_ext, sha384X64Cert.aux.c20_fns,
      sha384X64Cert.aux.c20_hints, 4096, sha384X64Cert.aux.c20_compiled⟩ ]

private noncomputable def s384Ds0 : _root_.Program := chunksCode s384Cs0
private noncomputable def s384Ds1 : _root_.Program := chunksCode s384Cs1
private noncomputable def s384Ds2 : _root_.Program := chunksCode s384Cs2
private noncomputable def s384Ds3 : _root_.Program := chunksCode s384Cs3

private theorem sha384X64Chunks_eq :
    sha384X64Cert.chunks = s384Cs0 ++ (s384Cs1 ++ (s384Cs2 ++ s384Cs3)) := rfl

private theorem sha384X64Code_eq_flatten :
    sha384X64Cert.code = [s384Ds0, s384Ds1, s384Ds2, s384Ds3].flatten := by
  change chunksCode sha384X64Cert.chunks = s384Ds0 ++ (s384Ds1 ++ (s384Ds2 ++ (s384Ds3 ++ [])))
  rw [sha384X64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [s384Ds0, s384Ds1, s384Ds2, s384Ds3, List.append_nil]

x64_sketch_shard s384Sk0 := s384Ds0
x64_sketch_shard s384Sk1 := s384Ds1
x64_sketch_shard s384Sk2 := s384Ds2
x64_sketch_shard s384Sk3 := s384Ds3

x64_img_meta sha384X64Meta := [s384Sk0, s384Sk1, s384Sk2, s384Sk3]
  exports ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
    "hkdf_extract_sha384", "hkdf_expand_sha384"]
  (sortSlices := 4)

x64_encode_shard s384Enc0 := s384Ds0 from sha384X64Meta at 0
x64_encode_shard s384Enc1 := s384Ds1 from sha384X64Meta at 1
x64_encode_shard s384Enc2 := s384Ds2 from sha384X64Meta at 2
x64_encode_shard s384Enc3 := s384Ds3 from sha384X64Meta at 3

x64_img_lit sha384X64Img := sha384X64Meta
  with [s384Enc0.rawNat, s384Enc1.rawNat, s384Enc2.rawNat, s384Enc3.rawNat]
  exports ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
    "hkdf_extract_sha384", "hkdf_expand_sha384"]

x64_check_shard s384Chk0 := s384Ds0 with s384Enc0 on sha384X64Img using sha384X64Meta at 0
x64_check_shard s384Chk1 := s384Ds1 with s384Enc1 on sha384X64Img using sha384X64Meta at 1
x64_check_shard s384Chk2 := s384Ds2 with s384Enc2 on sha384X64Img using sha384X64Meta at 2
x64_check_shard s384Chk3 := s384Ds3 with s384Enc3 on sha384X64Img using sha384X64Meta at 3

x64_chain_image sha384X64Img := sha384X64Cert.code
  from [s384Ds0, s384Ds1, s384Ds2, s384Ds3]
  with [s384Chk0, s384Chk1, s384Chk2, s384Chk3]
  using sha384X64Meta
  proof sha384X64Code_eq_flatten

private theorem ctOpCleanProg_append (a b : _root_.Program)
    (ha : ctOpCleanProg a = true) (hb : ctOpCleanProg b = true) :
    ctOpCleanProg (a ++ b) = true := by
  unfold ctOpCleanProg at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private theorem noBareRelLabelProg_append (a b : _root_.Program)
    (ha : noBareRelLabelProg a = true) (hb : noBareRelLabelProg b = true) :
    noBareRelLabelProg (a ++ b) = true := by
  unfold noBareRelLabelProg at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private theorem s384Ds0_ct : ctOpCleanProg s384Ds0 = true := by t_kernel_rfl
private theorem s384Ds1_ct : ctOpCleanProg s384Ds1 = true := by t_kernel_rfl
private theorem s384Ds2_ct : ctOpCleanProg s384Ds2 = true := by t_kernel_rfl
private theorem s384Ds3_ct : ctOpCleanProg s384Ds3 = true := by t_kernel_rfl

theorem sha384X64_ctOpClean : ctOpCleanProg sha384X64Cert.code = true := by
  rw [sha384X64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact ctOpCleanProg_append _ _ s384Ds0_ct
    (ctOpCleanProg_append _ _ s384Ds1_ct (ctOpCleanProg_append _ _ s384Ds2_ct s384Ds3_ct))

theorem sha384X64_abiClean : abiClean sha384X64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ sha384X64_ctOpClean

private theorem s384Ds0_nbr : noBareRelLabelProg s384Ds0 = true := by t_kernel_rfl
private theorem s384Ds1_nbr : noBareRelLabelProg s384Ds1 = true := by t_kernel_rfl
private theorem s384Ds2_nbr : noBareRelLabelProg s384Ds2 = true := by t_kernel_rfl
private theorem s384Ds3_nbr : noBareRelLabelProg s384Ds3 = true := by t_kernel_rfl

theorem sha384X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + sha384X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (sha384X64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg sha384X64Cert.code = true
  rw [sha384X64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact noBareRelLabelProg_append _ _ s384Ds0_nbr
    (noBareRelLabelProg_append _ _ s384Ds1_nbr
      (noBareRelLabelProg_append _ _ s384Ds2_nbr s384Ds3_nbr))

noncomputable def sha384X64Real : Realization byteSem sha384Unit :=
  realizeLinked sha384Unit sha384X64Cert (by decide) sha384X64Img
    ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
      "hkdf_extract_sha384", "hkdf_expand_sha384"]
    (ImageOk.of_checkValidNat sha384X64Img.valid) sha384X64Img.hostOf sha384X64Img.loaded
    sha384X64_abiClean sha384X64_noBareRelLabel

theorem sha384Hash_x64_sound {ins : NativeInputs} (hdom : sha384HashDom ins = true)
    {obs : NativeObs}
    (hrun : sha384X64Real.image.Returns byteSem "sha384_hash" sha384HashAbi ins obs) :
    sha384HashPost ins obs :=
  sha384Hash_realized_sound sha384X64Real (by decide) hdom hrun

theorem hmacSha384_x64_sound {ins : NativeInputs} (hdom : hmacSha384Dom ins = true)
    {obs : NativeObs}
    (hrun : sha384X64Real.image.Returns byteSem "hmac_sha384" hmacSha384Abi ins obs) :
    hmacSha384Post ins obs :=
  hmacSha384_realized_sound sha384X64Real (by decide) hdom hrun

theorem hmacSha384Verify_x64_sound {ins : NativeInputs} (hdom : hmacSha384VerifyDom ins = true)
    {obs : NativeObs}
    (hrun : sha384X64Real.image.Returns byteSem "hmac_sha384_verify" hmacSha384VerifyAbi ins obs) :
    hmacSha384VerifyPost ins obs :=
  hmacSha384Verify_realized_sound sha384X64Real (by decide) hdom hrun

theorem hmacSha384Verify_x64_tamper_reject {badTag key msg : List UInt8} {obs : NativeObs}
    (hne : badTag ≠ hmacSha384 key msg)
    (hdom : hmacSha384VerifyDom #[badTag, key, msg] = true)
    (hrun : sha384X64Real.image.Returns byteSem "hmac_sha384_verify" hmacSha384VerifyAbi
      #[badTag, key, msg] obs) :
    obs.rc = 0#64 :=
  realization_hmac384_verify_tamper_reject sha384X64Real (by decide) hne hdom hrun

theorem hkdfExtractSha384_x64_sound {ins : NativeInputs} (hdom : hmacSha384Dom ins = true)
    {obs : NativeObs}
    (hrun : sha384X64Real.image.Returns byteSem "hkdf_extract_sha384" hmacSha384Abi ins obs) :
    hkdfExtractSha384Post ins obs :=
  hkdfExtractSha384_realized_sound sha384X64Real (by decide) hdom hrun

theorem hkdfExpandSha384_x64_sound (okmLen : Nat) {ins : NativeInputs}
    (hdom : hkdfExpandSha384Dom okmLen ins = true) {obs : NativeObs}
    (hrun : sha384X64Real.image.Returns byteSem "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) ins obs) :
    hkdfExpandSha384Post okmLen ins obs :=
  hkdfExpandSha384_realized_sound sha384X64Real okmLen (by decide) hdom hrun

theorem sha384Hash_x64_exists_returns (msg : List UInt8) (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, sha384X64Real.image.Returns byteSem "sha384_hash" sha384HashAbi #[msg] obs ∧
      sha384HashProc.Returns #[msg] obs ∧ sha384HashPost #[msg] obs :=
  sha384Hash_exists_returns sha384X64Real (by decide) hm

theorem hmacSha384_x64_exists_returns (key msg : List UInt8)
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, sha384X64Real.image.Returns byteSem "hmac_sha384" hmacSha384Abi #[key, msg] obs ∧
      hmacSha384Proc.Returns #[key, msg] obs ∧ hmacSha384Post #[key, msg] obs :=
  hmacSha384_exists_returns sha384X64Real (by decide) hk hm

theorem hkdfExtractSha384_x64_exists_returns (salt ikm : List UInt8)
    (hs : salt.length ≤ 2 ^ 30) (hi : ikm.length ≤ 2 ^ 30) :
    ∃ obs,
      sha384X64Real.image.Returns byteSem "hkdf_extract_sha384" hmacSha384Abi #[salt, ikm] obs ∧
      hkdfExtractSha384Proc.Returns #[salt, ikm] obs ∧ hkdfExtractSha384Post #[salt, ikm] obs :=
  hkdfExtractSha384_exists_returns sha384X64Real (by decide) hs hi

theorem sha384Hash_x64_consistent (msg : List UInt8) (hm : msg.length ≤ 2 ^ 30) :
    ¬ QbeCallSpec sha384Unit "sha384_hash" sha384HashAbi sha384HashDom (fun _ _ => False) :=
  sha384X64Real.consistent (P := sha384HashProc) (ins := #[msg]) (by decide)
    (sha384HashDom_of_bytes msg hm)

theorem sha384_x64_hkdf_extract_expand {salt ikm info : List UInt8} {okmLen : Nat}
    {obsExt obsExp : NativeObs} (hdomExt : hmacSha384Dom #[salt, ikm] = true)
    (hrunExt : sha384X64Real.image.Returns byteSem "hkdf_extract_sha384" hmacSha384Abi
      #[salt, ikm] obsExt)
    (hdomExp : hkdfExpandSha384Dom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : sha384X64Real.image.Returns byteSem "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha384 salt ikm ∧
    obsExp.outs[0]! = hkdfSha384 salt ikm info okmLen :=
  realization_hkdf_extract_expand384 sha384X64Real sha384X64Real
    (by decide) (by decide) hdomExt hrunExt hdomExp hrunExp

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

private noncomputable def sha384X64_std3_bundle :=
  PProd.mk sha384X64Cert <| PProd.mk sha384X64Img.valid <| PProd.mk sha384X64Img.chain <|
  PProd.mk sha384X64Img.loaded <| PProd.mk sha384X64_abiClean <| PProd.mk sha384X64_ctOpClean <|
  PProd.mk sha384X64_noBareRelLabel <| PProd.mk sha384X64Real <|
  PProd.mk (@sha384Hash_x64_sound) <| PProd.mk (@hmacSha384_x64_sound) <|
  PProd.mk (@hmacSha384Verify_x64_sound) <| PProd.mk (@hmacSha384Verify_x64_tamper_reject) <|
  PProd.mk (@hkdfExtractSha384_x64_sound) <| PProd.mk (@hkdfExpandSha384_x64_sound) <|
  PProd.mk (@sha384Hash_x64_exists_returns) <| PProd.mk (@hmacSha384_x64_exists_returns) <|
  PProd.mk (@hkdfExtractSha384_x64_exists_returns) <| PProd.mk (@sha384Hash_x64_consistent)
    (@sha384_x64_hkdf_extract_expand)

#assert_std3 sha384X64_std3_bundle

end LeanQbeTest.T.BoringSslTls13Sha384X64Test
