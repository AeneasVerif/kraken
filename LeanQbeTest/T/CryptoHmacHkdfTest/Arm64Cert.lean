/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sharded Host-Free AArch64 `Realization byteSem` of `hmacHkdfUnit` (`Arm64Cert.lean`)

Compiles all 20 functions of `hmacHkdfUnit.mod` to AArch64 via 4-chunk `linked_seg_cert!`
(`chunkSize := 5`) and certifies the raw position-independent AArch64 machine image via 4-shard
`arm64_chain_image` under host-free `Arm64.Native.byteSem` (`abiClean = true`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CryptoHmacHkdfTest.Arm64Cert

open Kraken
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open scoped LeanQbe.T in
linked_seg_cert! hmacHkdfArm64Cert
  armTarget armLayout armLegalTarget armLabelClean hmacHkdfUnit.mod
  (hints := live) (chunkSize := 5)

private noncomputable def cs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨hmacHkdfArm64Cert.aux.c0_ext, hmacHkdfArm64Cert.aux.c0_fns,
      hmacHkdfArm64Cert.aux.c0_hints, 2048, hmacHkdfArm64Cert.aux.c0_compiled⟩ ]

private noncomputable def cs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨hmacHkdfArm64Cert.aux.c1_ext, hmacHkdfArm64Cert.aux.c1_fns,
      hmacHkdfArm64Cert.aux.c1_hints, 2048, hmacHkdfArm64Cert.aux.c1_compiled⟩ ]

private noncomputable def cs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨hmacHkdfArm64Cert.aux.c2_ext, hmacHkdfArm64Cert.aux.c2_fns,
      hmacHkdfArm64Cert.aux.c2_hints, 2048, hmacHkdfArm64Cert.aux.c2_compiled⟩ ]

private noncomputable def cs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨hmacHkdfArm64Cert.aux.c3_ext, hmacHkdfArm64Cert.aux.c3_fns,
      hmacHkdfArm64Cert.aux.c3_hints, 2048, hmacHkdfArm64Cert.aux.c3_compiled⟩ ]

private noncomputable def ds0 : _root_.Program := chunksCode cs0
private noncomputable def ds1 : _root_.Program := chunksCode cs1
private noncomputable def ds2 : _root_.Program := chunksCode cs2
private noncomputable def ds3 : _root_.Program := chunksCode cs3

private theorem hmacHkdfArm64Chunks_eq :
    hmacHkdfArm64Cert.chunks = cs0 ++ (cs1 ++ (cs2 ++ cs3)) := rfl

private theorem hmacHkdfArm64Code_eq_flatten :
    hmacHkdfArm64Cert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode hmacHkdfArm64Cert.chunks = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  rw [hmacHkdfArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ds0, ds1, ds2, ds3, List.append_nil]

private theorem hmacHkdfArm64Code_unique : ∀ (i j : Nat) (l : String),
    hmacHkdfArm64Cert.code[i]? = some (.label l) →
    hmacHkdfArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts hmacHkdfArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    hmacHkdfArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard sk0 := ds0
arm64_meta_shard sk1 := ds1
arm64_meta_shard sk2 := ds2
arm64_meta_shard sk3 := ds3

arm64_img_meta hmacHkdfArm64Meta := [sk0, sk1, sk2, sk3]
  exports ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
           "hkdf_extract_sha256", "hkdf_expand_sha256"]
  allowDup

arm64_encode_shard enc0 := ds0 from hmacHkdfArm64Meta at 0
arm64_encode_shard enc1 := ds1 from hmacHkdfArm64Meta at 1
arm64_encode_shard enc2 := ds2 from hmacHkdfArm64Meta at 2
arm64_encode_shard enc3 := ds3 from hmacHkdfArm64Meta at 3

arm64_img_lit hmacHkdfArm64Lit := hmacHkdfArm64Meta
  with [enc0, enc1, enc2, enc3]
  exports ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
           "hkdf_extract_sha256", "hkdf_expand_sha256"]

arm64_walk_shard wk0 := ds0 on hmacHkdfArm64Lit using hmacHkdfArm64Meta at 0
arm64_walk_shard wk1 := ds1 on hmacHkdfArm64Lit using hmacHkdfArm64Meta at 1
arm64_walk_shard wk2 := ds2 on hmacHkdfArm64Lit using hmacHkdfArm64Meta at 2
arm64_walk_shard wk3 := ds3 on hmacHkdfArm64Lit using hmacHkdfArm64Meta at 3

arm64_chain_image hmacHkdfArm64Lit := hmacHkdfArm64Cert.code
  from [ds0, ds1, ds2, ds3]
  with [wk0, wk1, wk2, wk3]
  unique hmacHkdfArm64Code_unique
  proof hmacHkdfArm64Code_eq_flatten

private theorem hmacHkdfArm64_abiClean : abiClean hmacHkdfArm64Cert.code = true := by
  t_kernel_rfl

public noncomputable def arm64ByteSem : NativeSem :=
  LeanQbe.T.Arm64.Native.byteSem

public def hmacHkdfArm64Image : CodeImage :=
  hmacHkdfArm64Lit.image

private noncomputable def hmacHkdfArm64RealRaw : Realization arm64ByteSem hmacHkdfUnit :=
  realizeLinked hmacHkdfUnit hmacHkdfArm64Cert (by decide)
    hmacHkdfArm64Lit.image hmacHkdfExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat hmacHkdfArm64Lit.core))
    (imageHostOf hmacHkdfArm64Lit.core) hmacHkdfArm64Lit.hosts
    hmacHkdfArm64_abiClean
    (fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl)

public theorem hmacHkdfArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ hmacHkdfExports →
      QbeCallSpec hmacHkdfUnit fn abi dom post →
      hmacHkdfArm64Image.Spec arm64ByteSem dom fn abi post :=
  hmacHkdfArm64RealRaw.lift

@[expose] public def hmacHkdfArm64Real : Realization arm64ByteSem hmacHkdfUnit :=
  Realization.mk hmacHkdfArm64Image hmacHkdfExports hmacHkdfArm64Real_lift

public theorem hmacHkdfArm64Real_image : hmacHkdfArm64Real.image = hmacHkdfArm64Image := by
  unfold hmacHkdfArm64Real; rfl

public theorem hmacHkdfArm64Real_arch : hmacHkdfArm64Real.image.arch = .aarch64 := by
  unfold hmacHkdfArm64Real hmacHkdfArm64Image; rfl

public theorem hmacHkdfArm64Real_exports : hmacHkdfArm64Real.exports = hmacHkdfExports := by
  unfold hmacHkdfArm64Real; rfl

#assert_std3 arm64ByteSem
#assert_std3 hmacHkdfArm64Real
#assert_std3 hmacHkdfArm64Real_lift
#assert_std3 hmacHkdfArm64Real_image
#assert_std3 hmacHkdfArm64Real_arch
#assert_std3 hmacHkdfArm64Real_exports

end LeanQbeTest.T.CryptoHmacHkdfTest.Arm64Cert
