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
import LeanQbe.T.Examples.Crypto.AesGcm.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3
import LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `AesGcm` (`BoringSslTls13AesGcmArm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 6-shard `arm64_chain_image` certificate and `aesGcmArm64Real : Realization byteSem aesGcmUnit`
   (`"aes128_gcm_seal"`, `"aes128_gcm_open"`, `"aes256_gcm_seal"`, `"aes256_gcm_open"`).
2. AArch64 `byteSem` soundness for AES-128-GCM and AES-256-GCM seal/open, AEAD roundtrip,
   and tag tamper rejection + zeroization.
3. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13AesGcmArm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslTls13AesGcmArm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `aesGcmUnit` 6-Shard AAPCS64 Realization, Soundness, Roundtrip, & Tamper Reject -/

private theorem ctOpCleanProg_append (a b : List Arm64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def gcmGroups :
    List (CheckedSegGroup armTarget armLegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0.grp ]

private theorem aesGcmArm64_chain :
    CheckedSegGroup.chainedFrom [] gcmGroups := by
  repeat constructor

private theorem aesGcmArm64_meta :
    checkLinkMeta armLayout (SegChunks.allChunks (gcmGroups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem aesGcmArm64_fns_eq :
    aesGcmUnit.mod.fns = SegChunks.allFns (gcmGroups.map (·.seg)) := by
  have h20 : aesGcmUnit.mod.fns = aesGcmBsslMod.fns.take 20 := rfl
  rw [h20, ← aesGcmBsslFlatMod_fns_eq]
  rfl

private noncomputable def aesGcmArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean aesGcmUnit.mod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups gcmGroups aesGcmArm64_fns_eq aesGcmArm64_chain aesGcmArm64_meta

private noncomputable def gcmCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.grp.seg.chunks

private noncomputable def gcmCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.grp.seg.chunks

private noncomputable def gcmCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.grp.seg.chunks

private noncomputable def gcmCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.grp.seg.chunks

private noncomputable def gcmCs4 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0.grp.seg.chunks.take 6

private noncomputable def gcmCs5 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0.grp.seg.chunks.drop 6

private noncomputable def gcmDs0 : Kraken.AArch64.Program := chunksCode gcmCs0
private noncomputable def gcmDs1 : Kraken.AArch64.Program := chunksCode gcmCs1
private noncomputable def gcmDs2 : Kraken.AArch64.Program := chunksCode gcmCs2
private noncomputable def gcmDs3 : Kraken.AArch64.Program := chunksCode gcmCs3
private noncomputable def gcmDs4 : Kraken.AArch64.Program := chunksCode gcmCs4
private noncomputable def gcmDs5 : Kraken.AArch64.Program := chunksCode gcmCs5

private theorem aesGcmArm64Chunks_eq :
    aesGcmArm64Cert.chunks =
      gcmCs0 ++ (gcmCs1 ++ (gcmCs2 ++ (gcmCs3 ++ (gcmCs4 ++ gcmCs5)))) := by
  change SegChunks.allChunks (gcmGroups.map (·.seg)) = _
  dsimp only [gcmGroups, List.map, SegChunks.allChunks, gcmCs0, gcmCs1, gcmCs2, gcmCs3,
    gcmCs4, gcmCs5]
  rw [List.append_nil, List.take_append_drop]

private theorem aesGcmArm64Code_eq_flatten :
    aesGcmArm64Cert.code = [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5].flatten := by
  change chunksCode aesGcmArm64Cert.chunks =
    gcmDs0 ++ (gcmDs1 ++ (gcmDs2 ++ (gcmDs3 ++ (gcmDs4 ++ (gcmDs5 ++ [])))))
  rw [aesGcmArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5, List.append_nil]

private theorem aesGcmArm64Code_unique : ∀ (i j : Nat) (l : String),
    aesGcmArm64Cert.code[i]? = some (.label l) →
    aesGcmArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts aesGcmArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    aesGcmArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard gcmSk0 := gcmDs0
arm64_meta_shard gcmSk1 := gcmDs1
arm64_meta_shard gcmSk2 := gcmDs2
arm64_meta_shard gcmSk3 := gcmDs3
arm64_meta_shard gcmSk4 := gcmDs4
arm64_meta_shard gcmSk5 := gcmDs5

arm64_img_meta aesGcmArm64Meta := [gcmSk0, gcmSk1, gcmSk2, gcmSk3, gcmSk4, gcmSk5]
  exports ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]
  allowDup

arm64_encode_shard gcmEnc0 := gcmDs0 from aesGcmArm64Meta at 0
arm64_encode_shard gcmEnc1 := gcmDs1 from aesGcmArm64Meta at 1
arm64_encode_shard gcmEnc2 := gcmDs2 from aesGcmArm64Meta at 2
arm64_encode_shard gcmEnc3 := gcmDs3 from aesGcmArm64Meta at 3
arm64_encode_shard gcmEnc4 := gcmDs4 from aesGcmArm64Meta at 4
arm64_encode_shard gcmEnc5 := gcmDs5 from aesGcmArm64Meta at 5

arm64_img_lit aesGcmArm64Img := aesGcmArm64Meta
  with [gcmEnc0, gcmEnc1, gcmEnc2, gcmEnc3, gcmEnc4, gcmEnc5]
  exports ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]

arm64_walk_shard gcmWk0 := gcmDs0 on aesGcmArm64Img using aesGcmArm64Meta at 0
arm64_walk_shard gcmWk1 := gcmDs1 on aesGcmArm64Img using aesGcmArm64Meta at 1
arm64_walk_shard gcmWk2 := gcmDs2 on aesGcmArm64Img using aesGcmArm64Meta at 2
arm64_walk_shard gcmWk3 := gcmDs3 on aesGcmArm64Img using aesGcmArm64Meta at 3
arm64_walk_shard gcmWk4 := gcmDs4 on aesGcmArm64Img using aesGcmArm64Meta at 4
arm64_walk_shard gcmWk5 := gcmDs5 on aesGcmArm64Img using aesGcmArm64Meta at 5

arm64_chain_image aesGcmArm64Img := aesGcmArm64Cert.code
  from [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5]
  with [gcmWk0, gcmWk1, gcmWk2, gcmWk3, gcmWk4, gcmWk5]
  unique aesGcmArm64Code_unique
  proof aesGcmArm64Code_eq_flatten

theorem aesGcmArm64_ctOpClean : ctOpCleanProg aesGcmArm64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (gcmGroups.map (·.seg)))) = true
  dsimp only [gcmGroups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0.ctOpClean⟩⟩⟩⟩

theorem aesGcmArm64_abiClean : abiClean aesGcmArm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ aesGcmArm64_ctOpClean

private theorem aesGcmArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + aesGcmArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf aesGcmArm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def aesGcmArm64RealRaw : Realization byteSem aesGcmUnit :=
  realizeLinked aesGcmUnit aesGcmArm64Cert (by decide)
    aesGcmArm64Img.image aesGcmExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat aesGcmArm64Img.core))
    (imageHostOf aesGcmArm64Img.core) aesGcmArm64Img.hosts
    aesGcmArm64_abiClean aesGcmArm64_noLitAddr

private theorem aesGcmArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ aesGcmExports →
      QbeCallSpec aesGcmUnit fn abi dom post →
      aesGcmArm64Img.image.Spec byteSem dom fn abi post :=
  aesGcmArm64RealRaw.lift

/-- Closed host-free AArch64 realization of `aesGcmUnit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def aesGcmArm64Real : Realization byteSem aesGcmUnit :=
  Realization.mk aesGcmArm64Img.image aesGcmExports aesGcmArm64Real_lift

theorem aes128GcmSeal_arm64_sound (ptLen : Nat) {ins : NativeInputs}
    (hdom : aes128GcmSealDom ptLen ins = true) {obs : NativeObs}
    (hrun : aesGcmArm64Real.image.Returns byteSem "aes128_gcm_seal"
      (aes128GcmSealAbi ptLen) ins obs) :
    aes128GcmSealPost ptLen ins obs :=
  CodeImage.post_of_returns
    (aes128GcmSeal_realized_sound aesGcmArm64Real (by decide) ptLen) hdom hrun

theorem aes128GcmOpen_arm64_sound (ctLen : Nat) {ins : NativeInputs}
    (hdom : aes128GcmOpenDom ctLen ins = true) {obs : NativeObs}
    (hrun : aesGcmArm64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) ins obs) :
    aes128GcmOpenPost ctLen ins obs :=
  CodeImage.post_of_returns
    (aes128GcmOpen_realized_sound aesGcmArm64Real (by decide) ctLen) hdom hrun

theorem aes256GcmSeal_arm64_sound (ptLen : Nat) {ins : NativeInputs}
    (hdom : aes256GcmSealDom ptLen ins = true) {obs : NativeObs}
    (hrun : aesGcmArm64Real.image.Returns byteSem "aes256_gcm_seal"
      (aes256GcmSealAbi ptLen) ins obs) :
    aes256GcmSealPost ptLen ins obs :=
  CodeImage.post_of_returns
    (aes256GcmSeal_realized_sound aesGcmArm64Real (by decide) ptLen) hdom hrun

theorem aes256GcmOpen_arm64_sound (ctLen : Nat) {ins : NativeInputs}
    (hdom : aes256GcmOpenDom ctLen ins = true) {obs : NativeObs}
    (hrun : aesGcmArm64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) ins obs) :
    aes256GcmOpenPost ctLen ins obs :=
  CodeImage.post_of_returns
    (aes256GcmOpen_realized_sound aesGcmArm64Real (by decide) ctLen) hdom hrun

theorem aes128Gcm_arm64_roundtrip
    {keyIv28 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes128GcmSealDom pt.length #[keyIv28, aad, pt] = true)
    (hrunSeal : aesGcmArm64Real.image.Returns byteSem "aes128_gcm_seal"
      (aes128GcmSealAbi pt.length) #[keyIv28, aad, pt] obsSeal)
    (hdomOpen : aes128GcmOpenDom pt.length #[keyIv28, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : aesGcmArm64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi pt.length) #[keyIv28, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aes128Gcm_roundtrip aesGcmArm64Real aesGcmArm64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem aes256Gcm_arm64_roundtrip
    {keyIv44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes256GcmSealDom pt.length #[keyIv44, aad, pt] = true)
    (hrunSeal : aesGcmArm64Real.image.Returns byteSem "aes256_gcm_seal"
      (aes256GcmSealAbi pt.length) #[keyIv44, aad, pt] obsSeal)
    (hdomOpen : aes256GcmOpenDom pt.length #[keyIv44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : aesGcmArm64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi pt.length) #[keyIv44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aes256Gcm_roundtrip aesGcmArm64Real aesGcmArm64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem aes128Gcm_arm64_tamper_reject
    {keyIv28 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aes128GcmOpenDom ctLen #[keyIv28, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey128 (AesBlock.ofBytes (keyIv28.take 16))) (keyIv28.drop 16)
        aad (ctTag.take ctLen))
    (hrunOpen : aesGcmArm64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) #[keyIv28, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aes128Gcm_tamper_reject aesGcmArm64Real (by decide) hdomOpen htamper hrunOpen

theorem aes256Gcm_arm64_tamper_reject
    {keyIv44 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aes256GcmOpenDom ctLen #[keyIv44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey256 ⟨AesBlock.ofBytes ((keyIv44.take 32).take 16),
        AesBlock.ofBytes ((keyIv44.take 32).drop 16)⟩) (keyIv44.drop 32) aad (ctTag.take ctLen))
    (hrunOpen : aesGcmArm64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) #[keyIv44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aes256Gcm_tamper_reject aesGcmArm64Real (by decide) hdomOpen htamper hrunOpen

/-! ## 2. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

#assert_std3 aesGcmArm64_abiClean
#assert_std3 aesGcmArm64_ctOpClean
#assert_std3 aesGcmArm64Real
#assert_std3 aes128GcmSeal_arm64_sound
#assert_std3 aes128GcmOpen_arm64_sound
#assert_std3 aes256GcmSeal_arm64_sound
#assert_std3 aes256GcmOpen_arm64_sound
#assert_std3 aes128Gcm_arm64_roundtrip
#assert_std3 aes256Gcm_arm64_roundtrip
#assert_std3 aes128Gcm_arm64_tamper_reject
#assert_std3 aes256Gcm_arm64_tamper_reject

end LeanQbeTest.T.BoringSslTls13AesGcmArm64Test
