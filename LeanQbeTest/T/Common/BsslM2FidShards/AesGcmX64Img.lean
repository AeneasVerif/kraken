/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.Cert
public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Native.CtCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3
import LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S0
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert

/-!
# Sharded SysV x86-64 `x64_chain_image` Bundle for `aesGcmUnit` (`AesGcmX64Img`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidShards.AesGcmX64Img

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "AesGcmX64Img leaked Arm64 imports: {armMods.toList}"

private theorem ctOpCleanProg_append (a b : List X64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def gcmGroups :
    List (CheckedSegGroup x64Target x64LegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3.grp
  , LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S0.grp ]

private theorem aesGcmX64_chain :
    CheckedSegGroup.chainedFrom [] gcmGroups := by
  repeat constructor

private theorem aesGcmX64_meta :
    checkLinkMeta x64Layout (SegChunks.allChunks (gcmGroups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem aesGcmX64_fns_eq :
    aesGcmUnit.mod.fns = SegChunks.allFns (gcmGroups.map (·.seg)) := by
  have h20 : aesGcmUnit.mod.fns = aesGcmBsslMod.fns.take 20 := rfl
  rw [h20, ← aesGcmBsslFlatMod_fns_eq]
  rfl

public noncomputable def aesGcmX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean aesGcmUnit.mod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups gcmGroups aesGcmX64_fns_eq aesGcmX64_chain aesGcmX64_meta

private noncomputable def gcmCs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0.grp.seg.chunks

private noncomputable def gcmCs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1.grp.seg.chunks

private noncomputable def gcmCs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2.grp.seg.chunks

private noncomputable def gcmCs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3.grp.seg.chunks

private noncomputable def gcmCs4 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S0.grp.seg.chunks.take 6

private noncomputable def gcmCs5 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S0.grp.seg.chunks.drop 6

private noncomputable def gcmDs0 : Kraken.X64.Program := chunksCode gcmCs0
private noncomputable def gcmDs1 : Kraken.X64.Program := chunksCode gcmCs1
private noncomputable def gcmDs2 : Kraken.X64.Program := chunksCode gcmCs2
private noncomputable def gcmDs3 : Kraken.X64.Program := chunksCode gcmCs3
private noncomputable def gcmDs4 : Kraken.X64.Program := chunksCode gcmCs4
private noncomputable def gcmDs5 : Kraken.X64.Program := chunksCode gcmCs5

private theorem aesGcmX64Chunks_eq :
    aesGcmX64Cert.chunks =
      gcmCs0 ++ (gcmCs1 ++ (gcmCs2 ++ (gcmCs3 ++ (gcmCs4 ++ gcmCs5)))) := by
  change SegChunks.allChunks (gcmGroups.map (·.seg)) = _
  dsimp only [gcmGroups, List.map, SegChunks.allChunks, gcmCs0, gcmCs1, gcmCs2, gcmCs3,
    gcmCs4, gcmCs5]
  rw [List.append_nil, List.take_append_drop]

private theorem aesGcmX64Code_eq_flatten :
    aesGcmX64Cert.code = [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5].flatten := by
  change chunksCode aesGcmX64Cert.chunks =
    gcmDs0 ++ (gcmDs1 ++ (gcmDs2 ++ (gcmDs3 ++ (gcmDs4 ++ (gcmDs5 ++ [])))))
  rw [aesGcmX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5, List.append_nil]

public section

x64_sketch_shard gcmSk0 := gcmDs0
x64_sketch_shard gcmSk1 := gcmDs1
x64_sketch_shard gcmSk2 := gcmDs2
x64_sketch_shard gcmSk3 := gcmDs3
x64_sketch_shard gcmSk4 := gcmDs4
x64_sketch_shard gcmSk5 := gcmDs5

x64_img_meta aesGcmX64Meta := [gcmSk0, gcmSk1, gcmSk2, gcmSk3, gcmSk4, gcmSk5]
  exports ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]
  (sortSlices := 6)

x64_encode_shard gcmEnc0 := gcmDs0 from aesGcmX64Meta at 0
x64_encode_shard gcmEnc1 := gcmDs1 from aesGcmX64Meta at 1
x64_encode_shard gcmEnc2 := gcmDs2 from aesGcmX64Meta at 2
x64_encode_shard gcmEnc3 := gcmDs3 from aesGcmX64Meta at 3
x64_encode_shard gcmEnc4 := gcmDs4 from aesGcmX64Meta at 4
x64_encode_shard gcmEnc5 := gcmDs5 from aesGcmX64Meta at 5

x64_img_lit aesGcmX64Img := aesGcmX64Meta
  with [gcmEnc0.rawNat, gcmEnc1.rawNat, gcmEnc2.rawNat,
    gcmEnc3.rawNat, gcmEnc4.rawNat, gcmEnc5.rawNat]
  exports ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]

x64_check_shard gcmChk0 := gcmDs0 with gcmEnc0 on aesGcmX64Img using aesGcmX64Meta at 0
x64_check_shard gcmChk1 := gcmDs1 with gcmEnc1 on aesGcmX64Img using aesGcmX64Meta at 1
x64_check_shard gcmChk2 := gcmDs2 with gcmEnc2 on aesGcmX64Img using aesGcmX64Meta at 2
x64_check_shard gcmChk3 := gcmDs3 with gcmEnc3 on aesGcmX64Img using aesGcmX64Meta at 3
x64_check_shard gcmChk4 := gcmDs4 with gcmEnc4 on aesGcmX64Img using aesGcmX64Meta at 4
x64_check_shard gcmChk5 := gcmDs5 with gcmEnc5 on aesGcmX64Img using aesGcmX64Meta at 5

x64_chain_image aesGcmX64Img := aesGcmX64Cert.code
  from [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5]
  with [gcmChk0, gcmChk1, gcmChk2, gcmChk3, gcmChk4, gcmChk5]
  using aesGcmX64Meta
  proof aesGcmX64Code_eq_flatten

theorem aesGcmX64_ctOpClean : ctOpCleanProg aesGcmX64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (gcmGroups.map (·.seg)))) = true
  dsimp only [gcmGroups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S0.ctOpClean⟩⟩⟩⟩

theorem aesGcmX64_abiClean : abiClean aesGcmX64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ aesGcmX64_ctOpClean

theorem aesGcmX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + aesGcmX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (aesGcmX64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg aesGcmX64Cert.code = true
  t_kernel_rfl

end

#assert_std3 aesGcmX64Cert
#assert_std3 aesGcmX64Img.valid
#assert_std3 aesGcmX64Img.chain
#assert_std3 aesGcmX64Img.loaded
#assert_std3 aesGcmX64_abiClean
#assert_std3 aesGcmX64_ctOpClean

end LeanQbeTest.T.Common.BsslM2FidShards.AesGcmX64Img
