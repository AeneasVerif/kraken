/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3
import LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0
import LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S1
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arm64 Machine-Level `ctOpCleanProg` Certificate (`BsslM2FidAesGcmArm64Ct`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidAesGcmArm64Ct

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !bad.isEmpty then
    throwError "BsslM2FidAesGcmArm64Ct leaked opposite-ISA imports: {bad.toList}"

private theorem ctOpCleanProg_append (a b : List Arm64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def groups :
    List (CheckedSegGroup armTarget armLegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S1.grp ]

private theorem aesGcmBsslArm64_chain :
    CheckedSegGroup.chainedFrom [] groups := by
  repeat constructor

private theorem aesGcmBsslArm64_meta :
    checkLinkMeta armLayout (SegChunks.allChunks (groups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem aesGcmBsslArm64_fns_eq :
    aesGcmBsslMod.fns = SegChunks.allFns (groups.map (·.seg)) := by
  rw [← aesGcmBsslFlatMod_fns_eq]
  rfl

private noncomputable def aesGcmBsslArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean aesGcmBsslMod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups groups
    aesGcmBsslArm64_fns_eq aesGcmBsslArm64_chain aesGcmBsslArm64_meta

private theorem aesGcmBsslArm64_ctOpClean_raw :
    ctOpCleanProg aesGcmBsslArm64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (groups.map (·.seg)))) = true
  dsimp only [groups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S0.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailArm64S1.ctOpClean⟩⟩⟩⟩⟩

private theorem aesGcmBsslArm64_abiClean :
    abiClean aesGcmBsslArm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ aesGcmBsslArm64_ctOpClean_raw

public noncomputable def aesGcmBsslArm64CtOpClean : Bool :=
  ctOpCleanProg aesGcmBsslArm64Cert.code

public theorem aesGcmBssl_arm64_ctOpClean : aesGcmBsslArm64CtOpClean = true :=
  aesGcmBsslArm64_ctOpClean_raw

#assert_std3 aesGcmBsslArm64Cert
#assert_std3 aesGcmBssl_arm64_ctOpClean
#assert_std3 aesGcmBsslArm64_abiClean

end LeanQbeTest.T.Common.BsslM2FidAesGcmArm64Ct
