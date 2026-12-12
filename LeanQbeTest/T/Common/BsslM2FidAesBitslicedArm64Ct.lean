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
import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3
import LeanQbeTest.T.Common.BsslM2FidShards.AesBsTailArm64
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arm64 Machine-Level `ctOpCleanProg` Certificate (`BsslM2FidAesBitslicedArm64Ct`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidAesBitslicedArm64Ct

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !bad.isEmpty then
    throwError "BsslM2FidAesBitslicedArm64Ct leaked opposite-ISA imports: {bad.toList}"

private theorem ctOpCleanProg_append (a b : List Arm64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def groups :
    List (CheckedSegGroup armTarget armLegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesBsTailArm64.grp ]

private theorem aesBitslicedArm64_chain :
    CheckedSegGroup.chainedFrom [] groups := by
  repeat constructor

private theorem aesBitslicedArm64_meta :
    checkLinkMeta armLayout (SegChunks.allChunks (groups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem aesBitslicedArm64_fns_eq :
    aesBitslicedMod.fns = SegChunks.allFns (groups.map (·.seg)) := by
  rw [aesBitslicedMod_split9]
  rfl

private noncomputable def aesBitslicedArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean aesBitslicedMod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups groups
    aesBitslicedArm64_fns_eq aesBitslicedArm64_chain aesBitslicedArm64_meta

private theorem aesBitslicedArm64_ctOpClean_raw :
    ctOpCleanProg aesBitslicedArm64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (groups.map (·.seg)))) = true
  dsimp only [groups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S0.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S1.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S2.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreArm64S3.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.AesBsTailArm64.ctOpClean⟩⟩⟩⟩

private theorem aesBitslicedArm64_abiClean :
    abiClean aesBitslicedArm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ aesBitslicedArm64_ctOpClean_raw

public noncomputable def aesBitslicedArm64CtOpClean : Bool :=
  ctOpCleanProg aesBitslicedArm64Cert.code

public theorem aesBitsliced_arm64_ctOpClean : aesBitslicedArm64CtOpClean = true :=
  aesBitslicedArm64_ctOpClean_raw

#assert_std3 aesBitslicedArm64Cert
#assert_std3 aesBitsliced_arm64_ctOpClean
#assert_std3 aesBitslicedArm64_abiClean

end LeanQbeTest.T.Common.BsslM2FidAesBitslicedArm64Ct
