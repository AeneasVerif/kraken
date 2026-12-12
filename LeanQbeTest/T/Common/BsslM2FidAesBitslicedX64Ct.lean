/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2
import LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3
import LeanQbeTest.T.Common.BsslM2FidShards.AesBsTailX64
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Amd64 Machine-Level `ctOpCleanProg` Certificate (`BsslM2FidAesBitslicedX64Ct`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidAesBitslicedX64Ct

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "BsslM2FidAesBitslicedX64Ct leaked opposite-ISA imports: {bad.toList}"

private theorem ctOpCleanProg_append (a b : List X64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def groups :
    List (CheckedSegGroup x64Target x64LegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.AesBsTailX64.grp ]

private theorem aesBitslicedX64_chain :
    CheckedSegGroup.chainedFrom [] groups := by
  repeat constructor

private theorem aesBitslicedX64_meta :
    checkLinkMeta x64Layout (SegChunks.allChunks (groups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem aesBitslicedX64_fns_eq :
    aesBitslicedMod.fns = SegChunks.allFns (groups.map (·.seg)) := by
  rw [aesBitslicedMod_split9]
  rfl

private noncomputable def aesBitslicedX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean aesBitslicedMod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups groups
    aesBitslicedX64_fns_eq aesBitslicedX64_chain aesBitslicedX64_meta

private theorem aesBitslicedX64_ctOpClean_raw :
    ctOpCleanProg aesBitslicedX64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (groups.map (·.seg)))) = true
  dsimp only [groups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S0.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S1.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S2.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.AesCoreX64S3.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.AesBsTailX64.ctOpClean⟩⟩⟩⟩

private theorem aesBitslicedX64_abiClean :
    abiClean aesBitslicedX64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ aesBitslicedX64_ctOpClean_raw

public noncomputable def aesBitslicedX64CtOpClean : Bool :=
  ctOpCleanProg aesBitslicedX64Cert.code

public theorem aesBitsliced_x64_ctOpClean : aesBitslicedX64CtOpClean = true :=
  aesBitslicedX64_ctOpClean_raw

#assert_std3 aesBitslicedX64Cert
#assert_std3 aesBitsliced_x64_ctOpClean
#assert_std3 aesBitslicedX64_abiClean

end LeanQbeTest.T.Common.BsslM2FidAesBitslicedX64Ct
