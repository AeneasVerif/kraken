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
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S0
import LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S1
import LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S2
import LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S3
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arm64 Machine-Level `ctOpCleanProg` Certificate (`BsslM2FidP256Arm64Ct`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidP256Arm64Ct

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !bad.isEmpty then
    throwError "BsslM2FidP256Arm64Ct leaked opposite-ISA imports: {bad.toList}"

private theorem ctOpCleanProg_append (a b : List Arm64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def groups :
    List (CheckedSegGroup armTarget armLegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S0.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S1.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S2.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S3.grp ]

private theorem p256BsslArm64_chain :
    CheckedSegGroup.chainedFrom [] groups := by
  repeat constructor

private theorem p256BsslArm64_meta :
    checkLinkMeta armLayout (SegChunks.allChunks (groups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem p256BsslArm64_fns_eq :
    p256BsslMod.fns = SegChunks.allFns (groups.map (·.seg)) := by
  rw [← p256BsslFlatMod_fns_eq]
  rfl

private noncomputable def p256BsslArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean p256BsslMod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups groups
    p256BsslArm64_fns_eq p256BsslArm64_chain p256BsslArm64_meta

private theorem p256BsslArm64_ctOpClean_raw :
    ctOpCleanProg p256BsslArm64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (groups.map (·.seg)))) = true
  dsimp only [groups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S0.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S1.ctOpClean,
    ⟨LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S2.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.P256Arm64S3.ctOpClean⟩⟩⟩

private theorem p256BsslArm64_abiClean :
    abiClean p256BsslArm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ p256BsslArm64_ctOpClean_raw

public noncomputable def p256BsslArm64CtOpClean : Bool :=
  ctOpCleanProg p256BsslArm64Cert.code

public theorem p256Bssl_arm64_ctOpClean : p256BsslArm64CtOpClean = true :=
  p256BsslArm64_ctOpClean_raw

#assert_std3 p256BsslArm64Cert
#assert_std3 p256Bssl_arm64_ctOpClean
#assert_std3 p256BsslArm64_abiClean

end LeanQbeTest.T.Common.BsslM2FidP256Arm64Ct
