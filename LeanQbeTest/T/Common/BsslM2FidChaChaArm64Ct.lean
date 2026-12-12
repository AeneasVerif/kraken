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
import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbeTest.T.Common.BsslM2FidShards.ChaChaArm64S0
import LeanQbeTest.T.Common.BsslM2FidShards.ChaChaArm64S1
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arm64 Machine-Level `ctOpCleanProg` Certificate (`BsslM2FidChaChaArm64Ct`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidChaChaArm64Ct

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !bad.isEmpty then
    throwError "BsslM2FidChaChaArm64Ct leaked opposite-ISA imports: {bad.toList}"

private theorem ctOpCleanProg_append (a b : List Arm64Dir) :
    ctOpCleanProg (a ++ b) = (ctOpCleanProg a && ctOpCleanProg b) := by
  simp [ctOpCleanProg, List.all_append]

private noncomputable def groups :
    List (CheckedSegGroup armTarget armLegalTarget [] 0 4096) :=
  [ LeanQbeTest.T.Common.BsslM2FidShards.ChaChaArm64S0.grp,
    LeanQbeTest.T.Common.BsslM2FidShards.ChaChaArm64S1.grp ]

private theorem chaChaPolyBsslArm64_chain :
    CheckedSegGroup.chainedFrom [] groups := by
  repeat constructor

private theorem chaChaPolyBsslArm64_meta :
    checkLinkMeta armLayout (SegChunks.allChunks (groups.map (·.seg))) = true := by
  t_kernel_rfl

private theorem chaChaPolyBsslArm64_fns_eq :
    chaChaPolyBsslMod.fns = SegChunks.allFns (groups.map (·.seg)) := by
  rw [← chaChaBsslFlatMod_fns_eq]
  rfl

private noncomputable def chaChaPolyBsslArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean chaChaPolyBsslMod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups groups
    chaChaPolyBsslArm64_fns_eq chaChaPolyBsslArm64_chain chaChaPolyBsslArm64_meta

private theorem chaChaPolyBsslArm64_ctOpClean_raw :
    ctOpCleanProg chaChaPolyBsslArm64Cert.code = true := by
  change ctOpCleanProg (chunksCode (SegChunks.allChunks (groups.map (·.seg)))) = true
  dsimp only [groups, List.map, SegChunks.allChunks]
  simp only [SegChunks.chunksCode_append, List.append_nil, ctOpCleanProg_append]
  simp only [Bool.and_eq_true]
  exact ⟨LeanQbeTest.T.Common.BsslM2FidShards.ChaChaArm64S0.ctOpClean,
    LeanQbeTest.T.Common.BsslM2FidShards.ChaChaArm64S1.ctOpClean⟩

private theorem chaChaPolyBsslArm64_abiClean :
    abiClean chaChaPolyBsslArm64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ chaChaPolyBsslArm64_ctOpClean_raw

public noncomputable def chaChaPolyBsslArm64CtOpClean : Bool :=
  ctOpCleanProg chaChaPolyBsslArm64Cert.code

public theorem chaChaPolyBssl_arm64_ctOpClean : chaChaPolyBsslArm64CtOpClean = true :=
  chaChaPolyBsslArm64_ctOpClean_raw

#assert_std3 chaChaPolyBsslArm64Cert
#assert_std3 chaChaPolyBssl_arm64_ctOpClean
#assert_std3 chaChaPolyBsslArm64_abiClean

end LeanQbeTest.T.Common.BsslM2FidChaChaArm64Ct
