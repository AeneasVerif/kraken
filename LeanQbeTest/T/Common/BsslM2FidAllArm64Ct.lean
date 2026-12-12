/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
public import LeanQbeTest.T.Common.BsslM2FidAesBitslicedArm64Ct
public import LeanQbeTest.T.Common.BsslM2FidAesGcmArm64Ct
public import LeanQbeTest.T.Common.BsslM2FidChaChaArm64Ct
public import LeanQbeTest.T.Common.BsslM2FidX25519Arm64Ct
public import LeanQbeTest.T.Common.BsslM2FidP256Arm64Ct
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Umbrella AArch64 Machine-Level `ctOpCleanProg` & `#assert_std3` Audit (`5/5` Crypto Modules)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidAllArm64Ct

open LeanQbeTest.T.Common.BsslM2FidAesBitslicedArm64Ct
open LeanQbeTest.T.Common.BsslM2FidAesGcmArm64Ct
open LeanQbeTest.T.Common.BsslM2FidChaChaArm64Ct
open LeanQbeTest.T.Common.BsslM2FidX25519Arm64Ct
open LeanQbeTest.T.Common.BsslM2FidP256Arm64Ct

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !bad.isEmpty then
    throwError "BsslM2FidAllArm64Ct leaked x86-64 imports: {bad.toList}"

public theorem bsslM2Fid_all5_arm64_ctOpClean :
    aesBitslicedArm64CtOpClean = true ∧
    aesGcmBsslArm64CtOpClean = true ∧
    chaChaPolyBsslArm64CtOpClean = true ∧
    x25519BsslArm64CtOpClean = true ∧
    p256BsslArm64CtOpClean = true :=
  ⟨aesBitsliced_arm64_ctOpClean, aesGcmBssl_arm64_ctOpClean,
   chaChaPolyBssl_arm64_ctOpClean, x25519Bssl_arm64_ctOpClean, p256Bssl_arm64_ctOpClean⟩

#assert_std3 bsslM2Fid_all5_arm64_ctOpClean

end LeanQbeTest.T.Common.BsslM2FidAllArm64Ct
