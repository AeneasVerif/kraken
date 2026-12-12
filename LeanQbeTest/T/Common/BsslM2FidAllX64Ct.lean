/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
public import LeanQbeTest.T.Common.BsslM2FidAesBitslicedX64Ct
public import LeanQbeTest.T.Common.BsslM2FidAesGcmX64Ct
public import LeanQbeTest.T.Common.BsslM2FidChaChaX64Ct
public import LeanQbeTest.T.Common.BsslM2FidX25519X64Ct
public import LeanQbeTest.T.Common.BsslM2FidP256X64Ct
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Umbrella x86-64 Machine-Level `ctOpCleanProg` & `#assert_std3` Audit (`5/5` Crypto Modules)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidAllX64Ct

open LeanQbeTest.T.Common.BsslM2FidAesBitslicedX64Ct
open LeanQbeTest.T.Common.BsslM2FidAesGcmX64Ct
open LeanQbeTest.T.Common.BsslM2FidChaChaX64Ct
open LeanQbeTest.T.Common.BsslM2FidX25519X64Ct
open LeanQbeTest.T.Common.BsslM2FidP256X64Ct

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "BsslM2FidAllX64Ct leaked Arm64 imports: {bad.toList}"

public theorem bsslM2Fid_all5_x64_ctOpClean :
    aesBitslicedX64CtOpClean = true ∧
    aesGcmBsslX64CtOpClean = true ∧
    chaChaPolyBsslX64CtOpClean = true ∧
    x25519BsslX64CtOpClean = true ∧
    p256BsslX64CtOpClean = true :=
  ⟨aesBitsliced_x64_ctOpClean, aesGcmBssl_x64_ctOpClean,
   chaChaPolyBssl_x64_ctOpClean, x25519Bssl_x64_ctOpClean, p256Bssl_x64_ctOpClean⟩

#assert_std3 bsslM2Fid_all5_x64_ctOpClean

end LeanQbeTest.T.Common.BsslM2FidAllX64Ct
