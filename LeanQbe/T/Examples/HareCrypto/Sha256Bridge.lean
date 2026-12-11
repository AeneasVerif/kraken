/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.Proofs

/-!
# Verified `Sha256` `ModuleOk` Bridge (`Sha256Bridge`)

Thin arch-free (`0` X64/Arm64 imports, `<= std3`) re-export of the canonical
`LeanQbe.T.Examples.Crypto.Sha256.Proofs` `ModuleOk` certificate over
`LeanQbe.T.Examples.Crypto.Sha256.Program.sha256Mod`.
-/
set_option autoImplicit false

namespace LeanQbe.T.Examples.HareCrypto.Sha256Bridge

open LeanQbe.T LeanQbe.T.Examples.Crypto.Sha256

public abbrev sha256KBatchWords := Crypto.Sha256.kBatchWords

public abbrev sha256LoadK8Spec := Crypto.Sha256.sha256LoadK8Spec

public abbrev sha256CompressSpec := Crypto.Sha256.sha256CompressSpec

public abbrev sha256Env := Crypto.Sha256.sha256Env

/-- Functional `ModuleOk` over unmodified `Crypto.Sha256.Program.sha256Mod`. -/
public theorem sha256Mod_ok : ModuleOk sha256Env sha256Mod :=
  Crypto.Sha256.sha256_moduleOk

end LeanQbe.T.Examples.HareCrypto.Sha256Bridge
