/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Flat
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Machine-Level `ctOpCleanProg` Certificate for BoringSSL `ChaChaPoly` (`chaChaPolyBsslMod`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidChaChaX64Ct

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Crypto.ChaChaPoly

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BsslM2FidChaChaX64Ct leaked Arm64 imports: {armMods.toList}"

meta section
run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `chaChaPolyBsslX64FlatMod `chaChaPolyBsslX64FlatFns
    ``LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod
    chaChaPolyBsslMod
end

private theorem chaChaPolyBsslX64FlatMod_eq : chaChaPolyBsslX64FlatMod = chaChaPolyBsslMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    chaChaPolyBsslX64FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! chaChaPolyBsslX64FlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean chaChaPolyBsslX64FlatMod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def chaChaPolyBsslX64Cert :=
  chaChaPolyBsslX64FlatCert.castModule (mod₂ := chaChaPolyBsslMod) chaChaPolyBsslX64FlatMod_eq

private theorem chaChaPolyBssl_x64_ctOpClean_raw :
    ctOpCleanProg chaChaPolyBsslX64Cert.code = true := by
  t_kernel_rfl

private theorem chaChaPolyBssl_x64_abiClean :
    abiClean chaChaPolyBsslX64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ chaChaPolyBssl_x64_ctOpClean_raw

public noncomputable def chaChaPolyBsslX64CtOpClean : Bool :=
  ctOpCleanProg chaChaPolyBsslX64Cert.code

public theorem chaChaPolyBssl_x64_ctOpClean : chaChaPolyBsslX64CtOpClean = true :=
  chaChaPolyBssl_x64_ctOpClean_raw

#assert_std3 chaChaPolyBsslX64Cert
#assert_std3 chaChaPolyBssl_x64_ctOpClean
#assert_std3 chaChaPolyBssl_x64_abiClean

end LeanQbeTest.T.Common.BsslM2FidChaChaX64Ct
