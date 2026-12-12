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
import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Machine-Level `ctOpCleanProg` Certificate for BoringSSL-Fidelity `X25519` (`x25519BsslMod`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidX25519X64Ct

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Crypto.X25519

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BsslM2FidX25519X64Ct leaked Arm64 imports: {armMods.toList}"

meta section
run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `x25519BsslX64FlatMod `x25519BsslX64FlatFns
    ``LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod
    x25519BsslMod
end

private theorem x25519BsslX64FlatMod_eq : x25519BsslX64FlatMod = x25519BsslMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    x25519BsslX64FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! x25519BsslX64FlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean x25519BsslX64FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def x25519BsslX64Cert :=
  x25519BsslX64FlatCert.castModule (mod₂ := x25519BsslMod) x25519BsslX64FlatMod_eq

private theorem x25519Bssl_x64_ctOpClean_raw :
    ctOpCleanProg x25519BsslX64Cert.code = true := by
  t_kernel_rfl

private theorem x25519Bssl_x64_abiClean :
    abiClean x25519BsslX64Cert.code = true :=
  ctOpCleanProg_implies_abiClean _ x25519Bssl_x64_ctOpClean_raw

public noncomputable def x25519BsslX64CtOpClean : Bool :=
  ctOpCleanProg x25519BsslX64Cert.code

public theorem x25519Bssl_x64_ctOpClean : x25519BsslX64CtOpClean = true :=
  x25519Bssl_x64_ctOpClean_raw

#assert_std3 x25519BsslX64Cert
#assert_std3 x25519Bssl_x64_ctOpClean
#assert_std3 x25519Bssl_x64_abiClean

end LeanQbeTest.T.Common.BsslM2FidX25519X64Ct
