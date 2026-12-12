/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
import LeanQbe.T.Examples.Crypto.Sha256.Cert
import LeanQbe.T.Examples.Crypto.Sha256.Ctx
import LeanQbe.T.Examples.Crypto.Sha384.Program
import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
import LeanQbe.T.Examples.Crypto.Sha512.Program
import LeanQbe.T.Examples.Crypto.Sha512.Ctx
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Native.CtCheck
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
meta import LeanQbe.T.Examples.Crypto.Sha256.Cert
meta import LeanQbe.T.Examples.Crypto.Sha256.Ctx
meta import LeanQbe.T.Examples.Crypto.Sha384.Program
meta import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
meta import LeanQbe.T.Examples.Crypto.Sha512.Program
meta import LeanQbe.T.Examples.Crypto.Sha512.Ctx

/-!
# x86-64 Machine-Level `ctOpCleanProg` Certificates (`BsslM2FidHashCbsX64`)

Arch-isolated (`0` `Arm64` imports, `0` `public import`s, `<= std3`):
- Kernel-checked `linked_seg_cert!` + `Amd64.Native.ctOpCleanProg = true := by t_kernel_rfl`
  for `sha256CtxMod` (`11` fns) — paired with `sha384X64_ctOpClean` in
  `BoringSslTls13Sha384X64Test` and `hmacHkdf_x64_ctOpClean` in `NativeHmacHkdf`.
- Live `compileModule` x86-64 `ctOpCleanProg` + `abiClean` sweep across all `8/8` hash/MAC/KDF
  modules (`sha256FlatMod`, `sha256CtxMod`, `sha384Mod`, `boringSha384Mod`, `sha512Mod`,
  `sha512CtxMod`, `hmacHkdfMod`, `bsslHmacHkdfMod`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BsslM2FidHashCbsX64

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Ctx

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BsslM2FidHashCbsX64 leaked Arm64 imports: {armMods.toList}"

open scoped LeanQbe.T in
linked_seg_cert! sha256CtxX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean sha256CtxMod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

public noncomputable def x64Sha256CtxCtOk : Bool := ctOpCleanProg sha256CtxX64Cert.code

public theorem x64_sha256Ctx_ctOpClean : x64Sha256CtxCtOk = true := by
  dsimp only [x64Sha256CtxCtOk]; t_kernel_rfl

private meta def checkX64CtClean (label : String) (M : Module) : IO Unit := do
  let hs := M.fns.map (Fn.computeHints x64Isa x64LegalTarget)
  match compileModule x64Isa x64LegalTarget 8 [] M.exits 0 M.fns hs with
  | .error e => throw <| IO.userError s!"x64 compile failed for {label}: {e}"
  | .ok (code, _) =>
    if !ctOpCleanProg code then
      throw <| IO.userError s!"x64 ctOpCleanProg FAILED for {label}"
    if !abiClean code then
      throw <| IO.userError s!"x64 abiClean FAILED for {label}"

#eval show IO Unit from do
  checkX64CtClean "sha256FlatMod" sha256FlatMod
  checkX64CtClean "sha256CtxMod" sha256CtxMod
  checkX64CtClean "sha384Mod" sha384Mod
  checkX64CtClean "boringSha384Mod" boringSha384Mod
  checkX64CtClean "sha512Mod" sha512Mod
  checkX64CtClean "sha512CtxMod" sha512CtxMod
  checkX64CtClean "hmacHkdfMod" hmacHkdfMod
  checkX64CtClean "bsslHmacHkdfMod" bsslHmacHkdfMod

#assert_std3 x64_sha256Ctx_ctOpClean

end LeanQbeTest.T.BsslM2FidHashCbsX64
