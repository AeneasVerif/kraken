/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.Native.CtCheck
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
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.CtCheck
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
# AArch64 Machine-Level `ctOpCleanProg` Certificates (`BsslM2FidHashCbsArm64`)

Arch-isolated (`0` `Amd64` imports, `0` `public import`s, `<= std3`):
- Kernel-checked `linked_seg_cert!` + `Arm64.Native.ctOpCleanProg = true := by t_kernel_rfl`
  for `sha256CtxMod` (`11` fns) — paired with `sha384Arm64_ctOpClean` in
  `BoringSslTls13Sha384Arm64Test` and `sha512Arm64_ctOpClean` in `Sha512Arm64Test`.
- Live `compileModule` AArch64 `ctOpCleanProg` + `abiClean` sweep across all `8/8` hash/MAC/KDF
  modules (`sha256FlatMod`, `sha256CtxMod`, `sha384Mod`, `boringSha384Mod`, `sha512Mod`,
  `sha512CtxMod`, `hmacHkdfMod`, `bsslHmacHkdfMod`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BsslM2FidHashCbsArm64

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Ctx

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BsslM2FidHashCbsArm64 leaked x86-64 imports: {x64Mods.toList}"

open scoped LeanQbe.T in
linked_seg_cert! sha256CtxArm64Cert
  armTarget armLayout armLegalTarget armLabelClean sha256CtxMod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

public noncomputable def arm64Sha256CtxCtOk : Bool := ctOpCleanProg sha256CtxArm64Cert.code

public theorem arm64_sha256Ctx_ctOpClean : arm64Sha256CtxCtOk = true := by
  dsimp only [arm64Sha256CtxCtOk]; t_kernel_rfl

private meta def checkArm64CtClean (label : String) (M : Module) : IO Unit := do
  let hs := M.fns.map (Fn.computeHints armIsa armLegalTarget)
  match compileModule armIsa armLegalTarget 0 [] M.exits 0 M.fns hs with
  | .error e => throw <| IO.userError s!"arm64 compile failed for {label}: {e}"
  | .ok (code, _) =>
    if !ctOpCleanProg code then
      throw <| IO.userError s!"arm64 ctOpCleanProg FAILED for {label}"
    if !abiClean code then
      throw <| IO.userError s!"arm64 abiClean FAILED for {label}"

#eval show IO Unit from do
  checkArm64CtClean "sha256FlatMod" sha256FlatMod
  checkArm64CtClean "sha256CtxMod" sha256CtxMod
  checkArm64CtClean "sha384Mod" sha384Mod
  checkArm64CtClean "boringSha384Mod" boringSha384Mod
  checkArm64CtClean "sha512Mod" sha512Mod
  checkArm64CtClean "sha512CtxMod" sha512CtxMod
  checkArm64CtClean "hmacHkdfMod" hmacHkdfMod
  checkArm64CtClean "bsslHmacHkdfMod" bsslHmacHkdfMod

#assert_std3 arm64_sha256Ctx_ctOpClean

end LeanQbeTest.T.BsslM2FidHashCbsArm64
