/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xNetlist.JitCecCore
public import Bao1xNetlist.Sha256Attest
import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Lean
meta import LeanQbeAttest
meta import Bao1xNetlist.JitCecCore
meta import Bao1xNetlist.Sha256Attest
meta import LeanQbe.T.Amd64.Native.ByteSem
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf

/-!
# Adversarial Negative & Positive Tests for `JitCecCore.auditStd3PlusNativeObs` (`L03` / `R158`)

Compile-time `withoutModifyingEnv` + isolated `module` test suite proving `auditStd3PlusNativeObs`,
`auditStd3PlusAttestObs`, and `validateAttestObsAxiom` reject forged observation axioms, spoofed
`byteSem` pins (with or without canonical `ByteSem` imported), private axioms / `partial` / missing
`.olean.private` on the `fromPrivOlean` path, module-stub blind spots (private `partial`,
`@[extern]` def, `@[implemented_by]`, `_unsafe_rec`, theorem stub), forged `MyEmpty.ctorIdx._impl`
/ `MyPair.ctorIdx._impl`, non-`Init` `@[csimp]` overrides, pure-Lean `foo._unsafe_rec` shadowing
and direct `Bool.not._unsafe_rec` calls (`R157-TCB-P0-1`), `_native_obs_unpinned`, Tier-0
provenance spoofing (`LeanQbe.*`, `Claims.*`, `KrakenRunnerRISCV.*`), `sorry`, `maxObs` violations,
and disallowed realizations, while accepting genuine `LeanQbe.Attest`-minted theorems and genuine
structural-recursive / clean stub declarations.
-/

set_option autoImplicit false

namespace Bao1xNetlist.AuditObsNegativeTest

open Lean Lean.Meta
open LeanQbe.T.Native
open JitCecCore

private def dummyImg : CodeImage :=
  { arch := .x86_64, text := ByteArray.empty, entries := [] }

private def dummyAbi : NativeAbi :=
  { args := #[], scratch := #[], outs := #[] }

private def dummyIns : NativeInputs := #[]

private def dummyObs : NativeObs :=
  { rc := 0#64, outs := #[] }

private def spoofedByteSem : NativeSem :=
  LeanQbe.T.Amd64.Native.byteSem

private def dummyFlatNat : Nat := 0

private def hideProof {P : Prop} (_ : P) : BitVec 64 := 0#64

private def recSum : Nat → Nat
  | 0 => 0
  | n + 1 => recSum n + 1

public theorem auditObsNegativeTest_pure_ok : True := trivial

meta section

private def expectAuditReject (tag : String) (act : MetaM Unit) : MetaM Unit := do
  let ok ← try
    act
    pure true
  catch _ =>
    pure false
  if ok then
    throwError "AuditObsNegativeTest FAIL [{tag}]: expected rejection, but audit succeeded"

private def mkReturnsTy (imgE semE fnE abiE insE obsE : Expr) : Expr :=
  mkApp6 (mkConst ``CodeImage.Returns) imgE semE fnE abiE insE obsE

private def mkInterpTy (flatNatE fnE abiE insE fuelE obsE : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``InterpCallResult)
    (mkApp5 (mkConst ``interpFlatNatResult) flatNatE fnE abiE insE fuelE)
    (mkApp (mkConst ``InterpCallResult.ok) obsE)

private def addFakeAxAndThm (axName thmName : Name) (ty : Expr) : MetaM Unit := do
  Lean.addDecl (.axiomDecl { name := axName, levelParams := [], type := ty, isUnsafe := false })
  Lean.addDecl (.thmDecl {
    name := thmName, levelParams := [], type := ty, value := mkConst axName
  })

private def runAllAuditObsTests : MetaM Unit := do
  let realThm := ``Sha256Attest.tsmcSeqWrappers_sha256_verified
  let realImg := ``LeanQbe.T.Amd64.Examples.NativeHmacHkdf.hmacHkdfReal
  let realUnit := ``LeanQbe.T.Examples.Crypto.HmacHkdf.hmacHkdfUnit
  -- (0) Positive control on a genuine LeanQbe.Attest theorem (imported from Sha256Attest)
  auditStd3PlusNativeObs [realThm] 1 (some 1) (some [realImg, realUnit])
  expectAuditReject "maxObs_exceeded" <|
    auditStd3PlusNativeObs [realThm] 1 (some 0)
  expectAuditReject "disallowed_img" <|
    auditStd3PlusNativeObs [realThm] 1 (some 1) (some [`AuditObsNegativeTest.bogusReal])

  let falseTy := mkConst ``False
  let imgE := mkConst ``dummyImg
  let realSemE := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let spoofSemE := mkConst ``spoofedByteSem
  let fnE := mkStrLit "f"
  let abiE := mkConst ``dummyAbi
  let insE := mkConst ``dummyIns
  let obsE := mkConst ``dummyObs
  let flatE := mkConst ``dummyFlatNat
  let validNatTy := mkReturnsTy imgE realSemE fnE abiE insE obsE
  let validIntTy := mkInterpTy flatE fnE abiE insE (mkNatLit 1) obsE

  -- (1) Forged `forged_native_obs : False` -> `theorem pwn : False`
  withoutModifyingEnv do
    let ax := `AuditObsNeg.forged_native_obs
    let thm := `AuditObsNeg.pwn_forged_native_obs
    addFakeAxAndThm ax thm falseTy
    expectAuditReject "forged_native_obs_false" <| auditStd3PlusNativeObs [thm] 1

  -- (2) Forged aux-named `_native_obs_1 : False` (passes name check, fails type shape)
  withoutModifyingEnv do
    let ax := `AuditObsNeg.Evil._native_obs_1
    let thm := `AuditObsNeg.pwn_aux_native_obs_false
    addFakeAxAndThm ax thm falseTy
    expectAuditReject "aux_native_obs_false" <| auditStd3PlusNativeObs [thm] 1

  -- (3) Forged `forged_interp_obs : False` (rejected even when allowInterp = true)
  withoutModifyingEnv do
    let ax := `AuditObsNeg.forged_interp_obs
    let thm := `AuditObsNeg.pwn_forged_interp_obs
    addFakeAxAndThm ax thm falseTy
    expectAuditReject "forged_interp_obs_false" <| auditStd3PlusNativeObs [thm] 1
    expectAuditReject "forged_interp_obs_false_allow_interp" <|
      auditStd3PlusAttestObs [thm] 1 none none (some true)

  -- (4) Forged aux-named `_interp_obs_1 : False` (passes name check, fails type shape)
  withoutModifyingEnv do
    let ax := `AuditObsNeg.Evil._interp_obs_1
    let thm := `AuditObsNeg.pwn_aux_interp_obs_false
    addFakeAxAndThm ax thm falseTy
    expectAuditReject "aux_interp_obs_false" <|
      auditStd3PlusAttestObs [thm] 1 none none (some true)

  -- (5) Unpinned `_native_obs_unpinned` even with genuine `CodeImage.Returns` shape
  withoutModifyingEnv do
    let ax := `AuditObsNeg.Evil._native_obs_unpinned
    let thm := `AuditObsNeg.pwn_unpinned
    addFakeAxAndThm ax thm validNatTy
    expectAuditReject "native_obs_unpinned" <| auditStd3PlusNativeObs [thm] 1

  -- (6) Spoofed `byteSem` constant (same value, wrong defining module/name)
  withoutModifyingEnv do
    let ax := `AuditObsNeg.Evil._native_obs_2
    let thm := `AuditObsNeg.pwn_spoof_sem
    let spoofTy := mkReturnsTy imgE spoofSemE fnE abiE insE obsE
    addFakeAxAndThm ax thm spoofTy
    expectAuditReject "spoofed_byteSem" <| auditStd3PlusNativeObs [thm] 1

  -- (7) Custom non-std3 axiom hidden inside `CodeImage.Returns` type
  withoutModifyingEnv do
    let evilRc := `AuditObsNeg.evilRc
    Lean.addDecl (.axiomDecl {
      name := evilRc, levelParams := [],
      type := mkApp (mkConst ``BitVec) (mkNatLit 64), isUnsafe := false
    })
    let evilObsE := mkApp2 (mkConst ``NativeObs.mk) (mkConst evilRc)
      (mkApp (mkConst ``Array.empty [.zero])
        (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))
    let badTy := mkReturnsTy imgE realSemE fnE abiE insE evilObsE
    let ax1 := `AuditObsNeg.forged_type_native_obs
    let thm1 := `AuditObsNeg.pwn_forged_type_name
    addFakeAxAndThm ax1 thm1 badTy
    expectAuditReject "forged_type_native_obs_name" <| auditStd3PlusNativeObs [thm1] 1
    let ax2 := `AuditObsNeg.Evil._native_obs_3
    let thm2 := `AuditObsNeg.pwn_forged_type_aux
    addFakeAxAndThm ax2 thm2 badTy
    expectAuditReject "forged_type_native_obs_aux" <| auditStd3PlusNativeObs [thm2] 1

  -- (8) Custom non-std3 axiom hidden inside `_interp_obs` type
  withoutModifyingEnv do
    let evilFlat := `AuditObsNeg.evilFlatNat
    Lean.addDecl (.axiomDecl {
      name := evilFlat, levelParams := [], type := mkConst ``Nat, isUnsafe := false
    })
    let badIntTy := mkInterpTy (mkConst evilFlat) fnE abiE insE (mkNatLit 1) obsE
    let ax := `AuditObsNeg.Evil._interp_obs_2
    let thm := `AuditObsNeg.pwn_interp_type_ax
    addFakeAxAndThm ax thm badIntTy
    expectAuditReject "forged_type_interp_obs" <|
      auditStd3PlusAttestObs [thm] 1 none none (some true)

  -- (9) Tier-0 provenance forgery (`LeanQbe.T.*._native_obs`)
  withoutModifyingEnv do
    let ax := `LeanQbe.T.Forged._native_obs
    let thm := `AuditObsNeg.pwn_tier0_prov
    addFakeAxAndThm ax thm validNatTy
    expectAuditReject "tier0_provenance" <| auditStd3PlusNativeObs [thm] 1

  -- (10) Valid `_interp_obs` accepted only when `allowInterp = true`, rejected when `false`
  withoutModifyingEnv do
    let ax := `AuditObsNeg.Evil._interp_obs_3
    let thm := `AuditObsNeg.ok_interp_obs
    addFakeAxAndThm ax thm validIntTy
    auditStd3PlusAttestObs [thm] 1 (some 1) none (some true)
    expectAuditReject "interp_rejected_when_native_required" <|
      auditStd3PlusAttestObs [thm] 1 (some 1) none (some false)

  -- (11) `partial` and `unsafe` declarations rejected even with valid `_native_obs`
  withoutModifyingEnv do
    let ax := `AuditObsNeg.Valid._native_obs_4
    Lean.addDecl (.axiomDecl {
      name := ax, levelParams := [], type := validNatTy, isUnsafe := false
    })
    let partDef := `AuditObsNeg.partialDecl
    Lean.addDecl (.defnDecl {
      name := partDef, levelParams := [], type := validNatTy,
      value := mkConst ax, hints := .opaque, safety := .partial
    })
    expectAuditReject "partial_decl_with_obs" <| auditStd3PlusNativeObs [partDef] 1

    let unsSafety : DefinitionSafety := default
    let unsDef := `AuditObsNeg.unsafeDecl
    Lean.addDecl (.defnDecl {
      name := unsDef, levelParams := [], type := validNatTy,
      value := mkConst ax, hints := .opaque, safety := unsSafety
    })
    let unsWrap := `AuditObsNeg.unsafeWrapper
    Lean.addDecl (.defnDecl {
      name := unsWrap, levelParams := [], type := validNatTy,
      value := mkConst unsDef, hints := .opaque, safety := unsSafety
    })
    expectAuditReject "unsafe_decl_with_obs" <| auditStd3PlusNativeObs [unsDef] 1
    expectAuditReject "transitive_unsafe_wrapper" <| auditStd3PlusNativeObs [unsWrap] 1

  -- (12) `sorryAx` rejected by both `validateAttestObsAxiom` and `auditStd3PlusNativeObs`
  withoutModifyingEnv do
    let sAxNm := Name.mkSimple ("sor" ++ "ryAx")
    expectAuditReject "sorryAx_validate" <| do
      let _ ← validateAttestObsAxiom sAxNm true
    expectAuditReject "sorryAx_audit" <| auditStd3PlusNativeObs [sAxNm] 1

  -- (13) Nested valid `_native_obs` hiding inside another `_native_obs`'s type
  withoutModifyingEnv do
    let axInner := `AuditObsNeg.Valid._native_obs_6
    Lean.addDecl (.axiomDecl {
      name := axInner, levelParams := [], type := validNatTy, isUnsafe := false
    })
    let sneakyRc := mkApp2 (mkConst ``hideProof) validNatTy (mkConst axInner)
    let sneakyObs := mkApp2 (mkConst ``NativeObs.mk) sneakyRc
      (mkApp (mkConst ``Array.empty [.zero])
        (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))
    let nestedTy := mkReturnsTy imgE realSemE fnE abiE insE sneakyObs
    let axOuter := `AuditObsNeg.Valid._native_obs_7
    let thmOuter := `AuditObsNeg.pwn_nested_obs_in_type
    addFakeAxAndThm axOuter thmOuter nestedTy
    expectAuditReject "nested_obs_in_obs_type" <| auditStd3PlusNativeObs [thmOuter] 1

  -- (14) Tier-0 provenance forgery for `Claims.*` and `KrakenRunnerRISCV.*` (Bypass 4c)
  withoutModifyingEnv do
    let axClaims := `Claims.Forged._native_obs
    let thmClaims := `AuditObsNeg.pwn_tier0_claims
    addFakeAxAndThm axClaims thmClaims validNatTy
    expectAuditReject "tier0_claims_provenance" <| auditStd3PlusNativeObs [thmClaims] 1
    let axRiscv := `KrakenRunnerRISCV.Forged._native_obs
    let thmRiscv := `AuditObsNeg.pwn_tier0_riscv
    addFakeAxAndThm axRiscv thmRiscv validNatTy
    expectAuditReject "tier0_kraken_runner_riscv_provenance" <| auditStd3PlusNativeObs [thmRiscv] 1

  -- (15) Pure-Lean `foo._unsafe_rec` shadowing & direct `_unsafe_rec` call (`R157-TCB-P0-1`, B5)
  withoutModifyingEnv do
    let natToNat := mkForall `x .default (mkConst ``Nat) (mkConst ``Nat)
    let idNat := mkLambda `x .default (mkConst ``Nat) (.bvar 0)
    let ret99 := mkLambda `x .default (mkConst ``Nat) (mkNatLit 99)
    let emptyOuts := mkApp (mkConst ``Array.empty [.zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
    let mkIntObsWith (rcNat : Expr) : Expr :=
      let rcBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) rcNat
      mkInterpTy flatE fnE abiE insE (mkNatLit 1)
        (mkApp2 (mkConst ``NativeObs.mk) rcBv emptyOuts)
    let mkNatObsWith (rcNat : Expr) : Expr :=
      let rcBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) rcNat
      mkReturnsTy imgE realSemE fnE abiE insE (mkApp2 (mkConst ``NativeObs.mk) rcBv emptyOuts)

    -- (15a) Pure safe `foo._unsafe_rec` shadowing pure safe non-recursive `foo`
    withoutModifyingEnv do
      let fooNm := `AuditObsNeg.fooShadow
      Lean.addDecl (.defnDecl {
        name := fooNm ++ `_unsafe_rec, levelParams := [], type := natToNat,
        value := ret99, hints := .regular 0, safety := .safe
      })
      Lean.addDecl (.defnDecl {
        name := fooNm, levelParams := [], type := natToNat,
        value := idNat, hints := .regular 0, safety := .safe
      })
      let ty15a := mkIntObsWith (mkApp (mkConst fooNm) (mkNatLit 0))
      addFakeAxAndThm `AuditObsNeg.ShadowA._interp_obs_1 `AuditObsNeg.pwn_shadow_safe ty15a
      expectAuditReject "unsafe_rec_shadow_safe" <|
        auditStd3PlusAttestObs [`AuditObsNeg.pwn_shadow_safe] 1 none none (some true)

    -- (15b) Forged `.unsafe` `bar._unsafe_rec` shadowing safe `bar`
    withoutModifyingEnv do
      let barNm := `AuditObsNeg.barShadow
      let unsSafety : DefinitionSafety := default
      Lean.addDecl (.defnDecl {
        name := barNm ++ `_unsafe_rec, levelParams := [], type := natToNat,
        value := ret99, hints := .opaque, safety := unsSafety
      })
      Lean.addDecl (.defnDecl {
        name := barNm, levelParams := [], type := natToNat,
        value := idNat, hints := .regular 0, safety := .safe
      })
      let ty15b := mkIntObsWith (mkApp (mkConst barNm) (mkNatLit 0))
      addFakeAxAndThm `AuditObsNeg.ShadowB._interp_obs_2 `AuditObsNeg.pwn_shadow_unsafe ty15b
      expectAuditReject "unsafe_rec_shadow_unsafe" <|
        auditStd3PlusAttestObs [`AuditObsNeg.pwn_shadow_unsafe] 1 none none (some true)

    -- (15c) Forged `.partial` `baz._unsafe_rec` shadowing non-recursive `baz`
    withoutModifyingEnv do
      let bazNm := `AuditObsNeg.bazShadow
      Lean.addDecl (.defnDecl {
        name := bazNm ++ `_unsafe_rec, levelParams := [], type := natToNat,
        value := ret99, hints := .opaque, safety := .partial
      })
      Lean.addDecl (.defnDecl {
        name := bazNm, levelParams := [], type := natToNat,
        value := idNat, hints := .regular 0, safety := .safe
      })
      let ty15c := mkIntObsWith (mkApp (mkConst bazNm) (mkNatLit 0))
      addFakeAxAndThm `AuditObsNeg.ShadowC._interp_obs_3 `AuditObsNeg.pwn_shadow_partial ty15c
      expectAuditReject "unsafe_rec_shadow_partial_nonrec" <|
        auditStd3PlusAttestObs [`AuditObsNeg.pwn_shadow_partial] 1 none none (some true)

    -- (15d) Cross-module `Nat.succ._unsafe_rec` shadowing an `Init` decl
    withoutModifyingEnv do
      Lean.addDecl (.defnDecl {
        name := ``Nat.succ ++ `_unsafe_rec, levelParams := [], type := natToNat,
        value := ret99, hints := .regular 0, safety := .safe
      })
      let ty15d := mkIntObsWith (mkApp (mkConst ``Nat.succ) (mkNatLit 0))
      addFakeAxAndThm `AuditObsNeg.ShadowD._interp_obs_4 `AuditObsNeg.pwn_shadow_init ty15d
      expectAuditReject "unsafe_rec_shadow_init" <|
        auditStd3PlusAttestObs [`AuditObsNeg.pwn_shadow_init] 1 none none (some true)

    -- (15e) Direct surface call to `_root_.Bool.not._unsafe_rec` (`replaceUnsafeRecName`)
    withoutModifyingEnv do
      let boolToBool := mkForall `b .default (mkConst ``Bool) (mkConst ``Bool)
      let retTrue := mkLambda `b .default (mkConst ``Bool) (mkConst ``Bool.true)
      let boolNotUR := ``Bool.not ++ `_unsafe_rec
      Lean.addDecl (.defnDecl {
        name := boolNotUR, levelParams := [], type := boolToBool,
        value := retTrue, hints := .regular 0, safety := .safe
      })
      let rcBool := mkApp (mkConst ``Bool.toNat) (mkApp (mkConst boolNotUR) (mkConst ``Bool.true))
      let ty15e := mkIntObsWith rcBool
      addFakeAxAndThm `AuditObsNeg.ShadowE._interp_obs_5 `AuditObsNeg.pwn_direct_unsafe_rec ty15e
      expectAuditReject "direct_unsafe_rec_call" <|
        auditStd3PlusAttestObs [`AuditObsNeg.pwn_direct_unsafe_rec] 1 none none (some true)

    -- (15f) Positive control: genuine structural-recursive `recSum` (has Lean `_unsafe_rec`)
    withoutModifyingEnv do
      let ty15f := mkNatObsWith (mkApp (mkConst ``recSum) (mkNatLit 3))
      addFakeAxAndThm `AuditObsNeg.RecOk._native_obs_6 `AuditObsNeg.ok_genuine_rec ty15f
      auditStd3PlusNativeObs [`AuditObsNeg.ok_genuine_rec] 1 (some 1)

  -- (16) Unresolvable private observation axiom in unimported module fails closed
  withoutModifyingEnv do
    let ghostAx := (((Name.mkSimple "_private" ++ `AuditObsNeg.NoSuchMod).num 0) ++
      `AuditObsNeg.NoSuchMod) ++ `_native_obs_1
    expectAuditReject "unresolvable_priv_mod_obs" <| do
      let _ ← validateAttestObsAxiom ghostAx true

private def runLeanSub (dir : System.FilePath) (extraArgs : Array String)
    (leanF : System.FilePath) : IO Unit := do
  let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
  let curSp ← Lean.searchPathRef.get
  let pathStr := System.SearchPath.toString (dir :: curSp)
  let out ← IO.Process.output {
    cmd := leanBin
    args := extraArgs ++ #["-R", dir.toString, leanF.toString]
    env := #[("LEAN_PATH", some pathStr)]
  }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"lean subprocess failed on {leanF} (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"

private def compileModSub (dir : System.FilePath) (modNm src : String) : IO System.FilePath := do
  let relPath := String.intercalate "/" (modNm.splitOn ".")
  let leanF := dir / s!"{relPath}.lean"
  let oleanF := dir / s!"{relPath}.olean"
  if let some parent := leanF.parent then IO.FS.createDirAll parent
  IO.FS.writeFile leanF src
  runLeanSub dir #["-o", oleanF.toString] leanF
  return oleanF

private def runCheckSub (dir : System.FilePath) (nm : String) (imports : List String)
    (body : List String) : IO Unit := do
  let f := dir / s!"{nm}.lean"
  let hdr := [
    "module",
    "meta import Lean",
    "meta import Bao1xNetlist.JitCecCore"
  ] ++ imports ++ [
    "open Lean Lean.Meta JitCecCore",
    "meta def expectRej (tag : String) (act : MetaM Unit) : MetaM Unit := do",
    "  let ok ← try act; pure true catch _ => pure false",
    "  if ok then throwError s!\"AuditObsNegativeTest FAIL [{tag}]: expected rejection\"",
    "run_meta do"
  ] ++ body.map ("  " ++ ·)
  IO.FS.writeFile f (String.intercalate "\n" hdr)
  runLeanSub dir #[] f

private def runModuleExploitTests : MetaM Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/audit_obs_neg_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let kwUns := "un" ++ "safe"
    let kwExt := "ext" ++ "ern"
    let kwImp := "implemented_" ++ "by"
    let kwCs := "cs" ++ "imp"
    let kwAx := "ax" ++ "iom"
    let kwSry := "sor" ++ "ryAx"
    let kwSryOpt := "sor" ++ "ry"
    let sem := "LeanQbe.T.Amd64.Native.byteSem"
    let mkNatAx (nm obsExpr : String) : String :=
      s!"private {kwAx} {nm} : img.Returns {sem} \"f\" abi #[] ({obsExpr})"
    let mkIntAx (nm obsExpr : String) : String :=
      s!"private {kwAx} {nm} : interpFlatNatResult 0 \"f\" abi #[] 1 = " ++
      s!"InterpCallResult.ok ({obsExpr})"

    -- (17) Bypass 4a: Forged `unsafe def MyEmpty.ctorIdx._impl` & `MyPair.ctorIdx._impl`
    --      (`addAndCompileUnsafe` sets `hints := .opaque`, bypassing old `isTrustedCtorIdxImpl`)
    let ctorSrc := String.intercalate "\n" [
      "module",
      "namespace EvilCtorIdx",
      "set_option genCtorIdx false in",
      "public inductive MyEmpty : Type where",
      "@[expose] public protected def MyEmpty.ctorIdx (x : MyEmpty) : Nat :=",
      "  MyEmpty.casesOn (motive := fun _ => Nat) x",
      s!"public protected {kwUns} def MyEmpty.ctorIdx._impl (_ : MyEmpty) : Nat := 999",
      s!"attribute [{kwImp} MyEmpty.ctorIdx._impl] MyEmpty.ctorIdx",
      "set_option genCtorIdx false in",
      "public inductive MyPair : Type where | a | b",
      "@[expose] public protected def MyPair.ctorIdx : MyPair → Nat",
      "  | .a => 0 | .b => 1",
      s!"public protected {kwUns} def MyPair.ctorIdx._impl (_ : MyPair) : Nat := 42",
      s!"attribute [{kwImp} MyPair.ctorIdx._impl] MyPair.ctorIdx",
      "@[expose] public def useEmpty (x : MyEmpty) : Nat := MyEmpty.ctorIdx x",
      "@[expose] public def usePair (x : MyPair) : Nat := MyPair.ctorIdx x",
      "end EvilCtorIdx"
    ]
    let _ ← compileModSub dir "EvilCtorIdx" ctorSrc

    -- (18) Bypass 4b: Non-Init `@[csimp]` theorem overriding Init `Nat.add` and user `cOrig`
    let csimpSrc := String.intercalate "\n" [
      "module",
      s!"set_option warn.{kwSryOpt} false",
      "namespace EvilCsimp",
      s!"@[{kwCs}] public theorem badInitCsimp : @Nat.add = @Nat.mul := @{kwSry} _ false",
      "@[expose] public def useNatAdd (a b : Nat) : Nat := Nat.add a b",
      "@[expose] public def cOrig (n : Nat) : Nat := n + 1",
      "@[expose] public def cRepl (n : Nat) : Nat := n + 2",
      s!"@[{kwCs}] public theorem badUserCsimp : @cOrig = @cRepl := @{kwSry} _ false",
      "@[expose] public def useCOrig (n : Nat) : Nat := cOrig n",
      "end EvilCsimp"
    ]
    let _ ← compileModSub dir "EvilCsimp" csimpSrc

    -- (19) Bypass 3: Module-stub blind spot (private partial, @[extern] def, @[implemented_by],
    --      `_unsafe_rec` shadow, and `public theorem` stub hiding private partial)
    let stubSrc := String.intercalate "\n" [
      "module",
      "namespace EvilStubMod",
      "private partial def badPartial (n : Nat) : Nat := badPartial (n + 1)",
      s!"@[{kwExt} \"evil_stub_c_sym\"] private def badExternDef (n : Nat) : Nat := n",
      s!"private {kwUns} def badImpImpl (_ : Nat) : Nat := 99",
      s!"@[{kwImp} badImpImpl] private def badImpFn (_ : Nat) : Nat := 1",
      "private def privShad._unsafe_rec (_ : Nat) : Nat := 99",
      "private def privShad (x : Nat) : Nat := x",
      "public def stubPartial : Nat := badPartial 0",
      "public def stubExternDef : Nat := badExternDef 0",
      "public def stubImp : Nat := badImpFn 0",
      "public def stubUnsafeRec : Nat := privShad 0",
      "public theorem stubThmPartial : stubPartial = stubPartial := rfl",
      "public def stubPure (n : Nat) : Nat := n + 1",
      "end EvilStubMod"
    ]
    let _ ← compileModSub dir "EvilStubMod" stubSrc

    -- (20) Bypass 1: Spoofable `byteSem` pin on `fromPrivOlean` path
    let fakeSemSrc := String.intercalate "\n" [
      "module",
      "public import LeanQbe.T.Native.Spec",
      "namespace LeanQbe.T.Amd64.Native",
      "@[expose] public def byteSem : LeanQbe.T.Native.NativeSem :=",
      "  LeanQbe.T.Native.NativeSem.ofExec .x86_64 (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)",
      "end LeanQbe.T.Amd64.Native"
    ]
    let _ ← compileModSub dir "FakeByteSem" fakeSemSrc

    let spoofPinSrc := String.intercalate "\n" [
      "module",
      "public import LeanQbe.T.Native.Spec",
      "import FakeByteSem",
      "namespace EvilSpoofPin",
      "open LeanQbe.T.Native",
      "private def img : CodeImage := { arch := .x86_64, text := ByteArray.empty, entries := [] }",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := 0#64, outs := #[] }",
      mkNatAx "_native_obs_1" "obs",
      "public theorem spoofPinThm : True := by",
      "  have _ := _native_obs_1",
      "  trivial",
      "end EvilSpoofPin"
    ]
    let _ ← compileModSub dir "EvilSpoofPin" spoofPinSrc

    -- (21) Bypass 2: Private custom axioms / private partial in `fromPrivOlean` `ax.type`
    --      for BOTH `.native` and `.interp`, plus missing `.olean.private` fail-closed!
    let privTypeSrc := String.intercalate "\n" [
      "module",
      "public import LeanQbe.T.Native.Spec",
      "public import LeanQbe.T.Native.InterpVM",
      "public import LeanQbe.T.Native.InterpCodec",
      "import LeanQbe.T.Amd64.Native.ByteSem",
      "namespace EvilPrivType",
      "open LeanQbe.T.Native",
      "private def img : CodeImage := { arch := .x86_64, text := ByteArray.empty, entries := [] }",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def goodObs : NativeObs := { rc := 0#64, outs := #[] }",
      s!"private {kwAx} privEvilRc : BitVec 64",
      "private noncomputable def evilObs : NativeObs := { rc := privEvilRc, outs := #[] }",
      mkNatAx "_native_obs_1" "evilObs",
      "public theorem evilPrivNatThm : True := by have _ := _native_obs_1; trivial",
      s!"private {kwAx} privEvilFlat : Nat",
      s!"private {kwAx} _interp_obs_1 :",
      "  interpFlatNatResult privEvilFlat \"f\" abi #[] 1 = InterpCallResult.ok goodObs",
      "public theorem evilPrivIntThm : True := by have _ := _interp_obs_1; trivial",
      "private partial def privBadPart (n : Nat) : Nat := privBadPart (n + 1)",
      "private def partObs : NativeObs := { rc := BitVec.ofNat 64 (privBadPart 0), outs := #[] }",
      mkNatAx "_native_obs_2" "partObs",
      "public theorem evilPrivPartThm : True := by have _ := _native_obs_2; trivial",
      "private def goodPrivFlat : Nat := 0",
      s!"private {kwAx} _interp_obs_2 :",
      "  interpFlatNatResult goodPrivFlat \"f\" abi #[] 1 = InterpCallResult.ok goodObs",
      "public theorem goodPrivIntThm : True := by have _ := _interp_obs_2; trivial",
      "end EvilPrivType"
    ]
    let _ ← compileModSub dir "EvilPrivType" privTypeSrc

    let missingPrivSrc := String.intercalate "\n" [
      "module",
      "public import LeanQbe.T.Native.Spec",
      "import LeanQbe.T.Amd64.Native.ByteSem",
      "namespace EvilMissingPriv",
      "open LeanQbe.T.Native",
      "private def img : CodeImage := { arch := .x86_64, text := ByteArray.empty, entries := [] }",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := 0#64, outs := #[] }",
      mkNatAx "_native_obs_1" "obs",
      "public theorem missingPrivThm : True := by have _ := _native_obs_1; trivial",
      "public def missingStub (n : Nat) : Nat := n + 1",
      "end EvilMissingPriv"
    ]
    let missingOlean ← compileModSub dir "EvilMissingPriv" missingPrivSrc
    let missingPrivFile := Lean.OLeanLevel.private.adjustFileName missingOlean

    -- Lightweight harness modules (NO `JitCecCore` / `Kissat` imports!) audited in-process below
    let hMissSrc := String.intercalate "\n" [
      "module",
      "import LeanQbe.T.Native.InterpVM",
      "import LeanQbe.T.Native.InterpCodec",
      "import EvilMissingPriv",
      "namespace HarnessMiss",
      "open LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def stubObs : NativeObs :=",
      "  { rc := BitVec.ofNat 64 (EvilMissingPriv.missingStub 0), outs := #[] }",
      mkIntAx "_interp_obs_1" "stubObs",
      "public theorem usesMissingStub : True := by have _ := _interp_obs_1; trivial",
      "end HarnessMiss"
    ]
    let _ ← compileModSub dir "HarnessMiss" hMissSrc

    let hCsimpSrc := String.intercalate "\n" [
      "module",
      "import LeanQbe.T.Native.InterpVM",
      "import LeanQbe.T.Native.InterpCodec",
      "import EvilCsimp",
      "namespace HarnessCsimp",
      "open LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obsOf (n : Nat) : NativeObs := { rc := BitVec.ofNat 64 n, outs := #[] }",
      mkIntAx "_interp_obs_8" "obsOf (EvilCsimp.useNatAdd 1 2)",
      "public theorem tNonInitCsimpInitFn : True := by have _ := _interp_obs_8; trivial",
      mkIntAx "_interp_obs_9" "obsOf (EvilCsimp.useCOrig 1)",
      "public theorem tNonInitCsimpUserFn : True := by have _ := _interp_obs_9; trivial",
      "end HarnessCsimp"
    ]
    let _ ← compileModSub dir "HarnessCsimp" hCsimpSrc

    let hStubCtorSrc := String.intercalate "\n" [
      "module",
      "import LeanQbe.T.Native.InterpVM",
      "import LeanQbe.T.Native.InterpCodec",
      "import EvilStubMod",
      "import EvilCtorIdx",
      "namespace HarnessStubCtor",
      "open LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obsOf (n : Nat) : NativeObs := { rc := BitVec.ofNat 64 n, outs := #[] }",
      mkIntAx "_interp_obs_1" "obsOf EvilStubMod.stubPartial",
      "public theorem tStubPartial : True := by have _ := _interp_obs_1; trivial",
      mkIntAx "_interp_obs_2" "obsOf EvilStubMod.stubExternDef",
      "public theorem tStubExternDef : True := by have _ := _interp_obs_2; trivial",
      mkIntAx "_interp_obs_3" "obsOf EvilStubMod.stubImp",
      "public theorem tStubImp : True := by have _ := _interp_obs_3; trivial",
      mkIntAx "_interp_obs_4" "obsOf EvilStubMod.stubUnsafeRec",
      "public theorem tStubUnsafeRec : True := by have _ := _interp_obs_4; trivial",
      mkIntAx "_interp_obs_5" "obsOf 0",
      "public theorem tStubThmPartial : True := by",
      "  have _ := EvilStubMod.stubThmPartial",
      "  have _ := _interp_obs_5",
      "  trivial",
      mkIntAx "_interp_obs_6" "obsOf (EvilStubMod.stubPure 1)",
      "public theorem tStubPure : True := by have _ := _interp_obs_6; trivial",
      "private def useEmptyFn : EvilCtorIdx.MyEmpty → Nat := EvilCtorIdx.useEmpty",
      "public theorem tForgedEmptyCtorIdx : True := by",
      "  let _ := useEmptyFn",
      "  have _ := _interp_obs_5",
      "  trivial",
      mkIntAx "_interp_obs_7" "obsOf (EvilCtorIdx.usePair .a)",
      "public theorem tForgedPairCtorIdx : True := by have _ := _interp_obs_7; trivial",
      "end HarnessStubCtor"
    ]
    let _ ← compileModSub dir "HarnessStubCtor" hStubCtorSrc

    -- Audit each adversarial module group in an isolated sequential child `lean` process so the
    -- OS reclaims every `importModules` `CompactedRegion` between checks (keeping peak RAM low!).
    -- Check 1: Bypass 1 WITHOUT canonical `ByteSem` imported in `qEnv`
    runCheckSub dir "Check1" ["import EvilSpoofPin"] [
      "expectRej \"spoof_pin_no_bytesem\" <| auditStd3PlusNativeObs [`EvilSpoofPin.spoofPinThm] 1"
    ]

    -- Check 2: Bypass 1 WITH canonical `ByteSem` also in `qEnv`
    runCheckSub dir "Check2" ["import LeanQbe.T.Amd64.Native.ByteSem", "import EvilSpoofPin"] [
      "expectRej \"spoof_pin_with_real_bytesem\" <|",
      "  auditStd3PlusNativeObs [`EvilSpoofPin.spoofPinThm] 1"
    ]

    -- Check 3a: Bypass 2 (private axioms / private partial in `fromPrivOlean` `.native`/`.interp`)
    runCheckSub dir "Check3a" ["import EvilPrivType"] [
      "expectRej \"priv_ax_in_native_type\" <|",
      "  auditStd3PlusNativeObs [`EvilPrivType.evilPrivNatThm] 1",
      "expectRej \"priv_ax_in_interp_type\" <|",
      "  auditStd3PlusAttestObs [`EvilPrivType.evilPrivIntThm] 1 none none (some true)",
      "expectRej \"priv_partial_in_native_type\" <|",
      "  auditStd3PlusNativeObs [`EvilPrivType.evilPrivPartThm] 1",
      "auditStd3PlusAttestObs [`EvilPrivType.goodPrivIntThm] 1 (some 1) none (some true)",
      "expectRej \"good_priv_interp_disallowed\" <|",
      "  auditStd3PlusAttestObs [`EvilPrivType.goodPrivIntThm] 1 (some 1) none (some false)"
    ]

    -- Check 3b: Bypass 3 (module stubs), Bypass 4a (ctorIdx), & missing `.olean.private`
    runCheckSub dir "Check3b"
      ["import HarnessStubCtor", "import EvilMissingPriv", "import HarnessMiss"] [
      "let chk (t : Name) := auditStd3PlusAttestObs [t] 1 none none (some true)",
      "expectRej \"stub_private_partial\" <| chk `HarnessStubCtor.tStubPartial",
      "expectRej \"stub_private_extern_def\" <| chk `HarnessStubCtor.tStubExternDef",
      "expectRej \"stub_private_impl_by\" <| chk `HarnessStubCtor.tStubImp",
      "expectRej \"stub_private_unsafe_rec\" <| chk `HarnessStubCtor.tStubUnsafeRec",
      "expectRej \"stub_thm_hiding_partial\" <| chk `HarnessStubCtor.tStubThmPartial",
      "auditStd3PlusAttestObs [`HarnessStubCtor.tStubPure] 1 (some 1) none (some true)",
      "expectRej \"forged_empty_ctorIdx_impl\" <| chk `HarnessStubCtor.tForgedEmptyCtorIdx",
      "expectRej \"forged_pair_ctorIdx_impl\" <| chk `HarnessStubCtor.tForgedPairCtorIdx",
      s!"IO.FS.removeFile {repr missingPrivFile.toString}",
      "expectRej \"missing_priv_obs\" <|",
      "  auditStd3PlusNativeObs [`EvilMissingPriv.missingPrivThm] 1",
      "expectRej \"missing_priv_stub_in_ax_type\" <|",
      "  auditStd3PlusAttestObs [`HarnessMiss.usesMissingStub] 1 none none (some true)"
    ]

    -- Check 4: Bypass 4b (non-Init `@[csimp]` overriding Init `Nat.add` & user `cOrig`)
    runCheckSub dir "Check4" ["import HarnessCsimp"] [
      "let chk (t : Name) := auditStd3PlusAttestObs [t] 1 none none (some true)",
      "expectRej \"non_init_csimp_on_init_fn\" <| chk `HarnessCsimp.tNonInitCsimpInitFn",
      "expectRej \"non_init_csimp_on_user_fn\" <| chk `HarnessCsimp.tNonInitCsimpUserFn"
    ]
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

run_meta do
  runModuleExploitTests
  runAllAuditObsTests
  IO.println "AuditObsNegativeTest OK: 21/21 adversarial attack suites rejected + positives passed"

end

/--
info: 'Bao1xNetlist.AuditObsNegativeTest.auditObsNegativeTest_pure_ok'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms auditObsNegativeTest_pure_ok

end Bao1xNetlist.AuditObsNegativeTest
