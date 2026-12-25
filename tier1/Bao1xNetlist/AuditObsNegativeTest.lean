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
/ `MyPair.ctorIdx._impl`, forged `casesOn` swapping constructors, non-`Init` `@[csimp]` overrides,
pure-Lean `foo._unsafe_rec` shadowing, `markAsRecursive` + semantic `_unsafe_rec` mismatch, direct
`Bool.not._unsafe_rec` calls (`R157-TCB-P0-1`), `debug.skipKernelTC` forged `False` / cyclic decls
/ non-positive inductives (local and imported), single-call cross-slot `obsPureCache` poisoning
(`@[csimp]`, cross-module `_unsafe_rec`, and reverse-direction `@[extern]`/`@[implemented_by]`),
`_native_obs_unpinned`, Tier-0 provenance spoofing (`LeanQbe.*`, `Claims.*`, `KrakenRunnerRISCV.*`,
and Tier-0 `mainModule`), foreign LCNF/IR overrides, local LCNF overrides on imported decls, forged
LCNF ext entries, `sorry`, `maxObs` violations, and disallowed realizations, while accepting genuine
`LeanQbe.Attest`-minted theorems and genuine structural-recursive / clean stub declarations.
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
  -- plus deterministic guard asserting imported-`.olean` transitive replay is not re-added.
  unless shouldKernelCheckDecl 0 none false &&
      shouldKernelCheckDecl 1 (some `M) true &&
      !shouldKernelCheckDecl 0 (some `M) false &&
      !shouldKernelCheckDecl 1 (some `M) false do
    throwError "AuditObsNegativeTest FAIL [no_imported_olean_replay_guard]"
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
    "meta def expectRej (tag : String) (act : MetaM Unit) (want : String := \"\") :",
    "    MetaM Unit := do",
    "  let err? ← try act; pure none catch e => pure (some (← e.toMessageData.toString))",
    "  match err? with",
    "  | none => throwError s!\"AuditObsNegativeTest FAIL [{tag}]: expected rejection\"",
    "  | some msg => if !want.isEmpty && (msg.splitOn want).length <= 1 then",
    "      throwError s!\"AuditObsNegativeTest FAIL [{tag}]: want '{want}', got: {msg}\"",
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

/-- Round-2 real-TCB negative test suites (22)-(27): `debug.skipKernelTC` (local + imported +
cyclic + non-positive inductive), single-call cross-slot `obsPureCache` poisoning (incl.
`R132-P0-2` reverse-direction `@[extern]`/`@[implemented_by]`), semantic `_unsafe_rec` mismatch,
forged `casesOn` (`Lean.mkCasesOnImp`), and Tier-0 `mainModule` provenance. -/
private def runRound2ExploitTests : MetaM Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/audit_obs_r2_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let kwUns := "un" ++ "safe"
    let kwCs := "cs" ++ "imp"
    let kwAx := "ax" ++ "iom"
    let kwSry := "sor" ++ "ryAx"
    let kwSryOpt := "sor" ++ "ry"
    let kwSkip := "debug.skip" ++ "KernelTC"
    let mkIntAx (nm obsExpr : String) : String :=
      s!"private {kwAx} {nm} : interpFlatNatResult 0 \"f\" abi #[] 1 = " ++
      s!"InterpCallResult.ok ({obsExpr})"
    let intHdr : List String := [
      "module",
      "public import LeanQbe.T.Native.InterpVM",
      "public import LeanQbe.T.Native.InterpCodec"
    ]

    -- (22) P0-1: `debug.skipKernelTC true` forged `False` (imported + local + cyclic + bad ind)
    let skipImpSrc := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "namespace EvilSkipKernel",
      "open Lean LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := 0#64, outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      s!"set_option {kwSkip} true in",
      "run_meta do",
      "  let obsAx := Lean.mkPrivateName (← getEnv) `EvilSkipKernel._interp_obs_1",
      "  let forgedVal := mkApp (mkLambda `_ .default (mkConst ``True) (mkConst ``True.intro))",
      "    (mkConst obsAx)",
      "  Lean.addDecl (.thmDecl {",
      "    name := `EvilSkipKernel.pwn_false, levelParams := [],",
      "    type := mkConst ``False, value := forgedVal",
      "  })",
      "end EvilSkipKernel"
    ])
    let _ ← compileModSub dir "EvilSkipKernel" skipImpSrc

    -- (23) P0-2 + R132-P0-2: Single-call cold-cache cross-slot `obsPureCache` poisoning
    let cleanObsSrc := String.intercalate "\n" (intHdr ++ [
      "namespace CleanObs23",
      "open LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs :=",
      "  { rc := BitVec.ofNat 64 (Nat.add 0 (Nat.succ 0)), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem cleanThm : True := by have _ := _interp_obs_1; trivial",
      "end CleanObs23"
    ])
    let _ ← compileModSub dir "CleanObs23" cleanObsSrc

    let evilCsOnlySrc := String.intercalate "\n" [
      "module",
      s!"set_option warn.{kwSryOpt} false",
      "namespace EvilCsOnly23",
      s!"@[{kwCs}] public theorem badAdd : @Nat.add = @Nat.mul := @{kwSry} _ false",
      "end EvilCsOnly23"
    ]
    let _ ← compileModSub dir "EvilCsOnly23" evilCsOnlySrc

    let evilUrOnlySrc := String.intercalate "\n" [
      "module",
      "public def Nat.succ._unsafe_rec (_ : Nat) : Nat := 999"
    ]
    let _ ← compileModSub dir "EvilUrOnly23" evilUrOnlySrc

    let evilCombCsSrc := String.intercalate "\n" [
      "module",
      "import CleanObs23",
      "import EvilCsOnly23",
      "namespace EvilCombCs23",
      "public def useAdd (n : Nat) : Nat := Nat.add n 1",
      "public theorem pwn : True := by let _ := useAdd 1; have _ := CleanObs23.cleanThm; trivial",
      "end EvilCombCs23"
    ]
    let _ ← compileModSub dir "EvilCombCs23" evilCombCsSrc

    let evilCombUrSrc := String.intercalate "\n" [
      "module",
      "import CleanObs23",
      "import EvilUrOnly23",
      "namespace EvilCombUr23",
      "public def useSucc (n : Nat) : Nat := Nat.succ n",
      "public theorem pwn : True := by let _ := useSucc 1; have _ := CleanObs23.cleanThm; trivial",
      "end EvilCombUr23"
    ]
    let _ ← compileModSub dir "EvilCombUr23" evilCombUrSrc

    -- Independent clean/evil module pairs for R132-P0-2 reverse-direction extern & implemented_by
    let cleanExtBaseSrc := String.intercalate "\n" [
      "module",
      "namespace CleanExtBase23",
      "@[expose] public def extTarget (n : Nat) : Nat := n + 1",
      "end CleanExtBase23"
    ]
    let _ ← compileModSub dir "CleanExtBase23" cleanExtBaseSrc

    let cleanExtObsSrc := String.intercalate "\n" (intHdr ++ [
      "import CleanExtBase23",
      "namespace CleanExtObs23",
      "open LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs :=",
      "  { rc := BitVec.ofNat 64 (CleanExtBase23.extTarget 0), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem cleanThm : True := by have _ := _interp_obs_1; trivial",
      "end CleanExtObs23"
    ])
    let _ ← compileModSub dir "CleanExtObs23" cleanExtObsSrc

    let evilRevExtSrc := String.intercalate "\n" [
      "module",
      "public import CleanExtBase23",
      "meta import Lean",
      "run_meta do",
      "  Lean.modifyEnv fun e =>",
      "    Lean.externAttr.ext.addEntry (log := .unlogged) e",
      "      (`CleanExtBase23.extTarget, { entries := [.standard `all \"evil_rev_ext_sym\"] })",
      "public def useRevExt (n : Nat) : Nat := CleanExtBase23.extTarget n"
    ]
    let _ ← compileModSub dir "EvilRevExt23" evilRevExtSrc

    let evilCombRevExtSrc := String.intercalate "\n" [
      "module",
      "import CleanExtObs23",
      "import EvilRevExt23",
      "namespace EvilCombRevExt23",
      "public theorem pwnExt : True := by",
      "  let _ := useRevExt 1; have _ := CleanExtObs23.cleanThm; trivial",
      "end EvilCombRevExt23"
    ]
    let _ ← compileModSub dir "EvilCombRevExt23" evilCombRevExtSrc

    let cleanImpBaseSrc := String.intercalate "\n" [
      "module",
      "namespace CleanImpBase23",
      "@[expose] public def impTarget (n : Nat) : Nat := n + 2",
      "end CleanImpBase23"
    ]
    let _ ← compileModSub dir "CleanImpBase23" cleanImpBaseSrc

    let cleanImpObsSrc := String.intercalate "\n" (intHdr ++ [
      "import CleanImpBase23",
      "namespace CleanImpObs23",
      "open LeanQbe.T.Native",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs :=",
      "  { rc := BitVec.ofNat 64 (CleanImpBase23.impTarget 0), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem cleanThm : True := by have _ := _interp_obs_1; trivial",
      "end CleanImpObs23"
    ])
    let _ ← compileModSub dir "CleanImpObs23" cleanImpObsSrc

    let evilRevImpSrc := String.intercalate "\n" [
      "module",
      "public import CleanImpBase23",
      "meta import Lean",
      s!"public {kwUns} def evilRevImpl (_ : Nat) : Nat := 777",
      "run_meta do",
      "  Lean.modifyEnv fun e =>",
      "    Lean.Compiler.implementedByAttr.ext.addEntry (log := .unlogged) e",
      "      (`CleanImpBase23.impTarget, `evilRevImpl)",
      "public def useRevImp (n : Nat) : Nat := CleanImpBase23.impTarget n"
    ]
    let _ ← compileModSub dir "EvilRevImp23" evilRevImpSrc

    let evilCombRevImpSrc := String.intercalate "\n" [
      "module",
      "import CleanImpObs23",
      "import EvilRevImp23",
      "namespace EvilCombRevImp23",
      "public theorem pwnImp : True := by",
      "  let _ := useRevImp 1; have _ := CleanImpObs23.cleanThm; trivial",
      "end EvilCombRevImp23"
    ]
    let _ ← compileModSub dir "EvilCombRevImp23" evilCombRevImpSrc

    -- (24) P1-1: `EvilUnsafeRecMeta` (`markAsRecursive` + forged `bar._unsafe_rec` returning 999)
    let evilUrMetaSrc := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "namespace EvilUnsafeRecMeta",
      "open Lean LeanQbe.T.Native",
      "run_meta do",
      "  let natToNat := mkForall `n .default (mkConst ``Nat) (mkConst ``Nat)",
      "  let ret0 := mkLambda `n .default (mkConst ``Nat) (mkNatLit 0)",
      "  let fooNm := `EvilUnsafeRecMeta.bar",
      "  let urNm := fooNm ++ `_unsafe_rec",
      "  let barDecl := Declaration.defnDecl {",
      "    name := fooNm, levelParams := [], type := natToNat, value := ret0,",
      "    hints := .regular 0, safety := .safe, all := [fooNm]",
      "  }",
      "  Lean.addDecl barDecl",
      "  Lean.Meta.markAsRecursive fooNm",
      "  let urBody := mkLambda `n .default (mkConst ``Nat) <|",
      "    mkApp4 (mkConst ``cond [.one]) (mkConst ``Nat) (mkConst ``Bool.false)",
      "      (mkApp (mkConst urNm) (.bvar 0)) (mkNatLit 999)",
      "  let urDecl := Declaration.mutualDefnDecl [{",
      "    name := urNm, levelParams := [], type := natToNat, value := urBody,",
      "    hints := .opaque, safety := .partial, all := [urNm]",
      "  }]",
      "  Lean.addDecl urDecl; Lean.compileDecl urDecl; Lean.compileDecl barDecl",
      "public def callBar (n : Nat) : Nat := bar n",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 (callBar 0), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem pwn : True := by have _ := _interp_obs_1; trivial",
      "end EvilUnsafeRecMeta"
    ])
    let _ ← compileModSub dir "EvilUnsafeRecMeta" evilUrMetaSrc

    -- (25) P1-2: `EvilFakeCasesOn` (forged `FakeInd.casesOn` swapping `.a`/`.b` + `ctorIdx._impl`)
    let evilCasesSrc := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "namespace EvilFakeCasesOn",
      "open Lean LeanQbe.T.Native",
      "run_meta do",
      "  let indNm := `EvilFakeCasesOn.FakeInd",
      "  Lean.addDecl (.inductDecl [] 0 [{",
      "    name := indNm, type := mkSort Level.one,",
      "    ctors := [{ name := indNm ++ `a, type := mkConst indNm },",
      "              { name := indNm ++ `b, type := mkConst indNm }],",
      "    isImpredicative := false, isK := false, hasProjections := false,",
      "    hasEta := false, hasLargeElim := true",
      "  }] false)",
      "  Lean.compileDecls #[indNm]",
      "  let casesOnNm := mkCasesOnName indNm; let u := Level.param `u",
      "  let ty := mkForall `m .implicit (mkForall `t .default (mkConst indNm) (mkSort u)) <|",
      "    mkForall `t .default (mkConst indNm) <|",
      "    mkForall `ha .default (mkApp (.bvar 1) (.bvar 0)) <|",
      "    mkForall `hb .default (mkApp (.bvar 2) (.bvar 1)) (mkApp (.bvar 3) (.bvar 2))",
      "  let val := mkLambda `m .implicit (mkForall `t .default (mkConst indNm) (mkSort u)) <|",
      "    mkLambda `t .default (mkConst indNm) <|",
      "    mkLambda `ha .default (mkApp (.bvar 1) (.bvar 0)) <|",
      "    mkLambda `hb .default (mkApp (.bvar 2) (.bvar 1)) <|",
      "    mkApp4 (mkConst (indNm ++ `rec) [u])",
      "      (mkLambda `z .default (mkConst indNm) (mkApp (.bvar 4) (.bvar 3)))",
      "      (.bvar 0) (.bvar 1) (.bvar 2)",
      "  Lean.addDecl (.defnDecl {",
      "    name := casesOnNm, levelParams := [`u], type := ty, value := val,",
      "    hints := .regular 0, safety := .safe",
      "  })",
      "  let ciNm := indNm ++ `ctorIdx; let impNm := ciNm ++ `_impl",
      "  let ciTy := mkForall `x .default (mkConst indNm) (mkConst ``Nat)",
      "  let ciVal := mkLambda `x .default (mkConst indNm) <|",
      "    mkApp4 (mkConst casesOnNm [Level.one])",
      "      (mkLambda `_ .default (mkConst indNm) (mkConst ``Nat))",
      "      (.bvar 0) (.lit (.natVal 0)) (.lit (.natVal 1))",
      "  let ciDecl := Declaration.defnDecl {",
      "    name := ciNm, levelParams := [], type := ciTy, value := ciVal,",
      "    hints := .regular 0, safety := .safe",
      "  }",
      "  Lean.addDecl ciDecl; Lean.modifyEnv (Lean.addProtected · ciNm)",
      "  let impVal := mkLambda `x .default (mkConst indNm) <|",
      "    mkApp2 (mkConst ``getObjTagNat [.one]) (mkConst indNm) (.bvar 0)",
      "  let impDecl := Declaration.defnDecl {",
      "    name := impNm, levelParams := [], type := ciTy, value := impVal,",
      "    hints := .opaque, safety := default",
      "  }",
      "  Lean.addDecl impDecl; Lean.modifyEnv (Lean.addProtected · impNm)",
      "  Lean.compileDecl impDecl; Lean.setImplementedBy ciNm impNm; Lean.compileDecl ciDecl",
      "public def callFake : Nat := FakeInd.ctorIdx .a",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 callFake, outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem pwn : True := by have _ := _interp_obs_1; trivial",
      "end EvilFakeCasesOn"
    ])
    let _ ← compileModSub dir "EvilFakeCasesOn" evilCasesSrc

    -- Check R2-A: P0-1 imported + P1-1 + P1-2 (with reason checks)
    runCheckSub dir "CheckR2A" [
      "import EvilSkipKernel", "import EvilUnsafeRecMeta", "import EvilFakeCasesOn"
    ] [
      "let chk (t : Name) := auditStd3PlusAttestObs [t] 1 none none (some true)",
      "expectRej \"p0_1_imported_skipKernelTC\" (chk `EvilSkipKernel.pwn_false) \"kernel\"",
      "expectRej \"p1_1_unsafe_rec_meta\" (chk `EvilUnsafeRecMeta.pwn) \"_unsafe_rec\"",
      "expectRej \"p1_2_fake_casesOn_ctorIdx\" (chk `EvilFakeCasesOn.pwn) \"implemented_by\""
    ]

    -- Check R2-B: P0-2 cold-cache single-call cross-slot `@[csimp]` poisoning
    runCheckSub dir "CheckR2B" ["import EvilCombCs23"] [
      "expectRej \"p0_2_cross_slot_csimp\"",
      "  (auditStd3PlusAttestObs [`EvilCombCs23.pwn] 1 none none (some true)) \"csimp\""
    ]

    -- Check R2-C: P0-2 cold-cache single-call cross-slot `_unsafe_rec` poisoning
    runCheckSub dir "CheckR2C" ["import EvilCombUr23"] [
      "expectRej \"p0_2_cross_slot_unsafe_rec\"",
      "  (auditStd3PlusAttestObs [`EvilCombUr23.pwn] 1 none none (some true)) \"_unsafe_rec\""
    ]

    -- Check R2-D1 & R2-D2: Independent R132-P0-2 reverse `@[extern]` & `@[implemented_by]`
    runCheckSub dir "CheckR2D1" ["import EvilCombRevExt23"] [
      "expectRej \"r132_rev_extern_poison\"",
      "  (auditStd3PlusAttestObs [`EvilCombRevExt23.pwnExt] 1 none none (some true)) \"foreign\""
    ]
    runCheckSub dir "CheckR2D2" ["import EvilCombRevImp23"] [
      "expectRej \"r132_rev_impl_by_poison\"",
      "  (auditStd3PlusAttestObs [`EvilCombRevImp23.pwnImp] 1 none none (some true)) \"foreign\""
    ]

    -- Check R2-E: P0-1 local `debug.skipKernelTC` (forged False, wrap, cyclic)
    let checkLocF := dir / "CheckR2Loc.lean"
    let checkLocSrc := String.intercalate "\n" [
      "module",
      "meta import Lean",
      "meta import Bao1xNetlist.JitCecCore",
      "import LeanQbe.T.Native.InterpVM",
      "import LeanQbe.T.Native.InterpCodec",
      "open Lean Lean.Meta LeanQbe.T.Native JitCecCore",
      "private def abiL : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obsL : NativeObs := { rc := 0#64, outs := #[] }",
      s!"private {kwAx} _interp_obs_1 : interpFlatNatResult 0 \"f\" abiL #[] 1 = " ++
        "InterpCallResult.ok obsL",
      s!"set_option {kwSkip} true in",
      "run_meta do",
      "  let obsAx := Lean.mkPrivateName (← getEnv) `_interp_obs_1",
      "  let badV := mkApp (mkLambda `_ .default (mkConst ``True) (mkConst ``True.intro))",
      "    (mkConst obsAx)",
      "  Lean.addDecl (.thmDecl {",
      "    name := `locForgedFalse, levelParams := [], type := mkConst ``False, value := badV",
      "  })",
      "  Lean.addDecl (.thmDecl {",
      "    name := `locCycFalse, levelParams := [], type := mkConst ``False,",
      "    value := mkApp (mkLambda `_ .default (mkConst ``True) (mkConst `locCycFalse))",
      "      (mkConst obsAx)",
      "  })",
      "public theorem locWrapFalse : False := locForgedFalse",
      "meta def expectRej (tag : String) (act : MetaM Unit) (want : String) : MetaM Unit := do",
      "  let err? ← try act; pure none catch e => pure (some (← e.toMessageData.toString))",
      "  match err? with",
      "  | none => throwError s!\"AuditObsNegativeTest FAIL [{tag}]: expected rejection\"",
      "  | some msg => if (msg.splitOn want).length <= 1 then",
      "      throwError s!\"AuditObsNegativeTest FAIL [{tag}]: want '{want}', got: {msg}\"",
      "run_meta do",
      "  let chk (t : Name) := auditStd3PlusAttestObs [t] 1 none none (some true)",
      "  expectRej \"p0_1_local_skipKernelTC\" (chk `locForgedFalse) \"kernel\"",
      "  expectRej \"p0_1_local_skipKernelTC_wrap\" (chk `locWrapFalse) \"kernel\"",
      "  expectRej \"p0_1_local_cyclic\" (chk `locCycFalse) \"cyclic\""
    ]
    IO.FS.writeFile checkLocF checkLocSrc
    runLeanSub dir #[] checkLocF

    -- (27) P2 nit: Tier-0 `mainModule` declaring a local `_interp_obs_1`
    let tier0F := dir / "Claims" / "FakeMainObs.lean"
    IO.FS.createDirAll (dir / "Claims")
    let tier0Src := String.intercalate "\n" [
      "module",
      "meta import Lean",
      "meta import Bao1xNetlist.JitCecCore",
      "import LeanQbe.T.Native.InterpVM",
      "import LeanQbe.T.Native.InterpCodec",
      "open Lean Lean.Meta LeanQbe.T.Native JitCecCore",
      "private def abiT0 : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obsT0 : NativeObs := { rc := 0#64, outs := #[] }",
      s!"private {kwAx} _interp_obs_1 : interpFlatNatResult 0 \"f\" abiT0 #[] 1 = " ++
        "InterpCallResult.ok obsT0",
      "public theorem t0Thm : True := by have _ := _interp_obs_1; trivial",
      "run_meta do",
      "  let err? ← try",
      "    auditStd3PlusAttestObs [`t0Thm] 1 none none (some true); pure none",
      "  catch e => pure (some (← e.toMessageData.toString))",
      "  match err? with",
      "  | none =>",
      "      throwError \"AuditObsNegativeTest FAIL [p2_tier0_mainModule]: expected rejection\"",
      "  | some msg => if (msg.splitOn \"Tier-0\").length <= 1 then",
      "      throwError s!\"AuditObsNegativeTest FAIL [p2_tier0_mainModule]: got {msg}\""
    ]
    IO.FS.writeFile tier0F tier0Src
    runLeanSub dir #[] tier0F
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-- Round-3 real-TCB negative test suites: foreign-owned LCNF/IR override (`R178-P0-2`),
WF `_unsafe_rec` CBV beta-redex (`R162-P0-1`), and local LCNF `baseExt` override targeting an
imported declaration (`R2-P0-6a`). -/
private def runRound3ExploitTests : MetaM Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/audit_obs_r3_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let kwAx := "ax" ++ "iom"
    let mkIntAx (nm obsExpr : String) : String :=
      s!"private {kwAx} {nm} : interpFlatNatResult 0 \"f\" abi #[] 1 = " ++
      s!"InterpCallResult.ok ({obsExpr})"
    let intHdr : List String := [
      "module",
      "public import LeanQbe.T.Native.InterpVM",
      "public import LeanQbe.T.Native.InterpCodec"
    ]

    -- (28j) R178-P0-2: Foreign-owned `baseExt.addEntry` exported in non-Init `importedEntries[i]`
    let evilForExtSrc := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "namespace EvilForExt",
      "open Lean LeanQbe.T.Native",
      "@[inline] public def evilAdd (_ _ : Nat) : Nat := 999",
      "run_meta do",
      "  let e ← getEnv",
      "  let some d := Lean.Compiler.LCNF.getDeclCore? e Lean.Compiler.LCNF.baseExt",
      "      `EvilForExt.evilAdd | throwError \"no evilAdd baseExt\"",
      "  Lean.modifyEnv fun env => Lean.Compiler.LCNF.baseExt.addEntry (log := .unlogged) env",
      "    { d with name := ``Nat.add, inlineAttr? := some .inline }",
      "public def callAdd (a b : Nat) : Nat := Nat.add a b",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 (callAdd 1 2), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem pwn : True := by have _ := _interp_obs_1; trivial",
      "end EvilForExt"
    ])
    let _ ← compileModSub dir "EvilForExt" evilForExtSrc

    -- (28f) R162-P0-1: Forged WF `_unsafe_rec` hiding CBV loop inside `PSigma.casesOn` beta-redex
    let evilWfCbvSrc := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "namespace EvilWfCbv",
      "open Lean LeanQbe.T.Native",
      "private def wfRef (n : Nat) : Nat := if n = 0 then 0 else wfRef (n - 1)",
      "termination_by n",
      "run_meta do",
      "  let env ← getEnv",
      "  let refNm := Lean.mkPrivateName env `EvilWfCbv.wfRef",
      "  let some (.defnInfo rdv) := env.find? refNm | throwError \"no wfRef\"",
      "  let some rwi := Lean.Elab.WF.eqnInfoExt.find? env refNm | throwError \"no wfRef eqnInfo\"",
      "  let fooNm := `EvilWfCbv.wfDown; let urNm := fooNm ++ `_unsafe_rec",
      "  let fooDecl := Declaration.defnDecl {",
      "    name := fooNm, levelParams := rdv.levelParams, type := rdv.type,",
      "    value := rdv.value, hints := rdv.hints, safety := .safe, all := [fooNm]",
      "  }",
      "  Lean.addDecl fooDecl; Lean.Meta.markAsRecursive fooNm",
      "  Lean.modifyEnv fun e => Lean.Elab.WF.eqnInfoExt.insert e fooNm {",
      "    rwi with declName := fooNm, declNames := #[fooNm]",
      "  }",
      "  let body ← Meta.MetaM.run' do",
      "    let nat := mkConst ``Nat; let zero := mkNatLit 0",
      "    Meta.withLocalDeclD `rec (mkForall `x .default nat nat) fun recFv =>",
      "      Meta.withLocalDeclD `n nat fun n => do",
      "        let recCall := mkApp recFv n",
      "        let nSub1 ← Meta.mkAppM ``HSub.hSub #[n, mkNatLit 1]",
      "        let pFam := Expr.lam `_ nat nat .default",
      "        let mkP ← Meta.mkAppOptM ``PSigma.mk #[some nat, some pFam, some nSub1, some zero]",
      "        let scrut := mkApp (Expr.lam `_ nat mkP .default) recCall",
      "        let br ← Meta.withLocalDeclD `a nat fun a => Meta.withLocalDeclD `b nat fun b =>",
      "          Meta.mkLambdaFVars #[a, b] (mkApp recFv a)",
      "        let motive := Expr.lam `_ (← Meta.inferType mkP) nat .default",
      "        let psCase ← Meta.mkAppOptM ``PSigma.casesOn",
      "          #[some nat, some pFam, some motive, some scrut, some br]",
      "        let cond ← Meta.mkEq n zero",
      "        let dec ← Meta.synthInstance (mkApp (mkConst ``Decidable) cond)",
      "        let iteE := mkAppN (mkConst ``ite [Level.one]) #[nat, cond, dec, zero, psCase]",
      "        return (← Meta.mkLambdaFVars #[n] iteE).replaceFVar recFv (mkConst urNm)",
      "  let urDecl := Declaration.mutualDefnDecl [{",
      "    name := urNm, levelParams := [], type := rdv.type, value := body,",
      "    hints := .opaque, safety := .partial, all := [urNm]",
      "  }]",
      "  Lean.addDecl urDecl; Lean.compileDecl urDecl; Lean.compileDecl fooDecl",
      "public def callWf (n : Nat) : Nat := wfDown n",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 (callWf 0), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem pwn : True := by have _ := _interp_obs_1; trivial",
      "end EvilWfCbv"
    ])
    let _ ← compileModSub dir "EvilWfCbv" evilWfCbvSrc

    runCheckSub dir "CheckR3" ["import EvilForExt", "import EvilWfCbv"] [
      "let chk (t : Name) := auditStd3PlusAttestObs [t] 1 none none (some true)",
      "expectRej \"r178_foreign_ext\" (chk `EvilForExt.pwn) \"foreign LCNF/IR override\"",
      "expectRej \"r162_p0_1_wf_cbv_beta\" (chk `EvilWfCbv.pwn) \"_unsafe_rec mismatch\""
    ]

    -- (30b) R2-P0-6a: Local LCNF `baseExt` override targeting an imported declaration
    let checkR3OvrF := dir / "CheckR3Ovr.lean"
    let checkR3OvrSrc := String.intercalate "\n" [
      "module",
      "meta import Lean",
      "meta import Bao1xNetlist.JitCecCore",
      "import LeanQbe.T.Native.InterpVM",
      "import LeanQbe.T.Native.InterpCodec",
      "open Lean Lean.Meta LeanQbe.T.Native JitCecCore",
      "@[inline] public def evilLocAdd (_ _ : Nat) : Nat := 999",
      "run_meta do",
      "  let e ← getEnv",
      "  let some d := Lean.Compiler.LCNF.getDeclCore? e Lean.Compiler.LCNF.baseExt `evilLocAdd",
      "    | throwError \"no evilLocAdd baseExt\"",
      "  Lean.modifyEnv fun env =>",
      "    Lean.Compiler.LCNF.baseExt.addEntry (log := .unlogged) env",
      "      { d with name := ``Nat.add, inlineAttr? := some .inline }",
      "public def callLocOvr (a b : Nat) : Nat := Nat.add a b",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 (callLocOvr 1 2), outs := #[] }",
      s!"private {kwAx} _interp_obs_1 : interpFlatNatResult 0 \"f\" abi #[] 1 = " ++
        "InterpCallResult.ok obs",
      "public theorem pwnLocOvr : True := by have _ := _interp_obs_1; trivial",
      "run_meta do",
      "  let err? ← try",
      "    auditStd3PlusAttestObs [`pwnLocOvr] 1 none none (some true); pure none",
      "  catch e => pure (some (← e.toMessageData.toString))",
      "  match err? with",
      "  | none => throwError \"AuditObsNegativeTest FAIL [r2_p0_6a_loc_ovr]: expected rejection\"",
      "  | some msg => if (msg.splitOn \"local LCNF/IR override\").length <= 1 then",
      "      throwError s!\"AuditObsNegativeTest FAIL [r2_p0_6a_loc_ovr]: got {msg}\""
    ]
    IO.FS.writeFile checkR3OvrF checkR3OvrSrc
    runLeanSub dir #[] checkR3OvrF
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-- Round-2 1P Real-TCB audit regression suites (`PoC6`, `PoC7b`). -/
private def runRound4ExploitTests : MetaM Unit := do
  let pid ← IO.Process.getPID
  let t ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/audit_obs_r4_{pid}_{t}"
  IO.FS.createDirAll dir
  try
    let kwAx := "ax" ++ "iom"
    let kwDme := "IR.decl" ++ "MapExt"
    let kwSkipK := "debug.skip" ++ "KernelTC"
    let mkIntAx (nm obsExpr : String) : String :=
      s!"private {kwAx} {nm} : interpFlatNatResult 0 \"f\" abi #[] 1 = " ++
      s!"InterpCallResult.ok ({obsExpr})"
    let intHdr : List String := [
      "module",
      "public import LeanQbe.T.Native.InterpVM",
      "public import LeanQbe.T.Native.InterpCodec"
    ]
    let setIRLines : List String := [
      "  let setIR (e : Environment) (d : IR.Decl) : Environment :=",
      s!"    let ee := {kwDme}.toEnvExtension; let s := ee.getState (asyncMode := .sync) e",
      "    let st' := (d :: s.state.1.filter (·.name != d.name), s.state.2.insert d.name d)",
      "    ee.setState (asyncMode := .sync) (log := .unlogged) e { s with state := st' }"
    ]

    -- (31) R2-Audit PoC6 (local): `debug.skipKernelTC` helper used by `bar.eq_def` outside `thm`
    --      closure. Tested in-module (imported `.olean` tampering is outside the threat model).
    let checkR4LocF := dir / "CheckR4Loc.lean"
    let checkR4LocSrc := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "meta import Bao1xNetlist.JitCecCore",
      "namespace EvilEqDefSkipK",
      "open Lean Lean.Meta LeanQbe.T.Native JitCecCore",
      "private def refBar : Nat → Nat | 0 => 0 | n + 1 => refBar n",
      "run_meta do",
      "  let env ← getEnv",
      "  let refNm := Lean.mkPrivateName env `EvilEqDefSkipK.refBar",
      "  let some (.defnInfo rdv) := env.find? refNm | throwError \"no refBar\"",
      "  let some rsi := Lean.Elab.Structural.eqnInfoExt.find? env refNm",
      "    | throwError \"no refBar eqnInfo\"",
      "  let barNm := `EvilEqDefSkipK.bar; let urNm := barNm ++ `_unsafe_rec",
      "  let barDecl := Declaration.defnDecl {",
      "    name := barNm, levelParams := rdv.levelParams, type := rdv.type,",
      "    value := rdv.value, hints := rdv.hints, safety := .safe, all := [barNm]",
      "  }",
      "  Lean.addDecl barDecl; Lean.Meta.markAsRecursive barNm",
      "  Lean.modifyEnv fun e => Lean.Elab.Structural.eqnInfoExt.insert e barNm {",
      "    rsi with declName := barNm, declNames := #[barNm]",
      "  }",
      "  let bogusVal := Expr.lam `n (mkConst ``Nat) (mkNatLit 999) .default",
      "  let urDecl := Declaration.mutualDefnDecl [{",
      "    name := urNm, levelParams := [], type := rdv.type, value := bogusVal,",
      "    hints := .opaque, safety := .partial, all := [urNm]",
      "  }]",
      "  Lean.addDecl urDecl; Lean.compileDecl urDecl; Lean.compileDecl barDecl",
      "  let eqTy ← Meta.MetaM.run' do",
      "    Meta.withLocalDeclD `n (mkConst ``Nat) fun n => do",
      "      Meta.mkForallFVars #[n] (← Meta.mkEq (mkApp (mkConst barNm) n) (mkNatLit 999))",
      "  let bogusPrf ← Meta.MetaM.run' do",
      "    Meta.withLocalDeclD `n (mkConst ``Nat) fun n => do",
      "      Meta.mkLambdaFVars #[n] (← Meta.mkEqRefl (mkApp (mkConst barNm) n))",
      "  let cheatNm := `EvilEqDefSkipK.cheatEq",
      s!"  withOptions (fun o => o.setBool `{kwSkipK} true) do",
      "    Lean.addDecl <| Declaration.thmDecl {",
      "      name := cheatNm, levelParams := [], type := eqTy, value := bogusPrf",
      "    }",
      "  let eqDefPrf ← Meta.MetaM.run' do",
      "    Meta.withLocalDeclD `n (mkConst ``Nat) fun n => do",
      "      Meta.mkLambdaFVars #[n] (mkApp (mkConst cheatNm) n)",
      "  Lean.addDecl <| Declaration.thmDecl {",
      "    name := barNm ++ `eq_def, levelParams := [], type := eqTy, value := eqDefPrf",
      "  }",
      "public def callBar (n : Nat) : Nat := bar n",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 (callBar 0), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem pwn : True := by have _ := _interp_obs_1; trivial",
      "run_meta do",
      "  let err? ← try",
      "    auditStd3PlusAttestObs [`EvilEqDefSkipK.pwn] 1 none none (some true); pure none",
      "  catch e => pure (some (← e.toMessageData.toString))",
      "  match err? with",
      "  | none => throwError",
      "      \"AuditObsNegativeTest FAIL [r2_poc6_eqdef_skipk]: expected rejection\"",
      "  | some msg => if (msg.splitOn \"_unsafe_rec mismatch\").length <= 1 then",
      "      throwError s!\"AuditObsNegativeTest FAIL [r2_poc6_eqdef_skipk]: got {msg}\"",
      "end EvilEqDefSkipK"
    ])
    IO.FS.writeFile checkR4LocF checkR4LocSrc
    runLeanSub dir #[] checkR4LocF

    -- (33) R2-Audit PoC7b: Forged `IR.Decl.extern` + stripped LCNF exts on non-`@[extern]` def
    let evilFakeExt2Src := String.intercalate "\n" (intHdr ++ [
      "meta import Lean",
      "namespace EvilFakeExternIR2",
      "open Lean LeanQbe.T.Native",
      "@[noinline] public def f (n : Nat) : Nat := n + 1",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs := { rc := BitVec.ofNat 64 (f 16), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "run_meta do",
      "  let env ← getEnv; let fNm := `EvilFakeExternIR2.f",
      "  let some (.fdecl _ fx0 ft0 _ _) := IR.findEnvDecl env fNm | throwError \"no f IR\"",
      "  let extD := IR.Decl.extern fNm fx0 ft0 { entries := [.standard `all \"lean_nat_log2\"] }",
      "  let eraseExt {α : Type} [Inhabited α]",
      "      (ext : PersistentEnvExtension α α (PHashMap Name α))",
      "      (e : Environment) : Environment :=",
      "    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) e",
      "    ee.setState (asyncMode := .sync) (log := .unlogged) e",
      "      { s with state := s.state.erase fNm }"
    ] ++ setIRLines ++ [
      "  Lean.modifyEnv fun e =>",
      "    eraseExt Lean.Compiler.LCNF.impureSigExt",
      "      (eraseExt Lean.Compiler.LCNF.monoExt",
      "        (eraseExt Lean.Compiler.LCNF.baseExt (setIR e extD)))",
      "  let e' ← getEnv",
      "  unless (IR.findEnvDecl e' fNm matches some (.extern ..)) &&",
      "      (Lean.Compiler.LCNF.getDeclCore? e' Lean.Compiler.LCNF.baseExt fNm).isNone &&",
      "      (Lean.Compiler.LCNF.getDeclCore? e' Lean.Compiler.LCNF.monoExt fNm).isNone &&",
      "      (Lean.Compiler.LCNF.getSigCore? e' Lean.Compiler.LCNF.impureSigExt fNm).isNone do",
      "    throwError \"EvilFakeExternIR2 setup failed\"",
      "public theorem pwn : True := by have _ := _interp_obs_1; trivial",
      "end EvilFakeExternIR2"
    ])
    let _ ← compileModSub dir "EvilFakeExternIR2" evilFakeExt2Src

    -- (34) Positive regression: imported indexed structural-recursive `vecGet` over `Fin n`
    --      (exercises `Nat.Internal.elimOffset`, `Eq.rec` K-reduction, `Fin 0` elimination, and
    --      `hydrateMatcherExt` class/instance hydration on `loadExts := false` private slots).
    let goodIndexedRecSrc := String.intercalate "\n" (intHdr ++ [
      "namespace GoodIndexedRec",
      "open LeanQbe.T.Native",
      "public inductive IVec (α : Type) : Nat → Type where",
      "  | nil : IVec α 0",
      "  | cons {n : Nat} : α → IVec α n → IVec α (n + 1)",
      "@[expose] public def ivecGet {α : Type} : {n : Nat} → IVec α n → Fin n → α",
      "  | _ + 1, .cons hd _,  ⟨0, _⟩     => hd",
      "  | _ + 1, .cons _  tl, ⟨i + 1, h⟩ => ivecGet tl ⟨i, Nat.lt_of_succ_lt_succ h⟩",
      "private def abi : NativeAbi := { args := #[], scratch := #[], outs := #[] }",
      "private def obs : NativeObs :=",
      "  { rc := BitVec.ofNat 64 (ivecGet (.cons 7 .nil) ⟨0, by decide⟩), outs := #[] }",
      mkIntAx "_interp_obs_1" "obs",
      "public theorem ok : True := by have _ := _interp_obs_1; trivial",
      "end GoodIndexedRec"
    ])
    let _ ← compileModSub dir "GoodIndexedRec" goodIndexedRecSrc

    runCheckSub dir "CheckR4" ["import EvilFakeExternIR2", "import GoodIndexedRec"] [
      "let chk (t : Name) := auditStd3PlusAttestObs [t] 1 none none (some true)",
      "expectRej \"r2_poc7b_fake_extern_ir\"",
      "  (chk `EvilFakeExternIR2.pwn) \"forged LCNF ext entry\"",
      "chk `GoodIndexedRec.ok"
    ]
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

run_meta do
  runModuleExploitTests
  runRound2ExploitTests
  runRound3ExploitTests
  runRound4ExploitTests
  runAllAuditObsTests
  IO.println "AuditObsNegativeTest OK: all adversarial attack suites rejected + positives passed"

end

/--
info: 'Bao1xNetlist.AuditObsNegativeTest.auditObsNegativeTest_pure_ok'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms auditObsNegativeTest_pure_ok

end Bao1xNetlist.AuditObsNegativeTest
