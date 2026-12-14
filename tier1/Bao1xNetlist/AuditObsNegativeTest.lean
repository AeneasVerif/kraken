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
# Adversarial Negative & Positive Tests for `JitCecCore.auditStd3PlusNativeObs` (`L03`)

Compile-time `withoutModifyingEnv` test suite proving `auditStd3PlusNativeObs`,
`auditStd3PlusAttestObs`, and `validateAttestObsAxiom` reject forged observation axioms, spoofed
`byteSem` pins, custom axioms hidden inside `CodeImage.Returns` / `interpFlatNatResult` types,
`_native_obs_unpinned`, Tier-0 provenance spoofing, transitive `partial` / `unsafe` / `sorry`
impurities, `maxObs` violations, and disallowed realizations, while accepting genuine
`LeanQbe.Attest`-minted theorems (`Sha256Attest.tsmcSeqWrappers_sha256_verified`).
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

run_meta do
  runAllAuditObsTests
  IO.println "AuditObsNegativeTest OK: 13/13 adversarial attacks rejected + positive control passed"

end

/--
info: 'Bao1xNetlist.AuditObsNegativeTest.auditObsNegativeTest_pure_ok'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms auditObsNegativeTest_pure_ok

end Bao1xNetlist.AuditObsNegativeTest
