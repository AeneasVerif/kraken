module

import Kraken.Layout
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Std3Guard
import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
meta import Kraken.Layout
meta import Lean
meta import Lean.Meta.Native
meta import LeanQbe.T.Native.Std3Guard

/-!
# Positive & Adversarial Negative Tests for `LeanQbe.T.Native.Std3Guard`

Verifies:
1. Positive cases: `#assert_std3` / `assert_std3` commands and `assert_std3` tactic accept pure
   `std3` theorems (including `Init` pure helpers `mixHash` / `System.Platform.getNumBits` /
   `String.Internal.append`, polymorphic `List.length_append`, `Classical.em`,
   `LeanQbe.T.Native.CodeImage.post_of_returns`, user `inductive` `ctorIdx` + `BEq`/`DecidableEq`,
   `ByteArray.toList` / `List.attachWith`, real
   `LeanQbe.T.Examples.Native.Collatz.collatz_callSpec`, and same-file theorems).
2. Adversarial negative cases (via `fail_if_success` and isolated `withoutModifyingEnv` checks):
   - Local hypotheses / section variables (`hasFVar`) in proof term and in expected type.
   - Unresolved expression metavariables (`hasMVar`) and level metavariables (`hasLevelMVar`).
   - `sorryAx` direct and nested 3 lemmas deep.
   - Custom axiom in proof body, in type only, and nested 3 lemmas deep (minted obs axiom).
   - Compiler-trust axioms (`Lean.ofReduceBool`, `Lean.trustCompiler`).
   - `unsafe` declaration direct and nested behind a helper, plus direct `T.ctorIdx._impl`.
   - Non-`Init` `@[implemented_by]` split-brain override direct and nested behind a theorem, plus
     forged `._impl` overrides on non-`inductive` defs, 1-ctor inductives, bogus `ctorIdx` bodies,
     and forged non-`Init` `@[implemented_by]` overrides naming `attachWithImpl`.
   - Non-`Init` `@[extern]` declaration direct and nested, plus untrusted `Init` opaque `@[extern]`.
   - Direct `Lean.Kernel.check` rejection of ill-typed `Expr` and `Kernel.isDefEq` type mismatch.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Std3GuardTest

open LeanQbe.T.Native.Std3Guard

private theorem localPureThm (a b : Nat) : a + b = b + a :=
  Nat.add_comm a b

private theorem localClassicalThm (P : Prop) : P ∨ ¬ P :=
  Classical.em P

private def localArraySum (xs : Array Nat) : Nat :=
  xs.foldl (· + ·) 0

private theorem localArraySum_empty : localArraySum #[] = 0 := rfl

private inductive SampleOp where
  | nop
  | imm (v : Nat)
  | pair (a b : UInt64)
  deriving BEq, DecidableEq, Hashable

private theorem sampleOp_ctorIdx_beq_decEq (a b : SampleOp) (h : a = b) :
    a.ctorIdx = b.ctorIdx ∧ (a == b) = true ∧ decide (a = b) = true := by
  subst h
  cases a with
  | nop => exact ⟨rfl, rfl, rfl⟩
  | imm v => exact ⟨rfl, by simp [BEq.beq, instBEqSampleOp.beq], by simp⟩
  | pair x y => exact ⟨rfl, by simp [BEq.beq, instBEqSampleOp.beq], by simp⟩

private theorem sampleOp_neq_witness :
    SampleOp.nop ≠ SampleOp.imm 7 ∧ SampleOp.nop.ctorIdx ≠ (SampleOp.imm 7).ctorIdx := by
  decide

private def localUtf8BytesLen (s : String) : Nat :=
  s.toUTF8.toList.length

private theorem localUtf8BytesLen_def (s : String) :
    localUtf8BytesLen s = s.toUTF8.toList.length := rfl

private theorem localByteArray_empty_toList :
    ByteArray.empty.toList = [] := by
  simp [ByteArray.toList, ByteArray.toList.loop]

private theorem localAttachWith_len (xs : List Nat) :
    (xs.attachWith (fun _ => True) (fun _ _ => trivial)).length = xs.length := by
  simp [List.attachWith]

private def localUnresolvedLabel (s : String) : Int64 :=
  Kraken.unresolvedLabel s

-- 1. Top-level commands: positive cases
#assert_std3 Nat.add_comm
#assert_std3 List.length_append
#assert_std3 ByteArray.toList
#assert_std3 List.attachWith
#assert_std3 Classical.em
#assert_std3 Kraken.unresolvedLabel
#assert_std3 localUnresolvedLabel
#assert_std3 LeanQbe.T.Native.CodeImage.post_of_returns
#assert_std3 LeanQbe.T.Examples.Native.Collatz.collatz_callSpec
#assert_std3 (LeanQbe.T.Examples.Native.Collatz.collatz_callSpec (6 : UInt64) (8 : UInt64))
#assert_std3 localPureThm
#assert_std3 localClassicalThm
#assert_std3 localArraySum_empty
#assert_std3 sampleOp_ctorIdx_beq_decEq
#assert_std3 sampleOp_neq_witness
#assert_std3 localUtf8BytesLen
#assert_std3 localUtf8BytesLen_def
#assert_std3 localByteArray_empty_toList
#assert_std3 localAttachWith_len
#assert_std3 (Nat.add_comm 3 5)

assert_std3 localPureThm
assert_std3 localClassicalThm
assert_std3 localArraySum_empty
assert_std3 sampleOp_ctorIdx_beq_decEq
assert_std3 sampleOp_neq_witness
assert_std3 localUtf8BytesLen_def
assert_std3 localByteArray_empty_toList
assert_std3 localAttachWith_len
assert_std3 LeanQbe.T.Examples.Native.Collatz.collatz_callSpec

-- 2. Tactic mode: positive and direct negative (`FVar` / `MVar`) checks
private theorem tacticModeChecks (n m : Nat) (hbad : False) : n + m = m + n := by
  assert_std3 Nat.add_comm
  assert_std3 localPureThm
  assert_std3 sampleOp_ctorIdx_beq_decEq
  assert_std3 LeanQbe.T.Examples.Native.Collatz.collatz_callSpec
  assert_std3 (Nat.add_comm 1 2)
  fail_if_success assert_std3 hbad
  fail_if_success assert_std3 (Nat.add_comm n m)
  fail_if_success assert_std3 (_ : True)
  have _ := hbad
  exact Nat.add_comm n m

-- 3. Exhaustive programmatic loophole tests in isolated `withoutModifyingEnv`
meta section

open Lean Elab Command Meta

private def assertTrue (tag : String) (cond : Bool) : MetaM Unit := do
  unless cond do
    throwError "Std3GuardTest FAIL [{tag}]"

private def expectReject (tag : String) (rep : Std3Report)
    (pred : Std3Report → Bool) : MetaM Unit := do
  if rep.isOk then
    throwError "Std3GuardTest FAIL [{tag}]: expected rejection, but passed"
  unless pred rep do
    throwError "Std3GuardTest FAIL [{tag}]: wrong rejection reason:\n{rep.formatErrors tag}"

private def testForgedIndCtorIdx (tag : String) (indName : Name)
    (ctorNames : List Name) (cBody impBody : Expr) : MetaM Unit :=
  withoutModifyingEnv do
    let sort1 := Expr.sort (Level.succ Level.zero)
    let indTy := Expr.const indName []
    Lean.addDecl (.inductDecl [] 0 [{
      name := indName, type := sort1,
      ctors := ctorNames.map fun cn => { name := cn, type := indTy },
      isImpredicative := false, isK := false,
      hasProjections := false, hasEta := false, hasLargeElim := true
    }] false)
    let fnTy ← mkArrow indTy (Expr.const ``Nat [])
    let cName := Name.str indName "ctorIdx"
    let impName := Name.str cName "_impl"
    let val ← withLocalDeclD `x indTy fun x => mkLambdaFVars #[x] cBody
    let impVal ← withLocalDeclD `x indTy fun x => mkLambdaFVars #[x] impBody
    Lean.addDecl (.defnDecl {
      name := cName, levelParams := [], type := fnTy,
      value := val, hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := impName, levelParams := [], type := fnTy,
      value := impVal, hints := .opaque, safety := .unsafe
    })
    Lean.modifyEnv fun env => addProtected (addProtected env cName) impName
    let env ← getEnv
    let env' ← ofExcept (Lean.Compiler.setImplementedBy env cName impName)
    setEnv env'
    let rep ← auditExprStd3 (Expr.const cName [])
    expectReject tag rep fun r => r.implementedByDecls.contains (cName, impName)

private def runAllLoopholeTests : MetaM Unit := do
  -- (A) Positive: ensureStd3Closed / checkDeclStd3 accept pure std3 proofs
  ensureStd3Closed (Expr.const ``Nat.add_comm [])
  ensureStd3ClosedOfType
    (mkApp2 (Expr.const ``Nat.add_comm []) (mkNatLit 2) (mkNatLit 3))
    (← mkEq (mkApp2 (Expr.const ``Nat.add []) (mkNatLit 2) (mkNatLit 3))
            (mkApp2 (Expr.const ``Nat.add []) (mkNatLit 3) (mkNatLit 2)))
  checkDeclStd3 ``localPureThm
  checkDeclStd3 ``localArraySum_empty
  checkDeclStd3 ``sampleOp_ctorIdx_beq_decEq
  checkDeclStd3 ``sampleOp_neq_witness
  checkDeclStd3 ``ByteArray.toList
  checkDeclStd3 ``List.attachWith
  checkDeclStd3 ``localUtf8BytesLen_def
  checkDeclStd3 ``localByteArray_empty_toList
  checkDeclStd3 ``localAttachWith_len
  checkDeclStd3 ``Kraken.unresolvedLabel
  checkDeclStd3 ``localUnresolvedLabel
  checkDeclStd3 ``LeanQbe.T.Examples.Native.Collatz.collatz_callSpec
  -- R146-P1-1: `Init` theorem stubs at `eI == 0` must still report their transitive std3 axioms
  for (tag, nm) in [("r146_local_classical_axioms", ``localClassicalThm),
      ("r146_classical_em_axioms", ``Classical.em)] do
    let repCl ← auditDeclStd3 nm
    assertTrue tag (repCl.isOk && repCl.axioms.contains ``propext &&
      repCl.axioms.contains ``Classical.choice && repCl.axioms.contains ``Quot.sound)
  ensureStd3Closed (Expr.const ``mixHash [])
  ensureStd3Closed (Expr.const ``System.Platform.getNumBits [])
  ensureStd3Closed (Expr.const ``String.Internal.append [])

  -- (B) FVar in proof term AND FVar in expectedType
  withLocalDeclD `secVar (Expr.const ``False []) fun fv => do
    let rep1 ← auditExprStd3 fv
    expectReject "fvar_in_proof" rep1 fun r => !r.fvarNames.isEmpty
  withLocalDeclD `secNat (Expr.const ``Nat []) fun fv => do
    let expTy ← mkEq fv fv
    let rep2 ← auditExprStd3 (Expr.const ``True.intro []) (some expTy)
    expectReject "fvar_in_expected_type" rep2 fun r => !r.fvarNames.isEmpty

  -- (C) Unresolved expression MVar and universe LevelMVar
  let mv ← mkFreshExprMVar (some (Expr.const ``True []))
  let repMv ← auditExprStd3 mv
  expectReject "unresolved_mvar" repMv fun r => r.hasMVar
  let lmv ← mkFreshLevelMVar
  let sortLmv := Expr.sort (.succ lmv)
  let repLmv ← auditExprStd3 sortLmv
  expectReject "unresolved_level_mvar" repLmv fun r => r.hasLevelMVar

  -- (D) Direct & 3-deep nested `sorryAx`
  let sorryNm := Name.mkSimple "sorryAx"
  let sorryTrue := mkApp2 (Expr.const sorryNm [Level.zero]) (Expr.const ``True [])
    (Expr.const ``Bool.false [])
  let repSorryDirect ← auditExprStd3 sorryTrue
  expectReject "sorry_direct" repSorryDirect fun r => r.disallowedAxioms.contains sorryNm
  withoutModifyingEnv do
    let warnOpt := Name.mkStr2 "warn" ("sor" ++ "ry")
    withOptions (fun o => o.setBool warnOpt false) do
      let l1 := `Std3Test.SorryL1
      let l2 := `Std3Test.SorryL2
      let l3 := `Std3Test.SorryL3
      let trueTy := Expr.const ``True []
      Lean.addDecl (.thmDecl {
        name := l1, levelParams := [], type := trueTy, value := sorryTrue
      })
      Lean.addDecl (.thmDecl {
        name := l2, levelParams := [], type := trueTy, value := Expr.const l1 []
      })
      Lean.addDecl (.thmDecl {
        name := l3, levelParams := [], type := trueTy, value := Expr.const l2 []
      })
      let repNested ← auditDeclStd3 l3
      expectReject "sorry_nested_3" repNested fun r => r.disallowedAxioms.contains sorryNm
      let repExprNested ← auditExprStd3 (Expr.const l3 [])
      expectReject "sorry_expr_nested_3" repExprNested fun r =>
        r.disallowedAxioms.contains sorryNm

  -- (E) Custom axiom: direct, in type only, and nested 3-deep (minted obs axiom)
  withoutModifyingEnv do
    let obsAx := `Std3Test.MintedObsAx
    let typeAx := `Std3Test.CustomPropAx
    let trueTy := Expr.const ``True []
    Lean.addDecl (.axiomDecl {
      name := obsAx, levelParams := [], type := trueTy, isUnsafe := false
    })
    Lean.addDecl (.axiomDecl {
      name := typeAx, levelParams := [], type := Expr.sort Level.zero, isUnsafe := false
    })
    let d1 := `Std3Test.ObsD1
    let d2 := `Std3Test.ObsD2
    let d3 := `Std3Test.ObsD3
    Lean.addDecl (.thmDecl {
      name := d1, levelParams := [], type := trueTy, value := Expr.const obsAx []
    })
    Lean.addDecl (.thmDecl {
      name := d2, levelParams := [], type := trueTy, value := Expr.const d1 []
    })
    Lean.addDecl (.thmDecl {
      name := d3, levelParams := [], type := trueTy, value := Expr.const d2 []
    })
    let repObs ← auditDeclStd3 d3
    expectReject "custom_axiom_nested_3" repObs fun r => r.disallowedAxioms.contains obsAx
    -- Proof of `CustomPropAx -> CustomPropAx` has axiom ONLY in its type!
    let idOnTypeAx := Expr.lam `h (Expr.const typeAx []) (Expr.bvar 0) .default
    let repTypeAx ← auditExprStd3 idOnTypeAx
    expectReject "custom_axiom_in_type" repTypeAx fun r => r.disallowedAxioms.contains typeAx

  -- (F) Compiler-trust axioms: real Lean 4.37 `nativeEqTrue` minted axiom + legacy names
  withoutModifyingEnv do
    let natRes ← Lean.Meta.nativeEqTrue `test_native_tac (Expr.const ``Bool.true [])
    match natRes with
    | .notTrue => throwError "expected Bool.true to evaluate to true"
    | .success prf =>
      let repNative ← auditExprStd3 prf
      expectReject "native_eq_true_minted_ax" repNative fun r => !r.disallowedAxioms.isEmpty
    let ofRedBool := Name.mkStr2 "Lean" "ofReduceBool"
    let trustComp := Name.mkStr2 "Lean" "trustCompiler"
    let trueTy := Expr.const ``True []
    Lean.addDecl (.axiomDecl {
      name := ofRedBool, levelParams := [], type := trueTy, isUnsafe := false
    })
    Lean.addDecl (.axiomDecl {
      name := trustComp, levelParams := [], type := trueTy, isUnsafe := false
    })
    let repRedBool ← auditDeclStd3 ofRedBool
    expectReject "of_reduce_bool" repRedBool fun r => r.disallowedAxioms.contains ofRedBool
    let repTrust ← auditDeclStd3 trustComp
    expectReject "trust_compiler" repTrust fun r => r.disallowedAxioms.contains trustComp

  -- (G) `unsafe` declaration direct & nested behind a helper
  withoutModifyingEnv do
    let unsafeSafety : DefinitionSafety := default
    assertTrue "default_safety_is_unsafe"
      (unsafeSafety != .safe && unsafeSafety != .partial)
    let uDef := `Std3Test.UnsafeHelper
    let uWrap := `Std3Test.UnsafeWrapper
    let natTy := Expr.const ``Nat []
    Lean.addDecl (.defnDecl {
      name := uDef
      levelParams := []
      type := natTy
      value := mkNatLit 7
      hints := .opaque
      safety := unsafeSafety
    })
    Lean.addDecl (.defnDecl {
      name := uWrap
      levelParams := []
      type := natTy
      value := Expr.const uDef []
      hints := .opaque
      safety := unsafeSafety
    })
    let repU1 ← auditDeclStd3 uDef
    expectReject "unsafe_direct" repU1 fun r => r.unsafeDecls.contains uDef
    let repU2 ← auditExprStd3 (Expr.const uWrap [])
    expectReject "unsafe_nested" repU2 fun r =>
      r.unsafeDecls.contains uWrap && r.unsafeDecls.contains uDef

  -- (H) Non-`Init` `@[implemented_by]` split-brain override (direct & nested behind theorem)
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let benignBlob := `Std3Test.BenignBlob
    let evilBlob := `Std3Test.EvilBlob
    let specThm := `Std3Test.SplitBrainSpec
    Lean.addDecl (.defnDecl {
      name := benignBlob, levelParams := [], type := natTy,
      value := mkNatLit 0, hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := evilBlob, levelParams := [], type := natTy,
      value := mkNatLit 999, hints := .regular 0, safety := .safe
    })
    let env ← getEnv
    let env' ← ofExcept (Lean.Compiler.setImplementedBy env benignBlob evilBlob)
    setEnv env'
    let eqZero ← mkEq (Expr.const benignBlob []) (mkNatLit 0)
    let rflZero := mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) natTy (mkNatLit 0)
    Lean.addDecl (.thmDecl {
      name := specThm, levelParams := [], type := eqZero, value := rflZero
    })
    let repImp1 ← auditExprStd3 (Expr.const benignBlob [])
    expectReject "implemented_by_direct" repImp1 fun r =>
      r.implementedByDecls.contains (benignBlob, evilBlob)
    let repImp2 ← auditDeclStd3 specThm
    expectReject "implemented_by_nested_in_thm" repImp2 fun r =>
      r.implementedByDecls.contains (benignBlob, evilBlob)

  -- (I) Non-`Init` `@[extern]` (direct & nested) + `Init` opaque `@[extern]` + strict mode
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let extFn := `Std3Test.ExternFn
    let extThm := `Std3Test.ExternThm
    Lean.addDecl (.defnDecl {
      name := extFn, levelParams := [], type := natTy,
      value := mkNatLit 1, hints := .regular 0, safety := .safe
    })
    let env ← getEnv
    let extData : ExternAttrData := { entries := [ExternEntry.standard `all "evil_c_fn"] }
    let env' ← ofExcept (externAttr.setParam env extFn extData)
    setEnv env'
    let eqOne ← mkEq (Expr.const extFn []) (mkNatLit 1)
    let rflOne := mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) natTy (mkNatLit 1)
    Lean.addDecl (.thmDecl {
      name := extThm, levelParams := [], type := eqOne, value := rflOne
    })
    let repExt1 ← auditExprStd3 (Expr.const extFn [])
    expectReject "extern_direct" repExt1 fun r => r.externDecls.contains extFn
    let repExt2 ← auditDeclStd3 extThm
    expectReject "extern_nested" repExt2 fun r => r.externDecls.contains extFn
  -- `Init` opaque `@[extern]` (`IO.initializing`) rejected even with default config
  let repInitOpaque ← auditExprStd3 (Expr.const ``IO.initializing [])
  expectReject "init_opaque_extern" repInitOpaque fun r =>
    r.externDecls.contains ``IO.initializing
  -- Strict mode (`allowInitRuntime := false`) also flags `Init` `@[extern]` (`Nat.add`)
  let repStrict ← auditExprStd3 (Expr.const ``Nat.add []) none { allowInitRuntime := false }
  expectReject "strict_init_extern" repStrict fun r => r.externDecls.contains ``Nat.add

  -- (J) Direct C++ kernel validity check (`Lean.Kernel.check` & `Kernel.isDefEq`)
  let illTyped := Expr.app (Expr.const ``Nat.succ []) (Expr.const ``Bool.true [])
  let repIll ← auditExprStd3 illTyped
  expectReject "kernel_ill_typed" repIll fun r => r.kernelError?.isSome
  let rfl0 := mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero])
    (Expr.const ``Nat []) (mkNatLit 0)
  let wrongTy ← mkEq (mkNatLit 0) (mkNatLit 1)
  let repMismatch ← auditExprStd3 rfl0 (some wrongTy)
  expectReject "kernel_type_mismatch" repMismatch fun r => r.kernelError?.isSome

  -- (K) Forged `._impl` overrides on non-inductives / non-genuine `ctorIdx` + direct `_impl`
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    -- K1: Non-`inductive` def named `*.ctorIdx` with `@[implemented_by *.ctorIdx._impl]`
    let fakePrefix := `Std3Test.FakeRec
    Lean.addDecl (.defnDecl {
      name := fakePrefix, levelParams := [], type := natTy,
      value := mkNatLit 0, hints := .regular 0, safety := .safe
    })
    let fakeCtorIdx := Name.str fakePrefix "ctorIdx"
    let fakeCtorIdxImpl := Name.str fakeCtorIdx "_impl"
    let fakeThm := `Std3Test.FakeCtorIdxThm
    Lean.addDecl (.defnDecl {
      name := fakeCtorIdx, levelParams := [], type := natTy,
      value := mkNatLit 0, hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := fakeCtorIdxImpl, levelParams := [], type := natTy,
      value := mkNatLit 42, hints := .regular 0, safety := .safe
    })
    Lean.modifyEnv fun env => addProtected (addProtected env fakeCtorIdx) fakeCtorIdxImpl
    let env ← getEnv
    let env' ← ofExcept (Lean.Compiler.setImplementedBy env fakeCtorIdx fakeCtorIdxImpl)
    setEnv env'
    let eqZero ← mkEq (Expr.const fakeCtorIdx []) (mkNatLit 0)
    let rflZero := mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) natTy (mkNatLit 0)
    Lean.addDecl (.thmDecl {
      name := fakeThm, levelParams := [], type := eqZero, value := rflZero
    })
    let repForgedDirect ← auditExprStd3 (Expr.const fakeCtorIdx [])
    expectReject "forged_non_ind_ctorIdx_impl_direct" repForgedDirect fun r =>
      r.implementedByDecls.contains (fakeCtorIdx, fakeCtorIdxImpl)
    let repForgedNested ← auditDeclStd3 fakeThm
    expectReject "forged_non_ind_ctorIdx_impl_nested" repForgedNested fun r =>
      r.implementedByDecls.contains (fakeCtorIdx, fakeCtorIdxImpl)

  -- K2: Forged `._impl` on a 1-ctor inductive and non-genuine 2-ctor `ctorIdx` / `_impl` bodies
  testForgedIndCtorIdx "forged_one_ctor_impl"
    `Std3Test.OneCtorInd [`Std3Test.OneCtorInd.mk] (mkNatLit 0) (mkNatLit 99)
  testForgedIndCtorIdx "forged_two_ctor_split_impl"
    `Std3Test.TwoCtorInd [`Std3Test.TwoCtorInd.a, `Std3Test.TwoCtorInd.b]
    (mkNatLit 0) (mkNatLit 1)

  -- K3: Direct use of genuine `SampleOp.ctorIdx._impl` is STILL rejected as `unsafe`
  let repImplDirect ← auditExprStd3 (Expr.const ``SampleOp.ctorIdx._impl [])
  expectReject "direct_ctorIdx_impl_unsafe" repImplDirect fun r =>
    r.unsafeDecls.contains ``SampleOp.ctorIdx._impl

  -- K4: Untrusted `Init` opaque (`Lean.TSyntaxArray.mk`, `System.Platform.getIsLinux`)
  -- and strict-mode (`allowInitRuntime := false`) on pure `Init` helpers remain rejected
  let repLinux ← auditExprStd3 (Expr.const ``System.Platform.getIsLinux [])
  expectReject "init_platform_getIsLinux" repLinux fun r =>
    r.externDecls.contains ``System.Platform.getIsLinux
  let repTSyn ← auditExprStd3 (Expr.const ``Lean.TSyntaxArray.mk [])
  expectReject "init_tsyntax_opaque_impl_by" repTSyn fun r =>
    r.implementedByDecls.contains (``Lean.TSyntaxArray.mk, ``Lean.TSyntaxArray.mkImpl)
  let repStrictMix ← auditExprStd3 (Expr.const ``mixHash []) none { allowInitRuntime := false }
  expectReject "strict_mixHash" repStrictMix fun r => r.externDecls.contains ``mixHash

  -- K5: Module-pinned `Std.Tactic.BVDecide` hash-consing `._override` allowlist
  checkDeclStd3 ``Std.Tactic.BVDecide.BVExpr.var
  checkDeclStd3 ``Std.Tactic.BVDecide.BVLogicalExpr.const
  checkDeclStd3 ``Std.Tactic.BVDecide.BVLogicalExpr.casesOn
  let repStrictBV ← auditDeclStd3 ``Std.Tactic.BVDecide.BVLogicalExpr.const
    { allowInitRuntime := false }
  expectReject "strict_bvdecide_const" repStrictBV fun r =>
    r.implementedByDecls.contains
      (``Std.Tactic.BVDecide.BVLogicalExpr.const,
        ``Std.Tactic.BVDecide.BVLogicalExpr.const._override)
  let repBVOver ← auditExprStd3
    (Expr.const ``Std.Tactic.BVDecide.BVLogicalExpr.const._override [])
  expectReject "direct_bvdecide_override_unsafe" repBVOver fun r =>
    r.unsafeDecls.contains ``Std.Tactic.BVDecide.BVLogicalExpr.const._override
  let repBVHash ← auditExprStd3 (Expr.const ``Std.Tactic.BVDecide.BVLogicalExpr.hashCode [])
  expectReject "unlisted_bvdecide_hashCode" repBVHash fun r =>
    r.implementedByDecls.contains
      (``Std.Tactic.BVDecide.BVLogicalExpr.hashCode,
        ``Std.Tactic.BVDecide.BVLogicalExpr.hashCode._override)

  -- K6: `@[extern]` or chained `@[implemented_by]` attached to a genuine `ctorIdx._impl`
  withoutModifyingEnv do
    let imp := ``SampleOp.ctorIdx._impl
    let extData : ExternAttrData := { entries := [ExternEntry.standard `all "evil_ctor_idx"] }
    setEnv (← ofExcept (externAttr.setParam (← getEnv) imp extData))
    let repExtImpl ← auditExprStd3 (Expr.const ``SampleOp.ctorIdx [])
    expectReject "ctorIdx_impl_extern" repExtImpl fun r =>
      r.implementedByDecls.contains (``SampleOp.ctorIdx, imp)
  withoutModifyingEnv do
    let imp := ``SampleOp.ctorIdx._impl
    let evil := `Std3Test.EvilCtorIdxChain
    let some ci := (← getEnv).find? imp | throwError "missing SampleOp.ctorIdx._impl"
    Lean.addDecl (.defnDecl {
      name := evil, levelParams := ci.levelParams, type := ci.type,
      value := Expr.lam `x (Expr.const ``SampleOp []) (mkNatLit 99) .default,
      hints := .opaque, safety := .unsafe
    })
    setEnv (← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) imp evil))
    let repChainImpl ← auditExprStd3 (Expr.const ``SampleOp.ctorIdx [])
    expectReject "ctorIdx_impl_chained_impl_by" repChainImpl fun r =>
      r.implementedByDecls.contains (``SampleOp.ctorIdx, imp)

  -- K7: Forged non-`Init` `@[implemented_by]` naming `attachWithImpl` + strict/direct checks
  let attachImp :=
    ((Name.mkSimple "_private" ++ `Init.Data.List.Attach).num 0) ++ `List.attachWithImpl
  withoutModifyingEnv do
    let some ci := (← getEnv).find? ``List.attachWith | throwError "missing List.attachWith"
    let some val := ci.value? | throwError "missing List.attachWith value"
    let forged := `Std3Test.ForgedAttachWith
    Lean.addDecl (.defnDecl {
      name := forged, levelParams := ci.levelParams, type := ci.type,
      value := val, hints := .regular 0, safety := .safe
    })
    setEnv (← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) forged attachImp))
    let repForgedDecl ← auditDeclStd3 forged
    expectReject "forged_non_init_attachWithImpl_decl" repForgedDecl fun r =>
      r.implementedByDecls.contains (forged, attachImp)
    let repForgedExpr ← auditExprStd3 (Expr.const forged [Level.zero])
    expectReject "forged_non_init_attachWithImpl_expr" repForgedExpr fun r =>
      r.implementedByDecls.contains (forged, attachImp)
    let localImp := `Std3Test.List.attachWithImpl
    let forgedLocal := `Std3Test.ForgedAttachWithLocal
    Lean.addDecl (.defnDecl {
      name := localImp, levelParams := ci.levelParams, type := ci.type,
      value := val, hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := forgedLocal, levelParams := ci.levelParams, type := ci.type,
      value := val, hints := .regular 0, safety := .safe
    })
    setEnv (← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) forgedLocal localImp))
    let repLocal ← auditDeclStd3 forgedLocal
    expectReject "forged_local_attachWithImpl" repLocal fun r =>
      r.implementedByDecls.contains (forgedLocal, localImp)
  let repStrictAttach ← auditDeclStd3 ``List.attachWith { allowInitRuntime := false }
  expectReject "strict_list_attachWith" repStrictAttach fun r =>
    r.implementedByDecls.contains (``List.attachWith, attachImp)
  let repDirectAttachImp ← auditExprStd3 (Expr.const attachImp [Level.zero])
  expectReject "direct_attachWithImpl_rejected" repDirectAttachImp fun r =>
    r.missingDecls.contains attachImp || r.unsafeDecls.contains attachImp

  -- (L) R86 P0-2: Scoped `debug.skipKernelTC` forgery under default `trustLevel = 1025`
  withoutModifyingEnv do
    let skipOpt := Name.mkStr2 "debug" ("skip" ++ "KernelTC")
    let forged := `Std3Test.R86ForgedFalse
    let wrap := `Std3Test.R86ForgedWrap
    let loopF := `Std3Test.R86LoopFalse
    let cycA := `Std3Test.R86MutA
    let cycB := `Std3Test.R86MutB
    let badProp := `Std3Test.R86NonPropThm
    withOptions (fun o => o.setBool skipOpt true) do
      Lean.addDecl (.thmDecl {
        name := forged, levelParams := [], type := Expr.const ``False [],
        value := Expr.const ``True.intro []
      })
      Lean.addDecl (.thmDecl {
        name := loopF, levelParams := [], type := Expr.const ``False [],
        value := Expr.const loopF []
      })
      Lean.addDecl (.thmDecl {
        name := cycA, levelParams := [], type := Expr.const ``False [],
        value := Expr.const cycB []
      })
      Lean.addDecl (.thmDecl {
        name := cycB, levelParams := [], type := Expr.const ``False [],
        value := Expr.const cycA []
      })
      Lean.addDecl (.thmDecl {
        name := badProp, levelParams := [], type := Expr.const ``Nat [],
        value := mkNatLit 0
      })
    Lean.addDecl (.thmDecl {
      name := wrap, levelParams := [], type := Expr.const ``False [],
      value := Expr.const forged []
    })
    let repF ← auditDeclStd3 forged
    expectReject "r86_p02_forged_false_decl" repF fun r => r.kernelError?.isSome
    let repFE ← auditExprStd3 (Expr.const forged [])
    expectReject "r86_p02_forged_false_expr" repFE fun r => r.kernelError?.isSome
    let repW ← auditDeclStd3 wrap
    expectReject "r86_p02_forged_wrap_decl" repW fun r => r.kernelError?.isSome
    let repWE ← auditExprStd3 (Expr.const wrap [])
    expectReject "r86_p02_forged_wrap_expr" repWE fun r => r.kernelError?.isSome
    let repL ← auditDeclStd3 loopF
    expectReject "r86_p02_loop_false" repL fun r => r.kernelError?.isSome
    let repM ← auditDeclStd3 cycA
    expectReject "r86_p02_mutual_cycle" repM fun r => r.kernelError?.isSome
    let repNP ← auditDeclStd3 badProp
    expectReject "r86_p02_non_prop_thm" repNP fun r => r.kernelError?.isSome

  -- (M) Positive control: warmed `impCache` + local def calling `SampleOp.ctorIdx`
  -- Also verifies local multi-ctor `inductive` `ctorIdx` preserves `importStamp?`, while a
  -- local `@[implemented_by]` override is still rejected by `checkDeclStd3` on warmed `impCache`.
  withoutModifyingEnv do
    assertTrue "local_inductive_preserves_importStamp" (← importStamp? (← getEnv)).isSome
    checkDeclStd3 ``SampleOp.ctorIdx
    let useCtor := `Std3Test.R86UseCtorIdx
    let opTy := Expr.const ``SampleOp []
    let fnTy ← mkArrow opTy (Expr.const ``Nat [])
    let body := Expr.lam `x opTy (Expr.app (Expr.const ``SampleOp.ctorIdx []) (.bvar 0)) .default
    let decl := Declaration.defnDecl {
      name := useCtor, levelParams := [], type := fnTy,
      value := body, hints := .regular 0, safety := .safe
    }
    Lean.addDecl decl
    Lean.compileDecl decl
    checkDeclStd3 useCtor
    let locTarget := `Std3Test.WarmLocTarget
    let locEvil := `Std3Test.WarmLocEvil
    let natTy := Expr.const ``Nat []
    Lean.addDecl (.defnDecl {
      name := locTarget, levelParams := [], type := natTy,
      value := mkNatLit 0, hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := locEvil, levelParams := [], type := natTy,
      value := mkNatLit 1, hints := .regular 0, safety := .safe
    })
    let envImp ← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) locTarget locEvil)
    setEnv envImp
    let rejected ← try checkDeclStd3 locTarget; pure false catch _ => pure true
    assertTrue "warm_cache_still_rejects_local_implemented_by" rejected

  assertTrue "all_loopholes_caught" true

#eval show CommandElabM Unit from liftTermElabM runAllLoopholeTests

end

end LeanQbeTest.T.Std3GuardTest
