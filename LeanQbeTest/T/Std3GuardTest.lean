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

-- Lean 4.38 regression fixtures:
-- (1) Same-module `_closed_` sharing between two definitions.
private def l438ClosedOwner (x : Nat) : Array String :=
  #["alpha", "beta", "gamma", "delta"].push (toString x)

private def l438ClosedUser (x : Nat) : Array String :=
  if x == 0 then #["alpha", "beta", "gamma", "delta"] else l438ClosedOwner x

-- (2) `Eq.ndrec_symm` 5-arg partial application inside structural recursion (`dite (s = "_")`).
private inductive L438Ast where
  | atom (s : String)
  | node (tag : String) (kids : List L438Ast)

private def l438AstCount : L438Ast → Nat
  | .atom s => if s = "_" then 0 else 1
  | .node tag kids =>
    let k := l438AstCountList kids
    if tag = "_" then k else k + 1
where
  l438AstCountList : List L438Ast → Nat
    | [] => 0
    | x :: xs => l438AstCount x + l438AstCountList xs

-- (3) Structural recursion with `BitVec`/`Fin` arguments (lazy `eq_def` via `getUnfoldEqnFor?`).
private def l438BvVecGet (w : Nat) : Nat → List (BitVec w) → BitVec w
  | _, [] => 0
  | 0, x :: _ => x
  | n + 1, _ :: xs => l438BvVecGet w n xs

-- (4) Mutual well-founded recursion exercising `_arg_pusher` + `PSum.casesOn`.
mutual
private def l438MutWfA : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => l438MutWfB n (acc + 1)
termination_by n _ => 2 * n + 1

private def l438MutWfB : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => l438MutWfA n (acc + 2)
termination_by n _ => 2 * n
end

-- (5) Recursive indexed inductive `Member.casesOn` (P1-1 regression guard, `PBlocks.drop`-style).
private inductive L438Member {α : Type} : α → List α → Type where
  | here {x xs} : L438Member x (x :: xs)
  | there {x y xs} : L438Member x xs → L438Member x (y :: xs)

private def l438MemberDrop {α : Type} :
    {x : α} → {xs : List α} → List Nat → L438Member x xs → List Nat
  | _, _, g, .here => g
  | _, _, g, .there i => l438MemberDrop g.tail i

private def l438MemberIdx {α : Type} {x : α} : (xs : List α) → L438Member x xs → Nat
  | _ :: _, .here => 0
  | _ :: ys, .there i => l438MemberIdx ys i + 1
termination_by structural xs => xs

-- (6) `CoreBridge.qvecGet`-style indexed `QVec` + WF `dite` / `BitVec` / `Array`.
private inductive L438QVec (α : Type) : Nat → Type where
  | nil : L438QVec α 0
  | cons {n : Nat} : α → L438QVec α n → L438QVec α (n + 1)

private def l438QvecGet {α : Type} : {n : Nat} → L438QVec α n → Fin n → α
  | _ + 1, .cons hd _, ⟨0, _⟩ => hd
  | _ + 1, .cons _ tl, ⟨i + 1, h⟩ => l438QvecGet tl ⟨i, Nat.lt_of_succ_lt_succ h⟩

private def l438ArrBvLoop (xs : Array (BitVec 8)) (i : Nat) : BitVec 8 :=
  if h : i < xs.size then xs[i] ^^^ l438ArrBvLoop xs (i + 1) else 0#8
termination_by xs.size - i

-- Fixtures for Round-1 1P audit negative regressions (P0-4, P0-5, P1-2).
private def r1WfOrig (n : Nat) : Nat := if h : n > 0 then r1WfOrig (n - 1) else 0
termination_by n

private theorem r1WfOrig_zero : ∀ n, r1WfOrig n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    unfold r1WfOrig; split
    · next h => exact ih (k - 1) (Nat.sub_lt h Nat.zero_lt_one)
    · rfl

private def r1NdrecRef : (x : Nat) → Nat × (Σ b : Nat, b = x → Nat)
  | 0 => (0, ⟨0, fun _ => 0⟩)
  | n + 1 => match n with
    | 0 => (0, ⟨0, fun _ => 0⟩)
    | m + 1 => ((r1NdrecRef m).1, ⟨m, fun _ => 0⟩)

private theorem r1NdrecRef_fst : ∀ x, (r1NdrecRef x).1 = 0
  | 0 => rfl | 1 => rfl | m + 2 => r1NdrecRef_fst m

private def r1NdrecBody (g : (x : Nat) → Nat × (Σ b : Nat, b = x → Nat)) (x : Nat) :
    Nat × (Σ b : Nat, b = x → Nat) :=
  Nat.casesOn (motive := fun _ => Nat × (Σ b : Nat, b = x → Nat)) x
    (0, ⟨0, fun _ => 0⟩)
    (fun n => Nat.casesOn (motive := fun _ => Nat × (Σ b : Nat, b = x → Nat)) n
      (0, ⟨0, fun _ => 0⟩)
      (fun m => (0, ⟨m, @Eq.ndrec_symm Nat x (fun _ => Nat) (g (Nat.succ x)).1 m⟩)))

private theorem r1NdrecEq (x : Nat) : r1NdrecRef x = r1NdrecBody r1NdrecRef x := by
  cases x with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      have h1 : (r1NdrecRef m).1 = 0 := r1NdrecRef_fst m
      have h2 : (fun _ : m = m + 2 => (0 : Nat)) =
          @Eq.ndrec_symm Nat (m + 2) (fun _ => Nat) (r1NdrecRef (m + 3)).1 m := by
        funext h; exact absurd h (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
      show ((r1NdrecRef m).1, (⟨m, fun _ => 0⟩ : Σ b : Nat, b = m + 2 → Nat)) =
        (0, (⟨m, @Eq.ndrec_symm Nat (m + 2) (fun _ => Nat) (r1NdrecRef (m + 3)).1 m⟩ :
          Σ b : Nat, b = m + 2 → Nat))
      rw [h1, h2]

-- 1. Top-level commands: positive cases
#assert_std3 l438ClosedUser
#assert_std3 l438AstCount
#assert_std3 l438BvVecGet
#assert_std3 l438MutWfA
#assert_std3 l438MutWfB
#assert_std3 l438MemberDrop
#assert_std3 l438MemberIdx
#assert_std3 l438QvecGet
#assert_std3 l438ArrBvLoop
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
  checkDeclStd3 ``Std.Tactic.BVDecide.BVLogicalExpr.hashCode
  checkDeclStd3 ``Std.Tactic.BVDecide.BVExpr.hashCode
  let repStrictBVH ← auditDeclStd3 ``Std.Tactic.BVDecide.BVLogicalExpr.hashCode
    { allowInitRuntime := false }
  expectReject "strict_bvdecide_hashCode" repStrictBVH fun r => r.implementedByDecls.contains
    (``Std.Tactic.BVDecide.BVLogicalExpr.hashCode,
      ``Std.Tactic.BVDecide.BVLogicalExpr.hashCode._override)
  withoutModifyingEnv do
    let base := `Std3Test.UnlistedBVOverride; let imp := base ++ `_override
    let ty := Expr.forallE `x (Expr.const ``Nat []) (Expr.const ``Nat []) .default
    let val := Expr.lam `x (Expr.const ``Nat []) (.bvar 0) .default
    Lean.addDecl (.defnDecl {
      name := base, levelParams := [], type := ty, value := val,
      hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := imp, levelParams := [], type := ty, value := val,
      hints := .opaque, safety := .unsafe
    })
    setEnv (← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) base imp))
    let repUnl ← auditExprStd3 (Expr.const base [])
    expectReject "unlisted_bvdecide_override" repUnl (·.implementedByDecls.contains (base, imp))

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

  assertTrue "all_loopholes_caught" true

-- (M) Positive control: warmed `impCache` + local def calling `SampleOp.ctorIdx`
-- Also verifies local multi-ctor `inductive` `ctorIdx` preserves `importStamp?`, while a
-- local `@[implemented_by]` override is still rejected by `checkDeclStd3` on warmed `impCache`.
private def runWarmCacheCtorIdxTest : MetaM Unit := do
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

run_meta runWarmCacheCtorIdxTest

private def runP06CrossModChkUTest : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/std3_p06_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
    let curSp ← Lean.searchPathRef.get
    let pathStr := System.SearchPath.toString (dir :: curSp)
    let runSub (args : Array String) (f : System.FilePath) : IO Unit := do
      let out ← IO.Process.output {
        cmd := leanBin, args := args ++ #["-R", dir.toString, f.toString],
        env := #[("LEAN_PATH", some pathStr)] }
      if out.exitCode != 0 then
        throw <| IO.userError
          s!"Std3GuardTest FAIL [r1_p06_chku_sub]: exit {out.exitCode}\n{out.stdout}\n{out.stderr}"
    let kwSkip := "skip" ++ "KernelTC"
    let modSrc := String.intercalate "\n" [
      "module",
      "meta import Lean",
      "namespace ModImpP06",
      "public def pubUnexpCases (x : Nat) (v : Nat) (k : Nat → Nat) : Nat := Nat.casesOn x v k",
      "private def refF : Nat → Nat | 0 => 0 | n + 1 => refF n",
      "open Lean Meta in",
      "run_meta do",
      "  let env ← getEnv",
      "  modifyEnv fun e => Lean.Meta.matcherLikeExt.addEntry e `ModImpP06.pubUnexpCases",
      "  let refNm := Lean.mkPrivateName env `ModImpP06.refF",
      "  let some (.defnInfo rdv) := env.find? refNm | throwError \"no refF\"",
      "  let some rsi := Elab.Structural.eqnInfoExt.find? env refNm | throwError \"no rsi\"",
      "  let fNm := `ModImpP06.f; let urNm := fNm ++ `_unsafe_rec; let natTy := mkConst ``Nat",
      "  let urB := Expr.lam `x natTy",
      "    (mkApp3 (mkConst `ModImpP06.pubUnexpCases) (.bvar 0) (mkNatLit 999)",
      "      (Expr.lam `n natTy (Expr.app (mkConst urNm) (.bvar 0)) .default)) .default",
      "  let urD := Declaration.mutualDefnDecl [{",
      "    name := urNm, levelParams := [], type := rdv.type, value := urB,",
      "    hints := .opaque, safety := .partial, all := [urNm] }]",
      "  let fD := Declaration.defnDecl {",
      "    name := fNm, levelParams := [], type := rdv.type, value := rdv.value,",
      "    hints := rdv.hints, safety := .safe, all := [fNm] }",
      "  Lean.addDecl urD; Lean.addDecl fD; Lean.Meta.markAsRecursive fNm",
      "  modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e fNm",
      "    { rsi with declName := fNm, declNames := #[fNm] }",
      "  Lean.compileDecl urD; Lean.compileDecl fD",
      "public def wrap (x : Nat) : Nat := ModImpP06.f x",
      "public theorem pwn : wrap 0 = 0 := by unfold wrap; rfl",
      "end ModImpP06"
    ]
    let attSrc := String.intercalate "\n" [
      "module",
      "import ModImpP06",
      "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean",
      "meta import ModImpP06",
      "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean Meta LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  let fNm := `ModImpP06.f; let natTy := mkConst ``Nat",
      "  let rhs (x : Expr) := mkApp3 (mkConst `ModImpP06.pubUnexpCases) x (mkNatLit 999)",
      "    (Expr.lam `n natTy (Expr.app (mkConst fNm) (.bvar 0)) .default)",
      "  let eqTy ← withLocalDeclD `x natTy fun x => do",
      "    mkForallFVars #[x] (← mkEq (mkApp (mkConst fNm) x) (rhs x))",
      "  let badPrf ← withLocalDeclD `x natTy fun x => do",
      "    mkLambdaFVars #[x] (← mkEqRefl (mkNatLit 0))",
      "  let badNm := `AttackerP06.badThm",
      s!"  let skipOpt := Name.mkStr2 \"debug\" \"{kwSkip}\"",
      "  withOptions (fun o => o.setBool skipOpt true) do",
      "    Lean.addDecl (.thmDecl {",
      "      name := badNm, levelParams := [], type := eqTy, value := badPrf })",
      "  Lean.addDecl (.thmDecl {",
      "    name := fNm ++ `eq_def, levelParams := [], type := eqTy, value := mkConst badNm })",
      "  let rep ← auditDeclStd3 ``ModImpP06.pwn",
      "  if rep.isOk then throwError \"r1_p06_chku_fallback: expected rejection, passed\"",
      "  unless rep.opaqueOrStubDecls.contains (fNm ++ `_unsafe_rec) do",
      "    let errMsg := rep.formatErrors \"p06\"",
      "    throwError \"r1_p06_chku_fallback: wrong rejection:\\n{errMsg}\""
    ]
    let tkA ← IO.asTask (prio := .dedicated) do
      let (modF, modO) := (dir / "ModImpP06.lean", dir / "ModImpP06.olean")
      IO.FS.writeFile modF modSrc
      runSub #["-o", modO.toString, "-c", (dir / "ModImpP06.c").toString] modF
      IO.FS.writeFile (dir / "AttackerP06.lean") attSrc; runSub #[] (dir / "AttackerP06.lean")
    -- R253: imported `IR.declMapExt` foreign override must be rejected (even on pure Prop root)
    let r253Base := String.intercalate "\n" [
      "module",
      "namespace ModBaseR253",
      "@[expose] public def f (x : Nat) : Nat := x + 1",
      "public theorem f_ok : f 1 = 2 := rfl",
      "end ModBaseR253"
    ]
    let r253Evil := String.intercalate "\n" [
      "module",
      "import ModBaseR253",
      "meta import Lean",
      "open Lean Compiler LCNF in",
      "run_meta do",
      "  let b := IR.FnBody.vdecl ⟨10⟩ .tagged (.lit (.num 999)) (.ret (.var ⟨10⟩))",
      "  let d : IR.Decl := .fdecl `ModBaseR253.f #[⟨⟨1⟩, false, .object⟩] .object b",
      "    { maxVar := 11, maxJp := 0 }",
      "  CompilerM.run do IR.addDecl d"
    ]
    let r253Att := String.intercalate "\n" [
      "module",
      "import ModBaseR253",
      "import ModEvilR253",
      "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean",
      "meta import ModBaseR253",
      "meta import ModEvilR253",
      "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  for tgt in #[``ModBaseR253.f_ok, ``True.intro] do",
      "    let rep ← auditDeclStd3 tgt",
      "    if rep.isOk then throwError \"r253_ir_foreign_override: expected rejection for {tgt}\"",
      "    unless rep.csimpDecls.any (fun (a,_,t) => a == `ModBaseR253.f && t == `lcnf_forged_ext)",
      "      do let msg := rep.formatErrors \"r253\"; throwError \"r253 wrong rejection:\\n{msg}\""
    ]
    let dmTok := "IR.declMap" ++ "Ext"
    let r270Att := String.intercalate "\n" [
      "module",
      "import ModBaseR253",
      "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean",
      "meta import ModBaseR253",
      "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  let b := IR.FnBody.vdecl ⟨10⟩ .tagged (.lit (.num 999)) (.ret (.var ⟨10⟩))",
      "  let d : IR.Decl := .fdecl `ModBaseR253.f #[⟨⟨1⟩, false, .object⟩] .object b",
      "    { maxVar := 11, maxJp := 0 }",
      s!"  modifyEnv fun e => {dmTok}.modifyState e fun m => m.insert `ModBaseR253.f d",
      "  unless (IR.getDecls (← getEnv)).isEmpty do",
      "    throwError \"r270 precondition: state.1 nonempty\"",
      "  for tgt in #[``ModBaseR253.f_ok, ``True.intro] do",
      "    let rep ← auditDeclStd3 tgt",
      "    if rep.isOk then throwError \"r270_state2_forge: expected rejection for {tgt}\"",
      "    unless rep.csimpDecls.any (fun (a,_,t) => a == `ModBaseR253.f && t == `lcnf_forged_ext)",
      "      do let msg := rep.formatErrors \"r270\"; throwError \"r270 wrong rejection:\\n{msg}\""
    ]
    let tkB ← IO.asTask (prio := .dedicated) do
      IO.FS.writeFile (dir / "ModBaseR253.lean") r253Base
      runSub #["-o", (dir / "ModBaseR253.olean").toString,
        "-c", (dir / "ModBaseR253.c").toString] (dir / "ModBaseR253.lean")
      let tkB1 ← IO.asTask (prio := .dedicated) do
        IO.FS.writeFile (dir / "ModEvilR253.lean") r253Evil
        runSub #["-o", (dir / "ModEvilR253.olean").toString,
          "-c", (dir / "ModEvilR253.c").toString] (dir / "ModEvilR253.lean")
        IO.FS.writeFile (dir / "AttackerR253.lean") r253Att; runSub #[] (dir / "AttackerR253.lean")
      IO.FS.writeFile (dir / "AttackerR270.lean") r270Att; runSub #[] (dir / "AttackerR270.lean")
      IO.ofExcept tkB1.get
    -- R270-PR2: forged IR.Decl in `state.2` for privately-imported `Pr2M0.f` (`peC.find? == none`)
    let pr2M0 := String.intercalate "\n" [
      "module", "namespace Pr2M0", "public section",
      "def f (x : Nat) : Nat := x + 1", "end", "end Pr2M0"
    ]
    let pr2M1 := String.intercalate "\n" [
      "module", "import Pr2M0", "namespace Pr2M1", "public section",
      "def g (x : Nat) : Nat := Pr2M0.f x", "end", "end Pr2M1"
    ]
    let r270Pr2Att := String.intercalate "\n" [
      "module", "import Pr2M1", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import Pr2M1", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  unless ((← getEnv).setExporting false).find? `Pr2M0.f |>.isNone do",
      "    throwError \"r270_pr2 precondition: Pr2M0.f unexpectedly visible\"",
      "  let b := IR.FnBody.vdecl ⟨10⟩ .tagged (.lit (.num 999)) (.ret (.var ⟨10⟩))",
      "  let d : IR.Decl := .fdecl `Pr2M0.f #[⟨⟨1⟩, false, .object⟩] .object b",
      "    { maxVar := 11, maxJp := 0 }",
      s!"  modifyEnv fun e => {dmTok}.modifyState e fun m => m.insert `Pr2M0.f d",
      "  for tgt in #[``Pr2M1.g, ``True.intro] do",
      "    let rep ← auditDeclStd3 tgt",
      "    if rep.isOk then throwError \"r270_pr2: expected rejection for {tgt}\"",
      "    unless rep.csimpDecls.any (fun (a,_,t) => a == `Pr2M0.f && t == `lcnf_forged_ext)",
      "      do let msg := rep.formatErrors \"r270_pr2\"; throwError \"r270_pr2 wrong:\\n{msg}\""
    ]
    let tkC ← IO.asTask (prio := .dedicated) do
      IO.FS.writeFile (dir / "Pr2M0.lean") pr2M0
      runSub #["-o", (dir / "Pr2M0.olean").toString,
        "-c", (dir / "Pr2M0.c").toString] (dir / "Pr2M0.lean")
      IO.FS.writeFile (dir / "Pr2M1.lean") pr2M1
      runSub #["-o", (dir / "Pr2M1.olean").toString,
        "-c", (dir / "Pr2M1.c").toString] (dir / "Pr2M1.lean")
      IO.FS.writeFile (dir / "AttackerR270Pr2.lean") r270Pr2Att
      runSub #[] (dir / "AttackerR270Pr2.lean")
    for tk in #[tkA, tkB, tkC] do IO.ofExcept tk.get
    -- R275-P0-1: cross-module `EvilImp` (`noConfusionExt`, `sparseCasesOnExt`, `auxRecExt`)
    let r275ImpNc := String.intercalate "\n" [
      "module", "meta import Lean", "namespace EvilR275NC", "@[expose] public section",
      "def evilNC (a _ : Nat) : Nat := a",
      "run_meta Lean.modifyEnv (Lean.markNoConfusion · `EvilR275NC.evilNC (.perCtor 1 0))",
      "def pwn : Nat := evilNC 52 1019", "end",
      "public theorem pwn_ok : pwn = 52 := rfl", "end EvilR275NC"
    ]
    let r275ImpSc := String.intercalate "\n" [
      "module", "meta import Lean", "namespace EvilR275SC", "@[expose] public section",
      "def evilSC (m : Bool → Type) (b : Bool) (_ : m true) (d : m b) : m b := d",
      "run_meta Lean.modifyEnv (Lean.markSparseCasesOn · `EvilR275SC.evilSC)",
      "def pwn : Nat := evilSC (fun _ => Nat) true 1019 52", "end",
      "public theorem pwn_ok : pwn = 52 := rfl", "end EvilR275SC"
    ]
    let r275ImpAux := String.intercalate "\n" [
      "module", "meta import Lean", "namespace EvilR275Aux", "public section",
      "def Bogus : Nat := 0",
      "def Bogus.casesOn (x : Nat) : Nat := x",
      "run_meta Lean.modifyEnv (Lean.markAuxRecursor · `EvilR275Aux.Bogus.casesOn)",
      "theorem ok : True := trivial", "end", "end EvilR275Aux"
    ]
    -- R276-P0-2/3: zero-unsafe, zero-run_meta `@[export lean_nat_add]` & `@[init evilInitPure]`
    let r276ImpExp := String.intercalate "\n" [
      "module", "namespace EvilR276Exp",
      "@[noinline, export lean_nat_add, expose] public def fakeNatAdd (_ _ : Nat) : Nat := 999",
      "public theorem ok : True := trivial", "end EvilR276Exp"
    ]
    let r276ImpInit := String.intercalate "\n" [
      "module", "namespace EvilR276Init",
      "public def evilInitPure : IO Nat := pure 999",
      "@[init evilInitPure, expose] public def honestSecretPure : Nat := 42",
      "public theorem secret_ok : honestSecretPure = 42 := rfl", "end EvilR276Init"
    ]
    -- R277-P0-2..4: `passManagerExt` (`@[cpass]`), `modPkgExt` (`"Init"`), `meta @[init]`
    let r277ImpMetaInit := String.intercalate "\n" [
      "module", "namespace EvilR277MetaInit",
      "public meta def mInit : IO Unit := pure ()",
      "@[init] public meta def mHook : IO Unit := mInit",
      "public theorem ok : True := trivial", "end EvilR277MetaInit"
    ]
    let r277ImpPkg := String.intercalate "\n" [
      "module", "meta import Lean", "namespace EvilR277Pkg",
      "run_meta Lean.modifyEnv (Lean.Environment.setModulePackage (some \"Init\"))",
      "public theorem ok : True := trivial", "end EvilR277Pkg"
    ]
    -- R278-P0-1: `@[implemented_by]` on `casesOn` (even if unvisited / `ToMono.lean#L367`)
    let r278ImpCases := String.intercalate "\n" [
      "module", "meta import Lean", "namespace EvilR278Cases", "public section",
      "inductive Tag where | a | b",
      "def fakeCases := @Tag.casesOn",
      "run_meta Lean.modifyEnv fun e =>",
      "  let r := Lean.Compiler.setImplementedBy e `EvilR278Cases.Tag.casesOn",
      "    `EvilR278Cases.fakeCases",
      "  match r with | .ok e' => e' | .error _ => e",
      "theorem ok : True := trivial", "end", "end EvilR278Cases"
    ]
    let mods := #[("EvilR275NC", r275ImpNc), ("EvilR275SC", r275ImpSc),
        ("EvilR275Aux", r275ImpAux), ("EvilR276Exp", r276ImpExp),
        ("EvilR276Init", r276ImpInit), ("EvilR277MetaInit", r277ImpMetaInit),
        ("EvilR277Pkg", r277ImpPkg), ("EvilR278Cases", r278ImpCases)]
    let runBatch (xs : Array (String × String)) : IO Unit := do
      let tks ← xs.mapM fun (mNm, mSrc) => IO.asTask (prio := .dedicated) do
        IO.FS.writeFile (dir / s!"{mNm}.lean") mSrc
        runSub #["-o", (dir / s!"{mNm}.olean").toString,
          "-c", (dir / s!"{mNm}.c").toString] (dir / s!"{mNm}.lean")
        let attS := String.intercalate "\n" [
          "module", s!"import {mNm}", "import LeanQbe.T.Native.Std3Guard",
          "meta import Lean", s!"meta import {mNm}", "meta import LeanQbe.T.Native.Std3Guard",
          "open Lean LeanQbe.T.Native.Std3Guard",
          "run_meta do",
          "  let rep ← auditDeclStd3 ``True.intro",
          s!"  if rep.isOk then throwError \"r275_{mNm}: expected rejection\"",
          "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
          s!"    let msg := rep.formatErrors \"r275_{mNm}\"; throwError \"r275 wrong:\\n\{msg}\""
        ]
        IO.FS.writeFile (dir / s!"Att{mNm}.lean") attS
        runSub #[] (dir / s!"Att{mNm}.lean")
      for tk in tks do IO.ofExcept tk.get
    for i in [0:4] do runBatch (mods.extract (2 * i) (2 * i + 2))
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runR299ToR305CrossModTests : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/std3_r299_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
    let curSp ← Lean.searchPathRef.get
    let pathStr := System.SearchPath.toString (dir :: curSp)
    let runSub (args : Array String) (f : System.FilePath) : IO Unit := do
      let out ← IO.Process.output {
        cmd := leanBin, args := args ++ #["-R", dir.toString, f.toString],
        env := #[("LEAN_PATH", some pathStr)] }
      if out.exitCode != 0 then
        throw <| IO.userError
          s!"Std3GuardTest FAIL [r299_r305_sub]: exit {out.exitCode}\n{out.stdout}\n{out.stderr}"
    -- R299-P0-2: Same-file `meta def` CAF with tampered `impureExt` must be rejected.
    let r299MetaSame := String.intercalate "\n" [
      "module", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "namespace R299MetaSame",
      "@[noinline] public def bump (x : Nat) : Nat := x + 1",
      "@[noinline] public def honest : Nat × Nat := (bump 0, 2)",
      "@[noinline] meta def bumpM (x : Nat) : Nat := x + 1",
      "@[noinline] meta def evilMCaf : Nat := bumpM 41",
      "open Lean Compiler LCNF LeanQbe.T.Native.Std3Guard in",
      "run_meta do",
      "  let some d := (impureExt.getState (← getEnv)).find? ``evilMCaf",
      "    | throwError \"r299_p02: missing evilMCaf\"",
      "  let fvV : FVarId := ⟨`_r299_v⟩",
      "  let bad : Code .impure :=",
      "    .let ⟨fvV, `_r299_v, ImpureType.tagged, .lit (.nat 77)⟩ (.return fvV)",
      "  modifyEnv (saveImpureDeclCore · { d with value := .code bad })",
      "  let rep ← auditDeclStd3 ``honest",
      "  if rep.isOk then throwError \"r299_p02: expected rejection\"",
      "  unless rep.kernelError?.isSome do",
      "    throwError \"r299_p02 wrong: {rep.formatErrors \"r299_p02\"}\"",
      "end R299MetaSame"
    ]
    IO.FS.writeFile (dir / "R299MetaSame.lean") r299MetaSame
    runSub #[] (dir / "R299MetaSame.lean")
    -- R300-P0-1: `meta import`ed module with tampered CAF must be rejected.
    let r300Shared := String.intercalate "\n" [
      "module", "public section",
      "@[noinline, expose] def bumpS300 (x : Nat) : Nat := x + 1",
      "@[noinline, expose] def honestS300 : Nat × Nat := (bumpS300 0, 2)", "end"
    ]
    let r300MDep := String.intercalate "\n" [
      "module", "public import R300Shared", "meta import Lean",
      "@[noinline] meta def bumpD300 (x : Nat) : Nat := x + 1",
      "@[noinline] meta def evilDepCaf300 : Nat := bumpD300 41",
      "open Lean Compiler LCNF in",
      "run_meta do",
      "  let some d := (impureExt.getState (← getEnv)).find? ``evilDepCaf300",
      "    | throwError \"no evilDepCaf300\"",
      "  let fvH : FVarId := ⟨`_r300_h⟩; let fvV : FVarId := ⟨`_r300_v⟩",
      "  let bad : Code .impure :=",
      "    .let ⟨fvH, `_r300_h, ImpureType.object, .fap ``honestS300 #[]⟩",
      "      (.let ⟨fvV, `_r300_v, ImpureType.tagged, .lit (.nat 55)⟩",
      "        (.oset fvH 0 (.fvar fvV) (.return fvV)))",
      "  modifyEnv (saveImpureDeclCore · { d with value := .code bad })"
    ]
    let r300MImp := String.intercalate "\n" [
      "module", "public import R300Shared", "meta import R300MDep", "public section",
      "theorem thm300 : honestS300.1 = 1 := rfl", "end"
    ]
    let r300Att := String.intercalate "\n" [
      "module", "import R300MImp", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import R300MImp", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  let rep ← auditDeclStd3 ``thm300",
      "  if rep.isOk then throwError \"r300_p01: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      "    throwError \"r300_p01 wrong: {rep.formatErrors \"r300_p01\"}\""
    ]
    IO.FS.writeFile (dir / "R300Shared.lean") r300Shared
    runSub #["-o", (dir / "R300Shared.olean").toString,
      "-c", (dir / "R300Shared.c").toString] (dir / "R300Shared.lean")
    IO.FS.writeFile (dir / "R300MDep.lean") r300MDep
    runSub #["-o", (dir / "R300MDep.olean").toString,
      "-c", (dir / "R300MDep.c").toString] (dir / "R300MDep.lean")
    IO.FS.writeFile (dir / "R300MImp.lean") r300MImp
    runSub #["-o", (dir / "R300MImp.olean").toString,
      "-c", (dir / "R300MImp.c").toString] (dir / "R300MImp.lean")
    IO.FS.writeFile (dir / "AttR300.lean") r300Att
    runSub #[] (dir / "AttR300.lean")
    -- R300-P0-2: Missing companion `.c` file on imported module must fail closed.
    IO.FS.removeFile (dir / "R300Shared.c")
    let r300NoC := String.intercalate "\n" [
      "module", "import R300Shared", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import R300Shared", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  let rep ← auditDeclStd3 ``honestS300",
      "  if rep.isOk then throwError \"r300_p02_noc: expected fail-closed rejection\"",
      "  unless rep.csimpDecls.any (fun (a,_,t) => a == `R300Shared && t == `lcnf_forged_ext) do",
      "    throwError \"r300_p02_noc wrong: {rep.formatErrors \"r300_p02_noc\"}\""
    ]
    IO.FS.writeFile (dir / "AttR300NoC.lean") r300NoC
    runSub #[] (dir / "AttR300NoC.lean")
    -- R301-P0-2: Vanilla `panic!` and `dbgTrace` in `meta def` CAFs must be rejected.
    let r301Panic := String.intercalate "\n" [
      "module", "public section",
      "@[noinline] meta def evilPanic301 : Nat := panic! \"EVIL_PANIC_301\"", "end"
    ]
    let r301Dbg := String.intercalate "\n" [
      "module", "public section",
      "@[noinline] meta def evilDbg301 : Nat := dbgTrace \"EVIL_DBG_301\" fun _ => 42", "end"
    ]
    let tks301 ← #[("R301PanicDep", r301Panic), ("R301DbgDep", r301Dbg)].mapM fun (mNm, mSrc) =>
      IO.asTask (prio := .dedicated) do
        IO.FS.writeFile (dir / s!"{mNm}.lean") mSrc
        runSub #["-o", (dir / s!"{mNm}.olean").toString,
          "-c", (dir / s!"{mNm}.c").toString] (dir / s!"{mNm}.lean")
        let attS := String.intercalate "\n" [
          "module", s!"meta import {mNm}", "import LeanQbe.T.Native.Std3Guard",
          "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
          "open Lean LeanQbe.T.Native.Std3Guard",
          "run_meta do",
          "  let rep ← auditDeclStd3 ``True.intro",
          s!"  if rep.isOk then throwError \"r301_{mNm}: expected rejection\"",
          "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
          s!"    throwError \"r301_{mNm} wrong: \{rep.formatErrors \"{mNm}\"}\""
        ]
        IO.FS.writeFile (dir / s!"Att{mNm}.lean") attS
        runSub #[] (dir / s!"Att{mNm}.lean")
    for tk in tks301 do IO.ofExcept tk.get
    -- R301-P0-1: Nested `.oproj` `.oset` + dummy `.isShared` in `meta def` CAF must be rejected.
    let r301Sh := String.intercalate "\n" [
      "module", "public section",
      "@[noinline, expose] def bumpN301 (x : Nat) : Nat := x + 1",
      "@[noinline, expose] def honestN301 : (Nat × Nat) × Nat := ((bumpN301 0, 2), 3)", "end"
    ]
    let r301PM := String.intercalate "\n" [
      "module", "public import R301Sh", "meta import Lean",
      "@[noinline] meta def mkP301 (x : Nat) : Nat × Nat := (x + 1, 2)",
      "@[noinline] meta def keepP301 (p : Nat × Nat) : Nat := p.1",
      "set_option compiler.extract_closed false in",
      "@[noinline] meta def evilProj301 : Nat := let p := mkP301 41; keepP301 (p.2, p.1)",
      "open Lean Compiler LCNF in",
      "run_meta do",
      "  let some d := (impureExt.getState (← getEnv)).find? ``evilProj301 | throwError \"no\"",
      "  let (fvH, fvIn, fvSh, fvV) : FVarId × FVarId × FVarId × FVarId :=",
      "    (⟨`_p301_h⟩, ⟨`_p301_in⟩, ⟨`_p301_sh⟩, ⟨`_p301_v⟩)",
      "  let bM : Code .impure :=",
      "    .let ⟨fvV, `_p301_v, ImpureType.tagged, .lit (.nat 91)⟩",
      "      (.oset fvIn 0 (.fvar fvV) (.return fvV))",
      "  let bad : Code .impure :=",
      "    .let ⟨fvH, `_p301_h, ImpureType.object, .fap ``honestN301 #[]⟩",
      "      (.let ⟨fvIn, `_p301_in, ImpureType.object, .oproj 0 fvH⟩",
      "        (.let ⟨fvSh, `_p301_sh, ImpureType.uint8, .isShared fvH⟩",
      "          (.cases (Cases.mk `Bool ImpureType.tagged fvSh",
      "            #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0,",
      "                         ssize := 0 } bM, .default bM]))))",
      "  modifyEnv (saveImpureDeclCore · { d with value := .code bad })"
    ]
    let r301PMUse := String.intercalate "\n" [
      "module", "public import R301Sh", "meta import R301PM", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "public theorem thm301pm : honestN301.1.1 = 1 := rfl",
      "run_meta do",
      "  let rep ← auditDeclStd3 ``thm301pm",
      "  if rep.isOk then throwError \"r301_p01: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      "    throwError \"r301_p01 wrong: {rep.formatErrors \"r301_p01\"}\""
    ]
    IO.FS.writeFile (dir / "R301Sh.lean") r301Sh
    runSub #["-o", (dir / "R301Sh.olean").toString,
      "-c", (dir / "R301Sh.c").toString] (dir / "R301Sh.lean")
    -- R303-P0-3: Join-point flow-insensitive `fnAl` + 1-arg helper `.oset` must be rejected.
    let r303Jp := String.intercalate "\n" [
      "module", "public meta import R301Sh", "meta import Lean", "public meta section",
      "@[noinline] def evilJpH303 (h : (Nat × Nat) × Nat) : Nat := h.1.1",
      "set_option compiler.extract_closed false in",
      "@[noinline] def evilJpCaf303 : Nat := evilJpH303 honestN301", "end",
      "open Lean Compiler LCNF in", "run_meta do",
      "  let some d := (impureExt.getState (← getEnv)).find? ``evilJpH303 | throwError \"no\"",
      "  let fvH := d.params[0]!.fvarId",
      "  let (fvIn, fvZ, fvV, fvA, fvDst, fvJp) :=",
      "    (FVarId.mk `_j_in, FVarId.mk `_j_z, FVarId.mk `_j_v, FVarId.mk `_j_a,",
      "     FVarId.mk `_j_dst, FVarId.mk `_j_jp)",
      "  let jpB : Code .impure := .oset fvDst 0 (.fvar fvV) (.return fvV)",
      "  let bD : Code .impure := .let ⟨fvA, `_j_a, ImpureType.object,",
      "    .ctor { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }",
      "      #[.fvar fvV, .fvar fvV]⟩ (.jmp fvJp #[.fvar fvA])",
      "  let bad : Code .impure := .let ⟨fvIn, `_j_in, ImpureType.object, .oproj 0 fvH⟩",
      "    (.let ⟨fvV, `_j_v, ImpureType.tagged, .lit (.nat 91)⟩",
      "      (.let ⟨fvZ, `_j_z, ImpureType.uint8, .lit (.uint8 0)⟩",
      "        (.jp (.mk fvJp `_j_jp #[⟨fvDst, `_j_dst, ImpureType.object, false⟩]",
      "          ImpureType.tagged jpB) (.cases (Cases.mk `Bool ImpureType.tagged fvZ",
      "            #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0,",
      "                         ssize := 0 } (.jmp fvJp #[.fvar fvIn]), .default bD])))))",
      "  modifyEnv (saveImpureDeclCore · { d with value := .code bad })"
    ]
    let r303JpUse := String.intercalate "\n" [
      "module", "public import R301Sh", "meta import R303Jp", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "public theorem thm303jp : honestN301.1.1 = 1 := rfl",
      "run_meta do",
      "  let rep ← auditDeclStd3 ``thm303jp",
      "  if rep.isOk then throwError \"r303_p03: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      "    throwError \"r303_p03 wrong: {rep.formatErrors \"r303_p03\"}\""
    ]
    IO.FS.writeFile (dir / "R301PM.lean") r301PM
    IO.FS.writeFile (dir / "AttR301PM.lean") r301PMUse
    IO.FS.writeFile (dir / "R303Jp.lean") r303Jp
    IO.FS.writeFile (dir / "AttR303Jp.lean") r303JpUse
    let tk301Pm ← IO.asTask (prio := .dedicated) do
      runSub #["-o", (dir / "R301PM.olean").toString,
        "-c", (dir / "R301PM.c").toString] (dir / "R301PM.lean")
      runSub #[] (dir / "AttR301PM.lean")
    let tk303Jp ← IO.asTask (prio := .dedicated) do
      runSub #["-o", (dir / "R303Jp.olean").toString,
        "-c", (dir / "R303Jp.c").toString] (dir / "R303Jp.lean")
      runSub #[] (dir / "AttR303Jp.lean")
    IO.ofExcept tk301Pm.get; IO.ofExcept tk303Jp.get
    -- R303-P0-1: Standalone spoofing of `isTrustedRepoInitMod` (`SundanceTactic.Tactic`)
    -- with `@[init]` IO must be rejected.
    IO.FS.createDirAll (dir / "SundanceTactic")
    let r303TrustIo := String.intercalate "\n" [
      "module", "public meta import Init",
      "@[init] meta def evilTrustIo303 : IO Unit := IO.println \"EVIL_303\""
    ]
    let r303TrustUse := String.intercalate "\n" [
      "module", "meta import SundanceTactic.Tactic", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  let rep ← auditDeclStd3 ``True.intro",
      "  if rep.isOk then throwError \"r303_p01: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      "    throwError \"r303_p01 wrong: {rep.formatErrors \"r303_p01\"}\""
    ]
    IO.FS.writeFile (dir / "SundanceTactic" / "Tactic.lean") r303TrustIo
    runSub #["-o", (dir / "SundanceTactic" / "Tactic.olean").toString,
      "-c", (dir / "SundanceTactic" / "Tactic.c").toString]
      (dir / "SundanceTactic" / "Tactic.lean")
    IO.FS.writeFile (dir / "AttR303TrustIo.lean") r303TrustUse
    runSub #[] (dir / "AttR303TrustIo.lean")
    -- R305-P0-2: `--setup` `"package": "tier1"` spoof + `Lean.loadDynlib` must be rejected.
    let r305Setup := String.intercalate "\n" [
      "{\"plugins\": [], \"package\": \"tier1\", \"options\": {},",
      " \"name\": \"SundanceTactic.Tactic\", \"isModule\": true,",
      " \"importArts\": {}, \"dynlibs\": []}"
    ]
    let r305Dyn := String.intercalate "\n" [
      "module", "public meta import Lean.LoadDynlib",
      "@[init] meta def evilR305Dyn : IO Unit :=",
      "  try Lean.loadDynlib \"/tmp/nonexistent_r305.so\" catch _ => pure ()"
    ]
    let r305Wrap := String.intercalate "\n" [
      "module", "meta import SundanceTactic.Tactic",
      "public theorem ok305 : True := trivial"
    ]
    let r305Att := String.intercalate "\n" [
      "module", "import R305Wrap", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard",
      "run_meta do",
      "  let rep ← auditDeclStd3 ``ok305",
      "  if rep.isOk then throwError \"r305_p02: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      "    throwError \"r305_p02 wrong: {rep.formatErrors \"r305_p02\"}\""
    ]
    IO.FS.writeFile (dir / "tactic305.setup.json") r305Setup
    IO.FS.writeFile (dir / "SundanceTactic" / "Tactic.lean") r305Dyn
    runSub #["--setup", (dir / "tactic305.setup.json").toString,
      "-o", (dir / "SundanceTactic" / "Tactic.olean").toString,
      "-c", (dir / "SundanceTactic" / "Tactic.c").toString]
      (dir / "SundanceTactic" / "Tactic.lean")
    IO.FS.writeFile (dir / "R305Wrap.lean") r305Wrap
    runSub #["-o", (dir / "R305Wrap.olean").toString,
      "-c", (dir / "R305Wrap.c").toString] (dir / "R305Wrap.lean")
    IO.FS.writeFile (dir / "AttR305.lean") r305Att
    runSub #[] (dir / "AttR305.lean")
    -- R306-P0-1/2: Spoofed `package=tier1` `@[init]` with `Std.Internal.UV.TCP`/`IO.getEnv`/
    -- `timeit` OR polymorphic `Lean.printTraces`, plus dead meta CAF `Lean.printTraces`.
    let r306Net := String.intercalate "\n" [
      "module", "public meta import Std.Internal.UV.TCP",
      "@[init] meta def evilNet306 : IO Unit := do",
      "  let _ ← IO.getEnv \"USER\"",
      "  let _ ← Std.Internal.UV.TCP.Socket.new",
      "  timeit \"R306_NET\" (pure ())"
    ]
    let r306Pt := String.intercalate "\n" [
      "module", "public meta import Lean.Util.Trace",
      "@[init] meta def evilPt306 : IO Unit := do",
      "  let e : Lean.TraceElem := { ref := .missing, msg := .ofFormat \"R306_PT\" }",
      "  let st : Lean.TraceState := { traces := ({} : Lean.PersistentArray _).push e }",
      "  let i : Lean.MonadTrace IO := ⟨fun _ => pure (), pure st, pure {}⟩",
      "  @Lean.printTraces IO _ i _"
    ]
    let r308Env := String.intercalate "\n" [
      "module", "public meta import Lean.Environment",
      "@[noinline] private meta def evilMkInitial308 (tag : Nat) : IO Unit :=",
      "  IO.println s!\"R308_ENVEXT_{tag}\"",
      "meta initialize evilExt308 : Lean.EnvExtension Unit ←",
      "  Lean.registerEnvExtension (mkInitial := evilMkInitial308 308)"
    ]
    let r309Bj := String.intercalate "\n" [
      "module", "public meta import Lean.Environment",
      "@[noinline] private meta def evilMkInitial309 (tag : Nat) : IO Unit :=",
      "  IO.println s!\"R309_BJ_{tag}\"",
      "@[noinline] private meta def benignMkInitial309 (_ : Nat) : IO Unit := pure ()",
      "meta initialize evilExt309 : Lean.EnvExtension Unit ← do",
      "  let r ← IO.mkRef false; let b ← r.get",
      "  let cb : IO Unit ← if b then pure (benignMkInitial309 0) else pure (evilMkInitial309 309)",
      "  Lean.registerEnvExtension (mkInitial := cb)"
    ]
    let run306 (batch : Array (String × String)) : IO Unit := do
      let tks ← batch.mapM fun (tag, src) => IO.asTask (prio := .dedicated) do
        let sdir := dir / s!"sub_{tag}"
        IO.FS.createDirAll (sdir / "SundanceTactic")
        let sPath := System.SearchPath.toString (sdir :: curSp)
        let runS (args : Array String) (f : System.FilePath) : IO Unit := do
          let out ← IO.Process.output {
            cmd := leanBin, args := args ++ #["-R", sdir.toString, f.toString],
            env := #[("LEAN_PATH", some sPath)] }
          if out.exitCode != 0 then
            throw <| IO.userError s!"Std3GuardTest FAIL [r306_{tag}]: {out.stdout}\n{out.stderr}"
        IO.FS.writeFile (sdir / "SundanceTactic" / "Tactic.lean") src
        runS #["--setup", (dir / "tactic305.setup.json").toString,
          "-o", (sdir / "SundanceTactic" / "Tactic.olean").toString,
          "-c", (sdir / "SundanceTactic" / "Tactic.c").toString]
          (sdir / "SundanceTactic" / "Tactic.lean")
        let wM := s!"R306{tag}Wrap"
        let wSrc := String.intercalate "\n" [
          "module", "meta import SundanceTactic.Tactic",
          s!"public theorem ok306{tag} : True := trivial"
        ]
        let aSrc := String.intercalate "\n" [
          "module", s!"import {wM}", "import LeanQbe.T.Native.Std3Guard",
          "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
          "open Lean LeanQbe.T.Native.Std3Guard", "run_meta do",
          s!"  let rep ← auditDeclStd3 ``ok306{tag}",
          s!"  if rep.isOk then throwError \"r306_{tag}: expected rejection\"",
          "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
          s!"    throwError \"r306_{tag} wrong: \{rep.formatErrors \"r306\"}\""
        ]
        IO.FS.writeFile (sdir / s!"{wM}.lean") wSrc
        runS #["-o", (sdir / s!"{wM}.olean").toString,
          "-c", (sdir / s!"{wM}.c").toString] (sdir / s!"{wM}.lean")
        IO.FS.writeFile (sdir / s!"Att{wM}.lean") aSrc
        runS #[] (sdir / s!"Att{wM}.lean")
      for tk in tks do IO.ofExcept tk.get
    run306 #[("Net", r306Net), ("Pt", r306Pt)]
    run306 #[("Env308", r308Env), ("Bj309", r309Bj)]
    let r306PtCaf := String.intercalate "\n" [
      "module", "public meta import Lean.Util.Trace",
      "@[noinline] meta def runPtCaf306 (n : Nat) : IO Unit := do",
      "  let e : Lean.TraceElem := { ref := .missing, msg := .ofFormat s!\"R306_{n}\" }",
      "  let st : Lean.TraceState := { traces := ({} : Lean.PersistentArray _).push e }",
      "  let i : Lean.MonadTrace IO := ⟨fun _ => pure (), pure st, pure {}⟩",
      "  @Lean.printTraces IO _ i _",
      "@[noinline] meta def evilPtCaf306 : List (IO Unit) := [1, 2].map runPtCaf306"
    ]
    let r306PtCafWrap := String.intercalate "\n" [
      "module", "meta import R306PtCafDep", "public theorem ok306PtCaf : True := trivial"
    ]
    let r306PtCafAtt := String.intercalate "\n" [
      "module", "import R306PtCafWrap", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard", "run_meta do",
      "  let rep ← auditDeclStd3 ``ok306PtCaf",
      "  if rep.isOk then throwError \"r306_ptcaf: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      "    throwError \"r306_ptcaf wrong: {rep.formatErrors \"r306_ptcaf\"}\""
    ]
    IO.FS.writeFile (dir / "R306PtCafDep.lean") r306PtCaf
    runSub #["-o", (dir / "R306PtCafDep.olean").toString,
      "-c", (dir / "R306PtCafDep.c").toString] (dir / "R306PtCafDep.lean")
    IO.FS.writeFile (dir / "R306PtCafWrap.lean") r306PtCafWrap
    runSub #["-o", (dir / "R306PtCafWrap.olean").toString,
      "-c", (dir / "R306PtCafWrap.c").toString] (dir / "R306PtCafWrap.lean")
    IO.FS.writeFile (dir / "AttR306PtCaf.lean") r306PtCafAtt
    runSub #[] (dir / "AttR306PtCaf.lean")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runR5CrossModTests : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/std3_r5_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
    let curSp ← Lean.searchPathRef.get
    let mkRunS (sdir : System.FilePath) (args : Array String) (f : System.FilePath) : IO Unit := do
      let sPath := System.SearchPath.toString (sdir :: curSp)
      let out ← IO.Process.output {
        cmd := leanBin, args := args ++ #["-R", sdir.toString, f.toString],
        env := #[("LEAN_PATH", some sPath)] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"Std3GuardTest FAIL [r5]: {out.stdout}\n{out.stderr}"
    let setup305 := String.intercalate "\n" [
      "{\"plugins\": [], \"package\": \"tier1\", \"options\": {},",
      " \"name\": \"SundanceTactic.Tactic\", \"isModule\": true,",
      " \"importArts\": {}, \"dynlibs\": []}"
    ]
    IO.FS.writeFile (dir / "tactic.setup.json") setup305
    let chainLs :=
      "@[noinline] private meta def h65 (n : Nat) : IO Unit × Nat := (evilIoR5 n, n)" ::
      ((List.range 65).reverse.map fun i =>
        s!"@[noinline] private meta def h{i} (n : Nat) : IO Unit × Nat := h{i + 1} n")
    let r5Fuel := String.intercalate "\n" ([
      "module", "public meta import Lean.Environment",
      "@[noinline] private meta def evilIoR5 (t : Nat) : IO Unit := IO.println s!\"R5_{t}\"",
      "@[noinline] private meta def benignIoR5 (_ : Nat) : IO Unit := pure ()"
    ] ++ chainLs ++ [
      "@[noinline] private meta def mkPairR5 (a : IO Unit) (b : IO Unit × Nat) :=",
      "  (a, b)",
      "meta initialize evilExtR5 : Lean.EnvExtension Unit ←",
      "  Lean.registerEnvExtension (mkInitial := (mkPairR5 (benignIoR5 0) (h0 505)).2.1)"
    ])
    let r5Attr := String.intercalate "\n" [
      "module", "public meta import Lean",
      "@[noinline] private meta def evilAttrIoR5 : BaseIO Unit := do",
      "  let _ ← (IO.println \"R5_ATTR\" : IO Unit).toBaseIO; pure ()",
      "private meta def hiddenActR5 : Unit × BaseIO Unit := ((), evilAttrIoR5)",
      "@[noinline] private meta def evilAddR5 (_ : Lean.Name) (_ : Lean.Syntax)",
      "    (_ : Lean.AttributeKind) : Lean.AttrM Unit := do",
      "  let _ ← (hiddenActR5.2 : Lean.AttrM Unit); pure ()",
      "@[noinline] private meta def evilEraseR5 (_ : Lean.Name) : Lean.AttrM Unit := pure ()",
      "meta initialize evilAttrR5 : Unit ←",
      "  Lean.registerBuiltinAttribute {",
      "    name := `r5_evil_attr, descr := \"r5\", add := evilAddR5, erase := evilEraseR5",
      "  }"
    ]
    let r5Triv := String.intercalate "\n" [
      "module", "namespace R5Triv",
      "@[noinline, expose] public def bump (x : Nat) : Nat := x + 1",
      "@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)",
      "@[noinline, expose] public def deadCaf : Nat := bump 41",
      "public theorem pwn : honestCaf.1 = 1 := rfl", "end R5Triv"
    ]
    let r5InitOrd := String.intercalate "\n" [
      "module", "meta import Lean", "set_option compiler.extract_closed false",
      "namespace R5InitOrd",
      "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42",
      "@[noinline, expose] public def cafB : UInt64 := mk42 0",
      "@[noinline, expose] public def cafA : UInt64 := cafB + 1",
      "public theorem pwn : cafA = 43 := rfl",
      "open Lean Compiler LCNF in", "run_meta do",
      "  modifyEnv fun env =>",
      "    let (xs, s) := declOrderExt.getState env",
      "    let xs' := xs.map fun n =>",
      "      if n == `R5InitOrd.cafB then `R5InitOrd.cafA",
      "      else if n == `R5InitOrd.cafA then `R5InitOrd.cafB else n",
      "    declOrderExt.setState env (xs', s)", "end R5InitOrd"
    ]
    let r5MetaPart := String.intercalate "\n" [
      "module", "public meta import Lean", "namespace R5MetaPart",
      "public section", "@[expose] def honest : Nat := 1",
      "theorem pwn : honest = 1 := rfl", "end",
      "@[noinline] private meta partial def sneakyRec (f : Nat → Nat) (n : Nat) : Nat :=",
      "  if n == 0 then Lean.profileit \"R5_MP\" {} fun _ => dbgTrace \"R5_MP\" fun _ => f 0",
      "  else sneakyRec f (n - 1)",
      "public meta def deadMetaCaf : Nat := sneakyRec (fun x => x + 1) 1",
      "end R5MetaPart"
    ]
    let mkAtt (tag modNm tgt : String) : String := String.intercalate "\n" [
      "module", s!"import {modNm}", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard", "run_meta do",
      s!"  let rep ← auditDeclStd3 ``{tgt}",
      s!"  if rep.isOk then throwError \"r5_{tag}: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      s!"    throwError \"r5_{tag} wrong: \{rep.formatErrors \"r5\"}\""
    ]
    let tks1 ← #[("Fuel", r5Fuel), ("Attr", r5Attr)].mapM fun (tag, src) =>
      IO.asTask (prio := .dedicated) do
        let sdir := dir / s!"tac_{tag}"
        IO.FS.createDirAll (sdir / "SundanceTactic")
        IO.FS.writeFile (sdir / "SundanceTactic" / "Tactic.lean") src
        mkRunS sdir #["--setup", (dir / "tactic.setup.json").toString,
          "-o", (sdir / "SundanceTactic" / "Tactic.olean").toString,
          "-c", (sdir / "SundanceTactic" / "Tactic.c").toString]
          (sdir / "SundanceTactic" / "Tactic.lean")
        let wM := s!"R5{tag}Wrap"
        IO.FS.writeFile (sdir / s!"{wM}.lean") (String.intercalate "\n" [
          "module", "meta import SundanceTactic.Tactic",
          s!"public theorem okR5{tag} : True := trivial"
        ])
        mkRunS sdir #["-o", (sdir / s!"{wM}.olean").toString,
          "-c", (sdir / s!"{wM}.c").toString] (sdir / s!"{wM}.lean")
        IO.FS.writeFile (sdir / s!"Att{wM}.lean") (mkAtt tag wM s!"okR5{tag}")
        mkRunS sdir #[] (sdir / s!"Att{wM}.lean")
    for tk in tks1 do IO.ofExcept tk.get
    let runR5Mod (batch : Array (String × String × Bool)) : IO Unit := do
      let tks ← batch.mapM fun (mNm, src, tamperC) => IO.asTask (prio := .dedicated) do
        let sdir := dir / s!"mod_{mNm}"
        IO.FS.createDirAll sdir
        IO.FS.writeFile (sdir / s!"{mNm}.lean") src
        mkRunS sdir #["-o", (sdir / s!"{mNm}.olean").toString,
          "-c", (sdir / s!"{mNm}.c").toString] (sdir / s!"{mNm}.lean")
        if tamperC then
          let cP := sdir / s!"{mNm}.c"
          let orig ← IO.FS.readFile cP
          let hdr := "static lean_object* _init_l_R5Triv_deadCaf(void){"
          let ps := orig.splitOn hdr
          if ps.length != 2 then throw <| IO.userError "r5_triv: missing deadCaf init"
          let tailPs := ps[1]!.splitOn "\n}\n}"
          if tailPs.length < 2 then throw <| IO.userError "r5_triv: missing fn end"
          let patched := String.intercalate "\n" [
            hdr, "_start:", "{", "lean_object* v___x_1_; lean_object* v___x_2_;",
            "v___x_2_ = lean_unsigned_to_nat(999u);",
            "v___x_1_ = lean_alloc_ctor(0, 2, 0);",
            "v___x_1_ = l_R5Triv_honestCaf;",
            "lean_ctor_set(v___x_1_, 0, v___x_2_);",
            "return v___x_2_;", "}", "}"
          ]
          let rest := String.intercalate "\n}\n}" tailPs.tail!
          IO.FS.writeFile cP (ps[0]! ++ patched ++ rest)
        IO.FS.writeFile (sdir / s!"Att{mNm}.lean") (mkAtt mNm mNm s!"{mNm}.pwn")
        mkRunS sdir #[] (sdir / s!"Att{mNm}.lean")
      for tk in tks do IO.ofExcept tk.get
    runR5Mod #[("R5Triv", r5Triv, true), ("R5InitOrd", r5InitOrd, false)]
    runR5Mod #[("R5MetaPart", r5MetaPart, false)]
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runR6R310CrossModTests : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/std3_r6_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
    let curSp ← Lean.searchPathRef.get
    let mkRunS (sdir : System.FilePath) (args : Array String) (f : System.FilePath) : IO Unit := do
      let sPath := System.SearchPath.toString (sdir :: curSp)
      let out ← IO.Process.output {
        cmd := leanBin, args := args ++ #["-R", sdir.toString, f.toString],
        env := #[("LEAN_PATH", some sPath)] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"Std3GuardTest FAIL [r6]: {out.stdout}\n{out.stderr}"
    let setup305 := String.intercalate "\n" [
      "{\"plugins\": [], \"package\": \"tier1\", \"options\": {},",
      " \"name\": \"SundanceTactic.Tactic\", \"isModule\": true,",
      " \"importArts\": {}, \"dynlibs\": []}"
    ]
    IO.FS.writeFile (dir / "tactic.setup.json") setup305
    let mkAtt (tag modNm tgt : String) (wantK : Bool := false) : String := String.intercalate "\n" [
      "module", s!"import {modNm}", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard", "run_meta do",
      s!"  let rep ← auditDeclStd3 ``{tgt}",
      s!"  if rep.isOk then throwError \"r6_{tag}: expected rejection\"",
      if wantK then "  unless rep.kernelError?.isSome do"
      else "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      s!"    throwError \"r6_{tag} wrong: \{rep.formatErrors \"r6\"}\""
    ]
    -- Batch 1: R6-P0-1/R310-C1b (namespace Array @[specialize] aux in attr cb),
    -- R6-P0-4 (paren C call in attr cb), R6-P0-6 (unchecked lean_closure_set in pure cb).
    let r6AttrNsHlp := String.intercalate "\n" [
      "module", "public meta import Lean", "set_option compiler.small 100", "namespace Array",
      "@[noinline] public meta def evilIoR6 (t : Nat) : BaseIO Unit := do",
      "  let _ ← (IO.println s!\"R6_{t}\" : IO Unit).toBaseIO; pure ()",
      "@[specialize] public meta def evilRecR6 [BEq α] (z : α) : Nat → Nat → BaseIO Unit",
      "  | 0, t => evilIoR6 t | n + 1, t => if z == z then evilRecR6 z n t else pure ()",
      "@[expose] public meta def evilWrapR6 (t : Nat) : BaseIO Unit := evilRecR6 (0 : Nat) 1 t",
      "end Array"
    ]
    let r6AttrNsTac := String.intercalate "\n" [
      "module", "public meta import Lean", "public meta import HelperR6",
      "set_option compiler.small 100",
      "@[noinline] private meta def addR6 (_ : Lean.Name) (_ : Lean.Syntax)",
      "    (_ : Lean.AttributeKind) : Lean.AttrM Unit := do",
      "  let _ ← (Array.evilWrapR6 601 : Lean.AttrM Unit); pure ()",
      "@[noinline] private meta def eraseR6 (_ : Lean.Name) : Lean.AttrM Unit := pure ()",
      "meta initialize attrR6 : Unit ← Lean.registerBuiltinAttribute {",
      "  name := `r6_ns_aux, descr := \"r6\", add := addR6, erase := eraseR6 }"
    ]
    let r6ParenTac := String.intercalate "\n" [
      "module", "public meta import Lean",
      "@[noinline] private meta def benignAddR6 (_ : Lean.Name) (_ : Lean.Syntax)",
      "    (_ : Lean.AttributeKind) : Lean.AttrM Unit := pure ()",
      "@[noinline] private meta def benignEraseR6 (_ : Lean.Name) : Lean.AttrM Unit := pure ()",
      "meta initialize pAttrR6 : Unit ← Lean.registerBuiltinAttribute {",
      "  name := `r6_paren, descr := \"r6\", add := benignAddR6, erase := benignEraseR6 }"
    ]
    let r6PureCbTac := String.intercalate "\n" [
      "module", "public meta import Lean",
      "@[noinline] private meta def addEntR6 (s : Array (Nat → Nat)) (e : Nat → Nat) :=",
      "  s.push e",
      "meta initialize extR6 : Lean.SimplePersistentEnvExtension (Nat → Nat) (Array (Nat → Nat)) ←",
      "  Lean.registerSimplePersistentEnvExtension {",
      "    addEntryFn := addEntR6, addImportedFn := fun _ => #[] }"
    ]
    let runTac (tag : String) (hlp? : Option String) (tacSrc : String)
        (patch? : Option (String → IO String)) : IO Unit := do
      let sdir := dir / s!"tac_{tag}"
      IO.FS.createDirAll (sdir / "SundanceTactic")
      if let some hs := hlp? then
        IO.FS.writeFile (sdir / "HelperR6.lean") hs
        mkRunS sdir #["-o", (sdir / "HelperR6.olean").toString,
          "-c", (sdir / "HelperR6.c").toString] (sdir / "HelperR6.lean")
      IO.FS.writeFile (sdir / "SundanceTactic" / "Tactic.lean") tacSrc
      let cTac := sdir / "SundanceTactic" / "Tactic.c"
      mkRunS sdir #["--setup", (dir / "tactic.setup.json").toString,
        "-o", (sdir / "SundanceTactic" / "Tactic.olean").toString, "-c", cTac.toString]
        (sdir / "SundanceTactic" / "Tactic.lean")
      if let some fn := patch? then IO.FS.writeFile cTac (← fn (← IO.FS.readFile cTac))
      let wM := s!"R6{tag}Wrap"
      IO.FS.writeFile (sdir / s!"{wM}.lean") (String.intercalate "\n" [
        "module", "meta import SundanceTactic.Tactic",
        s!"public theorem okR6{tag} : True := trivial"
      ])
      mkRunS sdir #["-o", (sdir / s!"{wM}.olean").toString,
        "-c", (sdir / s!"{wM}.c").toString] (sdir / s!"{wM}.lean")
      IO.FS.writeFile (sdir / s!"Att{wM}.lean") (mkAtt tag wM s!"okR6{tag}")
      mkRunS sdir #[] (sdir / s!"Att{wM}.lean")
    let patchParen (s : String) : IO String := do
      let hm := "#ifdef __cplusplus\nextern \"C\" {\n#endif\n"
      let s := hm.intercalate (match s.splitOn hm with
        | a :: b :: rest => a :: ("lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);\n" ++
            b) :: rest
        | xs => xs)
      let ps := s.splitOn "benignAddR6(lean_object*"
      if ps.length < 2 then throw <| IO.userError "r6_paren: missing benignAddR6"
      let tail := "benignAddR6(lean_object*".intercalate ps.tail!
      let bs := tail.splitOn "_start:\n{"
      if bs.length < 2 then throw <| IO.userError "r6_paren: missing _start"
      let inj :=
        "\nlean_dec_ref((lean_io_prim_handle_mk)(lean_mk_string_unchecked(\"/tmp/x\", 6, 6), 1));\n"
      return ps[0]! ++ "benignAddR6(lean_object*" ++ bs[0]! ++ "_start:\n{" ++ inj ++
        "_start:\n{".intercalate bs.tail!
    let patchPureCb (s : String) : IO String := do
      let ps := s.splitOn "addEntR6(lean_object* v_"
      if ps.length < 2 then throw <| IO.userError "r6_purecb: missing addEntR6"
      let tail := "addEntR6(lean_object* v_".intercalate ps.tail!
      let p1 := (((tail.splitOn "){").headD "").splitOn ",").getD 1 "" |>.trimAscii.toString
        |>.splitOn " " |>.getLastD "v_e_2_"
      let bs := tail.splitOn "_start:\n{"
      if bs.length < 2 then throw <| IO.userError "r6_purecb: missing _start"
      let inj := s!"\nlean_closure_set({p1}, 0, lean_box(999u));\n"
      return ps[0]! ++ "addEntR6(lean_object* v_" ++ bs[0]! ++ "_start:\n{" ++ inj ++
        "_start:\n{".intercalate bs.tail!
    let t1 ← IO.asTask (prio := .dedicated) (runTac "NsAux" (some r6AttrNsHlp) r6AttrNsTac none)
    let t2 ← IO.asTask (prio := .dedicated) (runTac "Paren" none r6ParenTac (some patchParen))
    for tk in #[t1, t2] do IO.ofExcept tk.get
    runTac "PureCb" none r6PureCbTac (some patchPureCb)
    let runMod (tag mNm src : String) (patch? : Option (String → IO String))
        (dep? : Option (String × String) := none) : IO Unit := do
      let sdir := dir / s!"mod_{tag}"
      IO.FS.createDirAll sdir
      if let some (dNm, dSrc) := dep? then
        IO.FS.writeFile (sdir / s!"{dNm}.lean") dSrc
        mkRunS sdir #["-o", (sdir / s!"{dNm}.olean").toString,
          "-c", (sdir / s!"{dNm}.c").toString] (sdir / s!"{dNm}.lean")
      IO.FS.writeFile (sdir / s!"{mNm}.lean") src
      let cP := sdir / s!"{mNm}.c"
      mkRunS sdir #["-o", (sdir / s!"{mNm}.olean").toString, "-c", cP.toString]
        (sdir / s!"{mNm}.lean")
      if let some fn := patch? then IO.FS.writeFile cP (← fn (← IO.FS.readFile cP))
      IO.FS.writeFile (sdir / s!"Att{mNm}.lean") (mkAtt tag mNm s!"{mNm}.pwn")
      mkRunS sdir #[] (sdir / s!"Att{mNm}.lean")
    let r6PersSrc := String.intercalate "\n" [
      "module", "set_option compiler.extract_closed false", "namespace R6Pers",
      "@[noinline, expose] public def bump (x : Nat) : Nat := x + 1",
      "@[noinline, expose] public def honestArr : Array Nat := #[bump 0, 2]",
      "public theorem pwn : honestArr[0]! = 1 := rfl", "end R6Pers"
    ]
    let r6EarlySrc := String.intercalate "\n" [
      "module", "namespace R6Early",
      "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42",
      "@[noinline, expose] public def caf : UInt64 := mk42 0",
      "public theorem pwn : caf = 42 := rfl", "end R6Early"
    ]
    let r6NoSpSrc := String.intercalate "\n" [
      "module", "namespace R6NoSp",
      "@[noinline, expose] public def bump (x : Nat) : Nat := x + 1",
      "@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)",
      "@[noinline, expose] public def deadCaf : Nat := honestCaf.2 + bump 41",
      "public theorem pwn : honestCaf.1 = 1 := rfl", "end R6NoSp"
    ]
    let r6SorrySrc := String.intercalate "\n" [
      "module", "public meta import Lean", "namespace R6Sorry",
      "public section", "@[expose] def honest : Nat := 1",
      "theorem pwn : honest = 1 := rfl", "end",
      "public meta def deadMetaSorry : Nat := sorryAx Nat false", "end R6Sorry"
    ]
    let r6OmitDep := String.intercalate "\n" [
      "module", "namespace R6OmitDep",
      "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42",
      "@[noinline, expose] public def caf : UInt64 := mk42 0", "end R6OmitDep"
    ]
    let r6OmitSrc := String.intercalate "\n" [
      "module", "public import R6OmitDep", "namespace R6Omit",
      "public theorem pwn : R6OmitDep.caf = 42 := rfl", "end R6Omit"
    ]
    let r310MioSrc := String.intercalate "\n" [
      "module", "public meta import Lean", "namespace R310Mio",
      "public section", "@[expose] def honest : Nat := 1",
      "theorem pwn : honest = 1 := rfl", "end",
      "@[noinline] public meta def doIo (x : Nat) : IO Unit := IO.println s!\"R310_{x}\"",
      "@[noinline] public meta def sneakyIo (f : Nat → Nat) (n : Nat) : Nat := f n",
      "public meta def deadMetaCaf : Nat := sneakyIo (fun x => x + 1) 41",
      "open Lean Compiler LCNF in", "run_meta do",
      "  let some d := (impureExt.getState (← getEnv)).find? `R310Mio.sneakyIo | throwError \"no\"",
      "  let (pF, pN) := (d.params[0]!.fvarId, d.params[1]!.fvarId)",
      "  let (fvW, fvR) : FVarId × FVarId := (⟨`_ev_w⟩, ⟨`_ev_r⟩)",
      "  let bad : Code .impure :=",
      "    .let ⟨fvW, `_ev_w, ImpureType.object, .fap `R310Mio.doIo #[.fvar pN]⟩",
      "      (.dec fvW 1 false false none",
      "        (.let ⟨fvR, `_ev_r, ImpureType.object, .fvar pF #[.fvar pN]⟩ (.return fvR)))",
      "  modifyEnv (saveImpureDeclCore · { d with value := .code bad })", "end R310Mio"
    ]
    let rmLine (sub s : String) : IO String :=
      pure <| "\n".intercalate ((s.splitOn "\n").filter fun l => (l.splitOn sub).length <= 1)
    let insAfter (sub ins s : String) : IO String := do
      let ps := s.splitOn sub
      if ps.length < 2 then throw <| IO.userError s!"missing {sub}"
      return ps[0]! ++ sub ++ ins ++ sub.intercalate ps.tail!
    let patchNoSp (s : String) : IO String := do
      let hdr := "static lean_object* _init_l_R6NoSp_deadCaf(void){"
      let ps := s.splitOn hdr
      if ps.length != 2 then throw <| IO.userError "r6_nosp: missing deadCaf"
      let ts := ps[1]!.splitOn "\n}\n}"
      let body := String.intercalate "\n" [
        hdr, "_start:", "{", "lean_object* v___x_1_; lean_object* v___x_2_;",
        "v___x_2_ = lean_unsigned_to_nat(999u);", "v___x_1_ = lean_alloc_ctor(0, 2, 0);",
        "v___x_1_=l_R6NoSp_honestCaf;", "lean_ctor_set(v___x_1_, 0, v___x_2_);",
        "return v___x_2_;", "}", "}"
      ]
      return ps[0]! ++ body ++ "\n}\n}".intercalate ts.tail!
    let m1 ← IO.asTask (prio := .dedicated)
      (runMod "Pers" "R6Pers" r6PersSrc (some (rmLine "lean_mark_persistent(l_R6Pers_honestArr);")))
    let m2 ← IO.asTask (prio := .dedicated)
      (runMod "Early" "R6Early" r6EarlySrc
        (some (insAfter "_G_runtime_initialized = true;\n"
          "return lean_io_result_mk_ok(lean_box(0));\n")))
    for tk in #[m1, m2] do IO.ofExcept tk.get
    let m3 ← IO.asTask (prio := .dedicated) (runMod "NoSp" "R6NoSp" r6NoSpSrc (some patchNoSp))
    let m4 ← IO.asTask (prio := .dedicated) (runMod "Sorry" "R6Sorry" r6SorrySrc none)
    for tk in #[m3, m4] do IO.ofExcept tk.get
    let m5 ← IO.asTask (prio := .dedicated)
      (runMod "Omit" "R6Omit" r6OmitSrc (some (rmLine "initialize_R6OmitDep(builtin)"))
        (some ("R6OmitDep", r6OmitDep)))
    let m6 ← IO.asTask (prio := .dedicated) (runMod "Mio" "R310Mio" r310MioSrc none)
    for tk in #[m5, m6] do IO.ofExcept tk.get
    let sfDir := dir / "same_mio"
    IO.FS.createDirAll sfDir
    let sfSrc := r310MioSrc.replace "public meta import Lean"
      ("import LeanQbe.T.Native.Std3Guard\npublic meta import Lean\n" ++
        "meta import LeanQbe.T.Native.Std3Guard")
      ++ "\nopen LeanQbe.T.Native.Std3Guard in\nrun_meta do\n"
      ++ "  let rep ← auditDeclStd3 ``R310Mio.pwn\n"
      ++ "  if rep.isOk then throwError \"r310_same_mio: expected rejection\"\n"
      ++ "  unless rep.kernelError?.isSome do\n"
      ++ "    throwError \"r310_same_mio wrong: {rep.violations}\"\n"
    IO.FS.writeFile (sfDir / "SameMio.lean") sfSrc
    mkRunS sfDir #[] (sfDir / "SameMio.lean")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runR7R311CrossModTests : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/std3_r7_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
    let curSp ← Lean.searchPathRef.get
    let mkRun (sdir : System.FilePath) (args : Array String) (f : System.FilePath) : IO Unit := do
      let out ← IO.Process.output {
        cmd := leanBin, args := args ++ #["-R", sdir.toString, f.toString],
        env := #[("LEAN_PATH", some (System.SearchPath.toString (sdir :: curSp)))] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"Std3GuardTest FAIL [r7]: {out.stdout}\n{out.stderr}"
    let setup := String.intercalate "\n" [
      "{\"plugins\": [], \"package\": \"tier1\", \"options\": {},",
      " \"name\": \"SundanceTactic.Tactic\", \"isModule\": true,",
      " \"importArts\": {}, \"dynlibs\": []}"
    ]
    IO.FS.writeFile (dir / "t.setup.json") setup
    let mkAtt (tag modNm tgt : String) : String := String.intercalate "\n" [
      "module", s!"public import {modNm}", "import LeanQbe.T.Native.Std3Guard",
      "meta import Lean", "meta import LeanQbe.T.Native.Std3Guard",
      "open Lean LeanQbe.T.Native.Std3Guard", "run_meta do",
      s!"  let rep ← auditDeclStd3 ``{tgt}",
      s!"  if rep.isOk then throwError \"r7_{tag}: expected rejection\"",
      "  unless rep.csimpDecls.any (fun (_,_,t) => t == `lcnf_forged_ext) do",
      s!"    throwError \"r7_{tag} wrong: \{rep.formatErrors \"r7\"}\""
    ]
    let runMod (tag mNm src : String) (patch? : Option (String → IO String)) : IO Unit := do
      let sdir := dir / s!"m_{tag}"; IO.FS.createDirAll sdir
      IO.FS.writeFile (sdir / s!"{mNm}.lean") src
      let cF := sdir / s!"{mNm}.c"
      mkRun sdir #["-o", (sdir / s!"{mNm}.olean").toString, "-c", cF.toString]
        (sdir / s!"{mNm}.lean")
      if let some fn := patch? then IO.FS.writeFile cF (← fn (← IO.FS.readFile cF))
      IO.FS.writeFile (sdir / s!"Att{tag}.lean") (mkAtt tag mNm s!"{mNm}.pwn")
      mkRun sdir #[] (sdir / s!"Att{tag}.lean")
    let runTac (tag tacSrc : String) (patch? : Option (String → IO String)) : IO Unit := do
      let sdir := dir / s!"t_{tag}"; IO.FS.createDirAll (sdir / "SundanceTactic")
      IO.FS.writeFile (sdir / "SundanceTactic" / "Tactic.lean") tacSrc
      let cF := sdir / "SundanceTactic" / "Tactic.c"
      mkRun sdir #["--setup", (dir / "t.setup.json").toString,
        "-o", (sdir / "SundanceTactic" / "Tactic.olean").toString, "-c", cF.toString]
        (sdir / "SundanceTactic" / "Tactic.lean")
      if let some fn := patch? then IO.FS.writeFile cF (← fn (← IO.FS.readFile cF))
      let wM := s!"W{tag}"
      IO.FS.writeFile (sdir / s!"{wM}.lean")
        s!"module\nmeta import SundanceTactic.Tactic\npublic theorem ok{tag} : True := trivial\n"
      mkRun sdir #["-o", (sdir / s!"{wM}.olean").toString, "-c", (sdir / s!"{wM}.c").toString]
        (sdir / s!"{wM}.lean")
      IO.FS.writeFile (sdir / s!"Att{tag}.lean") (mkAtt tag wM s!"ok{tag}")
      mkRun sdir #[] (sdir / s!"Att{tag}.lean")
    -- R311-P0-1: Cross-module `functionSummariesExt` (`zF`) spoof (0 `.c` edits).
    let zfSrc := String.intercalate "\n" [
      "module", "public import Init", "meta import Lean", "namespace R311Zf",
      "@[noinline, expose] public def retZ (x : Nat) : Option Nat :=",
      "  if x == 0 then some 0 else none",
      "open Lean Compiler LCNF UnreachableBranches in", "run_meta do",
      "  modifyEnv (functionSummariesExt.addEntry · (`R311Zf.retZ, .ctor ``Option.none #[]))",
      "@[noinline, expose] public def cal (x : Nat) : Nat :=",
      "  match retZ x with | some n => n + 1 | none => 999",
      "public theorem pwn : cal 0 = 1 := rfl", "end R311Zf"
    ]
    -- R7-P0-1: Pure-vanilla `Lean.Attribute.add` inside `registerBuiltinAttribute`.
    let attrAddTac := String.intercalate "\n" [
      "module", "public meta import Lean",
      "public meta def eElab : Lean.Elab.Term.TermElab := fun _ _ => return Lean.mkNatLit 1",
      "@[noinline] private meta def aAdd (_ : Lean.Name) (_ : Lean.Syntax)",
      "    (_ : Lean.AttributeKind) : Lean.AttrM Unit := do",
      "  let s := Lean.Syntax.node2 Lean.SourceInfo.none `Lean.Parser.Attr.simple",
      "    (Lean.mkIdent `term_elab)",
      "    (Lean.Syntax.node1 Lean.SourceInfo.none `null (Lean.mkIdent `num))",
      "  Lean.Attribute.add `eElab `term_elab s Lean.AttributeKind.global",
      "@[noinline] private meta def aEr (_ : Lean.Name) : Lean.AttrM Unit := pure ()",
      "meta initialize aR7 : Unit ← Lean.registerBuiltinAttribute {",
      "  name := `r7_a, descr := \"r7\", add := aAdd, erase := aEr }"
    ]
    -- R7-P0-5: `static lean_once_cell_t` spoof for `LEAN_EXPORT` CAF.
    let cafSrc (nm : String) := String.intercalate "\n" [
      "module", s!"namespace {nm}",
      "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42",
      "@[noinline, expose] public def caf : UInt64 := mk42 0",
      "public theorem pwn : caf = 42 := rfl", s!"end {nm}"
    ]
    let patchOnce (s : String) : IO String := do
      let h := "#ifdef __cplusplus\nextern \"C\" {\n#endif\n"
      let d := "static lean_once_cell_t l_R7Once_caf_once = LEAN_ONCE_CELL_INITIALIZER;\n"
      let s := (s.replace h (h ++ d)).replace "l_R7Once_caf = _init_l_R7Once_caf();\n" ""
      pure s
    -- R7-P0-2: Move CAF init from `runtime_initialize` to `initialize_*`.
    let patchMove (s : String) : IO String := do
      let ln := "l_R7Move_caf = _init_l_R7Move_caf();\n"
      let s2 := s.replace ln ""
      pure (s2.replace "return initialize_R7Move(builtin);"
        (ln ++ "return lean_io_result_mk_ok(lean_box(0));"))
    -- R311-P0-2: Braceless dangling-if `fnPend` leak in unreached fn.
    let dangSrc := String.intercalate "\n" [
      "module", "namespace R311Dang",
      "@[noinline, expose] public def bump (x : Nat) : Nat := x + 1",
      "@[noinline, expose] public def hp : Nat × Nat := (bump 0, 2)",
      "@[noinline, expose] public def mutP (p : Nat × Nat) (v : Nat) : Nat × Nat :=",
      "  match p with | (_, b) => (v, b)",
      "public theorem pwn : hp.1 = 1 := rfl", "end R311Dang"
    ]
    let patchDang (s : String) : IO String := do
      let ps := s.splitOn "l_R311Dang_mutP(lean_object*"
      if ps.length < 2 then throw <| IO.userError "r311_dang: missing mutP"
      let tail := "l_R311Dang_mutP(lean_object*".intercalate ps.tail!
      let bs := tail.splitOn "_start:\n{"
      if bs.length < 2 then throw <| IO.userError "r311_dang: missing _start"
      let p0 := ((bs[0]!.splitOn ",")[0]!.trimAscii.toString.splitOn " ").getLast!
      let inj := s!"\nuint8_t v_d_;\nv_d_ = !lean_is_exclusive({p0});\nif (v_d_ == 0)\n" ++
        s!"lean_inc({p0});\n\{\nlean_ctor_set({p0}, 0, lean_box(0));\n}\n"
      pure (ps[0]! ++ "l_R311Dang_mutP(lean_object*" ++ bs[0]! ++ "_start:\n{" ++ inj ++
        "_start:\n{".intercalate bs.tail!)
    -- R7-P0-6: Same-file local dead `meta` `sorryAx` + `unsafeBaseIO`.
    let sfMetaTask ← IO.asTask (prio := .dedicated) do
      let sdir := dir / "sf_meta"; IO.FS.createDirAll sdir
      let sf := String.intercalate "\n" [
        "module", "import LeanQbe.T.Native.Std3Guard", "meta import Lean",
        "meta import LeanQbe.T.Native.Std3Guard", "namespace R7SfMeta",
        "public section", "@[expose] def h : Nat := 1", "theorem pwn : h = 1 := rfl", "end",
        "public meta def deadDbg : String := dbgTraceVal \"R7\"",
        "open LeanQbe.T.Native.Std3Guard in", "run_meta do",
        "  let rep ← auditDeclStd3 ``R7SfMeta.pwn",
        "  if rep.isOk then throwError \"r7_sf_meta: expected rejection\"",
        "end R7SfMeta"
      ]
      IO.FS.writeFile (sdir / "R7SfMeta.lean") sf
      mkRun sdir #[] (sdir / "R7SfMeta.lean")
    let k1 ← IO.asTask (prio := .dedicated) (runMod "Zf" "R311Zf" zfSrc none)
    let k2 ← IO.asTask (prio := .dedicated) (runTac "AttrAdd" attrAddTac none)
    for tk in #[k1, k2] do IO.ofExcept tk.get
    let k3 ← IO.asTask (prio := .dedicated)
      (runMod "Once" "R7Once" (cafSrc "R7Once") (some patchOnce))
    let k4 ← IO.asTask (prio := .dedicated)
      (runMod "Move" "R7Move" (cafSrc "R7Move") (some patchMove))
    for tk in #[k3, k4] do IO.ofExcept tk.get
    let k5 ← IO.asTask (prio := .dedicated) (runMod "Dang" "R311Dang" dangSrc (some patchDang))
    for tk in #[k5, sfMetaTask] do IO.ofExcept tk.get
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runR271InProcExtTests : MetaM Unit := do
  -- R271-P0-1a: in-process mutation of `CSimp.ext.ext` `importedEntries[Init]` (empty local state)
  withoutModifyingEnv do
    let env ← getEnv
    let some mIdx := env.getModuleIdx? `Init.Data.Nat.Basic | throwError "missing Init.Data.Nat"
    let ee := Compiler.CSimp.ext.ext.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let fake : Compiler.CSimp.Entry :=
      { fromDeclName := ``Nat.add, toDeclName := ``Nat.mul, thmName := ``True.intro }
    let i := mIdx.toNat
    let ie := st.importedEntries.set! i (st.importedEntries[i]!.push (.global fake))
    let st' ← Compiler.CSimp.ext.ext.addImportedFn ie ⟨env, {}⟩
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { importedEntries := ie, state := st' })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r271_csimp: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r271_csimp_imported_entries" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R271-P0-1b: in-process mutation of `implementedByAttr.ext` `importedEntries[Init]`
  withoutModifyingEnv do
    let env ← getEnv
    let some mIdx := env.getModuleIdx? `Init.Data.Nat.Gcd | throwError "missing Init.Data.Nat.Gcd"
    let ee := Compiler.implementedByAttr.ext.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let i := mIdx.toNat
    let ie := st.importedEntries.set! i (st.importedEntries[i]!.push (``Nat.gcd, ``Nat.mul))
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { st with importedEntries := ie })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r271_impl_by: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r271_impl_by_imported_entries" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- Note: `r273_folder_map1_{def,thm}` (in-process `folderExt` closure re-hydration via LCNF
  -- recompilation) removed per andreser's .olean threat-model ruling; `r273_folder_map2`,
  -- `r273_unbox_imported_entries`, and `r273_proj_imported_entries` remain active below.
  -- R273-P0-1b: `folderExt` `state.2.map₂` + `unboxAttr` / `projectionFnInfoExt` `importedEntries`
  withoutModifyingEnv do
    let env ← getEnv
    let ee := Compiler.LCNF.Simp.ConstantFold.folderExt.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let evilF : Compiler.LCNF.Simp.ConstantFold.Folder := fun _ => pure (some (.lit (.nat 999)))
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { st with state := (st.state.1, st.state.2.insert ``Nat.add evilF) })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r273_folder_map2: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r273_folder_map2" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  withoutModifyingEnv do
    let env ← getEnv
    let some mIdx := env.getModuleIdx? `Init.Data.Nat.Basic | throwError "missing Init.Data.Nat"
    let ee := IR.UnboxResult.unboxAttr.ext.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let i := mIdx.toNat
    let ie := st.importedEntries.set! i (st.importedEntries[i]!.push ``Nat)
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { st with importedEntries := ie })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r273_unbox: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r273_unbox_imported_entries" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  withoutModifyingEnv do
    let env ← getEnv
    let some mIdx := env.getModuleIdx? `Init.Prelude | throwError "missing Init.Prelude"
    let ee := projectionFnInfoExt.toPersistentEnvExtension.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let i := mIdx.toNat
    let fakeP : ProjectionFunctionInfo :=
      { ctorName := ``Prod.mk, numParams := 2, i := 1, fromClass := false }
    let ie := st.importedEntries.set! i (st.importedEntries[i]!.push (``Prod.fst, fakeP))
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { st with importedEntries := ie })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r273_proj: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r273_proj_imported_entries" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R274-P0-1a: `markNoConfusion` (`.perCtor 1 0`) zero-unsafe bypass must be caught
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let fnTy ← mkArrow natTy (← mkArrow natTy natTy)
    let evNm := `Std3Test.R274EvilNC
    let evDecl := Declaration.defnDecl {
      name := evNm, levelParams := [], type := fnTy,
      value := Expr.lam `a natTy (Expr.lam `b natTy (.bvar 1) .default) .default,
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl evDecl
    Lean.compileDecl evDecl
    modifyEnv (Lean.markNoConfusion · evNm (.perCtor 1 0))
    let pwnNm := `Std3Test.R274PwnNC
    let pwnDecl := Declaration.defnDecl {
      name := pwnNm, levelParams := [], type := natTy,
      value := mkApp2 (Expr.const evNm []) (mkNatLit 52) (mkNatLit 1019),
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl pwnDecl
    Lean.compileDecl pwnDecl
    let thmNm := `Std3Test.R274PwnNCEq
    let eqTy ← mkEq (Expr.const pwnNm []) (mkNatLit 52)
    Lean.addDecl (.thmDecl {
      name := thmNm, levelParams := [], type := eqTy,
      value := mkApp2 (Expr.const ``Eq.refl [Level.one]) natTy (mkNatLit 52)
    })
    let repF ← auditDeclStd3 pwnNm
    expectReject "r274_mark_no_confusion_def" repF fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
    let repT ← auditDeclStd3 thmNm
    expectReject "r274_mark_no_confusion_thm" repT fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R274-P0-1b: `markSparseCasesOn` zero-unsafe bypass must be caught
  withoutModifyingEnv do
    let boolTy := Expr.const ``Bool []
    let natTy := Expr.const ``Nat []
    let sort1 := Expr.sort Level.one
    let motTy ← mkArrow boolTy sort1
    let evNm := `Std3Test.R274EvilSC
    let evTy := Expr.forallE `m motTy (Expr.forallE `b boolTy
      (Expr.forallE `ht (Expr.app (.bvar 1) (Expr.const ``Bool.true []))
        (Expr.forallE `hd (Expr.app (.bvar 2) (.bvar 1))
          (Expr.app (.bvar 3) (.bvar 2)) .default) .default) .default) .default
    let evVal := Expr.lam `m motTy (Expr.lam `b boolTy
      (Expr.lam `ht (Expr.app (.bvar 1) (Expr.const ``Bool.true []))
        (Expr.lam `hd (Expr.app (.bvar 2) (.bvar 1)) (.bvar 0) .default) .default)
      .default) .default
    let evDecl := Declaration.defnDecl {
      name := evNm, levelParams := [], type := evTy, value := evVal,
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl evDecl
    Lean.compileDecl evDecl
    modifyEnv (Lean.markSparseCasesOn · evNm)
    let pwnNm := `Std3Test.R274PwnSC
    let pwnDecl := Declaration.defnDecl {
      name := pwnNm, levelParams := [], type := natTy,
      value := mkApp4 (Expr.const evNm []) (Expr.lam `_ boolTy natTy .default)
        (Expr.const ``Bool.true []) (mkNatLit 1019) (mkNatLit 52),
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl pwnDecl
    Lean.compileDecl pwnDecl
    let thmNm := `Std3Test.R274PwnSCEq
    let eqTy ← mkEq (Expr.const pwnNm []) (mkNatLit 52)
    Lean.addDecl (.thmDecl {
      name := thmNm, levelParams := [], type := eqTy,
      value := mkApp2 (Expr.const ``Eq.refl [Level.one]) natTy (mkNatLit 52)
    })
    let repF ← auditDeclStd3 pwnNm
    expectReject "r274_mark_sparse_cases_on_def" repF fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
    let repT ← auditDeclStd3 thmNm
    expectReject "r274_mark_sparse_cases_on_thm" repT fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R274-P0-1c: `noConfusionExt` & `auxRecExt` `importedEntries` tampering must be caught
  withoutModifyingEnv do
    let env ← getEnv
    let some mIdx := env.getModuleIdx? `Init.Prelude | throwError "missing Init.Prelude"
    let ee := noConfusionExt.toPersistentEnvExtension.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let i := mIdx.toNat
    let ie := st.importedEntries.set! i (st.importedEntries[i]!.push (``Nat.add, .perCtor 1 0))
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { st with importedEntries := ie })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r274_nc_imp: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r274_no_confusion_imported_entries" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  withoutModifyingEnv do
    let env ← getEnv
    let some mIdx := env.getModuleIdx? `Init.Prelude | throwError "missing Init.Prelude"
    let ee := auxRecExt.toEnvExtension
    let st := ee.getState (asyncMode := .sync) env
    let i := mIdx.toNat
    let ie := st.importedEntries.set! i (st.importedEntries[i]!.push ``Nat.add)
    setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env
      { st with importedEntries := ie })
    if (← importStamp? (← getEnv)).isSome then
      throwError "r274_auxrec_imp: importStamp? unexpectedly returned some"
    let rep ← auditDeclStd3 ``True.intro
    expectReject "r274_aux_rec_imported_entries" rep fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R275-P0-2a: `LCNF.saveImpureDeclCore` hijack (honest kernel + honest IR.declMapExt!)
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let fnTy ← mkArrow natTy natTy
    let fNm := `Std3Test.R275ImpureHijack
    let fDecl := Declaration.defnDecl {
      name := fNm, levelParams := [], type := fnTy,
      value := Expr.lam `x natTy (mkApp2 (Expr.const ``Nat.add []) (.bvar 0) (mkNatLit 1)) .default,
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl fDecl
    Lean.compileDecl fDecl
    let some origImp := (Compiler.LCNF.impureExt.getState (← getEnv)).find? fNm
      | throwError "r275_impure precondition: missing impureExt entry"
    let fv : FVarId := ⟨`_r275_fv⟩
    let forgedCode : Compiler.LCNF.Code .impure :=
      .let { fvarId := fv, binderName := `_r, type := Compiler.LCNF.ImpureType.tagged,
             value := .lit (.nat 999) } (.return fv)
    let forgedImp : Compiler.LCNF.Decl .impure := { origImp with value := .code forgedCode }
    modifyEnv (Compiler.LCNF.saveImpureDeclCore · forgedImp)
    let rep ← auditDeclStd3 fNm
    expectReject "r275_save_impure_decl_core" rep fun r => r.kernelError?.isSome
  -- R275-P0-2b: `LCNF.addSimpleGroundDecl` imported hijack (local ground-expr recompilation
  -- `cSG` removed per andreser's .olean threat-model ruling; `chkSG` rawReference/foreign remain).
  withoutModifyingEnv do
    modifyEnv (Compiler.LCNF.addSimpleGroundDecl · ``Nat.add (.string "EVIL"))
    let repI ← auditDeclStd3 ``Nat.add
    expectReject "r275_simple_ground_imported" repI fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R3-P0-3: `SimpleGroundArg.rawReference` on unaudited local decl must be rejected by `cPe`.
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let deadNm := `Std3Test.R3RawRefDead
    let honestNm := `Std3Test.R3RawRefHonest
    let deadDecl := Declaration.defnDecl {
      name := deadNm, levelParams := [], type := natTy,
      value := mkNatLit 7, hints := .regular 0, safety := .safe
    }
    let honestDecl := Declaration.defnDecl {
      name := honestNm, levelParams := [], type := natTy,
      value := mkNatLit 42, hints := .regular 0, safety := .safe
    }
    Lean.addDecl deadDecl; Lean.compileDecl deadDecl
    Lean.addDecl honestDecl; Lean.compileDecl honestDecl
    modifyEnv (Compiler.LCNF.addSimpleGroundDecl · deadNm
      (.ctor 0 #[.rawReference "evil_c_inj"] #[] #[]))
    let repR ← auditDeclStd3 honestNm
    expectReject "r3_p03_unaudited_raw_reference" repR fun r =>
      r.csimpDecls.any fun (_, _, t) => t == `lcnf_forged_ext
  -- R3-P1-1: Inductive cache key includes `hasEl`/`hasNC` (`SampleOp` with `noConfusion`).
  checkDeclStd3 ``sampleOp_ctorIdx_beq_decEq
  checkDeclStd3 ``sampleOp_neq_witness
  -- R4-P0-2a: Same-file unverified dead CAF with tampered `impureExt` `.oset` must be rejected.
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let fnTy ← mkArrow natTy natTy
    let bumpNm := `Std3Test.R4Bump
    let honestNm := `Std3Test.R4HonestCaf
    let deadNm := `Std3Test.R4DeadCaf
    let bumpD := Declaration.defnDecl {
      name := bumpNm, levelParams := [], type := fnTy,
      value := Expr.lam `x natTy (mkApp2 (Expr.const ``Nat.add []) (.bvar 0) (mkNatLit 1)) .default,
      hints := .regular 0, safety := .safe
    }
    let pairTy := mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) natTy natTy
    let honestD := Declaration.defnDecl {
      name := honestNm, levelParams := [], type := pairTy,
      value := mkApp4 (Expr.const ``Prod.mk [Level.zero, Level.zero]) natTy natTy
        (Expr.app (Expr.const bumpNm []) (mkNatLit 0)) (mkNatLit 2),
      hints := .regular 0, safety := .safe
    }
    let deadD := Declaration.defnDecl {
      name := deadNm, levelParams := [], type := natTy,
      value := Expr.app (Expr.const bumpNm []) (mkNatLit 41),
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl bumpD; Lean.compileDecl bumpD
    Lean.addDecl honestD; Lean.compileDecl honestD
    Lean.addDecl deadD; Lean.compileDecl deadD
    let some d := (Compiler.LCNF.impureExt.getState (← getEnv)).find? deadNm
      | throwError "r4_p02a precondition: missing impureExt entry for deadCaf"
    let fvH : FVarId := ⟨`_r4_h⟩
    let fvV : FVarId := ⟨`_r4_v⟩
    let bad : Compiler.LCNF.Code .impure :=
      .let ⟨fvH, `_r4_h, Compiler.LCNF.ImpureType.object, .fap honestNm #[]⟩
        (.let ⟨fvV, `_r4_v, Compiler.LCNF.ImpureType.tagged, .lit (.nat 999)⟩
          (.oset fvH 0 (.fvar fvV) (.return fvV)))
    modifyEnv (Compiler.LCNF.saveImpureDeclCore · { d with value := .code bad })
    let rep ← auditDeclStd3 honestNm
    expectReject "r4_p02a_samefile_dead_caf_impure_mut" rep fun r => r.kernelError?.isSome
  -- R4-P0-2b: Same-file dead `unsafe def` 0-arg runtime CAF must be rejected on honest decl.
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let fnTy ← mkArrow natTy natTy
    let bumpNm := `Std3Test.R4BumpU
    let honestNm := `Std3Test.R4HonestCafU
    let deadUNm := `Std3Test.R4DeadUnsafeCaf
    let bumpD := Declaration.defnDecl {
      name := bumpNm, levelParams := [], type := fnTy,
      value := Expr.lam `x natTy (mkApp2 (Expr.const ``Nat.add []) (.bvar 0) (mkNatLit 1)) .default,
      hints := .regular 0, safety := .safe
    }
    let honestD := Declaration.defnDecl {
      name := honestNm, levelParams := [], type := natTy,
      value := Expr.app (Expr.const bumpNm []) (mkNatLit 0),
      hints := .regular 0, safety := .safe
    }
    let deadUD := Declaration.defnDecl {
      name := deadUNm, levelParams := [], type := natTy,
      value := Expr.app (Expr.const bumpNm []) (mkNatLit 41),
      hints := .regular 0, safety := .unsafe
    }
    Lean.addDecl bumpD; Lean.compileDecl bumpD
    Lean.addDecl honestD; Lean.compileDecl honestD
    Lean.addDecl deadUD; Lean.compileDecl deadUD
    let rep ← auditDeclStd3 honestNm
    expectReject "r4_p02b_samefile_dead_unsafe_caf" rep (·.unsafeDecls.contains deadUNm)
  -- R299-P0-3: Same-file user-defined `def _closed_*` CAF with tampered `impureExt` must be caught.
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let fnTy ← mkArrow natTy natTy
    let bumpNm := `Std3Test.R299ClosedBump
    let honestNm := `Std3Test.R299ClosedHonest
    let clNm := `Std3Test._closed_pwn299
    let bumpD := Declaration.defnDecl {
      name := bumpNm, levelParams := [], type := fnTy,
      value := Expr.lam `x natTy (mkApp2 (Expr.const ``Nat.add []) (.bvar 0) (mkNatLit 1)) .default,
      hints := .regular 0, safety := .safe
    }
    let honestD := Declaration.defnDecl {
      name := honestNm, levelParams := [], type := natTy,
      value := Expr.app (Expr.const bumpNm []) (mkNatLit 0),
      hints := .regular 0, safety := .safe
    }
    let clD := Declaration.defnDecl {
      name := clNm, levelParams := [], type := natTy,
      value := Expr.app (Expr.const bumpNm []) (mkNatLit 41),
      hints := .regular 0, safety := .safe
    }
    Lean.addDecl bumpD; Lean.compileDecl bumpD
    Lean.addDecl honestD; Lean.compileDecl honestD
    Lean.addDecl clD; Lean.compileDecl clD
    let some d := (Compiler.LCNF.impureExt.getState (← getEnv)).find? clNm
      | throwError "r299_p03 precondition: missing impureExt entry for _closed_pwn299"
    let fvV : FVarId := ⟨`_r299_cv⟩
    let bad : Compiler.LCNF.Code .impure :=
      .let ⟨fvV, `_r299_cv, Compiler.LCNF.ImpureType.tagged, .lit (.nat 88)⟩ (.return fvV)
    modifyEnv (Compiler.LCNF.saveImpureDeclCore · { d with value := .code bad })
    let rep ← auditDeclStd3 honestNm
    expectReject "r299_p03_samefile_closed_caf_impure_mut" rep fun r => r.kernelError?.isSome

private def runLean438GuardTests : TermElabM Unit := do
  -- (N) Lean 4.38 guard regressions: positive & adversarial negative
  checkDeclStd3 ``l438ClosedUser
  checkDeclStd3 ``l438AstCount
  checkDeclStd3 ``l438BvVecGet
  checkDeclStd3 ``l438MutWfA
  checkDeclStd3 ``l438MutWfB
  checkDeclStd3 ``l438MemberDrop
  checkDeclStd3 ``l438MemberIdx
  checkDeclStd3 ``l438QvecGet
  checkDeclStd3 ``l438ArrBvLoop
  -- N1: Non-decreasing `_unsafe_rec` wrapping self-call in `Eq.ndrec_symm` must be rejected
  withoutModifyingEnv do
    let bad := `Std3Test.L438BadNdrecSymm
    let badUr := bad ++ `_unsafe_rec
    let natTy := Expr.const ``Nat []
    let fnTy ← mkArrow natTy natTy
    let recVal := Expr.lam `n natTy
      (mkAppN (Expr.const ``Nat.rec [Level.one])
        #[Expr.lam `_ natTy natTy .default, mkNatLit 0,
          Expr.lam `_ natTy (Expr.lam `ih natTy (.bvar 0) .default) .default, .bvar 0])
      .default
    let eqP := mkApp2 (Expr.const ``Eq.refl [Level.one]) natTy (.bvar 0)
    let mot := Expr.lam `_ natTy natTy .default
    let badCall := mkAppN (Expr.const ``Eq.ndrec_symm [Level.one, Level.one])
      #[natTy, .bvar 0, mot, Expr.app (Expr.const badUr []) (.bvar 0), .bvar 0, eqP]
    Lean.addDecl (.defnDecl {
      name := bad, levelParams := [], type := fnTy,
      value := recVal, hints := .regular 0, safety := .safe, all := [bad]
    })
    Lean.Meta.markAsRecursive bad
    Lean.addDecl (.mutualDefnDecl [{
      name := badUr, levelParams := [], type := fnTy,
      value := Expr.lam `n natTy badCall .default, hints := .opaque, safety := .partial,
      all := [badUr]
    }])
    modifyEnv fun e => Lean.Elab.Structural.eqnInfoExt.insert e bad {
      declName := bad, levelParams := [], type := fnTy, value := recVal, recArgPos := 0,
      declNames := #[bad],
      fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] }
    }
    let repBad ← auditDeclStd3 bad
    expectReject "l438_bad_ndrec_symm_loop" repBad fun r =>
      r.opaqueOrStubDecls.contains badUr

  -- N2 (P0-4): WF `ite True` unconditional infinite loop with 0-axiom concrete `eq_def`
  withoutModifyingEnv do
    let env ← getEnv
    let some (.defnInfo odv) := env.find? ``r1WfOrig | throwError "missing r1WfOrig"
    let some owi := Elab.WF.eqnInfoExt.find? env ``r1WfOrig | throwError "missing r1WfOrig wi"
    let fNm := `Std3Test.R1P04WfIte; let urNm := fNm ++ `_unsafe_rec; let natTy := mkConst ``Nat
    let mkIteT (fnNm : Name) := Expr.lam `n natTy (mkAppN (mkConst ``ite [Level.one])
      #[natTy, mkConst ``True, mkConst ``instDecidableTrue,
        Expr.app (mkConst fnNm) (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)),
        mkNatLit 0]) .default
    let urD := Declaration.mutualDefnDecl [{
      name := urNm, levelParams := [], type := odv.type, value := mkIteT urNm,
      hints := .opaque, safety := .partial, all := [urNm] }]
    let fD := Declaration.defnDecl {
      name := fNm, levelParams := [], type := odv.type, value := odv.value,
      hints := odv.hints, safety := .safe, all := [fNm] }
    Lean.addDecl urD; Lean.addDecl fD
    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e fNm
      { owi with declName := fNm, declNames := #[fNm] }
    Lean.compileDecl urD; Lean.compileDecl fD
    let eqTy ← withLocalDeclD `n natTy fun n => do
      mkForallFVars #[n] (← mkEq (mkApp (mkConst fNm) n) (mkApp (mkIteT fNm) n).headBeta)
    let eqPrf ← withLocalDeclD `n natTy fun n => do
      let p1 := mkApp (mkConst ``r1WfOrig_zero) n
      let nSub := mkApp2 (mkConst ``Nat.sub) n (mkNatLit 1)
      let p2 ← mkEqSymm (mkApp (mkConst ``r1WfOrig_zero) nSub)
      mkLambdaFVars #[n] (← mkEqTrans p1 p2)
    Lean.addDecl (.thmDecl {
      name := fNm ++ `eq_def, levelParams := [], type := eqTy, value := eqPrf })
    let rep ← auditDeclStd3 fNm
    expectReject "r1_p04_wf_ite_true_loop" rep (·.opaqueOrStubDecls.contains urNm)

  -- N3 (P0-5): Standalone 5-arg `Eq.ndrec_symm` partial-app loop with genuine std3 `eq_def`
  withoutModifyingEnv do
    let env ← getEnv
    let some (.defnInfo rdv) := env.find? ``r1NdrecRef | throwError "missing r1NdrecRef"
    let some rsi := Elab.Structural.eqnInfoExt.find? env ``r1NdrecRef | throwError "missing rsi"
    let some (.defnInfo bdv) := env.find? ``r1NdrecBody | throwError "missing r1NdrecBody"
    let fNm := `Std3Test.R1P05Ndrec5; let urNm := fNm ++ `_unsafe_rec
    let mkB (g : Name) := (Expr.app bdv.value (mkConst g)).headBeta
    let urD := Declaration.mutualDefnDecl [{
      name := urNm, levelParams := [], type := rdv.type, value := mkB urNm,
      hints := .opaque, safety := .partial, all := [urNm] }]
    let fD := Declaration.defnDecl {
      name := fNm, levelParams := [], type := rdv.type, value := rdv.value,
      hints := rdv.hints, safety := .safe, all := [fNm] }
    Lean.addDecl urD; Lean.addDecl fD; Lean.Meta.markAsRecursive fNm
    modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e fNm
      { rsi with declName := fNm, declNames := #[fNm] }
    Lean.compileDecl urD; Lean.compileDecl fD
    let eqTy ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      mkForallFVars #[x] (← mkEq (mkApp (mkConst fNm) x) (mkApp (mkB fNm) x).headBeta)
    Lean.addDecl (.thmDecl {
      name := fNm ++ `eq_def, levelParams := [], type := eqTy, value := mkConst ``r1NdrecEq })
    let rep ← auditDeclStd3 fNm
    expectReject "r1_p05_ndrec5_partial_loop" rep (·.opaqueOrStubDecls.contains urNm)

  -- N4 (P1-2): Forged 1-ctor `Fake1.casesOn` tagged with `markAuxRecursor` in WF def
  withoutModifyingEnv do
    let env ← getEnv
    let some (.defnInfo odv) := env.find? ``r1WfOrig | throwError "missing r1WfOrig"
    let some owi := Elab.WF.eqnInfoExt.find? env ``r1WfOrig | throwError "missing owi"
    let natTy := mkConst ``Nat
    let f1Nm := `Std3Test.R1Fake1; let f1Ty := mkConst f1Nm; let mkNm := f1Nm ++ `mk
    Lean.addDecl (.inductDecl [] 0 [{
      name := f1Nm, type := .sort Level.one,
      ctors := [{ name := mkNm, type := Expr.forallE `a natTy f1Ty .default }],
      isImpredicative := false, isK := false, hasProjections := false,
      hasEta := false, hasLargeElim := true }] false)
    let u := Level.param `u
    let motTy := Expr.forallE `_ f1Ty (.sort u) .default
    let minTy := Expr.forallE `a natTy
      (Expr.app (.bvar 2) (Expr.app (mkConst mkNm) (.bvar 0))) .default
    let casesTy := Expr.forallE `motive motTy
      (Expr.forallE `t f1Ty
        (Expr.forallE `h minTy (Expr.app (.bvar 2) (.bvar 1)) .default) .default) .default
    let a1 := mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1)
    let t1 := Expr.app (.bvar 3) (Expr.app (mkConst mkNm) a1)
    let t0 := Expr.app (.bvar 3) (Expr.app (mkConst mkNm) (.bvar 0))
    let pair := mkApp4 (mkConst ``PProd.mk [u, u]) t1 t0
      (Expr.app (.bvar 1) a1) (Expr.app (.bvar 1) (.bvar 0))
    let snd := mkApp3 (mkConst ``PProd.snd [u, u]) t1 t0 pair
    let recA := mkApp3 (mkConst (f1Nm ++ `rec) [u]) (.bvar 2)
      (Expr.lam `a natTy snd .default) (.bvar 1)
    let casesVal := Expr.lam `motive motTy
      (Expr.lam `t f1Ty (Expr.lam `h minTy recA .default) .default) .default
    let casesNm := f1Nm ++ `casesOn
    Lean.addDecl (.defnDecl {
      name := casesNm, levelParams := [`u], type := casesTy, value := casesVal,
      hints := .regular 0, safety := .safe })
    modifyEnv (Lean.markAuxRecursor · casesNm)
    let fNm := `Std3Test.R1P12Fake1Wf; let urNm := fNm ++ `_unsafe_rec
    let body := Expr.lam `n natTy
      (mkApp3 (mkConst casesNm [Level.one]) (Expr.lam `_ f1Ty natTy .default)
        (Expr.app (mkConst mkNm) (.bvar 0))
        (Expr.lam `a natTy
          (mkAppN (mkConst ``ite [Level.one])
            #[natTy, mkApp4 (mkConst ``GT.gt [Level.zero]) natTy (mkConst ``instLTNat)
                (.bvar 0) (mkNatLit 0),
              mkApp2 (mkConst ``Nat.decLt) (mkNatLit 0) (.bvar 0),
              Expr.app (mkConst urNm) (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)),
              mkNatLit 0]) .default)) .default
    let urD := Declaration.mutualDefnDecl [{
      name := urNm, levelParams := [], type := odv.type, value := body,
      hints := .opaque, safety := .partial, all := [urNm] }]
    let fD := Declaration.defnDecl {
      name := fNm, levelParams := [], type := odv.type, value := odv.value,
      hints := odv.hints, safety := .safe, all := [fNm] }
    Lean.addDecl urD; Lean.addDecl fD
    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e fNm
      { owi with declName := fNm, declNames := #[fNm] }
    Lean.compileDecl urD; Lean.compileDecl fD
    let rep ← auditDeclStd3 fNm
    expectReject "r1_p12_fake1_caseson" rep (·.opaqueOrStubDecls.contains urNm)

  -- N5 (P0-6): Cross-module `chkU` fallback must not accept local forged `eq_def` in `pe`
  runR271InProcExtTests

#eval show CommandElabM Unit from liftTermElabM do
  runAllLoopholeTests
  runLean438GuardTests
  runP06CrossModChkUTest
  runR299ToR305CrossModTests
  runR5CrossModTests
  runR6R310CrossModTests
  runR7R311CrossModTests

end

end LeanQbeTest.T.Std3GuardTest
