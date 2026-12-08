module

import LeanQbe.T.LeanLCNF.Mono.Basic
meta import LeanQbe.T.LeanLCNF.Mono.Basic
meta import LeanQbe.T.LeanLCNF.Mono.ExtractElab
import LeanQbe.T.LeanLCNF.Mono.Sem
meta import LeanQbe.T.LeanLCNF.Mono.Sem
import LeanQbe.T.LeanLCNF.Mono.ToMono
meta import LeanQbe.T.LeanLCNF.Mono.ToMono
import LeanQbe.T.LeanLCNF.Mono.PullFunDecls
meta import LeanQbe.T.LeanLCNF.Mono.PullFunDecls
import LeanQbe.T.LeanLCNF.Mono.InlineSpecialize
meta import LeanQbe.T.LeanLCNF.Mono.InlineSpecialize
import LeanQbe.T.LeanLCNF.Mono.LambdaLifting
meta import LeanQbe.T.LeanLCNF.Mono.LambdaLifting
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Monomorphic LCNF AST, Real `.mono`/`.base` Extraction, & Verified Passes (`LcnfMonoPassesTest`)

Comprehensive differential execution, structural invariant, non-vacuity proof, and `<= std3`
axiom audit suite for **LP-3 (`LeanQbe.T.LeanLCNF.Mono.*`)**:
1. **Real Lean 4 `Phase.mono` Extraction (`lcnf_mono_of_lean!`)**:
   Extracts real `.mono` declarations with algebraic datatype `Alt.alt` constructor-parameter
   binders, `.jp`/`.jmp` join points, packed scalar + object structures (`.ctor`/`.proj`), and
   higher-order closures, checking `MEval` differential parity across `pullFunDeclsMod`,
   `inlineMod`, `lambdaLift`, and `specializeModWith`.
2. **Real Lean 4 `Phase.base` Extraction (`lcnf_base_of_lean!`)**:
   Extracts real polymorphic, `Nat`-cases, `Decidable`-cases, and local-`.fun_` `.base`
   declarations and runs differential `#guard` parity through
   `toMono → pullFunDeclsMod → inlineMod → lambdaLift`.
3. **Focused AST Transformation & Edge-Case `#guard`s**:
   Verifies local `.fun_` hoisting (`pullFunDecls`), capture-avoiding β-inlining (`inline` /
   `inlineMod`), higher-order closure specialization (`specializeCode` / `specializeModWith`), and
   nested closure capture conversion (`lambdaLift`).
4. **Non-Vacuous End-to-End Composed Pipeline Proofs & `<= std3` Axiom Audits**:
   Composes `toMono_sim → pullFunDecls_mmoduleOk → inlineMod_mmoduleOk → lambdaLift_mmoduleOk`
   and `specialize_mwp` on concrete non-empty specifications and checks every theorem is `<= std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfMonoPassesTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Mono
open LeanQbe.T.Native.Std3Guard

/-! ## 1. Real Lean 4 `Phase.mono` & `Phase.base` Benchmark Definitions -/

/-- Algebraic binary tree exercising `LcMonoAlt.alt` constructor-parameter binders in `.mono`. -/
inductive MonoTree where
  | leaf
  | branch (val : Nat) (left right : MonoTree)
  deriving Repr

/-- Mixed object + `UInt64` scalar structure exercising `LcFieldInfo` layout & `.proj`. -/
structure MonoPair where
  tagVal : Nat
  mask64 : UInt64
  deriving Repr

/-- Recursive tree fold exercising `LcMonoAlt.alt` constructor-parameter binders. -/
def monoTreeSum : MonoTree → Nat
  | .leaf => 0
  | .branch v l r => v + monoTreeSum l + monoTreeSum r

/-- Multi-arm branching function generating `.jp`/`.jmp` join points + `Alt.alt` binders. -/
def monoTreeStep (t : MonoTree) (bias : Nat) : Nat :=
  let base :=
    match t with
    | .leaf => bias + 1
    | .branch v l _ =>
      match l with
      | .leaf => v + bias
      | .branch lv _ _ => v + lv + bias
  if base < 10 then base * 2 else base + 100

/-- Structure construction and projection in `Phase.mono`. -/
@[noinline] def mkMonoPair (n : Nat) (m : UInt64) : MonoPair :=
  { tagVal := n + 1, mask64 := m }

def evalMonoPair (n : Nat) (m : UInt64) : Nat :=
  let p := mkMonoPair n m
  p.tagVal + p.mask64.toNat

/-- Higher-order combinator for `.mono` closure extraction & specialization tests. -/
@[noinline] def monoApplyTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

def monoAddOffsetTwice (k x : Nat) : Nat :=
  monoApplyTwice (fun y => y + k) x

/-- Polymorphic helper (`Type` parameter erased by `ToMono`). -/
@[noinline] def basePolyPick {α : Type} (chooseFirst : Bool) (a b : α) : α :=
  if chooseFirst then a else b

/-- Structural `Nat` pattern match (`Nat.zero`/`Nat.succ` lowered by `ToMono`). -/
def baseNatPredOr (n fallback : Nat) : Nat :=
  match n with
  | 0 => fallback
  | k + 1 => k

/-- `Decidable` branching (`Decidable.isFalse`/`isTrue` lowered to `uint8` `Bool` by `ToMono`). -/
def baseAbsDiff (a b : Nat) : Nat :=
  if a < b then b - a else a - b

/-- Polymorphic + `Nat` match + local closure function at `Phase.base`. -/
def baseClosureCalc (k x : Nat) : Nat :=
  let step := fun (y : Nat) => basePolyPick true (y + k) y
  step (baseNatPredOr x 7)

-- Extract real `Phase.mono` module directly from `getDeclAt? nm .mono`
lcnf_mono_of_lean! realMonoMod [monoTreeSum, monoTreeStep, evalMonoPair, monoAddOffsetTwice]

-- Extract real `Phase.base` module directly from `getDeclAt? nm .base`
lcnf_base_of_lean! realBaseMod [basePolyPick, baseNatPredOr, baseAbsDiff, baseClosureCalc]

/-! ## 2. Structural Inspection Helpers & Real Extraction `#guard`s -/

mutual
def countAltWithParams : LcMonoCode → Nat
  | .let_ _ _ _ k => countAltWithParams k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => countAltWithParams b + countAltWithParams k
  | .cases _ _ alts => countAltsWithParams alts
  | .jmp _ _ | .ret _ | .unreach _ => 0

def countAltsWithParams : List LcMonoAlt → Nat
  | [] => 0
  | .alt _ ps b :: rest =>
    (if ps.isEmpty then 0 else 1) + countAltWithParams b + countAltsWithParams rest
  | .dflt b :: rest => countAltWithParams b + countAltsWithParams rest
end

mutual
def countJps : LcMonoCode → Nat
  | .let_ _ _ _ k => countJps k
  | .fun_ _ _ _ b k => countJps b + countJps k
  | .jp _ _ _ b k => 1 + countJps b + countJps k
  | .cases _ _ alts => countAltsJps alts
  | .jmp _ _ | .ret _ | .unreach _ => 0

def countAltsJps : List LcMonoAlt → Nat
  | [] => 0
  | .alt _ _ b :: rest | .dflt b :: rest => countJps b + countAltsJps rest
end

def encMonoTree : MonoTree → PVal
  | .leaf => .ctor 0 [] []
  | .branch v l r => .ctor 1 [.nat v, encMonoTree l, encMonoTree r] []

def sampleMonoTree : MonoTree :=
  .branch 4 (.branch 2 .leaf .leaf) (.branch 9 .leaf (.branch 1 .leaf .leaf))

def nmTreeSum : String := (``monoTreeSum).toString
def nmTreeStep : String := (``monoTreeStep).toString
def nmEvalPair : String := (``evalMonoPair).toString
def nmAddTwice : String := (``monoAddOffsetTwice).toString

def nmBasePick : String := (``basePolyPick).toString
def nmBasePred : String := (``baseNatPredOr).toString
def nmBaseDiff : String := (``baseAbsDiff).toString
def nmBaseCalc : String := (``baseClosureCalc).toString

-- Verify real `.mono` extraction populated `Alt.alt` constructor-parameter binders & `.jp`s
#guard realMonoMod.decls.length >= 5
#guard (realMonoMod.decls.foldl (fun acc d => acc + countAltWithParams d.body) 0) >= 2
#guard (realMonoMod.decls.foldl (fun acc d => acc + countJps d.body) 0) >= 1

-- Pipeline transformations on `realMonoMod`
def realMonoPulled : LcMonoModule := pullFunDeclsMod realMonoMod
def realMonoInlined : LcMonoModule := inlineMod realMonoPulled
def realMonoLifted : LcMonoModule := lambdaLift realMonoInlined

#guard realMonoLifted.hasNoLocalFuns == true

-- Differential `MEval` parity on real `.mono` extracted functions across all passes
#guard MEval 60 realMonoMod nmTreeSum [encMonoTree sampleMonoTree] ==
  some (.ret (.nat (monoTreeSum sampleMonoTree)))
#guard MEval 60 realMonoLifted nmTreeSum [encMonoTree sampleMonoTree] ==
  some (.ret (.nat 16))

#guard MEval 60 realMonoMod nmTreeStep [encMonoTree .leaf, .nat 3] ==
  some (.ret (.nat (monoTreeStep .leaf 3)))
#guard MEval 60 realMonoLifted nmTreeStep [encMonoTree .leaf, .nat 3] ==
  some (.ret (.nat 8))
#guard MEval 60 realMonoLifted nmTreeStep [encMonoTree sampleMonoTree, .nat 5] ==
  some (.ret (.nat (monoTreeStep sampleMonoTree 5)))

#guard MEval 60 realMonoMod nmEvalPair [.nat 11, .bits 64 30#64] ==
  some (.ret (.nat (evalMonoPair 11 30)))
#guard MEval 60 realMonoLifted nmEvalPair [.nat 11, .bits 64 30#64] ==
  some (.ret (.nat 42))

#guard MEval 60 realMonoMod nmAddTwice [.nat 5, .nat 10] ==
  some (.ret (.nat (monoAddOffsetTwice 5 10)))
#guard MEval 60 realMonoInlined nmAddTwice [.nat 5, .nat 10] ==
  some (.ret (.nat 20))
#guard MEval 60 realMonoLifted nmAddTwice [.nat 5, .nat 10] ==
  some (.ret (.nat 20))

-- Pipeline transformations on `realBaseMod`: `ToMono → PullFunDecls → Inline → LambdaLifting`
def baseAsMono : LcMonoModule := toMono realBaseMod
def basePulled : LcMonoModule := pullFunDeclsMod baseAsMono
def baseInlined : LcMonoModule := inlineMod basePulled
def baseLifted : LcMonoModule := lambdaLift baseInlined

#guard baseLifted.hasNoLocalFuns == true

#guard MEval 60 baseAsMono nmBasePick [.erased, PVal.bool true, .nat 17, .nat 99] ==
  some (.ret (.nat 17))
#guard MEval 60 baseLifted nmBasePick [.erased, PVal.bool false, .nat 17, .nat 99] ==
  some (.ret (.nat 99))

#guard MEval 60 baseAsMono nmBasePred [.nat 0, .nat 42] == some (.ret (.nat 42))
#guard MEval 60 baseLifted nmBasePred [.nat 0, .nat 42] == some (.ret (.nat 42))
#guard MEval 60 baseAsMono nmBasePred [.nat 9, .nat 42] == some (.ret (.nat 8))
#guard MEval 60 baseLifted nmBasePred [.nat 9, .nat 42] == some (.ret (.nat 8))

#guard MEval 60 baseAsMono nmBaseDiff [.nat 3, .nat 10] == some (.ret (.nat (baseAbsDiff 3 10)))
#guard MEval 60 baseLifted nmBaseDiff [.nat 10, .nat 3] == some (.ret (.nat 7))

#guard MEval 60 baseAsMono nmBaseCalc [.nat 5, .nat 0] ==
  some (.ret (.nat (baseClosureCalc 5 0)))
#guard MEval 60 basePulled nmBaseCalc [.nat 5, .nat 0] == some (.ret (.nat 12))
#guard MEval 60 baseInlined nmBaseCalc [.nat 5, .nat 0] == some (.ret (.nat 12))
#guard MEval 60 baseLifted nmBaseCalc [.nat 5, .nat 0] == some (.ret (.nat 12))
#guard MEval 60 baseLifted nmBaseCalc [.nat 5, .nat 10] ==
  some (.ret (.nat (baseClosureCalc 5 10)))

/-! ## 3. Focused Pass Unit Fixtures (`PullFunDecls`, `Inline`, `Specialize`, `LambdaLifting`) -/

def pObj (id : Nat) : LcParam := { id := id, ty := .object }

/-- Fixture 1 (`PullFunDecls` + `Inline` + `LambdaLifting` with nested closures):
`nestedFn(a, b, c)`:
- `let tmp := a + a` (does NOT capture `b`)
- `fun g(y) := y + b` (does NOT use `tmp` -> hoisted above `let tmp` by `pullFunDecls`!)
- `fun h(x) := let u := g(x); u + tmp` (captures BOTH outer local `fun g` AND `tmp`!)
- `let res := h(c); return res` -/
def nestedClosureDecl : LcMonoDecl := {
  name := "nestedFn"
  params := [pObj 1, pObj 2, pObj 3]
  retTy := .object
  inline := false
  body :=
    .let_ 4 .object (.const "Nat.add" [.var 1, .var 1])
      (.fun_ 5 [pObj 6] .object
        (.let_ 7 .object (.const "Nat.add" [.var 6, .var 2]) (.ret (.var 7)))
        (.fun_ 8 [pObj 9] .object
          (.let_ 10 .object (.fvar 5 [.var 9])
            (.let_ 11 .object (.const "Nat.add" [.var 10, .var 4]) (.ret (.var 11))))
          (.let_ 12 .object (.fvar 8 [.var 3]) (.ret (.var 12)))))
}

def nestedClosureMod : LcMonoModule := {
  name := "NestedClosure"
  roots := ["nestedFn"]
  decls := [nestedClosureDecl]
  externs := []
}

-- Verify `pullFunDecls` hoists `fun 5` above `let 4` while keeping `fun 8` below `let 4`
#guard match pullFunDecls nestedClosureDecl.body with
  | .fun_ 5 _ _ _ (.let_ 4 _ _ (.fun_ 8 _ _ _ _)) => true
  | _ => false

-- Verify `MEval` parity across `pullFunDeclsMod`, `inlineMod`, and `lambdaLift`
#guard nestedClosureMod.hasNoLocalFuns == false
#guard (lambdaLift nestedClosureMod).hasNoLocalFuns == true
#guard (lambdaLift nestedClosureMod).decls.length == 3
#guard MEval 30 nestedClosureMod "nestedFn" [.nat 3, .nat 10, .nat 20] == some (.ret (.nat 36))
#guard MEval 30 (pullFunDeclsMod nestedClosureMod) "nestedFn" [.nat 3, .nat 10, .nat 20] ==
  some (.ret (.nat 36))
#guard MEval 30 (inlineMod nestedClosureMod) "nestedFn" [.nat 3, .nat 10, .nat 20] ==
  some (.ret (.nat 36))
#guard MEval 30 (lambdaLift nestedClosureMod) "nestedFn" [.nat 3, .nat 10, .nat 20] ==
  some (.ret (.nat 36))

/-- Fixture 2 (`Specialize` higher-order closure specialization):
- `addK(k, y) := y + k` (arity 2)
- `applyTwiceHo(f, x) := let r1 := f(x); let r2 := f(r1); return r2`
- `callerHo(k, x) := let clo := addK(k); let ans := applyTwiceHo(clo, x); return ans` -/
def addKDecl : LcMonoDecl := {
  name := "addK"
  params := [pObj 1, pObj 2]
  retTy := .object
  inline := false
  body := .let_ 3 .object (.const "Nat.add" [.var 2, .var 1]) (.ret (.var 3))
}

def applyTwiceHoDecl : LcMonoDecl := {
  name := "applyTwiceHo"
  params := [pObj 1, pObj 2]
  retTy := .object
  inline := false
  body :=
    .let_ 3 .object (.fvar 1 [.var 2])
      (.let_ 4 .object (.fvar 1 [.var 3])
        (.ret (.var 4)))
}

def callerHoDecl : LcMonoDecl := {
  name := "callerHo"
  params := [pObj 1, pObj 2]
  retTy := .object
  inline := false
  body :=
    .let_ 3 .object (.const "addK" [.var 1])
      (.let_ 4 .object (.const "applyTwiceHo" [.var 3, .var 2])
        (.ret (.var 4)))
}

def hoSpecEntry : Mono.SpecEntry := {
  specName := "applyTwiceHo__spec_addK"
  hoFn := "applyTwiceHo"
  hoArity := 2
  paramIdx := 0
  targetFn := "addK"
  targetAr := 2
  numCaps := 1
}

def hoMod : LcMonoModule := {
  name := "HoSpec"
  roots := ["callerHo"]
  decls := [addKDecl, applyTwiceHoDecl, callerHoDecl]
  externs := []
}

def hoSpecializedMod : LcMonoModule := specializeModWith [hoSpecEntry] hoMod

def isRewrittenCallerHo : Option LcMonoCode → Bool
  | some (.let_ 3 _ _ (.let_ 4 _ (.const "applyTwiceHo__spec_addK" [.var 1, .var 2]) _)) => true
  | _ => false

#guard (hoSpecializedMod.decls.find? (·.name == "applyTwiceHo__spec_addK")).isSome == true
#guard isRewrittenCallerHo ((hoSpecializedMod.decls.find? (·.name == "callerHo")).map (·.body)) ==
  true
#guard MEval 30 hoMod "callerHo" [.nat 7, .nat 20] == some (.ret (.nat 34))
#guard MEval 30 hoSpecializedMod "callerHo" [.nat 7, .nat 20] == some (.ret (.nat 34))

/-! ## 4. Non-Vacuous End-to-End Composed Pipeline Proofs (`<= std3`) -/

def e2eDblBaseDecl : LcBaseDecl := {
  name := "dbl"
  params := [{ id := 1, ty := .object, isIrrelevant := false }]
  retTy := .object
  inline := true
  body := .let_ 2 .object false (.const "Nat.add" [false, false] [.var 1, .var 1]) (.ret (.var 2))
}

def e2eComputeBaseDecl : LcBaseDecl := {
  name := "compute"
  params := [
    { id := 1, ty := .erased, isIrrelevant := true },
    { id := 2, ty := .object, isIrrelevant := false },
    { id := 3, ty := .object, isIrrelevant := false }
  ]
  retTy := .object
  inline := false
  body :=
    .cases (.natCases 3 .object
      (.ret (.var 2))
      { id := 4, ty := .object, isIrrelevant := false }
      (.let_ 5 .object false (.const "dbl" [false] [.var 4])
        (.fun_ 6 [{ id := 7, ty := .object, isIrrelevant := false }] .object
          (.let_ 8 .object false (.const "Nat.add" [false, false] [.var 7, .var 2])
            (.ret (.var 8)))
          (.let_ 9 .object false (.fvar 6 [.var 5])
            (.ret (.var 9))))))
}

def e2eBaseMod : LcBaseModule := {
  name := "E2EPipeline"
  roots := ["compute"]
  decls := [e2eDblBaseDecl, e2eComputeBaseDecl]
  externs := []
}

/-- Full 4-pass monomorphic pipeline applied to `e2eBaseMod`. -/
def e2eFinalMod : LcMonoModule :=
  lambdaLift (inlineMod (pullFunDeclsMod (toMono e2eBaseMod)))

#guard (toMono e2eBaseMod).hasNoLocalFuns == false
#guard e2eFinalMod.hasNoLocalFuns == true
#guard MEval 40 (toMono e2eBaseMod) "compute" [.erased, .nat 5, .nat 10] == some (.ret (.nat 23))
#guard MEval 40 e2eFinalMod "compute" [.erased, .nat 5, .nat 10] == some (.ret (.nat 23))
#guard MEval 40 e2eFinalMod "compute" [.erased, .nat 5, .nat 0] == some (.ret (.nat 5))

def e2eSpec : PEnv := fun fn args Q _ =>
  if fn = "dbl" then
    ∃ n, args = [.nat n] ∧ Q (.nat (n + n))
  else if fn = "compute" then
    ∃ tyVal k n, args = [tyVal, .nat k, .nat n] ∧
      Q (.nat (match n with | 0 => k | m + 1 => (m + m) + k))
  else
    False

/-- Non-vacuity witness: `e2eSpec "compute"` is inhabited on `[.erased, .nat 5, .nat 10]`. -/
theorem e2eSpec_nonvacuous :
    e2eSpec "compute" [.erased, .nat 5, .nat 10] (fun r => r = .nat 23) (fun _ => False) := by
  dsimp only [e2eSpec]
  simp only [↓reduceIte]
  exact ⟨.erased, 5, 10, rfl, rfl⟩

/-- `e2eSpec` assigns `False` to every reserved `"_._."` lifted-closure name. -/
theorem e2eSpec_reserved_free :
    ∀ f, isReservedLiftName f = true → ∀ as Q X, ¬ e2eSpec f as Q X := by
  intro f hf as Q X h
  dsimp only [e2eSpec] at h
  by_cases h1 : f = "dbl"
  · subst h1; simp [isReservedLiftName] at hf
  · rw [ite_eq_right h1] at h
    by_cases h2 : f = "compute"
    · subst h2; simp [isReservedLiftName] at hf
    · rw [ite_eq_right h2] at h
      exact h

/-- Source `Phase.base` correctness proof (`BModuleOk e2eSpec e2eBaseMod`). -/
theorem e2eBaseMod_ok : BModuleOk e2eSpec e2eBaseMod := by
  intro d hd as Q X hlen hspec
  dsimp only [e2eBaseMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd2
  · -- Declaration 1: `dbl`
    dsimp only [e2eDblBaseDecl, e2eSpec, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨n, rfl, hQ⟩
    have hadd : primP "Nat.add" [.nat n, .nat n] = some (.nat (n + n)) := rfl
    have hprim : pIsPrimName "Nat.add" = true := rfl
    have hoob : ("Nat.add" == "outOfBounds._redArg") = false := rfl
    simp only [bindBaseParams, BWp, BVal.wp, applyBoolMask, evalBaseArgs, evalBaseArg,
      PValEnv.set, Bool.false_eq_true, ↓reduceIte, hoob, hprim, hadd]
    exact hQ
  · rcases List.mem_cons.mp hd2 with rfl | hnil
    · -- Declaration 2: `compute`
      dsimp only [e2eComputeBaseDecl, e2eSpec] at hspec ⊢
      have hne : ("compute" = "dbl") ↔ False := by decide
      simp only [hne, ↓reduceIte] at hspec
      rcases hspec with ⟨tyVal, k, n, rfl, hQ⟩
      dsimp only [bindBaseParams, BWp, PValEnv.set, PValEnv.empty]
      cases n with
      | zero =>
        dsimp only [evalBaseArg, PValEnv.set]
        exact hQ
      | succ m =>
        dsimp only [BWp, BVal.wp, applyBoolMask, evalBaseArgs, evalBaseArg, PValEnv.set,
          MFEnv.erase, MFEnv.set, MFEnv.empty, valEnvErase, LcBaseModule.arityOf, e2eBaseMod,
          e2eDblBaseDecl, List.find?]
        have hdblOob : ("dbl" == "outOfBounds._redArg") = false := rfl
        have hdblPrim : pIsPrimName "dbl" = false := rfl
        have hdblEq : ("dbl" == "dbl") = true := rfl
        simp only [hdblOob, hdblPrim, hdblEq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil]
        refine ⟨fun r => r = .nat (m + m), fun _ => False, ?_, ?_, fun _ h => False.elim h⟩
        · dsimp only [e2eSpec]
          simp only [↓reduceIte]
          exact ⟨m, rfl, rfl⟩
        · rintro _ rfl
          dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, PValEnv.set, valEnvErase,
            MFEnv.set, MFEnv.erase, List.length_cons, List.length_nil, evalBaseArgs, evalBaseArg]
          have h56 : ¬ ((5 : Nat) = 6) := by decide
          simp only [h56, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
          refine ⟨fun r => r = .nat ((m + m) + k), fun _ => False, ?_, ?_,
            fun _ h => False.elim h⟩
          · refine ⟨trivial, ?_⟩
            have hadd : primP "Nat.add" [.nat (m + m), .nat k] = some (.nat ((m + m) + k)) := rfl
            have hprim : pIsPrimName "Nat.add" = true := rfl
            have hoob : ("Nat.add" == "outOfBounds._redArg") = false := rfl
            have h72 : ¬ ((2 : Nat) = 7) := by decide
            have h75 : ¬ ((2 : Nat) = 5) := by decide
            have h74 : ¬ ((2 : Nat) = 4) := by decide
            have h73 : ¬ ((2 : Nat) = 3) := by decide
            simp only [bindBaseParams, applyBoolMask, PValEnv.set, h72, h75, h74, h73,
              Bool.false_eq_true, ↓reduceIte, hoob, hprim, hadd]
          · rintro _ rfl
            exact hQ
    · nomatch hnil

/-- End-to-end composed 4-pass soundness theorem (`<= std3`):
`BModuleOk` on `e2eBaseMod` lifts through `ToMono`, `PullFunDecls`, `Inline`, and `LambdaLifting`
to `MModuleOk` on `e2eFinalMod` (with zero remaining local `.fun_` declarations). -/
theorem e2e_full_mono_pipeline_ok :
    let m1 := inlineMod (pullFunDeclsMod (toMono e2eBaseMod))
    e2eFinalMod.hasNoLocalFuns = true ∧
    MModuleOk (liftEnvΔ m1 (eraseEnv e2eSpec)) e2eFinalMod := by
  let m0 := toMono e2eBaseMod
  let mp := pullFunDeclsMod m0
  let mi := inlineMod mp
  have h0 : MModuleOk (eraseEnv e2eSpec) m0 := toMono_sim e2eBaseMod_ok
  have hp : MModuleOk (eraseEnv e2eSpec) mp := pullFunDecls_mmoduleOk h0
  have hnd : (mp.decls.map (·.name)).Nodup := by decide
  have hi : MModuleOk (eraseEnv e2eSpec) mi := inlineMod_mmoduleOk hnd hp
  have hfresh : LiftFreshEnv mi (eraseEnv e2eSpec) :=
    liftFreshEnv_of_reserved e2eSpec_reserved_free mi
  exact ⟨lambdaLift_noLocalFuns mi, lambdaLift_mmoduleOk hfresh hi⟩

/-- Non-vacuous end-to-end contract corollary: `e2eFinalMod`'s `"compute"` declaration provably
satisfies `MWp` for postcondition `r = .nat 23` on `[.erased, .nat 5, .nat 10]`. -/
theorem e2e_pipeline_contract_preserved :
    ∃ d ∈ e2eFinalMod.decls,
      d.name = "compute" ∧
      MWp e2eFinalMod.arityOf
        (liftEnvΔ (inlineMod (pullFunDeclsMod (toMono e2eBaseMod))) (eraseEnv e2eSpec))
        MFEnv.empty PJEnv.empty
        (PValEnv.empty.bindAll d.params [.erased, .nat 5, .nat 10])
        (fun r => r = .nat 23) (fun _ => False) d.body := by
  let mi := inlineMod (pullFunDeclsMod (toMono e2eBaseMod))
  have ⟨_, hok⟩ := e2e_full_mono_pipeline_ok
  have hdMem : e2eFinalMod.decls[2] ∈ e2eFinalMod.decls := List.getElem_mem (by decide)
  have hdName : (e2eFinalMod.decls[2]).name = "compute" := rfl
  have hdLen : ([.erased, .nat 5, .nat 10] : List PVal).length =
      (e2eFinalMod.decls[2]).params.length := rfl
  have hmiMem : "compute" ∈ allModuleNames mi := by decide
  have henvEq : liftEnvΔ mi (eraseEnv e2eSpec) "compute" = e2eSpec "compute" :=
    lambdaLift_env_eq_orig mi (eraseEnv e2eSpec) hmiMem
  have hspec' : liftEnvΔ mi (eraseEnv e2eSpec) (e2eFinalMod.decls[2]).name
      [.erased, .nat 5, .nat 10] (fun r => r = .nat 23) (fun _ => False) := by
    rw [hdName, henvEq]
    exact e2eSpec_nonvacuous
  exact ⟨e2eFinalMod.decls[2], hdMem, hdName,
    hok (e2eFinalMod.decls[2]) hdMem _ _ _ hdLen hspec'⟩

/-- Concrete higher-order specialization soundness demonstration (`specialize_mwp`):
rewriting `callerHo`'s closure call `applyTwiceHo (addK k) x` to monomorphic
`applyTwiceHo__spec_addK k x` preserves `MWp` for postcondition `r = .nat (x + k + k)`. -/
def hoDelta : PEnv := fun fn args Q _ =>
  if fn = "applyTwiceHo" then
    ∃ k x, args = [.clo "addK" 2 [.nat k], .nat x] ∧ Q (.nat (x + k + k))
  else
    False

theorem nonvac_specialize_addK_mwp (k x : Nat) :
    let ρ₀ := PValEnv.empty.bindAll callerHoDecl.params [.nat k, .nat x]
    MWp (extendSpecArity [hoSpecEntry] hoMod.arityOf) (extendSpecEnv [hoSpecEntry] hoDelta)
      MFEnv.empty PJEnv.empty ρ₀
      (fun r => r = .nat (x + k + k)) (fun _ => False)
      (specializeCode [hoSpecEntry] [] callerHoDecl.body) := by
  let ρ₀ := PValEnv.empty.bindAll callerHoDecl.params [.nat k, .nat x]
  have hwf : SpecEntriesWf hoMod.arityOf [hoSpecEntry] := by
    refine ⟨fun e he => ?_, by decide⟩
    rcases List.mem_singleton.mp he with rfl
    refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hDisj : ∀ e ∈ ([hoSpecEntry] : List Mono.SpecEntry),
      ∀ as Q X, ¬ hoDelta e.specName as Q X := by
    intro e he as Q X h
    rcases List.mem_singleton.mp he with rfl
    dsimp only [hoDelta, hoSpecEntry] at h
    have hne : ("applyTwiceHo__spec_addK" = "applyTwiceHo") ↔ False := by decide
    simp [hne] at h
  have hFree : ∀ g ∈ codeConsts callerHoDecl.body,
      ([hoSpecEntry] : List Mono.SpecEntry).find? (·.specName == g) = none := by
    intro g hg
    dsimp only [callerHoDecl, codeConsts, valConsts] at hg
    rcases List.mem_cons.mp hg with rfl | hg2
    · rfl
    · rcases List.mem_cons.mp hg2 with rfl | hnil
      · rfl
      · nomatch hnil
  have hsrc : MWp hoMod.arityOf hoDelta MFEnv.empty PJEnv.empty ρ₀
      (fun r => r = .nat (x + k + k)) (fun _ => False) callerHoDecl.body := by
    dsimp only [callerHoDecl, pObj, MWp, MVal.wp, ρ₀, PValEnv.bindAll, PValEnv.evalArgs,
      PValEnv.evalArg, PValEnv.set, PValEnv.empty, MFEnv.erase, MFEnv.empty,
      LcMonoModule.arityOf, hoMod, addKDecl, applyTwiceHoDecl, List.find?]
    have h1 : ("addK" == "outOfBounds._redArg") = false := rfl
    have h2 : pIsPrimName "addK" = false := rfl
    have h3 : ("addK" == "addK") = true := rfl
    have h4 : ("applyTwiceHo" == "outOfBounds._redArg") = false := rfl
    have h5 : pIsPrimName "applyTwiceHo" = false := rfl
    have h6 : ("addK" == "applyTwiceHo") = false := rfl
    have h7 : ("applyTwiceHo" == "applyTwiceHo") = true := rfl
    have h12 : ¬ ((1 : Nat) = 2) := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h12, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil]
    have hlt12 : (1 : Nat) < 2 := by decide
    have hnlt22 : ¬ ((2 : Nat) < 2) := by decide
    rw [ite_eq_left hlt12]
    have h23 : ¬ ((2 : Nat) = 3) := by decide
    simp only [h23, ↓reduceIte, List.length_cons, List.length_nil]
    rw [ite_eq_right hnlt22]
    refine ⟨fun r => r = .nat (x + k + k), fun _ => False, ?_, ?_, fun _ h => False.elim h⟩
    · dsimp only [hoDelta]
      simp only [↓reduceIte]
      exact ⟨k, x, rfl, rfl⟩
    · rintro _ rfl
      exact rfl
  exact specialize_mwp hwf hDisj callerHoDecl.body hFree
    (fun _ => MFOptLe.refl _) (fun _ hb => nomatch hb) hsrc

/-! ## 5. Strict `<= std3` Kernel Axiom & TCB Audits -/

-- Pure structural theorems (0 `@[extern]` float constants in transitive closure)
#assert_std3 LeanQbe.T.LeanLCNF.Mono.lambdaLift_noLocalFuns

-- Exact kernel axiom verification (`<= {propext, Classical.choice, Quot.sound}`) across all passes

/-- info: 'LeanQbe.T.LeanLCNF.Mono.MWp_frame_conseq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.MWp_frame_conseq

/-- info: 'LeanQbe.T.LeanLCNF.Mono.MWp_conseq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.MWp_conseq

/-- info: 'LeanQbe.T.LeanLCNF.Mono.MWp_env_agree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.MWp_env_agree

/-- info: 'LeanQbe.T.LeanLCNF.Mono.MWp_arity_agree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.MWp_arity_agree

/-- info: 'LeanQbe.T.LeanLCNF.Mono.toMono_sim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.toMono_sim

/-- info: 'LeanQbe.T.LeanLCNF.Mono.toMono_sim_idx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.toMono_sim_idx

/-- info: 'LeanQbe.T.LeanLCNF.Mono.pullFunDecls_mwp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.pullFunDecls_mwp

/-- info: 'LeanQbe.T.LeanLCNF.Mono.pullFunDecls_mmoduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.pullFunDecls_mmoduleOk

/-- info: 'LeanQbe.T.LeanLCNF.Mono.pullFunDecls_mmoduleOkIdx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.pullFunDecls_mmoduleOkIdx

/-- info: 'LeanQbe.T.LeanLCNF.Mono.inline_mwp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.inline_mwp

/-- info: 'LeanQbe.T.LeanLCNF.Mono.inlineMod_mmoduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.inlineMod_mmoduleOk

/-- info: 'LeanQbe.T.LeanLCNF.Mono.specialize_mwp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.specialize_mwp

/-- info: 'LeanQbe.T.LeanLCNF.Mono.lambdaLift_noLocalFuns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.lambdaLift_noLocalFuns

/-- info: 'LeanQbe.T.LeanLCNF.Mono.lambdaLift_env_eq_orig' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.lambdaLift_env_eq_orig

/-- info: 'LeanQbe.T.LeanLCNF.Mono.lambdaLift_mmoduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.lambdaLift_mmoduleOk

/-- info: 'LeanQbe.T.LeanLCNF.Mono.lambdaLift_mmoduleOk_clean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.lambdaLift_mmoduleOk_clean

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2eBaseMod_ok

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2e_full_mono_pipeline_ok

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2e_pipeline_contract_preserved

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms nonvac_specialize_addK_mwp

end LeanQbeTest.T.LcnfMonoPassesTest

end
