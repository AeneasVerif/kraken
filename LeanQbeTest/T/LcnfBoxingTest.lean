module

import LeanQbe.T.LeanLCNF.Basic
meta import LeanQbe.T.LeanLCNF.Basic
import LeanQbe.T.LeanLCNF.Sem.P
meta import LeanQbe.T.LeanLCNF.Sem.P
import LeanQbe.T.LeanLCNF.Sem.PLemmas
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
import LeanQbe.T.LeanLCNF.Mono.ExplicitBoxing
meta import LeanQbe.T.LeanLCNF.Mono.ExplicitBoxing
import LeanQbe.T.LeanLCNF.Mono.ToImpure
meta import LeanQbe.T.LeanLCNF.Mono.ToImpure
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End `ExplicitBoxing` & `ToImpure` Pipeline Test (`LcnfBoxingTest`)

M6 private-import leaf test suite for **LP-6a** (`ExplicitBoxing` + `ToImpure`):
1. **Real `.mono` & `.base` Extraction (`lcnf_mono_of_lean!`, `lcnf_base_of_lean!`)**:
   Composes `ToMono → PullFunDecls → InlineSpecialize → LambdaLifting → ExplicitBoxing → ToImpure`
   on real extracted declarations covering mixed `Nat` + `UInt64` + `UInt8` scalar structs,
   higher-order `UInt64` closures (`pap` + `_boxed` wrapper synthesis + `.box`/`.unbox`), algebraic
   trees with `Alt.alt` binders & `.jp` join points, and polymorphic base decls.
2. **Differential Execution Parity (`MEval` vs `PEval` vs Lean Ground Truth)** & AST `#guard`s:
   Verifies `_boxed` wrapper synthesis, `.box`/`.unbox` counts, `boxedNamesFresh`, `isImpureReady`,
   copy-elimination shadowing safety, and exact `MEval` = `PEval` = Lean ground-truth agreement.
3. **Non-Vacuous End-to-End Composed Proofs (`<= std3`)**:
   - Full 6-pass chain `BModuleOk → ... → PModuleOk` (`e2e_6pass_pmoduleOk`).
   - Mixed `UInt64` scalar + higher-order `pap` module (`e2e_scalar_ho_pmoduleOk` + corollary).
   - Measure-indexed recursive module (`e2e_rec_idx_pmoduleOk`).
4. **Strict `<= std3` Kernel Axiom Audits (`#assert_std3` + `#guard_msgs #print axioms`)**.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfBoxingTest

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Mono LeanQbe.T.Native.Std3Guard

/-! ## 1. Real Lean 4 `Phase.mono` & `Phase.base` Benchmark Definitions -/

/-- Algebraic binary tree exercising `Alt.alt` binders + join points through `ToImpure`. -/
inductive BoxTree where
  | leaf
  | node (v : Nat) (l r : BoxTree)
  deriving Repr

/-- Mixed object + `UInt64` + `UInt8` structure exercising `.ctor`/`.sset`/`.sproj` + boxing. -/
structure BoxRecord where
  label : Nat
  hi64  : UInt64
  flag8 : UInt8
  deriving Repr

/-- Recursive tree sum over `BoxTree`. -/
def boxTreeSum : BoxTree → Nat
  | .leaf => 0
  | .node v l r => v + boxTreeSum l + boxTreeSum r

/-- Multi-arm tree branch generating `.jp`/`.jmp` join points + `Alt.alt` binders. -/
def boxTreeScore (t : BoxTree) (bias : Nat) : Nat :=
  let raw :=
    match t with
    | .leaf => bias + 2
    | .node v l _ =>
      match l with
      | .leaf => v + bias
      | .node lv _ _ => v + lv + bias
  if raw < 12 then raw * 3 else raw + 50

/-- Structure constructor + projection across `Nat`, `UInt64`, and `UInt8`. -/
@[noinline] def mkBoxRecord (n : Nat) (h : UInt64) (f : UInt8) : BoxRecord :=
  { label := n + 1, hi64 := h + 3, flag8 := f }

def evalBoxRecord (n : Nat) (h : UInt64) (f : UInt8) : Nat :=
  let r := mkBoxRecord n h f
  r.label + r.hi64.toNat + r.flag8.toNat

/-- Higher-order combinator taking a `UInt64 → UInt64` closure (`pap` + `_boxed` wrapper!). -/
@[noinline] def applyU64Twice (f : UInt64 → UInt64) (x : UInt64) : UInt64 :=
  f (f x)

def addU64Twice (k x : UInt64) : UInt64 :=
  applyU64Twice (fun y => y + k) x

/-- Higher-order `Nat` combinator for boxed closure verification. -/
@[noinline] def applyNatTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

def addNatTwice (k x : Nat) : Nat :=
  applyNatTwice (fun y => y + k) x

/-- Polymorphic helper (`Type` param erased by `ToMono`). -/
@[noinline] def baseSwitch {α : Type} (b : Bool) (x y : α) : α :=
  if b then x else y

/-- Structural `Nat` match lowered by `ToMono`. -/
def baseDecOr (n dflt : Nat) : Nat :=
  match n with
  | 0 => dflt
  | k + 1 => k

/-- Full base pipeline benchmark: polymorphism + `Nat` match + local closure. -/
def basePipelineCalc (k x : Nat) : Nat :=
  let step := fun (y : Nat) => baseSwitch true (y + k) y
  step (baseDecOr x 9)

lcnf_mono_of_lean! realMonoMod
  [boxTreeSum, boxTreeScore, evalBoxRecord, addU64Twice, addNatTwice]

lcnf_base_of_lean! realBaseMod
  [baseSwitch, baseDecOr, basePipelineCalc]

/-! ## 2. Full 6-Pass Pipeline Execution & Differential `MEval` / `PEval` `#guard`s -/

mutual
def countMonoBoxes : LcMonoCode → Nat
  | .let_ _ _ (.box _ _) k | .let_ _ _ (.unbox _) k => 1 + countMonoBoxes k
  | .let_ _ _ _ k => countMonoBoxes k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => countMonoBoxes b + countMonoBoxes k
  | .cases _ _ alts => countMonoAltBoxes alts
  | .jmp _ _ | .ret _ | .unreach _ => 0

def countMonoAltBoxes : List LcMonoAlt → Nat
  | [] => 0
  | .alt _ _ b :: rest | .dflt b :: rest => countMonoBoxes b + countMonoAltBoxes rest
end

mutual
def countImpureBoxes : LcCode → Nat
  | .let_ _ _ (.box _ _) k | .let_ _ _ (.unbox _) k => 1 + countImpureBoxes k
  | .let_ _ _ _ k => countImpureBoxes k
  | .jp _ _ b k => countImpureBoxes b + countImpureBoxes k
  | .cases _ alts => countImpureAltBoxes alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => countImpureBoxes k
  | .jmp _ _ | .ret _ | .unreach => 0

def countImpureAltBoxes : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => countImpureBoxes b + countImpureAltBoxes rest
end

def encBoxTree : BoxTree → PVal
  | .leaf => .ctor 0 [] []
  | .node v l r => .ctor 1 [.nat v, encBoxTree l, encBoxTree r] []

def sampleBoxTree : BoxTree :=
  .node 5 (.node 3 .leaf .leaf) (.node 7 .leaf (.node 2 .leaf .leaf))

def nmTreeSum : String := (``boxTreeSum).toString
def nmTreeScore : String := (``boxTreeScore).toString
def nmEvalRec : String := (``evalBoxRecord).toString
def nmAddU64 : String := (``addU64Twice).toString
def nmAddNat : String := (``addNatTwice).toString
def nmBaseCalc : String := (``basePipelineCalc).toString

-- Full `.mono` pipeline: PullFunDecls → Inline → LambdaLift → ExplicitBoxing → ToImpure
def realMonoLifted : LcMonoModule := lambdaLift (inlineMod (pullFunDeclsMod realMonoMod))
def realMonoBoxed : LcMonoModule := explicitBoxing realMonoLifted
def realMonoImpure : LcModule := toImpure realMonoBoxed

-- Full 6-pass `.base` pipeline:
-- ToMono → PullFunDecls → Inline → LambdaLift → ExplicitBoxing → ToImpure
def realBaseLifted : LcMonoModule := lambdaLift (inlineMod (pullFunDeclsMod (toMono realBaseMod)))
def realBaseBoxed : LcMonoModule := explicitBoxing realBaseLifted
def realBaseImpure : LcModule := toImpure realBaseBoxed

-- Structural invariants on real extracted modules
#guard realMonoLifted.hasNoLocalFuns == true
#guard realMonoLifted.boxedNamesFresh == true
#guard realMonoBoxed.hasNoLocalFuns == true
#guard realMonoBoxed.isImpureReady == true
#guard (collectPapTargets realMonoLifted).length >= 2
#guard (synthBoxedWrappers realMonoLifted).length >= 2
#guard (realMonoBoxed.decls.foldl (fun a d => a + countMonoBoxes d.body) 0) >= 2
#guard (realMonoImpure.decls.foldl (fun a d => a + countImpureBoxes d.body) 0) >= 2
#guard realMonoImpure.papTargets.length >= 2

#guard realBaseLifted.hasNoLocalFuns == true
#guard realBaseLifted.boxedNamesFresh == true
#guard realBaseBoxed.hasNoLocalFuns == true
#guard realBaseBoxed.isImpureReady == true

-- Differential parity: MEval(lifted) == MEval(boxed) == PEval(impure) == Lean ground truth!
#guard MEval 60 realMonoLifted nmTreeSum [encBoxTree sampleBoxTree] ==
  some (.ret (.nat (boxTreeSum sampleBoxTree)))
#guard MEval 60 realMonoBoxed nmTreeSum [encBoxTree sampleBoxTree] ==
  some (.ret (.nat 17))
#guard PEval 60 realMonoImpure nmTreeSum [encBoxTree sampleBoxTree] ==
  some (.ret (.nat 17))

#guard MEval 60 realMonoLifted nmTreeScore [encBoxTree .leaf, .nat 4] ==
  some (.ret (.nat (boxTreeScore .leaf 4)))
#guard PEval 60 realMonoImpure nmTreeScore [encBoxTree .leaf, .nat 4] ==
  some (.ret (.nat 18))
#guard PEval 60 realMonoImpure nmTreeScore [encBoxTree sampleBoxTree, .nat 6] ==
  some (.ret (.nat (boxTreeScore sampleBoxTree 6)))

#guard MEval 60 realMonoLifted nmEvalRec [.nat 10, .bits 64 20#64, .bits 8 5#8] ==
  some (.ret (.nat (evalBoxRecord 10 20 5)))
#guard MEval 60 realMonoBoxed nmEvalRec [.nat 10, .bits 64 20#64, .bits 8 5#8] ==
  some (.ret (.nat 39))
#guard PEval 60 realMonoImpure nmEvalRec [.nat 10, .bits 64 20#64, .bits 8 5#8] ==
  some (.ret (.nat 39))

#guard MEval 60 realMonoLifted nmAddU64 [.bits 64 7#64, .bits 64 10#64] ==
  some (.ret (.bits 64 (addU64Twice 7 10)))
#guard MEval 60 realMonoBoxed nmAddU64 [.bits 64 7#64, .bits 64 10#64] ==
  some (.ret (.bits 64 24#64))
#guard PEval 60 realMonoImpure nmAddU64 [.bits 64 7#64, .bits 64 10#64] ==
  some (.ret (.bits 64 24#64))

#guard MEval 60 realMonoLifted nmAddNat [.nat 5, .nat 10] ==
  some (.ret (.nat (addNatTwice 5 10)))
#guard PEval 60 realMonoImpure nmAddNat [.nat 5, .nat 10] ==
  some (.ret (.nat 20))

#guard MEval 60 realBaseLifted nmBaseCalc [.nat 4, .nat 10] ==
  some (.ret (.nat (basePipelineCalc 4 10)))
#guard PEval 60 realBaseImpure nmBaseCalc [.nat 4, .nat 10] ==
  some (.ret (.nat 13))
#guard PEval 60 realBaseImpure nmBaseCalc [.nat 4, .nat 0] ==
  some (.ret (.nat 13))

-- Edge-case `#guard`: copy elimination under shadowing (`let y := copy x; let x := 99; ret y`)
def shadowCopyMod : LcMonoModule := {
  name := "ShadowCopy"
  roots := ["shadowCopy"]
  decls := [{
    name := "shadowCopy"
    params := [{ id := 1, ty := .object }]
    retTy := .object
    body :=
      .let_ 2 .object (.copy 1)
        (.let_ 1 .object (.lit (.nat 99))
          (.ret (.var 2)))
  }]
  externs := []
}

#guard shadowCopyMod.isImpureReady == true
#guard MEval 20 shadowCopyMod "shadowCopy" [.nat 42] == some (.ret (.nat 42))
#guard PEval 20 (toImpure shadowCopyMod) "shadowCopy" [.nat 42] == some (.ret (.nat 42))

/-! ## 3. Non-Vacuous End-to-End 6-Pass Composed Proof (`BModuleOk → ... → PModuleOk`) -/

def pObj (id : Nat) : LcParam := { id := id, ty := .object }
def pU64 (id : Nat) : LcParam := { id := id, ty := .uint64 }

def bDblDecl : LcBaseDecl := {
  name := "dbl"
  params := [{ id := 1, ty := .object, isIrrelevant := false }]
  retTy := .object
  inline := true
  body := .let_ 2 .object false (.const "Nat.add" [false, false] [.var 1, .var 1]) (.ret (.var 2))
}

def bCalcDecl : LcBaseDecl := {
  name := "calc"
  params := [
    { id := 1, ty := .erased, isIrrelevant := true },
    { id := 2, ty := .object, isIrrelevant := false },
    { id := 3, ty := .object, isIrrelevant := false }
  ]
  retTy := .object
  inline := false
  body :=
    .let_ 4 .object false (.const "dbl" [false] [.var 3])
      (.fun_ 5
        [{ id := 6, ty := .object, isIrrelevant := false },
         { id := 7, ty := .object, isIrrelevant := false }] .object
        (.let_ 8 .object false (.const "Nat.add" [false, false] [.var 6, .var 7])
          (.ret (.var 8)))
        (.let_ 9 .object false (.fvar 5 [.var 4, .var 2]) (.ret (.var 9))))
}

def bPipeMod : LcBaseModule := {
  name := "SixPassPipe"
  roots := ["calc"]
  decls := [bDblDecl, bCalcDecl]
  externs := []
}

def mPipeMi : LcMonoModule := inlineMod (pullFunDeclsMod (toMono bPipeMod))
def mPipeLifted : LcMonoModule := lambdaLift mPipeMi
def mPipeBoxed : LcMonoModule := explicitBoxing mPipeLifted
def pPipeImpure : LcModule := toImpure mPipeBoxed

#guard mPipeLifted.boxedNamesFresh == true
#guard mPipeLifted.isAllBoxed == true
#guard mPipeBoxed.isImpureReady == true
#guard PEval 40 pPipeImpure "calc" [.erased, .nat 5, .nat 10] == some (.ret (.nat 25))
#guard PEval 40 pPipeImpure "calc" [.erased, .nat 7, .nat 0] == some (.ret (.nat 7))

def bPipeSpec : PEnv := fun fn args Q _ =>
  if fn = "dbl" then
    ∃ n, args = [.nat n] ∧ Q (.nat (n + n))
  else if fn = "calc" then
    ∃ tyVal k n, args = [tyVal, .nat k, .nat n] ∧ Q (.nat ((n + n) + k))
  else False

private theorem bPipeSpec_reserved_free :
    ∀ f, isReservedLiftName f = true → ∀ as Q X, ¬ bPipeSpec f as Q X := by
  intro f hf as Q X h; dsimp only [bPipeSpec] at h
  by_cases h1 : f = "dbl"
  · subst h1; simp [isReservedLiftName] at hf
  · rw [ite_eq_right h1] at h; by_cases h2 : f = "calc"
    · subst h2; simp [isReservedLiftName] at hf
    · rw [ite_eq_right h2] at h; exact h

theorem bPipeMod_ok : BModuleOk bPipeSpec bPipeMod := by
  intro d hd as Q X _ hspec
  dsimp only [bPipeMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd2
  · dsimp only [bDblDecl, bPipeSpec, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨n, rfl, hQ⟩
    have hadd : primP "Nat.add" [.nat n, .nat n] = some (.nat (n + n)) := rfl
    have hprim : pIsPrimName "Nat.add" = true := rfl
    have hoob : ("Nat.add" == "outOfBounds._redArg") = false := rfl
    simp only [bindBaseParams, BWp, BVal.wp, applyBoolMask, evalBaseArgs, evalBaseArg,
      PValEnv.set, Bool.false_eq_true, ↓reduceIte, hoob, hprim, hadd]
    exact hQ
  · rcases List.mem_cons.mp hd2 with rfl | hnil
    · dsimp only [bCalcDecl, bPipeSpec] at hspec ⊢
      have hne : ("calc" = "dbl") ↔ False := by decide
      simp only [hne, ↓reduceIte] at hspec
      rcases hspec with ⟨tyVal, k, n, rfl, hQ⟩
      dsimp only [bindBaseParams, BWp, BVal.wp, applyBoolMask, evalBaseArgs, evalBaseArg,
        PValEnv.set, PValEnv.empty, MFEnv.erase, MFEnv.set, MFEnv.empty, valEnvErase,
        LcBaseModule.arityOf, bPipeMod, bDblDecl, List.find?]
      have hdblOob : ("dbl" == "outOfBounds._redArg") = false := rfl
      have hdblPrim : pIsPrimName "dbl" = false := rfl
      have hdblEq : ("dbl" == "dbl") = true := rfl
      simp only [hdblOob, hdblPrim, hdblEq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil]
      refine ⟨fun r => r = .nat (n + n), fun _ => False, ?_, ?_, fun _ h => False.elim h⟩
      · dsimp only [bPipeSpec]; simp only [↓reduceIte]; exact ⟨n, rfl, rfl⟩
      · rintro _ rfl
        dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, PValEnv.set, valEnvErase,
          MFEnv.set, MFEnv.erase, List.length_cons, List.length_nil, evalBaseArgs, evalBaseArg]
        have h45 : ¬ ((4 : Nat) = 5) := by decide
        have h25 : ¬ ((2 : Nat) = 5) := by decide
        have h24 : ¬ ((2 : Nat) = 4) := by decide
        have h23 : ¬ ((2 : Nat) = 3) := by decide
        simp only [h45, h25, h24, h23, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil]
        refine ⟨fun r => r = .nat ((n + n) + k), fun _ => False, ?_, ?_,
          fun _ h => False.elim h⟩
        · refine ⟨trivial, ?_⟩
          have hadd : primP "Nat.add" [.nat (n + n), .nat k] = some (.nat ((n + n) + k)) := rfl
          have hprim : pIsPrimName "Nat.add" = true := rfl
          have hoob : ("Nat.add" == "outOfBounds._redArg") = false := rfl
          have h67 : ¬ ((6 : Nat) = 7) := by decide
          simp only [bindBaseParams, applyBoolMask, PValEnv.set, h67,
            Bool.false_eq_true, ↓reduceIte, hoob, hprim, hadd]
        · rintro _ rfl; exact hQ
    · nomatch hnil

private theorem mPipeLifted_fresh : mPipeLifted.boxedNamesFresh = true := rfl
private theorem mPipeLifted_allBoxed : mPipeLifted.isAllBoxed = true := rfl
private theorem mPipeLifted_paps : collectPapTargets mPipeLifted = ["_._._______"] := rfl
private theorem mPipeLifted_ext : mPipeLifted.externs = [] := rfl
private theorem mPipeLifted_names :
    mPipeLifted.decls.map (·.name) = ["_._._______", "dbl", "calc"] := rfl
private theorem mPipeLifted_sigs :
    mPipeLifted.sigOf "_._._______" = some ([.object, .object], .object) ∧
    mPipeLifted.sigOf "dbl" = some ([.object], .object) ∧
    mPipeLifted.sigOf "calc" = some ([.erased, .object, .object], .object) := ⟨rfl, rfl, rfl⟩
private theorem mPipeMi_aux_eq :
    ∃ d₀, (liftDecls (liftPadLen mPipeMi) 0 mPipeMi.decls).2.2 = [d₀] ∧
      d₀.name = "_._._______" ∧ d₀.params.length = 2 :=
  ⟨(liftDecls (liftPadLen mPipeMi) 0 mPipeMi.decls).2.2[0]'(by decide), rfl, rfl, rfl⟩
private theorem mPipeMp_nodup :
    ((pullFunDeclsMod (toMono bPipeMod)).decls.map (·.name)).Nodup := by decide

/-- Full 6-pass composed soundness theorem (`<= std3`):
`BModuleOk` lifts through `ToMono → PullFunDecls → Inline → LambdaLifting → ExplicitBoxing →
ToImpure` to `PModuleOk` on `pPipeImpure`. -/
theorem e2e_6pass_pmoduleOk :
    PModuleOk (boxEnv mPipeLifted (liftEnvΔ mPipeMi (eraseEnv bPipeSpec))) pPipeImpure := by
  have h0 : MModuleOk (eraseEnv bPipeSpec) (toMono bPipeMod) := toMono_sim bPipeMod_ok
  have hp : MModuleOk (eraseEnv bPipeSpec) (pullFunDeclsMod (toMono bPipeMod)) :=
    pullFunDecls_mmoduleOk h0
  have hi : MModuleOk (eraseEnv bPipeSpec) mPipeMi := inlineMod_mmoduleOk mPipeMp_nodup hp
  have hLfresh : LiftFreshEnv mPipeMi (eraseEnv bPipeSpec) :=
    liftFreshEnv_of_reserved bPipeSpec_reserved_free mPipeMi
  have hL : MModuleOk (liftEnvΔ mPipeMi (eraseEnv bPipeSpec)) mPipeLifted :=
    lambdaLift_mmoduleOk hLfresh hi
  rcases mPipeMi_aux_eq with ⟨d₀, haux, hd0Nm, hd0PLen⟩
  have hLiftEq : ∀ g, liftEnvΔ mPipeMi (eraseEnv bPipeSpec) g =
      if g = d₀.name then auxDeclSpec mPipeLifted.arityOf (eraseEnv bPipeSpec) d₀
      else eraseEnv bPipeSpec g := fun g => by
    dsimp only [liftEnvΔ]; rw [haux]; rfl
  have hΔfresh : BoxFreshEnv mPipeLifted (liftEnvΔ mPipeMi (eraseEnv bPipeSpec)) := by
    intro f hf as Q X hcall
    rw [mPipeLifted_paps] at hf; rcases List.mem_singleton.mp hf with rfl
    have hbox : mkBoxedSym "_._._______" = "_._._______._boxed" := rfl
    rw [hLiftEq, hd0Nm, hbox] at hcall
    have hneAux : "_._._______._boxed" ≠ "_._._______" := by decide
    have hres : isReservedLiftName "_._._______._boxed" = true := rfl
    rw [ite_eq_right hneAux] at hcall
    exact bPipeSpec_reserved_free _ hres _ _ _ hcall
  have hPrimPap : PrimPapOk mPipeLifted (liftEnvΔ mPipeMi (eraseEnv bPipeSpec)) := by
    intro f hf hp; rw [mPipeLifted_paps] at hf; rcases List.mem_singleton.mp hf with rfl
    have hnp : pIsPrimName "_._._______" = false := rfl
    rw [hnp] at hp; cases hp
  have hAr : ∀ f pts rty, mPipeLifted.sigOf f = some (pts, rty) →
      ∀ as Q X, liftEnvΔ mPipeMi (eraseEnv bPipeSpec) f as Q X → as.length = pts.length := by
    intro f pts rty hsig as Q X hcall
    have hmem : f ∈ mPipeLifted.decls.map (·.name) := by
      unfold LcMonoModule.sigOf at hsig
      cases hd : mPipeLifted.decls.find? (·.name == f) with
      | some d =>
        have hdn : d.name = f :=
          beq_iff_eq.mp (find_eq_some_pred (p := fun (x : LcMonoDecl) => x.name == f) hd)
        exact hdn ▸ List.mem_map_of_mem (find_eq_some_mem hd)
      | none => rw [hd, mPipeLifted_ext] at hsig; cases hsig
    rw [mPipeLifted_names] at hmem
    have ⟨hsAux, hsDbl, hsCalc⟩ := mPipeLifted_sigs
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hsAux] at hsig; injection hsig with h'
      have hpt : pts = [.object, .object] := (Prod.mk.inj h').1.symm
      rw [hLiftEq, hd0Nm, ite_eq_left rfl] at hcall
      rw [hpt]; exact hcall.1.trans hd0PLen
    · rcases List.mem_cons.mp hrest with rfl | hrest2
      · rw [hsDbl] at hsig; injection hsig with h'
        have hpt : pts = [.object] := (Prod.mk.inj h').1.symm
        have hne : "dbl" ≠ d₀.name := by rw [hd0Nm]; decide
        rw [hLiftEq, ite_eq_right hne] at hcall
        dsimp only [eraseEnv, bPipeSpec] at hcall; simp only [↓reduceIte] at hcall
        rcases hcall with ⟨_, rfl, _⟩; simp [hpt]
      · rcases List.mem_cons.mp hrest2 with rfl | hnil
        · rw [hsCalc] at hsig; injection hsig with h'
          have hpt : pts = [.erased, .object, .object] := (Prod.mk.inj h').1.symm
          have hne : "calc" ≠ d₀.name := by rw [hd0Nm]; decide
          rw [hLiftEq, ite_eq_right hne] at hcall
          dsimp only [eraseEnv, bPipeSpec] at hcall
          have hne2 : ("calc" = "dbl") ↔ False := by decide
          simp only [hne2, ↓reduceIte] at hcall; rcases hcall with ⟨_, _, _, rfl, _⟩; simp [hpt]
        · nomatch hnil
  exact explicitBoxing_toImpure_pmoduleOk_allBoxed
    mPipeLifted_fresh mPipeLifted_allBoxed hΔfresh hPrimPap hAr hL

/-! ## 4. Non-Vacuous Mixed `UInt64` Scalar + Higher-Order `pap` Proof (`<= std3`) -/

def hoAddU64Decl : LcMonoDecl := {
  name := "addU64"
  params := [pU64 1, pU64 2]
  retTy := .uint64
  body := .let_ 3 .uint64 (.const "UInt64.add" [.var 1, .var 2]) (.ret (.var 3))
}

def hoApplyU64Decl : LcMonoDecl := {
  name := "applyU64"
  params := [pObj 1, pU64 2]
  retTy := .uint64
  body := .let_ 3 .uint64 (.fvar 1 [.var 2]) (.ret (.var 3))
}

def hoCallerU64Decl : LcMonoDecl := {
  name := "runAddU64"
  params := [pU64 1, pU64 2]
  retTy := .uint64
  body :=
    .let_ 3 .object (.const "addU64" [.var 1])
      (.let_ 4 .uint64 (.const "applyU64" [.var 3, .var 2])
        (.ret (.var 4)))
}

def hoScalarMod : LcMonoModule := {
  name := "HoScalar"
  roots := ["runAddU64"]
  decls := [hoAddU64Decl, hoApplyU64Decl, hoCallerU64Decl]
  externs := []
}

def hoScalarBoxed : LcMonoModule := explicitBoxing hoScalarMod
def hoScalarImpure : LcModule := toImpure hoScalarBoxed

-- Verify mixed scalar + HO `pap` triggers `_boxed` synthesis + `.box`/`.unbox` insertion
#guard hoScalarMod.isAllBoxed == false
#guard hoScalarMod.boxedNamesFresh == true
#guard hoScalarMod.boxTypedWf == true
#guard collectPapTargets hoScalarMod == ["addU64"]
#guard (hoScalarBoxed.decls.find? (·.name == "addU64._boxed")).isSome == true
#guard hoScalarBoxed.isImpureReady == true
#guard (hoScalarBoxed.decls.foldl (fun a d => a + countMonoBoxes d.body) 0) >= 4
#guard MEval 30 hoScalarMod "runAddU64" [.bits 64 11#64, .bits 64 31#64] ==
  some (.ret (.bits 64 42#64))
#guard MEval 30 hoScalarBoxed "runAddU64" [.bits 64 11#64, .bits 64 31#64] ==
  some (.ret (.bits 64 42#64))
#guard PEval 30 hoScalarImpure "runAddU64" [.bits 64 11#64, .bits 64 31#64] ==
  some (.ret (.bits 64 42#64))

def hoScalarSpec : PEnv := fun fn args Q _ =>
  if fn = "addU64" then
    ∃ a b : BitVec 64, args = [.bits 64 a, .bits 64 b] ∧ Q (.bits 64 (a + b))
  else if fn = "applyU64" then
    ∃ k x : BitVec 64, args = [.clo "addU64" 2 [.bits 64 k], .bits 64 x] ∧ Q (.bits 64 (k + x))
  else if fn = "runAddU64" then
    ∃ k x : BitVec 64, args = [.bits 64 k, .bits 64 x] ∧ Q (.bits 64 (k + x))
  else False

theorem hoScalarMod_ok : MModuleOk hoScalarSpec hoScalarMod := by
  intro d hd as Q X _ hspec
  dsimp only [hoScalarMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd2
  · dsimp only [hoAddU64Decl, hoScalarSpec, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨a, b, rfl, hQ⟩
    have hadd : primP "UInt64.add" [.bits 64 a, .bits 64 b] = some (.bits 64 (a + b)) := rfl
    have hprim : pIsPrimName "UInt64.add" = true := rfl
    have hoob : ("UInt64.add" == "outOfBounds._redArg") = false := rfl
    have h12 : ¬ ((1 : Nat) = 2) := by decide
    simp only [pU64, PValEnv.bindAll, PValEnv.set, MWp, MVal.wp, PValEnv.evalArgs, PValEnv.evalArg,
      hoob, hprim, h12, Bool.false_eq_true, ↓reduceIte, hadd]
    exact hQ
  · rcases List.mem_cons.mp hd2 with rfl | hd3
    · dsimp only [hoApplyU64Decl, hoScalarSpec] at hspec ⊢
      have hne : ("applyU64" = "addU64") ↔ False := by decide
      simp only [hne, ↓reduceIte] at hspec
      rcases hspec with ⟨k, x, rfl, hQ⟩
      have h12 : ¬ ((1 : Nat) = 2) := by decide
      simp only [pObj, pU64, PValEnv.bindAll, PValEnv.set, MWp, MVal.wp, PValEnv.evalArgs,
        PValEnv.evalArg, MFEnv.empty, h12, List.isEmpty, Bool.false_eq_true, ↓reduceIte]
      simp [PApply]
      refine ⟨fun r => r = .bits 64 (k + x), fun _ => False, ?_, ?_, fun _ h => False.elim h⟩
      · dsimp only [hoScalarSpec]; simp only [↓reduceIte]; exact ⟨k, x, rfl, rfl⟩
      · rintro _ rfl; exact hQ
    · rcases List.mem_cons.mp hd3 with rfl | hnil
      · dsimp only [hoCallerU64Decl, hoScalarSpec] at hspec ⊢
        have hne1 : ("runAddU64" = "addU64") ↔ False := by decide
        have hne2 : ("runAddU64" = "applyU64") ↔ False := by decide
        simp only [hne1, hne2, ↓reduceIte] at hspec
        rcases hspec with ⟨k, x, rfl, hQ⟩
        have hoob1 : ("addU64" == "outOfBounds._redArg") = false := rfl
        have hpr1 : pIsPrimName "addU64" = false := rfl
        have har1 : hoScalarMod.arityOf "addU64" = some 2 := rfl
        have hoob2 : ("applyU64" == "outOfBounds._redArg") = false := rfl
        have hpr2 : pIsPrimName "applyU64" = false := rfl
        have har2 : hoScalarMod.arityOf "applyU64" = some 2 := rfl
        have h12 : ¬ ((1 : Nat) = 2) := by decide
        have h23 : ¬ ((2 : Nat) = 3) := by decide
        simp only [pU64, PValEnv.bindAll, PValEnv.set, MWp, MVal.wp, PValEnv.evalArgs,
          PValEnv.evalArg, hoob1, hpr1, har1, h12, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil]
        have hlt12 : (1 : Nat) < 2 := by decide
        rw [ite_eq_left hlt12]
        simp only [hoob2, hpr2, har2, h23, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil]
        refine ⟨fun r => r = .bits 64 (k + x), fun _ => False, ?_, ?_, fun _ h => False.elim h⟩
        · dsimp only [hoScalarSpec]
          have hne3 : ("applyU64" = "addU64") ↔ False := by decide
          simp only [hne3, ↓reduceIte]; exact ⟨k, x, rfl, rfl⟩
        · rintro _ rfl; exact hQ
      · nomatch hnil

/-- Non-vacuous mixed-scalar + higher-order `ExplicitBoxing → ToImpure` proof (`<= std3`). -/
theorem e2e_scalar_ho_pmoduleOk :
    PModuleOk (boxEnv hoScalarMod hoScalarSpec) hoScalarImpure := by
  have hfresh : hoScalarMod.boxedNamesFresh = true := by decide
  have hwf : hoScalarMod.boxTypedWf = true := by decide
  have hprimSig : PrimSigOk hoScalarMod := by
    intro f pts rty hp hsig
    have hmem : f ∈ hoScalarMod.decls.map (·.name) := by
      unfold LcMonoModule.sigOf at hsig
      cases hd : hoScalarMod.decls.find? (·.name == f) with
      | some d =>
        have hdn : d.name = f :=
          beq_iff_eq.mp (find_eq_some_pred (p := fun (x : LcMonoDecl) => x.name == f) hd)
        exact hdn ▸ List.mem_map_of_mem (find_eq_some_mem hd)
      | none => rw [hd] at hsig; simp [hoScalarMod] at hsig
    have hfC : f = "addU64" ∨ f = "applyU64" ∨ f = "runAddU64" := by
      simpa [hoScalarMod, hoAddU64Decl, hoApplyU64Decl, hoCallerU64Decl] using hmem
    rcases hfC with rfl | rfl | rfl <;> cases hp
  have hΔfresh : BoxFreshEnv hoScalarMod hoScalarSpec := by
    intro f hf as Q X hcall
    have hfe : f = "addU64" := List.mem_singleton.mp hf
    subst hfe
    have hsym : mkBoxedSym "addU64" = "addU64._boxed" := rfl
    rw [hsym] at hcall; dsimp only [hoScalarSpec] at hcall; simp at hcall
  have hPrimPap : PrimPapOk hoScalarMod hoScalarSpec := by
    intro f hf hp
    have hfe : f = "addU64" := List.mem_singleton.mp hf
    subst hfe; cases hp
  have hΔty : EnvBoxTyped hoScalarMod hoScalarSpec := by
    intro f pts rty hsig as Q X hcall
    dsimp only [hoScalarSpec] at hcall
    by_cases h1 : f = "addU64"
    · subst h1; rw [ite_eq_left rfl] at hcall
      have heq : [.uint64, .uint64] = pts ∧ .uint64 = rty := by
        simpa [hoScalarMod, hoAddU64Decl, LcMonoModule.sigOf, pU64] using hsig
      rcases heq with ⟨rfl, rfl⟩; rcases hcall with ⟨a, b, rfl, hQ⟩
      refine ⟨⟨fun _ => ⟨a, rfl⟩, fun _ => ⟨b, rfl⟩, trivial⟩, ?_⟩
      dsimp only [hoScalarSpec]; simp only [↓reduceIte]
      exact ⟨a, b, rfl, ⟨fun _ => ⟨a + b, rfl⟩, hQ⟩⟩
    · rw [ite_eq_right h1] at hcall; by_cases h2 : f = "applyU64"
      · subst h2; rw [ite_eq_left rfl] at hcall
        have heq : [.object, .uint64] = pts ∧ .uint64 = rty := by
          simpa [hoScalarMod, hoAddU64Decl, hoApplyU64Decl, LcMonoModule.sigOf,
            pObj, pU64] using hsig
        rcases heq with ⟨rfl, rfl⟩; rcases hcall with ⟨k, x, rfl, hQ⟩
        refine ⟨⟨boxTyped_nonScalar rfl _, fun _ => ⟨x, rfl⟩, trivial⟩, ?_⟩
        dsimp only [hoScalarSpec]; simp only [h1, ↓reduceIte]
        exact ⟨k, x, rfl, ⟨fun _ => ⟨k + x, rfl⟩, hQ⟩⟩
      · rw [ite_eq_right h2] at hcall; by_cases h3 : f = "runAddU64"
        · subst h3; rw [ite_eq_left rfl] at hcall
          have heq : [.uint64, .uint64] = pts ∧ .uint64 = rty := by
            simpa [hoScalarMod, hoAddU64Decl, hoApplyU64Decl, hoCallerU64Decl,
              LcMonoModule.sigOf, pU64] using hsig
          rcases heq with ⟨rfl, rfl⟩; rcases hcall with ⟨k, x, rfl, hQ⟩
          refine ⟨⟨fun _ => ⟨k, rfl⟩, fun _ => ⟨x, rfl⟩, trivial⟩, ?_⟩
          dsimp only [hoScalarSpec]; simp only [h1, h2, ↓reduceIte]
          exact ⟨k, x, rfl, ⟨fun _ => ⟨k + x, rfl⟩, hQ⟩⟩
        · rw [ite_eq_right h3] at hcall; exact False.elim hcall
  exact explicitBoxing_toImpure_pmoduleOk hfresh hwf hprimSig hΔfresh hΔty hPrimPap hoScalarMod_ok

/-- Non-vacuous corollary: `hoScalarImpure`'s `"runAddU64"` satisfies `PWp` for `11 + 31 = 42`. -/
theorem e2e_scalar_ho_corollary :
    ∃ d ∈ hoScalarImpure.decls, d.name = "runAddU64" ∧
      PWp (modArityOf hoScalarImpure) (boxEnv hoScalarMod hoScalarSpec) PJEnv.empty
        (PValEnv.empty.bindAll d.params [.bits 64 11#64, .bits 64 31#64])
        (fun r => r = .bits 64 42#64) (fun _ => False) d.body := by
  have hdMem : hoScalarImpure.decls[2] ∈ hoScalarImpure.decls := List.getElem_mem (by decide)
  have hdName : (hoScalarImpure.decls[2]).name = "runAddU64" := rfl
  have hdLen : ([.bits 64 11#64, .bits 64 31#64] : List PVal).length =
      (hoScalarImpure.decls[2]).params.length := rfl
  have hspec : boxEnv hoScalarMod hoScalarSpec "runAddU64"
      [.bits 64 11#64, .bits 64 31#64] (fun r => r = .bits 64 42#64) (fun _ => False) := by
    rw [boxEnv_orig hoScalarMod hoScalarSpec (by decide) (by decide)]
    refine ⟨[.bits 64 11#64, .bits 64 31#64], fun r => r = .bits 64 42#64, rfl, ?_, ?_⟩
    · dsimp only [hoScalarSpec]; simp only [↓reduceIte]
      have h1 : ("runAddU64" = "addU64") ↔ False := by decide
      have h2 : ("runAddU64" = "applyU64") ↔ False := by decide
      simp only [h1, h2, ↓reduceIte]; exact ⟨11#64, 31#64, rfl, rfl⟩
    · rintro _ rfl; rfl
  exact ⟨hoScalarImpure.decls[2], hdMem, hdName,
    e2e_scalar_ho_pmoduleOk _ hdMem _ _ _ hdLen (hdName ▸ hspec)⟩

/-! ## 5. Non-Vacuous Measure-Indexed Recursive Proof (`explicitBoxing_toImpure_pmoduleOk_idx`) -/

def recDownDecl : LcMonoDecl := {
  name := "down"
  params := [pObj 1]
  retTy := .object
  body :=
    .let_ 2 .object (.lit (.nat 0))
      (.let_ 3 .uint8 (.const "Nat.decEq" [.var 1, .var 2])
        (.cases 3 .object [
          .alt boolTrueLayout [] (.ret (.var 2)),
          .dflt
            (.let_ 4 .object (.lit (.nat 1))
              (.let_ 5 .object (.const "Nat.sub" [.var 1, .var 4])
                (.let_ 6 .object (.const "down" [.var 5])
                  (.ret (.var 6)))))
        ]))
}

def recDownMod : LcMonoModule := {
  name := "RecDown"
  roots := ["down"]
  decls := [recDownDecl]
  externs := [{ name := "Nat.decEq", params := [.object, .object], retTy := .uint8 }]
}

def recDownImpure : LcModule := toImpure (explicitBoxing recDownMod)

#guard recDownMod.boxedNamesFresh == true
#guard recDownMod.boxTypedWf == true
#guard PEval 50 recDownImpure "down" [.nat 7] == some (.ret (.nat 0))

def recDownSpec (k : Nat) : PEnv := fun fn args Q _ =>
  fn = "down" ∧ ∃ n, n ≤ k ∧ args = [.nat n] ∧ Q (.nat 0)

theorem recDownMod_ok_idx : MModuleOkIdx recDownSpec recDownMod := by
  refine ⟨fun k fn as Q X ⟨hfn, n, hle, has, hQ⟩ => ⟨hfn, n, Nat.le_succ_of_le hle, has, hQ⟩,
    fun k d hd as Q X _ hspec => ?_⟩
  rcases List.mem_singleton.mp hd with rfl
  rcases hspec with ⟨_, n, hle, rfl, hQ⟩
  have hoobEq : ("Nat.decEq" == "outOfBounds._redArg") = false := rfl
  have hprEq : pIsPrimName "Nat.decEq" = true := rfl
  have hdec : primP "Nat.decEq" [.nat n, .nat 0] = some (PVal.bool (n == 0)) := rfl
  have h12 : ¬ ((1 : Nat) = 2) := by decide
  simp only [recDownDecl, pObj, PValEnv.bindAll, PValEnv.set, MWp, MVal.wp, PValEnv.evalArgs,
    PValEnv.evalArg, hoobEq, hprEq, h12, hdec, Bool.false_eq_true, ↓reduceIte]
  cases n with
  | zero =>
    have h23 : ¬ ((2 : Nat) = 3) := by decide
    simp only [MWpCtorAlts, boolTrueLayout, bindAltParams, evalAltFields, List.length_nil,
      beq_self_eq_true, ↓reduceIte, PValEnv.bindAll, MWp, PValEnv.evalArg, PValEnv.set, h23]
    exact hQ
  | succ m =>
    have htag : (PVal.bool (m + 1 == 0)).tag? = some 0 := by
      rw [show (m + 1 == 0) = false from rfl]; rfl
    have hne : ¬ ((1 : Nat) = 0) := by decide
    have hoobSub : ("Nat.sub" == "outOfBounds._redArg") = false := rfl
    have hprSub : pIsPrimName "Nat.sub" = true := rfl
    have hsub : primP "Nat.sub" [.nat (m + 1), .nat 1] = some (.nat m) := rfl
    have hoobD : ("down" == "outOfBounds._redArg") = false := rfl
    have hprD : pIsPrimName "down" = false := rfl
    have harD : recDownMod.arityOf "down" = some 1 := rfl
    have h13 : ¬ ((1 : Nat) = 3) := by decide
    have h14 : ¬ ((1 : Nat) = 4) := by decide
    simp only [htag, MWpCtorAlts, MWpDfltAlts, boolTrueLayout, hne, ↓reduceIte, MWp, MVal.wp,
      PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set, hoobSub, hprSub, h13, h14, h12, hsub,
      hoobD, hprD, harD, Bool.false_eq_true, List.length_cons, List.length_nil]
    cases k with
    | zero => omega
    | succ k' =>
      refine ⟨fun r => r = .nat 0, fun _ => False,
        ⟨rfl, m, Nat.le_of_succ_le_succ hle, rfl, rfl⟩, ?_, fun _ h => False.elim h⟩
      rintro _ rfl; exact hQ

/-- Non-vacuous measure-indexed recursive `ExplicitBoxing → ToImpure` proof (`<= std3`). -/
theorem e2e_rec_idx_pmoduleOk :
    PModuleOkIdx (boxEnvIdx recDownMod recDownSpec) recDownImpure := by
  have hfresh : recDownMod.boxedNamesFresh = true := by decide
  have hwf : recDownMod.boxTypedWf = true := by decide
  have hprimSig : PrimSigOk recDownMod := by
    intro f pts rty hp hsig vs r hlen hpr
    unfold LcMonoModule.sigOf at hsig
    cases hd : recDownMod.decls.find? (·.name == f) with
    | some d =>
      have hdn : d.name = f :=
        beq_iff_eq.mp (find_eq_some_pred (p := fun (x : LcMonoDecl) => x.name == f) hd)
      have : f = "down" := List.mem_singleton.mp
        (hdn ▸ List.mem_map_of_mem (find_eq_some_mem hd))
      subst this; cases hp
    | none =>
      rw [hd] at hsig
      cases he : recDownMod.externs.find? (·.name == f) with
      | none => rw [he] at hsig; cases hsig
      | some e =>
        have hen : e.name = f :=
          beq_iff_eq.mp (find_eq_some_pred (p := fun (x : LcExtern) => x.name == f) he)
        have hfEq : f = "Nat.decEq" := List.mem_singleton.mp
          (hen ▸ List.mem_map_of_mem (find_eq_some_mem he))
        subst hfEq
        have hsigEq : [.object, .object] = pts ∧ .uint8 = rty := by
          simpa [recDownMod, recDownDecl, LcMonoModule.sigOf] using hsig
        rcases hsigEq with ⟨rfl, rfl⟩
        rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩
        · cases hlen
        · cases hlen
        · refine ⟨⟨boxTyped_nonScalar rfl _, boxTyped_nonScalar rfl _, trivial⟩, fun _ => ?_⟩
          cases v1 <;> cases v2 <;> try (cases hpr; done)
          injection hpr with hr; subst hr; exact ⟨_, rfl⟩
        · cases hlen
  have hPapNil : collectPapTargets recDownMod = [] := by decide
  have hΔfresh : ∀ k, BoxFreshEnv recDownMod (recDownSpec k) := fun _ f hf => by
    rw [hPapNil] at hf; nomatch hf
  have hPrimPap : ∀ k, PrimPapOk recDownMod (recDownSpec k) := fun _ f hf => by
    rw [hPapNil] at hf; nomatch hf
  have hΔty : ∀ k, EnvBoxTyped recDownMod (recDownSpec k) := by
    intro k f pts rty hsig as Q X hcall
    rcases hcall with ⟨rfl, n, hle, rfl, hQ⟩
    have heq : [.object] = pts ∧ .object = rty := by
      simpa [recDownMod, recDownDecl, LcMonoModule.sigOf, pObj] using hsig
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨⟨boxTyped_nonScalar rfl _, trivial⟩,
      ⟨rfl, n, hle, rfl, ⟨boxTyped_nonScalar rfl _, hQ⟩⟩⟩
  exact explicitBoxing_toImpure_pmoduleOk_idx hfresh hwf hprimSig hΔfresh hΔty hPrimPap
    recDownMod_ok_idx

/-! ## 6. Strict `<= std3` Kernel Axiom & TCB Audits -/

-- Pure structural theorems (0 `@[extern]` float constants in transitive closure)
#assert_std3 LeanQbe.T.LeanLCNF.Mono.mkBoxedSym_not_prim
#assert_std3 LeanQbe.T.LeanLCNF.Mono.mkBoxedSym_inj
#assert_std3 LeanQbe.T.LeanLCNF.Mono.explicitBoxing_noLocalFuns
#assert_std3 LeanQbe.T.LeanLCNF.Mono.toImpure_arityOf
#assert_std3 LeanQbe.T.LeanLCNF.Mono.explicitBoxing_impureReady

-- Exact kernel axiom verification (`<= {propext, Classical.choice, Quot.sound}`)

/-- info: 'LeanQbe.T.LeanLCNF.Mono.explicitBoxing_sim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.explicitBoxing_sim

/-- info: 'LeanQbe.T.LeanLCNF.Mono.explicitBoxing_sim_allBoxed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.explicitBoxing_sim_allBoxed

/-- info: 'LeanQbe.T.LeanLCNF.Mono.explicitBoxing_sim_idx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.explicitBoxing_sim_idx

/-- info: 'LeanQbe.T.LeanLCNF.Mono.toImpure_pmoduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.toImpure_pmoduleOk

/-- info: 'LeanQbe.T.LeanLCNF.Mono.toImpure_pmoduleOkIdx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.toImpure_pmoduleOkIdx

/-- info: 'LeanQbe.T.LeanLCNF.Mono.explicitBoxing_toImpure_pmoduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.explicitBoxing_toImpure_pmoduleOk

/-- info: 'LeanQbe.T.LeanLCNF.Mono.explicitBoxing_toImpure_pmoduleOk_allBoxed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.explicitBoxing_toImpure_pmoduleOk_allBoxed

/-- info: 'LeanQbe.T.LeanLCNF.Mono.explicitBoxing_toImpure_pmoduleOk_idx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Mono.explicitBoxing_toImpure_pmoduleOk_idx

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2e_6pass_pmoduleOk

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2e_scalar_ho_pmoduleOk

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2e_scalar_ho_corollary

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax) in
#print axioms e2e_rec_idx_pmoduleOk

end LeanQbeTest.T.LcnfBoxingTest

end
