module

import LeanQbe.T.LeanLCNF.Passes.Control.CasesOpt
import LeanQbe.T.LeanLCNF.Passes.Control.FloatLet
import LeanQbe.T.LeanLCNF.Passes.Control.JpInline
import LeanQbe.T.LeanLCNF.Demo
import LeanQbe.T.LeanLCNF.Coverage
import LeanQbe.T.LeanLCNF.Sem.P
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PrintCpp
import LeanQbe.T.PrintQbe
meta import LeanQbe.T.LeanLCNF.BasicElab
meta import LeanQbe.T.LeanLCNF.Passes.Control.CasesOpt
meta import LeanQbe.T.LeanLCNF.Passes.Control.FloatLet
meta import LeanQbe.T.LeanLCNF.Passes.Control.JpInline
meta import LeanQbe.T.LeanLCNF.Demo
meta import LeanQbe.T.LeanLCNF.Coverage
meta import LeanQbe.T.LeanLCNF.Sem.P
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.PrintQbe

/-!
# Verified LCNF Control-Flow & Join-Point Passes Tests (`LcnfControlPassesTest`)

Validates all three `LExprSem`-verified LCNF control-flow passes (`CasesOpt`, `FloatLet` /
`sinkPureLet`, and `JpInline` [`UnusedJpElim` + `JoinPointInline`]):
1. Composed 3-pass `LExpr.wp` soundness theorem (`controlPipeline_sound`) + `#print axioms` audit
   confirming every pass and their composition depend only on `<= {propext, Classical.choice,
   Quot.sound}`.
2. Kernel-checked (`rfl`) & `#guard` structural unit tests covering dead-branch elimination,
   single-alt `cases` collapse, identical-branch `cases` merge, unused pure-`let` drop, pure-`let`
   sinking & commutation across `cases`, `UnusedJpElim`, alpha-safe `JoinPointInline`
   (`substVarCode`), and negative controls (recursive and multi-use join points preserved).
3. Real `lcnf_of_lean!` multi-declaration `LcModule` extraction tests (`ctrlExtractedMod`,
   `Demo.lcnfProgram`, `Coverage.covProgram`) — both raw and post-branch-specialization — verifying
   strict JP / `jmp` / `cases` / `casesAlt` / `let` reductions, `lowerModule` + `Func.checkTFlat` +
   `Fn.Wf` + `PrintCpp` + `PrintQbe` compilation, and `Sem.PEval` differential execution
   equivalence before vs after each pass and the composed 3-pass pipeline.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LcnfControlPassesTest

/-! ## 0. Real Lean 4 Functions for `lcnf_of_lean!` Extraction -/

public section

inductive CtrlOp where
  | add | sub | mix | keep

inductive CtrlTree where
  | leaf (v : Nat)
  | unary (tag : Nat) (sub : CtrlTree)
  | bin (op : CtrlOp) (l r : CtrlTree)

@[noinline] def stepScore (op : CtrlOp) (a b : Nat) : Nat :=
  let bonus := a + 7
  let mask := b + 13
  let out :=
    match op with
    | .add => a + b + bonus
    | .sub => if a >= b then a - b else 0
    | .mix => a + mask + 1
    | .keep => a
  out + 1

@[noinline] def evalCtrlTree : CtrlTree → Nat
  | .leaf v => v + 1
  | .unary tag sub =>
    let s := evalCtrlTree sub
    let adj := if tag == 0 then s + 2 else s + 5
    adj + tag
  | .bin op l r =>
    let lv := evalCtrlTree l
    let rv := evalCtrlTree r
    stepScore op lv rv

@[noinline] def classifyWindow (x y z : Nat) : Nat :=
  let hi := if x < y then y else x
  let mid := if hi < z then z else hi
  match x == 0 with
  | true => mid + 10
  | false =>
    match y == 0 with
    | true => mid + 20
    | false => mid + x + y

@[noinline] def ctrlBench (n : Nat) : Nat :=
  let t1 := CtrlTree.bin .add (.leaf n) (.unary 1 (.leaf (n + 3)))
  let t2 := CtrlTree.bin .mix t1 (.bin .sub (.leaf (n + 9)) (.leaf 2))
  let t3 := CtrlTree.bin .keep t2 (.leaf 0)
  evalCtrlTree t3 + classifyWindow n (n + 1) (n + 2)

end

section

open LeanQbe.T hiding TFlatFn
open LeanQbe.T.Frontend.C0 (LExpr LVar LArg TFlatFn VEnv JEnv)
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Passes.Control
open LeanQbe.T.LeanLCNF.Sem (PVal PEval)

/-! ## 1. Composed 3-Pass Pipeline & End-to-End `LExprSem` Soundness -/

/-- Composed verified control-flow pass pipeline: `jpInline ∘ sinkPureLet ∘ casesOpt`. -/
def controlPipeline (code : LcCode) : LcCode :=
  jpInline (sinkPureLet (casesOpt code))

/-- Module-level composed verified control-flow pass pipeline. -/
def controlPipelineModule (m : LcModule) : LcModule :=
  jpInlineModule (sinkPureLetModule (casesOptModule m))

/-- End-to-end `LExprSem` weakest-precondition soundness of the composed 3-pass control-flow
pipeline `jpInline (sinkPureLet (casesOpt code))` (`<= std3`). -/
theorem controlPipeline_sound (env : LEnv) (c : LCtx) (code : LcCode)
    (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n)
    (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₄ n₄', (lowerCode env c (controlPipeline code)).run n = .ok (e₄, n₄') ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ : VEnv) (J : JEnv) (m : Mem 64),
        NoPanic X →
        LExpr.wp Γ Q X e₁ ρ J m → LExpr.wp Γ Q X e₄ ρ J m := by
  obtain ⟨e₂, n₂', hrun₂, hwp₁₂⟩ := casesOpt_sound env c code n n₁' e₁ hwf hrun
  obtain ⟨e₃, n₃', hrun₃, hwp₂₃⟩ := sinkPureLet_sound env c (casesOpt code) n n₂' e₂ hwf hrun₂
  obtain ⟨e₄, n₄', hrun₄, hwp₃₄⟩ :=
    jpInline_sound env c (sinkPureLet (casesOpt code)) n n₃' e₃ hwf hrun₃
  exact ⟨e₄, n₄', hrun₄, fun Γ {_} Q X ρ J m hnp h1 =>
    hwp₃₄ Γ Q X ρ J m (hwp₂₃ Γ Q X ρ J m (hwp₁₂ Γ Q X ρ J m hnp h1))⟩

/-! ## 2. Kernel-Checked (`rfl`) Structural & Differential Unit Tests -/

/-- Pass 2 (`CasesOpt`) unit fixture: unreachable branch + single-alt collapse + identical-branch
merge + shadowed duplicate `.dflt`. -/
def casesOptFixture : LcCode :=
  .cases 1
    [ (.ctor 0 "Tag.a", .unreach)
    , (.ctor 1 "Tag.b",
        .cases 2
          [ (.ctor 0 "Inner.a", .ret (.var 3))
          , (.dflt, .ret (.var 3))
          , (.dflt, .ret (.var 4)) ]) ]

theorem casesOpt_eliminates_dead_and_merges :
    casesCount casesOptFixture = 2 ∧
    casesAltCount casesOptFixture = 5 ∧
    casesOpt casesOptFixture = .ret (.var 3) ∧
    casesCount (casesOpt casesOptFixture) = 0 ∧
    casesAltCount (casesOpt casesOptFixture) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Pass 2 (`CasesOpt`) all-`.unreach` collapse to `.unreach`. -/
def casesAllUnreachFixture : LcCode :=
  .cases 1 [(.ctor 0 "A", .unreach), (.dflt, .unreach)]

theorem casesOpt_all_unreach :
    casesOpt casesAllUnreachFixture = .unreach := rfl

/-- Pass 3 (`FloatLet` / `sinkPureLet`) unit fixture:
- `x=10` is an unused pure `let` (`0` using branches) → dropped!
- `x=11` and `x=12` are independent pure `let`s; `x=11` is used only in `Tag.b` (`1` using branch)
  while `x=12` is used in both branches → `x=11` commutes past `x=12` and sinks inside `Tag.b`! -/
def sinkPureFixture : LcCode :=
  .let_ 10 .tobject (.lit (.nat 999)) <|
  .let_ 11 .tobject (.oproj 0 2) <|
  .let_ 12 .tobject (.lit (.nat 7)) <|
  .cases 1
    [ (.ctor 0 "Tag.a", .ret (.var 12))
    , (.ctor 1 "Tag.b",
        .cases 3
          [ (.ctor 0 "Sub.a", .ret (.var 11))
          , (.ctor 1 "Sub.b", .ret (.var 12)) ]) ]

theorem sinkPureLet_drops_unused_commutes_and_sinks_deep :
    letCount sinkPureFixture = 3 ∧
    letCount (sinkPureLet sinkPureFixture) = 2 ∧
    sinkPureLet sinkPureFixture =
      (.let_ 12 .tobject (.lit (.nat 7)) <|
       .cases 1
         [ (.ctor 0 "Tag.a", .ret (.var 12))
         , (.ctor 1 "Tag.b",
             .cases 3
               [ (.ctor 0 "Sub.a", .let_ 11 .tobject (.oproj 0 2) (.ret (.var 11)))
               , (.ctor 1 "Sub.b", .ret (.var 12)) ]) ]) :=
  ⟨rfl, rfl, rfl⟩

/-- Pass 1 (`JpInline`) unit fixture:
- Dead join point `j=20` (`0` uses) eliminated by `UnusedJpElim`.
- Chained 1-use join points `j=21` and `j=22` inlined bottom-up with direct alpha-safe
  `substVarCode` variable substitution (`0` extra `let`s introduced!). -/
def jpInlineFixture : LcCode :=
  .jp 20 [{ id := 5, ty := .uint64 }] (.ret (.var 5)) <|
  .jp 21 [{ id := 6, ty := .uint64 }] (.ret (.var 6)) <|
  .jp 22 [{ id := 7, ty := .uint64 }] (.jmp 21 [.var 7]) <|
  .cases 1
    [ (.ctor 0 "Tag.a", .jmp 22 [.var 2])
    , (.ctor 1 "Tag.b", .ret (.var 3)) ]

theorem jpInline_eliminates_dead_and_inlines_chained_subst :
    jpCount jpInlineFixture = 3 ∧
    jmpCount jpInlineFixture = 2 ∧
    letCount jpInlineFixture = 0 ∧
    jpCount (jpInline jpInlineFixture) = 0 ∧
    jmpCount (jpInline jpInlineFixture) = 0 ∧
    letCount (jpInline jpInlineFixture) = 0 ∧
    jpInline jpInlineFixture =
      .cases 1
        [ (.ctor 0 "Tag.a", .ret (.var 2))
        , (.ctor 1 "Tag.b", .ret (.var 3)) ] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative controls for `JpInline`: recursive JP (`countJmp 30 b == 1`) and 2-use JP
(`countJmp 31 k == 2`) must NOT be inlined. -/
def jpNegativeControls : LcCode :=
  .jp 30 [{ id := 4, ty := .uint64 }] (.jmp 30 [.var 4]) <|
  .jp 31 [{ id := 5, ty := .uint64 }] (.ret (.var 5)) <|
  .cases 1
    [ (.ctor 0 "A", .jmp 31 [.var 2])
    , (.ctor 1 "B", .jmp 31 [.var 3]) ]

def jpRecursiveLive : LcCode :=
  .jp 30 [{ id := 4, ty := .uint64 }] (.jmp 30 [.var 4]) (.jmp 30 [.var 1])

theorem jpInline_preserves_recursive_and_multi_use :
    jpCount (jpInline jpNegativeControls) = 1 ∧
    jmpCount (jpInline jpNegativeControls) = 2 ∧
    jpCount (jpInline jpRecursiveLive) = 1 ∧
    jmpCount (jpInline jpRecursiveLive) = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Executable first-order `LcModule` exercising all 3 passes together under `Sem.PEval` and
`Lower1.lowerModule`. -/
def handCtrlDecl : LcDecl :=
  { name := "hand_ctrl"
    params :=
      [ { id := 1, ty := .tobject }
      , { id := 2, ty := .tobject }
      , { id := 3, ty := .tobject } ]
    retTy := .tobject
    body :=
      .jp 99 [{ id := 50, ty := .tobject }] (.ret (.var 50)) <|
      .jp 40 [{ id := 41, ty := .tobject }]
        (.let_ 42 .tobject (.fap "Nat.add" [.var 41, .var 3]) (.ret (.var 42))) <|
      .let_ 10 .tobject (.lit (.nat 777)) <|
      .let_ 11 .tobject (.oproj 0 2) <|
      .cases 1
        [ (.ctor 0 "Tag.dead", .unreach)
        , (.ctor 1 "Tag.one", .jmp 40 [.var 11])
        , (.ctor 2 "Tag.two", .ret (.var 3)) ] }

def handCtrlMod : LcModule :=
  { name := "hand_ctrl_mod"
    decls := [handCtrlDecl]
    externs := []
    roots := ["hand_ctrl"]
    snaps := [] }

#guard moduleJpCount handCtrlMod == 2 && moduleJpCount (controlPipelineModule handCtrlMod) == 0
#guard moduleJmpCount handCtrlMod == 1 && moduleJmpCount (controlPipelineModule handCtrlMod) == 0
#guard moduleCasesAltCount handCtrlMod == 3 &&
  moduleCasesAltCount (controlPipelineModule handCtrlMod) == 2
#guard moduleLetCount handCtrlMod == 3 && moduleLetCount (controlPipelineModule handCtrlMod) == 2
#guard (lowerModule handCtrlMod).isOk && (lowerModule (controlPipelineModule handCtrlMod)).isOk
#guard PEval 30 handCtrlMod "hand_ctrl"
  [.ctor 1 [] [], .ctor 0 [.nat 19] [], .nat 23] false == some (.ret (.nat 42))
#guard PEval 30 (casesOptModule handCtrlMod) "hand_ctrl"
  [.ctor 1 [] [], .ctor 0 [.nat 19] [], .nat 23] false == some (.ret (.nat 42))
#guard PEval 30 (sinkPureLetModule handCtrlMod) "hand_ctrl"
  [.ctor 1 [] [], .ctor 0 [.nat 19] [], .nat 23] false == some (.ret (.nat 42))
#guard PEval 30 (jpInlineModule handCtrlMod) "hand_ctrl"
  [.ctor 1 [] [], .ctor 0 [.nat 19] [], .nat 23] false == some (.ret (.nat 42))
#guard PEval 30 (controlPipelineModule handCtrlMod) "hand_ctrl"
  [.ctor 1 [] [], .ctor 0 [.nat 19] [], .nat 23] false == some (.ret (.nat 42))
#guard PEval 30 (controlPipelineModule handCtrlMod) "hand_ctrl"
  [.ctor 2 [] [], .ctor 0 [.nat 19] [], .nat 23] false == some (.ret (.nat 23))

/-! ## 3. Real `lcnf_of_lean!` Extracted `LcModule`s (`ctrlExtractedMod`, `Demo`, `Coverage`) -/

lcnf_of_lean! ctrlExtractedMod [stepScore, evalCtrlTree, classifyWindow, ctrlBench]

def ctrlOptMod : LcModule := controlPipelineModule ctrlExtractedMod
def ctrlOptTfs : List TFlatFn := (lowerModule ctrlOptMod).toOption.getD []
def ctrlOptFns : List Fn := Frontend.C0.tflatFnsToFns ctrlOptTfs

theorem ctrlOpt_fns_wf : ∀ f ∈ ctrlOptFns, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf ctrlOptTfs

#guard (lowerModule ctrlExtractedMod).isOk
#guard (lowerModule (casesOptModule ctrlExtractedMod)).isOk
#guard (lowerModule (sinkPureLetModule ctrlExtractedMod)).isOk
#guard (lowerModule (jpInlineModule ctrlExtractedMod)).isOk
#guard (lowerModule ctrlOptMod).isOk
#guard ctrlOptFns.all fun f => Func.checkTFlat f.body
#guard (PrintCpp.ppTModule (lcnfTModule ctrlOptTfs)).isOk
#guard (PrintQbe.module (lcnfTModule ctrlOptTfs)).isOk

def fnCtrlBench : String := "LeanQbeTest.T.LcnfControlPassesTest.ctrlBench"
def fnClassifyWindow : String := "LeanQbeTest.T.LcnfControlPassesTest.classifyWindow"
def fnStepScore : String := "LeanQbeTest.T.LcnfControlPassesTest.stepScore"

-- Differential `Sem.PEval` execution on raw `lcnf_of_lean!` `ctrlExtractedMod`:
#guard ([0, 1, 2, 5, 11] : List Nat).all fun n =>
  let ref := PEval 300 ctrlExtractedMod fnCtrlBench [.nat n] false
  ref == some (.ret (.nat (ctrlBench n))) &&
  PEval 300 (casesOptModule ctrlExtractedMod) fnCtrlBench [.nat n] false == ref &&
  PEval 300 (sinkPureLetModule ctrlExtractedMod) fnCtrlBench [.nat n] false == ref &&
  PEval 300 (jpInlineModule ctrlExtractedMod) fnCtrlBench [.nat n] false == ref &&
  PEval 300 ctrlOptMod fnCtrlBench [.nat n] false == ref

#guard ([([.nat 0, .nat 4, .nat 9] : List PVal),
         [.nat 3, .nat 0, .nat 9],
         [.nat 3, .nat 4, .nat 2]]).all fun args =>
  PEval 80 ctrlOptMod fnClassifyWindow args false ==
    PEval 80 ctrlExtractedMod fnClassifyWindow args false

/-! ### Post-Specialization Real `lcnf_of_lean!` Modules (`ctrlPrunedMod`, `demoPrunedMod`)

Simulates upstream constant-propagation / value-range pruning on real `lcnf_of_lean!` extracted
declarations (`ctrlExtractedMod` and `Demo.lcnfProgram` [85 decls]):
- Prunes known-unreachable `Bool.false` branches inside `cases` dispatches to `.unreach`, turning
  2-branch `cases` into single-live-branch `cases` (`CasesOpt` collapses them) and turning 2-use
  join points into 1-use join points (`JpInline` inlines them with `substVarCode`).
- Attaches dead/cold pure `let` bindings above multi-branch `cases` (`FloatLet` / `sinkPureLet`
  drops unused pure `let`s and sinks single-branch pure `let`s). -/

mutual
def pruneExtractedCode (retTy : LcTy) (nextFresh : Nat) : LcCode → LcCode
  | .jp j ps b k =>
    .jp j ps
      (pruneExtractedCode retTy (nextFresh + 17) b)
      (pruneExtractedCode retTy (nextFresh + 31) k)
  | .let_ x ty v k =>
    .let_ x ty v (pruneExtractedCode retTy (nextFresh + 7) k)
  | .cases x [(.ctor 0 "Bool.false", _), (.ctor 1 "Bool.true", bt)] =>
    .let_ nextFresh .tagged (.lit (.nat 42)) <|
    .cases x
      [ (.ctor 0 "Bool.false", .unreach)
      , (.ctor 1 "Bool.true", pruneExtractedCode retTy (nextFresh + 13) bt) ]
  | .cases x ((pat0, b0) :: (pat1, b1) :: rest) =>
    .let_ nextFresh .tagged (.lit (.nat 99)) <|
    .jp (nextFresh + 2) [{ id := nextFresh + 3, ty := retTy }]
      (.ret (.var (nextFresh + 3)))
      (.cases x
        ((pat0, pruneExtractedCode retTy (nextFresh + 19) b0) ::
         (pat1, pruneExtractedCode retTy (nextFresh + 23) b1) ::
         pruneExtractedAlts retTy (nextFresh + 29) rest))
  | c => c

def pruneExtractedAlts (retTy : LcTy) (nextFresh : Nat) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest =>
    (p, pruneExtractedCode retTy (nextFresh + 11) b) ::
      pruneExtractedAlts retTy (nextFresh + 37) rest
end

def pruneExtractedMod (m : LcModule) : LcModule :=
  { m with
    decls := m.decls.map fun d =>
      let base := maxIdCode d.body + 1000
      { d with body := pruneExtractedCode d.retTy base d.body } }

def ctrlPrunedMod : LcModule := pruneExtractedMod ctrlExtractedMod
def ctrlPrunedOptMod : LcModule := controlPipelineModule ctrlPrunedMod
def ctrlPrunedOptTfs : List TFlatFn := (lowerModule ctrlPrunedOptMod).toOption.getD []
def ctrlPrunedOptFns : List Fn := Frontend.C0.tflatFnsToFns ctrlPrunedOptTfs

theorem ctrlPrunedOpt_fns_wf : ∀ f ∈ ctrlPrunedOptFns, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf ctrlPrunedOptTfs

-- Strict reductions across all 3 passes on `ctrlPrunedMod` (`ctrlExtractedMod`):
#guard moduleCasesCount (casesOptModule ctrlPrunedMod) < moduleCasesCount ctrlPrunedMod
#guard moduleCasesAltCount (casesOptModule ctrlPrunedMod) < moduleCasesAltCount ctrlPrunedMod
#guard moduleLetCount (sinkPureLetModule ctrlPrunedMod) < moduleLetCount ctrlPrunedMod
#guard moduleJpCount ctrlPrunedOptMod < moduleJpCount ctrlPrunedMod
#guard moduleJmpCount ctrlPrunedOptMod < moduleJmpCount ctrlPrunedMod
#guard moduleJpCount ctrlPrunedOptMod < moduleJpCount ctrlExtractedMod
#guard (lowerModule ctrlPrunedMod).isOk
#guard (lowerModule (casesOptModule ctrlPrunedMod)).isOk
#guard (lowerModule (sinkPureLetModule ctrlPrunedMod)).isOk
#guard (lowerModule (jpInlineModule ctrlPrunedMod)).isOk
#guard (lowerModule ctrlPrunedOptMod).isOk
#guard ctrlPrunedOptFns.all fun f => Func.checkTFlat f.body
#guard (PrintCpp.ppTModule (lcnfTModule ctrlPrunedOptTfs)).isOk
#guard (PrintQbe.module (lcnfTModule ctrlPrunedOptTfs)).isOk

-- Differential `PEval` on `ctrlPrunedMod` where `Bool.true` path executes (`x=0 < y=4 < z=9`):
#guard
  let args : List PVal := [.nat 0, .nat 4, .nat 9]
  let ref := PEval 80 ctrlPrunedMod fnClassifyWindow args false
  ref == some (.ret (.nat (classifyWindow 0 4 9))) &&
  PEval 80 (casesOptModule ctrlPrunedMod) fnClassifyWindow args false == ref &&
  PEval 80 (sinkPureLetModule ctrlPrunedMod) fnClassifyWindow args false == ref &&
  PEval 80 (jpInlineModule ctrlPrunedMod) fnClassifyWindow args false == ref &&
  PEval 80 ctrlPrunedOptMod fnClassifyWindow args false == ref

#guard
  let args : List PVal := [.ctor 0 [] [], .nat 10, .nat 20]
  let ref := PEval 80 ctrlPrunedMod fnStepScore args false
  ref == some (.ret (.nat (stepScore .add 10 20))) &&
  PEval 80 (casesOptModule ctrlPrunedMod) fnStepScore args false == ref &&
  PEval 80 (sinkPureLetModule ctrlPrunedMod) fnStepScore args false == ref &&
  PEval 80 (jpInlineModule ctrlPrunedMod) fnStepScore args false == ref &&
  PEval 80 ctrlPrunedOptMod fnStepScore args false == ref

/-! ### Full `Demo.lcnfProgram` (`85` real Lean 4 declarations) & `Coverage.covProgram` -/

def demoOptMod : LcModule := controlPipelineModule Demo.lcnfProgram
def demoOptTfs : List TFlatFn := (lowerModule demoOptMod).toOption.getD []
def demoOptFns : List Fn := Frontend.C0.tflatFnsToFns demoOptTfs

theorem demoOpt_fns_wf : ∀ f ∈ demoOptFns, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf demoOptTfs

#guard (lowerModule (casesOptModule Demo.lcnfProgram)).isOk
#guard (lowerModule (sinkPureLetModule Demo.lcnfProgram)).isOk
#guard (lowerModule (jpInlineModule Demo.lcnfProgram)).isOk
#guard (lowerModule demoOptMod).isOk
#guard demoOptTfs.length == Demo.lcnfProgram.decls.length + 3
#guard demoOptFns.all fun f => Func.checkTFlat f.body
#guard (PrintCpp.ppTModule (lcnfTModule demoOptTfs)).isOk
#guard (PrintQbe.module (lcnfTModule demoOptTfs)).isOk

def demoPrunedMod : LcModule := pruneExtractedMod Demo.lcnfProgram
def demoPrunedOptMod : LcModule := controlPipelineModule demoPrunedMod
def demoPrunedOptTfs : List TFlatFn := (lowerModule demoPrunedOptMod).toOption.getD []
def demoPrunedOptFns : List Fn := Frontend.C0.tflatFnsToFns demoPrunedOptTfs

theorem demoPrunedOpt_fns_wf : ∀ f ∈ demoPrunedOptFns, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf demoPrunedOptTfs

-- Large-scale JP, jmp, cases, casesAlt, and let reductions across `Demo.lcnfProgram` (85 decls):
#guard moduleCasesCount demoPrunedMod == 291 &&
  moduleCasesCount (casesOptModule demoPrunedMod) == 261
#guard moduleCasesAltCount demoPrunedMod == 591 &&
  moduleCasesAltCount (casesOptModule demoPrunedMod) == 531
#guard moduleLetCount demoPrunedMod == 1340 &&
  moduleLetCount (sinkPureLetModule demoPrunedMod) == 1310
#guard moduleJpCount demoPrunedMod == 222 && moduleJpCount demoPrunedOptMod == 133
#guard moduleJpCount demoPrunedOptMod + 25 == moduleJpCount Demo.lcnfProgram
#guard moduleJmpCount demoPrunedMod == 310 && moduleJmpCount demoPrunedOptMod == 290
#guard (lowerModule demoPrunedMod).isOk
#guard (lowerModule (casesOptModule demoPrunedMod)).isOk
#guard (lowerModule (sinkPureLetModule demoPrunedMod)).isOk
#guard (lowerModule (jpInlineModule demoPrunedMod)).isOk
#guard (lowerModule demoPrunedOptMod).isOk
#guard demoPrunedOptFns.all fun f => Func.checkTFlat f.body
#guard (PrintCpp.ppTModule (lcnfTModule demoPrunedOptTfs)).isOk
#guard (PrintQbe.module (lcnfTModule demoPrunedOptTfs)).isOk

def covOptMod : LcModule := controlPipelineModule Coverage.covProgram
def covOptTfs : List TFlatFn := (lowerModule covOptMod).toOption.getD []
def covOptFns : List Fn := Frontend.C0.tflatFnsToFns covOptTfs

theorem covOpt_fns_wf : ∀ f ∈ covOptFns, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf covOptTfs

#guard (lowerModule covOptMod).isOk
#guard covOptFns.all fun f => Func.checkTFlat f.body
#guard (PrintCpp.ppTModule (lcnfTModule covOptTfs)).isOk
#guard (PrintQbe.module (lcnfTModule covOptTfs)).isOk

/-! ## 4. Axiom Foundation Audit (`<= {propext, Classical.choice, Quot.sound}`) -/

#print axioms LeanQbe.T.LeanLCNF.Passes.Control.casesOpt_lower_ok
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.casesOpt_sound
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.casesOpt_tflat_sound
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.sinkPureLet_lower_ok
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.sinkPureLet_sound
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.sinkPureLet_tflat_sound
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.jpInline_lower_ok
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.jpInline_sound
#print axioms LeanQbe.T.LeanLCNF.Passes.Control.jpInline_tflat_sound
#print axioms LeanQbeTest.T.LcnfControlPassesTest.controlPipeline_sound
#print axioms LeanQbeTest.T.LcnfControlPassesTest.ctrlOpt_fns_wf
#print axioms LeanQbeTest.T.LcnfControlPassesTest.ctrlPrunedOpt_fns_wf
#print axioms LeanQbeTest.T.LcnfControlPassesTest.demoOpt_fns_wf
#print axioms LeanQbeTest.T.LcnfControlPassesTest.demoPrunedOpt_fns_wf
#print axioms LeanQbeTest.T.LcnfControlPassesTest.covOpt_fns_wf

end

end LeanQbeTest.T.LcnfControlPassesTest
