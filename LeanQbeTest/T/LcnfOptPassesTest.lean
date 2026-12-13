module

import LeanQbe.T.LeanLCNF.Passes.Pipeline
meta import LeanQbe.T.LeanLCNF.Passes.Pipeline
import LeanQbe.T.LeanLCNF.Demo
meta import LeanQbe.T.LeanLCNF.Demo
import LeanQbe.T.LeanLCNF.Coverage
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.LeanLCNF.Coverage

/-!
# Verified Impure `LeanLCNF` Optimization Passes Test Suite (`LcnfOptPassesTest`)

Exercises all four formally verified LCNF compiler passes (`ElimDead`, `SimpValue`, `Cse`,
`ReduceJpArity`) and their composed pipeline `optLcModule`:
1. Targeted unit `#guard` tests for each pass, including mutation-invalidation and
   variable/join-point capture-safety negative tests.
2. Exact IR node and join-point parameter reduction `#guard`s on real `lcnf_of_lean!` extracted
   modules (`Demo.demoMod`, `Demo.lcnfProgram`, `Coverage.covMod`).
3. Differential `PEval` equivalence `#guard`s (`shared = false` and `shared = true`) comparing
   unoptimized vs `optLcModule`-optimized real `Demo` and `Coverage` benchmarks.
4. Concrete `PModuleOk` → `optLcModule_PModuleOk` → `optLcModule_PEval_sound` non-vacuity check.
5. `#print axioms` audit verifying `<= std3` on all 9 soundness theorems.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfOptPassesTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ## 1. Unit Fixtures & Pass-Specific `#guard` Tests -/

private def mkMod (nm : String) (ds : List LcDecl) : LcModule :=
  { name := nm, roots := ds.map (·.name), decls := ds, externs := [], snaps := [] }

private def pNat (id : Nat) : LcParam := { id := id, ty := .tobject }
private def pU64 (id : Nat) : LcParam := { id := id, ty := .uint64 }
private def pObj (id : Nat) : LcParam := { id := id, ty := .object }

private def pairCtor : LcCtor :=
  { name := "Pair.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }

private def scalCtor0 : LcCtor :=
  { name := "Flag.off", cidx := 0, size := 0, usize := 0, ssize := 0 }

private def boxU64Ctor : LcCtor :=
  { name := "BoxU64.mk", cidx := 1, size := 1, usize := 1, ssize := 0 }

/-- Pass 1 (`ElimDead`): chained dead pure `let`s and unused `jp` are completely removed,
while side-effecting `outOfBounds._redArg` is preserved. -/
private def deadChainCode : LcCode :=
  .let_ 2 .tagged (.lit (.nat 10)) <|
  .let_ 3 .tagged (.lit (.nat 20)) <|
  .let_ 4 .tobject (.fap "Nat.add" [.var 2, .var 3]) <|
  .jp 5 [pNat 6] (.ret (.var 6)) <|
  .ret (.var 1)

#guard elimDead deadChainCode == .ret (.var 1)
#guard lcCodeNodes (elimDead deadChainCode) == 1
#guard lcCodeNodes deadChainCode == 6

private def oobKeepCode : LcCode :=
  .let_ 2 .tobject (.fap "outOfBounds._redArg" [.erased]) <|
  .ret (.var 1)

#guard elimDead oobKeepCode == oobKeepCode

/-- Pass 2 (`SimpValue`): known-ctor `oproj`/`uproj` + `cases` + constant/algebraic folding. -/
private def simpCtorAndFoldCode : LcCode :=
  .let_ 2 .object (.ctor pairCtor [.var 1, .var 1]) <|
  .let_ 3 .tobject (.oproj 0 2) <|
  .let_ 4 .tagged (.lit (.nat 0)) <|
  .let_ 5 .tobject (.fap "Nat.add" [.var 3, .var 4]) <|
  .let_ 6 .uint8 (.fap "Nat.decEq" [.var 5, .var 5]) <|
  .cases 6
    [ (.ctor 0 "Bool.false", .let_ 7 .tagged (.lit (.nat 99)) (.ret (.var 7)))
    , (.ctor 1 "Bool.true", .ret (.var 5)) ]

#guard optLcCode simpCtorAndFoldCode == .ret (.var 1)
#guard lcCodeNodes simpCtorAndFoldCode == 9
#guard lcCodeNodes (optLcCode simpCtorAndFoldCode) == 1

/-- Pass 2 (`SimpValue`): known-ctor `uproj` on fresh zero-initialized scalar payload folds to 0. -/
private def simpUprojCode : LcCode :=
  .let_ 2 .object (.ctor boxU64Ctor [.var 1]) <|
  .let_ 3 .usize (.uproj 1 2) <|
  .ret (.var 3)

#guard elimDead (simpValue simpUprojCode) ==
  .let_ 3 .usize (.lit (.scalar 0)) (.ret (.var 3))

/-- Pass 2 (`SimpValue`): constant primitive folding chain (`Nat.add` + `Nat.mul`). -/
private def simpConstArithCode : LcCode :=
  .let_ 1 .tagged (.lit (.nat 6)) <|
  .let_ 2 .tagged (.lit (.nat 7)) <|
  .let_ 3 .tobject (.fap "Nat.mul" [.var 1, .var 2]) <|
  .let_ 4 .tagged (.lit (.nat 1)) <|
  .let_ 5 .tobject (.fap "Nat.add" [.var 3, .var 4]) <|
  .ret (.var 5)

#guard optLcCode simpConstArithCode ==
  .let_ 5 .tobject (.lit (.nat 43)) (.ret (.var 5))

/-- Pass 3 (`Cse`): dominator-scoped CSE over `lit`, scalar `ctor`, `oproj`, `box`, `unbox`,
and pure primitives, with proper invalidation across `oset`. -/
private def cseDemoCode : LcCode :=
  .let_ 2 .tagged (.lit (.nat 42)) <|
  .let_ 3 .tagged (.lit (.nat 42)) <|
  .let_ 4 .tagged (.ctor scalCtor0 []) <|
  .let_ 5 .tagged (.ctor scalCtor0 []) <|
  .let_ 6 .tobject (.oproj 0 1) <|
  .let_ 7 .tobject (.oproj 0 1) <|
  .let_ 8 .tobject (.box .uint64 2) <|
  .let_ 9 .tobject (.box .uint64 2) <|
  .let_ 10 .tobject (.fap "Nat.add" [.var 6, .var 7]) <|
  .let_ 11 .tobject (.fap "Nat.add" [.var 6, .var 7]) <|
  .let_ 12 .tobject (.fap "Nat.add" [.var 10, .var 11]) <|
  .ret (.var 12)

#guard lcCodeNodes (cse cseDemoCode) < lcCodeNodes cseDemoCode
#guard lcCodeNodes cseDemoCode == 12
#guard lcCodeNodes (cse cseDemoCode) == 7

/-- Pass 3 (`Cse`) mutation-safety check: `oset` on `1` invalidates cached `oproj 0 1`! -/
private def cseMutSafeCode : LcCode :=
  .let_ 3 .tobject (.oproj 0 1) <|
  .oset 1 0 (.var 2) <|
  .let_ 4 .tobject (.oproj 0 1) <|
  .ret (.var 4)

private def cseMutMod : LcModule :=
  mkMod "CseMut"
    [{ name := "f", params := [pObj 1, pNat 2], retTy := .tobject, body := cseMutSafeCode }]

#guard PEval 10 cseMutMod "f" [.ctor 0 [.nat 10, .nat 20] [], .nat 99] ==
  some (.ret (.nat 99))
#guard PEval 10 (optLcModule cseMutMod) "f" [.ctor 0 [.nat 10, .nat 20] [], .nat 99] ==
  some (.ret (.nat 99))

/-- Pass 4 (`ReduceJpArity`): recursive join point with a dead parameter shrinks arity 2 → 1,
while preserving exact semantics! -/
private def jpDeadParamCode : LcCode :=
  .jp 10 [pNat 2, pNat 3]
    (.let_ 4 .tagged (.lit (.nat 0)) <|
     .let_ 5 .uint8 (.fap "Nat.decEq" [.var 2, .var 4]) <|
     .cases 5
       [ (.ctor 0 "Bool.false",
          .let_ 6 .tagged (.lit (.nat 1)) <|
          .let_ 7 .tobject (.fap "Nat.sub" [.var 2, .var 6]) <|
          .jmp 10 [.var 7, .var 1])
       , (.ctor 1 "Bool.true", .ret (.var 2)) ])
    (.jmp 10 [.var 1, .var 1])

#guard lcCodeJpParams jpDeadParamCode == 2
#guard lcCodeJpParams (reduceJpArity jpDeadParamCode) == 1

private def jpDeadParamMod : LcModule :=
  mkMod "JpDeadParam"
    [{ name := "loop", params := [pNat 1], retTy := .tobject, body := jpDeadParamCode }]

#guard PEval 50 jpDeadParamMod "loop" [.nat 5] == some (.ret (.nat 0))
#guard PEval 50 (optLcModule jpDeadParamMod) "loop" [.nat 5] == some (.ret (.nat 0))

/-- Pass 4 (`ReduceJpArity`): trivial `ret`, forwarding `jmp`, and single-use JP inlining. -/
private def jpTrivialAndSingleCode : LcCode :=
  .jp 10 [pNat 2] (.ret (.var 2)) <|
  .jp 11 [pNat 3] (.jmp 10 [.var 3]) <|
  .jp 12 [pNat 4]
    (.let_ 5 .tagged (.lit (.nat 1)) <|
     .let_ 6 .tobject (.fap "Nat.add" [.var 4, .var 5]) <|
     .jmp 11 [.var 6])
    (.jmp 12 [.var 1])

#guard lcCodeJpParams jpTrivialAndSingleCode == 3
#guard lcCodeJpParams (reduceJpArity jpTrivialAndSingleCode) == 0
#guard lcCodeNodes jpTrivialAndSingleCode == 9
#guard lcCodeNodes (reduceJpArity jpTrivialAndSingleCode) == 3

/-! ## 2. Real `lcnf_of_lean!` Module Reductions (`Demo` & `Coverage`) -/

private def demoOpt : LcModule := optLcModule Demo.demoMod
private def lcnfProgOpt : LcModule := optLcModule Demo.lcnfProgram
private def covOpt : LcModule := optLcModule Coverage.covMod

-- Exact BEFORE vs AFTER AST node reductions on real `lcnf_of_lean!` extracted modules:
-- Demo.demoMod: 3512 -> 3449 (-63 nodes, -1.79%), jp params 242 -> 219 (-23, -9.50%)
#guard lcModuleNodes Demo.demoMod == 3512
#guard lcModuleNodes demoOpt == 3449
#guard lcModuleNodes demoOpt < lcModuleNodes Demo.demoMod
#guard lcModuleJpParams Demo.demoMod == 242
#guard lcModuleJpParams demoOpt == 219

-- Demo.lcnfProgram: 3531 -> 3463 (-68 nodes, -1.92%)
#guard lcModuleNodes Demo.lcnfProgram == 3531
#guard lcModuleNodes lcnfProgOpt == 3463
#guard lcModuleNodes lcnfProgOpt < lcModuleNodes Demo.lcnfProgram

-- Coverage.covMod: 1465 -> 1439 (-26 nodes, -1.77%), jp params 29 -> 26 (-3, -10.34%)
#guard lcModuleNodes Coverage.covMod == 1465
#guard lcModuleNodes covOpt == 1439
#guard lcModuleNodes covOpt < lcModuleNodes Coverage.covMod
#guard lcModuleJpParams Coverage.covMod == 29
#guard lcModuleJpParams covOpt == 26

-- Per-declaration highlights verifying every pass contributes real reductions:
private def declNodes (m : LcModule) (nm : String) : Nat :=
  match m.decls.find? (·.name == nm) with
  | some d => lcCodeNodes d.body
  | none => 0

-- `RBNode.balance`: 1804 -> 1768 (-36 nodes from CSE + trivial-JP forwarding)
#guard declNodes Demo.demoMod "LeanQbe.T.LeanLCNF.Demo.RBNode.balance" == 1804
#guard declNodes demoOpt "LeanQbe.T.LeanLCNF.Demo.RBNode.balance" == 1768

-- `mmerge`: 50 -> 42 (-8 nodes, -16% from CSE + trivial-return JP elimination)
#guard declNodes Demo.demoMod "LeanQbe.T.LeanLCNF.Demo.mmerge" == 50
#guard declNodes demoOpt "LeanQbe.T.LeanLCNF.Demo.mmerge" == 42

-- `int64Bench`: 50 -> 38 (-12 nodes, -24% from SimpValue + ReduceJpArity + ElimDead cascade)
#guard declNodes Coverage.covMod "LeanQbe.T.LeanLCNF.Coverage.int64Bench" == 50
#guard declNodes covOpt "LeanQbe.T.LeanLCNF.Coverage.int64Bench" == 38

-- `floatBench`: 40 -> 37 (-3 nodes from Float.toBits/ofBits copy propagation)
#guard declNodes Coverage.covMod "LeanQbe.T.LeanLCNF.Coverage.floatBench" == 40
#guard declNodes covOpt "LeanQbe.T.LeanLCNF.Coverage.floatBench" == 37

-- `floatBench._closed_0`: 5 -> 2 (-60% from Float.ofScientific const fold + ElimDead)
#guard declNodes Coverage.covMod "LeanQbe.T.LeanLCNF.Coverage.floatBench._closed_0" == 5
#guard declNodes covOpt "LeanQbe.T.LeanLCNF.Coverage.floatBench._closed_0" == 2

-- `Probe.reuse`: 10 -> 6 (-40% from known-ctor reuse + cases folding)
#guard declNodes Demo.lcnfProgram "LeanQbe.T.LeanLCNF.Probe.reuse" == 10
#guard declNodes lcnfProgOpt "LeanQbe.T.LeanLCNF.Probe.reuse" == 6

/-! ## 3. Differential `PEval` Equivalence on Real `Demo` & `Coverage` Modules -/

private def pevalSame (fuel : Nat) (m1 m2 : LcModule) (fn : String) (args : List PVal) : Bool :=
  let o1f := PEval fuel m1 fn args false
  let o2f := PEval fuel m2 fn args false
  let o1t := PEval fuel m1 fn args true
  let o2t := PEval fuel m2 fn args true
  o1f.isSome && o1f == o2f && o1t.isSome && o1t == o2t

-- Demo benchmarks (both `shared = false` and `shared = true`)
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.rbBench" [.nat 6]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.rbPersist" [.nat 6]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.rbLinear" [.nat 5, .nat 2]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.rbShared" [.nat 5, .nat 2]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.sortBench" [.nat 6, .nat 42]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.satSolve" [.nat 0, .nat 3, .nat 2, .nat 1]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.vmBench" [.nat 4, .nat 2, .nat 7]
#guard pevalSame 5000 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Demo.usizeSum" [.nat 8]
#guard pevalSame 200 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Probe.resetDec" [.nat 123]
#guard pevalSame 200 Demo.lcnfProgram lcnfProgOpt
  "LeanQbe.T.LeanLCNF.Probe.reuse" [.nat 456]

-- Coverage benchmarks (both `shared = false` and `shared = true`)
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.strLitTest" [.nat 7]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.strBuildBench" [.nat 8]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.bigNatBench" [.nat 5]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.arrBench" [.nat 6]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.byteArrBench" [.nat 6]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.floatBench" [.nat 5]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.int64Bench" [.nat 9]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.uintBvBench" [.nat 7]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.shapeBench" [.nat 6]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.usizeBench" [.nat 11]
#guard pevalSame 5000 Coverage.covMod covOpt
  "LeanQbe.T.LeanLCNF.Coverage.shaMix" [.nat 3]

/-! ## 4. Concrete `PModuleOk` → `optLcModule_PModuleOk` → `PEval` Composition Test -/

private def concreteOptMod : LcModule :=
  mkMod "ConcreteOpt"
    [{ name := "idFold", params := [pNat 1], retTy := .tobject, body := simpCtorAndFoldCode }]

private def concreteSpec : PEnv :=
  fun fn args Q _ => fn = "idFold" ∧ ∃ n, args = [.nat n] ∧ Q (.nat n)

private theorem concreteOptMod_PModuleOk : PModuleOk concreteSpec concreteOptMod := by
  intro d hd as Q X _ hspec
  rcases hspec with ⟨hnm, n, rfl, hQ⟩
  simp only [concreteOptMod, mkMod, List.mem_singleton] at hd
  subst hd
  let ρ4 := (((PValEnv.empty.set 1 (.nat n)).set 2 (.ctor 0 [.nat n, .nat n] [])).set 3
    (.nat n)).set 4 (.nat 0)
  change PWp (modArityOf concreteOptMod) concreteSpec PJEnv.empty ρ4 Q X
    (.let_ 5 .tobject (.fap "Nat.add" [.var 3, .var 4])
      (.let_ 6 .uint8 (.fap "Nat.decEq" [.var 5, .var 5])
        (.cases 6
          [ (.ctor 0 "Bool.false", .let_ 7 .tagged (.lit (.nat 99)) (.ret (.var 7)))
          , (.ctor 1 "Bool.true", .ret (.var 5)) ])))
  have hadd : splitDot "Nat.add" = ["Nat", "add"] := by decide
  have heq : splitDot "Nat.decEq" = ["Nat", "decEq"] := by decide
  have hev1 : primP "Nat.add" [.nat n, .nat 0] = some (.nat n) := by
    dsimp only [primP, classifyPrim]; rw [hadd]; change some (PVal.nat (n + 0)) = _
    rw [Nat.add_zero]
  have hev2 : primP "Nat.decEq" [.nat n, .nat n] = some (.bits 8 1#8) := by
    dsimp only [primP, classifyPrim]; rw [heq]; change some (PVal.bool (n == n)) = _
    rw [beq_self_eq_true]; rfl
  rw [PWp.eq_1, PVal.wp.eq_10, show ρ4.evalArgs [.var 3, .var 4] = some [.nat n, .nat 0] from rfl]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (by decide), hev1]
  dsimp only
  rw [PWp.eq_1, PVal.wp.eq_10,
    show (ρ4.set 5 (.nat n)).evalArgs [.var 5, .var 5] = some [.nat n, .nat n] from rfl]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (by decide), hev2]
  dsimp only
  rw [PWp.eq_4]
  change match (some 1 : Option Nat) with
    | some tag => PWpCtorAlts _ _ _ _ _ _ tag _ _
    | none => False
  dsimp only [PWpCtorAlts]
  rw [ite_eq_right (by decide), ite_eq_left rfl, PWp.eq_5]
  exact hQ

/-- End-to-end verified optimization theorem on `concreteOptMod` via `optLcModule_PEval_sound`. -/
theorem concreteOptMod_opt_sound {fuel : Nat} {n : Nat} {shared : Bool} {out : POutcome}
    (hev : PEval fuel (optLcModule concreteOptMod) "idFold" [.nat n] shared = some out) :
    OutcomeOk (fun r => r = .nat n) (fun _ => False) out :=
  optLcModule_PEval_sound concreteOptMod_PModuleOk ⟨rfl, n, rfl, rfl⟩ hev

/-! ## 5. Logical Foundations Audit (`#print axioms`, `<= std3`) -/

#assert_std3 LeanQbe.T.LeanLCNF.Passes.elimDead_sound
#assert_std3 LeanQbe.T.LeanLCNF.Passes.simpValue_sound
#assert_std3 LeanQbe.T.LeanLCNF.Passes.cse_sound
#assert_std3 LeanQbe.T.LeanLCNF.Passes.reduceJpArity_sound
#assert_std3 LeanQbe.T.LeanLCNF.Passes.optLcCode_sound
#assert_std3 LeanQbe.T.LeanLCNF.Passes.optLcModule_PModuleOk
#assert_std3 LeanQbe.T.LeanLCNF.Passes.optLcModule_PModuleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Passes.optLcModule_PEval_sound
#assert_std3 LeanQbe.T.LeanLCNF.Passes.optLcModule_PEval_sound_idx
#assert_std3 concreteOptMod_opt_sound

end LeanQbeTest.T.LcnfOptPassesTest

end
