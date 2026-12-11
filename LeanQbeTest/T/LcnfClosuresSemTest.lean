module

import LeanQbe.T.LeanLCNF.Sem.Perceus
import LeanQbe.T.LeanLCNF.Sem.PLemmas
import LeanQbe.T.LeanLCNF.Sem.PAdequacy
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.LeanLCNF.Lower1Fast
meta import LeanQbe.T.LeanLCNF.Sem.P
meta import LeanQbe.T.LeanLCNF.Sem.RcCheck
meta import LeanQbe.T.LeanLCNF.Sem.ValRep

/-!
# Higher-Order LCNF Closures Semantics & Perceus Soundness Tests (`LcnfClosuresSemTest`)

End-to-end verification suite for Wave-3 `LP-4`:
1. `Lower1.lowerModuleHo`: O(1) `LExpr.callTable` dispatch (`applyTbl`), uniform saturation
   thunks, panic stubs, `k >= 5` `extra_args` reload-before-spill, and first-order backward
   compatibility (`lowerModuleHo_eq_lowerModule_of_no_closures`).
2. `ObjRepWith` / `ValRepWith` & `ObjDataEq` closure metadata preservation (`funId`, `arity`)
   across RC mutations (`LcnfObj.withRc`).
3. Acyclic higher-order `perceus_sound_ho` across:
   - Partial application (`.pap`) + exact saturation (`.ap`), with a concrete non-vacuous
     Tier-H `HWp` execution proof on `testInitState` (`10 + 32 = 42`);
   - Under-application (`.ap` extending a closure) + subsequent saturation;
   - Over-application (`.ap` saturating a closure-returning function and chaining remaining args);
   - Spilled multi-argument closure application (`k = 6`, `1 + 6 > regArgs = 5`);
   - Closure reference counting (`inc`/`dec`) and container capture/projection (`.ctor`/`.oproj`).
4. Recursive higher-order `listMap` verified via measure-indexed `perceus_sound_ho_idx` and
   acyclic `perceus_sound_ho`, plus negative `RcCheck` controls for leaks and use-after-`ap`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LcnfClosuresSemTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 1. Test Helpers, Constructors, and Initial Heap State -/

def mkHoMod (name : String) (decls : List LcDecl) : LcModule :=
  { name := name, roots := decls.map (·.name), decls := decls, externs := [], snaps := [] }

def ctorPair : LcCtor := LcCtor.mk "Pair" 0 2 0 0
def ctorNil : LcCtor := LcCtor.mk "List.nil" 0 0 0 0
def ctorCons : LcCtor := LcCtor.mk "List.cons" 1 2 0 0

def boxNat (n : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * n + 1)

def okCtx : Except String RcCtx → RcCtx
  | .ok c => c
  | .error _ => ⟨[], []⟩

def testRtBase : BitVec 64 := 0x10000#64

def testInitState : HState :=
  { st := initRtC0State testRtBase 8 256 (by decide) (by decide)
    objs := []
    scr := 0x10000#64 + 64
    scrLimbs := List.replicate 32 0#64 }

theorem testInitState_inv : HInv testRtBase testInitState := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  unfold RtC0State.Bounded48; decide

theorem testInitState_heapClean : HeapClean testRtBase testInitState := by
  refine ⟨⟨testInitState_inv, ?_, ?_, ?_, ?_⟩, List.nodup_nil⟩
  · intro _ ho; cases ho
  · intro _ ho; cases ho
  · decide
  · intro _ ho; cases ho

/-! ## 2. Closure `ObjDataEq` & `ObjRepWith` RC-Update Preservation (Pitfall 4) -/

theorem clo_objRepWith_preserved_across_withRc :
    let ct : CloTab := [("add2", (0, 2))]
    let o : LcnfObj :=
      { addr := 0x20000#64, rc := 1#32, csSz := 32, other := 0, tag := closureTag,
        funId := 0#64, arity := 2, fields := [boxNat 10] }
    o.Wf ∧
    ObjRepWith ct (.clo "add2" 2 [.nat 10]) 0x20000#64 [o] ∧
    ObjRepWith ct (.clo "add2" 2 [.nat 10]) 0x20000#64 [o.withRc 2#32] := by
  intro ct o
  have howf : o.Wf := by
    unfold LcnfObj.Wf; dsimp only [o]; decide
  have hrep1 : ObjRepWith ct (.clo "add2" 2 [.nat 10]) 0x20000#64 [o] := by
    dsimp only [ObjRepWith, ct]
    refine ⟨0, rfl, by decide, by decide, o, List.mem_singleton.mpr rfl, rfl, howf, rfl, rfl, rfl,
      ?_, trivial⟩
    simp [ObjRepWith, natRep, boxNat]
  have hdeq : ObjDataEq o (o.withRc 2#32) := objDataEq_withRc howf 2#32 (by decide)
  have hrep2 : ObjRepWith ct (.clo "add2" 2 [.nat 10]) 0x20000#64 [o.withRc 2#32] :=
    objRepWith_mono_pred
      (P := fun _ => True)
      (fun q hq _ _ => by
        rcases List.mem_singleton.mp hq with rfl
        exact ⟨o.withRc 2#32, List.mem_singleton.mpr rfl, hdeq⟩)
      (fun _ _ _ _ _ _ _ => trivial)
      (.clo "add2" 2 [.nat 10]) 0x20000#64 hrep1 (fun _ => trivial)
  exact ⟨howf, hrep1, hrep2⟩

/-! ## 3. Higher-Order Test Modules (`.pap`, Exact/Under/Over/Spilled `.ap`, RC, Recursion) -/

/-- Target 2-arg boxed addition `add2(x, y) := x + y` (owned params, matching closure ABI). -/
def add2Decl : LcDecl :=
  { name := "add2"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false }]
    retTy := .tobject
    body := .let_ 3 .tobject (.fap "Nat.add" [.var 1, .var 2])
      (.dec 1 1 true (.dec 2 1 true (.ret (.var 3)))) }

/-- First-order control module (`papTargets = []`, `maxAp = 0`). -/
def foAdd2Mod : LcModule := mkHoMod "FoAdd2Mod" [add2Decl]

theorem foAdd2Mod_lower_eq : lowerModuleHo foAdd2Mod = lowerModule foAdd2Mod :=
  lowerModuleHo_eq_lowerModule_of_no_closures rfl rfl

/-- Test 1: Partial application `pap add2 [10]` + exact saturation `ap f [y]`. -/
def applyAdd10Decl : LcDecl :=
  { name := "applyAdd10"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 2 .tobject (.lit (.nat 10))
        (.let_ 3 .tobject (.pap "add2" [.var 2])
          (.let_ 4 .tobject (.ap 3 [.var 1])
            (.ret (.var 4)))) }

def papExactMod : LcModule := mkHoMod "PapExactMod" [add2Decl, applyAdd10Decl]

/-- Test 2: 3-arg `add3` exercised via under-application (`pap` 1 -> `ap` 1 -> `ap` 1). -/
def add3Decl : LcDecl :=
  { name := "add3"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false },
               { id := 3, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 4 .tobject (.fap "Nat.add" [.var 1, .var 2])
        (.dec 1 1 true (.dec 2 1 true
          (.let_ 5 .tobject (.fap "Nat.add" [.var 4, .var 3])
            (.dec 4 1 true (.dec 3 1 true (.ret (.var 5))))))) }

def underThenSatDecl : LcDecl :=
  { name := "underThenSat"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 2 .tobject (.lit (.nat 10))
        (.let_ 3 .tobject (.pap "add3" [.var 2])
          (.let_ 4 .tobject (.lit (.nat 20))
            (.let_ 5 .tobject (.ap 3 [.var 4])
              (.let_ 6 .tobject (.ap 5 [.var 1])
                (.ret (.var 6)))))) }

def underAppMod : LcModule := mkHoMod "UnderAppMod" [add3Decl, underThenSatDecl]

/-- Test 3: Over-application (`mkAdder(x)` has arity 1 and returns closure `pap add2 [x]`;
`overApp` creates 0-capture closure `pap mkAdder []` and applies 2 args `ap c [x, y]`). -/
def mkAdderDecl : LcDecl :=
  { name := "mkAdder"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body := .let_ 2 .tobject (.pap "add2" [.var 1]) (.ret (.var 2)) }

def overAppDecl : LcDecl :=
  { name := "overApp"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 3 .tobject (.pap "mkAdder" [])
        (.let_ 4 .tobject (.ap 3 [.var 1, .var 2])
          (.ret (.var 4))) }

def overAppMod : LcModule := mkHoMod "OverAppMod" [add2Decl, mkAdderDecl, overAppDecl]

/-- Test 4: Spilled multi-argument closure application (`k = 6`, `1 + 6 = 7 > regArgs = 5`). -/
def sum7Decl : LcDecl :=
  { name := "sum7"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false },
               { id := 3, ty := .tobject, borrow := false },
               { id := 4, ty := .tobject, borrow := false },
               { id := 5, ty := .tobject, borrow := false },
               { id := 6, ty := .tobject, borrow := false },
               { id := 7, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 8 .tobject (.fap "Nat.add" [.var 1, .var 2])
        (.dec 1 1 true (.dec 2 1 true
          (.let_ 9 .tobject (.fap "Nat.add" [.var 8, .var 3])
            (.dec 8 1 true (.dec 3 1 true
              (.let_ 10 .tobject (.fap "Nat.add" [.var 9, .var 4])
                (.dec 9 1 true (.dec 4 1 true
                  (.let_ 11 .tobject (.fap "Nat.add" [.var 10, .var 5])
                    (.dec 10 1 true (.dec 5 1 true
                      (.let_ 12 .tobject (.fap "Nat.add" [.var 11, .var 6])
                        (.dec 11 1 true (.dec 6 1 true
                          (.let_ 13 .tobject (.fap "Nat.add" [.var 12, .var 7])
                            (.dec 12 1 true (.dec 7 1 true (.ret (.var 13))))))))))))))))))) }

def spillAp6Decl : LcDecl :=
  { name := "spillAp6"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 2 .tobject (.lit (.nat 1))
        (.let_ 3 .tobject (.pap "sum7" [.var 2])
          (.let_ 4 .tobject (.lit (.nat 2))
            (.let_ 5 .tobject (.lit (.nat 3))
              (.let_ 6 .tobject (.lit (.nat 4))
                (.let_ 7 .tobject (.lit (.nat 5))
                  (.let_ 8 .tobject (.lit (.nat 6))
                    (.let_ 9 .tobject (.ap 3 [.var 4, .var 5, .var 6, .var 7, .var 8, .var 1])
                      (.ret (.var 9))))))))) }

def spillApMod : LcModule := mkHoMod "SpillApMod" [sum7Decl, spillAp6Decl]

/-- Test 5: Closure RC (`inc`/`dec`) & container capture (`ctor` storing a closure, `oproj`
borrowing it, `inc 2` to apply the closure twice after dropping the container). -/
def cloBoxUseDecl : LcDecl :=
  { name := "cloBoxUse"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 3 .tobject (.pap "add2" [.var 1])
        (.let_ 4 .tobject (.lit (.nat 0))
          (.let_ 5 .object (.ctor ctorPair [.var 3, .var 4])
            (.let_ 6 .tobject (.oproj 0 5)
              (.inc 6 2 true
                (.dec 5 1 false
                  (.let_ 7 .tobject (.ap 6 [.var 2])
                    (.let_ 8 .tobject (.ap 6 [.var 7])
                      (.ret (.var 8))))))))) }

def cloBoxMod : LcModule := mkHoMod "CloBoxMod" [add2Decl, cloBoxUseDecl]

/-- Test 6: Recursive higher-order `listMap(f, xs)` with closure `inc`/`dec` across recursion. -/
def listMapDecl : LcDecl :=
  { name := "listMap"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := true }]
    retTy := .tobject
    body := .cases 2
      [ (.ctor 0 "List.nil",
          .dec 1 1 true (.let_ 3 .tobject (.ctor ctorNil []) (.ret (.var 3))))
      , (.ctor 1 "List.cons",
          .let_ 4 .tobject (.oproj 0 2)
            (.let_ 5 .tobject (.oproj 1 2)
              (.inc 1 1 true
                (.inc 4 1 true
                  (.let_ 6 .tobject (.ap 1 [.var 4])
                    (.let_ 7 .tobject (.fap "listMap" [.var 1, .var 5])
                      (.let_ 8 .tobject (.ctor ctorCons [.var 6, .var 7])
                        (.ret (.var 8))))))))) ] }

def mapAdd10Decl : LcDecl :=
  { name := "mapAdd10"
    params := [{ id := 1, ty := .tobject, borrow := true }]
    retTy := .tobject
    body :=
      .let_ 2 .tobject (.lit (.nat 10))
        (.let_ 3 .tobject (.pap "add2" [.var 2])
          (.let_ 4 .tobject (.fap "listMap" [.var 3, .var 1])
            (.ret (.var 4)))) }

def listMapMod : LcModule := mkHoMod "ListMapMod" [add2Decl, listMapDecl, mapAdd10Decl]

/-- Negative Controls: leaked closure, double-consumed closure, and saturated `.pap`. -/
def badLeakCloMod : LcModule :=
  mkHoMod "BadLeakClo"
    [add2Decl,
     { name := "leakClo"
       params := [{ id := 1, ty := .tobject, borrow := true }]
       retTy := .tobject
       body := .let_ 2 .tobject (.lit (.nat 1))
         (.let_ 3 .tobject (.pap "add2" [.var 2]) (.ret (.var 2))) }]

def badUseAfterApMod : LcModule :=
  mkHoMod "BadUseAfterAp"
    [add2Decl,
     { name := "useAfterAp"
       params := [{ id := 1, ty := .tobject, borrow := false },
                  { id := 2, ty := .tobject, borrow := false }]
       retTy := .tobject
       body := .let_ 3 .tobject (.ap 1 [.var 2])
         (.let_ 4 .tobject (.ap 1 [.var 3]) (.ret (.var 4))) }]

def badPapSatMod : LcModule :=
  mkHoMod "BadPapSat"
    [add2Decl,
     { name := "papSat"
       params := [{ id := 1, ty := .tobject, borrow := false },
                  { id := 2, ty := .tobject, borrow := false }]
       retTy := .tobject
       body := .let_ 3 .tobject (.pap "add2" [.var 1, .var 2]) (.ret (.var 3)) }]

/-! ## 4. Top-Level `perceus_sound_ho` & `perceus_sound_ho_idx` Instantiations -/

theorem papExactMod_perceus_sound_ho :
    HModuleOk (hOfPHo papExactMod (PEvalInf papExactMod false)) papExactMod :=
  perceus_sound_ho (by decide) (by decide) (PModuleOk_PEvalInf (by decide) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h1
    · rfl
    · rcases List.mem_singleton.mp h1 with rfl; rfl) false)

theorem underAppMod_perceus_sound_ho :
    HModuleOk (hOfPHo underAppMod (PEvalInf underAppMod false)) underAppMod :=
  perceus_sound_ho (by decide) (by decide) (PModuleOk_PEvalInf (by decide) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h1
    · rfl
    · rcases List.mem_singleton.mp h1 with rfl; rfl) false)

theorem overAppMod_perceus_sound_ho :
    HModuleOk (hOfPHo overAppMod (PEvalInf overAppMod false)) overAppMod :=
  perceus_sound_ho (by decide) (by decide) (PModuleOk_PEvalInf (by decide) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · rcases List.mem_singleton.mp h2 with rfl; rfl) false)

theorem spillApMod_perceus_sound_ho :
    HModuleOk (hOfPHo spillApMod (PEvalInf spillApMod false)) spillApMod :=
  perceus_sound_ho (by decide) (by decide) (PModuleOk_PEvalInf (by decide) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h1
    · rfl
    · rcases List.mem_singleton.mp h1 with rfl; rfl) false)

theorem cloBoxMod_perceus_sound_ho :
    HModuleOk (hOfPHo cloBoxMod (PEvalInf cloBoxMod false)) cloBoxMod :=
  perceus_sound_ho (by decide) (by decide) (PModuleOk_PEvalInf (by decide) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h1
    · rfl
    · rcases List.mem_singleton.mp h1 with rfl; rfl) false)

theorem listMapMod_perceus_sound_ho :
    HModuleOk (hOfPHo listMapMod (PEvalInf listMapMod false)) listMapMod :=
  perceus_sound_ho (by decide) (by decide) (PModuleOk_PEvalInf (by decide) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · rcases List.mem_singleton.mp h2 with rfl; rfl) false)

/-- Generic fuel-indexed `PEnv` for recursive higher-order `perceus_sound_ho_idx`. -/
def fuelPEnvHo (m : LcModule) : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn as Q X =>
    fuelPEnvHo m k fn as Q X ∨
    ∃ d ∈ m.decls, d.name = fn ∧ as.length = d.params.length ∧
      PWp (modArityOf m) (fuelPEnvHo m k) PJEnv.empty
        (PValEnv.empty.bindAll d.params as) Q X d.body

private theorem fuelPEnvHo_pModuleOkIdx (m : LcModule) (hmwf : perceusHoModWf m = true) :
    PModuleOkIdx (fuelPEnvHo m) m := by
  refine ⟨fun k _ _ _ _ h => Or.inl h, fun k d hd as Q X hlen hΔ => ?_⟩
  obtain ⟨hnd, _⟩ := perceusHoModWf_facts hmwf
  induction k generalizing d as Q X with
  | zero => exact False.elim hΔ
  | succ k ih =>
    rcases hΔ with hprev | ⟨d', hd', hnm, _, hwp⟩
    · refine PWp_env_mono (fun _ _ _ _ h => ?_) (ih d hd as Q X hlen hprev)
      cases k with
      | zero => exact False.elim h
      | succ _ => exact Or.inl h
    · obtain rfl := mod_decl_unique hnd hd hd' hnm
      exact hwp

theorem listMapMod_perceus_sound_ho_idx :
    HModuleOkIdx (hOfPHoIdx listMapMod (fuelPEnvHo listMapMod)) listMapMod :=
  perceus_sound_ho_idx (by decide) (by decide) (fuelPEnvHo_pModuleOkIdx listMapMod (by decide))

/-! ## 5. Concrete Non-Vacuous Tier-H Execution of `applyAdd10 32 = 42` via `perceus_sound_ho` -/

def papExactResEnv : PResEnv :=
  fun fn pvs rem wr rcr Pr _ =>
    (fn = "add2" ∧ ∃ a b : Nat, a < 2 ^ 63 ∧ b < 2 ^ 63 ∧ a + b < 2 ^ 63 ∧
      pvs = [.nat a, .nat b] ∧ Pr (.nat (a + b)) rem wr rcr) ∨
    (fn = "applyAdd10" ∧ ∃ y : Nat, y < 2 ^ 63 ∧ 10 + y < 2 ^ 63 ∧
      32 ≤ rem ∧ 1 ≤ wr ∧ 1 ≤ rcr ∧ pvs = [.nat y] ∧
      Pr (.nat (10 + y)) (rem - 32) (wr - 1) (rcr - 1))

private theorem papExactResEnv_ok : PResOkHo papExactResEnv papExactMod := by
  intro d hd as rem wr rcr Q X _ hspec
  let env0 := mkRcModEnv papExactMod
  rcases List.mem_cons.mp hd with rfl | h1
  · rcases hspec with ⟨_, a, b, ha, hb, hab, rfl, hq⟩ | ⟨hbad, _⟩
    · dsimp only [add2Decl]
      rw [PRWpHo.eq_1]
      let c0 := (RcCtx.mk [] []).bindParams add2Decl.params
      let c1 := okCtx (checkVal env0 c0 3 .tobject (.fap "Nat.add" [.var 1, .var 2]))
      have hcv1 : checkVal env0 c0 3 .tobject (.fap "Nat.add" [.var 1, .var 2]) = .ok c1 := rfl
      dsimp only [env0, c0, add2Decl] at hcv1
      rw [hcv1]; dsimp only [PRValWpHo, PRValWp]
      have hev : (PValEnv.empty.bindAll add2Decl.params [.nat a, .nat b]).evalArgs
          [.var 1, .var 2] = some [.nat a, .nat b] := rfl
      have hdisj : (env0.decls.find? (·.1 == "Nat.add")).isSome = false := rfl
      have hpadd : primP "Nat.add" [.nat a, .nat b] = some (.nat (a + b)) := rfl
      dsimp only [add2Decl] at hev
      rw [hev]; dsimp only
      rw [ite_eq_right (fun h => by cases h),
        ite_eq_right (fun h => by rw [h] at hdisj; cases hdisj), hpadd]
      dsimp only
      refine ⟨rfl, hab, ?_⟩
      rw [PRWpHo.eq_12]
      let c2 := okCtx (c1.consumeVar 1 1)
      have hcons1 : c1.consumeVar 1 1 = .ok c2 := rfl
      rw [hcons1]
      refine ⟨?_, ?_⟩
      · dsimp only [safeNonColdDec]
        have hg1 : c1.get? 1 = some ({ id := 1, ty := .tobject, owned := 1 } : RcVar) := rfl
        have hr1 : ((PValEnv.empty.bindAll add2Decl.params [.nat a, .nat b]).set
            3 (.nat (a + b))) 1 = some (.nat a) := rfl
        dsimp only [add2Decl] at hr1
        rw [hg1, hr1]; exact Or.inr (Or.inr (Or.inl (by simp [isTaggedPVal, ha])))
      · rw [PRWpHo.eq_12]
        let c3 := okCtx (c2.consumeVar 2 1)
        have hcons2 : c2.consumeVar 2 1 = .ok c3 := rfl
        rw [hcons2]
        refine ⟨?_, ?_⟩
        · dsimp only [safeNonColdDec]
          have hg2 : c2.get? 2 = some ({ id := 2, ty := .tobject, owned := 1 } : RcVar) := rfl
          have hr2 : ((PValEnv.empty.bindAll add2Decl.params [.nat a, .nat b]).set
              3 (.nat (a + b))) 2 = some (.nat b) := rfl
          dsimp only [add2Decl] at hr2
          rw [hg2, hr2]; exact Or.inr (Or.inr (Or.inl (by simp [isTaggedPVal, hb])))
        · rw [PRWpHo.eq_5]
          have hret : ((PValEnv.empty.bindAll add2Decl.params [.nat a, .nat b]).set
              3 (.nat (a + b))).evalArg (.var 3) = some (.nat (a + b)) := rfl
          dsimp only [add2Decl] at hret
          rw [hret]; exact hq
    · dsimp only [add2Decl] at hbad; exact absurd hbad (by decide)
  · rcases List.mem_singleton.mp h1 with rfl
    rcases hspec with ⟨hbad, _⟩ | ⟨_, y, hy, hsum, hrem, hwr, hrcr, rfl, hq⟩
    · dsimp only [applyAdd10Decl] at hbad; exact absurd hbad (by decide)
    · dsimp only [applyAdd10Decl]
      rw [PRWpHo.eq_1]
      let c0 := (RcCtx.mk [] []).bindParams applyAdd10Decl.params
      let c1 := okCtx (checkVal env0 c0 2 .tobject (.lit (.nat 10)))
      have hcv1 : checkVal env0 c0 2 .tobject (.lit (.nat 10)) = .ok c1 := rfl
      dsimp only [env0, c0, applyAdd10Decl] at hcv1
      rw [hcv1]; dsimp only [PRValWpHo, PRValWp]
      rw [ite_eq_left (by decide)]
      rw [PRWpHo.eq_1]
      let c2 := okCtx (checkVal env0 c1 3 .tobject (.pap "add2" [.var 2]))
      have hcv2 : checkVal env0 c1 3 .tobject (.pap "add2" [.var 2]) = .ok c2 := rfl
      dsimp only [env0] at hcv2
      rw [hcv2]; dsimp only [PRValWpHo]
      have hlu : (modCloTab papExactMod).lookup "add2" = some (0, 2) := rfl
      have hev2 : ((PValEnv.empty.bindAll applyAdd10Decl.params [.nat y]).set 2 (.nat 10)).evalArgs
          [.var 2] = some [.nat 10] := rfl
      dsimp only [applyAdd10Decl] at hev2
      rw [hlu, hev2]; dsimp only
      refine ⟨by decide, by decide, hrem, hwr, ?_⟩
      rw [PRWpHo.eq_1]
      let c3 := okCtx (checkVal env0 c2 4 .tobject (.ap 3 [.var 1]))
      have hcv3 : checkVal env0 c2 4 .tobject (.ap 3 [.var 1]) = .ok c3 := rfl
      dsimp only [env0] at hcv3
      rw [hcv3]; dsimp only [PRValWpHo]
      let ρ2 := ((PValEnv.empty.bindAll applyAdd10Decl.params [.nat y]).set 2 (.nat 10)).set
        3 (.clo "add2" 2 [.nat 10])
      have hf3 : ρ2 3 = some (.clo "add2" 2 [.nat 10]) := rfl
      have hev3 : ρ2.evalArgs [.var 1] = some [.nat y] := rfl
      change match ρ2 3, ρ2.evalArgs [.var 1] with
        | some fn, some vs =>
          PRApply papExactMod (modCloTab papExactMod) papExactResEnv fn vs _ _ _ _ _
        | _, _ => False
      rw [hf3, hev3]; dsimp only; rw [PRApply.eq_1]; dsimp only
      refine ⟨add2Decl, List.mem_cons_self, rfl, rfl, rfl, ⟨0, hlu⟩, by decide, hrcr,
        ⟨rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩, rfl,
          ⟨(fun h => by cases h), (fun h => by cases h)⟩, trivial⟩,
        fun r rem' wr' rcr' => r = .nat (10 + y) ∧ rem' = rem - 32 ∧ wr' = wr - 1 ∧ rcr' = rcr - 1,
        fun _ _ _ _ => False,
        Or.inl ⟨rfl, 10, y, by decide, hy, hsum, rfl, rfl, rfl, rfl, rfl⟩,
        (fun r _ _ _ hp => by
          rcases hp with ⟨rfl, rfl, rfl, rfl⟩
          rw [PRWpHo.eq_5]
          have hret4 : (ρ2.set 4 (.nat (10 + y))).evalArg (.var 4) = some (.nat (10 + y)) := rfl
          dsimp only [ρ2, applyAdd10Decl] at hret4
          rw [hret4]; exact hq),
        fun _ _ _ _ hf => False.elim hf⟩

/-- Non-vacuous Tier-H execution of `applyAdd10 32 = 42` on `testInitState` (`perceus_sound_ho`). -/
theorem papExactMod_nonvac_hwp :
    HWp (hOfPHo papExactMod (PEvalInf papExactMod false)) testRtBase .tobject HJEnv.empty
      (HValEnv.empty.bindAll applyAdd10Decl.params [Word.i64 (boxNat 32)])
      (fun rw σ' => ValRepWith (modCloTab papExactMod) .tobject (.nat 42) rw σ'.objs)
      (fun _ _ => False) applyAdd10Decl.body testInitState := by
  have hd : applyAdd10Decl ∈ papExactMod.decls :=
    List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  have hrc : RcInvWith (modCloTab papExactMod) testRtBase
      (entryRcFrame applyAdd10Decl [.nat 32] [Word.i64 (boxNat 32)] [] []) testInitState := by
    rw [rcInvWith_iff]
    refine ⟨testInitState_heapClean, by decide,
      ⟨fun _ h => by simp [testInitState] at h, fun _ h => by simp [testInitState] at h⟩,
      ?_, fun p hp => by
        simp [applyAdd10Decl, entryRcFrame, RcCtx.bindParams, RcCtx.bindOwned, RcCtx.put,
          RcCtx.put.go, LcTy.needsRc] at hp⟩
    intro v hv
    rw [varInvWith_iff]
    intro _
    have hvars : (entryRcFrame applyAdd10Decl [.nat 32]
        [Word.i64 (boxNat 32)] [] []).ctx.vars = [{ id := 1, ty := .tobject, owned := 1 }] := rfl
    rw [hvars] at hv
    rcases List.mem_singleton.mp hv with rfl
    refine ⟨.nat 32, Word.i64 (boxNat 32), rfl, rfl, ?_, fun _ => ?_⟩
    · rw [valRepWith_iff]
      exact ⟨boxNat 32, rfl, by simp [ObjRepWith, natRep, boxNat],
        (fun h => by cases h), fun _ => boxNat_and1_ne_zero 32⟩
    · exact ⟨boxNat 32, rfl, (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), fun _ _ _ hev => absurd hev (boxNat_and1_ne_zero 32)⟩
  have hres : ResStateInv testInitState 32 1 1 := ⟨by decide, by decide, by decide⟩
  have hmatch : paramsMatch applyAdd10Decl.params [Word.i64 (boxNat 32)] := by
    simp [paramsMatch, applyAdd10Decl, LcTy.toTTy, LcTy.width, Word.i64]
  have hpeval : PEvalInf papExactMod false applyAdd10Decl.name [.nat 32]
      (fun r => r = .nat 42) (fun _ => False) := by
    have hpw : PWp (modArityOf papExactMod) (PEvalInf papExactMod false) PJEnv.empty
        (PValEnv.empty.bindAll applyAdd10Decl.params [.nat 32])
        (fun r => r = .nat 42) (fun _ => False) applyAdd10Decl.body := by
      dsimp only [applyAdd10Decl, PWp, PVal.wp]
      have hmod_ar : modArityOf papExactMod "add2" = some 2 := rfl
      have hev_p : ((PValEnv.empty.bindAll applyAdd10Decl.params [.nat 32]).set 2
          (.nat 10)).evalArgs [.var 2] = some [.nat 10] := rfl
      dsimp only [applyAdd10Decl] at hev_p
      rw [hmod_ar, hev_p]; dsimp only [PWp, PVal.wp, ↓reduceIte]
      let ρ2 := ((PValEnv.empty.bindAll applyAdd10Decl.params [.nat 32]).set 2 (.nat 10)).set
        3 (.clo "add2" 2 [.nat 10])
      have hf3 : ρ2 3 = some (.clo "add2" 2 [.nat 10]) := rfl
      have hev3 : ρ2.evalArgs [.var 1] = some [.nat 32] := rfl
      change match ρ2 3, ρ2.evalArgs [.var 1] with
        | some fn, some vs => PApply (PEvalInf papExactMod false) fn vs _ _
        | _, _ => False
      rw [hf3, hev3]; dsimp only; rw [PApply.eq_1]; dsimp only
      exact ⟨fun r => r = .nat 42, fun _ => False,
        ⟨2, .ret (.nat 42), rfl, rfl⟩,
        fun r hr => hr, fun _ hf => False.elim hf⟩
    obtain ⟨f, out, hev_f, hok⟩ := (PWp_iff_PEval hd rfl rfl rfl).mp hpw
    exact ⟨f, out, hev_f, hok⟩
  have hspec : hOfPHo papExactMod (PEvalInf papExactMod false) applyAdd10Decl.name
      [Word.i64 (boxNat 32)] testInitState
      (fun rw σ' => ValRepWith (modCloTab papExactMod) .tobject (.nat 42) rw σ'.objs)
      (fun _ _ => False) := by
    left
    refine ⟨testRtBase, applyAdd10Decl, papExactResEnv, [.nat 32], [], [], 32, 1, 1,
      fun r => r = .nat 42, fun _ => False,
      fun r _ _ _ => r = .nat 42, fun _ _ _ _ => False,
      hd, rfl, papExactResEnv_ok, hrc, (fun _ h => nomatch h), hres, rfl,
      hpeval,
      Or.inr ⟨rfl, 32, by decide, by decide, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩,
      ?_, fun _ _ _ _ _ hf _ => False.elim hf⟩
    rintro r rw σ' _ _ _ rfl _ _ _ hvr _ _ _; exact hvr
  exact papExactMod_perceus_sound_ho applyAdd10Decl hd testRtBase [Word.i64 (boxNat 32)]
    testInitState _ _ testInitState_inv hmatch hspec

end LeanQbeTest.T.LcnfClosuresSemTest

/-! ## 6. Compile-Time `#guard` Matrix & `#assert_std3` (`<= std3`) -/

section ClosuresSemGuards
open LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem LeanQbeTest.T.LcnfClosuresSemTest

-- Positive `RcCheck` and `perceusHoModWf` checks
#guard RcCheck papExactMod == true
#guard RcCheck underAppMod == true
#guard RcCheck overAppMod == true
#guard RcCheck spillApMod == true
#guard RcCheck cloBoxMod == true
#guard RcCheck listMapMod == true

#guard perceusHoModWf papExactMod == true
#guard perceusHoModWf underAppMod == true
#guard perceusHoModWf overAppMod == true
#guard perceusHoModWf spillApMod == true
#guard perceusHoModWf cloBoxMod == true
#guard perceusHoModWf listMapMod == true

-- `Lower1.lowerModuleHo` O(1) `callTable` lowering & `k = 6` spilling sanity checks
#guard (lowerModuleHoFast papExactMod).isOk == true
#guard (lowerModuleHoFast underAppMod).isOk == true
#guard (lowerModuleHoFast overAppMod).isOk == true
#guard (lowerModuleHoFast spillApMod).isOk == true
#guard (lowerModuleHoFast cloBoxMod).isOk == true
#guard (lowerModuleHoFast listMapMod).isOk == true

-- Negative `RcCheck` controls for closure ownership errors
#guard RcCheck badLeakCloMod == false
#guard RcCheck badUseAfterApMod == false
#guard RcCheck badPapSatMod == false

-- Functional `PEval` checks across all higher-order patterns
#guard PEval 20 papExactMod "applyAdd10" [.nat 32] false == some (.ret (.nat 42))
#guard PEval 20 underAppMod "underThenSat" [.nat 12] false == some (.ret (.nat 42))
#guard PEval 20 overAppMod "overApp" [.nat 15, .nat 27] false == some (.ret (.nat 42))
#guard PEval 20 spillApMod "spillAp6" [.nat 21] false == some (.ret (.nat 42))
#guard PEval 20 cloBoxMod "cloBoxUse" [.nat 10, .nat 22] false == some (.ret (.nat 42))
#guard PEval 40 listMapMod "mapAdd10"
    [.ctor 1 [.nat 1, .ctor 1 [.nat 2, .ctor 1 [.nat 3, .ctor 0 [] []] []] []] []] false ==
  some (.ret (.ctor 1 [.nat 11, .ctor 1 [.nat 12, .ctor 1 [.nat 13, .ctor 0 [] []] []] []] []))

end ClosuresSemGuards

#assert_std3 LeanQbe.T.LeanLCNF.Sem.perceus_sound_ho
#assert_std3 LeanQbe.T.LeanLCNF.Sem.perceus_sound_ho_idx
#assert_std3 LeanQbe.T.LeanLCNF.Sem.perceus_sound_res_ho
#assert_std3 LeanQbe.T.LeanLCNF.Sem.perceus_sound_res_ho_idx
#assert_std3 LeanQbe.T.LeanLCNF.Sem.lowerModuleHo_eq_lowerModule_of_no_closures
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.clo_objRepWith_preserved_across_withRc
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.papExactMod_perceus_sound_ho
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.papExactMod_nonvac_hwp
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.underAppMod_perceus_sound_ho
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.overAppMod_perceus_sound_ho
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.spillApMod_perceus_sound_ho
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.cloBoxMod_perceus_sound_ho
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.listMapMod_perceus_sound_ho
#assert_std3 LeanQbeTest.T.LcnfClosuresSemTest.listMapMod_perceus_sound_ho_idx
