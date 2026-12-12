/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
public import LeanQbe.T.Examples.LeanKernelPrep.Ast

/-!
# Pure Lean 4 Functional Specifications for the Mutually-Recursive Miniature Kernel (`Spec`)

Pure, total, structurally-recursive fuel-indexed specifications matching `TypeChecker.lean`
bit-for-bit:
* `Spec.whnf`: delta-reduction (`CONST` `DEF` + `subst_levels`), type-checked zeta-reduction
  (`LET` calling `inferType` and `isDefEq`), and beta-reduction (`APP` of `LAM` via
  `instantiate_bvar0`).
* `Spec.isDefEq`: syntactic fast path, WHNF reduction (`whnf`), structural congruence (`CONST`,
  `APP`, `FORALL`, `LAM`), and Lean 4 proof irrelevance (`proofIrrelStep` calling `inferType`
  and `whnf`).
* `Spec.inferType`: `Sort`, `FVar` (`LocalCtx`), `Const` (`subst_levels`), `App` (`whnf` +
  `isDefEq` + `instantiate_bvar0`), `Forall` (`Level::imax`), `Lam` (verified `Forall` witness
  via `isDefEq`), and `Let` (`whnf` + `isDefEq` + `instantiate_bvar0`).
* `Spec.checkDecl`, `Spec.checkDeclEntry`, `Spec.isDefEqEntry`, `Spec.checkNative`.
* Mutual RAII invariance theorems (`spec_enabled_shift`, `whnf_enabled_eq`, `isDefEq_enabled_eq`,
  `inferType_enabled_eq`, `checkDecl_enabled_eq`): prove EVERY function leaves
  `Diagnostics.enabled` strictly invariant and independent of its input value across arbitrary
  mutual recursion and `TRY` error exits (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernelPrep.Spec

open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast

@[expose] public section

/-- Expected-result triple `(ok, val, err)` paired with updated `Diagnostics`. -/
abbrev KRes := (Bool × BitVec 64 × BitVec 32) × lean__Diagnostics

def okRes (v : BitVec 64) (d : lean__Diagnostics) : KRes :=
  ((true, v, 0#32), d)

def errRes (e : BitVec 32) (d : lean__Diagnostics) : KRes :=
  ((false, 0#64, e), { d with last_err := BitVec.zeroExtend 64 e })

def propErr (e : BitVec 32) (d : lean__Diagnostics) : KRes :=
  ((false, 0#64, e), d)

/-- Monadic `TRY(...)` bind over `KRes`, matching C++0 `expected<T, KernelErr>` propagation. -/
def tryKRes (r : KRes) (k : BitVec 64 → lean__Diagnostics → KRes) : KRes :=
  if r.1.1 then k r.1.2.1 r.2 else propErr r.1.2.2 r.2

def isScalar (e : BitVec 64) : Bool :=
  (e &&& 1#64) != 0#64

def scalarTag (e : BitVec 64) : BitVec 64 :=
  (e >>> 1) &&& 7#64

def scalarPayload (e : BitVec 64) : BitVec 64 :=
  e >>> 4

def asLevel (e : BitVec 64) : BitVec 64 :=
  (e >>> 4) &&& 0xFFFFFF#64

def isNode (e : BitVec 64) : Bool :=
  (e != 0#64) && ((e &&& 7#64) == 0#64)

def nodeIdx (e : BitVec 64) : Nat :=
  ((e >>> 3) - 1#64).toNat

def getNode? (nodes : List lean__ExprNode) (e : BitVec 64) : Option lean__ExprNode :=
  if isNode e then nodes[nodeIdx e]? else none

def isSort (e : BitVec 64) : Bool :=
  isScalar e && (scalarTag e == 3#64)

def sortZero : BitVec 64 := mkSort 0#64

/-- Proof-irrelevance fallback step parameterized by fuel-`k` recursive evaluators
(keeps `whnf` / `isDefEq` / `inferType` purely structurally recursive on `Nat`). -/
def proofIrrelStep
    (inferFn whnfFn : BitVec 64 → lean__Diagnostics → KRes)
    (defEqFn : BitVec 64 → BitVec 64 → lean__Diagnostics → KRes)
    (wa wb : BitVec 64) (d : lean__Diagnostics) : KRes :=
  tryKRes (inferFn wa d) fun ta d1 =>
  tryKRes (inferFn ta d1) fun sa d2 =>
  tryKRes (whnfFn sa d2) fun saW d3 =>
  if saW == sortZero then
    tryKRes (inferFn wb d3) fun tb d4 =>
      defEqFn ta tb d4
  else okRes 0#64 d3

mutual

/-- Pure Lean specification of `lean::whnf`. -/
def whnf (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (e : BitVec 64) (d : lean__Diagnostics) : Nat → KRes
  | 0 => errRes 8#32 d
  | k + 1 =>
    let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
    if isScalar e then
      if scalarTag e == 2#64 then errRes 3#32 d1
      else okRes e d1
    else
      match getNode? nodes e with
      | none => errRes 9#32 d1
      | some nd =>
        if nd.m_tag == 4#8 then
          match findConst cs nd.a0 with
          | none => errRes 1#32 d1
          | some ci =>
            match cs[ci]? with
            | none => errRes 1#32 d1
            | some ce =>
              if ce.m_tag == 1#8 && ce.val_raw != 0#64 then
                whnf cs nodes ls (substLevelsSpec ce.val_raw 0#64 nd.a1) d1 k
              else okRes e d1
        else if nd.m_tag == 8#8 then
          tryKRes (inferType cs nodes ls nd.a1 d1 k) fun valTy d2 =>
          tryKRes (isDefEq cs nodes ls valTy nd.a0 d2 k) fun eqOk d3 =>
          if eqOk == 0#64 then errRes 5#32 d3
          else whnf cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d3 k
        else if nd.m_tag == 5#8 then
          tryKRes (whnf cs nodes ls nd.a0 d1 k) fun fnW d2 =>
          match getNode? nodes fnW with
          | some fnNd =>
            if fnNd.m_tag == 6#8 then
              whnf cs nodes ls (instantiateBVar0Spec fnNd.a1 nd.a1) d2 k
            else okRes e d2
          | none => okRes e d2
        else if nd.m_tag == 6#8 || nd.m_tag == 7#8 then
          okRes e d1
        else errRes 9#32 d1

/-- Pure Lean specification of `lean::is_def_eq`. -/
def isDefEq (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (a b : BitVec 64) (d : lean__Diagnostics) : Nat → KRes
  | 0 => errRes 8#32 d
  | k + 1 =>
    let pi := proofIrrelStep
      (fun x dx => inferType cs nodes ls x dx k)
      (fun x dx => whnf cs nodes ls x dx k)
      (fun x y dx => isDefEq cs nodes ls x y dx k)
    let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
    if a == b then okRes 1#64 d1
    else
      tryKRes (whnf cs nodes ls a d1 k) fun wa d2 =>
      tryKRes (whnf cs nodes ls b d2 k) fun wb d3 =>
      if wa == wb then okRes 1#64 d3
      else
        match getNode? nodes wa, getNode? nodes wb with
        | some na, some nb =>
          if na.m_tag == nb.m_tag then
            if na.m_tag == 4#8 then
              if na.a0 == nb.a0 && na.a1 == nb.a1 then okRes 1#64 d3
              else pi wa wb d3
            else if na.m_tag == 5#8 || na.m_tag == 7#8 || na.m_tag == 6#8 then
              tryKRes (isDefEq cs nodes ls na.a0 nb.a0 d3 k) fun eq0 d4 =>
              if eq0 != 0#64 then
                tryKRes (isDefEq cs nodes ls na.a1 nb.a1 d4 k) fun eq1 d5 =>
                if eq1 != 0#64 then okRes 1#64 d5
                else pi wa wb d5
              else pi wa wb d4
            else pi wa wb d3
          else pi wa wb d3
        | _, _ => pi wa wb d3

/-- Pure Lean specification of `lean::infer_type`. -/
def inferType (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (e : BitVec 64) (d : lean__Diagnostics) : Nat → KRes
  | 0 => errRes 8#32 d
  | k + 1 =>
    let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
    if isScalar e then
      let stag := scalarTag e
      if stag == 2#64 then errRes 3#32 d1
      else if stag == 0#64 then errRes 4#32 d1
      else if stag == 1#64 then
        match findLocal ls (scalarPayload e) with
        | none => errRes 4#32 d1
        | some ty => okRes ty d1
      else if stag == 3#64 then
        okRes (mkSort (levelSucc (asLevel e))) d1
      else errRes 9#32 d1
    else
      match getNode? nodes e with
      | none => errRes 9#32 d1
      | some nd =>
        if nd.m_tag == 4#8 then
          match findConst cs nd.a0 with
          | none => errRes 1#32 d1
          | some ci =>
            match cs[ci]? with
            | none => errRes 1#32 d1
            | some ce => okRes (substLevelsSpec ce.type_raw 0#64 nd.a1) d1
        else if nd.m_tag == 5#8 then
          tryKRes (inferType cs nodes ls nd.a0 d1 k) fun fnTy d2 =>
          tryKRes (whnf cs nodes ls fnTy d2 k) fun fnTyW d3 =>
          match getNode? nodes fnTyW with
          | none => errRes 6#32 d3
          | some piNd =>
            if piNd.m_tag != 7#8 then errRes 6#32 d3
            else
              tryKRes (inferType cs nodes ls nd.a1 d3 k) fun argTy d4 =>
              tryKRes (isDefEq cs nodes ls argTy piNd.a0 d4 k) fun eqOk d5 =>
              if eqOk == 0#64 then errRes 5#32 d5
              else okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5
        else if nd.m_tag == 7#8 then
          tryKRes (inferType cs nodes ls nd.a0 d1 k) fun dTy d2 =>
          tryKRes (whnf cs nodes ls dTy d2 k) fun dW d3 =>
          if !isSort dW then errRes 7#32 d3
          else
            tryKRes (inferType cs nodes ls nd.a1 d3 k) fun cTy d4 =>
            tryKRes (whnf cs nodes ls cTy d4 k) fun cW d5 =>
            if !isSort cW then errRes 7#32 d5
            else okRes (mkSort (levelImax (asLevel dW) (asLevel cW))) d5
        else if nd.m_tag == 6#8 then
          tryKRes (inferType cs nodes ls nd.a0 d1 k) fun dTy d2 =>
          tryKRes (whnf cs nodes ls dTy d2 k) fun dW d3 =>
          if !isSort dW then errRes 7#32 d3
          else
            tryKRes (inferType cs nodes ls nd.a1 d3 k) fun bTy d4 =>
            match getNode? nodes nd.a2 with
            | none => errRes 5#32 d4
            | some piNd =>
              if piNd.m_tag != 7#8 then errRes 5#32 d4
              else
                tryKRes (isDefEq cs nodes ls nd.a0 piNd.a0 d4 k) fun eqD d5 =>
                if eqD == 0#64 then errRes 5#32 d5
                else
                  tryKRes (isDefEq cs nodes ls bTy piNd.a1 d5 k) fun eqC d6 =>
                  if eqC == 0#64 then errRes 5#32 d6
                  else okRes nd.a2 d6
        else if nd.m_tag == 8#8 then
          tryKRes (inferType cs nodes ls nd.a0 d1 k) fun tTy d2 =>
          tryKRes (whnf cs nodes ls tTy d2 k) fun tW d3 =>
          if !isSort tW then errRes 7#32 d3
          else
            tryKRes (inferType cs nodes ls nd.a1 d3 k) fun vTy d4 =>
            tryKRes (isDefEq cs nodes ls vTy nd.a0 d4 k) fun eqV d5 =>
            if eqV == 0#64 then errRes 5#32 d5
            else inferType cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d5 k
        else errRes 9#32 d1

end

/-- Named shorthand for the proof-irrelevance fallback at fuel `k`. -/
def isDefEqProofIrrel (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (wa wb : BitVec 64) (d : lean__Diagnostics) (k : Nat) : KRes :=
  proofIrrelStep
    (fun x dx => inferType cs nodes ls x dx k)
    (fun x dx => whnf cs nodes ls x dx k)
    (fun x y dx => isDefEq cs nodes ls x y dx k)
    wa wb d

/-- Pure Lean specification of `lean::check_decl`. -/
def checkDecl (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (declName e : BitVec 64) (d : lean__Diagnostics)
    (fuel : Nat) : KRes :=
  match findConst cs declName with
  | some _ => errRes 2#32 d
  | none =>
    tryKRes (inferType cs nodes ls e d fuel) fun ty d1 =>
    tryKRes (inferType cs nodes ls ty d1 fuel) fun tySort d2 =>
    tryKRes (whnf cs nodes ls tySort d2 fuel) fun tySortW d3 =>
    if !isSort tySortW then errRes 7#32 d3
    else okRes ty d3

/-- Pack an `expected<u64, KernelErr>` return triple into the `extern "C"` `u64` result word. -/
def packEntryRet (r : Bool × BitVec 64 × BitVec 32) : BitVec 64 :=
  if r.1 then r.2.1 else 0xFFFF000000000000#64 ||| BitVec.zeroExtend 64 r.2.2

/-- Pure Lean specification of `extern "C" lean_kernel_check_decl_entry`. -/
def checkDeclEntry (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (declName e : BitVec 64) (d : lean__Diagnostics)
    (fuel : Nat) : BitVec 64 × lean__Diagnostics :=
  let (r, d') := checkDecl cs nodes ls declName e d fuel
  (packEntryRet r, d')

/-- Pure Lean specification of `extern "C" lean_kernel_is_def_eq_entry`. -/
def isDefEqEntry (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (a b : BitVec 64) (d : lean__Diagnostics)
    (fuel : Nat) : BitVec 64 × lean__Diagnostics :=
  let (r, d') := isDefEq cs nodes ls a b d fuel
  (packEntryRet r, d')

/-- Pack `(declName, fuel, initEnabled, exprRaw)` into the 64-bit `packed_req` native argument. -/
def packNativeReq (declName : BitVec 16) (fuel initEnabled : BitVec 8)
    (exprRaw : BitVec 32) : BitVec 64 :=
  BitVec.zeroExtend 64 declName |||
  (BitVec.zeroExtend 64 fuel <<< 16) |||
  (BitVec.zeroExtend 64 initEnabled <<< 24) |||
  (BitVec.zeroExtend 64 exprRaw <<< 32)

/-- Pure Lean specification of `extern "C" lean_kernel_check_native`. -/
def checkNative (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (packedReq : BitVec 64) : BitVec 64 × lean__Diagnostics :=
  let declName := packedReq &&& 0xFFFF#64
  let fuel := ((packedReq >>> 16) &&& 0xFF#64).toNat
  let initEnabled : BitVec 32 := BitVec.setWidth 32 ((packedReq >>> 24) &&& 0xFF#64)
  let exprRaw := packedReq >>> 32
  let d0 : lean__Diagnostics := { enabled := initEnabled, checks := 0#32, last_err := 0#64 }
  checkDeclEntry cs nodes [] declName exprRaw d0 fuel

end

/-! ## RAII `Diagnostics.enabled` Invariance & Independence Theorems (`<= std3`) -/

/-- Relational shift property: shifting `d.enabled` from `d.enabled` to `en1` shifts the final
`Diagnostics.enabled` identically without changing the returned `(ok, val, err)`, `checks`, or
`last_err`. -/
@[expose] public def KResDiagShift (res1 res2 : KRes) (en1 en2 : BitVec 32) : Prop :=
  res1.1 = res2.1 ∧
  res1.2.enabled = en1 ∧
  res2.2.enabled = en2 ∧
  { res1.2 with enabled := en2 } = res2.2

private theorem kResDiagShift_ok (v : BitVec 64) (d : lean__Diagnostics) (en : BitVec 32) :
    KResDiagShift (okRes v { d with enabled := en }) (okRes v d) en d.enabled :=
  ⟨rfl, rfl, rfl, by cases d; rfl⟩

private theorem kResDiagShift_err (e : BitVec 32) (d : lean__Diagnostics) (en : BitVec 32) :
    KResDiagShift (errRes e { d with enabled := en }) (errRes e d) en d.enabled :=
  ⟨rfl, rfl, rfl, by cases d; rfl⟩

private theorem kResDiagShift_step {r1 r2 : KRes} {en1 en2 : BitVec 32}
    (h : KResDiagShift r1 r2 en1 en2) :
    r1.2 = { r2.2 with enabled := en1 } := by
  rcases h with ⟨_, he1, _, hsh⟩
  have hc := congrArg lean__Diagnostics.checks hsh
  have hl := congrArg lean__Diagnostics.last_err hsh
  cases h1 : r1.2; cases h2 : r2.2
  simp_all

private theorem kResDiagShift_try {r1 r2 : KRes} {en1 en2 : BitVec 32}
    {k : BitVec 64 → lean__Diagnostics → KRes}
    (hr : KResDiagShift r1 r2 en1 en2)
    (hk : ∀ v d, KResDiagShift (k v { d with enabled := en1 }) (k v d) en1 d.enabled) :
    KResDiagShift (tryKRes r1 k) (tryKRes r2 k) en1 en2 := by
  unfold tryKRes
  rw [hr.1]
  split
  · rw [kResDiagShift_step hr]
    have h := hk r2.1.2.1 r2.2
    rwa [hr.2.2.1] at h
  · exact ⟨rfl, hr.2.1, hr.2.2.1, hr.2.2.2⟩

/-- Joint strong-induction theorem proving `whnf`, `isDefEq`, and `inferType` are all
strictly invariant and independent of `Diagnostics.enabled` across arbitrary mutual recursion
(the pure semantic backbone of `ScopedDiagnostics` RAII restoration!). -/
public theorem spec_enabled_shift (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (en : BitVec 32) :
    ∀ fuel : Nat,
      (∀ e d, KResDiagShift
        (whnf cs nodes ls e { d with enabled := en } fuel)
        (whnf cs nodes ls e d fuel) en d.enabled) ∧
      (∀ a b d, KResDiagShift
        (isDefEq cs nodes ls a b { d with enabled := en } fuel)
        (isDefEq cs nodes ls a b d fuel) en d.enabled) ∧
      (∀ e d, KResDiagShift
        (inferType cs nodes ls e { d with enabled := en } fuel)
        (inferType cs nodes ls e d fuel) en d.enabled) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ d => kResDiagShift_err 8#32 d en,
            fun _ _ d => kResDiagShift_err 8#32 d en,
            fun _ d => kResDiagShift_err 8#32 d en⟩
  | succ k ih =>
    rcases ih with ⟨ihW, ihE, ihI⟩
    have ihPI : ∀ wa wb d, KResDiagShift
        (proofIrrelStep
          (fun x dx => inferType cs nodes ls x dx k)
          (fun x dx => whnf cs nodes ls x dx k)
          (fun x y dx => isDefEq cs nodes ls x y dx k)
          wa wb { d with enabled := en })
        (proofIrrelStep
          (fun x dx => inferType cs nodes ls x dx k)
          (fun x dx => whnf cs nodes ls x dx k)
          (fun x y dx => isDefEq cs nodes ls x y dx k)
          wa wb d) en d.enabled := by
      intro wa wb d
      unfold proofIrrelStep
      refine kResDiagShift_try (ihI wa d) fun ta d1 => ?_
      refine kResDiagShift_try (ihI ta d1) fun sa d2 => ?_
      refine kResDiagShift_try (ihW sa d2) fun saW d3 => ?_
      split
      · exact kResDiagShift_try (ihI wb d3) fun tb d4 => ihE ta tb d4
      · exact kResDiagShift_ok 0#64 d3 en
    refine ⟨?_, ?_, ?_⟩
    · intro e d
      conv => lhs; unfold whnf
      conv => rhs; unfold whnf
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      change KResDiagShift (if isScalar e then _ else _) (if isScalar e then _ else _) en d1.enabled
      split
      · split
        · exact kResDiagShift_err 3#32 d1 en
        · exact kResDiagShift_ok e d1 en
      · cases getNode? nodes e with
        | none => exact kResDiagShift_err 9#32 d1 en
        | some nd =>
          dsimp only
          split
          · cases findConst cs nd.a0 with
            | none => exact kResDiagShift_err 1#32 d1 en
            | some ci =>
              dsimp only
              cases cs[ci]? with
              | none => exact kResDiagShift_err 1#32 d1 en
              | some ce =>
                dsimp only
                split
                · exact ihW (substLevelsSpec ce.val_raw 0#64 nd.a1) d1
                · exact kResDiagShift_ok e d1 en
          · split
            · refine kResDiagShift_try (ihI nd.a1 d1) fun valTy d2 => ?_
              refine kResDiagShift_try (ihE valTy nd.a0 d2) fun eqOk d3 => ?_
              split
              · exact kResDiagShift_err 5#32 d3 en
              · exact ihW (instantiateBVar0Spec nd.a2 nd.a1) d3
            · split
              · refine kResDiagShift_try (ihW nd.a0 d1) fun fnW d2 => ?_
                cases getNode? nodes fnW with
                | none => exact kResDiagShift_ok e d2 en
                | some fnNd =>
                  dsimp only
                  split
                  · exact ihW (instantiateBVar0Spec fnNd.a1 nd.a1) d2
                  · exact kResDiagShift_ok e d2 en
              · split
                · exact kResDiagShift_ok e d1 en
                · exact kResDiagShift_err 9#32 d1 en
    · intro a b d
      conv => lhs; unfold isDefEq
      conv => rhs; unfold isDefEq
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      change KResDiagShift (if (a == b) = true then _ else _) (if (a == b) = true then _ else _)
        en d1.enabled
      split
      · exact kResDiagShift_ok 1#64 d1 en
      · refine kResDiagShift_try (ihW a d1) fun wa d2 => ?_
        refine kResDiagShift_try (ihW b d2) fun wb d3 => ?_
        split
        · exact kResDiagShift_ok 1#64 d3 en
        · cases getNode? nodes wa <;> cases getNode? nodes wb
          · exact ihPI wa wb d3
          · exact ihPI wa wb d3
          · exact ihPI wa wb d3
          · rename_i na nb
            dsimp only
            split
            · split
              · split
                · exact kResDiagShift_ok 1#64 d3 en
                · exact ihPI wa wb d3
              · split
                · refine kResDiagShift_try (ihE na.a0 nb.a0 d3) fun eq0 d4 => ?_
                  split
                  · refine kResDiagShift_try (ihE na.a1 nb.a1 d4) fun eq1 d5 => ?_
                    split
                    · exact kResDiagShift_ok 1#64 d5 en
                    · exact ihPI wa wb d5
                  · exact ihPI wa wb d4
                · exact ihPI wa wb d3
            · exact ihPI wa wb d3
    · intro e d
      conv => lhs; unfold inferType
      conv => rhs; unfold inferType
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      change KResDiagShift (if isScalar e then _ else _) (if isScalar e then _ else _) en d1.enabled
      cases isScalar e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases getNode? nodes e with
        | none => exact kResDiagShift_err 9#32 d1 en
        | some nd =>
          dsimp only
          cases (nd.m_tag == 4#8)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (nd.m_tag == 5#8)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (nd.m_tag == 7#8)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (nd.m_tag == 6#8)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (nd.m_tag == 8#8)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact kResDiagShift_err 9#32 d1 en
                  · simp only [↓reduceIte]
                    refine kResDiagShift_try (ihI nd.a0 d1) fun tTy d2 => ?_
                    refine kResDiagShift_try (ihW tTy d2) fun tW d3 => ?_
                    cases (!isSort tW)
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      refine kResDiagShift_try (ihI nd.a1 d3) fun vTy d4 => ?_
                      refine kResDiagShift_try (ihE vTy nd.a0 d4) fun eqV d5 => ?_
                      cases (eqV == 0#64)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ihI (instantiateBVar0Spec nd.a2 nd.a1) d5
                      · simp only [↓reduceIte]; exact kResDiagShift_err 5#32 d5 en
                    · simp only [↓reduceIte]; exact kResDiagShift_err 7#32 d3 en
                · simp only [↓reduceIte]
                  refine kResDiagShift_try (ihI nd.a0 d1) fun dTy d2 => ?_
                  refine kResDiagShift_try (ihW dTy d2) fun dW d3 => ?_
                  cases (!isSort dW)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine kResDiagShift_try (ihI nd.a1 d3) fun bTy d4 => ?_
                    cases getNode? nodes nd.a2 with
                    | none => exact kResDiagShift_err 5#32 d4 en
                    | some piNd =>
                      dsimp only
                      cases (piNd.m_tag != 7#8)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        refine kResDiagShift_try (ihE nd.a0 piNd.a0 d4) fun eqD d5 => ?_
                        cases (eqD == 0#64)
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          refine kResDiagShift_try (ihE bTy piNd.a1 d5) fun eqC d6 => ?_
                          cases (eqC == 0#64)
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            exact kResDiagShift_ok nd.a2 d6 en
                          · simp only [↓reduceIte]; exact kResDiagShift_err 5#32 d6 en
                        · simp only [↓reduceIte]; exact kResDiagShift_err 5#32 d5 en
                      · simp only [↓reduceIte]; exact kResDiagShift_err 5#32 d4 en
                  · simp only [↓reduceIte]; exact kResDiagShift_err 7#32 d3 en
              · simp only [↓reduceIte]
                refine kResDiagShift_try (ihI nd.a0 d1) fun dTy d2 => ?_
                refine kResDiagShift_try (ihW dTy d2) fun dW d3 => ?_
                cases (!isSort dW)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine kResDiagShift_try (ihI nd.a1 d3) fun cTy d4 => ?_
                  refine kResDiagShift_try (ihW cTy d4) fun cW d5 => ?_
                  cases (!isSort cW)
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact kResDiagShift_ok _ d5 en
                  · simp only [↓reduceIte]; exact kResDiagShift_err 7#32 d5 en
                · simp only [↓reduceIte]; exact kResDiagShift_err 7#32 d3 en
            · simp only [↓reduceIte]
              refine kResDiagShift_try (ihI nd.a0 d1) fun fnTy d2 => ?_
              refine kResDiagShift_try (ihW fnTy d2) fun fnTyW d3 => ?_
              cases getNode? nodes fnTyW with
              | none => exact kResDiagShift_err 6#32 d3 en
              | some piNd =>
                dsimp only
                cases (piNd.m_tag != 7#8)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine kResDiagShift_try (ihI nd.a1 d3) fun argTy d4 => ?_
                  refine kResDiagShift_try (ihE argTy piNd.a0 d4) fun eqOk d5 => ?_
                  cases (eqOk == 0#64)
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact kResDiagShift_ok _ d5 en
                  · simp only [↓reduceIte]; exact kResDiagShift_err 5#32 d5 en
                · simp only [↓reduceIte]; exact kResDiagShift_err 6#32 d3 en
          · simp only [↓reduceIte]
            cases findConst cs nd.a0 with
            | none => exact kResDiagShift_err 1#32 d1 en
            | some ci =>
              dsimp only
              cases cs[ci]? with
              | none => exact kResDiagShift_err 1#32 d1 en
              | some ce => exact kResDiagShift_ok _ d1 en
      · simp only [↓reduceIte]
        cases (scalarTag e == 2#64)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (scalarTag e == 0#64)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (scalarTag e == 1#64)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (scalarTag e == 3#64)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact kResDiagShift_err 9#32 d1 en
              · simp only [↓reduceIte]; exact kResDiagShift_ok _ d1 en
            · simp only [↓reduceIte]
              cases findLocal ls (scalarPayload e) with
              | none => exact kResDiagShift_err 4#32 d1 en
              | some ty => exact kResDiagShift_ok ty d1 en
          · simp only [↓reduceIte]; exact kResDiagShift_err 4#32 d1 en
        · simp only [↓reduceIte]; exact kResDiagShift_err 3#32 d1 en

public theorem whnf_enabled_shift (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (e : BitVec 64) (d : lean__Diagnostics) (en : BitVec 32)
    (fuel : Nat) :
    KResDiagShift (whnf cs nodes ls e { d with enabled := en } fuel)
      (whnf cs nodes ls e d fuel) en d.enabled :=
  (spec_enabled_shift cs nodes ls en fuel).1 e d

public theorem isDefEq_enabled_shift (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (a b : BitVec 64) (d : lean__Diagnostics) (en : BitVec 32)
    (fuel : Nat) :
    KResDiagShift (isDefEq cs nodes ls a b { d with enabled := en } fuel)
      (isDefEq cs nodes ls a b d fuel) en d.enabled :=
  (spec_enabled_shift cs nodes ls en fuel).2.1 a b d

public theorem inferType_enabled_shift (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (e : BitVec 64) (d : lean__Diagnostics) (en : BitVec 32)
    (fuel : Nat) :
    KResDiagShift (inferType cs nodes ls e { d with enabled := en } fuel)
      (inferType cs nodes ls e d fuel) en d.enabled :=
  (spec_enabled_shift cs nodes ls en fuel).2.2 e d

public theorem checkDecl_enabled_shift (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (declName e : BitVec 64) (d : lean__Diagnostics)
    (en : BitVec 32) (fuel : Nat) :
    KResDiagShift (checkDecl cs nodes ls declName e { d with enabled := en } fuel)
      (checkDecl cs nodes ls declName e d fuel) en d.enabled := by
  unfold checkDecl
  cases findConst cs declName with
  | some _ => exact kResDiagShift_err 2#32 d en
  | none =>
    refine kResDiagShift_try (inferType_enabled_shift cs nodes ls e d en fuel) fun ty d1 => ?_
    refine kResDiagShift_try (inferType_enabled_shift cs nodes ls ty d1 en fuel) fun tySort d2 => ?_
    refine kResDiagShift_try (whnf_enabled_shift cs nodes ls tySort d2 en fuel) fun tySortW d3 => ?_
    split
    · exact kResDiagShift_err 7#32 d3 en
    · exact kResDiagShift_ok ty d3 en

public theorem whnf_enabled_eq (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (e : BitVec 64) (d : lean__Diagnostics) (fuel : Nat) :
    (whnf cs nodes ls e d fuel).2.enabled = d.enabled :=
  (whnf_enabled_shift cs nodes ls e d d.enabled fuel).2.2.1

public theorem isDefEq_enabled_eq (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (a b : BitVec 64) (d : lean__Diagnostics) (fuel : Nat) :
    (isDefEq cs nodes ls a b d fuel).2.enabled = d.enabled :=
  (isDefEq_enabled_shift cs nodes ls a b d d.enabled fuel).2.2.1

public theorem inferType_enabled_eq (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (e : BitVec 64) (d : lean__Diagnostics) (fuel : Nat) :
    (inferType cs nodes ls e d fuel).2.enabled = d.enabled :=
  (inferType_enabled_shift cs nodes ls e d d.enabled fuel).2.2.1

public theorem checkDecl_enabled_eq (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (ls : List lean__LocalEntry) (declName e : BitVec 64) (d : lean__Diagnostics) (fuel : Nat) :
    (checkDecl cs nodes ls declName e d fuel).2.enabled = d.enabled :=
  (checkDecl_enabled_shift cs nodes ls declName e d d.enabled fuel).2.2.1

/-! ## Shared Concrete Fixture & Kernel-Evaluated Witnesses for Dual-Arch Native Tests -/

@[expose] public def sampleNativeConsts : List lean__ConstEntry := [
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 0#8,
    name_raw := 1#64, type_raw := mkSort 0x100#64, val_raw := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 0#8,
    name_raw := 2#64, type_raw := mkNode 0, val_raw := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 1#8,
    name_raw := 3#64, type_raw := mkNode 2, val_raw := mkNode 3 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 0#8,
    name_raw := 6#64, type_raw := mkSort 0#64, val_raw := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 2#8,
    name_raw := 7#64, type_raw := mkNode 6, val_raw := 0#64 }
]

@[expose] public def mkSampleNode (tag : BitVec 8) (a0 a1 a2 : BitVec 64 := 0#64) :
    lean__ExprNode :=
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := tag, a0 := a0, a1 := a1, a2 := a2 }

@[expose] public def sampleNativeNodes : List lean__ExprNode := [
  mkSampleNode 4#8 1#64 0#64 0#64,
  mkSampleNode 4#8 2#64 0#64 0#64,
  mkSampleNode 7#8 (mkNode 0) (mkNode 0) 0#64,
  mkSampleNode 6#8 (mkNode 0) (mkBVar 0#64) (mkNode 2),
  mkSampleNode 4#8 3#64 0#64 0#64,
  mkSampleNode 5#8 (mkNode 4) (mkNode 1) 0#64,
  mkSampleNode 4#8 6#64 0#64 0#64,
  mkSampleNode 4#8 7#64 0#64 0#64,
  mkSampleNode 5#8 (mkNode 4) (mkNode 7) 0#64
]

@[expose] public def reqSort0 : UInt64 :=
  (packNativeReq 200#16 20#8 7#8 (BitVec.setWidth 32 (mkSort 0#64))).toNat.toUInt64

@[expose] public def reqAppIdZero : UInt64 :=
  (packNativeReq 201#16 20#8 7#8 (BitVec.setWidth 32 (mkNode 5))).toNat.toUInt64

@[expose] public def reqTypeMismatch : UInt64 :=
  (packNativeReq 202#16 20#8 7#8 (BitVec.setWidth 32 (mkNode 8))).toNat.toUInt64

private theorem tryKRes_ok (v : BitVec 64) (d : lean__Diagnostics)
    (k : BitVec 64 → lean__Diagnostics → KRes) :
    tryKRes (okRes v d) k = k v d := rfl

private theorem tryKRes_err (e : BitVec 32) (d : lean__Diagnostics)
    (k : BitVec 64 → lean__Diagnostics → KRes) :
    tryKRes (errRes e d) k = propErr e { d with last_err := BitVec.zeroExtend 64 e } := rfl

private theorem findConst_sampleNativeConsts (k : BitVec 64) :
    findConst sampleNativeConsts k =
      if 1#64 == k then some 0
      else if 2#64 == k then some 1
      else if 3#64 == k then some 2
      else if 6#64 == k then some 3
      else if 7#64 == k then some 4
      else none := by
  unfold findConst
  rw [findConstFrom_step _ _ (by decide), findConstFrom_step _ _ (by decide),
      findConstFrom_step _ _ (by decide), findConstFrom_step _ _ (by decide),
      findConstFrom_step _ _ (by decide), findConstFrom_ge _ _ (by decide)]
  rfl

private theorem sample_inferType_node4 (d : lean__Diagnostics) (k : Nat) :
    inferType sampleNativeConsts sampleNativeNodes [] (mkNode 4) d (k + 1) =
      okRes (mkNode 2) { d with checks := d.checks + 1#32 } := by
  unfold inferType
  have hgn : getNode? sampleNativeNodes (mkNode 4) = some (mkSampleNode 4#8 3#64 0#64 0#64) := rfl
  have hsc : isScalar (mkNode 4) = false := rfl
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
    findConst_sampleNativeConsts]
  rfl

public theorem sampleNative_checkNative_sort0 :
    checkNative sampleNativeConsts sampleNativeNodes reqSort0.toBitVec =
      (mkSort 0x100#64, { enabled := 7#32, checks := 3#32, last_err := 0#64 }) := by
  dsimp only [checkNative, reqSort0, packNativeReq, checkDeclEntry, checkDecl]
  rw [findConst_sampleNativeConsts]
  rfl

public theorem sampleNative_checkNative_appIdZero :
    (checkNative sampleNativeConsts sampleNativeNodes reqAppIdZero.toBitVec).1 = mkNode 0 ∧
    (checkNative sampleNativeConsts sampleNativeNodes reqAppIdZero.toBitVec).2.enabled =
      7#32 := by
  refine ⟨?_, checkDecl_enabled_eq _ _ _ _ _ _ _⟩
  have hi1 : ∀ d k, inferType sampleNativeConsts sampleNativeNodes [] (mkNode 1) d (k + 1) =
      okRes (mkNode 0) { d with checks := d.checks + 1#32 } := by
    intro d k; unfold inferType
    have hgn : getNode? sampleNativeNodes (mkNode 1) = some (mkSampleNode 4#8 2#64 0#64 0#64) := rfl
    have hsc : isScalar (mkNode 1) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
      findConst_sampleNativeConsts]
    rfl
  have hi0 : ∀ d k, inferType sampleNativeConsts sampleNativeNodes [] (mkNode 0) d (k + 1) =
      okRes (mkSort 0x100#64) { d with checks := d.checks + 1#32 } := by
    intro d k; unfold inferType
    have hgn : getNode? sampleNativeNodes (mkNode 0) = some (mkSampleNode 4#8 1#64 0#64 0#64) := rfl
    have hsc : isScalar (mkNode 0) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
      findConst_sampleNativeConsts]
    rfl
  have hi5 : inferType sampleNativeConsts sampleNativeNodes [] (mkNode 5)
      { enabled := 7#32, checks := 0#32, last_err := 0#64 } 20 =
      okRes (mkNode 0) { enabled := 7#32, checks := 5#32, last_err := 0#64 } := by
    conv => lhs; unfold inferType
    have hgn : getNode? sampleNativeNodes (mkNode 5) =
        some (mkSampleNode 5#8 (mkNode 4) (mkNode 1) 0#64) := rfl
    have hsc : isScalar (mkNode 5) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode,
      show (5#8 == 4#8) = false by decide, beq_self_eq_true, sample_inferType_node4, hi1,
      tryKRes_ok]
    rfl
  have h0 : checkNative sampleNativeConsts sampleNativeNodes reqAppIdZero.toBitVec =
      checkDeclEntry sampleNativeConsts sampleNativeNodes [] 201#64 (mkNode 5)
        { enabled := 7#32, checks := 0#32, last_err := 0#64 } 20 := rfl
  rw [h0]
  unfold checkDeclEntry checkDecl
  simp only [findConst_sampleNativeConsts, show (1#64 == 201#64) = false by decide,
    show (2#64 == 201#64) = false by decide, show (3#64 == 201#64) = false by decide,
    show (6#64 == 201#64) = false by decide, show (7#64 == 201#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte, hi5, hi0, tryKRes_ok]
  rfl

public theorem sampleNative_checkNative_typeMismatch :
    (checkNative sampleNativeConsts sampleNativeNodes reqTypeMismatch.toBitVec).1 =
      0xFFFF000000000005#64 ∧
    (checkNative sampleNativeConsts sampleNativeNodes reqTypeMismatch.toBitVec).2.enabled =
      7#32 := by
  refine ⟨?_, checkDecl_enabled_eq _ _ _ _ _ _ _⟩
  have hi7 : ∀ d k, inferType sampleNativeConsts sampleNativeNodes [] (mkNode 7) d (k + 1) =
      okRes (mkNode 6) { d with checks := d.checks + 1#32 } := by
    intro d k; unfold inferType
    have hgn : getNode? sampleNativeNodes (mkNode 7) = some (mkSampleNode 4#8 7#64 0#64 0#64) := rfl
    have hsc : isScalar (mkNode 7) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
      findConst_sampleNativeConsts]
    rfl
  have hi6 : ∀ d k, inferType sampleNativeConsts sampleNativeNodes [] (mkNode 6) d (k + 1) =
      okRes (mkSort 0#64) { d with checks := d.checks + 1#32 } := by
    intro d k; unfold inferType
    have hgn : getNode? sampleNativeNodes (mkNode 6) = some (mkSampleNode 4#8 6#64 0#64 0#64) := rfl
    have hsc : isScalar (mkNode 6) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
      findConst_sampleNativeConsts]
    rfl
  have hw6 : ∀ d k, whnf sampleNativeConsts sampleNativeNodes [] (mkNode 6) d (k + 1) =
      okRes (mkNode 6) { d with checks := d.checks + 1#32 } := by
    intro d k; unfold whnf
    have hgn : getNode? sampleNativeNodes (mkNode 6) = some (mkSampleNode 4#8 6#64 0#64 0#64) := rfl
    have hsc : isScalar (mkNode 6) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
      findConst_sampleNativeConsts]
    rfl
  have hw0 : ∀ d k, whnf sampleNativeConsts sampleNativeNodes [] (mkNode 0) d (k + 1) =
      okRes (mkNode 0) { d with checks := d.checks + 1#32 } := by
    intro d k; unfold whnf
    have hgn : getNode? sampleNativeNodes (mkNode 0) = some (mkSampleNode 4#8 1#64 0#64 0#64) := rfl
    have hsc : isScalar (mkNode 0) = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode, beq_self_eq_true,
      findConst_sampleNativeConsts]
    rfl
  have hde : ∀ d, isDefEq sampleNativeConsts sampleNativeNodes [] (mkNode 6) (mkNode 0) d 19 =
      okRes 0#64 { d with checks := d.checks + 6#32 } := by
    intro d; conv => lhs; unfold isDefEq
    have hgn6 : getNode? sampleNativeNodes (mkNode 6) =
        some (mkSampleNode 4#8 6#64 0#64 0#64) := rfl
    have hgn0 : getNode? sampleNativeNodes (mkNode 0) =
        some (mkSampleNode 4#8 1#64 0#64 0#64) := rfl
    simp only [show (mkNode 6 == mkNode 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      hw6, hw0, tryKRes_ok, hgn6, hgn0, mkSampleNode, beq_self_eq_true,
      show (6#64 == 1#64) = false by decide, Bool.false_and, proofIrrelStep, hi6]
    have his : ∀ d1, inferType sampleNativeConsts sampleNativeNodes [] (mkSort 0#64) d1 18 =
        okRes (mkSort 0x100#64) { d1 with checks := d1.checks + 1#32 } := fun _ => rfl
    have hws : ∀ d2, whnf sampleNativeConsts sampleNativeNodes [] (mkSort 0x100#64) d2 18 =
        okRes (mkSort 0x100#64) { d2 with checks := d2.checks + 1#32 } := fun _ => rfl
    simp only [his, hws, tryKRes_ok, show (mkSort 0x100#64 == sortZero) = false by decide,
      Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc]
    rfl
  have hi8 : inferType sampleNativeConsts sampleNativeNodes [] (mkNode 8)
      { enabled := 7#32, checks := 0#32, last_err := 0#64 } 20 =
      errRes 5#32 { enabled := 7#32, checks := 10#32, last_err := 0#64 } := by
    conv => lhs; unfold inferType
    have hgn : getNode? sampleNativeNodes (mkNode 8) =
        some (mkSampleNode 5#8 (mkNode 4) (mkNode 7) 0#64) := rfl
    have hsc : isScalar (mkNode 8) = false := rfl
    have hw2 : ∀ d1, whnf sampleNativeConsts sampleNativeNodes [] (mkNode 2) d1 19 =
        okRes (mkNode 2) { d1 with checks := d1.checks + 1#32 } := fun _ => rfl
    have hgn2 : getNode? sampleNativeNodes (mkNode 2) =
        some (mkSampleNode 7#8 (mkNode 0) (mkNode 0) 0#64) := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, mkSampleNode,
      show (5#8 == 4#8) = false by decide, beq_self_eq_true, sample_inferType_node4, hw2, hi7,
      tryKRes_ok, hgn2, show (7#8 != 7#8) = false by decide, hde, BitVec.add_assoc]
    rfl
  have h0 : checkNative sampleNativeConsts sampleNativeNodes reqTypeMismatch.toBitVec =
      checkDeclEntry sampleNativeConsts sampleNativeNodes [] 202#64 (mkNode 8)
        { enabled := 7#32, checks := 0#32, last_err := 0#64 } 20 := rfl
  rw [h0]
  unfold checkDeclEntry checkDecl
  simp only [findConst_sampleNativeConsts, show (1#64 == 202#64) = false by decide,
    show (2#64 == 202#64) = false by decide, show (3#64 == 202#64) = false by decide,
    show (6#64 == 202#64) = false by decide, show (7#64 == 202#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte, hi8, tryKRes_err]
  rfl

end LeanQbe.T.Examples.LeanKernelPrep.Spec
