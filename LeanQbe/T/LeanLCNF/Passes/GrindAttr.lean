/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Passes.PassKit

/-!
# Shared `LeanLCNF.Passes` `[scoped grind]` Pack (`Passes.GrindAttr`)

Pure `[scoped grind =]` / `[scoped grind →]` rules (zero `meta import`) shared across `LeanLCNF`
compiler-pass proofs (`ElimDead`, `SimpValue`, `Cse`, `ReduceJpArity`, `ResetReuse/*`):
1. `PValEnv` / `PJEnv` / `PassM` evaluation & lookup equations (`PValEnv.set_{self,ne}`,
   `pValEnv_set_self_eq`, `pValEnv_set_overwrite`, `PValEnv.bindAll_of_not_mem`,
   `evalArgs_{getElem?,length}`, `passM_{pure,bind}_run`, `freshId_run`).
2. `List.find?` forward membership/predicate rules (`find_eq_some_{mem,pred}`).
3. Dominator-table invalidation helpers (`kill{Consts,Tags,Ctors}`, `kill{Consts,Tags,Ctors}Params`)
   and their `[scoped grind →]` membership projections.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. `PValEnv`, `PJEnv`, `PassM`, and `evalArgs` `[scoped grind =]` Rules -/

theorem pValEnv_set_self_eq {ρ : PValEnv} {x : Nat} {v : PVal} (h : ρ x = some v) :
    ρ.set x v = ρ := by
  funext y
  by_cases hyx : y = x
  · subst hyx; simp [PValEnv.set, h]
  · simp [PValEnv.set, hyx]

@[simp] theorem pValEnv_set_overwrite (ρ : PValEnv) (x : Nat) (v₁ v₂ : PVal) :
    (ρ.set x v₁).set x v₂ = ρ.set x v₂ := by
  funext y; by_cases hy : y = x <;> simp [PValEnv.set, hy]

theorem evalArgs_getElem? {ρ : PValEnv} :
    ∀ {args : List LcArg} {objs : List PVal} {i : Nat} {a : LcArg},
      ρ.evalArgs args = some objs → args[i]? = some a →
      objs[i]? = ρ.evalArg a
  | [], _, _, _, _, hi => by simp at hi
  | a0 :: rest, objs, i, a, hev, hi => by
    dsimp only [PValEnv.evalArgs] at hev
    cases ha0 : ρ.evalArg a0 with
    | none => simp [ha0] at hev
    | some v0 =>
      cases hrest : ρ.evalArgs rest with
      | none => simp [ha0, hrest] at hev
      | some vs =>
        simp only [ha0, hrest, Option.some.injEq] at hev
        subst hev
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
          subst hi; exact ha0.symm
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact evalArgs_getElem? hrest hi

theorem evalArgs_length {ρ : PValEnv} :
    ∀ {args : List LcArg} {objs : List PVal},
      ρ.evalArgs args = some objs → objs.length = args.length
  | [], _, h => by cases h; rfl
  | a :: rest, objs, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases hr : ρ.evalArgs rest <;> simp [ha, hr] at h
    subst h
    simp [evalArgs_length hr]

/-! ## 2. Dominator Table Invalidation (`kill{Consts,Tags,Ctors}*`) & Projections -/

/-- Whether any parameter id in `ps` occurs in `args`. -/
@[expose] def argsUseAnyParam (args : List LcArg) : List LcParam → Bool
  | [] => false
  | p :: ps => argsUseVar p.id args || argsUseAnyParam args ps

theorem argsUseVar_false_of_not_argsUseAnyParam {args : List LcArg} :
    ∀ {ps : List LcParam}, argsUseAnyParam args ps = false →
      ∀ {y : Nat}, argsUseVar y args = true → paramsHasId y ps = false
  | [], _, _, _ => rfl
  | p :: ps, h, y, hy => by
    simp only [argsUseAnyParam, Bool.or_eq_false_iff] at h
    have hne : p.id ≠ y := fun heq => by rw [heq, hy] at h; cases h.1
    simp only [paramsHasId, beq_false_of_ne hne, Bool.false_or]
    exact argsUseVar_false_of_not_argsUseAnyParam h.2 hy

@[expose] def killConsts (x : Nat) (cs : List (Nat × PVal)) : List (Nat × PVal) :=
  cs.filter fun p => p.1 != x

@[expose] def killTags (x : Nat) (ts : List (Nat × Nat)) : List (Nat × Nat) :=
  ts.filter fun p => p.1 != x

@[expose] def killCtors (x : Nat) (ks : List (Nat × List LcArg × Option (List UInt8))) :
    List (Nat × List LcArg × Option (List UInt8)) :=
  ks.filter fun p => p.1 != x && !argsUseVar x p.2.1

@[expose] def killConstsParams (ps : List LcParam) (cs : List (Nat × PVal)) :
    List (Nat × PVal) :=
  cs.filter fun p => !paramsHasId p.1 ps

@[expose] def killTagsParams (ps : List LcParam) (ts : List (Nat × Nat)) :
    List (Nat × Nat) :=
  ts.filter fun p => !paramsHasId p.1 ps

@[expose] def killCtorsParams (ps : List LcParam)
    (ks : List (Nat × List LcArg × Option (List UInt8))) :
    List (Nat × List LcArg × Option (List UInt8)) :=
  ks.filter fun p => !paramsHasId p.1 ps && !argsUseAnyParam p.2.1 ps

theorem mem_killConsts_left {x y : Nat} {pv : PVal} {cs : List (Nat × PVal)}
    (h : (y, pv) ∈ killConsts x cs) : (y, pv) ∈ cs :=
  (List.mem_filter.mp h).1

theorem mem_killConsts_ne {x y : Nat} {pv : PVal} {cs : List (Nat × PVal)}
    (h : (y, pv) ∈ killConsts x cs) : y ≠ x :=
  bne_iff_ne.mp (List.mem_filter.mp h).2

theorem mem_killTags_left {x y t : Nat} {ts : List (Nat × Nat)}
    (h : (y, t) ∈ killTags x ts) : (y, t) ∈ ts :=
  (List.mem_filter.mp h).1

theorem mem_killTags_ne {x y t : Nat} {ts : List (Nat × Nat)}
    (h : (y, t) ∈ killTags x ts) : y ≠ x :=
  bne_iff_ne.mp (List.mem_filter.mp h).2

theorem mem_killCtors_left {x y : Nat} {args : List LcArg} {oscal : Option (List UInt8)}
    {ks : List (Nat × List LcArg × Option (List UInt8))}
    (h : (y, args, oscal) ∈ killCtors x ks) : (y, args, oscal) ∈ ks :=
  (List.mem_filter.mp h).1

theorem mem_killCtors_ne {x y : Nat} {args : List LcArg} {oscal : Option (List UInt8)}
    {ks : List (Nat × List LcArg × Option (List UInt8))}
    (h : (y, args, oscal) ∈ killCtors x ks) : y ≠ x :=
  bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1

theorem mem_killCtors_not_uses {x y : Nat} {args : List LcArg} {oscal : Option (List UInt8)}
    {ks : List (Nat × List LcArg × Option (List UInt8))}
    (h : (y, args, oscal) ∈ killCtors x ks) : argsUseVar x args = false :=
  Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2

theorem mem_killConstsParams_left {ps : List LcParam} {y : Nat} {pv : PVal}
    {cs : List (Nat × PVal)} (h : (y, pv) ∈ killConstsParams ps cs) : (y, pv) ∈ cs :=
  (List.mem_filter.mp h).1

theorem mem_killConstsParams_not_mem {ps : List LcParam} {y : Nat} {pv : PVal}
    {cs : List (Nat × PVal)} (h : (y, pv) ∈ killConstsParams ps cs) :
    paramsHasId y ps = false :=
  Bool.not_eq_true' _ |>.mp (List.mem_filter.mp h).2

theorem mem_killTagsParams_left {ps : List LcParam} {y t : Nat}
    {ts : List (Nat × Nat)} (h : (y, t) ∈ killTagsParams ps ts) : (y, t) ∈ ts :=
  (List.mem_filter.mp h).1

theorem mem_killTagsParams_not_mem {ps : List LcParam} {y t : Nat}
    {ts : List (Nat × Nat)} (h : (y, t) ∈ killTagsParams ps ts) :
    paramsHasId y ps = false :=
  Bool.not_eq_true' _ |>.mp (List.mem_filter.mp h).2

theorem mem_killCtorsParams_left {ps : List LcParam} {y : Nat} {args : List LcArg}
    {oscal : Option (List UInt8)} {ks : List (Nat × List LcArg × Option (List UInt8))}
    (h : (y, args, oscal) ∈ killCtorsParams ps ks) : (y, args, oscal) ∈ ks :=
  (List.mem_filter.mp h).1

theorem mem_killCtorsParams_not_mem {ps : List LcParam} {y : Nat} {args : List LcArg}
    {oscal : Option (List UInt8)} {ks : List (Nat × List LcArg × Option (List UInt8))}
    (h : (y, args, oscal) ∈ killCtorsParams ps ks) : paramsHasId y ps = false :=
  Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1

theorem mem_killCtorsParams_not_uses {ps : List LcParam} {y : Nat} {args : List LcArg}
    {oscal : Option (List UInt8)} {ks : List (Nat × List LcArg × Option (List UInt8))}
    (h : (y, args, oscal) ∈ killCtorsParams ps ks) : argsUseAnyParam args ps = false :=
  Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2

/-! ## 3. Scoped `grind` Registration (`LeanQbe.T.LeanLCNF.Passes`) -/

attribute [scoped grind =]
  pValEnv_empty_apply pValEnv_set_self pValEnv_set_ne pValEnv_set_self_eq pValEnv_set_overwrite
  pValEnv_evalArg_erased pValEnv_evalArg_var pValEnv_evalArgs_nil pValEnv_evalArgs_cons
  pValEnv_bindAll_nil pValEnv_bindAll_cons_nil pValEnv_bindAll_cons
  PValEnv.bindAll_of_not_mem
  pJEnv_empty_apply pJEnv_set_self pJEnv_set_ne
  passM_pure_run passM_bind_run freshId_run

attribute [scoped grind →]
  evalArgs_getElem? evalArgs_length
  find_eq_some_mem find_eq_some_pred List.mem_of_find?_eq_some List.find?_some
  argsUseVar_false_of_not_argsUseAnyParam
  mem_killConsts_left mem_killConsts_ne
  mem_killTags_left mem_killTags_ne
  mem_killCtors_left mem_killCtors_ne mem_killCtors_not_uses
  mem_killConstsParams_left mem_killConstsParams_not_mem
  mem_killTagsParams_left mem_killTagsParams_not_mem
  mem_killCtorsParams_left mem_killCtorsParams_not_mem mem_killCtorsParams_not_uses

end LeanQbe.T.LeanLCNF.Passes
