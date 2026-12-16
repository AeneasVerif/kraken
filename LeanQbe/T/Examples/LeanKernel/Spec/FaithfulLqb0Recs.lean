/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified System-T-to-`VEnv` Compiler (`Spec/FaithfulLqb0Recs`)

Pure-`Spec` (`0` ISA imports, `0` `import Lean`, `<= std3`, `0` `sorry`) verified compiler from
intrinsically-typed Gödel System T (`STy`, `STerm`, `SDefEnv`) over `Nat`, `Bool`, `Prod`, and
`List` into `VDecl.defn` chains in declarative CIC `VEnv` (extending `envLqb0Base`), together with
wrapper-free non-dependent recursor typing and bounded (`Sort 0 .. Sort 8`) $\iota$-reduction
lemmas for `Bool`, `Nat`, `Prod`, `List`, and `Res.isOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs

public section

/-! ## 1. Telescope Peeling & Wrapper-Free Recursor Reduction Lemmas -/

private def teleInst (a : VExpr) : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, B :: rest => B.inst a k :: teleInst a (k + 1) rest

private theorem teleInst_length (a : VExpr) : ∀ (k : Nat) (ts : List VExpr),
    (teleInst a k ts).length = ts.length
  | _, [] => rfl
  | k, _ :: rest => by simp [teleInst, teleInst_length a (k + 1) rest]

private theorem lams_inst (a : VExpr) : ∀ (k : Nat) (ts : List VExpr) (body : VExpr),
    (VExpr.lams ts body).inst a k =
      VExpr.lams (teleInst a k ts) (body.inst a (k + ts.length))
  | k, [], body => by simp [VExpr.lams, teleInst]
  | k, B :: rest, body => by
    simp only [VExpr.lams, List.foldr_cons, VExpr.inst, teleInst, List.length_cons]
    have ih := lams_inst a (k + 1) rest body
    simp only [VExpr.lams] at ih
    rw [ih, show k + 1 + rest.length = k + (rest.length + 1) by omega]

private theorem foralls_inst (a : VExpr) : ∀ (k : Nat) (ts : List VExpr) (body : VExpr),
    (VExpr.foralls ts body).inst a k =
      VExpr.foralls (teleInst a k ts) (body.inst a (k + ts.length))
  | k, [], body => by simp [VExpr.foralls, teleInst]
  | k, B :: rest, body => by
    simp only [VExpr.foralls, List.foldr_cons, VExpr.inst, teleInst, List.length_cons]
    have ih := foralls_inst a (k + 1) rest body
    simp only [VExpr.foralls] at ih
    rw [ih, show k + 1 + rest.length = k + (rest.length + 1) by omega]

private theorem teleInst_append (a : VExpr) : ∀ (k : Nat) (xs ys : List VExpr),
    teleInst a k (xs ++ ys) = teleInst a k xs ++ teleInst a (k + xs.length) ys
  | k, [], ys => by simp [teleInst]
  | k, x :: xs, ys => by
    simp only [List.cons_append, teleInst, List.length_cons, teleInst_append a (k + 1) xs ys,
      show k + 1 + xs.length = k + (xs.length + 1) by omega]

private theorem ctxSubstB_tele {bud : VBudget} {env : VEnv} {a A : VExpr}
    (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] a A) :
    ∀ (ts : List VExpr),
      CtxSubstB (fun k => k ≤ 8) bud env 0 (fun _ => 0) a A ts.length
        (ts.reverse ++ [A]) (teleInst a 0 ts).reverse := by
  suffices ∀ (ts pre : List VExpr),
      CtxSubstB (fun k => k ≤ 8) bud env 0 (fun _ => 0) a A pre.length
        (pre.reverse ++ [A]) (teleInst a 0 pre).reverse →
      CtxSubstB (fun k => k ≤ 8) bud env 0 (fun _ => 0) a A (pre ++ ts).length
        ((pre ++ ts).reverse ++ [A]) (teleInst a 0 (pre ++ ts)).reverse from
    fun ts => this ts [] (.zero ha)
  intro ts
  induction ts with
  | nil => intro pre h; simpa using h
  | cons B rest ih =>
    intro pre h
    have hstep : CtxSubstB (fun k => k ≤ 8) bud env 0 (fun _ => 0) a A (pre ++ [B]).length
        ((pre ++ [B]).reverse ++ [A]) (teleInst a 0 (pre ++ [B])).reverse := by
      simp only [List.length_append, List.length_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append, teleInst_append, teleInst, Nat.zero_add]
      exact .succ h
    simpa [List.append_assoc] using ih (pre ++ [B]) hstep

private inductive TeleSortsB (bud : VBudget) (env : VEnv) : List VExpr → List VExpr → Prop where
  | nil {Γ : List VExpr} : TeleSortsB bud env Γ []
  | cons {Γ : List VExpr} {A : VExpr} {u : VLevel} {rest : List VExpr} :
      u.eval (fun _ => 0) ≤ 8 →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort u) →
      TeleSortsB bud env (A :: Γ) rest →
      TeleSortsB bud env Γ (A :: rest)

private theorem teleSortsB_subst {bud : VBudget} {env : VEnv} (hcl : env.Closed)
    {a A : VExpr} (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] a A) :
    ∀ {pre rest : List VExpr},
      TeleSortsB bud env (pre.reverse ++ [A]) rest →
      TeleSortsB bud env (teleInst a 0 pre).reverse (teleInst a pre.length rest) := by
  intro pre rest hs
  induction rest generalizing pre with
  | nil => exact .nil
  | cons B bs ih =>
    cases hs with
    | cons hu hB hrest =>
      have hB' := IsDefEqB.subst hcl (ctxSubstB_tele ha pre) hB
      have hPre' : (pre ++ [B]).reverse ++ [A] = B :: (pre.reverse ++ [A]) := by simp
      have hSub' : (teleInst a 0 (pre ++ [B])).reverse =
          B.inst a pre.length :: (teleInst a 0 pre).reverse := by
        simp [teleInst_append, teleInst]
      have hRest' := ih (pre := pre ++ [B]) (hPre' ▸ hrest)
      simp only [List.length_append, List.length_singleton, hSub'] at hRest'
      exact .cons hu hB' hRest'

private theorem hasTypeB_lams {bud : VBudget} {env : VEnv} :
    ∀ {pre ts : List VExpr} {body ty : VExpr},
      TeleSortsB bud env pre.reverse ts →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (ts.reverse ++ pre.reverse) body ty →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) pre.reverse
        (VExpr.lams ts body) (VExpr.foralls ts ty) := by
  intro pre ts body ty hs hb
  induction ts generalizing pre with
  | nil => simpa [VExpr.lams, VExpr.foralls] using hb
  | cons A rest ih =>
    cases hs with
    | cons hu hA hrest =>
      have hPre' : (pre ++ [A]).reverse = A :: pre.reverse := by simp
      have hb' : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
          (rest.reverse ++ (pre ++ [A]).reverse) body ty := by
        simpa [List.reverse_cons, List.append_assoc] using hb
      exact .lamDF hu hA (hPre' ▸ ih (pre := pre ++ [A]) (hPre' ▸ hrest) hb')

private inductive TeleArgsB (bud : VBudget) (env : VEnv) : List VExpr → List VExpr → Prop where
  | nil : TeleArgsB bud env [] []
  | cons {A a : VExpr} {rest args : List VExpr} :
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] a A →
      TeleArgsB bud env (teleInst a 0 rest) args →
      TeleArgsB bud env (A :: rest) (a :: args)

private theorem teleArgsB_length {bud : VBudget} {env : VEnv} :
    ∀ {ts args : List VExpr}, TeleArgsB bud env ts args → args.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ hr => by simp [teleArgsB_length hr, teleInst_length]

private theorem peelLams {bud : VBudget} {env : VEnv} (hcl : env.Closed) :
    ∀ {tele args : List VExpr} {lhs rhs ty : VExpr},
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (VExpr.lams tele lhs) (VExpr.lams tele rhs) (VExpr.foralls tele ty) →
      TeleSortsB bud env [] tele →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse lhs ty →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse rhs ty →
      TeleArgsB bud env tele args →
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (lhs.instList args) (rhs.instList args) (ty.instList args)
  | [], [], _, _, _, hEq, _, _, _, .nil => hEq
  | A :: rest, a :: args, lhs, rhs, ty, hEq, .cons hu hA hrest, hL, hR, .cons ha hargs => by
    have hL1 := hasTypeB_lams (pre := [A]) hrest (by simpa [List.reverse_cons] using hL)
    have hR1 := hasTypeB_lams (pre := [A]) hrest (by simpa [List.reverse_cons] using hR)
    have hStep : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        ((VExpr.lams rest lhs).inst a 0) ((VExpr.lams rest rhs).inst a 0)
        ((VExpr.foralls rest ty).inst a 0) :=
      IsDefEqB.app_lam_congr hu hEq hA hL1 hR1 ha
    rw [lams_inst a 0 rest lhs, lams_inst a 0 rest rhs, foralls_inst a 0 rest ty,
      Nat.zero_add] at hStep
    have hrest' := teleSortsB_subst hcl ha (pre := []) hrest
    have hcs := ctxSubstB_tele ha rest
    have hL' := IsDefEqB.subst hcl hcs (by simpa [HasTypeB, List.reverse_cons] using hL)
    have hR' := IsDefEqB.subst hcl hcs (by simpa [HasTypeB, List.reverse_cons] using hR)
    have hlen : args.length = rest.length := by
      simpa [teleInst_length] using teleArgsB_length hargs
    simpa [VExpr.instList, hlen] using peelLams hcl hStep hrest' hL' hR' hargs

/-! ### Wrapper-Free Non-Dependent Recursor Builders -/

@[expose] def vBoolIte (τ eF eT b : VExpr) : VExpr :=
  VExpr.apps (.const vNameBool.mkRec [.succ .zero]) [.lam (.const vNameBool []) τ, eF, eT, b]

@[expose] def vNatRec (τ z s n : VExpr) : VExpr :=
  VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.lam (.const vNameNat []) τ, z, s, n]

@[expose] def vProdRec (A B τ f p : VExpr) : VExpr :=
  VExpr.apps (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
    [A, B, .lam (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]) τ, f, p]

@[expose] def vProdFst (A B p : VExpr) : VExpr :=
  vProdRec A B A (.lam A (.lam B (.bvar 1))) p

@[expose] def vProdSnd (A B p : VExpr) : VExpr :=
  vProdRec A B B (.lam A (.lam B (.bvar 0))) p

@[expose] def vListRec (A τ hNil hCons xs : VExpr) : VExpr :=
  VExpr.apps (.const vNameList.mkRec [.succ .zero])
    [A, .lam (.app (.const vNameList []) A) τ, hNil, hCons, xs]

theorem inst_closed0 {e e0 : VExpr} {k : Nat} (hc : e.ClosedN 0) : e.inst e0 k = e :=
  VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hc)

theorem liftN_closed0 {e : VExpr} {n k : Nat} (hc : e.ClosedN 0) : e.liftN n k = e :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hc)

theorem bvar0_closed {bud : VBudget} {env : VEnv} {Γ : List VExpr} {A : VExpr}
    (hA : A.ClosedN 0) : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (A :: Γ) (.bvar 0) A := by
  have h : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (A :: Γ) (.bvar 0) (A.liftN 1 0) :=
    .bvar .zero
  rwa [liftN_closed0 hA] at h

theorem bvar1_closed {bud : VBudget} {env : VEnv} {Γ : List VExpr} {B A : VExpr}
    (hA : A.ClosedN 0) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (B :: A :: Γ) (.bvar 1) A := by
  have h : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (B :: A :: Γ) (.bvar 1)
      ((A.liftN 1 0).liftN 1 0) := .bvar (.succ .zero)
  rwa [liftN_closed0 hA, liftN_closed0 hA] at h

theorem bvar2_closed {bud : VBudget} {env : VEnv} {Γ : List VExpr} {C B A : VExpr}
    (hA : A.ClosedN 0) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (C :: B :: A :: Γ) (.bvar 2) A := by
  have h : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (C :: B :: A :: Γ) (.bvar 2)
      (((A.liftN 1 0).liftN 1 0).liftN 1 0) := .bvar (.succ (.succ .zero))
  rwa [liftN_closed0 hA, liftN_closed0 hA, liftN_closed0 hA] at h

theorem hSort1B {bud : VBudget} {env : VEnv} {Γ : List VExpr} :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.sort (.succ .zero))
      (.sort (.succ (.succ .zero))) :=
  .sortDF trivial trivial (fun _ => rfl) (by decide)

theorem hasTypeB_weaken_closed {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    {B e T : VExpr} (hcl : env.Closed)
    (h : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ e T)
    (he : e.ClosedN 0) (hT : T.ClosedN 0) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (B :: Γ) e T := by
  have hw := IsDefEqB.weaken (B := B) hcl h
  rw [VExpr.liftN_closed he, VExpr.liftN_closed hT] at hw; exact hw

theorem hArrowTyB {bud : VBudget} {env : VEnv} {Γ : List VExpr} {A B : VExpr}
    (hcl : env.Closed) (hBCl : B.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.forallE A B) (.sort (.succ .zero)) :=
  .defeq (by decide)
    (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero) ⟨trivial, trivial⟩
      trivial (fun _ => rfl) (by decide))
    (.forallEDF (by decide) (by decide) hA (hasTypeB_weaken_closed hcl hB hBCl trivial))

theorem hMotSort2B {bud : VBudget} {env : VEnv} {Γ : List VExpr} {A : VExpr}
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.forallE A (.sort (.succ .zero))) (.sort (.succ (.succ .zero))) :=
  .defeq (by decide)
    (.sortDF (l1 := .imax (.succ .zero) (.succ (.succ .zero))) (l2 := .succ (.succ .zero))
      ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by decide))
    (.forallEDF (by decide) (by decide) hA hSort1B)

theorem hConstMotBeta {bud : VBudget} {env : VEnv} {Γ : List VExpr} {A τ a : VExpr}
    (hcl : env.Closed) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero)))
    (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ a A) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.app (.lam A τ) a) τ (.sort (.succ .zero)) := by
  have hb := IsDefEqB.beta (u := .succ .zero) (by decide) hA
    (hasTypeB_weaken_closed hcl hτ hτCl trivial) ha
  rw [VExpr.inst_closed hτCl, VExpr.inst_closed (e := .sort (.succ .zero)) trivial] at hb
  exact hb

theorem hBoolTyB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameBool []) (.sort (.succ .zero)) :=
  .constDF hS.hasBool.bool_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
    hS.hasBool.ok_bool

theorem hBoolFalseB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameBoolFalse [])
      (.const vNameBool []) :=
  .constDF hS.hasBool.false_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
    hS.hasBool.ok_false

theorem hBoolTrueB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameBoolTrue [])
      (.const vNameBool []) :=
  .constDF hS.hasBool.true_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
    hS.hasBool.ok_true

theorem hNatTyB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameNat []) (.sort (.succ .zero)) :=
  .constDF hS.nat_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_nat

theorem hNatZeroB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ vNatZero (.const vNameNat []) :=
  .constDF hS.zero_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_zero

theorem hNatSuccB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
  .constDF hS.succ_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_succ

theorem hTrNatLitB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    ∀ n : Nat, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (trNatLit n) (.const vNameNat [])
  | 0 => hNatZeroB hS
  | k + 1 => .appDF (hNatSuccB hS) (hTrNatLitB hS k)

theorem hProdTyB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A B : VExpr}
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]) (.sort (.succ .zero)) := by
  have hP : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameProd [.zero, .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.sort (.succ .zero)) (.sort (.succ (.max .zero .zero))))) :=
    .constDF hS.prod_const rfl rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
      (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil)) (by simpa [VLevel.eval] using hS.ok_prod00)
  exact .defeq (by decide)
    (.sortDF (l1 := .succ (.max .zero .zero)) (l2 := .succ .zero) ⟨trivial, trivial⟩ trivial
      (fun _ => rfl) (by decide))
    (.appDF (.appDF hP hA) hB)

theorem hProdMkB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A B a b : VExpr}
    (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero)))
    (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ a A)
    (hb : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ b B) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (VExpr.apps (.const vNameProdMk [.zero, .zero]) [A, B, a, b])
      (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]) := by
  have hMk : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameProdMk [.zero, .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.sort (.succ .zero))
          (.forallE (.bvar 1)
            (.forallE (.bvar 1)
              (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2]))))) :=
    .constDF hS.prodMk_const rfl rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
      (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil))
      (by simpa [VLevel.eval] using hS.ok_prodMk00)
  have h1 := IsDefEqB.appDF hMk hA; simp [VExpr.inst, VExpr.apps, liftN_closed0 hACl] at h1
  have h2 := IsDefEqB.appDF h1 hB
  simp [VExpr.inst, inst_closed0 hACl, liftN_closed0 hBCl] at h2
  have h3 := IsDefEqB.appDF h2 ha
  simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hBCl] at h3
  have h4 := IsDefEqB.appDF h3 hb
  simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hBCl] at h4; exact h4

theorem hListTyB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A : VExpr}
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.app (.const vNameList []) A) (.sort (.succ .zero)) :=
  .appDF (.constDF hS.list_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
    hS.ok_list) hA

theorem hListNilB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A : VExpr}
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.app (.const vNameListNil []) A) (.app (.const vNameList []) A) := by
  have h := IsDefEqB.appDF (.constDF hS.nil_const rfl rfl (fun _ h => by cases h)
    (fun _ h => by cases h) .nil hS.ok_nil) hA
  simp [VExpr.instL, VExpr.inst, VExpr.liftN_zero] at h; exact h

theorem hListConsB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A hd tl : VExpr} (hACl : A.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hHd : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ hd A)
    (hTl : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ tl (.app (.const vNameList []) A)) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (VExpr.apps (.const vNameListCons []) [A, hd, tl]) (.app (.const vNameList []) A) := by
  have hC := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
    (v := fun _ => 0) (Γ := Γ) hS.cons_const rfl rfl
    (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_cons
  simp only [VExpr.instL, List.map_nil] at hC
  have h1 := IsDefEqB.appDF hC hA; simp [VExpr.inst, liftN_closed0 hACl] at h1
  have h2 := IsDefEqB.appDF h1 hHd; simp [VExpr.inst, inst_closed0 hACl] at h2
  have h3 := IsDefEqB.appDF h2 hTl; simp [VExpr.inst, inst_closed0 hACl] at h3; exact h3

theorem vBoolRecType_instL1 :
    vBoolRecType.instL [.succ .zero] =
      VExpr.foralls
        [ .forallE (.const vNameBool []) (.sort (.succ .zero))
        , .app (.bvar 0) (.const vNameBoolFalse [])
        , .app (.bvar 1) (.const vNameBoolTrue []) ]
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))) := rfl

theorem vNatRecType_instL1 :
    vNatRecType.instL [.succ .zero] =
      VExpr.foralls
        [ .forallE (.const vNameNat []) (.sort (.succ .zero))
        , .app (.bvar 0) vNatZero
        , .forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app vNatSucc (.bvar 1)))) ]
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) := by
  have hRf1 : vNatDecl.recFieldsOf vNatDecl.types[0].ctors[1] = [(0, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]
  have hM1 : vNatDecl.minorBase 0 vNatDecl.types[0].ctors[1] =
      .forallE (.const vNameNat [])
        (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 2) (.app vNatSucc (.bvar 1)))) := by
    unfold VInductDecl.minorBase; rw [hRf1]; rfl
  have hMin : vNatDecl.minorTele =
      [vNatDecl.minorBase 0 vNatDecl.types[0].ctors[0],
       (vNatDecl.minorBase 0 vNatDecl.types[0].ctors[1]).liftN 1 0] := rfl
  unfold vNatRecType VInductDecl.recTypeExpr; rw [hMin, hM1]; rfl

theorem vProdRecType_instL100 :
    vProdRecType.instL [.succ .zero, .zero, .zero] =
      VExpr.foralls
        [ .sort (.succ .zero), .sort (.succ .zero)
        , .forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 1, .bvar 0])
            (.sort (.succ .zero))
        , .forallE (.bvar 2) (.forallE (.bvar 2) (.app (.bvar 2)
            (VExpr.apps (.const vNameProdMk [.zero, .zero])
              [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))) ]
        (.forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2])
          (.app (.bvar 2) (.bvar 0))) := rfl

theorem vListRecType_instL1 :
    vListRecType.instL [.succ .zero] =
      VExpr.foralls
        [ .sort (.succ .zero)
        , .forallE (.app (.const vNameList []) (.bvar 0)) (.sort (.succ .zero))
        , .app (.bvar 0) (.app (.const vNameListNil []) (.bvar 1))
        , .forallE (.bvar 2) (.forallE (.app (.const vNameList []) (.bvar 3))
            (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4)
              (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 2, .bvar 1])))) ]
        (.forallE (.app (.const vNameList []) (.bvar 3)) (.app (.bvar 3) (.bvar 0))) := by
  have hRf1 : vListDecl.recFieldsOf vListDecl.types[0].ctors[1] = [(1, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vListDecl]
  have hM1 : vListDecl.minorBase 0 vListDecl.types[0].ctors[1] =
      .forallE (.bvar 1) (.forallE (.app (.const vNameList []) (.bvar 2))
        (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3)
          (VExpr.apps (.const vNameListCons []) [.bvar 4, .bvar 2, .bvar 1])))) := by
    unfold VInductDecl.minorBase; rw [hRf1]; rfl
  have hMin : vListDecl.minorTele =
      [vListDecl.minorBase 0 vListDecl.types[0].ctors[0],
       (vListDecl.minorBase 0 vListDecl.types[0].ctors[1]).liftN 1 0] := rfl
  unfold vListRecType VInductDecl.recTypeExpr; rw [hMin, hM1]; rfl

theorem vResRecType_instL1 :
    vResRecType.instL [.succ .zero] =
      VExpr.foralls
        [ .sort (.succ .zero)
        , .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero))
        , .forallE (.bvar 1) (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))
        , .app (.bvar 1) (.app (.const vNameResStuck []) (.bvar 2))
        , .app (.bvar 2) (.app (.const vNameResOutOfFuel []) (.bvar 3)) ]
        (.forallE (.app (.const vNameRes []) (.bvar 4)) (.app (.bvar 4) (.bvar 0))) := rfl

private theorem vNatIota_instL1 :
    let tele0 : List VExpr :=
      [ .forallE (.const vNameNat []) (.sort (.succ .zero)), .app (.bvar 0) vNatZero
      , .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app vNatSucc (.bvar 1)))) ]
    vNatIotaZero.lhs.instL [.succ .zero] =
      VExpr.lams tele0
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 2, .bvar 1, .bvar 0, vNatZero]) ∧
    vNatIotaZero.rhs.instL [.succ .zero] = VExpr.lams tele0 (.bvar 1) ∧
    vNatIotaZero.type.instL [.succ .zero] = VExpr.foralls tele0 (.app (.bvar 2) vNatZero) ∧
    let tele1 := tele0 ++ [.const vNameNat []]
    vNatIotaSucc.lhs.instL [.succ .zero] =
      VExpr.lams tele1 (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
        [.bvar 3, .bvar 2, .bvar 1, .app vNatSucc (.bvar 0)]) ∧
    vNatIotaSucc.rhs.instL [.succ .zero] =
      VExpr.lams tele1 (VExpr.apps (.bvar 1)
        [.bvar 0, VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0]]) ∧
    vNatIotaSucc.type.instL [.succ .zero] =
      VExpr.foralls tele1 (.app (.bvar 3) (.app vNatSucc (.bvar 0))) := by
  have hRf1 : vNatDecl.recFieldsOf vNatDecl.types[0].ctors[1] = [(0, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]
  have hM1 : vNatDecl.minorBase 0 vNatDecl.types[0].ctors[1] =
      .forallE (.const vNameNat []) (.forallE (.app (.bvar 1) (.bvar 0))
        (.app (.bvar 2) (.app vNatSucc (.bvar 1)))) := by
    unfold VInductDecl.minorBase; rw [hRf1]; rfl
  have hMin : vNatDecl.minorTele =
      [vNatDecl.minorBase 0 vNatDecl.types[0].ctors[0],
       (vNatDecl.minorBase 0 vNatDecl.types[0].ctors[1]).liftN 1 0] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold vNatIotaZero VInductDecl.mkIotaDefEq; rw [hMin, hM1]; rfl
  · unfold vNatIotaZero VInductDecl.mkIotaDefEq; rw [hMin, hM1]; rfl
  · unfold vNatIotaZero VInductDecl.mkIotaDefEq; rw [hMin, hM1]; rfl
  · unfold vNatIotaSucc VInductDecl.mkIotaDefEq; rw [hMin, hM1, hRf1]; rfl
  · unfold vNatIotaSucc VInductDecl.mkIotaDefEq; rw [hMin, hM1, hRf1]; rfl
  · unfold vNatIotaSucc VInductDecl.mkIotaDefEq; rw [hMin, hM1, hRf1]; rfl

private theorem vListIota_instL1 :
    let tele0 : List VExpr :=
      [ .sort (.succ .zero), .forallE (.app (.const vNameList []) (.bvar 0)) (.sort (.succ .zero))
      , .app (.bvar 0) (.app (.const vNameListNil []) (.bvar 1))
      , .forallE (.bvar 2) (.forallE (.app (.const vNameList []) (.bvar 3))
          (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4)
            (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 2, .bvar 1])))) ]
    vListIotaNil.lhs.instL [.succ .zero] =
      VExpr.lams tele0 (VExpr.apps (.const vNameList.mkRec [.succ .zero])
        [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .app (.const vNameListNil []) (.bvar 3)]) ∧
    vListIotaNil.rhs.instL [.succ .zero] = VExpr.lams tele0 (.bvar 1) ∧
    vListIotaNil.type.instL [.succ .zero] =
      VExpr.foralls tele0 (.app (.bvar 2) (.app (.const vNameListNil []) (.bvar 3))) ∧
    let tele1 := tele0 ++ [.bvar 3, .app (.const vNameList []) (.bvar 4)]
    vListIotaCons.lhs.instL [.succ .zero] =
      VExpr.lams tele1 (VExpr.apps (.const vNameList.mkRec [.succ .zero])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
         VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 1, .bvar 0]]) ∧
    vListIotaCons.rhs.instL [.succ .zero] =
      VExpr.lams tele1 (VExpr.apps (.bvar 2)
        [.bvar 1, .bvar 0, VExpr.apps (.const vNameList.mkRec [.succ .zero])
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0]]) ∧
    vListIotaCons.type.instL [.succ .zero] =
      VExpr.foralls tele1
        (.app (.bvar 4) (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 1, .bvar 0])) := by
  have hRf1 : vListDecl.recFieldsOf vListDecl.types[0].ctors[1] = [(1, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vListDecl]
  have hM1 : vListDecl.minorBase 0 vListDecl.types[0].ctors[1] =
      .forallE (.bvar 1) (.forallE (.app (.const vNameList []) (.bvar 2))
        (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3)
          (VExpr.apps (.const vNameListCons []) [.bvar 4, .bvar 2, .bvar 1])))) := by
    unfold VInductDecl.minorBase; rw [hRf1]; rfl
  have hMin : vListDecl.minorTele =
      [vListDecl.minorBase 0 vListDecl.types[0].ctors[0],
       (vListDecl.minorBase 0 vListDecl.types[0].ctors[1]).liftN 1 0] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold vListIotaNil VInductDecl.mkIotaDefEq; rw [hMin, hM1]; rfl
  · unfold vListIotaNil VInductDecl.mkIotaDefEq; rw [hMin, hM1]; rfl
  · unfold vListIotaNil VInductDecl.mkIotaDefEq; rw [hMin, hM1]; rfl
  · unfold vListIotaCons VInductDecl.mkIotaDefEq; rw [hMin, hM1, hRf1]; rfl
  · unfold vListIotaCons VInductDecl.mkIotaDefEq; rw [hMin, hM1, hRf1]; rfl
  · unfold vListIotaCons VInductDecl.mkIotaDefEq; rw [hMin, hM1, hRf1]; rfl

/-! #### 1.1 `Bool` (`vBoolIte_hasTypeB`, `vBoolIte_red`) -/

theorem vBoolIte_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {τ eF eT b : VExpr} (hτCl : τ.ClosedN 0)
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero)))
    (heF : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ eF τ)
    (heT : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ eT τ)
    (hb : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ b (.const vNameBool [])) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (vBoolIte τ eF eT b) τ := by
  let mot := VExpr.lam (.const vNameBool []) τ
  have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ mot
      (.forallE (.const vNameBool []) (.sort (.succ .zero))) :=
    .lamDF (by decide) (hBoolTyB hS) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameBool.mkRec [.succ .zero]) (vBoolRecType.instL [.succ .zero]) :=
    .constDF hS.hasBool.rec_const rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.hasBool.ok_rec1)
  rw [vBoolRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
  have h1 := IsDefEqB.appDF hRec hMot; simp [VExpr.inst, liftN_closed0 hMotCl] at h1
  have h2 := IsDefEqB.appDF h1
    (.defeq (by decide) (.symm (hConstMotBeta hS.closed hτCl (hBoolTyB hS) hτ (hBoolFalseB hS)))
      heF)
  simp [VExpr.inst, inst_closed0 hMotCl] at h2
  have h3 := IsDefEqB.appDF h2
    (.defeq (by decide) (.symm (hConstMotBeta hS.closed hτCl (hBoolTyB hS) hτ (hBoolTrueB hS)))
      heT)
  simp [VExpr.inst, inst_closed0 hMotCl] at h3
  have h4 := IsDefEqB.appDF h3 hb; simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h4
  exact .defeq (by decide) (hConstMotBeta hS.closed hτCl (hBoolTyB hS) hτ hb) h4

theorem vBoolIte_red {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env)
    {τ eF eT : VExpr} (hτCl : τ.ClosedN 0)
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] τ (.sort (.succ .zero)))
    (heF : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] eF τ)
    (heT : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] eT τ) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vBoolIte τ eF eT (.const vNameBoolFalse [])) eF τ ∧
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vBoolIte τ eF eT (.const vNameBoolTrue [])) eT τ := by
  have heFCl : eF.ClosedN 0 := (IsDefEqB.closedN hS.closed heF).1
  let mot := VExpr.lam (.const vNameBool []) τ
  have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
      (.forallE (.const vNameBool []) (.sort (.succ .zero))) :=
    .lamDF (by decide) (hBoolTyB hS) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hBF := hConstMotBeta hS.closed hτCl (hBoolTyB hS) hτ (hBoolFalseB hS)
  have hBT := hConstMotBeta hS.closed hτCl (hBoolTyB hS) hτ (hBoolTrueB hS)
  let tele : List VExpr :=
    [ .forallE (.const vNameBool []) (.sort (.succ .zero))
    , .app (.bvar 0) (.const vNameBoolFalse []), .app (.bvar 1) (.const vNameBoolTrue []) ]
  have hTS : TeleSortsB bud env [] tele :=
    .cons (by decide) (hMotSort2B (hBoolTyB hS))
      (.cons (by decide) (.appDF (.bvar (A := .forallE (.const vNameBool []) (.sort (.succ .zero)))
          .zero) (hBoolFalseB hS))
        (.cons (by decide)
          (.appDF (.bvar (A := .forallE (.const vNameBool []) (.sort (.succ .zero)))
            (.succ .zero)) (hBoolTrueB hS)) .nil))
  have hTA : TeleArgsB bud env tele [mot, eF, eT] := by
    refine .cons hMot ?_; simp [teleInst, VExpr.inst, liftN_closed0 hMotCl]
    refine .cons (.defeq (by decide) (.symm hBF) heF) ?_; simp [teleInst, VExpr.inst,
      inst_closed0 hMotCl]
    exact .cons (.defeq (by decide) (.symm hBT) heT) .nil
  have hRec3App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse
      (VExpr.apps (.const vNameBool.mkRec [.succ .zero]) [.bvar 2, .bvar 1, .bvar 0])
      (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))) := by
    have hR : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse
        (.const vNameBool.mkRec [.succ .zero]) (vBoolRecType.instL [.succ .zero]) :=
      .constDF hS.hasBool.rec_const rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.hasBool.ok_rec1)
    rw [vBoolRecType_instL1] at hR; dsimp only [VExpr.foralls, List.foldr] at hR
    have h1 := IsDefEqB.appDF hR
      (.bvar (A := .forallE (.const vNameBool []) (.sort (.succ .zero))) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1
      (.bvar (A := .app (.bvar 2) (.const vNameBoolFalse [])) (.succ .zero))
    simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2 (.bvar (A := .app (.bvar 2) (.const vNameBoolTrue [])) .zero)
    simp [VExpr.inst] at h3; exact h3
  refine ⟨?_, ?_⟩
  · have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vBoolIotaFalse.lhs.instL [.succ .zero]) (vBoolIotaFalse.rhs.instL [.succ .zero])
        (vBoolIotaFalse.type.instL [.succ .zero]) :=
      .extra hS.hasBool.iota_false rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hS.hasBool.ok_iota_false1)
    have hP := peelLams hS.closed hEx hTS (.appDF hRec3App (hBoolFalseB hS))
      (.bvar (A := .app (.bvar 2) (.const vNameBoolFalse [])) (.succ .zero)) hTA
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      liftN_closed0 hMotCl, inst_closed0 hMotCl, liftN_closed0 heFCl, inst_closed0 heFCl] at hP
    exact .defeq (by decide) hBF hP
  · have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vBoolIotaTrue.lhs.instL [.succ .zero]) (vBoolIotaTrue.rhs.instL [.succ .zero])
        (vBoolIotaTrue.type.instL [.succ .zero]) :=
      .extra hS.hasBool.iota_true rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hS.hasBool.ok_iota_true1)
    have hP := peelLams hS.closed hEx hTS (.appDF hRec3App (hBoolTrueB hS))
      (.bvar (A := .app (.bvar 2) (.const vNameBoolTrue [])) .zero) hTA
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      liftN_closed0 hMotCl, inst_closed0 hMotCl, liftN_closed0 heFCl, inst_closed0 heFCl] at hP
    exact .defeq (by decide) hBT hP

/-! #### 1.2 `Nat` (Wrapper-Free `vNatRec_hasTypeB`, `vNatRec_red`) -/

theorem hNatStepConv {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {τ : VExpr} (hτCl : τ.ClosedN 0)
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero))) :
    let mot := VExpr.lam (.const vNameNat []) τ
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.forallE (.const vNameNat []) (.forallE τ τ))
      (.forallE (.const vNameNat [])
        (.forallE (.app mot (.bvar 0)) (.app mot (.app vNatSucc (.bvar 1)))))
      (.sort (.succ .zero)) := by
  intro mot
  have hτ1 := hasTypeB_weaken_closed hS.closed hτ hτCl trivial (B := .const vNameNat [])
  have hτ2 := hasTypeB_weaken_closed hS.closed hτ1 hτCl trivial (B := τ)
  have hB1 := hConstMotBeta hS.closed hτCl (hNatTyB hS) hτ1 (.bvar (A := .const vNameNat []) .zero)
  have hB2 := hConstMotBeta hS.closed hτCl (hNatTyB hS) hτ2
    (.appDF (hNatSuccB hS) (.bvar (A := .const vNameNat []) (.succ .zero)))
  exact .defeq (by decide)
    (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
      (l2 := .succ .zero) ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ => rfl) (by decide))
    (.forallEDF (by decide) (by decide) (hNatTyB hS)
      (.forallEDF (by decide) (by decide) (.symm hB1) (.symm hB2)))

theorem vNatRec_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {τ z s n : VExpr} (hτCl : τ.ClosedN 0)
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero)))
    (hz : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ z τ)
    (hs : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ s
      (.forallE (.const vNameNat []) (.forallE τ τ)))
    (hn : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ n (.const vNameNat [])) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (vNatRec τ z s n) τ := by
  let mot := VExpr.lam (.const vNameNat []) τ
  have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ mot
      (.forallE (.const vNameNat []) (.sort (.succ .zero))) :=
    .lamDF (by decide) (hNatTyB hS) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameNat.mkRec [.succ .zero]) (vNatRecType.instL [.succ .zero]) :=
    .constDF hS.natRec_const rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_natRec1)
  rw [vNatRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
  have h1 := IsDefEqB.appDF hRec hMot; simp [VExpr.inst, liftN_closed0 hMotCl] at h1
  have h2 := IsDefEqB.appDF h1
    (.defeq (by decide) (.symm (hConstMotBeta hS.closed hτCl (hNatTyB hS) hτ (hNatZeroB hS))) hz)
  simp [VExpr.inst, inst_closed0 hMotCl] at h2
  have h3 := IsDefEqB.appDF h2 (.defeq (by decide) (hNatStepConv hS hτCl hτ) hs)
  simp [VExpr.inst, inst_closed0 hMotCl] at h3
  have h4 := IsDefEqB.appDF h3 hn; simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h4
  exact .defeq (by decide) (hConstMotBeta hS.closed hτCl (hNatTyB hS) hτ hn) h4

theorem vNatRec_red {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env)
    {τ z s : VExpr} (hτCl : τ.ClosedN 0)
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] τ (.sort (.succ .zero)))
    (hz : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] z τ)
    (hs : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] s
      (.forallE (.const vNameNat []) (.forallE τ τ))) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] (vNatRec τ z s vNatZero) z τ ∧
    ∀ k, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] k (.const vNameNat []) →
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vNatRec τ z s (.app vNatSucc k)) (.app (.app s k) (vNatRec τ z s k)) τ := by
  have hzCl : z.ClosedN 0 := (IsDefEqB.closedN hS.closed hz).1
  have hsCl : s.ClosedN 0 := (IsDefEqB.closedN hS.closed hs).1
  let mot := VExpr.lam (.const vNameNat []) τ
  have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
      (.forallE (.const vNameNat []) (.sort (.succ .zero))) :=
    .lamDF (by decide) (hNatTyB hS) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hBZ := hConstMotBeta hS.closed hτCl (hNatTyB hS) hτ (hNatZeroB hS)
  have hs' := IsDefEqB.defeq (by decide) (hNatStepConv hS hτCl hτ) hs
  let tele0 : List VExpr :=
    [ .forallE (.const vNameNat []) (.sort (.succ .zero)), .app (.bvar 0) vNatZero
    , .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app vNatSucc (.bvar 1)))) ]
  have hStepSort : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      [.app (.bvar 0) vNatZero, .forallE (.const vNameNat []) (.sort (.succ .zero))]
      (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app vNatSucc (.bvar 1))))) (.sort (.succ .zero)) := by
    have hD1 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
        [.const vNameNat [], .app (.bvar 0) vNatZero,
         .forallE (.const vNameNat []) (.sort (.succ .zero))]
        (.app (.bvar 2) (.bvar 0)) (.sort (.succ .zero)) :=
      .appDF (bvar2_closed (A := .forallE (.const vNameNat []) (.sort (.succ .zero)))
        ⟨trivial, trivial⟩) (bvar0_closed trivial)
    have hD2 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], .app (.bvar 0) vNatZero,
         .forallE (.const vNameNat []) (.sort (.succ .zero))]
        (.app (.bvar 3) (.app vNatSucc (.bvar 1))) (.sort (.succ .zero)) :=
      .appDF (.bvar (A := .forallE (.const vNameNat []) (.sort (.succ .zero)))
        (.succ (.succ (.succ .zero)))) (.appDF (hNatSuccB hS) (bvar1_closed trivial))
    exact .defeq (by decide)
      (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
        (l2 := .succ .zero) ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ => rfl) (by decide))
      (.forallEDF (by decide) (by decide) (hNatTyB hS) (.forallEDF (by decide) (by decide) hD1 hD2))
  have hTS0 : TeleSortsB bud env [] tele0 :=
    .cons (by decide) (hMotSort2B (hNatTyB hS))
      (.cons (by decide) (.appDF (.bvar (A := .forallE (.const vNameNat []) (.sort (.succ .zero)))
          .zero) (hNatZeroB hS)) (.cons (by decide) hStepSort .nil))
  have hTA0 : TeleArgsB bud env tele0 [mot, z, s] := by
    refine .cons hMot ?_; simp [teleInst, VExpr.inst, vNatZero, vNatSucc, liftN_closed0 hMotCl]
    refine .cons (.defeq (by decide) (.symm hBZ) hz) ?_
    simp [teleInst, VExpr.inst, inst_closed0 hMotCl]; exact .cons hs' .nil
  have hRec3App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse
      (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 2, .bvar 1, .bvar 0])
      (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) := by
    have hR : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse
        (.const vNameNat.mkRec [.succ .zero]) (vNatRecType.instL [.succ .zero]) :=
      .constDF hS.natRec_const rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_natRec1)
    rw [vNatRecType_instL1] at hR; dsimp only [VExpr.foralls, List.foldr] at hR
    have h1 := IsDefEqB.appDF hR
      (.bvar (A := .forallE (.const vNameNat []) (.sort (.succ .zero))) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (.bvar (A := .app (.bvar 2) vNatZero) (.succ .zero))
    simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2
      (.bvar (A := .forallE (.const vNameNat [])
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app vNatSucc (.bvar 1))))) .zero)
    simp [VExpr.inst] at h3; exact h3
  obtain ⟨hIZL, hIZR, hIZT, hISL, hISR, hIST⟩ := vNatIota_instL1
  refine ⟨?_, ?_⟩
  · have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vNatIotaZero.lhs.instL [.succ .zero]) (vNatIotaZero.rhs.instL [.succ .zero])
        (vNatIotaZero.type.instL [.succ .zero]) :=
      .extra hS.nat_iota_zero rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hS.ok_natIotaZero1)
    rw [hIZL, hIZR, hIZT] at hEx
    have hP := peelLams hS.closed hEx hTS0 (.appDF hRec3App (hNatZeroB hS))
      (.bvar (A := .app (.bvar 2) vNatZero) (.succ .zero)) hTA0
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN_zero, vNatZero,
      liftN_closed0 hMotCl, inst_closed0 hMotCl, liftN_closed0 hzCl, inst_closed0 hzCl] at hP
    exact .defeq (by decide) hBZ hP
  · intro k hk
    have hkCl : k.ClosedN 0 := (IsDefEqB.closedN hS.closed hk).1
    let tele1 : List VExpr := tele0 ++ [.const vNameNat []]
    have hTS1 : TeleSortsB bud env [] tele1 :=
      .cons (by decide) (hMotSort2B (hNatTyB hS))
        (.cons (by decide) (.appDF (.bvar (A := .forallE (.const vNameNat []) (.sort (.succ .zero)))
            .zero) (hNatZeroB hS))
          (.cons (by decide) hStepSort (.cons (by decide) (hNatTyB hS) .nil)))
    have hTA1 : TeleArgsB bud env tele1 [mot, z, s, k] := by
      refine .cons hMot ?_; simp [teleInst, VExpr.inst, vNatZero, vNatSucc, liftN_closed0 hMotCl]
      refine .cons (.defeq (by decide) (.symm hBZ) hz) ?_
      simp [teleInst, VExpr.inst, inst_closed0 hMotCl]
      refine .cons hs' ?_; simp [teleInst, VExpr.inst]; exact .cons hk .nil
    have hRec4App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1])
        (.forallE (.const vNameNat []) (.app (.bvar 4) (.bvar 0))) := by
      simpa [HasTypeB, tele1, List.reverse_append, VExpr.apps, VExpr.liftN] using
        IsDefEqB.weaken (B := .const vNameNat []) hS.closed hRec3App
    have hRhs4 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.bvar 1)
          [.bvar 0, VExpr.apps (.const vNameNat.mkRec [.succ .zero])
            [.bvar 3, .bvar 2, .bvar 1, .bvar 0]])
        (.app (.bvar 3) (.app vNatSucc (.bvar 0))) := by
      have hS1 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse (.bvar 1)
          (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.app vNatSucc (.bvar 1))))) := by
        simpa [HasTypeB, tele1, VExpr.liftN, vNatSucc] using
          IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
            (v := fun _ => 0) (Γ := tele1.reverse) (.succ .zero)
      have h1 := IsDefEqB.appDF hS1 (bvar0_closed trivial)
      simp [VExpr.inst, VExpr.liftN, vNatSucc] at h1
      have hIH := IsDefEqB.appDF hRec4App (bvar0_closed trivial)
      simp [VExpr.inst, VExpr.liftN] at hIH
      have h2 := IsDefEqB.appDF h1 hIH; simp [VExpr.inst] at h2; exact h2
    have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vNatIotaSucc.lhs.instL [.succ .zero]) (vNatIotaSucc.rhs.instL [.succ .zero])
        (vNatIotaSucc.type.instL [.succ .zero]) :=
      .extra hS.nat_iota_succ rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hS.ok_natIotaSucc1)
    rw [hISL, hISR, hIST] at hEx
    have hP := peelLams hS.closed hEx hTS1
      (.appDF hRec4App (.appDF (hNatSuccB hS) (bvar0_closed trivial))) hRhs4 hTA1
    simp [VExpr.instList, VExpr.apps, VExpr.inst, vNatSucc,
      liftN_closed0 hMotCl, inst_closed0 hMotCl, liftN_closed0 hzCl, inst_closed0 hzCl,
      liftN_closed0 hsCl, inst_closed0 hsCl, liftN_closed0 hkCl] at hP
    exact .defeq (by decide)
      (hConstMotBeta hS.closed hτCl (hNatTyB hS) hτ (.appDF (hNatSuccB hS) hk)) hP

/-! #### 1.3 `Prod` (`vProdRec`, `vProdFst`, `vProdSnd`) -/

theorem hProdMinorConv {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A B τ : VExpr}
    (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero))) :
    let mot := VExpr.lam (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]) τ
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.forallE A (.forallE B τ))
      (.forallE A (.forallE B
        (.app mot (VExpr.apps (.const vNameProdMk [.zero, .zero]) [A, B, .bvar 1, .bvar 0]))))
      (.sort (.succ .zero)) := by
  have hA1 := hasTypeB_weaken_closed hS.closed hA hACl trivial (B := A)
  have hB1 := hasTypeB_weaken_closed hS.closed hB hBCl trivial (B := A)
  have hA2 := hasTypeB_weaken_closed hS.closed hA1 hACl trivial (B := B)
  have hB2 := hasTypeB_weaken_closed hS.closed hB1 hBCl trivial (B := B)
  have hτ2 := hasTypeB_weaken_closed hS.closed
    (hasTypeB_weaken_closed hS.closed hτ hτCl trivial (B := A)) hτCl trivial (B := B)
  have hMk2 := hProdMkB hS hACl hBCl hA2 hB2 (bvar1_closed hACl) (bvar0_closed hBCl)
  exact .defeq (by decide)
    (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
      (l2 := .succ .zero) ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ => rfl) (by decide))
    (.forallEDF (by decide) (by decide) hA (.forallEDF (by decide) (by decide) hB1
      (.symm (hConstMotBeta hS.closed hτCl (hProdTyB hS hA2 hB2) hτ2 hMk2))))

theorem vProdRec_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A B τ f p : VExpr}
    (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero)))
    (hf : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ f (.forallE A (.forallE B τ)))
    (hp : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ p
      (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B])) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (vProdRec A B τ f p) τ := by
  let pTy := VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]
  let mot := VExpr.lam pTy τ
  have hMotCl : mot.ClosedN 0 := ⟨⟨⟨trivial, hACl⟩, hBCl⟩, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ mot
      (.forallE pTy (.sort (.succ .zero))) :=
    .lamDF (by decide) (hProdTyB hS hA hB) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
      (vProdRecType.instL [.succ .zero, .zero, .zero]) :=
    .constDF hS.prodRec_const rfl rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> trivial)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> trivial)
      (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil)))
      (by simpa [VLevel.eval] using hS.ok_prodRec100)
  rw [vProdRecType_instL100] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
  have h1 := IsDefEqB.appDF hRec hA; simp [VExpr.inst, VExpr.apps, liftN_closed0 hACl] at h1
  have h2 := IsDefEqB.appDF h1 hB
  simp [VExpr.inst, inst_closed0 hACl, liftN_closed0 hBCl] at h2
  have h3 := IsDefEqB.appDF h2 hMot
  simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hBCl, liftN_closed0 hMotCl] at h3
  have h4 := IsDefEqB.appDF h3 (.defeq (by decide) (hProdMinorConv hS hACl hBCl hτCl hA hB hτ) hf)
  simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hBCl, inst_closed0 hMotCl] at h4
  have h5 := IsDefEqB.appDF h4 hp; simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h5
  exact .defeq (by decide) (hConstMotBeta hS.closed hτCl (hProdTyB hS hA hB) hτ hp) h5

theorem vProdFst_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A B p : VExpr} (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero)))
    (hp : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ p
      (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B])) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (vProdFst A B p) A :=
  vProdRec_hasTypeB hS hACl hBCl hACl hA hB hA
    (.lamDF (by decide) hA (.lamDF (by decide) (hasTypeB_weaken_closed hS.closed hB hBCl trivial)
      (bvar1_closed hACl))) hp

theorem vProdSnd_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A B p : VExpr} (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ B (.sort (.succ .zero)))
    (hp : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ p
      (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B])) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (vProdSnd A B p) B :=
  vProdRec_hasTypeB hS hACl hBCl hBCl hA hB hB
    (.lamDF (by decide) hA (.lamDF (by decide) (hasTypeB_weaken_closed hS.closed hB hBCl trivial)
      (bvar0_closed hBCl))) hp

theorem vProdRec_red {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env)
    {A B τ f a b : VExpr} (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] B (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] τ (.sort (.succ .zero)))
    (hf : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] f (.forallE A (.forallE B τ)))
    (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] a A)
    (hb : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] b B) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vProdRec A B τ f (VExpr.apps (.const vNameProdMk [.zero, .zero]) [A, B, a, b]))
      (.app (.app f a) b) τ := by
  have hfCl := (IsDefEqB.closedN hS.closed hf).1
  have haCl := (IsDefEqB.closedN hS.closed ha).1
  have hbCl := (IsDefEqB.closedN hS.closed hb).1
  let mot := VExpr.lam (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]) τ
  have hMotCl : mot.ClosedN 0 := ⟨⟨⟨trivial, hACl⟩, hBCl⟩, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
      (.forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [A, B]) (.sort (.succ .zero))) :=
    .lamDF (by decide) (hProdTyB hS hA hB) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  let tele : List VExpr :=
    [ .sort (.succ .zero), .sort (.succ .zero)
    , .forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 1, .bvar 0])
        (.sort (.succ .zero))
    , .forallE (.bvar 2) (.forallE (.bvar 2) (.app (.bvar 2)
        (VExpr.apps (.const vNameProdMk [.zero, .zero]) [.bvar 4, .bvar 3, .bvar 1, .bvar 0])))
    , .bvar 3, .bvar 3 ]
  have hMkC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameProdMk [.zero, .zero])
      (.forallE (.sort (.succ .zero)) (.forallE (.sort (.succ .zero)) (.forallE (.bvar 1)
        (.forallE (.bvar 1) (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2]))))) :=
    fun Γ => .constDF hS.prodMk_const rfl rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
      (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil))
      (by simpa [VLevel.eval] using hS.ok_prodMk00)
  have hMinorS : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      [ .forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 1, .bvar 0])
          (.sort (.succ .zero)), .sort (.succ .zero), .sort (.succ .zero) ]
      (.forallE (.bvar 2) (.forallE (.bvar 2) (.app (.bvar 2)
        (VExpr.apps (.const vNameProdMk [.zero, .zero]) [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
      (.sort (.succ .zero)) := by
    let Γ5 := [VExpr.bvar 2, .bvar 2,
      .forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 1, .bvar 0])
        (.sort (.succ .zero)), .sort (.succ .zero), .sort (.succ .zero)]
    have h1 := IsDefEqB.appDF (hMkC Γ5) (.bvar (A := .sort (.succ .zero))
      (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at h2
    have h3 := IsDefEqB.appDF h2 (.bvar (A := .bvar 4) (.succ .zero))
    simp [VExpr.inst] at h3
    have h4 := IsDefEqB.appDF h3 (.bvar (A := .bvar 3) .zero); simp [VExpr.inst] at h4
    have hM5 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ5 (.bvar 2)
        (.forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 4, .bvar 3])
          (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
        (env := env) (U := 0) (v := fun _ => 0) (Γ := Γ5) (.succ (.succ .zero))
    exact .defeq (by decide)
      (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
        (l2 := .succ .zero) ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ => rfl) (by decide))
      (.forallEDF (by decide) (by decide) (.bvar (.succ (.succ .zero)))
        (.forallEDF (by decide) (by decide) (.bvar (.succ (.succ .zero))) (.appDF hM5 h4)))
  have hTS : TeleSortsB bud env [] tele :=
    .cons (by decide) hSort1B (.cons (by decide) hSort1B
      (.cons (by decide) (hMotSort2B (hProdTyB hS (.bvar (.succ .zero)) (.bvar .zero)))
        (.cons (by decide) hMinorS (.cons (by decide) (.bvar (.succ (.succ (.succ .zero))))
          (.cons (by decide) (.bvar (.succ (.succ (.succ .zero)))) .nil)))))
  have hTA : TeleArgsB bud env tele [A, B, mot, f, a, b] := by
    refine .cons hA ?_; simp [teleInst, VExpr.inst, VExpr.apps, liftN_closed0 hACl]
    refine .cons hB ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl, liftN_closed0 hBCl]
    refine .cons hMot ?_
    simp [teleInst, VExpr.inst, inst_closed0 hACl, inst_closed0 hBCl,
      liftN_closed0 hMotCl]
    refine .cons (.defeq (by decide) (hProdMinorConv hS hACl hBCl hτCl hA hB hτ) hf) ?_
    simp [teleInst, inst_closed0 hACl, inst_closed0 hBCl]
    refine .cons ha ?_; simp [teleInst, inst_closed0 hBCl]; exact .cons hb .nil
  have hF6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse (.bvar 2)
      (.forallE (.bvar 5) (.forallE (.bvar 5) (.app (.bvar 5)
        (VExpr.apps (.const vNameProdMk [.zero, .zero])
          [.bvar 7, .bvar 6, .bvar 1, .bvar 0])))) := by
    simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
      (env := env) (U := 0) (v := fun _ => 0) (Γ := tele.reverse) (.succ (.succ .zero))
  have hLhs6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse
      (VExpr.apps (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
         VExpr.apps (.const vNameProdMk [.zero, .zero]) [.bvar 5, .bvar 4, .bvar 1, .bvar 0]])
      (.app (.bvar 3)
        (VExpr.apps (.const vNameProdMk [.zero, .zero]) [.bvar 5, .bvar 4, .bvar 1, .bvar 0])) := by
    have hR : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse
        (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
        (vProdRecType.instL [.succ .zero, .zero, .zero]) :=
      .constDF hS.prodRec_const rfl rfl
        (fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> trivial)
        (fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> trivial)
        (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil)))
        (by simpa [VLevel.eval] using hS.ok_prodRec100)
    rw [vProdRecType_instL100] at hR; dsimp only [VExpr.foralls, List.foldr] at hR
    have h1 := IsDefEqB.appDF hR
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ (.succ .zero))))))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst, VExpr.liftN] at h2
    have hM6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse (.bvar 3)
        (.forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 5, .bvar 4])
          (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
        (env := env) (U := 0) (v := fun _ => 0) (Γ := tele.reverse) (.succ (.succ (.succ .zero)))
    have h3 := IsDefEqB.appDF h2 hM6; simp [VExpr.inst, VExpr.liftN] at h3
    have h4 := IsDefEqB.appDF h3 hF6; simp [VExpr.inst] at h4
    have hm1 := IsDefEqB.appDF (hMkC tele.reverse)
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ (.succ .zero))))))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at hm1
    have hm2 := IsDefEqB.appDF hm1
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst, VExpr.liftN] at hm2
    have hm3 := IsDefEqB.appDF hm2 (.bvar (A := .bvar 5) (.succ .zero))
    simp [VExpr.inst] at hm3
    have hm4 := IsDefEqB.appDF hm3 (.bvar (A := .bvar 4) .zero); simp [VExpr.inst] at hm4
    have h5 := IsDefEqB.appDF h4 hm4; simp [VExpr.inst] at h5; exact h5
  have hRhs6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele.reverse
      (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
      (.app (.bvar 3)
        (VExpr.apps (.const vNameProdMk [.zero, .zero]) [.bvar 5, .bvar 4, .bvar 1, .bvar 0])) := by
    have h1 := IsDefEqB.appDF hF6 (.bvar (A := .bvar 5) (.succ .zero))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (.bvar (A := .bvar 4) .zero); simp [VExpr.inst] at h2; exact h2
  have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vProdIotaMk.lhs.instL [.succ .zero, .zero, .zero])
      (vProdIotaMk.rhs.instL [.succ .zero, .zero, .zero])
      (vProdIotaMk.type.instL [.succ .zero, .zero, .zero]) :=
    .extra hS.prod_iota_mk rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> trivial)
      (by simpa [VLevel.eval] using hS.ok_prodIotaMk100)
  have hP := peelLams hS.closed hEx hTS hLhs6 hRhs6 hTA
  simp [VExpr.instList, VExpr.apps, VExpr.inst,
    liftN_closed0 hACl, inst_closed0 hACl, liftN_closed0 hBCl,
    inst_closed0 hBCl, liftN_closed0 hMotCl, inst_closed0 hMotCl,
    liftN_closed0 hfCl, inst_closed0 hfCl, liftN_closed0 haCl,
    inst_closed0 haCl, liftN_closed0 hbCl] at hP
  exact .defeq (by decide)
    (hConstMotBeta hS.closed hτCl (hProdTyB hS hA hB) hτ (hProdMkB hS hACl hBCl hA hB ha hb)) hP

theorem vProdFst_red {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env)
    {A B a b : VExpr} (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] B (.sort (.succ .zero)))
    (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] a A)
    (hb : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] b B) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vProdFst A B (VExpr.apps (.const vNameProdMk [.zero, .zero]) [A, B, a, b])) a A := by
  have haCl := (IsDefEqB.closedN hS.closed ha).1
  have hB1 := hasTypeB_weaken_closed hS.closed hB hBCl trivial (B := A)
  have hF : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] (.lam A (.lam B (.bvar 1)))
      (.forallE A (.forallE B A)) :=
    .lamDF (by decide) hA (.lamDF (by decide) hB1 (bvar1_closed hACl))
  have h1 := vProdRec_red hS hACl hBCl hACl hA hB hA hF ha hb
  have hBeta1 := IsDefEqB.beta (u := .succ .zero) (by decide) hA
    (.lamDF (by decide) hB1 (bvar1_closed hACl)) ha
  simp [VExpr.inst, inst_closed0 hBCl, inst_closed0 hACl, liftN_closed0 haCl] at hBeta1
  have hBeta2 := IsDefEqB.beta (u := .succ .zero) (by decide) hB
    (hasTypeB_weaken_closed hS.closed ha haCl hACl) hb
  simp [inst_closed0 haCl, inst_closed0 hACl] at hBeta2
  have hApp := IsDefEqB.appDF hBeta1 hb; rw [inst_closed0 hACl] at hApp
  exact .trans h1 (.trans hApp hBeta2)

theorem vProdSnd_red {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env)
    {A B a b : VExpr} (hACl : A.ClosedN 0) (hBCl : B.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] B (.sort (.succ .zero)))
    (ha : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] a A)
    (hb : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] b B) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vProdSnd A B (VExpr.apps (.const vNameProdMk [.zero, .zero]) [A, B, a, b])) b B := by
  have hB1 := hasTypeB_weaken_closed hS.closed hB hBCl trivial (B := A)
  have hF : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] (.lam A (.lam B (.bvar 0)))
      (.forallE A (.forallE B B)) :=
    .lamDF (by decide) hA (.lamDF (by decide) hB1 (bvar0_closed hBCl))
  have h1 := vProdRec_red hS hACl hBCl hBCl hA hB hB hF ha hb
  have hBeta1 := IsDefEqB.beta (u := .succ .zero) (by decide) hA
    (.lamDF (by decide) hB1 (bvar0_closed hBCl)) ha
  simp [VExpr.inst, inst_closed0 hBCl] at hBeta1
  have hBeta2 := IsDefEqB.beta (u := .succ .zero) (by decide) hB (bvar0_closed hBCl) hb
  simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hBCl] at hBeta2
  have hApp := IsDefEqB.appDF hBeta1 hb; rw [inst_closed0 hBCl] at hApp
  exact .trans h1 (.trans hApp hBeta2)

/-! #### 1.4 `List` (Wrapper-Free `vListRec_hasTypeB`, `vListRec_red`) -/

theorem hListConsConv {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A τ : VExpr} (hACl : A.ClosedN 0) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero))) :
    let lTy := VExpr.app (.const vNameList []) A
    let mot := VExpr.lam lTy τ
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.forallE A (.forallE lTy (.forallE τ τ)))
      (.forallE A (.forallE lTy (.forallE (.app mot (.bvar 0))
        (.app mot (VExpr.apps (.const vNameListCons []) [A, .bvar 2, .bvar 1])))))
      (.sort (.succ .zero)) := by
  intro lTy mot
  have hlTyCl : lTy.ClosedN 0 := ⟨trivial, hACl⟩
  have hA1 := hasTypeB_weaken_closed hS.closed hA hACl trivial (B := A)
  have hτ1 := hasTypeB_weaken_closed hS.closed hτ hτCl trivial (B := A)
  have hA2 := hasTypeB_weaken_closed hS.closed hA1 hACl trivial (B := lTy)
  have hτ2 := hasTypeB_weaken_closed hS.closed hτ1 hτCl trivial (B := lTy)
  have hA3 := hasTypeB_weaken_closed hS.closed hA2 hACl trivial (B := τ)
  have hτ3 := hasTypeB_weaken_closed hS.closed hτ2 hτCl trivial (B := τ)
  have hB2 := hConstMotBeta hS.closed hτCl (hListTyB hS hA2) hτ2 (bvar0_closed hlTyCl)
  have hCons3 := hListConsB hS hACl hA3 (bvar2_closed hACl) (bvar1_closed hlTyCl)
  have hB3 := hConstMotBeta hS.closed hτCl (hListTyB hS hA3) hτ3 hCons3
  exact .defeq (by decide)
    (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))
      (l2 := .succ .zero) ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ trivial (fun _ => rfl)
      (by decide))
    (.forallEDF (by decide) (by decide) hA
      (.forallEDF (by decide) (by decide) (hListTyB hS hA1)
        (.forallEDF (by decide) (by decide) (.symm hB2) (.symm hB3))))

theorem vListRec_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) {A τ hNil hCons xs : VExpr}
    (hACl : A.ClosedN 0) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ A (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ (.sort (.succ .zero)))
    (hN : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ hNil τ)
    (hC : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ hCons
      (.forallE A (.forallE (.app (.const vNameList []) A) (.forallE τ τ))))
    (hxs : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ xs (.app (.const vNameList []) A)) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (vListRec A τ hNil hCons xs) τ := by
  let lTy := VExpr.app (.const vNameList []) A
  let mot := VExpr.lam lTy τ
  have hMotCl : mot.ClosedN 0 := ⟨⟨trivial, hACl⟩, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ mot
      (.forallE lTy (.sort (.succ .zero))) :=
    .lamDF (by decide) (hListTyB hS hA) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameList.mkRec [.succ .zero]) (vListRecType.instL [.succ .zero]) :=
    .constDF hS.listRec_const rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_listRec1)
  rw [vListRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
  have h1 := IsDefEqB.appDF hRec hA; simp [VExpr.inst, VExpr.apps, liftN_closed0 hACl] at h1
  have h2 := IsDefEqB.appDF h1 hMot
  simp [VExpr.inst, inst_closed0 hACl, liftN_closed0 hMotCl] at h2
  have h3 := IsDefEqB.appDF h2
    (.defeq (by decide) (.symm (hConstMotBeta hS.closed hτCl (hListTyB hS hA) hτ (hListNilB hS hA)))
      hN)
  simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl] at h3
  have h4 := IsDefEqB.appDF h3 (.defeq (by decide) (hListConsConv hS hACl hτCl hA hτ) hC)
  simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl] at h4
  have h5 := IsDefEqB.appDF h4 hxs; simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h5
  exact .defeq (by decide) (hConstMotBeta hS.closed hτCl (hListTyB hS hA) hτ hxs) h5

theorem vListRec_red {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env)
    {A τ hNil hCons : VExpr} (hACl : A.ClosedN 0) (hτCl : τ.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] A (.sort (.succ .zero)))
    (hτ : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] τ (.sort (.succ .zero)))
    (hN : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] hNil τ)
    (hC : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] hCons
      (.forallE A (.forallE (.app (.const vNameList []) A) (.forallE τ τ)))) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (vListRec A τ hNil hCons (.app (.const vNameListNil []) A)) hNil τ ∧
    ∀ hd tl,
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] hd A →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] tl (.app (.const vNameList []) A) →
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vListRec A τ hNil hCons (VExpr.apps (.const vNameListCons []) [A, hd, tl]))
        (.app (.app (.app hCons hd) tl) (vListRec A τ hNil hCons tl)) τ := by
  have hNCl := (IsDefEqB.closedN hS.closed hN).1
  have hCCl := (IsDefEqB.closedN hS.closed hC).1
  let lTy := VExpr.app (.const vNameList []) A
  let mot := VExpr.lam lTy τ
  have hMotCl : mot.ClosedN 0 := ⟨⟨trivial, hACl⟩, VExpr.closedN_mono (Nat.zero_le 1) hτCl⟩
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
      (.forallE lTy (.sort (.succ .zero))) :=
    .lamDF (by decide) (hListTyB hS hA) (hasTypeB_weaken_closed hS.closed hτ hτCl trivial)
  have hBNil := hConstMotBeta hS.closed hτCl (hListTyB hS hA) hτ (hListNilB hS hA)
  have hC' := IsDefEqB.defeq (by decide) (hListConsConv hS hACl hτCl hA hτ) hC
  let tele0 : List VExpr :=
    [ .sort (.succ .zero), .forallE (.app (.const vNameList []) (.bvar 0)) (.sort (.succ .zero))
    , .app (.bvar 0) (.app (.const vNameListNil []) (.bvar 1))
    , .forallE (.bvar 2) (.forallE (.app (.const vNameList []) (.bvar 3))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4)
          (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 2, .bvar 1])))) ]
  have hConsMinorSort : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      [ .app (.bvar 0) (.app (.const vNameListNil []) (.bvar 1))
      , .forallE (.app (.const vNameList []) (.bvar 0)) (.sort (.succ .zero))
      , .sort (.succ .zero) ]
      (.forallE (.bvar 2) (.forallE (.app (.const vNameList []) (.bvar 3))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4)
          (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 2, .bvar 1])))))
      (.sort (.succ .zero)) := by
    let Γ5 := [VExpr.app (.const vNameList []) (.bvar 3), .bvar 2,
      .app (.bvar 0) (.app (.const vNameListNil []) (.bvar 1)),
      .forallE (.app (.const vNameList []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero)]
    let Γ6 := .app (.bvar 3) (.bvar 0) :: Γ5
    have hM5 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ5 (.bvar 3)
        (.forallE (.app (.const vNameList []) (.bvar 4)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (U := 0) (v := fun _ => 0) (Γ := Γ5) (.succ (.succ (.succ .zero)))
    have hM6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ6 (.bvar 4)
        (.forallE (.app (.const vNameList []) (.bvar 5)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (U := 0) (v := fun _ => 0) (Γ := Γ6) (.succ (.succ (.succ (.succ .zero))))
    have hC6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ6
        (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 2, .bvar 1])
        (.app (.const vNameList []) (.bvar 5)) := by
      have hC0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
        (v := fun _ => 0) (Γ := Γ6) hS.cons_const rfl rfl
        (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_cons
      have h1 := IsDefEqB.appDF hC0
        (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ (.succ .zero))))))
      simp at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (A := .bvar 5) (.succ (.succ .zero)))
      simp at h2
      have h3 := IsDefEqB.appDF h2
        (.bvar (A := .app (.const vNameList []) (.bvar 5)) (.succ .zero))
      simp at h3; exact h3
    exact .defeq (by decide)
      (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))
        (l2 := .succ .zero) ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ trivial (fun _ => rfl)
        (by decide))
      (.forallEDF (by decide) (by decide) (.bvar (.succ (.succ .zero)))
        (.forallEDF (by decide) (by decide) (hListTyB hS (.bvar (.succ (.succ (.succ .zero)))))
          (.forallEDF (by decide) (by decide) (.appDF hM5 (.bvar .zero)) (.appDF hM6 hC6))))
  have hTS0 : TeleSortsB bud env [] tele0 :=
    .cons (by decide) hSort1B (.cons (by decide) (hMotSort2B (hListTyB hS (.bvar .zero)))
      (.cons (by decide) (.appDF (.bvar (A := .forallE (.app (.const vNameList []) (.bvar 1))
          (.sort (.succ .zero))) .zero) (hListNilB hS (.bvar (.succ .zero))))
        (.cons (by decide) hConsMinorSort .nil)))
  have hTA0 : TeleArgsB bud env tele0 [A, mot, hNil, hCons] := by
    refine .cons hA ?_; simp [teleInst, VExpr.inst, VExpr.apps, liftN_closed0 hACl]
    refine .cons hMot ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl,
      liftN_closed0 hMotCl]
    refine .cons (.defeq (by decide) (.symm hBNil) hN) ?_
    simp [teleInst, VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl]
    exact .cons hC' .nil
  have hRec4App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse
      (VExpr.apps (.const vNameList.mkRec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.forallE (.app (.const vNameList []) (.bvar 3)) (.app (.bvar 3) (.bvar 0))) := by
    have hR : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse
        (.const vNameList.mkRec [.succ .zero]) (vListRecType.instL [.succ .zero]) :=
      .constDF hS.listRec_const rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_listRec1)
    rw [vListRecType_instL1] at hR; dsimp only [VExpr.foralls, List.foldr] at hR
    have h1 := IsDefEqB.appDF hR (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at h1
    have hM4 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse (.bvar 2)
        (.forallE (.app (.const vNameList []) (.bvar 3)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (U := 0) (v := fun _ => 0) (Γ := tele0.reverse) (.succ (.succ .zero))
    have h2 := IsDefEqB.appDF h1 hM4; simp [VExpr.inst, VExpr.liftN] at h2
    have h3 := IsDefEqB.appDF h2
      (.bvar (A := .app (.bvar 2) (.app (.const vNameListNil []) (.bvar 3))) (.succ .zero))
    simp [VExpr.inst] at h3
    have hC4 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse (.bvar 0)
        (.forallE (.bvar 3) (.forallE (.app (.const vNameList []) (.bvar 4))
          (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5)
            (VExpr.apps (.const vNameListCons []) [.bvar 6, .bvar 2, .bvar 1]))))) := by
      simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
        (env := env) (U := 0) (v := fun _ => 0) (Γ := tele0.reverse) .zero
    have h4 := IsDefEqB.appDF h3 hC4; simp [VExpr.inst] at h4; exact h4
  obtain ⟨hINL, hINR, hINT, hICL, hICR, hICT⟩ := vListIota_instL1
  refine ⟨?_, ?_⟩
  · have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vListIotaNil.lhs.instL [.succ .zero]) (vListIotaNil.rhs.instL [.succ .zero])
        (vListIotaNil.type.instL [.succ .zero]) :=
      .extra hS.list_iota_nil rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hS.ok_listIotaNil1)
    rw [hINL, hINR, hINT] at hEx
    have hP := peelLams hS.closed hEx hTS0
      (.appDF hRec4App (hListNilB hS (.bvar (.succ (.succ (.succ .zero))))))
      (.bvar (A := .app (.bvar 2) (.app (.const vNameListNil []) (.bvar 3))) (.succ .zero)) hTA0
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN_zero, liftN_closed0 hACl,
      inst_closed0 hACl, liftN_closed0 hMotCl, inst_closed0 hMotCl,
      liftN_closed0 hNCl, inst_closed0 hNCl] at hP
    exact .defeq (by decide) hBNil hP
  · intro hd tl hHd hTl
    have hHdCl := (IsDefEqB.closedN hS.closed hHd).1
    have hTlCl := (IsDefEqB.closedN hS.closed hTl).1
    let tele1 := tele0 ++ [.bvar 3, .app (.const vNameList []) (.bvar 4)]
    have hTS1 : TeleSortsB bud env [] tele1 :=
      .cons (by decide) hSort1B (.cons (by decide) (hMotSort2B (hListTyB hS (.bvar .zero)))
        (.cons (by decide) (.appDF (.bvar (A := .forallE (.app (.const vNameList []) (.bvar 1))
            (.sort (.succ .zero))) .zero) (hListNilB hS (.bvar (.succ .zero))))
          (.cons (by decide) hConsMinorSort
            (.cons (by decide) (.bvar (.succ (.succ (.succ .zero))))
              (.cons (by decide) (hListTyB hS (.bvar (.succ (.succ (.succ (.succ .zero))))))
                .nil)))))
    have hTA1 : TeleArgsB bud env tele1 [A, mot, hNil, hCons, hd, tl] := by
      refine .cons hA ?_; simp [teleInst, VExpr.inst, VExpr.apps, liftN_closed0 hACl]
      refine .cons hMot ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl,
        liftN_closed0 hMotCl]
      refine .cons (.defeq (by decide) (.symm hBNil) hN) ?_
      simp [teleInst, VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl]
      refine .cons hC' ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl]
      refine .cons hHd ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl]
      exact .cons hTl .nil
    have hRec6App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.const vNameList.mkRec [.succ .zero]) [.bvar 5, .bvar 4, .bvar 3, .bvar 2])
        (.forallE (.app (.const vNameList []) (.bvar 5)) (.app (.bvar 5) (.bvar 0))) := by
      simpa [HasTypeB, tele1, List.reverse_append, VExpr.apps, VExpr.liftN] using
        IsDefEqB.weakenN (Δ := [.app (.const vNameList []) (.bvar 4), .bvar 3]) hS.closed hRec4App
    have hCons6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 1, .bvar 0])
        (.app (.const vNameList []) (.bvar 5)) := by
      have hC0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
        (v := fun _ => 0) (Γ := tele1.reverse) hS.cons_const rfl rfl
        (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_cons
      have h1 := IsDefEqB.appDF hC0
        (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ (.succ .zero))))))
      simp at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (A := .bvar 5) (.succ .zero))
      simp at h2
      have h3 := IsDefEqB.appDF h2 (.bvar (A := .app (.const vNameList []) (.bvar 5)) .zero)
      simp at h3; exact h3
    have hLhs6 := IsDefEqB.appDF hRec6App hCons6; simp [VExpr.inst] at hLhs6
    have hRhs6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0, VExpr.apps (.const vNameList.mkRec [.succ .zero])
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0]])
        (.app (.bvar 4) (VExpr.apps (.const vNameListCons []) [.bvar 5, .bvar 1, .bvar 0])) := by
      have hC6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse (.bvar 2)
          (.forallE (.bvar 5) (.forallE (.app (.const vNameList []) (.bvar 6))
            (.forallE (.app (.bvar 6) (.bvar 0)) (.app (.bvar 7)
              (VExpr.apps (.const vNameListCons []) [.bvar 8, .bvar 2, .bvar 1]))))) := by
        simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
          (env := env) (U := 0) (v := fun _ => 0) (Γ := tele1.reverse) (.succ (.succ .zero))
      have h1 := IsDefEqB.appDF hC6 (.bvar (A := .bvar 5) (.succ .zero))
      simp [VExpr.inst, VExpr.apps, VExpr.liftN] at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (A := .app (.const vNameList []) (.bvar 5)) .zero)
      simp [VExpr.inst, VExpr.liftN] at h2
      have hIH := IsDefEqB.appDF hRec6App (.bvar (A := .app (.const vNameList []) (.bvar 5)) .zero)
      simp [VExpr.inst, VExpr.liftN] at hIH
      have h3 := IsDefEqB.appDF h2 hIH; simp [VExpr.inst] at h3; exact h3
    have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vListIotaCons.lhs.instL [.succ .zero]) (vListIotaCons.rhs.instL [.succ .zero])
        (vListIotaCons.type.instL [.succ .zero]) :=
      .extra hS.list_iota_cons rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hS.ok_listIotaCons1)
    rw [hICL, hICR, hICT] at hEx
    have hP := peelLams hS.closed hEx hTS1 hLhs6 hRhs6 hTA1
    simp [VExpr.instList, VExpr.apps, VExpr.inst, liftN_closed0 hACl,
      inst_closed0 hACl, liftN_closed0 hMotCl, inst_closed0 hMotCl,
      liftN_closed0 hNCl, inst_closed0 hNCl, liftN_closed0 hCCl,
      inst_closed0 hCCl, liftN_closed0 hHdCl, inst_closed0 hHdCl,
      liftN_closed0 hTlCl] at hP
    exact .defeq (by decide)
      (hConstMotBeta hS.closed hτCl (hListTyB hS hA) hτ (hListConsB hS hACl hA hHd hTl)) hP

/-! #### 1.5 `Res.isOk` $\iota$-Reductions (`vResIsOk_red`) -/

private theorem hResIsOk_unfold {bud : VBudget} {env : VEnv}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env)
    {A r : VExpr} (hACl : A.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] A (.sort (.succ .zero)))
    (hr : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] r (.app (.const vNameRes []) A)) :
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.app (.app (.const vNameResIsOk []) A) r)
      (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
        [A, .lam (.app (.const vNameRes []) A) (.const vNameBool []),
         .lam A (.const vNameBoolTrue []), .const vNameBoolFalse [],
         .const vNameBoolFalse [], r])
      (.const vNameBool []) := by
  have hrCl := (IsDefEqB.closedN hS.closed hr).1
  let rTy := VExpr.app (.const vNameRes []) A
  have hrTyCl : rTy.ClosedN 0 := ⟨trivial, hACl⟩
  let mot := VExpr.lam rTy (.const vNameBool [])
  have hMotCl : mot.ClosedN 0 := ⟨hrTyCl, trivial⟩
  have hResTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameRes [])
      (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) := fun Γ =>
    .constDF hR.res_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_res
  have hResOkC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResOk [])
      (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.app (.const vNameRes []) (.bvar 1)))) :=
    fun Γ => .constDF hR.ok_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hR.ok_ok
  have hResStC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResStuck [])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))) := fun Γ =>
    .constDF hR.stuck_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_stuck
  have hResOofC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameResOutOfFuel [])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))) := fun Γ =>
    .constDF hR.oof_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_oof
  have hResRecC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameRes.mkRec [.succ .zero]) (vResRecType.instL [.succ .zero]) := fun Γ =>
    .constDF hR.resRec_const rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hR.ok_resRec1)
  have hDef : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.const vNameResIsOk []) vResIsOkVal vResIsOkType := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
      (v := fun _ => 0) (Γ := []) (ls := VLevel.params 0) hR.isOk_defeq rfl (fun _ h => by cases h)
      hR.ok_isOkDef
    simp only [vResIsOkDefEq] at h0
    rw [VExpr.instL_id
        (VExpr.wf_of_wfBool (by decide : (VExpr.const vNameResIsOk []).wfBool 0 0 = true)).1,
      VExpr.instL_id (VExpr.wf_of_wfBool (by decide : vResIsOkVal.wfBool 0 0 = true)).1,
      VExpr.instL_id (VExpr.wf_of_wfBool (by decide : vResIsOkType.wfBool 0 0 = true)).1] at h0
    exact h0
  have h1 := IsDefEqB.appDF hDef hA; simp [VExpr.inst, VExpr.liftN_zero] at h1
  have h2 := IsDefEqB.appDF h1 hr; simp [VExpr.inst] at h2
  have hBody1 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [.sort (.succ .zero)]
      (.lam (.app (.const vNameRes []) (.bvar 0))
        (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
          [.bvar 1, .lam (.app (.const vNameRes []) (.bvar 1)) (.const vNameBool []),
           .lam (.bvar 1) (.const vNameBoolTrue []), .const vNameBoolFalse [],
           .const vNameBoolFalse [], .bvar 0]))
      (.forallE (.app (.const vNameRes []) (.bvar 0)) (.const vNameBool [])) := by
    let Γ2 := [VExpr.app (.const vNameRes []) (.bvar 0), .sort (.succ .zero)]
    have hR2 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ2
        (.app (.const vNameRes []) (.bvar 1)) (.sort (.succ .zero)) :=
      .appDF (hResTy _) (.bvar (.succ .zero))
    have hRec2 := hResRecC Γ2; rw [vResRecType_instL1] at hRec2
    dsimp only [VExpr.foralls, List.foldr] at hRec2
    have ha1 := IsDefEqB.appDF hRec2 (.bvar (A := .sort (.succ .zero)) (.succ .zero))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at ha1
    have ha2 := IsDefEqB.appDF ha1 (.lamDF (by decide) hR2 (hBoolTyB hS))
    simp [VExpr.inst, VExpr.liftN] at ha2
    have hmOk2 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ2
        (.lam (.bvar 1) (.const vNameBoolTrue []))
        (.forallE (.bvar 1)
          (.app (.lam (.app (.const vNameRes []) (.bvar 2)) (.const vNameBool []))
            (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))) := by
      let Γ3 := .bvar 1 :: Γ2
      have hR3 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ3
          (.app (.const vNameRes []) (.bvar 2)) (.sort (.succ .zero)) :=
        .appDF (hResTy _) (.bvar (.succ (.succ .zero)))
      have ho1 := IsDefEqB.appDF (hResOkC Γ3)
        (.bvar (A := .sort (.succ .zero)) (.succ (.succ .zero)))
      simp [VExpr.inst, VExpr.liftN] at ho1
      have ho2 := IsDefEqB.appDF ho1 (.bvar (A := .bvar 2) .zero); simp [VExpr.inst] at ho2
      exact .lamDF (by decide) (.bvar (.succ .zero))
        (.defeq (by decide) (.symm (IsDefEqB.beta (u := .succ .zero) (by decide) hR3 (hBoolTyB hS)
          ho2)) (hBoolTrueB hS))
    have ha3 := IsDefEqB.appDF ha2 hmOk2; simp [VExpr.inst] at ha3
    have hSt2 := IsDefEqB.appDF (hResStC Γ2) (.bvar (A := .sort (.succ .zero)) (.succ .zero))
    simp [VExpr.inst] at hSt2
    have ha4 := IsDefEqB.appDF ha3 (.defeq (by decide)
      (.symm (IsDefEqB.beta (u := .succ .zero) (by decide) hR2 (hBoolTyB hS) hSt2))
      (hBoolFalseB hS))
    simp [VExpr.inst] at ha4
    have hOof2 := IsDefEqB.appDF (hResOofC Γ2) (.bvar (A := .sort (.succ .zero)) (.succ .zero))
    simp [VExpr.inst] at hOof2
    have ha5 := IsDefEqB.appDF ha4 (.defeq (by decide)
      (.symm (IsDefEqB.beta (u := .succ .zero) (by decide) hR2 (hBoolTyB hS) hOof2))
      (hBoolFalseB hS))
    simp [VExpr.inst] at ha5
    have ha6 := IsDefEqB.appDF ha5 (.bvar (A := .app (.const vNameRes []) (.bvar 1)) .zero)
    simp [VExpr.inst] at ha6
    exact .lamDF (by decide) (.appDF (hResTy _) (.bvar .zero))
      (.defeq (by decide) (IsDefEqB.beta (u := .succ .zero) (by decide) hR2 (hBoolTyB hS)
        (.bvar .zero)) ha6)
  have hBeta1 := IsDefEqB.beta (u := .succ (.succ .zero)) (by decide) hSort1B hBody1 hA
  simp [VExpr.inst, VExpr.apps, liftN_closed0 hACl] at hBeta1
  have hBody2 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [rTy]
      (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
        [A, mot, .lam A (.const vNameBoolTrue []),
         .const vNameBoolFalse [], .const vNameBoolFalse [], .bvar 0])
      (.const vNameBool []) := by
    have hA1 := hasTypeB_weaken_closed hS.closed hA hACl trivial (B := rTy)
    have hrTy1 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [rTy] rTy
        (.sort (.succ .zero)) := .appDF (hResTy _) hA1
    have hRec1 := hResRecC [rTy]; rw [vResRecType_instL1] at hRec1
    dsimp only [VExpr.foralls, List.foldr] at hRec1
    have ha1 := IsDefEqB.appDF hRec1 hA1; simp [VExpr.inst, VExpr.apps, liftN_closed0 hACl] at ha1
    have ha2 := IsDefEqB.appDF ha1 (.lamDF (by decide) hrTy1 (hBoolTyB hS))
    change IsDefEqB _ _ _ _ _ _ _ _ ((VExpr.forallE _ _).inst mot 0) at ha2
    simp [VExpr.inst, inst_closed0 hACl, liftN_closed0 hMotCl] at ha2
    have hmOk1 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [rTy]
        (.lam A (.const vNameBoolTrue []))
        (.forallE A (.app mot (VExpr.apps (.const vNameResOk []) [A, .bvar 0]))) := by
      have ho1 := IsDefEqB.appDF (hResOkC [A, rTy])
        (hasTypeB_weaken_closed hS.closed hA1 hACl trivial)
      simp [VExpr.inst, liftN_closed0 hACl] at ho1
      have ho2 := IsDefEqB.appDF ho1 (bvar0_closed hACl)
      simp [VExpr.inst, inst_closed0 hACl] at ho2
      exact .lamDF (by decide) hA1 (.defeq (by decide) (.symm (hConstMotBeta hS.closed trivial
        (hasTypeB_weaken_closed hS.closed hrTy1 hrTyCl trivial) (hBoolTyB hS) ho2)) (hBoolTrueB hS))
    have ha3 := IsDefEqB.appDF ha2 hmOk1
    simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl] at ha3
    have hSt1 := IsDefEqB.appDF (hResStC [rTy]) hA1; simp [VExpr.inst, VExpr.liftN_zero] at hSt1
    have ha4 := IsDefEqB.appDF ha3 (.defeq (by decide)
      (.symm (hConstMotBeta hS.closed trivial hrTy1 (hBoolTyB hS) hSt1)) (hBoolFalseB hS))
    simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl] at ha4
    have hOof1 := IsDefEqB.appDF (hResOofC [rTy]) hA1; simp [VExpr.inst, VExpr.liftN_zero] at hOof1
    have ha5 := IsDefEqB.appDF ha4 (.defeq (by decide)
      (.symm (hConstMotBeta hS.closed trivial hrTy1 (hBoolTyB hS) hOof1)) (hBoolFalseB hS))
    simp [VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl] at ha5
    have ha6 := IsDefEqB.appDF ha5 (bvar0_closed hrTyCl)
    simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at ha6
    exact .defeq (by decide) (hConstMotBeta hS.closed trivial hrTy1 (hBoolTyB hS)
      (bvar0_closed hrTyCl)) ha6
  have hBeta2 := IsDefEqB.beta (u := .succ .zero) (by decide) (.appDF (hResTy []) hA) hBody2 hr
  simp [VExpr.inst, VExpr.apps, inst_closed0 hACl, inst_closed0 hMotCl,
    liftN_closed0 hrCl] at hBeta2
  exact .trans h2 (.trans (.appDF hBeta1 hr) hBeta2)

theorem vResIsOk_red {bud : VBudget} {env : VEnv}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env)
    {A : VExpr} (hACl : A.ClosedN 0)
    (hA : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] A (.sort (.succ .zero))) :
    (∀ v, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] v A →
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (.app (.app (.const vNameResIsOk []) A) (VExpr.apps (.const vNameResOk []) [A, v]))
        (.const vNameBoolTrue []) (.const vNameBool [])) ∧
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.app (.app (.const vNameResIsOk []) A) (.app (.const vNameResStuck []) A))
      (.const vNameBoolFalse []) (.const vNameBool []) ∧
    IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.app (.app (.const vNameResIsOk []) A) (.app (.const vNameResOutOfFuel []) A))
      (.const vNameBoolFalse []) (.const vNameBool []) := by
  have hResTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameRes [])
      (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) := fun Γ =>
    .constDF hR.res_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_res
  have hResOkC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResOk [])
      (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.app (.const vNameRes []) (.bvar 1)))) :=
    fun Γ => .constDF hR.ok_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hR.ok_ok
  have hResStC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResStuck [])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))) := fun Γ =>
    .constDF hR.stuck_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_stuck
  have hResOofC : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.const vNameResOutOfFuel [])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))) := fun Γ =>
    .constDF hR.oof_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_oof
  let rTy := VExpr.app (.const vNameRes []) A
  have hrTyCl : rTy.ClosedN 0 := ⟨trivial, hACl⟩
  let mot := VExpr.lam rTy (.const vNameBool [])
  have hMotCl : mot.ClosedN 0 := ⟨hrTyCl, trivial⟩
  have hrTy : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] rTy (.sort (.succ .zero)) :=
    .appDF (hResTy []) hA
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
      (.forallE rTy (.sort (.succ .zero))) := .lamDF (by decide) hrTy (hBoolTyB hS)
  have hStApp : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.app (.const vNameResStuck []) A) rTy := by
    have h1 := IsDefEqB.appDF (hResStC []) hA; simp [VExpr.inst, VExpr.liftN_zero] at h1; exact h1
  have hOofApp : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.app (.const vNameResOutOfFuel []) A) rTy := by
    have h1 := IsDefEqB.appDF (hResOofC []) hA; simp [VExpr.inst, VExpr.liftN_zero] at h1; exact h1
  let tele0 : List VExpr :=
    [ .sort (.succ .zero), .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero))
    , .forallE (.bvar 1) (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))
    , .app (.bvar 1) (.app (.const vNameResStuck []) (.bvar 2))
    , .app (.bvar 2) (.app (.const vNameResOutOfFuel []) (.bvar 3)) ]
  have hMOkS : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      [.forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero)]
      (.forallE (.bvar 1) (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0])))
      (.sort (.succ .zero)) := by
    let Γ3 := [VExpr.bvar 1,
      .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero)]
    have hM3 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ3 (.bvar 1)
        (.forallE (.app (.const vNameRes []) (.bvar 2)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (U := 0) (v := fun _ => 0) (Γ := Γ3) (.succ .zero)
    have ho1 := IsDefEqB.appDF (hResOkC Γ3) (.bvar (A := .sort (.succ .zero)) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at ho1
    have ho2 := IsDefEqB.appDF ho1 (.bvar (A := .bvar 2) .zero); simp [VExpr.inst] at ho2
    exact .defeq (by decide)
      (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero) ⟨trivial, trivial⟩
        trivial (fun _ => rfl) (by decide))
      (.forallEDF (by decide) (by decide) (.bvar (.succ .zero)) (.appDF hM3 ho2))
  have hStS : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      [ .forallE (.bvar 1) (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))
      , .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero) ]
      (.app (.bvar 1) (.app (.const vNameResStuck []) (.bvar 2))) (.sort (.succ .zero)) := by
    let Γs :=
      [ VExpr.forallE (.bvar 1)
          (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))
      , .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero) ]
    have hM3 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γs (.bvar 1)
        (.forallE (.app (.const vNameRes []) (.bvar 2)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
        (env := env) (U := 0) (v := fun _ => 0) (Γ := Γs) (.succ .zero)
    have hs1 := IsDefEqB.appDF (hResStC Γs) (.bvar (A := .sort (.succ .zero)) (.succ (.succ .zero)))
    simp [VExpr.inst] at hs1; exact .appDF hM3 hs1
  have hOofS : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      [ .app (.bvar 1) (.app (.const vNameResStuck []) (.bvar 2))
      , .forallE (.bvar 1) (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))
      , .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero) ]
      (.app (.bvar 2) (.app (.const vNameResOutOfFuel []) (.bvar 3))) (.sort (.succ .zero)) := by
    let Γo :=
      [ VExpr.app (.bvar 1) (.app (.const vNameResStuck []) (.bvar 2))
      , .forallE (.bvar 1) (.app (.bvar 1) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))
      , .forallE (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)), .sort (.succ .zero) ]
    have hM4 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γo (.bvar 2)
        (.forallE (.app (.const vNameRes []) (.bvar 3)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
        (env := env) (U := 0) (v := fun _ => 0) (Γ := Γo) (.succ (.succ .zero))
    have hs1 := IsDefEqB.appDF (hResOofC Γo)
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst] at hs1; exact .appDF hM4 hs1
  have hTS0 : TeleSortsB bud env [] tele0 :=
    .cons (by decide) hSort1B (.cons (by decide) (hMotSort2B (.appDF (hResTy _) (.bvar .zero)))
      (.cons (by decide) hMOkS (.cons (by decide) hStS (.cons (by decide) hOofS .nil))))
  have hmOk0 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.lam A (.const vNameBoolTrue []))
      (.forallE A (.app mot (VExpr.apps (.const vNameResOk []) [A, .bvar 0]))) := by
    have ho1 := IsDefEqB.appDF (hResOkC [A]) (hasTypeB_weaken_closed hS.closed hA hACl trivial)
    simp [VExpr.inst, liftN_closed0 hACl] at ho1
    have ho2 := IsDefEqB.appDF ho1 (bvar0_closed hACl)
    simp [VExpr.inst, inst_closed0 hACl] at ho2
    exact .lamDF (by decide) hA (.defeq (by decide) (.symm (hConstMotBeta hS.closed trivial
      (hasTypeB_weaken_closed hS.closed hrTy hrTyCl trivial) (hBoolTyB hS) ho2)) (hBoolTrueB hS))
  have hBSt := hConstMotBeta hS.closed (τ := .const vNameBool []) trivial hrTy (hBoolTyB hS) hStApp
  have hBOof :=
    hConstMotBeta hS.closed (τ := .const vNameBool []) trivial hrTy (hBoolTyB hS) hOofApp
  have hTA0 : TeleArgsB bud env tele0
      [A, mot, .lam A (.const vNameBoolTrue []), .const vNameBoolFalse [],
       .const vNameBoolFalse []] := by
    refine .cons hA ?_; simp [teleInst, VExpr.inst, VExpr.apps, liftN_closed0 hACl]
    refine .cons hMot ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl,
      liftN_closed0 hMotCl]
    refine .cons hmOk0 ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl,
      inst_closed0 hMotCl]
    refine .cons (.defeq (by decide) (.symm hBSt) (hBoolFalseB hS)) ?_
    simp [teleInst, VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl]
    exact .cons (.defeq (by decide) (.symm hBOof) (hBoolFalseB hS)) .nil
  have hRec5App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse
      (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.forallE (.app (.const vNameRes []) (.bvar 4)) (.app (.bvar 4) (.bvar 0))) := by
    have hRc : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse
        (.const vNameRes.mkRec [.succ .zero]) (vResRecType.instL [.succ .zero]) :=
      .constDF hR.resRec_const rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hR.ok_resRec1)
    rw [vResRecType_instL1] at hRc; dsimp only [VExpr.foralls, List.foldr] at hRc
    have ha1 := IsDefEqB.appDF hRc
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst, VExpr.apps, VExpr.liftN] at ha1
    have hM5 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse (.bvar 3)
        (.forallE (.app (.const vNameRes []) (.bvar 4)) (.sort (.succ .zero))) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (U := 0) (v := fun _ => 0) (Γ := tele0.reverse) (.succ (.succ (.succ .zero)))
    have ha2 := IsDefEqB.appDF ha1 hM5; simp [VExpr.inst, VExpr.liftN] at ha2
    have hMO5 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele0.reverse (.bvar 2)
        (.forallE (.bvar 4)
          (.app (.bvar 4) (VExpr.apps (.const vNameResOk []) [.bvar 5, .bvar 0]))) := by
      simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
        (env := env) (U := 0) (v := fun _ => 0) (Γ := tele0.reverse) (.succ (.succ .zero))
    have ha3 := IsDefEqB.appDF ha2 hMO5; simp [VExpr.inst] at ha3
    have ha4 := IsDefEqB.appDF ha3
      (.bvar (A := .app (.bvar 3) (.app (.const vNameResStuck []) (.bvar 4))) (.succ .zero))
    simp [VExpr.inst] at ha4
    have ha5 := IsDefEqB.appDF ha4
      (.bvar (A := .app (.bvar 3) (.app (.const vNameResOutOfFuel []) (.bvar 4))) .zero)
    simp [VExpr.inst] at ha5; exact ha5
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvCl := (IsDefEqB.closedN hS.closed hv).1
    have hOkV : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (VExpr.apps (.const vNameResOk []) [A, v]) rTy := by
      have ho1 := IsDefEqB.appDF (hResOkC []) hA; simp [VExpr.inst, liftN_closed0 hACl] at ho1
      have ho2 := IsDefEqB.appDF ho1 hv; simp [VExpr.inst, inst_closed0 hACl] at ho2; exact ho2
    let tele1 := tele0 ++ [.bvar 4]
    have hTS1 : TeleSortsB bud env [] tele1 :=
      .cons (by decide) hSort1B (.cons (by decide) (hMotSort2B (.appDF (hResTy _) (.bvar .zero)))
        (.cons (by decide) hMOkS (.cons (by decide) hStS (.cons (by decide) hOofS
          (.cons (by decide) (.bvar (.succ (.succ (.succ (.succ .zero))))) .nil)))))
    have hTA1 : TeleArgsB bud env tele1
        [A, mot, .lam A (.const vNameBoolTrue []), .const vNameBoolFalse [],
         .const vNameBoolFalse [], v] := by
      refine .cons hA ?_; simp [teleInst, VExpr.inst, VExpr.apps, liftN_closed0 hACl]
      refine .cons hMot ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl,
        liftN_closed0 hMotCl]
      refine .cons hmOk0 ?_; simp [teleInst, VExpr.inst, inst_closed0 hACl,
        inst_closed0 hMotCl]
      refine .cons (.defeq (by decide) (.symm hBSt) (hBoolFalseB hS)) ?_
      simp [teleInst, VExpr.inst, inst_closed0 hACl, inst_closed0 hMotCl]
      refine .cons (.defeq (by decide) (.symm hBOof) (hBoolFalseB hS)) ?_
      simp [teleInst, inst_closed0 hACl]; exact .cons hv .nil
    have hRec6App : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1])
        (.forallE (.app (.const vNameRes []) (.bvar 5)) (.app (.bvar 5) (.bvar 0))) := by
      simpa [HasTypeB, tele1, List.reverse_append, VExpr.apps, VExpr.liftN] using
        IsDefEqB.weaken (B := .bvar 4) hS.closed hRec5App
    have hOk6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (VExpr.apps (.const vNameResOk []) [.bvar 5, .bvar 0])
        (.app (.const vNameRes []) (.bvar 5)) := by
      have ho1 := IsDefEqB.appDF (hResOkC tele1.reverse)
        (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ (.succ .zero))))))
      simp [VExpr.inst, VExpr.liftN] at ho1
      have ho2 := IsDefEqB.appDF ho1 (.bvar (A := .bvar 5) .zero); simp [VExpr.inst] at ho2
      exact ho2
    have hLhs6 := IsDefEqB.appDF hRec6App hOk6; simp [VExpr.inst] at hLhs6
    have hRhs6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse
        (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 4) (VExpr.apps (.const vNameResOk []) [.bvar 5, .bvar 0])) := by
      have hMO6 : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) tele1.reverse (.bvar 3)
          (.forallE (.bvar 5)
            (.app (.bvar 5) (VExpr.apps (.const vNameResOk []) [.bvar 6, .bvar 0]))) := by
        simpa [HasTypeB, VExpr.liftN, VExpr.apps] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud)
          (env := env) (U := 0) (v := fun _ => 0) (Γ := tele1.reverse) (.succ (.succ (.succ .zero)))
      have h1 := IsDefEqB.appDF hMO6 (.bvar (A := .bvar 5) .zero)
      simp [VExpr.inst, VExpr.apps] at h1; exact h1
    have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vResIotaOk.lhs.instL [.succ .zero]) (vResIotaOk.rhs.instL [.succ .zero])
        (vResIotaOk.type.instL [.succ .zero]) :=
      .extra hR.iota_ok rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hR.ok_iotaOk1)
    have hP := peelLams hS.closed hEx hTS1 hLhs6 hRhs6 hTA1
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      liftN_closed0 hACl, inst_closed0 hACl,
      liftN_closed0 hMotCl, inst_closed0 hMotCl, liftN_closed0 hvCl] at hP
    have hBetaT := IsDefEqB.beta (u := .succ .zero) (by decide) hA (hBoolTrueB hS) hv
    simp [VExpr.inst] at hBetaT
    exact .trans (hResIsOk_unfold hS hR hACl hA hOkV)
      (.trans (.defeq (by decide) (hConstMotBeta hS.closed trivial hrTy (hBoolTyB hS) hOkV) hP)
        hBetaT)
  · have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vResIotaStuck.lhs.instL [.succ .zero]) (vResIotaStuck.rhs.instL [.succ .zero])
        (vResIotaStuck.type.instL [.succ .zero]) :=
      .extra hR.iota_stuck rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hR.ok_iotaStuck1)
    have hSt5 := IsDefEqB.appDF (hResStC tele0.reverse)
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst] at hSt5
    have hLhs5 := IsDefEqB.appDF hRec5App hSt5; simp [VExpr.inst] at hLhs5
    have hP := peelLams hS.closed hEx hTS0 hLhs5
      (.bvar (A := .app (.bvar 3) (.app (.const vNameResStuck []) (.bvar 4))) (.succ .zero)) hTA0
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN,
      liftN_closed0 hACl, inst_closed0 hACl,
      liftN_closed0 hMotCl, inst_closed0 hMotCl] at hP
    exact .trans (hResIsOk_unfold hS hR hACl hA hStApp) (.defeq (by decide) hBSt hP)
  · have hEx : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vResIotaOutOfFuel.lhs.instL [.succ .zero]) (vResIotaOutOfFuel.rhs.instL [.succ .zero])
        (vResIotaOutOfFuel.type.instL [.succ .zero]) :=
      .extra hR.iota_oof rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [VLevel.eval] using hR.ok_iotaOof1)
    have hOof5 := IsDefEqB.appDF (hResOofC tele0.reverse)
      (.bvar (A := .sort (.succ .zero)) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst] at hOof5
    have hLhs5 := IsDefEqB.appDF hRec5App hOof5; simp [VExpr.inst] at hLhs5
    have hP := peelLams hS.closed hEx hTS0 hLhs5
      (.bvar (A := .app (.bvar 3) (.app (.const vNameResOutOfFuel []) (.bvar 4))) .zero) hTA0
    simp [VExpr.instList, VExpr.apps, VExpr.inst, VExpr.liftN,
      liftN_closed0 hACl, inst_closed0 hACl,
      liftN_closed0 hMotCl, inst_closed0 hMotCl] at hP
    exact .trans (hResIsOk_unfold hS hR hACl hA hOofApp) (.defeq (by decide) hBOof hP)

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 vBoolIte_hasTypeB
#assert_std3 vBoolIte_red
#assert_std3 vNatRec_hasTypeB
#assert_std3 vNatRec_red
#assert_std3 vProdRec_hasTypeB
#assert_std3 vProdFst_hasTypeB
#assert_std3 vProdSnd_hasTypeB
#assert_std3 vProdRec_red
#assert_std3 vProdFst_red
#assert_std3 vProdSnd_red
#assert_std3 vListRec_hasTypeB
#assert_std3 vListRec_red
#assert_std3 vResIsOk_red

end LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
