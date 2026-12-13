/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelQuot

/-!
# Telescope Semantics, Bounded Inductive WF, & Field Independence (`LeanKernel/Spec/ModelIndBase`)

Foundational machinery for modeling mutual non-nested strictly-positive inductive declarations
(`VInductDecl`) inside any `H : SemHierarchy InBound` (`0` `sorry`, `<= std3`):
- Curried application (`foldApps`), curried setoid lambdas (`curriedLam`), curried setoid products
  (`curriedPi`), and telescope value equivalence (`TeleRel`),
- Canonical telescope representatives (`canonTele`) and tuple encoding (`encodeList`, `decodeList`),
- Universe-bounded inductive well-formedness (`VTelescopeWFB`, `VIndexArgsWFB`, `VCtorFieldsWFB`,
  `VInductDecl.WFB`), with exact equivalence to `VInductDecl.WF` when `InBound := fun _ => True`,
- `EnvUsesOnlyDeclared` preservation across `addIndTypes` / `addInduct`,
- Total-setoid model of `decl.addIndTypes env` and the **Recursive-Field Independence Theorem**:
  non-recursive field types, `recArgs`, `recIdxs`, and `c.indices` (up to `canon`) are independent
  of all earlier recursive fields!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Telescope Semantics (`foldApps`, `TeleRel`, `canonTele`, `encodeList`) -/

/-- Left-associated raw application of `f` to `args`. -/
@[expose] def foldApps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f : H.Val) (args : List H.Val) : H.Val :=
  args.foldl H.rawApp f

theorem foldApps_nil {InBound : Nat → Prop} (H : SemHierarchy InBound) (f : H.Val) :
    foldApps H f [] = f := rfl

theorem foldApps_cons {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f a : H.Val) (as : List H.Val) :
    foldApps H f (a :: as) = foldApps H (H.rawApp f a) as := rfl

theorem foldApps_append {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f : H.Val) (as bs : List H.Val) :
    foldApps H f (as ++ bs) = foldApps H (foldApps H f as) bs := by
  simp [foldApps, List.foldl_append]

theorem evalExpr_apps_eq_foldApps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (f : VExpr) (args : List VExpr) :
    evalExpr H M v ρ (VExpr.apps f args) =
    foldApps H (evalExpr H M v ρ f) (args.map (evalExpr H M v ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

/-- Encode a list of `H.Val` values injectively as right-nested Kuratowski pairs terminated by
`H.empty`. -/
@[expose] def encodeList {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    List H.Val → H.Val
  | [] => H.empty
  | x :: xs => H.pair x (encodeList H xs)

theorem encodeList_inj {InBound : Nat → Prop} {H : SemHierarchy InBound} :
    ∀ {xs ys : List H.Val}, encodeList H xs = encodeList H ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => False.elim (H.pair_ne_empty y (encodeList H ys) h.symm)
  | x :: xs, [], h => False.elim (H.pair_ne_empty x (encodeList H xs) h)
  | x :: xs, y :: ys, h => by
    obtain ⟨hxy, htl⟩ := H.pair_inj h
    rw [hxy, encodeList_inj htl]

theorem encodeList_mem_groth {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {Uset : H.Val} (hG : H.Groth Uset) :
    ∀ {xs : List H.Val}, (∀ x ∈ xs, H.mem x Uset) → H.mem (encodeList H xs) Uset
  | [], _ => hG.2.1
  | x :: _, hx =>
    hG.pair_mem (hx x List.mem_cons_self)
      (encodeList_mem_groth hG fun y hy => hx y (List.mem_cons_of_mem x hy))

/-- Setoid equivalence of telescope value lists `[a_0, ..., a_{n-1}]` (outermost first) matching
dependent telescope `tele` over base environment `ρ0`. -/
inductive TeleRel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List H.Val → List VExpr → List H.Val → List H.Val → Prop where
  | nil {ρ1 ρ2 : List H.Val} : TeleRel H M v ρ1 ρ2 [] [] []
  | cons {ρ1 ρ2 : List H.Val} {A : VExpr} {rest : List VExpr}
      {x1 x2 : H.Val} {xs1 xs2 : List H.Val} :
      evalExpr H M v ρ1 A = evalExpr H M v ρ2 A →
      H.IsSetoid (evalExpr H M v ρ1 A) →
      H.sEq (evalExpr H M v ρ1 A) x1 x2 →
      TeleRel H M v (x1 :: ρ1) (x2 :: ρ2) rest xs1 xs2 →
      TeleRel H M v ρ1 ρ2 (A :: rest) (x1 :: xs1) (x2 :: xs2)

theorem TeleRel.length_left {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val}
    {tele : List VExpr} {xs1 xs2 : List H.Val}
    (h : TeleRel H M v ρ1 ρ2 tele xs1 xs2) : xs1.length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem TeleRel.length_right {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val}
    {tele : List VExpr} {xs1 xs2 : List H.Val}
    (h : TeleRel H M v ρ1 ρ2 tele xs1 xs2) : xs2.length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem TeleRel.symm {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val}
    {tele : List VExpr} {xs1 xs2 : List H.Val}
    (h : TeleRel H M v ρ1 ρ2 tele xs1 xs2) : TeleRel H M v ρ2 ρ1 tele xs2 xs1 := by
  induction h with
  | nil => exact .nil
  | cons hA hS hx _ ih => exact .cons hA.symm (hA ▸ hS) (hA ▸ hS.sEq_symm hx) ih

theorem TeleRel.refl_left {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val}
    {tele : List VExpr} {xs1 xs2 : List H.Val}
    (h : TeleRel H M v ρ1 ρ2 tele xs1 xs2) : TeleRel H M v ρ1 ρ1 tele xs1 xs1 := by
  induction h with
  | nil => exact .nil
  | cons _ hS hx _ ih =>
    -- Note: `ih` has `(x1 :: ρ1) (x2 :: ρ2)`, so use `TeleRel` directly? Wait: `ih` ALREADY gives
    -- `TeleRel (x1 :: ρ1) (x1 :: ρ1)`!
    exact .cons rfl hS (hS.sEq_refl (hS.sEq_mem_left hx)) ih

theorem TeleRel.toCtxRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {Γ tele : List VExpr}
    {ρ1 ρ2 xs1 xs2 : List H.Val}
    (hΓ : CtxRel H M v Γ ρ1 ρ2)
    (ht : TeleRel H M v ρ1 ρ2 tele xs1 xs2) :
    CtxRel H M v (tele.reverse ++ Γ) (xs1.reverse ++ ρ1) (xs2.reverse ++ ρ2) := by
  induction ht generalizing Γ with
  | nil => exact hΓ
  | cons hA hS hx _ ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (.cons hΓ hA hS hx)

/-- Canonicalize a telescope value list `xs` against telescope `tele` over `ρ`. -/
@[expose] noncomputable def canonTele {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List VExpr → List H.Val → List H.Val
  | _, [], _ => []
  | _, _ :: _, [] => []
  | ρ, A :: rest, x :: xs =>
    H.canon (evalExpr H M v ρ A) x :: canonTele H M v (x :: ρ) rest xs

theorem canonTele_length {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    ∀ (ρ : List H.Val) (tele : List VExpr) (xs : List H.Val),
      xs.length = tele.length → (canonTele H M v ρ tele xs).length = tele.length
  | _, [], [], _ => rfl
  | ρ, A :: rest, x :: xs, h => by
    simp only [canonTele, List.length_cons]
    exact congrArg Nat.succ (canonTele_length H M v _ rest xs (Nat.succ.inj h))

theorem canonTele_eq_of_teleRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val}
    {tele : List VExpr} {xs1 xs2 : List H.Val}
    (ht : TeleRel H M v ρ1 ρ2 tele xs1 xs2) :
    canonTele H M v ρ1 tele xs1 = canonTele H M v ρ2 tele xs2 := by
  induction ht with
  | nil => rfl
  | cons hA hS hx _ ih =>
    simp only [canonTele, ih]
    congr 1
    rw [← hA]
    exact H.canon_eq_of_sEq hS hx

theorem teleRel_canonTele {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs1 xs2 : List H.Val},
      (∀ (i : Nat) (hi : i < tele.length) ys1 ys2,
        TeleRel H M v ρ1 ρ1 (tele.take i) ys1 ys2 →
        evalExpr H M v (ys1.reverse ++ ρ1) tele[i] =
          evalExpr H M v (ys2.reverse ++ ρ1) tele[i]) →
      TeleRel H M v ρ1 ρ2 tele xs1 xs2 →
      TeleRel H M v ρ1 ρ1 tele xs1 (canonTele H M v ρ1 tele xs1) := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil => intro xs1 xs2 _ ht; cases ht; exact .nil
  | cons A rest ih =>
    intro xs1 xs2 hresp ht
    cases ht with
    | @cons _ _ _ _ x1 x2 ys1 ys2 _ hAS hx12 htl =>
      have hx1m := hAS.sEq_mem_left hx12
      have hcx1 : H.sEq (evalExpr H M v ρ1 A) x1 (H.canon (evalExpr H M v ρ1 A) x1) :=
        H.canon_sEq hAS hx1m
      have hresp' : ∀ (i : Nat) (hi : i < rest.length) zs1 zs2,
          TeleRel H M v (x1 :: ρ1) (x1 :: ρ1) (rest.take i) zs1 zs2 →
          evalExpr H M v (zs1.reverse ++ (x1 :: ρ1)) rest[i] =
            evalExpr H M v (zs2.reverse ++ (x1 :: ρ1)) rest[i] := fun i hi zs1 zs2 hzs => by
        have h := hresp (i + 1) (Nat.succ_lt_succ hi) (x1 :: zs1) (x1 :: zs2)
          (.cons rfl hAS (hAS.sEq_refl hx1m) hzs)
        simpa [List.reverse_cons, List.append_assoc] using h
      have hsub := ih hresp' htl
      -- Shift right env of `hsub` from `x1 :: ρ1` to `canon x1 :: ρ1` using `hresp`!
      have hshift : ∀ {ρa ρb ρc : List H.Val} {t : List VExpr} {as bs : List H.Val},
          (∀ (i : Nat) (hi : i < t.length) zs1 zs2,
            TeleRel H M v ρa ρb (t.take i) zs1 zs2 →
            evalExpr H M v (zs1.reverse ++ ρa) t[i] =
              evalExpr H M v (zs2.reverse ++ ρb) t[i]) →
          TeleRel H M v ρa ρc t as bs → TeleRel H M v ρa ρb t as bs := by
        intro ρa ρb ρc t
        induction t generalizing ρa ρb ρc with
        | nil => intro as bs _ h; cases h; exact .nil
        | cons B rs ih' =>
          intro as bs hr h
          cases h with
          | @cons _ _ _ _ a1 b1 as' bs' _ hBS hab hrest =>
            have hBeq := hr 0 (Nat.zero_lt_succ _) [] [] .nil
            refine .cons hBeq hBS hab (ih' (ρa := a1 :: ρa) (ρb := b1 :: ρb) (ρc :=
              b1 :: ρc) ?_ hrest)
            intro i hi zs1 zs2 hzs
            have h1 := hr (i + 1) (Nat.succ_lt_succ hi) (a1 :: zs1) (b1 :: zs2)
              (.cons hBeq hBS hab hzs)
            simpa [List.reverse_cons, List.append_assoc] using h1
      refine .cons rfl hAS hcx1 (hshift ?_ hsub)
      intro i hi zs1 zs2 hzs
      have h := hresp (i + 1) (Nat.succ_lt_succ hi) (x1 :: zs1)
        (H.canon (evalExpr H M v ρ1 A) x1 :: zs2) (.cons rfl hAS hcx1 hzs)
      simpa [List.reverse_cons, List.append_assoc] using h

/-- Curried `sLam` over a telescope `tele` (building a nested `rawLam`). -/
@[expose] noncomputable def curriedLam {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List VExpr → (List H.Val → H.Val) → H.Val
  | ρ, [], body => body ρ
  | ρ, A :: rest, body =>
    H.rawLam (H.car (evalExpr H M v ρ A)) fun x => curriedLam H M v (x :: ρ) rest body

/-- Evaluation of `VExpr.lams` matches `curriedLam`. -/
theorem evalExpr_lams {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (tele : List VExpr) (body : VExpr) :
    ∀ (ρ : List H.Val),
      evalExpr H M v ρ (VExpr.lams tele body) =
      curriedLam H M v ρ tele (fun ρ' => evalExpr H M v ρ' body) := by
  induction tele with
  | nil => intro _; rfl
  | cons A rest ih =>
    intro ρ
    simp only [VExpr.lams, List.foldr_cons, evalExpr, curriedLam]
    congr 1; funext x; exact ih (x :: ρ)

/-- Curried `sPi` over a telescope `tele`. -/
@[expose] noncomputable def curriedPi {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List VExpr → (List H.Val → H.Val) → H.Val
  | ρ, [], body => body ρ
  | ρ, A :: rest, body =>
    H.sPi (evalExpr H M v ρ A) fun x => curriedPi H M v (x :: ρ) rest body

/-- Evaluation of `VExpr.foralls` matches `curriedPi`. -/
theorem evalExpr_foralls {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (tele : List VExpr) (body : VExpr) :
    ∀ (ρ : List H.Val),
      evalExpr H M v ρ (VExpr.foralls tele body) =
      curriedPi H M v ρ tele (fun ρ' => evalExpr H M v ρ' body) := by
  induction tele with
  | nil => intro _; rfl
  | cons A rest ih =>
    intro ρ
    simp only [VExpr.foralls, List.foldr_cons, evalExpr, curriedPi]
    congr 1; funext x; exact ih (x :: ρ)

theorem curriedLam_append {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (t1 t2 : List VExpr) (body : List H.Val → H.Val) :
    ∀ (ρ : List H.Val),
      curriedLam H M v ρ (t1 ++ t2) body =
      curriedLam H M v ρ t1 (fun ρ' => curriedLam H M v ρ' t2 body) := by
  induction t1 with
  | nil => intro _; rfl
  | cons A rest ih =>
    intro ρ
    simp only [List.cons_append, curriedLam]
    congr 1; funext x; exact ih (x :: ρ)

theorem curriedPi_append {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (t1 t2 : List VExpr) (body : List H.Val → H.Val) :
    ∀ (ρ : List H.Val),
      curriedPi H M v ρ (t1 ++ t2) body =
      curriedPi H M v ρ t1 (fun ρ' => curriedPi H M v ρ' t2 body) := by
  induction t1 with
  | nil => intro _; rfl
  | cons A rest ih =>
    intro ρ
    simp only [List.cons_append, curriedPi]
    congr 1; funext x; exact ih (x :: ρ)

theorem foldApps_curriedLam {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs1 xs2 : List H.Val}
      {body : List H.Val → H.Val},
      TeleRel H M v ρ1 ρ2 tele xs1 xs2 →
      foldApps H (curriedLam H M v ρ1 tele body) xs1 = body (xs1.reverse ++ ρ1) := by
  intro ρ1 ρ2 tele xs1 xs2 body ht
  induction ht with
  | nil => rfl
  | cons _ hS hx _ ih =>
    simp only [curriedLam, foldApps_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [H.rawApp_rawLam (hS.sEq_mem_left hx)]
    exact ih

/-- Telescope typing soundness: if `tele` is well-typed in `env`, then `curriedPi` is a setoid
and `curriedLam` satisfies setoid equivalence when `body` is respectful! -/
theorem curriedLam_sEq_curriedPi {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr}
      {body1 body2 ty : List H.Val → H.Val},
      (∀ xs1 xs2, TeleRel H M v ρ1 ρ2 tele xs1 xs2 →
        ty (xs1.reverse ++ ρ1) = ty (xs2.reverse ++ ρ2) ∧
        H.IsSetoid (ty (xs1.reverse ++ ρ1)) ∧
        H.sEq (ty (xs1.reverse ++ ρ1)) (body1 (xs1.reverse ++ ρ1)) (body2 (xs2.reverse ++ ρ2))) →
      (∀ (i : Nat) (hi : i < tele.length) xs1 xs2,
        TeleRel H M v ρ1 ρ2 (tele.take i) xs1 xs2 →
        evalExpr H M v (xs1.reverse ++ ρ1) tele[i] =
          evalExpr H M v (xs2.reverse ++ ρ2) tele[i] ∧
        H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ1) tele[i])) →
      curriedPi H M v ρ1 tele ty = curriedPi H M v ρ2 tele ty ∧
      H.IsSetoid (curriedPi H M v ρ1 tele ty) ∧
      H.sEq (curriedPi H M v ρ1 tele ty)
        (curriedLam H M v ρ1 tele body1) (curriedLam H M v ρ2 tele body2) := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil =>
    intro body1 body2 ty hbody _
    exact hbody [] [] .nil
  | cons A rest ih =>
    intro body1 body2 ty hbody htele
    obtain ⟨hAeq, hAS⟩ := htele 0 (Nat.zero_lt_succ _) [] [] .nil
    change evalExpr H M v ρ1 A = evalExpr H M v ρ2 A at hAeq
    change H.IsSetoid (evalExpr H M v ρ1 A) at hAS
    have hstep : ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
        curriedPi H M v (x1 :: ρ1) rest ty = curriedPi H M v (x2 :: ρ2) rest ty ∧
        H.IsSetoid (curriedPi H M v (x1 :: ρ1) rest ty) ∧
        H.sEq (curriedPi H M v (x1 :: ρ1) rest ty)
          (curriedLam H M v (x1 :: ρ1) rest body1) (curriedLam H M v (x2 :: ρ2) rest body2) := by
      intro x1 x2 hx12
      apply ih
      · intro xs1 xs2 hxs
        have h1 := hbody (x1 :: xs1) (x2 :: xs2) (.cons hAeq hAS hx12 hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
      · intro i hi xs1 xs2 hxs
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi) (x1 :: xs1) (x2 :: xs2)
          (.cons hAeq hAS hx12 hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
    have hstep11 : ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
        curriedPi H M v (x1 :: ρ1) rest ty = curriedPi H M v (x2 :: ρ1) rest ty := by
      intro x1 x2 hx12
      have h1 := (hstep x1 x2 hx12).1
      have h2 := (hstep x2 x2 (hAS.sEq_refl (hAS.sEq_mem_right hx12))).1
      exact h1.trans h2.symm
    have hR : H.IsRespFam (evalExpr H M v ρ1 A) (fun x => curriedPi H M v (x :: ρ1) rest ty) :=
      ⟨hAS, fun x hx => (hstep x x (hAS.sEq_refl hx)).2.1, hstep11⟩
    have hPiEq : curriedPi H M v ρ1 (A :: rest) ty = curriedPi H M v ρ2 (A :: rest) ty :=
      H.sPi_congr hAeq fun x hx => (hstep x x (hAS.sEq_refl hx)).1
    refine ⟨hPiEq, H.isSetoid_sPi_of_resp hR, ?_⟩
    simp only [curriedPi, curriedLam]
    rw [← hAeq]
    exact H.sLam_sEq_sPi hR fun x1 x2 hx12 => (hstep x1 x2 hx12).2.2

theorem foldApps_sEq_curriedPi {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs1 xs2 : List H.Val}
      {ty : List H.Val → H.Val} {f1 f2 : H.Val},
      H.IsSetoid (curriedPi H M v ρ1 tele ty) →
      H.sEq (curriedPi H M v ρ1 tele ty) f1 f2 →
      TeleRel H M v ρ1 ρ2 tele xs1 xs2 →
      H.IsSetoid (ty (xs1.reverse ++ ρ1)) ∧
      H.sEq (ty (xs1.reverse ++ ρ1)) (foldApps H f1 xs1) (foldApps H f2 xs2) := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil =>
    intro xs1 xs2 ty f1 f2 hS hf ht
    cases ht
    exact ⟨hS, hf⟩
  | cons A rest ih =>
    intro xs1 xs2 ty f1 f2 hS hf ht
    cases ht with
    | cons _ _ hx htl =>
      have hR := H.isSetoid_sPi_iff.mp hS
      have happ := H.sApp_sEq hR hf hx
      have hS' := hR.2.1 _ (hR.1.sEq_mem_left hx)
      have hrec := ih hS' happ htl
      simpa [List.reverse_cons, List.append_assoc, foldApps_cons] using hrec

/-! ## 2. Universe-Bounded Inductive Well-Formedness (`VInductDecl.WFB`) -/

/-- Universe-bounded telescope well-formedness at valuation `v`. -/
inductive VTelescopeWFB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → List VExpr → Prop where
  | nil {Γ : List VExpr} : VTelescopeWFB InBound bud env U v Γ []
  | cons {Γ : List VExpr} {A : VExpr} {u : VLevel} {rest : List VExpr} :
      InBound (u.eval v) →
      HasTypeB InBound bud env U v Γ A (.sort u) →
      VTelescopeWFB InBound bud env U v (A :: Γ) rest →
      VTelescopeWFB InBound bud env U v Γ (A :: rest)

theorem VTelescopeWFB.sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ tele : List VExpr}
    (ht : VTelescopeWFB InBound bud env U v Γ tele) :
    ∀ (i : Nat) (hi : i < tele.length) {ρ1 ρ2 xs1 xs2 : List H.Val},
      CtxRel H M v Γ ρ1 ρ2 →
      TeleRel H M v ρ1 ρ2 (tele.take i) xs1 xs2 →
      evalExpr H M v (xs1.reverse ++ ρ1) tele[i] =
        evalExpr H M v (xs2.reverse ++ ρ2) tele[i] ∧
      H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ1) tele[i]) := by
  induction ht with
  | nil => intro i hi; cases hi
  | @cons Γ0 A u rest hBu hA _ ih =>
    intro i hi ρ1 ρ2 xs1 xs2 hΓ hxs
    cases i with
    | zero =>
      cases hxs
      have hsd := hA.sound hcl hM hΓ
      have h1 := hsd.2.2
      rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at h1
      exact ⟨h1.2, H.isSetoid_of_mem_USetoid h1.1⟩
    | succ j =>
      cases hxs with
      | cons hAeq hAS hx htl =>
        have hrec := ih j (Nat.lt_of_succ_lt_succ hi) (.cons hΓ hAeq hAS hx) htl
        simpa [List.reverse_cons, List.append_assoc] using hrec

/-- Universe-bounded index argument typing at valuation `v`. -/
inductive VIndexArgsWFB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv) (U P F : Nat)
    (v : Nat → Nat) (Γ : List VExpr) : List VExpr → List VExpr → List VExpr → Prop where
  | nil {prev : List VExpr} : VIndexArgsWFB InBound bud env U P F v Γ prev [] []
  | cons {prev : List VExpr} {a : VExpr} {as : List VExpr} {J : VExpr} {Js : List VExpr} :
      HasTypeB InBound bud env U v Γ a (J.instList (VExpr.bvars P F ++ prev)) →
      VIndexArgsWFB InBound bud env U P F v Γ (prev ++ [a]) as Js →
      VIndexArgsWFB InBound bud env U P F v Γ prev (a :: as) (J :: Js)

/-- Universe-bounded constructor field typing at valuation `v`. -/
inductive VCtorFieldsWFB (InBound : Nat → Prop) (bud : VBudget) (decl : VInductDecl)
    (envInd : VEnv) (v : Nat → Nat) :
    Nat → List VExpr → List VExpr → List VLevel → Prop where
  | nil {fi : Nat} {Γ : List VExpr} : VCtorFieldsWFB InBound bud decl envInd v fi Γ [] []
  | cons {fi : Nat} {Γ : List VExpr} {F : VExpr} {Fs : List VExpr}
      {u : VLevel} {us : List VLevel} :
      u.WF decl.uvars →
      (u.LE decl.level ∨ decl.level.IsZero) →
      InBound (u.eval v) →
      HasTypeB InBound bud envInd decl.uvars v Γ F (.sort u) →
      decl.IsPosField fi F →
      VCtorFieldsWFB InBound bud decl envInd v (fi + 1) (F :: Γ) Fs us →
      VCtorFieldsWFB InBound bud decl envInd v fi Γ (F :: Fs) (u :: us)

/-- Valuation-indexed budget for `decl.addIndTypes env` given valid inductive valuations `okInd`. -/
@[expose] def addIndTypesBudget (bud : VBudget) (decl : VInductDecl)
    (okInd : List Nat → Prop) : VBudget :=
  ⟨fun nm us => if decl.indNames.contains nm then okInd us else bud.okConst nm us, bud.okDefEq⟩

/-- Universe-bounded well-formedness of `decl` over `(bud, env)` for inductive valuations `okInd`.
When `InBound := fun _ => True`, `bud := VBudget.top`, `okInd := fun _ => True`, this follows
directly from unmodified `VInductDecl.WF` (`inductWF_to_wfb_unbounded`)! -/
structure InductWFB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (decl : VInductDecl) (okInd : List Nat → Prop) : Prop where
  wf : decl.WF env
  ok_valid : ∀ us, us.length = decl.uvars → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget bud decl okInd
    InBound (decl.level.eval v) ∧
    VTelescopeWFB InBound bud env decl.uvars v [] decl.params ∧
    (∀ it ∈ decl.types, VTelescopeWFB InBound bud env decl.uvars v decl.params.reverse it.indices) ∧
    (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      VCtorFieldsWFB InBound budInd decl (decl.addIndTypes env) v 0 decl.params.reverse
        c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
        v (c.fields.reverse ++ decl.params.reverse) [] c.indices it.indices)

theorem vTelescopeWF_to_wfb_unbounded {env : VEnv} {U : Nat} {v : Nat → Nat}
    {Γ tele : List VExpr} (h : VTelescopeWF env U Γ tele) :
    VTelescopeWFB (fun _ => True) VBudget.top env U v Γ tele := by
  induction h with
  | nil => exact .nil
  | cons hA _ ih => exact .cons trivial (isDefEq_to_isDefEqB_unbounded hA) ih

theorem vIndexArgsWF_to_wfb_unbounded {env : VEnv} {U P F : Nat} {v : Nat → Nat}
    {Γ prev args tele : List VExpr} (h : VIndexArgsWF env U P F Γ prev args tele) :
    VIndexArgsWFB (fun _ => True) VBudget.top env U P F v Γ prev args tele := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (isDefEq_to_isDefEqB_unbounded ha) ih

theorem vCtorFieldsWF_to_wfb_unbounded {decl : VInductDecl} {envInd : VEnv} {v : Nat → Nat}
    {fi : Nat} {Γ fs : List VExpr} {us : List VLevel}
    (h : VCtorFieldsWF decl envInd fi Γ fs us) :
    VCtorFieldsWFB (fun _ => True) VBudget.top decl envInd v fi Γ fs us := by
  induction h with
  | nil => exact .nil
  | cons hu hle hF hpos _ ih =>
    exact .cons hu hle trivial (isDefEq_to_isDefEqB_unbounded hF) hpos ih

theorem inductWF_to_wfb_unbounded {env : VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) :
    InductWFB (fun _ => True) VBudget.top env decl (fun _ => True) := by
  have hbudEq : addIndTypesBudget VBudget.top decl (fun _ => True) = VBudget.top := by
    simp only [addIndTypesBudget, VBudget.top]
    congr 1; funext nm us; split <;> rfl
  refine ⟨hwf, fun us _ _ => ?_⟩
  dsimp only
  rw [hbudEq]
  refine ⟨trivial, vTelescopeWF_to_wfb_unbounded hwf.params_wf,
    fun it hit => vTelescopeWF_to_wfb_unbounded (hwf.indices_wf it hit),
    fun it hit c hc => ?_⟩
  obtain ⟨hfs, _, hidxs⟩ := hwf.ctors_wf it hit c hc
  exact ⟨vCtorFieldsWF_to_wfb_unbounded hfs, vIndexArgsWF_to_wfb_unbounded hidxs⟩

/-! ## 3. `addIndTypes` Semantics & Recursive-Field Independence Theorem -/

/-- Interpret all inductive type formers of `decl` via a supplied family
`X (d : Nat) (us : List Nat) (psRev : List H.Val) (idxsRev : List H.Val) : H.Val`. -/
@[expose] noncomputable def addIndTypesInterp {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl)
    (X : Nat → List Nat → List H.Val → List H.Val → H.Val) : ConstInterp H :=
  ⟨fun c us =>
    match decl.findIndIdx c with
    | some d =>
      match decl.types[d]? with
      | some it =>
        let v := fun i => us.getD i 0
        curriedLam H M v [] (decl.params ++ it.indices) fun fullRev =>
          X d us (fullRev.drop it.indices.length) (fullRev.take it.indices.length)
      | none => M.val c us
    | none => M.val c us⟩

theorem findIndIdx_none_iff (decl : VInductDecl) (nm : VName) :
    decl.findIndIdx nm = none ↔ decl.indNames.contains nm = false := by
  unfold VInductDecl.findIndIdx VInductDecl.indNames
  suffices ∀ (i : Nat) (ts : List VInductType),
      VInductDecl.findIndIdx.go nm i ts = none ↔ (ts.map VInductType.name).contains nm = false from
    this 0 decl.types
  intro i ts
  induction ts generalizing i with
  | nil => simp [VInductDecl.findIndIdx.go]
  | cons it rest ih =>
    simp only [VInductDecl.findIndIdx.go, List.map_cons, List.contains_cons, Bool.or_eq_false_iff]
    by_cases h : it.name = nm
    · subst h; simp
    · have h1 : (it.name == nm) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (nm == it.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, true_and]
      exact ih (i + 1)

theorem findIndIdx_some_getElem (decl : VInductDecl) (nm : VName) {d : Nat}
    (h : decl.findIndIdx nm = some d) :
    ∃ hd : d < decl.types.length, decl.types[d].name = nm := by
  unfold VInductDecl.findIndIdx at h
  suffices ∀ (i : Nat) (ts : List VInductType),
      VInductDecl.findIndIdx.go nm i ts = some d →
      ∃ k, i + k = d ∧ ∃ hk : k < ts.length, ts[k].name = nm by
    obtain ⟨k, hk0, hk, hnm⟩ := this 0 decl.types h
    simp only [Nat.zero_add] at hk0
    subst hk0
    exact ⟨hk, hnm⟩
  intro i ts
  induction ts generalizing i with
  | nil => intro h0; cases h0
  | cons it rest ih =>
    intro h0
    simp only [VInductDecl.findIndIdx.go] at h0
    by_cases heq : it.name == nm
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h0
      exact ⟨0, h0, Nat.zero_lt_succ _, beq_iff_eq.mp heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨k, hk, hlt, hnm⟩ := ih (i + 1) h0
      exact ⟨k + 1, by omega, Nat.succ_lt_succ hlt, hnm⟩

theorem addIndTypesInterp_old {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl}
    {X : Nat → List Nat → List H.Val → List H.Val → H.Val}
    {c : VName} {us : List Nat} (hno : decl.indNames.contains c = false) :
    (addIndTypesInterp H M decl X).val c us = M.val c us := by
  simp only [addIndTypesInterp, (findIndIdx_none_iff decl c).mpr hno]

theorem evalExpr_addIndTypesInterp_noOcc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl}
    {X : Nat → List Nat → List H.Val → List H.Val → H.Val}
    (v : Nat → Nat) (ρ : List H.Val) {e : VExpr} (hno : decl.hasIndOcc e = false) :
    evalExpr H (addIndTypesInterp H M decl X) v ρ e = evalExpr H M v ρ e :=
  evalExpr_hasConst_false H v hno (fun _ _ hc => addIndTypesInterp_old hc) ρ

private theorem addIndTypes_lookup_of_nodup {env : VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) {d : Nat} (hd : d < decl.types.length) :
    (decl.addIndTypes env).constants decl.types[d].name =
      some ⟨decl.uvars, decl.indTypeExpr decl.types[d]⟩ := by
  have hnodup : (decl.types.map VInductType.name).Nodup := by
    have h1 := hwf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at h1
    exact h1.1.1
  unfold VInductDecl.addIndTypes
  suffices ∀ (acc : VEnv) (ts : List VInductType),
      (ts.map VInductType.name).Nodup →
      ∀ (k : Nat) (hk : k < ts.length),
      (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
        acc).constants ts[k].name = some ⟨decl.uvars, decl.indTypeExpr ts[k]⟩ from
    this env decl.types hnodup d hd
  intro acc ts hnd
  induction ts generalizing acc with
  | nil => intro k hk; cases hk
  | cons it rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    intro k hk
    simp only [List.foldl_cons]
    cases k with
    | zero =>
      -- `it.name` is not in `rest.map name`, so later foldl steps preserve it!
      suffices ∀ (e : VEnv) (rs : List VInductType),
          it.name ∉ rs.map VInductType.name →
          e.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
          (rs.foldl (fun a x => a.addConstRaw x.name ⟨decl.uvars, decl.indTypeExpr x⟩)
            e).constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ by
        exact this _ rest hnd.1 (by simp [VEnv.addConstRaw])
      intro e rs hnm he
      induction rs generalizing e with
      | nil => exact he
      | cons r rs' ihr =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnm
        simp only [List.foldl_cons]
        exact ihr _ hnm.2 (by simp [VEnv.addConstRaw, hnm.1, he])
    | succ j =>
      exact ih _ hnd.2 j (Nat.lt_of_succ_lt_succ hk)

private theorem hasIndOcc_of_declared_env {env : VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) {e : VExpr}
    (huses : e.hasConst (fun n => (env.constants n).isNone) = false) :
    decl.hasIndOcc e = false := by
  apply hasConst_mono (q := fun n => (env.constants n).isNone) _ huses
  intro n hn
  have hmem : n ∈ decl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]
    exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
  rw [hwf.names_fresh n hmem]; rfl

theorem addIndTypes_lookup_none_of_not_ind {env : VEnv} {decl : VInductDecl} {c : VName}
    (hno : decl.indNames.contains c = false) :
    (decl.addIndTypes env).constants c = env.constants c := by
  unfold VInductDecl.addIndTypes
  unfold VInductDecl.indNames at hno
  generalize decl.types = ts at hno ⊢
  induction ts generalizing env with
  | nil => rfl
  | cons it rest ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    simp only [List.foldl_cons]
    rw [ih hno.2]
    simp [VEnv.addConstRaw, hno.1]

theorem TeleRel.split_append {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {t1 t2 : List VExpr} {xs1 xs2 : List H.Val},
      TeleRel H M v ρ1 ρ2 (t1 ++ t2) xs1 xs2 →
      ∃ p1 p2 q1 q2, xs1 = p1 ++ q1 ∧ xs2 = p2 ++ q2 ∧
        TeleRel H M v ρ1 ρ2 t1 p1 p2 ∧
        TeleRel H M v (p1.reverse ++ ρ1) (p2.reverse ++ ρ2) t2 q1 q2 := by
  intro ρ1 ρ2 t1
  induction t1 generalizing ρ1 ρ2 with
  | nil =>
    intro t2 xs1 xs2 ht
    exact ⟨[], [], xs1, xs2, rfl, rfl, .nil, ht⟩
  | cons A rest ih =>
    intro t2 xs1 xs2 ht
    cases ht with
    | cons hA hS hx htl =>
      obtain ⟨p1, p2, q1, q2, h1, h2, ht1, ht2⟩ := ih htl
      refine ⟨_ :: p1, _ :: p2, q1, q2, by simp [h1], by simp [h2], .cons hA hS hx ht1, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using ht2

theorem TeleRel.append {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val} {t1 t2 : List VExpr}
    {p1 p2 q1 q2 : List H.Val}
    (ht1 : TeleRel H M v ρ1 ρ2 t1 p1 p2)
    (ht2 : TeleRel H M v (p1.reverse ++ ρ1) (p2.reverse ++ ρ2) t2 q1 q2) :
    TeleRel H M v ρ1 ρ2 (t1 ++ t2) (p1 ++ q1) (p2 ++ q2) := by
  induction ht1 with
  | nil => exact ht2
  | cons hA hS hx _ ih =>
    refine .cons hA hS hx (ih ?_)
    simpa [List.reverse_cons, List.append_assoc] using ht2

theorem vTelescopeWFB_append {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {U : Nat} {v : Nat → Nat} {Γ t1 t2 : List VExpr}
    (h1 : VTelescopeWFB InBound bud env U v Γ t1)
    (h2 : VTelescopeWFB InBound bud env U v (t1.reverse ++ Γ) t2) :
    VTelescopeWFB InBound bud env U v Γ (t1 ++ t2) := by
  induction h1 with
  | nil => exact h2
  | cons hB hA _ ih =>
    refine .cons hB hA (ih ?_)
    simpa [List.reverse_cons, List.append_assoc] using h2

private theorem addIndTypes_defeqs_eq (decl : VInductDecl) (env : VEnv) :
    (decl.addIndTypes env).defeqs = env.defeqs := by
  unfold VInductDecl.addIndTypes
  generalize decl.types = ts
  induction ts generalizing env with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Any respectful family `X` living in `USetoid (decl.level.eval v)` yields an `EnvModel` of
`decl.addIndTypes env`! -/
theorem envModel_addIndTypes {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (X : Nat → List Nat → List H.Val → List H.Val → H.Val)
    (hX : ∀ (d : Nat) (hd : d < decl.types.length) (us : List Nat) (hlen : us.length = decl.uvars)
      (hok : okInd us),
      let v := fun i => us.getD i 0
      let hlev : InBound (decl.level.eval v) := (hwfb.ok_valid us hlen hok).1
      ∀ (ps1 ps2 idxs1 idxs2 : List H.Val),
        TeleRel H M v [] [] decl.params ps1 ps2 →
        TeleRel H M v ps1.reverse ps2.reverse decl.types[d].indices idxs1 idxs2 →
        H.mem (X d us ps1.reverse idxs1.reverse) (H.car (H.USetoid (decl.level.eval v) hlev)) ∧
        X d us ps1.reverse idxs1.reverse = X d us ps2.reverse idxs2.reverse) :
    EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl X) := by
  have hwf := hwfb.wf
  have hTeleUses : ∀ {Γ tele : List VExpr},
      (∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false) →
      VTelescopeWF env decl.uvars Γ tele →
      ∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false := by
    intro Γ tele hΓ ht
    induction ht with
    | nil => intro _ h; cases h
    | cons hA _ ih =>
      have hAu := (isDefEq_usesOnlyDeclared huses hΓ hA).1
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact hAu
      · exact ih (fun T hT => by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact hAu
          · exact hΓ T hT') B hB'
  have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false := fun A hA =>
    hasIndOcc_of_declared_env hwf
      (hTeleUses (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf A hA)
  have hIdxsNo : ∀ it ∈ decl.types, ∀ A ∈ it.indices, decl.hasIndOcc A = false := fun it hit A hA =>
    hasIndOcc_of_declared_env hwf (hTeleUses (fun T hT =>
      hTeleUses (fun _ h =>
        False.elim (List.not_mem_nil h)) hwf.params_wf T (List.mem_reverse.mp hT))
      (hwf.indices_wf it hit) A hA)
  refine ⟨?_, ?_⟩
  · intro c ci us hc hlen hok
    by_cases hmem : decl.indNames.contains c = true
    · cases hf : decl.findIndIdx c with
      | none => rw [(findIndIdx_none_iff decl c).mp hf] at hmem; cases hmem
      | some d =>
        obtain ⟨hd, hnm⟩ := findIndIdx_some_getElem decl c hf
        subst hnm
        have hlu := addIndTypes_lookup_of_nodup hwf hd
        rw [hlu] at hc; cases hc
        simp only [addIndTypesBudget, hmem, ↓reduceIte] at hok
        obtain ⟨hlev, hpwfb, hiwfb, _⟩ := hwfb.ok_valid us hlen hok
        let it := decl.types[d]
        have hitMem : it ∈ decl.types := List.getElem_mem hd
        have hIndNo : decl.hasIndOcc (decl.indTypeExpr it) = false := by
          unfold VInductDecl.indTypeExpr
          suffices ∀ (ts : List VExpr), (∀ A ∈ ts, decl.hasIndOcc A = false) →
              decl.hasIndOcc (VExpr.foralls ts (.sort decl.level)) = false by
            apply this (decl.params ++ it.indices)
            intro A hA
            rcases List.mem_append.mp hA with h1 | h2
            · exact hParamsNo A h1
            · exact hIdxsNo it hitMem A h2
          intro ts hts
          induction ts with
          | nil => rfl
          | cons A rest ih =>
            simp only [VExpr.foralls, List.foldr_cons, VInductDecl.hasIndOcc, VExpr.hasConst,
              Bool.or_eq_false_iff]
            exact ⟨hts A List.mem_cons_self, ih fun B hB => hts B (List.mem_cons_of_mem A hB)⟩
        dsimp only
        rw [evalExpr_addIndTypesInterp_noOcc _ _ hIndNo]
        simp only [addIndTypesInterp, hf, List.getElem?_eq_getElem hd, VInductDecl.indTypeExpr,
          evalExpr_foralls]
        have hcomb : VTelescopeWFB InBound bud env decl.uvars (fun i => us.getD i 0) []
            (decl.params ++ it.indices) :=
          vTelescopeWFB_append hpwfb (by simpa using hiwfb it hitMem)
        have hsd := curriedLam_sEq_curriedPi (H := H) (M := M) (v := fun i => us.getD i 0)
          (ρ1 := []) (ρ2 := []) (tele := decl.params ++ it.indices)
          (body1 := fun fullRev =>
            X d us (fullRev.drop it.indices.length) (fullRev.take it.indices.length))
          (body2 := fun fullRev =>
            X d us (fullRev.drop it.indices.length) (fullRev.take it.indices.length))
          (ty := fun _ => evalExpr H M (fun i => us.getD i 0) [] (.sort decl.level))
          (fun xs1 xs2 hxs => by
            obtain ⟨p1, p2, q1, q2, rfl, rfl, hp, hq⟩ := TeleRel.split_append hxs
            have hq1len : q1.reverse.length = it.indices.length := by simp [hq.length_left]
            have hq2len : q2.reverse.length = it.indices.length := by simp [hq.length_right]
            have htake1 : ((p1 ++ q1).reverse ++ []).take it.indices.length = q1.reverse := by
              simp [List.reverse_append, hq1len]
            have hdrop1 : ((p1 ++ q1).reverse ++ []).drop it.indices.length = p1.reverse := by
              simp [List.reverse_append, hq1len]
            have htake2 : ((p2 ++ q2).reverse ++ []).take it.indices.length = q2.reverse := by
              simp [List.reverse_append, hq2len]
            have hdrop2 : ((p2 ++ q2).reverse ++ []).drop it.indices.length = p2.reverse := by
              simp [List.reverse_append, hq2len]
            rw [htake1, hdrop1, htake2, hdrop2, evalExpr_sort_inBound H M _ _ decl.level hlev]
            refine ⟨rfl, H.isSetoid_USetoid _ hlev, ?_⟩
            rw [H.sEq_USetoid]
            have hq' : TeleRel H M (fun i =>
              us.getD i 0) p1.reverse p2.reverse it.indices q1 q2 := by
              simpa using hq
            exact hX d hd us hlen hok p1 p2 q1 q2 hp hq')
          (fun i hi xs1 xs2 hxs => hcomb.sound hcl hM i hi .nil hxs)
        exact ⟨hsd.2.1, hsd.2.1.sEq_mem_left hsd.2.2⟩
    · have hno : decl.indNames.contains c = false := by
        cases hc0 : decl.indNames.contains c with
        | false => rfl
        | true => exact False.elim (hmem hc0)
      rw [addIndTypes_lookup_none_of_not_ind hno] at hc
      simp only [addIndTypesBudget, hno, Bool.false_eq_true, ↓reduceIte] at hok
      dsimp only
      rw [evalExpr_addIndTypesInterp_noOcc _ _ (hasIndOcc_of_declared_env hwf (huses.1 c ci hc)),
        addIndTypesInterp_old hno]
      exact hM.consts_ok c ci us hc hlen hok
  · intro df us hdf hlen hok
    have hdf' : env.defeqs df := by rw [addIndTypes_defeqs_eq] at hdf; exact hdf
    have hu := huses.2 df hdf'
    dsimp only
    rw [evalExpr_addIndTypesInterp_noOcc _ _ (hasIndOcc_of_declared_env hwf hu.1),
      evalExpr_addIndTypesInterp_noOcc _ _ (hasIndOcc_of_declared_env hwf hu.2.1),
      evalExpr_addIndTypesInterp_noOcc _ _ (hasIndOcc_of_declared_env hwf hu.2.2)]
    exact hM.defeqs_ok df us hdf' hlen hok

/-! ## 4. `parseValidIndApp`, `parseRecField`, & Total-Setoid `sPi` Collapse -/

theorem getAppFn_apps (f : VExpr) (args : List VExpr) :
    (VExpr.apps f args).getAppFn = f.getAppFn := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem apps_getAppFn_getAppArgs (e : VExpr) :
    VExpr.apps e.getAppFn e.getAppArgs = e := by
  suffices ∀ acc, VExpr.apps e.getAppFn (e.getAppArgsAcc acc) = VExpr.apps e acc from
    this []
  induction e with
  | app f a ihf _ =>
    intro acc
    exact ihf (a :: acc)
  | bvar _ => intro _; rfl
  | sort _ => intro _; rfl
  | const _ _ => intro _; rfl
  | lam _ _ => intro _; rfl
  | forallE _ _ => intro _; rfl

theorem parseValidIndApp_spec {decl : VInductDecl} {depth : Nat} {t : VExpr}
    {j : Nat} {recIdxs : List VExpr}
    (h : decl.parseValidIndApp depth t = some (j, recIdxs)) :
    ∃ (hj : j < decl.types.length),
      t = VExpr.apps (.const decl.types[j].name decl.indLvls)
        (VExpr.bvars decl.numParams depth ++ recIdxs) ∧
      recIdxs.length = decl.types[j].indices.length ∧
      (∀ idx ∈ recIdxs, decl.hasIndOcc idx = false) := by
  unfold VInductDecl.parseValidIndApp at h
  cases hfn : t.getAppFn with
  | const nm ls =>
    rw [hfn] at h
    by_cases hls : ls == decl.indLvls
    · simp only [hls, ↓reduceIte] at h
      cases hidx : decl.findIndIdx nm with
      | none => simp [hidx] at h
      | some j0 =>
        simp only [hidx] at h
        obtain ⟨hj0, hnm0⟩ := findIndIdx_some_getElem decl nm hidx
        simp only [List.getElem?_eq_getElem hj0] at h
        split at h
        · next hcond =>
          injection h with hp
          injection hp with hjEq hrecEq
          subst hjEq; subst hrecEq
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨hlen, htake⟩, hall⟩ := hcond
          refine ⟨hj0, ?_, ?_, hall⟩
          · have hrecon := apps_getAppFn_getAppArgs t
            rw [hfn, beq_iff_eq.mp hls, ← hnm0] at hrecon
            have hsplit : t.getAppArgs = t.getAppArgs.take decl.numParams ++
                t.getAppArgs.drop decl.numParams := (List.take_append_drop _ _).symm
            rw [hsplit, htake] at hrecon
            exact hrecon.symm
          · simp [List.length_drop, hlen]
        · cases h
    · simp [hls] at h
  | bvar _ => rw [hfn] at h; cases h
  | sort _ => rw [hfn] at h; cases h
  | app _ _ => rw [hfn] at h; cases h
  | lam _ _ => rw [hfn] at h; cases h
  | forallE _ _ => rw [hfn] at h; cases h

theorem parseRecFieldAux_spec {decl : VInductDecl} {fi : Nat} :
    ∀ (e : VExpr) (accArgs recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr),
      decl.parseRecFieldAux fi accArgs e = some (recArgs, j, recIdxs) →
      ∃ (tailArgs : List VExpr) (hj : j < decl.types.length),
        recArgs = accArgs ++ tailArgs ∧
        (∀ a ∈ tailArgs, decl.hasIndOcc a = false) ∧
        e = VExpr.foralls tailArgs
          (VExpr.apps (.const decl.types[j].name decl.indLvls)
            (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs)) ∧
        recIdxs.length = decl.types[j].indices.length ∧
        (∀ idx ∈ recIdxs, decl.hasIndOcc idx = false) := by
  intro e
  induction e with
  | forallE dom body _ ihb =>
    intro accArgs recArgs j recIdxs h
    simp only [VInductDecl.parseRecFieldAux] at h
    by_cases hocc : decl.hasIndOcc dom = true
    · simp [hocc] at h
    · have hno : decl.hasIndOcc dom = false := by
        cases h0 : decl.hasIndOcc dom with
        | false => rfl
        | true => exact False.elim (hocc h0)
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨tail, hj, hrec, htailNo, hbody, hlen, hidxNo⟩ :=
        ihb (accArgs ++ [dom]) recArgs j recIdxs h
      refine ⟨dom :: tail, hj, by simpa [List.append_assoc] using hrec, ?_, ?_, hlen, hidxNo⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hno
        · exact htailNo a ha'
      · simp only [VExpr.foralls, List.foldr_cons, hbody]
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
    intro accArgs recArgs j recIdxs h
    unfold VInductDecl.parseRecFieldAux at h
    cases hp : decl.parseValidIndApp (fi + accArgs.length) _ with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      injection h with h1
      injection h1 with hacc h2
      injection h2 with hjEq hidxEq
      subst hacc; subst hjEq; subst hidxEq
      obtain ⟨hj, ht, hlen, hidxNo⟩ := parseValidIndApp_spec hp
      exact ⟨[], hj, (List.append_nil _).symm, (fun _ hm => False.elim (List.not_mem_nil hm)),
        ht, hlen, hidxNo⟩

theorem parseRecField_spec {decl : VInductDecl} {fi : Nat} {e : VExpr}
    {recArgs : List VExpr} {j : Nat} {recIdxs : List VExpr}
    (h : decl.parseRecField fi e = some (recArgs, j, recIdxs)) :
    ∃ (hj : j < decl.types.length),
      (∀ a ∈ recArgs, decl.hasIndOcc a = false) ∧
      e = VExpr.foralls recArgs
        (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs)) ∧
      recIdxs.length = decl.types[j].indices.length ∧
      (∀ idx ∈ recIdxs, decl.hasIndOcc idx = false) := by
  obtain ⟨tail, hj, hrec, hno, he, hlen, hidxNo⟩ := parseRecFieldAux_spec e [] recArgs j recIdxs h
  simp only [List.nil_append] at hrec
  subst hrec
  exact ⟨hj, hno, he, hlen, hidxNo⟩

/-- In any curried product into a total setoid `sTotal W` (with `H.empty ∈ W`), `H.empty` is an
inhabitant and ALL inhabitants are setoid-equivalent! -/
theorem curriedPi_sTotal_all_sEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {W : H.Val} (hW : H.mem W H.UTop) (heW : H.mem H.empty W) :
    ∀ {ρ : List H.Val} {tele : List VExpr},
      (∀ (i : Nat) (hi : i < tele.length) xs1 xs2,
        TeleRel H M v ρ ρ (tele.take i) xs1 xs2 →
        evalExpr H M v (xs1.reverse ++ ρ) tele[i] =
          evalExpr H M v (xs2.reverse ++ ρ) tele[i] ∧
        H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ) tele[i])) →
      let P := curriedPi H M v ρ tele (fun _ => H.sTotal W)
      H.IsSetoid P ∧ H.mem H.empty (H.car P) ∧
      (∀ g1 g2, H.mem g1 (H.car P) → H.mem g2 (H.car P) → H.sEq P g1 g2) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro _
    simp only [curriedPi]
    refine ⟨H.isSetoid_sTotal hW, by simpa [SemHierarchy.sTotal, H.car_mkSetoid] using heW, ?_⟩
    intro g1 g2 h1 h2
    rw [H.sEq_sTotal]
    exact ⟨by simpa [SemHierarchy.sTotal, H.car_mkSetoid] using h1,
      by simpa [SemHierarchy.sTotal, H.car_mkSetoid] using h2⟩
  | cons A rest ih =>
    intro htele
    obtain ⟨_, hAS⟩ := htele 0 (Nat.zero_lt_succ _) [] [] .nil
    change H.IsSetoid (evalExpr H M v ρ A) at hAS
    have hsub : ∀ x, H.mem x (H.car (evalExpr H M v ρ A)) →
        let Px := curriedPi H M v (x :: ρ) rest (fun _ => H.sTotal W)
        H.IsSetoid Px ∧ H.mem H.empty (H.car Px) ∧
        (∀ g1 g2, H.mem g1 (H.car Px) → H.mem g2 (H.car Px) → H.sEq Px g1 g2) := by
      intro x hx
      apply ih
      intro i hi xs1 xs2 hxs
      have h1 := htele (i + 1) (Nat.succ_lt_succ hi) (x :: xs1) (x :: xs2)
        (.cons rfl hAS (hAS.sEq_refl hx) hxs)
      simpa [List.reverse_cons, List.append_assoc] using h1
    have hresp : ∀ x1 x2, H.sEq (evalExpr H M v ρ A) x1 x2 →
        curriedPi H M v (x1 :: ρ) rest (fun _ => H.sTotal W) =
        curriedPi H M v (x2 :: ρ) rest (fun _ => H.sTotal W) := by
      intro x1 x2 hx12
      exact (curriedLam_sEq_curriedPi
        (ρ1 := x1 :: ρ) (ρ2 := x2 :: ρ) (tele := rest)
        (body1 := fun _ => H.empty) (body2 := fun _ => H.empty)
        (ty := fun _ => H.sTotal W)
        (fun _ _ _ => ⟨rfl, H.isSetoid_sTotal hW, H.sEq_sTotal.mpr ⟨heW, heW⟩⟩)
        (fun i hi xs1 xs2 hxs => by
          have h1 := htele (i + 1) (Nat.succ_lt_succ hi) (x1 :: xs1) (x2 :: xs2)
            (.cons rfl hAS hx12 hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)).1
    have hR : H.IsRespFam (evalExpr H M v ρ A)
        (fun x => curriedPi H M v (x :: ρ) rest (fun _ => H.sTotal W)) :=
      ⟨hAS, fun x hx => (hsub x hx).1, hresp⟩
    refine ⟨H.isSetoid_sPi_of_resp hR, ?_, ?_⟩
    · rw [curriedPi, H.mem_car_sPi hR]
      refine ⟨H.mem_rawPi.mpr ⟨fun _ h => False.elim (H.not_mem_empty _ h), fun x hx => ?_⟩,
        fun x y hxy => ?_⟩
      · rw [H.rawApp_empty]; exact (hsub x hx).2.1
      · rw [H.rawApp_empty, H.rawApp_empty]
        exact (hsub x (hAS.sEq_mem_left hxy)).2.2 _ _
          (hsub x (hAS.sEq_mem_left hxy)).2.1 (hsub x (hAS.sEq_mem_left hxy)).2.1
    · intro g1 g2 hg1 hg2
      rw [curriedPi, H.sEq_sPi hR]
      refine ⟨hg1, hg2, fun x hx => ?_⟩
      have h1m := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hg1).1).2 x hx
      have h2m := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hg2).1).2 x hx
      exact (hsub x hx).2.2 _ _ h1m h2m

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
