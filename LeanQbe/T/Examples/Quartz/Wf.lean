/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform

/-!
# Relational PHOAS Parametricity & Well-Formedness (`Quartz.Wf`)

Zero-axiom inductive relational parametricity (`QExprRel`, `QEExprRel`, `QFnsRel`)
establishing PHOAS well-formedness (`QExpr.Wf`, `QEExpr.Wf`, `QFns.Wf`,
`QSeqModule.Wf`) without requiring any parametricity axioms (`<= std3`, in fact
0 axioms for all core `Wf` proofs!).

Also provides:
- Context monotonicity lemmas (`QExprRel.mono`, `QEExprRel.mono`, `QFnsRel.mono`).
- Preservation of `QExprRel`/`QEExprRel`/`QFnsRel` under `rmap`, `unapp0l`,
  `unapp0r`, `unresizesame`, `simplifyForEmit`, and `QEExpr.pack`.
- Automated `quartz_wf` tactic macro closing closedness goals on `QExpr`,
  `QEExpr`, `QFns`, and `QSeqModule`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Variable & Function Relation Contexts -/

/-- Paired PHOAS variable context for relational parametricity. -/
abbrev QVarCtx (var1 var2 : QType → Type) :=
  List (Σ t : QType, var1 t × var2 t)

/-- Paired PHOAS function context for relational parametricity. -/
abbrev QFnCtx (fn1 fn2 : QType → QType → Type) :=
  List (Σ sig : QType × QType, fn1 sig.1 sig.2 × fn2 sig.1 sig.2)

end

public section

/-! ## 2. Inductive Parametricity Relations (`QExprRel`, `QEExprRel`, `QFnsRel`) -/

/-- Two `QExpr`s under different PHOAS `(var, fn)` instantiations are structurally identical
and respect the variable/function bindings in `(Γv, Γf)`. -/
inductive QExprRel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (Γv : QVarCtx var1 var2) (Γf : QFnCtx fn1 fn2) :
    {t : QType} → QExpr var1 fn1 t → QExpr var2 fn2 t → Prop where
  | const {t : QType} (c : t.interp) :
      QExprRel Γv Γf (.const c) (.const c)
  | var {t : QType} {x1 : var1 t} {x2 : var2 t}
      (h : (⟨t, (x1, x2)⟩ : Σ t, var1 t × var2 t) ∈ Γv) :
      QExprRel Γv Γf (.var x1) (.var x2)
  | get {t : QType} (p : QPath)
      {r1 : QExpr var1 fn1 (p.plug t)} {r2 : QExpr var2 fn2 (p.plug t)}
      {i1 : QExpr var1 fn1 p.indices} {i2 : QExpr var2 fn2 p.indices}
      (hr : QExprRel Γv Γf r1 r2) (hi : QExprRel Γv Γf i1 i2) :
      QExprRel Γv Γf (.get p r1 i1) (.get p r2 i2)
  | unop {t1 t : QType} (op : QUnop t1 t)
      {e1 : QExpr var1 fn1 t1} {e2 : QExpr var2 fn2 t1}
      (he : QExprRel Γv Γf e1 e2) :
      QExprRel Γv Γf (.unop op e1) (.unop op e2)
  | binop {t1 t2 t : QType} (op : QBinop t1 t2 t)
      {a1 : QExpr var1 fn1 t1} {a2 : QExpr var2 fn2 t1}
      {b1 : QExpr var1 fn1 t2} {b2 : QExpr var2 fn2 t2}
      (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
      QExprRel Γv Γf (.binop op a1 b1) (.binop op a2 b2)
  | ite {t : QType}
      {c1 : QExpr var1 fn1 .bool} {c2 : QExpr var2 fn2 .bool}
      {a1 : QExpr var1 fn1 t} {a2 : QExpr var2 fn2 t}
      {b1 : QExpr var1 fn1 t} {b2 : QExpr var2 fn2 t}
      (hc : QExprRel Γv Γf c1 c2)
      (ha : QExprRel Γv Γf a1 a2)
      (hb : QExprRel Γv Γf b1 b2) :
      QExprRel Γv Γf (.ite c1 a1 b1) (.ite c2 a2 b2)
  | call {a t : QType} {f1 : fn1 a t} {f2 : fn2 a t}
      {e1 : QExpr var1 fn1 a} {e2 : QExpr var2 fn2 a}
      (hf : (⟨(a, t), (f1, f2)⟩ : Σ sig : QType × QType, fn1 sig.1 sig.2 × fn2 sig.1 sig.2) ∈ Γf)
      (he : QExprRel Γv Γf e1 e2) :
      QExprRel Γv Γf (.call f1 e1) (.call f2 e2)

/-- Relational parametricity on `QEExpr`. -/
inductive QEExprRel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type} :
    QVarCtx var1 var2 → QFnCtx fn1 fn2 →
    {t : QType} → QEExpr var1 fn1 t → QEExpr var2 fn2 t → Prop where
  | ret {Γv Γf} {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
      (he : QExprRel Γv Γf e1 e2) :
      QEExprRel Γv Γf (.ret e1) (.ret e2)
  | letE {Γv Γf} (h : String) {tx t : QType}
      {a1 : QExpr var1 fn1 tx} {a2 : QExpr var2 fn2 tx}
      {b1 : var1 tx → QEExpr var1 fn1 t} {b2 : var2 tx → QEExpr var2 fn2 t}
      (ha : QExprRel Γv Γf a1 a2)
      (hb : ∀ (x1 : var1 tx) (x2 : var2 tx),
              QEExprRel (⟨tx, (x1, x2)⟩ :: Γv) Γf (b1 x1) (b2 x2)) :
      QEExprRel Γv Γf (.letE h a1 b1) (.letE h a2 b2)
  | bind {Γv Γf} (h : String) {tx t : QType}
      {a1 : QEExpr var1 fn1 tx} {a2 : QEExpr var2 fn2 tx}
      {b1 : var1 tx → QEExpr var1 fn1 t} {b2 : var2 tx → QEExpr var2 fn2 t}
      (ha : QEExprRel Γv Γf a1 a2)
      (hb : ∀ (x1 : var1 tx) (x2 : var2 tx),
              QEExprRel (⟨tx, (x1, x2)⟩ :: Γv) Γf (b1 x1) (b2 x2)) :
      QEExprRel Γv Γf (.bind h a1 b1) (.bind h a2 b2)
  | ite {Γv Γf} {t : QType}
      {c1 : QExpr var1 fn1 .bool} {c2 : QExpr var2 fn2 .bool}
      {a1 : QEExpr var1 fn1 t} {a2 : QEExpr var2 fn2 t}
      {b1 : QEExpr var1 fn1 t} {b2 : QEExpr var2 fn2 t}
      (hc : QExprRel Γv Γf c1 c2)
      (ha : QEExprRel Γv Γf a1 a2)
      (hb : QEExprRel Γv Γf b1 b2) :
      QEExprRel Γv Γf (.ite c1 a1 b1) (.ite c2 a2 b2)
  | case {Γv Γf} {l r t : QType}
      {s1 : QExpr var1 fn1 (.either l r)} {s2 : QExpr var2 fn2 (.either l r)}
      {onL1 : var1 l → QEExpr var1 fn1 t} {onL2 : var2 l → QEExpr var2 fn2 t}
      {onR1 : var1 r → QEExpr var1 fn1 t} {onR2 : var2 r → QEExpr var2 fn2 t}
      (hs : QExprRel Γv Γf s1 s2)
      (hL : ∀ (x1 : var1 l) (x2 : var2 l),
              QEExprRel (⟨l, (x1, x2)⟩ :: Γv) Γf (onL1 x1) (onL2 x2))
      (hR : ∀ (x1 : var1 r) (x2 : var2 r),
              QEExprRel (⟨r, (x1, x2)⟩ :: Γv) Γf (onR1 x1) (onR2 x2)) :
      QEExprRel Γv Γf (.case s1 onL1 onR1) (.case s2 onL2 onR2)
  | upd {Γv Γf} {t : QType} (p : QPath)
      {i1 : QExpr var1 fn1 p.indices} {i2 : QExpr var2 fn2 p.indices}
      {s1 : QExpr var1 fn1 (p.plug t)} {s2 : QExpr var2 fn2 (p.plug t)}
      {v1 : QExpr var1 fn1 t} {v2 : QExpr var2 fn2 t}
      (hi : QExprRel Γv Γf i1 i2)
      (hs : QExprRel Γv Γf s1 s2)
      (hv : QExprRel Γv Γf v1 v2) :
      QEExprRel Γv Γf (.upd p i1 s1 v1) (.upd p i2 s2 v2)

/-- Relational parametricity on `QFns`. -/
inductive QFnsRel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type} :
    QFnCtx fn1 fn2 → {a b : QType} →
    QFns var1 fn1 a b → QFns var2 fn2 a b → Prop where
  | letFn {Γf} {fa fb a b : QType} (fnH argH : String)
      {body1 : var1 fa → QEExpr var1 fn1 fb} {body2 : var2 fa → QEExpr var2 fn2 fb}
      {cont1 : fn1 fa fb → QFns var1 fn1 a b} {cont2 : fn2 fa fb → QFns var2 fn2 a b}
      (hbody : ∀ (x1 : var1 fa) (x2 : var2 fa),
                 QEExprRel [⟨fa, (x1, x2)⟩] Γf (body1 x1) (body2 x2))
      (hcont : ∀ (f1 : fn1 fa fb) (f2 : fn2 fa fb),
                 QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (cont1 f1) (cont2 f2)) :
      QFnsRel Γf (.letFn fnH argH body1 cont1) (.letFn fnH argH body2 cont2)
  | retFn {Γf} {a b : QType} (fnH argH : String)
      {body1 : var1 a → QEExpr var1 fn1 b} {body2 : var2 a → QEExpr var2 fn2 b}
      (hbody : ∀ (x1 : var1 a) (x2 : var2 a),
                 QEExprRel [⟨a, (x1, x2)⟩] Γf (body1 x1) (body2 x2)) :
      QFnsRel Γf (.retFn fnH argH body1) (.retFn fnH argH body2)

end

@[expose] public section

/-! ## 3. Closed PHOAS Well-Formedness Predicates -/

/-- Closed PHOAS well-formedness of a polymorphic `QExpr`. -/
def QExpr.Wf {t : QType} (e : ∀ var fn, QExpr var fn t) : Prop :=
  ∀ var1 var2 fn1 fn2, QExprRel [] [] (e var1 fn1) (e var2 fn2)

/-- Closed PHOAS well-formedness of a polymorphic `QEExpr`. -/
def QEExpr.Wf {t : QType} (e : ∀ var fn, QEExpr var fn t) : Prop :=
  ∀ var1 var2 fn1 fn2, QEExprRel [] [] (e var1 fn1) (e var2 fn2)

/-- Closed PHOAS well-formedness of a polymorphic `QFns` package. -/
def QFns.Wf {a b : QType} (fs : ∀ var fn, QFns var fn a b) : Prop :=
  ∀ var1 var2 fn1 fn2, QFnsRel [] (fs var1 fn1) (fs var2 fn2)

/-- Closed PHOAS well-formedness of a `QSeqModule` (step function and all safety predicates). -/
def QSeqModule.Wf {In State Out : QType} (m : QSeqModule In State Out) : Prop :=
  QFns.Wf m.step ∧ ∀ b ∈ m.bads, QFns.Wf b

end

/-! ## 4. Monotonicity & Transform Preservation Lemmas (`<= std3`) -/

public section

private theorem mem_cons_mono {α : Type} {Γ Γ' : List α} (h : ∀ p, p ∈ Γ → p ∈ Γ') (x : α) :
    ∀ p, p ∈ x :: Γ → p ∈ x :: Γ' := by
  intro p hp
  cases hp with
  | head => exact .head _
  | tail _ hp' => exact .tail _ (h _ hp')

theorem QExprRel.mono {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv Γv' : QVarCtx var1 var2} {Γf Γf' : QFnCtx fn1 fn2}
    (hv : ∀ p, p ∈ Γv → p ∈ Γv') (hf : ∀ p, p ∈ Γf → p ∈ Γf')
    {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (h : QExprRel Γv Γf e1 e2) : QExprRel Γv' Γf' e1 e2 := by
  induction h with
  | const c => exact .const c
  | var hmem => exact .var (hv _ hmem)
  | get p _ _ ihr ihi => exact .get p ihr ihi
  | unop op _ ihe => exact .unop op ihe
  | binop op _ _ iha ihb => exact .binop op iha ihb
  | ite _ _ _ ihc iha ihb => exact .ite ihc iha ihb
  | call hmem _ ihe => exact .call (hf _ hmem) ihe

theorem QEExprRel.mono {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv Γv' : QVarCtx var1 var2} {Γf Γf' : QFnCtx fn1 fn2}
    {t : QType} {e1 : QEExpr var1 fn1 t} {e2 : QEExpr var2 fn2 t}
    (h : QEExprRel Γv Γf e1 e2)
    (hv : ∀ p, p ∈ Γv → p ∈ Γv') (hf : ∀ p, p ∈ Γf → p ∈ Γf') :
    QEExprRel Γv' Γf' e1 e2 := by
  induction h generalizing Γv' Γf' with
  | ret he => exact .ret (he.mono hv hf)
  | letE nm ha _ ihb =>
      exact .letE nm (ha.mono hv hf) fun _ _ => ihb _ _ (mem_cons_mono hv _) hf
  | bind nm _ _ iha ihb =>
      exact .bind nm (iha hv hf) fun _ _ => ihb _ _ (mem_cons_mono hv _) hf
  | ite hc _ _ iha ihb => exact .ite (hc.mono hv hf) (iha hv hf) (ihb hv hf)
  | case hs _ _ ihL ihR =>
      exact .case (hs.mono hv hf) (fun _ _ => ihL _ _ (mem_cons_mono hv _) hf)
        (fun _ _ => ihR _ _ (mem_cons_mono hv _) hf)
  | upd p hi hs hv' => exact .upd p (hi.mono hv hf) (hs.mono hv hf) (hv'.mono hv hf)

theorem QFnsRel.mono {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf Γf' : QFnCtx fn1 fn2} {a b : QType}
    {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b}
    (h : QFnsRel Γf fs1 fs2) (hf : ∀ p, p ∈ Γf → p ∈ Γf') :
    QFnsRel Γf' fs1 fs2 := by
  induction h generalizing Γf' with
  | letFn fnH argH hbody _ ihcont =>
      exact .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ hp => hp) hf)
        fun _ _ => ihcont _ _ (mem_cons_mono hf _)
  | retFn fnH argH hbody =>
      exact .retFn fnH argH fun x1 x2 => (hbody x1 x2).mono (fun _ hp => hp) hf

/-- Modular `QFnsRel` preservation for `bindQFns` under context weakening. -/
theorem QFnsRel.bindWeak {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γs Γf : QFnCtx fn1 fn2} {fa fb a b : QType}
    {s1 : QFns var1 fn1 fa fb} {s2 : QFns var2 fn2 fa fb}
    (hs : QFnsRel Γs s1 s2)
    (hsub : ∀ p, p ∈ Γs → p ∈ Γf)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (bindQFns s1 c1) (bindQFns s2 c2) := by
  induction hs generalizing Γf with
  | letFn fnH argH hbody _ ih =>
    refine .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ h => h) hsub) ?_
    intro f1 f2
    refine ih f1 f2 (fun p hp => ?_) (fun g1 g2 => ?_)
    · cases hp with
      | head => exact .head _
      | tail _ hp' => exact .tail _ (hsub _ hp')
    · exact (hc g1 g2).mono (fun q hq => by
        cases hq with
        | head => exact .head _
        | tail _ hq' => exact .tail _ (.tail _ hq'))
  | retFn fnH argH hbody =>
    exact .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ h => h) hsub) hc

/-- Convenience corollary for closed child modules (`QFns.Wf`). -/
theorem QFnsRel.bindClosed {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {fa fb a b : QType}
    {sub : ∀ var fn, QFns var fn fa fb} (hsub : QFns.Wf sub)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (bindQFns (sub var1 fn1) c1) (bindQFns (sub var2 fn2) c2) :=
  QFnsRel.bindWeak (hsub var1 var2 fn1 fn2) (fun _ h => absurd h (List.not_mem_nil)) hc

/-! ### Preservation of Relational Parametricity Under AST Rewrites & `QEExpr.pack` -/

theorem QExprRel.rmap {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (f1 : ∀ {t : QType}, QExpr var1 fn1 t → QExpr var1 fn1 t)
    (f2 : ∀ {t : QType}, QExpr var2 fn2 t → QExpr var2 fn2 t)
    (Γv : QVarCtx var1 var2) (Γf : QFnCtx fn1 fn2)
    (hf : ∀ {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t},
      QExprRel Γv Γf e1 e2 → QExprRel Γv Γf (f1 e1) (f2 e2))
    {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (h : QExprRel Γv Γf e1 e2) :
    QExprRel Γv Γf (QExpr.rmap f1 e1) (QExpr.rmap f2 e2) := by
  induction h with
  | const c => rw [QExpr.rmap_const, QExpr.rmap_const]; exact hf (.const c)
  | var hm => rw [QExpr.rmap_var, QExpr.rmap_var]; exact hf (.var hm)
  | get p _ _ ihr ihi => rw [QExpr.rmap_get, QExpr.rmap_get]; exact hf (.get p ihr ihi)
  | unop op _ ihe => rw [QExpr.rmap_unop, QExpr.rmap_unop]; exact hf (.unop op ihe)
  | binop op _ _ iha ihb => rw [QExpr.rmap_binop, QExpr.rmap_binop]; exact hf (.binop op iha ihb)
  | ite _ _ _ ihc iha ihb => rw [QExpr.rmap_ite, QExpr.rmap_ite]; exact hf (.ite ihc iha ihb)
  | call hm _ ihe => rw [QExpr.rmap_call, QExpr.rmap_call]; exact hf (.call hm ihe)

theorem QEExprRel.rmap {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (fe1 : ∀ {t : QType}, QExpr var1 fn1 t → QExpr var1 fn1 t)
    (fe2 : ∀ {t : QType}, QExpr var2 fn2 t → QExpr var2 fn2 t)
    (fee1 : ∀ {t : QType}, QEExpr var1 fn1 t → QEExpr var1 fn1 t)
    (fee2 : ∀ {t : QType}, QEExpr var2 fn2 t → QEExpr var2 fn2 t)
    (hfe : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t},
      QExprRel Γv Γf e1 e2 → QExprRel Γv Γf (fe1 e1) (fe2 e2))
    (hfee : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      {t : QType} {e1 : QEExpr var1 fn1 t} {e2 : QEExpr var2 fn2 t},
      QEExprRel Γv Γf e1 e2 → QEExprRel Γv Γf (fee1 e1) (fee2 e2))
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {t : QType} {e1 : QEExpr var1 fn1 t} {e2 : QEExpr var2 fn2 t}
    (h : QEExprRel Γv Γf e1 e2) :
    QEExprRel Γv Γf (QEExpr.rmap fe1 fee1 e1) (QEExpr.rmap fe2 fee2 e2) := by
  induction h with
  | ret he => rw [QEExpr.rmap_ret, QEExpr.rmap_ret]; exact hfee (.ret (he.rmap fe1 fe2 _ _ hfe))
  | letE nm ha _ ihb =>
      rw [QEExpr.rmap_letE, QEExpr.rmap_letE]
      exact hfee (.letE nm (ha.rmap fe1 fe2 _ _ hfe) ihb)
  | bind nm _ _ iha ihb =>
      rw [QEExpr.rmap_bind, QEExpr.rmap_bind]; exact hfee (.bind nm iha ihb)
  | ite hc _ _ iha ihb =>
      rw [QEExpr.rmap_ite, QEExpr.rmap_ite]; exact hfee (.ite (hc.rmap fe1 fe2 _ _ hfe) iha ihb)
  | case hs _ _ ihL ihR =>
      rw [QEExpr.rmap_case, QEExpr.rmap_case]
      exact hfee (.case (hs.rmap fe1 fe2 _ _ hfe) ihL ihR)
  | upd p hi hs hv =>
      rw [QEExpr.rmap_upd, QEExpr.rmap_upd]
      exact hfee (.upd p (hi.rmap fe1 fe2 _ _ hfe)
        (hs.rmap fe1 fe2 _ _ hfe) (hv.rmap fe1 fe2 _ _ hfe))

theorem QFnsRel.rmap {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (fe1 : ∀ {t : QType}, QExpr var1 fn1 t → QExpr var1 fn1 t)
    (fe2 : ∀ {t : QType}, QExpr var2 fn2 t → QExpr var2 fn2 t)
    (fee1 : ∀ {t : QType}, QEExpr var1 fn1 t → QEExpr var1 fn1 t)
    (fee2 : ∀ {t : QType}, QEExpr var2 fn2 t → QEExpr var2 fn2 t)
    (ffns1 : ∀ {a b : QType}, QFns var1 fn1 a b → QFns var1 fn1 a b)
    (ffns2 : ∀ {a b : QType}, QFns var2 fn2 a b → QFns var2 fn2 a b)
    (hfe : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t},
      QExprRel Γv Γf e1 e2 → QExprRel Γv Γf (fe1 e1) (fe2 e2))
    (hfee : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      {t : QType} {e1 : QEExpr var1 fn1 t} {e2 : QEExpr var2 fn2 t},
      QEExprRel Γv Γf e1 e2 → QEExprRel Γv Γf (fee1 e1) (fee2 e2))
    (hffns : ∀ {Γf : QFnCtx fn1 fn2} {a b : QType}
      {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b},
      QFnsRel Γf fs1 fs2 → QFnsRel Γf (ffns1 fs1) (ffns2 fs2))
    {Γf : QFnCtx fn1 fn2} {a b : QType}
    {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b}
    (h : QFnsRel Γf fs1 fs2) :
    QFnsRel Γf (QFns.rmap fe1 fee1 ffns1 fs1) (QFns.rmap fe2 fee2 ffns2 fs2) := by
  induction h with
  | letFn fnH argH hbody _ ihcont =>
      rw [QFns.rmap_letFn, QFns.rmap_letFn]
      exact hffns (.letFn fnH argH
        (fun x1 x2 => (hbody x1 x2).rmap fe1 fe2 fee1 fee2 hfe hfee) ihcont)
  | retFn fnH argH hbody =>
      rw [QFns.rmap_retFn, QFns.rmap_retFn]
      exact hffns (.retFn fnH argH
        (fun x1 x2 => (hbody x1 x2).rmap fe1 fe2 fee1 fee2 hfe hfee))

theorem QExprRel.unapp0l {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (h : QExprRel Γv Γf e1 e2) :
    QExprRel Γv Γf (QExpr.unapp0l e1) (QExpr.unapp0l e2) := by
  cases h with
  | binop op ha hb =>
      exact QExpr.unapp0l_binop_elim (P := QExprRel Γv Γf) op
        (fun h2 ht => by subst h2; subst ht; exact .unop _ hb) (.binop op ha hb)
  | _ => constructor <;> assumption

theorem QExprRel.unapp0r {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (h : QExprRel Γv Γf e1 e2) :
    QExprRel Γv Γf (QExpr.unapp0r e1) (QExpr.unapp0r e2) := by
  cases h with
  | binop op ha hb =>
      exact QExpr.unapp0r_binop_elim (P := QExprRel Γv Γf) op
        (fun h1 ht => by subst h1; subst ht; exact .unop _ ha) (.binop op ha hb)
  | _ => constructor <;> assumption

theorem QExprRel.unresizesame {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {t : QType} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (h : QExprRel Γv Γf e1 e2) :
    QExprRel Γv Γf (QExpr.unresizesame e1) (QExpr.unresizesame e2) := by
  cases h with
  | unop op he =>
      exact QExpr.unresizesame_unop_elim (P := QExprRel Γv Γf) op
        (fun heq => by subst heq; exact he) (.unop op he)
  | _ => constructor <;> assumption

theorem QFns.wf_simplifyForEmit {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) :
    QFns.Wf (fun var fn => QFns.simplifyForEmit (fs var fn)) := fun var1 var2 fn1 fn2 => by
  dsimp only
  rw [QFns.simplifyForEmit_eq, QFns.simplifyForEmit_eq]
  exact (hwf var1 var2 fn1 fn2).rmap _ _ _ _ _ _
    (fun h => h.unapp0r.unapp0l.unresizesame) (fun h => h) (fun h => h)

private theorem QExprRel.castBits {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} {w1 w2 : Nat} (heq : w1 = w2)
    {e1 : QExpr var1 fn1 (.bits w1)} {e2 : QExpr var2 fn2 (.bits w1)}
    (h : QExprRel Γv Γf e1 e2) :
    QExprRel Γv Γf (QExpr.castBits heq e1) (QExpr.castBits heq e2) := by subst heq; exact h

private theorem QExprRel.castStruct {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} {name : String} {fs1 fs2 : QStruct}
    (heq : fs1 = fs2)
    {e1 : QExpr var1 fn1 (.struct name fs1)} {e2 : QExpr var2 fn2 (.struct name fs1)}
    (h : QExprRel Γv Γf e1 e2) :
    QExprRel Γv Γf (QExpr.castStruct heq e1) (QExpr.castStruct heq e2) := by subst heq; exact h

private theorem QEExprRel.packArrayWith {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {t : QType}
    (p1 : QExpr var1 fn1 t → QEExpr var1 fn1 (.bits t.size))
    (p2 : QExpr var2 fn2 t → QEExpr var2 fn2 (.bits t.size))
    (hp : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t},
      QExprRel Γv Γf e1 e2 → QEExprRel Γv Γf (p1 e1) (p2 e2))
    (n : Nat) {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {e1 : QExpr var1 fn1 (.array t n)} {e2 : QExpr var2 fn2 (.array t n)}
    (he : QExprRel Γv Γf e1 e2) :
    ∀ (off k : Nat),
      QEExprRel Γv Γf
        (QEExpr.packArrayWith p1 n e1 off k) (QEExpr.packArrayWith p2 n e2 off k) := by
  intro off k
  induction k generalizing off Γv with
  | zero => exact .ret (.const (t := .unit) 0#0)
  | succ k' ih =>
      exact .bind "elem_packed"
        (hp (.get (.array n .hole (QType.indexWidth n)) he
          (.const (t := .pair (.bits (QType.indexWidth n)) .unit) _))) fun _ _ =>
      .bind "rest_packed"
        (ih (he.mono (fun _ h => .tail _ h) (fun _ h => h)) (off + 1)) fun _ _ =>
      .ret (QExprRel.castBits _ (.binop .app (.var (.tail _ (.head _))) (.var (.head _))))

mutual
  private theorem pack_rel_aux {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
      {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} :
      (t : QType) → {e1 : QExpr var1 fn1 t} → {e2 : QExpr var2 fn2 t} →
      QExprRel Γv Γf e1 e2 → QEExprRel Γv Γf (QEExpr.pack t e1) (QEExpr.pack t e2)
    | .bits _, _, _, he => .ret he
    | .pair a b, _, _, he =>
        .bind "fst_packed"
          (pack_rel_aux a (.get (.pairL .hole b) he (.const (t := .unit) 0#0))) fun _ _ =>
        .bind "snd_packed"
          (pack_rel_aux b (.get (.pairR a .hole)
            (he.mono (fun _ h => .tail _ h) (fun _ h => h)) (.const (t := .unit) 0#0))) fun _ _ =>
        .ret (QExprRel.castBits _ (.binop .app (.var (.head _)) (.var (.tail _ (.head _)))))
    | .either l r, _, _, he =>
        .case he
          (fun _ _ => .bind "l_packed" (pack_rel_aux l (.var (.head _))) fun _ _ =>
            .ret (QExprRel.castBits _
              (.binop .app (.unop (.resize false) (.var (.head _))) (.const (t := .bool) 0#1))))
          (fun _ _ => .bind "r_packed" (pack_rel_aux r (.var (.head _))) fun _ _ =>
            .ret (QExprRel.castBits _
              (.binop .app (.unop (.resize false) (.var (.head _))) (.const (t := .bool) 1#1))))
    | .struct name fs, _, _, he => packStruct_rel_aux name [] fs he
    | .array t n, _, _, he =>
        QEExprRel.packArrayWith (QEExpr.pack t) (QEExpr.pack t) (fun h => pack_rel_aux t h)
          n he 0 n
  termination_by structural t => t

  private theorem packStruct_rel_aux {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
      {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      (name : String) (l : QStruct) :
      (r : QStruct) →
      {e1 : QExpr var1 fn1 (.struct name (l ++ r))} →
      {e2 : QExpr var2 fn2 (.struct name (l ++ r))} →
      QExprRel Γv Γf e1 e2 →
      QEExprRel Γv Γf (QEExpr.packStruct name l r e1) (QEExpr.packStruct name l r e2)
    | [], _, _, _ => .ret (.const (t := .unit) 0#0)
    | (n, t) :: fs', _, _, he =>
        .bind "f_packed"
          (pack_rel_aux t (.get (.struct name l n .hole fs') he (.const (t := .unit) 0#0)))
          fun _ _ =>
        .bind "fs_packed"
          (packStruct_rel_aux name (l ++ [(n, t)]) fs'
            (QExprRel.castStruct _ (he.mono (fun _ h => .tail _ h) (fun _ h => h)))) fun _ _ =>
        .ret (QExprRel.castBits _ (.binop .app (.var (.head _)) (.var (.tail _ (.head _)))))
  termination_by structural r => r
end

theorem QEExprRel.pack {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    (t : QType) {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (h : QExprRel Γv Γf e1 e2) : QEExprRel Γv Γf (QEExpr.pack t e1) (QEExpr.pack t e2) :=
  pack_rel_aux t h

theorem QEExprRel.packStruct {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    (name : String) (l r : QStruct)
    {e1 : QExpr var1 fn1 (.struct name (l ++ r))}
    {e2 : QExpr var2 fn2 (.struct name (l ++ r))}
    (h : QExprRel Γv Γf e1 e2) :
    QEExprRel Γv Γf (QEExpr.packStruct name l r e1) (QEExpr.packStruct name l r e2) :=
  packStruct_rel_aux name l r h

/-! ## 5. Automated PHOAS Well-Formedness Tactic (`quartz_wf`) -/

/-- Empty bad-predicate list well-formedness helper for `quartz_wf`. -/
theorem QSeqModule.wf_bads_nil {In State : QType} :
    ∀ b ∈ ([] : List (∀ var fn, QFns var fn (.pair State In) .bool)), QFns.Wf b :=
  fun _ h => absurd h List.not_mem_nil

/-- Cons bad-predicate list well-formedness helper for `quartz_wf`. -/
theorem QSeqModule.wf_bads_cons {In State : QType}
    {b0 : ∀ var fn, QFns var fn (.pair State In) .bool}
    {bs : List (∀ var fn, QFns var fn (.pair State In) .bool)}
    (h0 : QFns.Wf b0) (hs : ∀ b ∈ bs, QFns.Wf b) :
    ∀ b ∈ b0 :: bs, QFns.Wf b := by
  intro b hb
  cases hb with
  | head => exact h0
  | tail _ hb' => exact hs _ hb'

/-- Core syntax-directed PHOAS parametricity solver for `QExprRel`/`QEExprRel`/`QFnsRel`. -/
macro "quartz_wf_core" : tactic =>
  `(tactic|
    repeat
      first
      | intro _ _
      | apply QFnsRel.letFn
      | apply QFnsRel.retFn
      | apply QEExprRel.ret
      | apply QEExprRel.letE
      | apply QEExprRel.bind
      | apply QEExprRel.ite
      | apply QEExprRel.case
      | apply QEExprRel.upd
      | apply QExprRel.const
      | apply QExprRel.var
      | apply QExprRel.get
      | apply QExprRel.unop
      | apply QExprRel.binop
      | apply QExprRel.ite
      | apply QExprRel.call
      | apply List.Mem.head
      | apply List.Mem.tail)

/-- Automated tactic closing `QExpr.Wf`, `QEExpr.Wf`, `QFns.Wf`, and `QSeqModule.Wf` goals. -/
macro "quartz_wf" : tactic =>
  `(tactic|
    first
    | (refine ⟨by quartz_wf_core, ?_⟩;
       repeat
         first
         | exact QSeqModule.wf_bads_nil
         | refine QSeqModule.wf_bads_cons (by quartz_wf_core) ?_)
    | quartz_wf_core)

end

end LeanQbe.T.Examples.Quartz
