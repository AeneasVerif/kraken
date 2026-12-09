/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Wf

/-!
# O(1)-Term PHOAS Well-Formedness via Flat De Bruijn Roundtrip (`Quartz.DbWf`)

Proves PHOAS relational parametricity (`QExpr.Wf`, `QEExpr.Wf`, `QFns.Wf`, `QFnsRel`) with
**O(1)-size proof terms** (eliminating `O(N · D)` `QExprRel`/`QEExprRel` proof trees in `.olean`s)
and **zero metaprogramming / zero custom axioms** (`<= std3`):

1. A polymorphic PHOAS term `fs : ∀ var fn, QFns var fn a b` is flattened into a first-order
   de Bruijn AST `FlatQFns a b` by instantiating `var := fun _ => Nat` (de Bruijn levels) and
   `fn := fun _ _ => Nat`.
2. `FlatQFns.toPhoas` reconstructs a PHOAS `QFns var fn a b` from any typed environment `Γf`.
3. `FlatQFns.toPhoas_rel` proves once and for all that **every** reconstructed `FlatQFns` is
   parametrically well-formed (`QFnsRel`).
4. Therefore, any PHOAS term that definitionally roundtrips through `FlatQFns.ofPhoas` and
   `FlatQFns.toPhoas` (`fun _ _ => rfl`) is automatically well-formed (`QFns.wf_of_roundtrip`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. First-Order De Bruijn AST (`FlatQExpr`, `FlatQEExpr`, `FlatQFns`) -/

/-- First-order de Bruijn expression indexed by Quartz result type `t`. -/
inductive FlatQExpr : QType → Type where
  | const {t : QType} (c : t.interp) : FlatQExpr t
  | var   (t : QType) (idx : Nat) : FlatQExpr t
  | get   {t : QType} (p : QPath) (r : FlatQExpr (p.plug t)) (i : FlatQExpr p.indices) :
      FlatQExpr t
  | unop  {t1 t : QType} (op : QUnop t1 t) (e : FlatQExpr t1) : FlatQExpr t
  | binop {t1 t2 t : QType} (op : QBinop t1 t2 t) (a : FlatQExpr t1) (b : FlatQExpr t2) :
      FlatQExpr t
  | ite   {t : QType} (c : FlatQExpr .bool) (a b : FlatQExpr t) : FlatQExpr t
  | call  {a t : QType} (fidx : Nat) (e : FlatQExpr a) : FlatQExpr t

/-- First-order de Bruijn extended expression (`letE`, `bind`, `ite`, `case`, `upd`). -/
inductive FlatQEExpr : QType → Type where
  | ret  {t : QType} (e : FlatQExpr t) : FlatQEExpr t
  | letE (h : String) {tx t : QType} (a : FlatQExpr tx) (body : FlatQEExpr t) : FlatQEExpr t
  | bind (h : String) {tx t : QType} (a : FlatQEExpr tx) (body : FlatQEExpr t) : FlatQEExpr t
  | ite  {t : QType} (c : FlatQExpr .bool) (a b : FlatQEExpr t) : FlatQEExpr t
  | case {l r t : QType} (s : FlatQExpr (.either l r))
      (onL : FlatQEExpr t) (onR : FlatQEExpr t) : FlatQEExpr t
  | upd  {t : QType} (p : QPath) (i : FlatQExpr p.indices)
      (s : FlatQExpr (p.plug t)) (v : FlatQExpr t) : FlatQEExpr (p.plug t)

/-- First-order de Bruijn function telescope (`letFn`, `retFn`). -/
inductive FlatQFns : QType → QType → Type where
  | letFn {fa fb a b : QType} (fnH argH : String)
      (body : FlatQEExpr fb) (cont : FlatQFns a b) : FlatQFns a b
  | retFn {a b : QType} (fnH argH : String) (body : FlatQEExpr b) : FlatQFns a b

/-! ## 2. Flattening PHOAS → De Bruijn (`ofPhoas`) -/

/-- Level-instantiated PHOAS variable representation (`Nat` de Bruijn level). -/
abbrev QLevelVar (_t : QType) : Type := Nat

/-- Level-instantiated PHOAS function representation (`Nat` function de Bruijn level). -/
abbrev QLevelFn (_a _b : QType) : Type := Nat

/-- Flatten a level-instantiated `QExpr` at current variable depth `vd` and function depth `fd`. -/
def FlatQExpr.ofPhoas (vd fd : Nat) : {t : QType} → QExpr QLevelVar QLevelFn t → FlatQExpr t
  | _, .const c => .const c
  | t, .var lvl => .var t (vd - 1 - lvl)
  | _, .get p r i => .get p (ofPhoas vd fd r) (ofPhoas vd fd i)
  | _, .unop op e => .unop op (ofPhoas vd fd e)
  | _, .binop op a b => .binop op (ofPhoas vd fd a) (ofPhoas vd fd b)
  | _, .ite c a b => .ite (ofPhoas vd fd c) (ofPhoas vd fd a) (ofPhoas vd fd b)
  | _, .call flvl e => .call (fd - 1 - flvl) (ofPhoas vd fd e)

/-- Flatten a level-instantiated `QEExpr` at variable depth `vd` and function depth `fd`. -/
def FlatQEExpr.ofPhoas (vd fd : Nat) : {t : QType} → QEExpr QLevelVar QLevelFn t → FlatQEExpr t
  | _, .ret e => .ret (FlatQExpr.ofPhoas vd fd e)
  | _, .letE h a b => .letE h (FlatQExpr.ofPhoas vd fd a) (ofPhoas (vd + 1) fd (b vd))
  | _, .bind h a b => .bind h (ofPhoas vd fd a) (ofPhoas (vd + 1) fd (b vd))
  | _, .ite c a b => .ite (FlatQExpr.ofPhoas vd fd c) (ofPhoas vd fd a) (ofPhoas vd fd b)
  | _, .case s onL onR =>
      .case (FlatQExpr.ofPhoas vd fd s) (ofPhoas (vd + 1) fd (onL vd))
        (ofPhoas (vd + 1) fd (onR vd))
  | _, .upd p i s v =>
      .upd p (FlatQExpr.ofPhoas vd fd i) (FlatQExpr.ofPhoas vd fd s) (FlatQExpr.ofPhoas vd fd v)

/-- Flatten a level-instantiated `QFns` starting at function depth `fd`. -/
def FlatQFns.ofPhoas {a b : QType} (fd : Nat) : QFns QLevelVar QLevelFn a b → FlatQFns a b
  | .letFn (fa := fa) fnH argH body cont =>
      .letFn (fa := fa) fnH argH (FlatQEExpr.ofPhoas 1 fd (body 0)) (ofPhoas (fd + 1) (cont fd))
  | .retFn fnH argH body =>
      .retFn fnH argH (FlatQEExpr.ofPhoas 1 fd (body 0))

/-! ## 3. Reconstruction De Bruijn → PHOAS (`toPhoas`) -/

/-- Typed variable environment list for `toPhoas`. -/
abbrev FlatVarEnv (var : QType → Type) := List (Σ t : QType, var t)

/-- Typed function environment list for `toPhoas`. -/
abbrev FlatFnEnv (fn : QType → QType → Type) := List (Σ sig : QType × QType, fn sig.1 sig.2)

/-- Look up de Bruijn variable `idx` in `envV`, falling back to `.const t.default` on mismatch. -/
def lookupFlatVar {var : QType → Type} {fn : QType → QType → Type} :
    FlatVarEnv var → Nat → (t : QType) → QExpr var fn t
  | [], _, t => .const t.default
  | ⟨t', x⟩ :: _, 0, t => if h : t' = t then .var (h ▸ x) else .const t.default
  | _ :: rest, n + 1, t => lookupFlatVar rest n t

/-- Look up de Bruijn function `fidx` in `envF` and apply it to `arg`, falling back to
`.const t.default` on mismatch. -/
def lookupFlatCall {var : QType → Type} {fn : QType → QType → Type} :
    FlatFnEnv fn → Nat → {a t : QType} → QExpr var fn a → QExpr var fn t
  | [], _, _, t, _ => .const t.default
  | ⟨(a', t'), f⟩ :: _, 0, a, t, arg =>
      if ha : a' = a then
        if ht : t' = t then .call (ha ▸ ht ▸ f) arg else .const t.default
      else .const t.default
  | _ :: rest, n + 1, _, _, arg => lookupFlatCall rest n arg

/-- Reconstruct a PHOAS `QExpr` from a `FlatQExpr`. -/
def FlatQExpr.toPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) : {t : QType} → FlatQExpr t → QExpr var fn t
  | _, .const c => .const c
  | t, .var _ idx => lookupFlatVar envV idx t
  | _, .get p r i => .get p (toPhoas envV envF r) (toPhoas envV envF i)
  | _, .unop op e => .unop op (toPhoas envV envF e)
  | _, .binop op a b => .binop op (toPhoas envV envF a) (toPhoas envV envF b)
  | _, .ite c a b => .ite (toPhoas envV envF c) (toPhoas envV envF a) (toPhoas envV envF b)
  | _, .call fidx e => lookupFlatCall envF fidx (toPhoas envV envF e)

/-- Reconstruct a PHOAS `QEExpr` from a `FlatQEExpr`. -/
def FlatQEExpr.toPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) : {t : QType} → FlatQEExpr t → QEExpr var fn t
  | _, .ret e => .ret (FlatQExpr.toPhoas envV envF e)
  | _, .letE h (tx := tx) a body =>
      .letE h (FlatQExpr.toPhoas envV envF a) fun x => toPhoas (⟨tx, x⟩ :: envV) envF body
  | _, .bind h (tx := tx) a body =>
      .bind h (toPhoas envV envF a) fun x => toPhoas (⟨tx, x⟩ :: envV) envF body
  | _, .ite c a b =>
      .ite (FlatQExpr.toPhoas envV envF c) (toPhoas envV envF a) (toPhoas envV envF b)
  | _, .case (l := l) (r := r) s onL onR =>
      .case (FlatQExpr.toPhoas envV envF s)
        (fun x => toPhoas (⟨l, x⟩ :: envV) envF onL)
        (fun x => toPhoas (⟨r, x⟩ :: envV) envF onR)
  | _, .upd p i s v =>
      .upd p (FlatQExpr.toPhoas envV envF i) (FlatQExpr.toPhoas envV envF s)
        (FlatQExpr.toPhoas envV envF v)

/-- Reconstruct a PHOAS `QFns` from a `FlatQFns`. -/
def FlatQFns.toPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envF : FlatFnEnv fn) : {a b : QType} → FlatQFns a b → QFns var fn a b
  | _, _, .letFn (fa := fa) (fb := fb) fnH argH body cont =>
      .letFn fnH argH (fun x => FlatQEExpr.toPhoas [⟨fa, x⟩] envF body)
        fun f => toPhoas (⟨(fa, fb), f⟩ :: envF) cont
  | a, _, .retFn fnH argH body =>
      .retFn fnH argH fun x => FlatQEExpr.toPhoas [⟨a, x⟩] envF body

/-! ## 4. Parametricity Theorem: Every Reconstructed `FlatQFns` Is Well-Formed (`<= std3`) -/

/-- Synchronized relation between two `FlatVarEnv`s and a `QVarCtx`. -/
inductive FlatVarEnvRel {var1 var2 : QType → Type} :
    FlatVarEnv var1 → FlatVarEnv var2 → QVarCtx var1 var2 → Prop where
  | nil : FlatVarEnvRel [] [] []
  | cons {t : QType} {x1 : var1 t} {x2 : var2 t}
      {e1 : FlatVarEnv var1} {e2 : FlatVarEnv var2} {Γv : QVarCtx var1 var2}
      (h : FlatVarEnvRel e1 e2 Γv) :
      FlatVarEnvRel (⟨t, x1⟩ :: e1) (⟨t, x2⟩ :: e2) (⟨t, (x1, x2)⟩ :: Γv)

/-- Synchronized relation between two `FlatFnEnv`s and a `QFnCtx`. -/
inductive FlatFnEnvRel {fn1 fn2 : QType → QType → Type} :
    FlatFnEnv fn1 → FlatFnEnv fn2 → QFnCtx fn1 fn2 → Prop where
  | nil : FlatFnEnvRel [] [] []
  | cons {a b : QType} {f1 : fn1 a b} {f2 : fn2 a b}
      {e1 : FlatFnEnv fn1} {e2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
      (h : FlatFnEnvRel e1 e2 Γf) :
      FlatFnEnvRel (⟨(a, b), f1⟩ :: e1) (⟨(a, b), f2⟩ :: e2) (⟨(a, b), (f1, f2)⟩ :: Γf)

end

public section

theorem FlatFnEnvRel.length_eq {fn1 fn2 : QType → QType → Type}
    {e1 : FlatFnEnv fn1} {e2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (h : FlatFnEnvRel e1 e2 Γf) : e1.length = e2.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [ih]

private theorem lookupFlatVar_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {e1 : FlatVarEnv var1} {e2 : FlatVarEnv var2}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    (hV : FlatVarEnvRel e1 e2 Γv) (idx : Nat) (t : QType) :
    QExprRel Γv Γf (lookupFlatVar e1 idx t) (lookupFlatVar e2 idx t) := by
  induction hV generalizing idx with
  | nil => exact .const t.default
  | @cons t' x1 x2 l1 l2 Γv _ ih =>
    cases idx with
    | zero =>
      dsimp only [lookupFlatVar]
      split
      · next heq => subst heq; exact .var (.head _)
      · exact .const t.default
    | succ n =>
      exact (ih n).mono (fun _ hp => .tail _ hp) (fun _ hp => hp)

private theorem lookupFlatCall_rel_sub {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {ΓfOuter : QFnCtx fn1 fn2}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hF : FlatFnEnvRel f1 f2 Γf)
    (hSub : ∀ p, p ∈ Γf → p ∈ ΓfOuter)
    (fidx : Nat) {a t : QType}
    {arg1 : QExpr var1 fn1 a} {arg2 : QExpr var2 fn2 a}
    (harg : QExprRel Γv ΓfOuter arg1 arg2) :
    QExprRel Γv ΓfOuter (lookupFlatCall (t := t) f1 fidx arg1)
      (lookupFlatCall (t := t) f2 fidx arg2) := by
  induction hF generalizing fidx with
  | nil => exact .const t.default
  | @cons fa fb g1 g2 l1 l2 Γf' _ ih =>
    cases fidx with
    | zero =>
      dsimp only [lookupFlatCall]
      split
      · next ha =>
        subst ha
        split
        · next ht => subst ht; exact .call (hSub _ (.head _)) harg
        · exact .const t.default
      · exact .const t.default
    | succ n =>
      exact ih (fun _ hp => hSub _ (.tail _ hp)) n

theorem FlatQExpr.toPhoas_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {e1 : FlatVarEnv var1} {e2 : FlatVarEnv var2} {Γv : QVarCtx var1 var2}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hV : FlatVarEnvRel e1 e2 Γv) (hF : FlatFnEnvRel f1 f2 Γf) :
    {t : QType} → (d : FlatQExpr t) →
      QExprRel Γv Γf (d.toPhoas e1 f1) (d.toPhoas e2 f2)
  | _, .const c => .const c
  | t, .var _ idx => lookupFlatVar_rel hV idx t
  | _, .get p r i => .get p (toPhoas_rel hV hF r) (toPhoas_rel hV hF i)
  | _, .unop op e => .unop op (toPhoas_rel hV hF e)
  | _, .binop op a b => .binop op (toPhoas_rel hV hF a) (toPhoas_rel hV hF b)
  | _, .ite c a b => .ite (toPhoas_rel hV hF c) (toPhoas_rel hV hF a) (toPhoas_rel hV hF b)
  | _, .call fidx e => lookupFlatCall_rel_sub hF (fun _ hp => hp) fidx (toPhoas_rel hV hF e)

theorem FlatQEExpr.toPhoas_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {e1 : FlatVarEnv var1} {e2 : FlatVarEnv var2} {Γv : QVarCtx var1 var2}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hV : FlatVarEnvRel e1 e2 Γv) (hF : FlatFnEnvRel f1 f2 Γf) :
    {t : QType} → (d : FlatQEExpr t) →
      QEExprRel Γv Γf (d.toPhoas e1 f1) (d.toPhoas e2 f2)
  | _, .ret e => .ret (FlatQExpr.toPhoas_rel hV hF e)
  | _, .letE h a body =>
      .letE h (FlatQExpr.toPhoas_rel hV hF a) fun _ _ => toPhoas_rel (.cons hV) hF body
  | _, .bind h a body =>
      .bind h (toPhoas_rel hV hF a) fun _ _ => toPhoas_rel (.cons hV) hF body
  | _, .ite c a b =>
      .ite (FlatQExpr.toPhoas_rel hV hF c) (toPhoas_rel hV hF a) (toPhoas_rel hV hF b)
  | _, .case s onL onR =>
      .case (FlatQExpr.toPhoas_rel hV hF s)
        (fun _ _ => toPhoas_rel (.cons hV) hF onL)
        (fun _ _ => toPhoas_rel (.cons hV) hF onR)
  | _, .upd p i s v =>
      .upd p (FlatQExpr.toPhoas_rel hV hF i) (FlatQExpr.toPhoas_rel hV hF s)
        (FlatQExpr.toPhoas_rel hV hF v)

theorem FlatQFns.toPhoas_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hF : FlatFnEnvRel f1 f2 Γf) :
    {a b : QType} → (d : FlatQFns a b) →
      QFnsRel Γf (d.toPhoas (var := var1) f1) (d.toPhoas (var := var2) f2)
  | _, _, .letFn fnH argH body cont =>
      .letFn fnH argH
        (fun _ _ => FlatQEExpr.toPhoas_rel (.cons .nil) hF body)
        (fun _ _ => toPhoas_rel (.cons hF) cont)
  | _, _, .retFn fnH argH body =>
      .retFn fnH argH fun _ _ => FlatQEExpr.toPhoas_rel (.cons .nil) hF body

/-! ## 5. O(1)-Term Well-Formedness Entrypoints (`wf_of_roundtrip`, `of_roundtrip`) -/

/-- Any closed `QFns` that roundtrips through `FlatQFns.ofPhoas 0` and `FlatQFns.toPhoas []`
is parametrically well-formed (`QFns.Wf`). Typical proof term:
`QFns.wf_of_roundtrip f (fun _ _ => rfl)`. -/
theorem QFns.wf_of_roundtrip {a b : QType}
    (fs : ∀ var fn, QFns var fn a b)
    (h : ∀ var fn,
      (FlatQFns.ofPhoas 0 (fs QLevelVar QLevelFn)).toPhoas (var := var) (fn := fn) [] =
        fs var fn) :
    QFns.Wf fs := by
  intro var1 var2 fn1 fn2
  rw [← h var1 fn1, ← h var2 fn2]
  exact FlatQFns.toPhoas_rel .nil (FlatQFns.ofPhoas 0 (fs QLevelVar QLevelFn))

/-- Any open `QFnsRel Γf` goal (e.g. after `QFnsRel.bindClosed` calls) whose two sides match
the `FlatQFns` roundtrip of a level-instantiated `fsNat` is parametrically well-formed. -/
theorem QFnsRel.of_roundtrip {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hF : FlatFnEnvRel f1 f2 Γf) {a b : QType}
    (fsNat : QFns QLevelVar QLevelFn a b)
    {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b}
    (h1 : (FlatQFns.ofPhoas f1.length fsNat).toPhoas (var := var1) f1 = fs1)
    (h2 : (FlatQFns.ofPhoas f1.length fsNat).toPhoas (var := var2) f2 = fs2) :
    QFnsRel Γf fs1 fs2 := by
  rw [← h1, ← h2]
  exact FlatQFns.toPhoas_rel hF (FlatQFns.ofPhoas f1.length fsNat)

/-- O(1)-term `QSeqModule.Wf` for a `bads := []` sequential module via `FlatQFns` roundtrip. -/
theorem QSeqModule.wf_of_roundtrip {In State Out : QType}
    (m : QSeqModule In State Out)
    (hBads : m.bads = [])
    (hStep : ∀ var fn,
      (FlatQFns.ofPhoas 0 (m.step QLevelVar QLevelFn)).toPhoas (var := var) (fn := fn) [] =
        m.step var fn) :
    m.Wf := by
  refine ⟨QFns.wf_of_roundtrip m.step hStep, ?_⟩
  rw [hBads]
  intro _ h; nomatch h

end

end LeanQbe.T.Examples.Quartz
