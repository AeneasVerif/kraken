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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. First-Order De Bruijn AST (`FlatQExpr`, `FlatQEExpr`, `FlatQFns`) -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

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

end

/-! ## 2. Flattening PHOAS → De Bruijn (`ofPhoas`) -/

/-- Level-instantiated PHOAS variable representation (`Nat` de Bruijn level). -/
abbrev QLevelVar (_t : QType) : Type := Nat

/-- Level-instantiated PHOAS function representation (`Nat` function de Bruijn level). -/
abbrev QLevelFn (_a _b : QType) : Type := Nat

/-- Flatten a level-instantiated `QExpr` at current variable depth `vd` and function depth `fd`. -/
noncomputable def FlatQExpr.ofPhoas (vd fd : Nat) {t : QType}
    (e : QExpr QLevelVar QLevelFn t) : FlatQExpr t :=
  QExpr.rec (motive := fun t _ => FlatQExpr t)
    (fun c => .const c)
    (fun {t} lvl => .var t (vd - 1 - lvl))
    (fun p _ _ rr ri => .get p rr ri)
    (fun op _ re => .unop op re)
    (fun op _ _ ra rb => .binop op ra rb)
    (fun _ _ _ rc ra rb => .ite rc ra rb)
    (fun flvl _ re => .call (fd - 1 - flvl) re)
    e

/-- Flatten a level-instantiated `QEExpr` at variable depth `vd` and function depth `fd`. -/
noncomputable def FlatQEExpr.ofPhoas (vd fd : Nat) {t : QType}
    (e : QEExpr QLevelVar QLevelFn t) : FlatQEExpr t :=
  @QEExpr.rec QLevelVar QLevelFn (fun t _ => Nat → FlatQEExpr t)
    (fun {_} e d => .ret (FlatQExpr.ofPhoas d fd e))
    (fun h {_ _} a _ rb d => .letE h (FlatQExpr.ofPhoas d fd a) (rb d (d + 1)))
    (fun h {_ _} _ _ ra rb d => .bind h (ra d) (rb d (d + 1)))
    (fun {_} c _ _ ra rb d => .ite (FlatQExpr.ofPhoas d fd c) (ra d) (rb d))
    (fun {_ _ _} s _ _ rL rR d => .case (FlatQExpr.ofPhoas d fd s) (rL d (d + 1)) (rR d (d + 1)))
    (fun {_} p i s v d => .upd p (FlatQExpr.ofPhoas d fd i) (FlatQExpr.ofPhoas d fd s)
      (FlatQExpr.ofPhoas d fd v))
    t e vd

/-- Flatten a level-instantiated `QFns` starting at function depth `fd`. -/
noncomputable def FlatQFns.ofPhoas {a b : QType} (fd : Nat) (fs : QFns QLevelVar QLevelFn a b) :
    FlatQFns a b :=
  @QFns.rec QLevelVar QLevelFn a b (fun _ => Nat → FlatQFns a b)
    (fun {fa _} fnH argH body _ rcont d =>
      .letFn (fa := fa) fnH argH (FlatQEExpr.ofPhoas 1 d (body 0)) (rcont d (d + 1)))
    (fun fnH argH body d => .retFn fnH argH (FlatQEExpr.ofPhoas 1 d (body 0)))
    fs fd

/-! ## 3. Reconstruction De Bruijn → PHOAS (`toPhoas`) -/

/-- Typed variable environment list for `toPhoas`. -/
abbrev FlatVarEnv (var : QType → Type) := List (Σ t : QType, var t)

/-- Typed function environment list for `toPhoas`. -/
abbrev FlatFnEnv (fn : QType → QType → Type) := List (Σ sig : QType × QType, fn sig.1 sig.2)

/-- Look up de Bruijn variable `idx` in `envV`, falling back to `.const t.default` on mismatch. -/
noncomputable def lookupFlatVar {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (idx : Nat) (t : QType) : QExpr var fn t :=
  List.rec (motive := fun _ => Nat → QExpr var fn t)
    (fun _ => .const t.default)
    (fun hd _ ih n => Nat.casesOn n
      (if h : hd.1 = t then .var (h ▸ hd.2) else .const t.default)
      ih)
    envV idx

/-- Look up de Bruijn function `fidx` in `envF` and apply it to `arg`, falling back to
`.const t.default` on mismatch. -/
noncomputable def lookupFlatCall {var : QType → Type} {fn : QType → QType → Type}
    (envF : FlatFnEnv fn) (fidx : Nat) {a t : QType} (arg : QExpr var fn a) : QExpr var fn t :=
  List.rec (motive := fun _ => Nat → QExpr var fn t)
    (fun _ => .const t.default)
    (fun hd _ ih n => Nat.casesOn n
      (if ha : hd.1.1 = a then
        if ht : hd.1.2 = t then .call (ha ▸ ht ▸ hd.2) arg else .const t.default
       else .const t.default)
      ih)
    envF fidx

/-- Reconstruct a PHOAS `QExpr` from a `FlatQExpr`. -/
noncomputable def FlatQExpr.toPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) {t : QType} (d : FlatQExpr t) : QExpr var fn t :=
  FlatQExpr.rec (motive := fun t _ => QExpr var fn t)
    (fun c => .const c)
    (fun t idx => lookupFlatVar envV idx t)
    (fun p _ _ rr ri => .get p rr ri)
    (fun op _ re => .unop op re)
    (fun op _ _ ra rb => .binop op ra rb)
    (fun _ _ _ rc ra rb => .ite rc ra rb)
    (fun fidx _ re => lookupFlatCall envF fidx re)
    d

/-- Reconstruct a PHOAS `QEExpr` from a `FlatQEExpr`. -/
noncomputable def FlatQEExpr.toPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) {t : QType} (d : FlatQEExpr t) :
    QEExpr var fn t :=
  @FlatQEExpr.rec (fun t _ => FlatVarEnv var → QEExpr var fn t)
    (fun {_} e ev => .ret (FlatQExpr.toPhoas ev envF e))
    (fun h {tx _} a _ rb ev =>
      .letE h (FlatQExpr.toPhoas ev envF a) fun x => rb (⟨tx, x⟩ :: ev))
    (fun h {tx _} _ _ ra rb ev =>
      .bind h (ra ev) fun x => rb (⟨tx, x⟩ :: ev))
    (fun {_} c _ _ ra rb ev => .ite (FlatQExpr.toPhoas ev envF c) (ra ev) (rb ev))
    (fun {l r _} s _ _ rL rR ev =>
      .case (FlatQExpr.toPhoas ev envF s) (fun x => rL (⟨l, x⟩ :: ev))
        (fun x => rR (⟨r, x⟩ :: ev)))
    (fun {_} p i s v ev => .upd p (FlatQExpr.toPhoas ev envF i) (FlatQExpr.toPhoas ev envF s)
      (FlatQExpr.toPhoas ev envF v))
    t d envV

/-- Reconstruct a PHOAS `QFns` from a `FlatQFns`. -/
noncomputable def FlatQFns.toPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envF : FlatFnEnv fn) {a b : QType} (d : FlatQFns a b) : QFns var fn a b :=
  @FlatQFns.rec (fun a b _ => FlatFnEnv fn → QFns var fn a b)
    (fun {fa fb _ _} fnH argH body _ rcont ef =>
      .letFn fnH argH (fun x => FlatQEExpr.toPhoas [⟨fa, x⟩] ef body)
        fun f => rcont (⟨(fa, fb), f⟩ :: ef))
    (fun {a _} fnH argH body ef =>
      .retFn fnH argH fun x => FlatQEExpr.toPhoas [⟨a, x⟩] ef body)
    a b d envF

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
  | cons _ ih => exact congrArg Nat.succ ih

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
      change QExprRel _ _
        (if h : t' = t then .var (h ▸ x1) else .const t.default)
        (if h : t' = t then .var (h ▸ x2) else .const t.default)
      if h : t' = t then
        subst h; simp only [↓reduceDIte]; exact .var (.head _)
      else
        simp only [h, ↓reduceDIte]; exact .const t.default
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
      change QExprRel _ _
        (if ha : fa = a then if ht : fb = t then .call (ha ▸ ht ▸ g1) arg1 else .const t.default
         else .const t.default)
        (if ha : fa = a then if ht : fb = t then .call (ha ▸ ht ▸ g2) arg2 else .const t.default
         else .const t.default)
      if ha : fa = a then
        subst ha
        if ht : fb = t then
          subst ht; simp only [↓reduceDIte]; exact .call (hSub _ (.head _)) harg
        else
          simp only [↓reduceDIte, ht]; exact .const t.default
      else
        simp only [ha, ↓reduceDIte]; exact .const t.default
    | succ n =>
      exact ih (fun _ hp => hSub _ (.tail _ hp)) n

theorem FlatQExpr.toPhoas_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {e1 : FlatVarEnv var1} {e2 : FlatVarEnv var2} {Γv : QVarCtx var1 var2}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hV : FlatVarEnvRel e1 e2 Γv) (hF : FlatFnEnvRel f1 f2 Γf)
    {t : QType} (d : FlatQExpr t) :
    QExprRel Γv Γf (d.toPhoas e1 f1) (d.toPhoas e2 f2) :=
  @FlatQExpr.rec (fun _ d => QExprRel Γv Γf (d.toPhoas e1 f1) (d.toPhoas e2 f2))
    (fun {_} c => .const c)
    (fun t idx => lookupFlatVar_rel hV idx t)
    (fun {_} p _ _ rr ri => .get p rr ri)
    (fun {_ _} op _ re => .unop op re)
    (fun {_ _ _} op _ _ ra rb => .binop op ra rb)
    (fun {_} _ _ _ rc ra rb => .ite rc ra rb)
    (fun {_ _} fidx _ re => lookupFlatCall_rel_sub hF (fun _ hp => hp) fidx re)
    t d

theorem FlatQEExpr.toPhoas_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {e1 : FlatVarEnv var1} {e2 : FlatVarEnv var2} {Γv : QVarCtx var1 var2}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hV : FlatVarEnvRel e1 e2 Γv) (hF : FlatFnEnvRel f1 f2 Γf)
    {t : QType} (d : FlatQEExpr t) :
    QEExprRel Γv Γf (d.toPhoas e1 f1) (d.toPhoas e2 f2) :=
  @FlatQEExpr.rec
    (fun _ d => ∀ {e1 e2 Γv}, FlatVarEnvRel e1 e2 Γv →
      QEExprRel Γv Γf (d.toPhoas e1 f1) (d.toPhoas e2 f2))
    (fun {_} e _ _ _ hV => .ret (FlatQExpr.toPhoas_rel hV hF e))
    (fun h {_ _} a _ rb _ _ _ hV =>
      .letE h (FlatQExpr.toPhoas_rel hV hF a) fun _ _ => rb (.cons hV))
    (fun h {_ _} _ _ ra rb _ _ _ hV => .bind h (ra hV) fun _ _ => rb (.cons hV))
    (fun {_} c _ _ ra rb _ _ _ hV => .ite (FlatQExpr.toPhoas_rel hV hF c) (ra hV) (rb hV))
    (fun {_ _ _} s _ _ rL rR _ _ _ hV =>
      .case (FlatQExpr.toPhoas_rel hV hF s)
        (fun _ _ => rL (.cons hV)) (fun _ _ => rR (.cons hV)))
    (fun {_} p i s v _ _ _ hV =>
      .upd p (FlatQExpr.toPhoas_rel hV hF i) (FlatQExpr.toPhoas_rel hV hF s)
        (FlatQExpr.toPhoas_rel hV hF v))
    t d e1 e2 Γv hV

theorem FlatQFns.toPhoas_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hF : FlatFnEnvRel f1 f2 Γf)
    {a b : QType} (d : FlatQFns a b) :
    QFnsRel Γf (d.toPhoas (var := var1) f1) (d.toPhoas (var := var2) f2) :=
  @FlatQFns.rec
    (fun _ _ d => ∀ {f1 f2 Γf}, FlatFnEnvRel f1 f2 Γf →
      QFnsRel Γf (d.toPhoas (var := var1) f1) (d.toPhoas (var := var2) f2))
    (fun {_ _ _ _} fnH argH body _ rcont _ _ _ hF =>
      .letFn fnH argH (fun _ _ => FlatQEExpr.toPhoas_rel (.cons .nil) hF body)
        fun _ _ => rcont (.cons hF))
    (fun {_ _} fnH argH body _ _ _ hF =>
      .retFn fnH argH fun _ _ => FlatQEExpr.toPhoas_rel (.cons .nil) hF body)
    a b d f1 f2 Γf hF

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
    m.Wf :=
  ⟨QFns.wf_of_roundtrip m.step hStep, hBads.symm ▸ QSeqModule.wf_bads_nil⟩

end

end LeanQbe.T.Examples.Quartz
