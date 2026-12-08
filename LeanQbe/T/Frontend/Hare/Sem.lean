/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Syntax

/-!
# Omnisemantics / Weakest-Precondition Semantics for Hare Core (`Hare.Sem`)

Total-correctness weakest-precondition semantics (`Expr.Wp`, `Func.wp`, `Module.Wp`) over
`Kraken.Mem 64` for Hare Core PHOAS:

- **Strict left-to-right evaluation order** (§6.7.23.6, §6.7.47.12) across `binop`, `call`,
  `mkTuple`, `mkStruct`, `mkSlice`, `store`, `sliceIndex`, `sliceStore` (`s`, then `i`, then
  bounds check before evaluating `v`), and `subslice`.
- **Explicit deterministic aborts (`AbortPost`)** separate from UB (`False`): failed
  `assert`/`abort`, OOB `s[i]` / `s[lo..hi]`, failed `as T` / `as *T`, and failed `!` route
  directly to `A : AbortReason → Mem 64 → Prop` (matching `LeanQbe.T.WP.XPost`).
- **Exact lexical block-scoped LIFO `defer` (§6.7.49):**
  A stack `ds : List DeferWp` tracks registered cleanups (newest at head). Each label
  `Label u := Nat × Post u` records the defer stack depth at binding time so:
  * Normal exit runs all defers registered in that scope in LIFO order.
  * `yield` / `break` / `continue` unwinds strictly `ds.length - lbl.1` inner defers.
  * `return` / `?` evaluates the return value first, then unwinds all `ds.length` defers.
  * Calling a `never`-returning function evaluates all call arguments left-to-right, then
    unwinds all `ds.length` active function-scope defers before entering the callee (§6.7.49.9;
    inside an active `defer` cleanup `ds` restarts at `[]`, matching §6.7.49.10).
  * `abort` / failed `assert` skips all defers (§6.7.22). Other runtime aborts (`.indexOob`,
    `.sliceOob`, `.typeAssertFail`, `.nullCastFail`, `.errorAssertFail`) also skip defers,
    matching upstream `harec` (`bf2aeec`, `gen_fixed_abort`) against literal §6.7.49.9 (TODO:
    track upstream spec alignment).
- **Impredicative Knaster-Tarski `loop` fixed point** (matching `LeanQbe.T.wp` `.group`):
  structurally recursive with zero termination boilerplate, yielding both strong-induction
  `Wp.loop_measure` and compiler-ready `Wp.loop_elim`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

@[expose] public section

open LeanQbe.T (Tup TRel)

/-! ## 1. Semantic Continuation & Contract Types -/

/-- Normal-completion postcondition for an expression of type `t`. -/
abbrev Post (t : HareTy) : Type := Val t → Mem 64 → Prop

/-- Canonical vacuous postcondition for `never`-typed expressions (`Val .never = Empty`). -/
def neverPost : Post .never := fun v _ => nomatch v

/-- Deterministic runtime-abort postcondition (aligned with `LeanQbe.T.XPost`). -/
abbrev AbortPost : Type := AbortReason → Mem 64 → Prop

/-- Weakest precondition of executing one registered `defer` cleanup block. -/
abbrev DeferWp : Type := (Mem 64 → Prop) → Mem 64 → Prop

/-- Label continuation carrying `(boundDepth, post)` so transfers unwind strictly inner defers. -/
abbrev Label (t : HareTy) : Type := Nat × Post t

/-- Function specification: every call from `(args, m)` terminates either normally in `Q`
or by deterministic abort in `A`. -/
abbrev FnSpec (as : List HareTy) (r : HareTy) : Type :=
  Tup Val as → Mem 64 → Post r → AbortPost → Prop

/-- Unwind the top `n` deferred cleanups on `ds` in LIFO order, then pass memory to `K`. -/
def unwind : Nat → List DeferWp → (Mem 64 → Prop) → Mem 64 → Prop
  | 0, _, K, m => K m
  | _ + 1, [], K, m => K m
  | n + 1, d :: ds, K, m => d (fun m' => unwind n ds K m') m

/-- Unwind active function-scope `defer`s `ds` before `K` iff callee return type `r` is `never`
(§6.7.49.9–10). Reducible so concrete callee return types reduce definitionally. -/
@[reducible] def unwindIfNever (r : HareTy) (ds : List DeferWp)
    (K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  match r with
  | .never => unwind ds.length ds K m
  | .int _ | .bool | .rune | .void | .done | .null | .ptr _ | .nullablePtr _
  | .slice _ | .err _ | .alias _ _ | .tuple _ | .struct _ _ _ | .tagged _ => K m

/-! ## 2. Weakest-Precondition Semantics (`Expr.Wp`) -/

mutual
  /-- Total-correctness weakest precondition of a Hare Core expression under active defer
  stack `ds`, normal postcondition `Q`, return postcondition `R`, and abort postcondition `A`. -/
  def Expr.Wp : {retTy t : HareTy} → List DeferWp → Post t → Post retTy → AbortPost →
      Expr Val Label FnSpec retTy t → Mem 64 → Prop
    | _, _, ds, Q, R, A, e, m =>
      match e with
      | .var v => Q v m
      | .const v => Q v m
      | .unop op e =>
          Expr.Wp ds (fun x m' => op.wp x (fun r => Q r m')) R A e m
      | .binop op e₁ e₂ =>
          Expr.Wp ds (fun x m₁ =>
            Expr.Wp ds (fun y m₂ => op.wp x y (fun r => Q r m₂)) R A e₂ m₁) R A e₁ m
      | .cast op e =>
          Expr.Wp ds (fun x m' => op.wp x (fun r => Q r m') (fun a => A a m')) R A e m
      | .isType idx e =>
          Expr.Wp ds (fun x m' => Q (ValTagged.isMember idx x) m') R A e m
      | .isNull e =>
          Expr.Wp ds (fun (x : Option NonNullPtr) m' => Q x.isNone m') R A e m
      | .mkTuple elems =>
          ExprList.Wp ds (fun vs m' => Q (ValTuple.ofTup vs) m') R A elems m
      | .projTuple idx e =>
          Expr.Wp ds (fun x m' => Q (ValTuple.get x idx) m') R A e m
      | .mkStruct _ _ fields =>
          ExprFields.Wp ds Q R A fields m
      | .projStruct idx e =>
          Expr.Wp ds (fun x m' => Q (ValStruct.get x idx) m') R A e m
      | .mkSlice eData eLen eCap =>
          Expr.Wp ds (fun d m₁ =>
            Expr.Wp ds (fun l m₂ =>
              Expr.Wp ds (fun c m₃ => Q ⟨d, l, c⟩ m₃) R A eCap m₂) R A eLen m₁) R A eData m
      | .sliceLen e =>
          Expr.Wp ds (fun (s : SliceVal) m' => Q s.len m') R A e m
      | .sliceCap e =>
          Expr.Wp ds (fun (s : SliceVal) m' => Q s.cap m') R A e m
      | .sliceData e =>
          Expr.Wp ds (fun (s : SliceVal) m' => Q s.data m') R A e m
      | .deref (t := elemTy) p =>
          Expr.Wp ds (fun (ptr : NonNullPtr) m' =>
            ∃ v, loadHare m' elemTy ptr.addr = some v ∧ Q v m') R A p m
      | .store (t := elemTy) p eVal =>
          Expr.Wp ds (fun (ptr : NonNullPtr) m₁ =>
            Expr.Wp ds (fun v m₂ =>
              storeOkHare m₂ elemTy ptr.addr v ∧
                Q () (storeMemHare m₂ elemTy ptr.addr v)) R A eVal m₁) R A p m
      | .sliceIndex (t := elemTy) eS eI =>
          Expr.Wp ds (fun (s : SliceVal) m₁ =>
            Expr.Wp ds (fun (idx : BitVec 64) m₂ =>
              if idx.toNat < s.len.toNat then
                ∃ p v, s.data = some p ∧
                  loadHare m₂ elemTy (p.addr + BitVec.ofNat 64 (idx.toNat * elemTy.stride)) =
                    some v ∧
                  Q v m₂
              else
                A .indexOob m₂) R A eI m₁) R A eS m
      | .sliceStore (t := elemTy) eS eI eV =>
          -- §6.7.26.6, §6.7.47.12: target `s[i]` bounds-checks before RHS `v` is evaluated.
          Expr.Wp ds (fun (s : SliceVal) m₁ =>
            Expr.Wp ds (fun (idx : BitVec 64) m₂ =>
              if idx.toNat < s.len.toNat then
                Expr.Wp ds (fun v m₃ =>
                  ∃ p, s.data = some p ∧
                    storeOkHare m₃ elemTy
                      (p.addr + BitVec.ofNat 64 (idx.toNat * elemTy.stride)) v ∧
                    Q () (storeMemHare m₃ elemTy
                      (p.addr + BitVec.ofNat 64 (idx.toNat * elemTy.stride)) v)) R A eV m₂
              else
                A .indexOob m₂) R A eI m₁) R A eS m
      | .subslice (t := elemTy) eS eLo eHi =>
          -- NOTE (draft spec §6.7.27.5 vs `harec` divergence): literal §6.7.27.5 states
          -- sub-slice capacity is `length - L`, whereas `harec` (`5285ed2`, `gen_subslice_info`,
          -- `tests/08-slices.ha:154-159`) sets capacity to `s.cap - lo`; we match `harec`
          -- (TODO: track upstream §6.7.27.5 spec fix).
          Expr.Wp ds (fun (s : SliceVal) m₁ =>
            Expr.Wp ds (fun (lo : BitVec 64) m₂ =>
              Expr.Wp ds (fun (hi : BitVec 64) m₃ =>
                if lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat then
                  match s.data with
                  | none => lo = 0#64 ∧ hi = 0#64 ∧ Q ⟨none, 0#64, s.cap⟩ m₃
                  | some p =>
                      let addr' := p.addr + BitVec.ofNat 64 (lo.toNat * elemTy.stride)
                      Q ⟨nullablePtrOfAddr addr', hi - lo, s.cap - lo⟩ m₃
                else
                  A .sliceOob m₃) R A eHi m₂) R A eLo m₁) R A eS m
      | .let_ e body =>
          Expr.Wp ds (fun x m' => Expr.Wp ds Q R A (body x) m') R A e m
      | .if_ c thn els =>
          Expr.Wp ds (fun b m' =>
            (b = true → Expr.Wp ds Q R A thn m') ∧
            (b = false → Expr.Wp ds Q R A els m')) R A c m
      | .switch_ scrut cases =>
          Expr.Wp ds (fun v m' => SwitchCases.Wp ds Q R A v cases m') R A scrut m
      | .match_ scrut arms =>
          Expr.Wp ds (fun v m' => MatchArms.Wp ds Q R A v arms m') R A scrut m
      | .matchNull scrut onNull onPtr =>
          Expr.Wp ds (fun (p : Option NonNullPtr) m' =>
            match p with
            | none => Expr.Wp ds Q R A onNull m'
            | some nn => Expr.Wp ds Q R A (onPtr nn) m') R A scrut m
      | .block body =>
          Expr.Wp ds Q R A (body (ds.length, Q)) m
      | .loop init body =>
          Expr.Wp ds (fun s0 m0 =>
            ∀ (Inv : Post _),
              (∀ s m',
                Expr.Wp ds Inv R A (body (ds.length, Inv) (ds.length, Q) s) m' → Inv s m') →
              Inv s0 m0) R A init m
      | .jump lbl e =>
          Expr.Wp ds
            (fun v m' => unwind (ds.length - lbl.1) ds (fun m'' => lbl.2 v m'') m') R A e m
      | .ret e =>
          Expr.Wp ds
            (fun rv m' => unwind ds.length ds (fun m'' => R rv m'') m') R A e m
      | .abort reason => A reason m
      | .absurd e =>
          Expr.Wp ds (fun (v : Empty) _ => nomatch v) R A e m
      | .defer_ cleanup body =>
          let d : DeferWp := fun K m' => Expr.Wp [] (fun _ m'' => K m'') neverPost A cleanup m'
          Expr.Wp (d :: ds) (fun v m' => d (fun m'' => Q v m'') m') R A body m
      | .call (r := r) f args =>
          -- §6.7.49.9: evaluate arguments first; if `r = .never`, unwind active `ds` before `f`.
          ExprList.Wp ds (fun argVals m' =>
            unwindIfNever r ds (fun m₁ =>
              ∃ (P : Post r) (E : AbortPost),
                f argVals m₁ P E ∧
                (∀ v m'', P v m'' → Q v m'') ∧
                (∀ a m'', E a m'' → A a m'')) m') R A args m

  /-- Strict left-to-right WP for an ordered list of expressions. -/
  def ExprList.Wp : {retTy : HareTy} → {ts : List HareTy} → List DeferWp →
      (Tup Val ts → Mem 64 → Prop) → Post retTy → AbortPost →
      ExprList Val Label FnSpec retTy ts → Mem 64 → Prop
    | _, _, _, Q, _, _, .nil, m => Q () m
    | _, _, ds, Q, R, A, .cons hd tl, m =>
        Expr.Wp ds (fun v m₁ =>
          ExprList.Wp ds (fun vs m₂ => Q (v, vs) m₂) R A tl m₁) R A hd m

  /-- Strict field-order WP for struct literal initializers. -/
  def ExprFields.Wp : {retTy : HareTy} → {fs : StructFields} → List DeferWp →
      (ValStruct fs → Mem 64 → Prop) → Post retTy → AbortPost →
      ExprFields Val Label FnSpec retTy fs → Mem 64 → Prop
    | _, _, _, Q, _, _, .nil, m => Q () m
    | _, _, ds, Q, R, A, .cons hd tl, m =>
        Expr.Wp ds (fun v m₁ =>
          ExprFields.Wp ds (fun vs m₂ => Q (v, vs) m₂) R A tl m₁) R A hd m

  /-- Dispatch WP for exhaustive tagged-union `match` arms. -/
  def MatchArms.Wp : {retTy resTy : HareTy} → {ts : List HareTy} → List DeferWp →
      Post resTy → Post retTy → AbortPost → ValTagged ts →
      MatchArms Val Label FnSpec retTy resTy ts → Mem 64 → Prop
    | _, _, [], _, _, _, _, v, .nil, _ => nomatch v
    | _, _, _ :: _, ds, Q, R, A, .inl x, .cons arm _, m => Expr.Wp ds Q R A (arm x) m
    | _, _, _ :: _, ds, Q, R, A, .inr r, .cons _ rest, m => MatchArms.Wp ds Q R A r rest m

  /-- Dispatch WP for exhaustive `switch` cases (first matching case, no fallthrough). -/
  def SwitchCases.Wp : {retTy scrutTy resTy : HareTy} → List DeferWp →
      Post resTy → Post retTy → AbortPost → Val scrutTy →
      SwitchCases Val Label FnSpec retTy scrutTy resTy → Mem 64 → Prop
    | _, _, _, ds, Q, R, A, _, .default body, m => Expr.Wp ds Q R A body m
    | _, scrutTy, _, ds, Q, R, A, v, .case pat body rest, m =>
        letI : DecidableEq (Val scrutTy) := Val.decEq scrutTy
        if v = pat then Expr.Wp ds Q R A body m
        else SwitchCases.Wp ds Q R A v rest m
end

/-! ## 3. Function & Module Specifications (`Func.wp`, `Module.Wp`) -/

/-- WP semantics of an instantiated function body (`ds = []`, normal completion and
explicit `return` both deliver to `Q`). -/
def Func.wpBody {as : List HareTy} {r : HareTy}
    (body : Tup Val as → Expr Val Label FnSpec r r) : FnSpec as r :=
  fun args m Q A => Expr.Wp [] Q Q A (body args) m

/-- WP semantics of a closed PHOAS Hare function. -/
def Func.wp {as : List HareTy} {r : HareTy} (f : Func as r) : FnSpec as r :=
  Func.wpBody (f Val Label FnSpec)

/-- Acyclic module WP semantics (mirroring `WordLoop.Module.Wp`): each `letFn` introduces
a sound specification `S` for its body, and exported functions refine `specs`. Returns `False`
on cyclic `letMutRec` bindings (use `Module.WpRec` for recursive/mixed modules). -/
def Module.Wp {exports : List FnSig} :
    Module Val Label FnSpec exports →
    Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports → Prop
  | .letFn _ body rest, specs =>
      ∃ (S : FnSpec _ _),
        (∀ args m Q A, S args m Q A → Func.wpBody body args m Q A) ∧
        Module.Wp (rest S) specs
  | .letMutRec _ _ _, _ => False
  | .export_ fns, specs =>
      TRel (fun _ spec f => ∀ args m Q A, spec args m Q A → f args m Q A) specs fns

/-- WP semantics of a closed Hare Core module. -/
def ClosedModule.Wp {exports : List FnSig} (M : ClosedModule exports)
    (specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports) : Prop :=
  Module.Wp (M Val Label FnSpec) specs

/-! ## 4. Fuel-Indexed Recursive Module Semantics (`RecFnSpec`, `Expr.WpAt`, `Module.WpRec`) -/

/-- Measure/fuel-indexed Hare function specification (aligned 1-to-1 with `LinkRec.ModuleRecOk`). -/
abbrev RecFnSpec (as : List HareTy) (r : HareTy) : Type :=
  Nat → FnSpec as r

/-- Strictly-smaller-fuel projection of `S` available to callers executing at fuel `k`. -/
def RecFnSpec.below {as : List HareTy} {r : HareTy} (S : RecFnSpec as r) (k : Nat) :
    FnSpec as r :=
  fun args m Q A => ∃ k', k' < k ∧ S k' args m Q A

/-- Existentially closed (fuel-erased) specification projection (aligned with `Env.semScc`). -/
def RecFnSpec.closed {as : List HareTy} {r : HareTy} (S : RecFnSpec as r) : FnSpec as r :=
  fun args m Q A => ∃ k : Nat, S k args m Q A

/-- Fuel-`k` WP of a `RecFnSpec`-parameterized expression: maps each handle `S ↦ S.below k`
and delegates directly to `Expr.Wp`, preserving strict left-to-right evaluation, LIFO `defer_`,
`HF-01` `never`-call unwinding, and `AbortPost` verbatim. -/
def Expr.WpAt (k : Nat) {retTy t : HareTy} (ds : List DeferWp)
    (Q : Post t) (R : Post retTy) (A : AbortPost)
    (e : Expr Val Label RecFnSpec retTy t) (m : Mem 64) : Prop :=
  Expr.Wp ds Q R A (e.mapFn (fun _ _ S => S.below k)) m

/-- Fuel-`k` function body WP (`ds = []`). -/
def Func.wpBodyAt (k : Nat) {as : List HareTy} {r : HareTy}
    (body : Tup Val as → Expr Val Label RecFnSpec r r) : FnSpec as r :=
  fun args m Q A => Expr.WpAt k [] Q Q A (body args) m

/-- Pointwise fuel-indexed correctness obligation across a mutually recursive `FnBodies` group. -/
def FnBodies.WpRec : {sigs : List FnSig} →
    FnBodies Val Label RecFnSpec sigs → FnTup RecFnSpec sigs → Prop
  | [], .nil, () => True
  | _ :: _, .cons body rest, (S, Ss) =>
      (∀ k args m Q A, S k args m Q A → Func.wpBodyAt k body args m Q A) ∧
      FnBodies.WpRec rest Ss

/-- Fuel-indexed recursive module WP supporting arbitrary mixes of `letFn` and `letMutRec`. -/
def Module.WpRec {exports : List FnSig} :
    Module Val Label RecFnSpec exports → FnTup RecFnSpec exports → Prop
  | .letFn _ body rest, specs =>
      ∃ (S : RecFnSpec _ _),
        (∀ k args m Q A, S k args m Q A → Func.wpBodyAt k body args m Q A) ∧
        Module.WpRec (rest S) specs
  | .letMutRec _ bodies rest, specs =>
      ∃ (Ss : FnTup RecFnSpec _),
        FnBodies.WpRec (bodies Ss) Ss ∧
        Module.WpRec (rest Ss) specs
  | .export_ fns, specs =>
      TRel (fun _ spec f => ∀ k args m Q A, spec k args m Q A → f k args m Q A) specs fns

/-- Recursive WP semantics of a closed Hare Core module. -/
def ClosedModule.WpRec {exports : List FnSig} (M : ClosedModule exports)
    (specs : FnTup RecFnSpec exports) : Prop :=
  Module.WpRec (M Val Label RecFnSpec) specs

end

end LeanQbe.T.Frontend.Hare
