/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Frontend.C0.ToFlat
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import Std.Data.HashSet

/-!
# C++0 Surface Inline Attributes → `FnInlineAttr` & `InlineHint` (`Cpp.InlineAttr`)

Pure (non-`meta`) bridge wiring C++0 surface attributes (`[[gnu::always_inline]]`,
`__attribute__((always_inline))`, `[[gnu::noinline]]`, `__attribute__((noinline))`,
`[[gnu::cold]]`, `__attribute__((cold))`) onto `LeanQbe.T.FnInlineAttr` and `LeanQbe.T.InlineHint`:
* `collectCppInlineAttrs`: collects a deduplicated `FnInlineAttrs` association list from lowered
  `CppUnit` `FnDecl`s.
* `applyInlineHintsTFlat` / `applyInlineHintsTFlatFn`: rewrites `.auto` `TFlat.call` hints to the
  callee's explicit `InlineHint` (`alwaysInline`, `noinline` for `noinline`/`cold`, `inline`),
  paired with `wfCheck_applyInlineHints` proving `TFlat.wfCheck` preservation (`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-- Convert a parsed `CppInlineAttr` into core `LeanQbe.T.FnInlineAttr`. -/
@[expose] def CppInlineAttr.toFnInlineAttr : CppInlineAttr → FnInlineAttr
  | .auto => .auto
  | .inline_ => .inline
  | .noinline => .noinline
  | .alwaysInline => .alwaysInline
  | .cold => .cold

/-- Map a callee-level `FnInlineAttr` to the call-site `InlineHint` on `Expr.call`/`TFlat.call`.
Both `.noinline` and `.cold` emit call-site `.noinline` (while `FnInlineAttrs` retains `.cold`
distinctly for `InlineSitePlan`'s cold-branch heuristics). -/
@[expose] def fnAttrToCallHint : FnInlineAttr → InlineHint
  | .auto => .auto
  | .inline => .inline
  | .noinline => .noinline
  | .alwaysInline => .alwaysInline
  | .cold => .noinline

/-- Effective `FnInlineAttr` for a lowered C++0 `FnDecl`. Explicit `inlineAttr` takes priority;
otherwise non-`static` `inline` functions record `.inline` (while `static inline` functions may
also be AST-inlined by C0 unless marked `noinline`/`cold`). -/
def effectiveFnInlineAttr (fd : FnDecl) : FnInlineAttr :=
  match fd.inlineAttr with
  | .auto => if fd.isInline && !fd.isStatic then .inline else .auto
  | attr => attr.toFnInlineAttr

private def mergeSameTuFnInlineAttr (sym : Sym) (prev next : FnInlineAttr) :
    Except String FnInlineAttr :=
  match prev, next with
  | .auto, x | x, .auto => pure x
  | .inline, x | x, .inline => pure x
  | _, _ =>
    if prev == next then pure prev
    else throw s!"conflicting inline attributes for '{sym}'"

private def collectCppInlineAttrsCore (strict : Bool) (unit : CppUnit) :
    Except String FnInlineAttrs := do
  let mut map : Std.HashMap Sym FnInlineAttr := {}
  let mut order : List Sym := []
  for d in unit.decls do
    if let .fnDecl fd := d then
      let attr := effectiveFnInlineAttr fd
      if attr != .auto then
        match map.get? fd.name with
        | some prev =>
          match mergeSameTuFnInlineAttr fd.name prev attr with
          | .ok merged => map := map.insert fd.name merged
          | .error msg => if strict then throw msg
        | none =>
          map := map.insert fd.name attr
          order := order ++ [fd.name]
  pure (order.filterMap fun s => (map.get? s).map fun a => (s, a))

/-- Collect deduplicated `FnInlineAttrs` from a Pass-5b lowered `CppUnit`, merging forward
declarations with definitions and failing closed on conflicting explicit attributes. -/
def collectCppInlineAttrsChecked (unit : CppUnit) : Except String FnInlineAttrs :=
  collectCppInlineAttrsCore true unit

/-- Collect deduplicated `FnInlineAttrs` from a Pass-5b lowered `CppUnit`, merging forward
declarations with definitions. -/
def collectCppInlineAttrs (unit : CppUnit) : FnInlineAttrs :=
  match collectCppInlineAttrsCore false unit with
  | .ok attrs => attrs
  | .error _ => []

/-- Merge `FnInlineAttrs` across multiple translation units, keeping the first non-`.auto` entry
per symbol (failing closed on conflicting non-`.auto` attributes for the same symbol). -/
def mergeFnInlineAttrs (lists : List FnInlineAttrs) : Except String FnInlineAttrs := do
  let mut map : Std.HashMap Sym FnInlineAttr := {}
  let mut order : List Sym := []
  for attrs in lists do
    for (sym, attr) in attrs do
      if attr == .auto then continue
      match map.get? sym with
      | some prev =>
        if prev != attr then
          throw s!"conflicting inline attributes for '{sym}' across translation units"
      | none =>
        map := map.insert sym attr
        order := order ++ [sym]
  pure (order.filterMap fun s => (map.get? s).map fun a => (s, a))

mutual
  /-- Rewrite `.auto` `TFlat.call` hints using `attrs : FnInlineAttrs`, preserving all non-`.auto`
  explicit call-site hints and all de Bruijn indices identically. -/
  @[expose] def applyInlineHintsTFlat (attrs : FnInlineAttrs) {rs : List Ty} :
      TFlat rs → TFlat rs
    | .let_ op k => .let_ op (applyInlineHintsTFlat attrs k)
    | .roAddr sym k => .roAddr sym (applyInlineHintsTFlat attrs k)
    | .fnAddr sym k => .fnAddr sym (applyInlineHintsTFlat attrs k)
    | .load t a k => .load t a (applyInlineHintsTFlat attrs k)
    | .store v a k => .store v a (applyInlineHintsTFlat attrs k)
    | .call f bs args k h =>
      let h' := match h with
        | .auto => fnAttrToCallHint (lookupFnInlineAttr attrs f)
        | other => other
      .call f bs args (applyInlineHintsTFlat attrs k) h'
    | .callTable tbl bs idx args k =>
      .callTable tbl bs idx args (applyInlineHintsTFlat attrs k)
    | .callInd fn bs args k =>
      .callInd fn bs args (applyInlineHintsTFlat attrs k)
    | .stackalloc sz al ts body k =>
      .stackalloc sz al ts (applyInlineHintsTFlat attrs body) (applyInlineHintsTFlat attrs k)
    | .jnz c t e => .jnz c (applyInlineHintsTFlat attrs t) (applyInlineHintsTFlat attrs e)
    | .jump j args => .jump j args
    | .ret vs => .ret vs
    | .exit f args => .exit f args
    | .hlt => .hlt
    | .group bodies k =>
      .group (applyInlineHintsTBlocks attrs bodies) (applyInlineHintsTFlat attrs k)

  /-- Rewrite call hints inside `TBlocks`. -/
  @[expose] def applyInlineHintsTBlocks (attrs : FnInlineAttrs) {rs : List Ty} :
      {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
    | _, .nil => .nil
    | _, .cons b bs => .cons (applyInlineHintsTFlat attrs b) (applyInlineHintsTBlocks attrs bs)
end

mutual
  theorem wfCheck_applyInlineHintsTFlat (attrs : FnInlineAttrs) {rs : List Ty} :
      ∀ (tf : TFlat rs) (Γ : List Ty) (Δ : List (List Ty)),
        (applyInlineHintsTFlat attrs tf).wfCheck Γ Δ = tf.wfCheck Γ Δ
    | .let_ _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .roAddr _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .fnAddr _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .load _ _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .store _ _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .call _ _ _ k _, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .callTable _ _ _ _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .callInd _ _ _ k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck, wfCheck_applyInlineHintsTFlat attrs k]
    | .stackalloc _ _ _ b k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck,
        wfCheck_applyInlineHintsTFlat attrs b, wfCheck_applyInlineHintsTFlat attrs k]
    | .jnz _ t e, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck,
        wfCheck_applyInlineHintsTFlat attrs t, wfCheck_applyInlineHintsTFlat attrs e]
    | .jump _ _, _, _ => rfl
    | .ret _, _, _ => rfl
    | .exit _ _, _, _ => rfl
    | .hlt, _, _ => rfl
    | .group bs k, Γ, Δ => by
      simp only [applyInlineHintsTFlat, TFlat.wfCheck,
        wfCheck_applyInlineHintsTBlocks attrs bs, wfCheck_applyInlineHintsTFlat attrs k]

  theorem wfCheck_applyInlineHintsTBlocks (attrs : FnInlineAttrs) {rs : List Ty} :
      ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (Γ : List Ty) (Δ : List (List Ty)),
        (applyInlineHintsTBlocks attrs bs).wfCheck Γ Δ = bs.wfCheck Γ Δ
    | _, .nil, _, _ => rfl
    | _, .cons b bs, Γ, Δ => by
      simp only [applyInlineHintsTBlocks, TBlocks.wfCheck,
        wfCheck_applyInlineHintsTFlat attrs b, wfCheck_applyInlineHintsTBlocks attrs bs]
end

/-- Apply `FnInlineAttrs` call-site hints onto a `C0.TFlatFn`. -/
@[expose] def applyInlineHintsTFlatFn (attrs : FnInlineAttrs) (tff : C0.TFlatFn) : C0.TFlatFn :=
  if attrs.isEmpty then tff
  else { tff with flat := applyInlineHintsTFlat attrs tff.flat }

end LeanQbe.T.Frontend.C0.Cpp
