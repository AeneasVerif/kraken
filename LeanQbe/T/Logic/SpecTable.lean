/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module

/-!
# Pure Specification Table Leaf (`SpecTable`)

Minimal pure leaf defining `SpecEntry` rows, `SpecEntry.{ofFn,eff,cast,sig}`, and `Env.ofTable`
with zero `meta import`s, zero tactics, and zero separation-logic tactic dependencies so pure
specification modules (`Kissat/Spec/*`) can depend on `SpecEntry` without pulling `C0Step`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-- One row of a specification table: contract `spec` for symbol `name : as → rs`.
With `noExit := true` the row ignores the caller's exit continuation (`X`), as required by
`Compiled.fnSpec_noExit_id`. -/
structure SpecEntry where
  name : Sym
  as : List Ty
  rs : List Ty
  spec : Spec as rs
  noExit : Bool := false

/-- Table row for the module function `fn`. -/
abbrev SpecEntry.ofFn (fn : Fn) (spec : Spec fn.as fn.rs) (noExit : Bool := false) : SpecEntry :=
  ⟨fn.name, fn.as, fn.rs, spec, noExit⟩

/-- Effective contract of a row: `spec`, with `X := ⊥` when `noExit`. -/
def SpecEntry.eff (e : SpecEntry) : Spec e.as e.rs :=
  fun xs m Q X => e.spec xs m Q (if e.noExit then fun _ _ _ _ => False else X)

/-- `e.eff` transported along signature equalities. -/
def SpecEntry.cast (e : SpecEntry) {as bs : List Ty} (ha : e.as = as) (hr : e.rs = bs) :
    Spec as bs :=
  ha ▸ hr ▸ e.eff

/-- Signature triple `(name, as, rs)` of a specification row, matching `Fn.sig`. -/
def SpecEntry.sig (e : SpecEntry) : SigEntry :=
  (e.name, e.as, e.rs)

/-- First-match environment of a specification table (`False` off the table). -/
def Env.ofTable : List SpecEntry → Env
  | [] => fun _ _ _ _ _ _ _ => False
  | e :: es => fun f as bs xs m Q X =>
    (∃ h : e.name = f ∧ e.as = as ∧ e.rs = bs, e.cast h.2.1 h.2.2 xs m Q X) ∨
      (¬ (e.name = f ∧ e.as = as ∧ e.rs = bs) ∧ Env.ofTable es f as bs xs m Q X)

/-- Per-index contract table for an indirect `CallTable`: every entry `tbl.targets[i]? = some f`
satisfies `specs i` in environment `Γ`. -/
def Env.HasTable (Γ : Env) (tbl : CallTable) {as bs : List Ty}
    (specs : Nat → Spec as bs) : Prop :=
  ∀ (i : Nat) (f : Sym), tbl.targets[i]? = some f →
    ∀ xs m Q X, specs i xs m Q X → Γ f as bs xs m Q X

/-- Uniform polymorphic contract for an indirect `CallTable`: every target in `tbl.targets`
satisfies the same specification `spec`. -/
abbrev Env.HasUniformTable (Γ : Env) (tbl : CallTable) {as bs : List Ty}
    (spec : Spec as bs) : Prop :=
  Env.HasTable Γ tbl (fun _ => spec)

theorem Env.HasTable.of_sat {Γ : Env} {tbl : CallTable} {as bs : List Ty}
    {specs : Nat → Spec as bs}
    (h : ∀ (i : Nat) (f : Sym), tbl.targets[i]? = some f →
      ∀ xs m Q X, specs i xs m Q X → Γ f as bs xs m Q X) :
    Γ.HasTable tbl specs :=
  h

theorem Env.HasTable.lookup {Γ : Env} {tbl : CallTable} {as bs : List Ty}
    {specs : Nat → Spec as bs} (htbl : Γ.HasTable tbl specs)
    {i : Nat} {f : Sym} (hf : tbl.targets[i]? = some f)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hs : specs i xs m Q X) : Γ f as bs xs m Q X :=
  htbl i f hf xs m Q X hs

theorem Env.HasTable.wp_callTable {Γ : Env} {tbl : CallTable} {as bs rs : List Ty}
    {specs : Nat → Spec as bs} (htbl : Γ.HasTable tbl specs)
    {idx : Arg Val i32} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hlt : idx.val.toNat < tbl.targets.length)
    (hs : specs idx.val.toNat (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.callTable tbl idx args k) m := by
  refine ⟨tbl.targets[idx.val.toNat], List.getElem?_eq_getElem hlt, _, _, ?_,
    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  exact htbl idx.val.toNat tbl.targets[idx.val.toNat] (List.getElem?_eq_getElem hlt)
    (vals args) m _ X hs

theorem Env.HasUniformTable.of_forall {Γ : Env} {tbl : CallTable} {as bs : List Ty}
    {spec : Spec as bs}
    (h : ∀ f ∈ tbl.targets, ∀ xs m Q X, spec xs m Q X → Γ f as bs xs m Q X) :
    Γ.HasUniformTable tbl spec :=
  fun _ f hf => h f (List.mem_of_getElem? hf)

theorem Env.HasUniformTable.wp_callTable {Γ : Env} {tbl : CallTable} {as bs rs : List Ty}
    {spec : Spec as bs} (htbl : Γ.HasUniformTable tbl spec)
    {idx : Arg Val i32} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hlt : idx.val.toNat < tbl.targets.length)
    (hs : spec (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.callTable tbl idx args k) m :=
  Env.HasTable.wp_callTable htbl hlt hs

end LeanQbe.T
