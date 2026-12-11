/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Machine
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Basic

/-!
# Weakest-Precondition Combinators & Scalar Helpers Over Verbatim `Upstream` TCB (`UpstreamWp`)

Thin, non-invasive definitions layered strictly *above* the unmodified AeneasBelt
`Upstream.Lang.Machine` + `Upstream.Mem.Basic` (`Specr` + `MiniRust`, excluding `TreeBorrows`)
operational semantics (`<= std3`, `0` sorry, `0` axiom):
- Type alias `Ty := _root_.MiniRust.Ty`, `BasicProv`, and integer shorthands `u8IntTy`, `u64IntTy`.
- Total-correctness I/O-free `SpecTreeWp` and `NdResultMWp` transformers (`panic` ↦ `False`,
  `.write` ↦ `False`, demonic `pick` ↦ `∀`, angelic `predict` ↦ `∃`).
- Pure total integer/relational evaluation helpers (`evalPureIntBinOp`, `evalPureRelOp`)
  matching `MiniRust.GlobalEnv.{evalIntBinOp,evalRelOp}` + `IntType.bringInBounds`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-- Shadow `LeanQbe.T.Ty` inside `LeanQbe.T.Frontend.MiniRustSpec` with `MiniRust.Ty`
(QBE's `LeanQbe.T.Ty` is referenced as `QTy`). -/
abbrev Ty := _root_.MiniRust.Ty

/-- Shorthand for `BasicMem` pointer provenance (`AllocId × Unit`). -/
abbrev BasicProv := MiniRust.BasicProvenance Unit

/-- Unsigned 8-bit integer type (`u8`). -/
abbrev u8IntTy : IntType := ⟨.Unsigned, Size.fromBytesConst 1⟩

/-- Unsigned 64-bit integer type (`u64`). -/
abbrev u64IntTy : IntType := ⟨.Unsigned, Size.fromBytesConst 8⟩

/-- Weakest-precondition interpretation of a single finite I/O-free `SpecTree Prov` tree:
- `.ret r` ↦ `Q r`
- `.vis (.panic _) _` ↦ `False`
- `.vis (.write _ _) _` ↦ `False` (pure compiled functions emit zero `DynWrite` I/O events;
  whole-program `PrintStdout`/`PrintStderr` I/O is verified via `Specr.SafeStepsIO`)
- `.vis (.pick _ _ _) k` ↦ `∀ x, SpecTreeWp Q (k x)` (demonic)
- `.vis (.predict _ _) k` ↦ `∃ x, SpecTreeWp Q (k x)` (angelic). -/
def SpecTreeWp {Prov R : Type} (Q : R → Prop) : SpecTree Prov R → Prop
  | .ret r => Q r
  | .vis (.panic _) _ => False
  | .vis (.write _ _) _ => False
  | .vis (.pick _ _ _) k => ∀ x, SpecTreeWp Q (k x)
  | .vis (.predict _ _) k => ∃ x, SpecTreeWp Q (k x)

/-- Weakest-precondition interpretation of `NdResultM Prov α`:
- `.ok a` ↦ `Q a`
- `.error .Abort` ↦ `A`
- `.error _` (`.Ub`, `.IllFormed`, `.Deadlock`, `.MemoryLeak`) ↦ `False`. -/
def NdResultMWp {Prov α : Type} (Q : α → Prop) (A : Prop) (m : NdResultM Prov α) : Prop :=
  SpecTreeWp (fun r => match r with
    | .ok a => Q a
    | .error .Abort => A
    | .error _ => False) m.run

/-- Pure counterpart to `GlobalEnv.evalIntBinOp` followed by `it.bringInBounds`
(matching `GlobalEnv.evalBinOpLang` in `Upstream/Lang/LangStep.lean`). -/
def evalPureIntBinOp (op : IntBinOp) (it : IntType) (l r : Int) : Option Int :=
  let bits : Int := it.size.bits
  match op with
  | .Add => some (it.bringInBounds (l + r))
  | .AddUnchecked => if it.canRepresent (l + r) then some (l + r) else none
  | .Sub => some (it.bringInBounds (l - r))
  | .SubUnchecked => if it.canRepresent (l - r) then some (l - r) else none
  | .Mul => some (it.bringInBounds (l * r))
  | .MulUnchecked => if it.canRepresent (l * r) then some (l * r) else none
  | .Div =>
      if r == 0 then none
      else
        let q := SpecInt.tdiv l r
        if it.canRepresent q then some q else none
  | .DivExact =>
      if r == 0 then none
      else
        let q := SpecInt.tdiv l r
        if !it.canRepresent q then none
        else if SpecInt.tmod l r != 0 then none
        else some q
  | .Rem =>
      if r == 0 then none
      else
        let q := SpecInt.tdiv l r
        if it.canRepresent q then some (it.bringInBounds (SpecInt.tmod l r)) else none
  | .Shl =>
      let shift := SpecInt.remEuclid r bits
      some (it.bringInBounds (l * (2 ^ shift.toNat)))
  | .ShlUnchecked =>
      if 0 ≤ r && r < bits then some (it.bringInBounds (l * (2 ^ r.toNat)))
      else none
  | .Shr =>
      let shift := SpecInt.remEuclid r bits
      some (it.bringInBounds (Int.fdiv l (2 ^ shift.toNat)))
  | .ShrUnchecked =>
      if 0 ≤ r && r < bits then some (it.bringInBounds (Int.fdiv l (2 ^ r.toNat)))
      else none
  | .BitAnd => some (it.bringInBounds (SpecInt.bitAnd l r))
  | .BitOr => some (it.bringInBounds (SpecInt.bitOr l r))
  | .BitXor => some (it.bringInBounds (SpecInt.bitXor l r))

/-- Pure boolean relational comparison on `Int` (`none` for 3-way `.Cmp`). -/
def evalPureRelOp (op : RelOp) (l r : Int) : Option Bool :=
  match op with
  | .Lt => some (decide (l < r))
  | .Gt => some (decide (l > r))
  | .Le => some (decide (l ≤ r))
  | .Ge => some (decide (l ≥ r))
  | .Eq => some (l == r)
  | .Ne => some (l != r)
  | .Cmp => none

end

public section

theorem SpecTreeWp.mono {Prov R : Type} {P Q : R → Prop}
    (hPQ : ∀ r, P r → Q r) {t : SpecTree Prov R} (ht : SpecTreeWp P t) :
    SpecTreeWp Q t := by
  induction t with
  | ret r => exact hPQ r ht
  | vis q k ih =>
      cases q with
      | panic _ => exact False.elim ht
      | write _ _ => exact False.elim ht
      | pick _ _ _ => exact fun x => ih x (ht x)
      | predict _ _ =>
          rcases ht with ⟨x, hx⟩
          exact ⟨x, ih x hx⟩

theorem SpecTreeWp.bind {Prov α β : Type} {Q : β → Prop}
    {t : SpecTree Prov α} {f : α → SpecTree Prov β} :
    SpecTreeWp Q (t >>= f) ↔ SpecTreeWp (fun a => SpecTreeWp Q (f a)) t := by
  change SpecTreeWp Q (ITree.bind t f) ↔ _
  induction t with
  | ret a => exact Iff.rfl
  | vis q k ih =>
      cases q with
      | panic _ => exact Iff.rfl
      | write _ _ => exact Iff.rfl
      | pick _ _ _ =>
          exact ⟨fun h x => (ih x).mp (h x), fun h x => (ih x).mpr (h x)⟩
      | predict _ _ =>
          exact ⟨fun ⟨x, hx⟩ => ⟨x, (ih x).mp hx⟩, fun ⟨x, hx⟩ => ⟨x, (ih x).mpr hx⟩⟩

theorem NdResultMWp.mono {Prov α : Type} {Q Q' : α → Prop} {A A' : Prop}
    (hQ : ∀ a, Q a → Q' a) (hA : A → A') {m : NdResultM Prov α}
    (h : NdResultMWp Q A m) : NdResultMWp Q' A' m := by
  refine SpecTreeWp.mono ?_ h
  intro r hr
  cases r with
  | ok a => exact hQ a hr
  | error e =>
      cases e with
      | Abort => exact hA hr
      | _ => exact hr

end

end LeanQbe.T.Frontend.MiniRustSpec
