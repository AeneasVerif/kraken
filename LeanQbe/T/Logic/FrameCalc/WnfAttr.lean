/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import Lean.Meta.Sym.Simp
public meta import Lean.Meta.Sym.Grind
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Elab.Tactic.Location

/-!
# `wnf` Simpset Attributes & Shared `Sym.Simp` Location Runner (`FrameCalc.WnfAttr`)

Declares the declarative `Sym.Simp` attribute sets for `wnf` (word normal form):

* `@[wnf]` (`wnfExt`): unconditional word-to-`Nat`/`Int` homomorphism, comparison, negation normal
  form, and algebraic identity rules.
* `@[wnf_wrap]` (`wnfWrapExt`): conditional wrap-elimination, signed-extension, and exact-scaling
  cancellation rules whose side conditions are discharged by `wnf`'s bounded interval + `grind`
  discharger.

Also provides a generic `Sym.Simp` location driver (`FC.SymSimp.simpAtLocationSym`) shared by
`wnf` and future `Sym.Simp`-based normalizers (such as `upd_nf`) in both `by` and `sym =>` modes.
-/

set_option autoImplicit false

public meta section

namespace FC.Wnf

open Lean Meta

/-- Declarative `Sym.Simp` theorem set for unconditional `wnf` rules (`@[wnf]`). -/
initialize wnfExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf
    "Declarative Sym.Simp theorem set for unconditional word normal form (`wnf`) rewrites"

/-- Declarative `Sym.Simp` theorem set for conditional `wnf` wrap rules (`@[wnf_wrap]`). -/
initialize wnfWrapExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf_wrap
    "Declarative Sym.Simp theorem set for conditional `wnf` wrap/range elimination rules"

/-- Declarative `Sym.Simp` theorem set for extended `wnf_norm`/`wnf_omega` rewrites
(`@[wnf_ext]`). -/
initialize wnfNormExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf_ext
    "Declarative Sym.Simp theorem set for extended word normal form (`wnf_norm`) rewrites"

end FC.Wnf

namespace FC.SymSimp

open Lean Meta Elab Tactic

/-- Simplify one local hypothesis `fvarId` on `mvarId` using `simpExpr`, returning the updated
goal, `FVarSubst` (when `replaceLocalDecl` reallocated subsequent `FVarId`s), and diagnostics. -/
def simpHypOn {δ : Type} (mvarId : MVarId) (fvarId : FVarId)
    (simpExpr : MVarId → Expr → Sym.SymM (Expr × Option Expr × Array δ)) :
    Sym.SymM (MVarId × FVarSubst × Array δ) := mvarId.withContext do
  let some decl := (← getLCtx).find? fvarId
    | return (mvarId, {}, #[])
  let ty ← instantiateMVars decl.type
  let (ty', pf?, diags) ← simpExpr mvarId ty
  match pf? with
  | none => return (mvarId, {}, diags)
  | some hEq =>
    let res ← mvarId.replaceLocalDecl fvarId ty' hEq
    return (res.mvarId, res.subst, diags)

/-- Simplify the target of `mvarId` using `simpExpr`, accumulating diagnostics. -/
def simpTargetOn {δ : Type} (mvarId : MVarId)
    (simpExpr : MVarId → Expr → Sym.SymM (Expr × Option Expr × Array δ)) :
    Sym.SymM (MVarId × Array δ) := mvarId.withContext do
  let decl ← mvarId.getDecl
  let ty ← instantiateMVars decl.type
  let (ty', pf?, diags) ← simpExpr mvarId ty
  match pf? with
  | none => return (mvarId, diags)
  | some hEq =>
    let mvarNew ← mkFreshExprSyntheticOpaqueMVar ty' decl.userName
    let u ← getLevel ty
    mvarId.assign (mkApp4 (mkConst ``Eq.mpr [u]) ty ty' hEq mvarNew)
    return (mvarNew.mvarId!, diags)

/-- Generic `Sym.Simp` location driver (`⊢`, `at h ...`, `at *`) usable by `wnf`, `upd_nf`, and
other normalizers in both `TacticM` and `GrindTacticM` (`sym =>`).

Passes the current `MVarId` to `simpExpr` on every step so context-dependent dischargers can
refresh local bounds/E-graphs after earlier hypotheses are rewritten, and threads
`AssertAfterResult.subst` through remaining wildcard `FVarId`s so `replaceLocalDecl` never leaves
stale `FVarId`s. -/
def simpAtLocationSym {δ : Type} (tacName : String) (mvarId : MVarId) (loc : Location)
    (simpExpr : MVarId → Expr → Sym.SymM (Expr × Option Expr × Array δ)) :
    Sym.SymM (MVarId × Array δ) := do
  let mut cur := mvarId
  let mut allDiags : Array δ := #[]
  match loc with
  | .targets hyps simplifyTarget =>
    for hStx in hyps do
      let fvarId ← cur.withContext do
        let some decl := (← getLCtx).findFromUserName? hStx.getId
          | throwError "{tacName}: unknown hypothesis `{hStx}`"
        pure decl.fvarId
      let (cur', _, ds) ← simpHypOn cur fvarId simpExpr
      cur := cur'
      allDiags := allDiags ++ ds
    if simplifyTarget then
      let (cur', ds) ← simpTargetOn cur simpExpr
      cur := cur'
      allDiags := allDiags ++ ds
  | .wildcard =>
    let mut fvarIds ← cur.withContext do
      let mut ids := #[]
      for d in (← getLCtx) do
        if !d.isImplementationDetail && !d.isAuxDecl && (← isProp d.type) then
          let ty ← instantiateMVars d.type
          if ← FC.isSpatialHyp ty then continue
          ids := ids.push d.fvarId
      return ids
    for i in [:fvarIds.size] do
      let fid := fvarIds[i]!
      let (cur', subst, ds) ← simpHypOn cur fid simpExpr
      if cur' != cur then
        for j in [i + 1 : fvarIds.size] do
          if let .fvar newId := subst.get fvarIds[j]! then
            fvarIds := fvarIds.set! j newId
      cur := cur'
      allDiags := allDiags ++ ds
    let (cur', ds) ← simpTargetOn cur simpExpr
    cur := cur'
    allDiags := allDiags ++ ds
  return (cur, allDiags)

end FC.SymSimp

end

public section

namespace LeanQbe.T.FC.Wnf

theorem bv_ne_toNat {w : Nat} (a b : BitVec w) : (a ≠ b) = (a.toNat ≠ b.toNat) :=
  propext BitVec.toNat_ne

theorem nat_or_le_pow2_const {a b ha hb k c : Nat} (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hA : Nat.ble (ha + 1) (2 ^ k) = true) (hB : Nat.ble (hb + 1) (2 ^ k) = true)
    (hc : Nat.ble (2 ^ k - 1) c = true) : a ||| b ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt (Nat.or_lt_two_pow
    (Nat.lt_of_le_of_lt h1 (Nat.le_of_ble_eq_true hA))
    (Nat.lt_of_le_of_lt h2 (Nat.le_of_ble_eq_true hB)))) (Nat.le_of_ble_eq_true hc)

theorem nat_xor_le_pow2_const {a b ha hb k c : Nat} (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hA : Nat.ble (ha + 1) (2 ^ k) = true) (hB : Nat.ble (hb + 1) (2 ^ k) = true)
    (hc : Nat.ble (2 ^ k - 1) c = true) : a ^^^ b ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow
    (Nat.lt_of_le_of_lt h1 (Nat.le_of_ble_eq_true hA))
    (Nat.lt_of_le_of_lt h2 (Nat.le_of_ble_eq_true hB)))) (Nat.le_of_ble_eq_true hc)

end LeanQbe.T.FC.Wnf

end
