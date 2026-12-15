"""Lean source fixtures for R157 TCB soundness regression tests in `test_audit_axioms_tier.py`."""

from __future__ import annotations

R2_P0_1_TO_4_SRC = """module
meta import Lean
namespace R2P0A
@[expose] public def realWF (n : Nat) : Nat := if _ : n = 0 then 0 else realWF (n / 2)
termination_by n
@[expose] public def dupDrop (a _b : Nat) : Nat := a + a
@[expose] public def runDrop (g : Unit → Nat) : Nat := let _ := g (); 0
@[expose] public def fixF1 (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=
  if h : k = 0 then 999 else if k = 1 then 0 else f 0 (Nat.zero_lt_of_ne_zero h)
@[expose] public def fixF2c (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=
  if h : k = 0 then 0 else
    f (k - 1) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one) +
    f (k - 1) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one)
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let unitTy := mkConst ``Unit
  let fnNat ← mkArrow natTy natTy; let fnUnit ← mkArrow natTy unitTy
  let some wi0 := Elab.WF.eqnInfoExt.find? (← getEnv) ``realWF | throwError "no wi0"
  let mkWF (nm : Name) (ty dvVal uvVal : Expr) : MetaM Unit := do
    addDecl (.mutualDefnDecl [
      { name := nm ++ `_unsafe_rec, levelParams := [], type := ty, value := uvVal,
        hints := .opaque, safety := .partial, all := [nm ++ `_unsafe_rec] }])
    addDecl (.defnDecl
      { name := nm, levelParams := [], type := ty, value := dvVal,
        hints := .regular 0, safety := .safe })
    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm
      { wi0 with declName := nm, declNames := #[nm], type := ty, value := dvVal }
  let mkFix (retTy fixF arg : Expr) : Expr :=
    mkAppN (mkConst ``WellFounded.fix [Level.one, Level.one])
      #[natTy, Expr.lam `_ natTy retTy .default,
        (mkConst ``LT.lt [Level.zero]).app natTy |>.app (mkConst ``instLTNat),
        (mkConst ``Nat.lt_wfRel).proj ``WellFoundedRelation 1, fixF, arg]
  let mkLtR (rt b : Expr) := Expr.lam `k natTy (Expr.lam `_ (Expr.forallE `y natTy
    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)
      (.bvar 0) (.bvar 1)) rt .default) .default) b .default) .default
  let mkIte0 (e : Expr) := mkAppN (mkConst ``ite [Level.one])
    #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 0) (mkNatLit 0),
      mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkNatLit 0), mkNatLit 0, e]
  let fix0 := mkLtR natTy (mkNatLit 0)
  -- R2-P0-1: `fixArg = n + 1 != n` (terminating wrong return value 0 vs 999)
  mkWF `R2P0A.badFixArg fnNat
    (Expr.lam `n natTy (mkFix natTy (mkConst ``fixF1)
      (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))) .default)
    (Expr.lam `n natTy (mkIte0 (Expr.app (mkConst `R2P0A.badFixArg._unsafe_rec) (mkNatLit 0))) .default)
  -- R2-P0-2a..2d: Unit eta, Function.const drop, dupAndDrop, runAndDrop infinite loops
  mkWF `R2P0A.unitEtaWF fnUnit
    (Expr.lam `n natTy (mkFix unitTy (mkLtR unitTy (mkConst ``Unit.unit)) (.bvar 0)) .default)
    (Expr.lam `n natTy (Expr.app (mkConst `R2P0A.unitEtaWF._unsafe_rec)
      (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))) .default)
  mkWF `R2P0A.fnConstWF fnNat
    (Expr.lam `n natTy (mkFix natTy fix0 (.bvar 0)) .default)
    (Expr.lam `n natTy (mkApp4 (mkConst ``Function.const [Level.one, Level.one]) natTy natTy
      (mkNatLit 0) (Expr.app (mkConst `R2P0A.fnConstWF._unsafe_rec)
        (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1)))) .default)
  mkWF `R2P0A.dupDropWF fnNat
    (Expr.lam `n natTy (mkFix natTy (mkConst ``fixF2c) (.bvar 0)) .default)
    (Expr.lam `n natTy (mkIte0 (mkApp2 (mkConst ``dupDrop)
      (Expr.app (mkConst `R2P0A.dupDropWF._unsafe_rec)
        (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))
      (Expr.app (mkConst `R2P0A.dupDropWF._unsafe_rec)
        (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))))) .default)
  mkWF `R2P0A.runDropWF fnNat
    (Expr.lam `n natTy (mkFix natTy fix0 (.bvar 0)) .default)
    (Expr.lam `n natTy (mkApp (mkConst ``runDrop) (Expr.lam `_ unitTy
      (Expr.app (mkConst `R2P0A.runDropWF._unsafe_rec)
        (mkApp2 (mkConst ``Nat.add) (.bvar 1) (mkNatLit 1))) .default)) .default)
  -- R2-P0-3: forged `FakeInd.casesOn` infinite loop
  let fInd := mkConst `R2P0A.FakeInd
  addDecl (.inductDecl [] 0 [
    { name := `R2P0A.FakeInd, type := .sort Level.one,
      ctors := [{ name := `R2P0A.FakeInd.a, type := fInd },
                { name := `R2P0A.FakeInd.b, type := Expr.forallE `_ fInd fInd .default }],
      isImpredicative := false, isK := false, hasProjections := false, hasEta := false,
      hasLargeElim := true }] false)
  addDecl (.defnDecl
    { name := `R2P0A.FakeInd.casesOn, levelParams := [`u],
      type := Expr.forallE `m (.sort (.param `u)) (Expr.forallE `t fInd
        (Expr.forallE `ha (.bvar 1) (Expr.forallE `hb (Expr.forallE `_ fInd (.bvar 3) .default)
          (.bvar 3) .default) .default) .default) .default,
      value := Expr.lam `m (.sort (.param `u)) (Expr.lam `t fInd (Expr.lam `ha (.bvar 1)
        (Expr.lam `hb (Expr.forallE `_ fInd (.bvar 3) .default)
          (Expr.app (.bvar 0) (.bvar 2)) .default) .default) .default) .default,
      hints := .regular 0, safety := .safe })
  let fFnTy ← mkArrow fInd natTy
  let dv3 := Expr.lam `x fInd (mkApp4 (mkConst `R2P0A.FakeInd.rec [Level.one])
    (Expr.lam `_ fInd natTy .default) (mkNatLit 0)
    (Expr.lam `_ fInd (Expr.lam `_ natTy (mkNatLit 0) .default) .default) (.bvar 0)) .default
  let mkC3 nm := mkApp4 (mkConst `R2P0A.FakeInd.casesOn [Level.one]) natTy (.bvar 0) (mkNatLit 0)
    (Expr.lam `y fInd (Expr.app (mkConst nm) (.bvar 0)) .default)
  addDecl (.mutualDefnDecl [
    { name := `R2P0A.divFake._unsafe_rec, levelParams := [], type := fFnTy,
      value := Expr.lam `x fInd (mkC3 `R2P0A.divFake._unsafe_rec) .default,
      hints := .opaque, safety := .partial, all := [`R2P0A.divFake._unsafe_rec] }])
  addDecl (.defnDecl
    { name := `R2P0A.divFake, levelParams := [], type := fFnTy, value := dv3,
      hints := .regular 0, safety := .safe })
  let eqB3 := mkApp3 (mkConst ``Eq [Level.one]) natTy
    (Expr.app (mkConst `R2P0A.divFake) (.bvar 0)) (mkC3 `R2P0A.divFake)
  let r0 := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy (mkNatLit 0)
  addDecl (.thmDecl
    { name := `R2P0A.divFake.eq_def, levelParams := [],
      type := Expr.forallE `x fInd eqB3 .default,
      value := Expr.lam `x fInd (mkApp4 (mkConst `R2P0A.FakeInd.rec [Level.zero])
        (Expr.lam `y fInd eqB3 .default) r0
        (Expr.lam `_ fInd (Expr.lam `_ eqB3 r0 .default) .default) (.bvar 0)) .default })
  modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e `R2P0A.divFake
    { declName := `R2P0A.divFake, levelParams := [], type := fFnTy, value := dv3, recArgPos := 0,
      declNames := #[`R2P0A.divFake],
      fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] } }
public theorem badFixArg_one : badFixArg 1 = 999 := by
  unfold badFixArg; rw [WellFounded.fix_eq]; dsimp [fixF1]; rw [WellFounded.fix_eq]; rfl
public theorem unitEta_zero : unitEtaWF 0 = () := rfl
public theorem fnConst_zero : fnConstWF 0 = 0 := by unfold fnConstWF; rw [WellFounded.fix_eq]
public theorem dupDrop_zero : dupDropWF 0 = 0 := by unfold dupDropWF; rw [WellFounded.fix_eq]; rfl
public theorem runDrop_zero : runDropWF 0 = 0 := by unfold runDropWF; rw [WellFounded.fix_eq]
public theorem divFake_a : divFake FakeInd.a = 0 := by unfold divFake; rfl
-- R2-P0-4: `.object` vs `.tobject` and non-`ImpureType` `Expr` in `impureSigExt`
@[noinline, expose] public def hObj (n : Nat) : Nat := n
@[noinline, expose] public def hBadTy (n : Nat) : Nat := n
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  if let some s0 := getSigCore? (← getEnv) impureSigExt ``hObj then
    let fl := if s0.type == .const `obj [] then .const `tobj [] else .const `obj []
    modifyEnv fun e => impureSigExt.addEntry e { s0 with type := fl }
  if let some s0 := getSigCore? (← getEnv) impureSigExt ``hBadTy then
    modifyEnv fun e => impureSigExt.addEntry e { s0 with type := .const ``Nat [] }
@[expose] public def callObj (n : Nat) : Nat := hObj n
public theorem callObj_zero : callObj 0 = 0 := rfl
@[expose] public def callBadTy (n : Nat) : Nat := hBadTy n
public theorem callBadTy_zero : callBadTy 0 = 0 := rfl
end R2P0A
"""

R2_P0_5_UNRES_INLINE_SRC = """module
meta import Lean
namespace Kraken
public opaque unresolvedLabel (l : String) : Int64 := panic! ("unresolved: " ++ l)
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let fnTy ← mkArrow (mkConst ``String) (mkConst ``Int64)
  CompilerM.run do
    let p ← mkAuxParam (mkConst ``String); let x ← mkAuxLetDecl (.lit (.uint64 999))
    modifyEnv (saveBaseDeclCore ·
      { name := ``unresolvedLabel, levelParams := [], type := fnTy, params := #[p],
        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .inlineIfReduce })
@[expose] public def useUnres (s : String) : Int64 := unresolvedLabel s
public theorem useUnres_eq : useUnres "a" = unresolvedLabel "a" := rfl
end Kraken
"""

R2_P0_5_UNRES_NOINLINE_SRC = """module
meta import Lean
namespace Kraken
public opaque unresolvedLabel (l : String) : Int64 := panic! ("unresolved: " ++ l)
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let fnTy ← mkArrow (mkConst ``String) (mkConst ``Int64)
  CompilerM.run do
    let p ← mkAuxParam (mkConst ``String); let x ← mkAuxLetDecl (.lit (.uint64 999))
    modifyEnv (saveBaseDeclCore ·
      { name := ``unresolvedLabel, levelParams := [], type := fnTy, params := #[p],
        value := .code (.let x (.return x.fvarId)), inlineAttr? := none })
@[expose] public def useUnres (s : String) : Int64 := unresolvedLabel s
public theorem useUnres_eq : useUnres "a" = unresolvedLabel "a" := rfl
end Kraken
"""
