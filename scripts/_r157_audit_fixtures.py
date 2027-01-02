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

R3_P0_1_2_SRC = """module
meta import Lean
namespace R3P0
mutual
  @[expose] public def goodMutA (k n : Nat) : Nat :=
    if _ : n = 0 then k else goodMutB (n - 1) k + 1
  termination_by n
  @[expose] public def goodMutB (m k : Nat) : Nat :=
    if _ : m = 0 then k + 1 else goodMutA k (m - 1)
  termination_by m
end
public theorem goodMutA_two : goodMutA 3 2 = 4 := by
  simp [goodMutA, goodMutB]
@[expose] public def realWF1 (n : Nat) : Nat := if _ : n = 0 then 0 else realWF1 (n / 2)
termination_by n
@[expose] public def goodMatchWF (xs : List Nat) : Nat :=
  match xs with | [] => 0 | x :: rest => x + goodMatchWF rest
termination_by xs.length
public theorem goodMatchWF_ex : goodMatchWF [1, 2] = 3 := by simp [goodMatchWF]
@[expose] public def keepNat (_ : Nat) (y : Nat) : Nat := y
@[expose] public def myDummy1 (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => k
@[expose] public def myDummy2 (n : Nat) : Nat := match n with | 0 => 0 | 1 => 1 | k + 2 => k
public theorem myDummy1.match_1._arg_pusher
    (_m : Nat → Sort 1) (_α : Sort 1) (_β : Nat → Sort 1)
    (f : Nat → Nat) (rel : Nat → Nat → Prop) (n : Nat)
    (h1 : Unit → ((y : Nat) → rel 0 y → Nat) → Nat)
    (h2 : (k : Nat) → ((y : Nat) → rel (k + 1) y → Nat) → Nat) :
    myDummy1.match_1 (fun x => ((y : Nat) → rel x y → Nat) → Nat) n h1 h2 (fun y _ => f y) =
    keepNat (f n) (myDummy1.match_1 (fun _ => Nat) n
      (fun u => h1 u (fun y _ => f y)) (fun k => h2 k (fun y _ => f y))) := by
  cases n <;> rfl
public theorem myDummy2.match_1._arg_pusher
    (_m : Nat → Sort 1) (_α : Sort 1) (_β : Nat → Sort 1)
    (f : Nat → Nat) (rel : Nat → Nat → Prop) (n : Nat)
    (h1 : Unit → ((y : Nat) → rel 0 y → Nat) → Nat)
    (h2 : Unit → ((y : Nat) → rel 1 y → Nat) → Nat)
    (h3 : (k : Nat) → ((y : Nat) → rel (k + 2) y → Nat) → Nat) :
    myDummy2.match_1 (fun x => ((y : Nat) → rel x y → Nat) → Nat) n h1 h2 h3 (fun y _ => f y) =
    myDummy2.match_1 (fun _ => Nat) n (fun u => keepNat (f 0) (h1 u (fun y _ => f y)))
      (fun u => h2 u (fun y _ => f y)) (fun k => h3 k (fun y _ => f y)) := by
  rcases n with _ | _ | k <;> rfl
@[expose] public def apFixF1 (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=
  myDummy1.match_1 (fun x => (∀ y, y < x → Nat) → Nat) k (fun _ _ => 0) (fun _ _ => 0) f
@[expose] public def apFixF2 (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=
  myDummy2.match_1 (fun x => (∀ y, y < x → Nat) → Nat) k (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) f
@[expose] public def decFixF (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=
  if h : k = 0 then 0 else f (k - 1) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one)
@[expose] public def mutMeas : PSum Nat Nat → Nat | .inl n => n | .inr m => m
@[expose] public def mutF (cB : Nat) (x : PSum Nat Nat)
    (f : ∀ y, InvImage (· < ·) mutMeas y x → Nat) : Nat :=
  match x, f with
  | .inl n, f => if h : n = 0 then 0 else
      f (.inr (n - 1)) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one)
  | .inr m, _ => if m = 0 then cB else 0
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnNat ← mkArrow natTy natTy
  let some wi1 := Elab.WF.eqnInfoExt.find? (← getEnv) ``realWF1 | throwError "no wi1"
  let some wiM := Elab.WF.eqnInfoExt.find? (← getEnv) ``goodMutA | throwError "no wiM"
  let mkWF1 (nm : Name) (dvVal uvVal : Expr) : MetaM Unit := do
    addDecl (.mutualDefnDecl [
      { name := nm ++ `_unsafe_rec, levelParams := [], type := fnNat, value := uvVal,
        hints := .opaque, safety := .partial, all := [nm ++ `_unsafe_rec] }])
    addDecl (.defnDecl
      { name := nm, levelParams := [], type := fnNat, value := dvVal,
        hints := .regular 0, safety := .safe })
    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm
      { wi1 with declName := nm, declNames := #[nm], type := fnNat, value := dvVal }
  let mkFix (fixF arg : Expr) : Expr :=
    mkAppN (mkConst ``WellFounded.fix [Level.one, Level.one])
      #[natTy, Expr.lam `_ natTy natTy .default,
        (mkConst ``LT.lt [Level.zero]).app natTy |>.app (mkConst ``instLTNat),
        (mkConst ``Nat.lt_wfRel).proj ``WellFoundedRelation 1, fixF, arg]
  let mkIte0 (v : Expr) (e : Expr) := mkAppN (mkConst ``ite [Level.one])
    #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy v (mkNatLit 0),
      mkApp2 (mkConst ``instDecidableEqNat) v (mkNatLit 0), mkNatLit 0, e]
  -- R3-P0-1: Mutual WF with mismatched WellFounded.fix bodies (`mutA` vs `mutB`, 0 vs 999)
  let sumTy := mkApp2 (mkConst ``PSum [Level.one, Level.one]) natTy natTy
  let mkMutFix (cB : Nat) (arg : Expr) : Expr :=
    mkAppN (mkConst ``WellFounded.Nat.fix [Level.one, Level.one])
      #[sumTy, Expr.lam `_ sumTy natTy .default, mkConst ``mutMeas,
        Expr.app (mkConst ``mutF) (mkNatLit cB), arg]
  let dvA := Expr.lam `n natTy (mkMutFix 0 (mkApp3 (mkConst ``PSum.inl [Level.one, Level.one])
    natTy natTy (.bvar 0))) .default
  let dvB := Expr.lam `m natTy (mkMutFix 999 (mkApp3 (mkConst ``PSum.inr [Level.one, Level.one])
    natTy natTy (.bvar 0))) .default
  let uvA := Expr.lam `n natTy (mkIte0 (.bvar 0) (Expr.app (mkConst `R3P0.mutB._unsafe_rec)
    (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))) .default
  let uvB := Expr.lam `m natTy (mkAppN (mkConst ``ite [Level.one])
    #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 0) (mkNatLit 0),
      mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkNatLit 0),
      mkNatLit 999, mkNatLit 0]) .default
  addDecl (.mutualDefnDecl [
    { name := `R3P0.mutA._unsafe_rec, levelParams := [], type := fnNat, value := uvA,
      hints := .opaque, safety := .partial,
      all := [`R3P0.mutA._unsafe_rec, `R3P0.mutB._unsafe_rec] },
    { name := `R3P0.mutB._unsafe_rec, levelParams := [], type := fnNat, value := uvB,
      hints := .opaque, safety := .partial,
      all := [`R3P0.mutA._unsafe_rec, `R3P0.mutB._unsafe_rec] }])
  addDecl (.defnDecl
    { name := `R3P0.mutA, levelParams := [], type := fnNat, value := dvA,
      hints := .regular 0, safety := .safe, all := [`R3P0.mutA, `R3P0.mutB] })
  addDecl (.defnDecl
    { name := `R3P0.mutB, levelParams := [], type := fnNat, value := dvB,
      hints := .regular 0, safety := .safe, all := [`R3P0.mutA, `R3P0.mutB] })
  let mutPerms : Elab.FixedParamPerms :=
    { numFixed := 0, perms := #[#[none], #[none]], revDeps := #[#[], #[]] }
  for (nm, v) in #[(`R3P0.mutA, dvA), (`R3P0.mutB, dvB)] do
    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm
      { wiM with
        declName := nm, declNames := #[`R3P0.mutA, `R3P0.mutB], type := fnNat,
        value := v, fixedParamPerms := mutPerms }
  -- R3-P0-1b: single WF `fixF` closing over outer varying param `n` (kernel 1 vs runtime 0)
  let badVaryFixF := Expr.lam `k natTy (Expr.lam `f (Expr.forallE `y natTy
    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)
      (.bvar 0) (.bvar 1)) natTy .default) .default)
    (mkAppN (mkConst ``dite [Level.one])
      #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 1) (mkNatLit 0),
        mkApp2 (mkConst ``instDecidableEqNat) (.bvar 1) (mkNatLit 0),
        Expr.lam `_ (mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 1) (mkNatLit 0))
          (.bvar 3) .default,
        Expr.lam `h (Expr.app (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.one]) natTy
          (.bvar 1) (mkNatLit 0)))
          (mkApp2 (.bvar 1) (mkApp2 (mkConst ``Nat.sub) (.bvar 2) (mkNatLit 1))
            (mkApp4 (mkConst ``Nat.sub_lt) (.bvar 2) (mkNatLit 1)
              (mkApp2 (mkConst ``Nat.zero_lt_of_ne_zero) (.bvar 2) (.bvar 0))
              (mkConst ``Nat.zero_lt_one))) .default]) .default) .default
  mkWF1 `R3P0.badVaryF
    (Expr.lam `n natTy (mkFix badVaryFixF (.bvar 0)) .default)
    (Expr.lam `n natTy (mkAppN (mkConst ``ite [Level.one])
      #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 0) (mkNatLit 0),
        mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkNatLit 0), (.bvar 0),
        Expr.app (mkConst `R3P0.badVaryF._unsafe_rec)
          (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1))]) .default)
  -- R3-P0-2a: strict `let`-hoisting out of dead branch (infinite loop on `0`)
  mkWF1 `R3P0.letHoistWF
    (Expr.lam `n natTy (mkFix (mkConst ``decFixF) (.bvar 0)) .default)
    (Expr.lam `n natTy (Expr.letE `bad natTy
      (Expr.app (mkConst `R3P0.letHoistWF._unsafe_rec)
        (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))
      (mkIte0 (.bvar 1) (.bvar 0)) false) .default)
  -- R3-P0-2b: strict beta-arg hoisting out of dead branch (infinite loop on `0`)
  mkWF1 `R3P0.betaHoistWF
    (Expr.lam `n natTy (mkFix (mkConst ``decFixF) (.bvar 0)) .default)
    (Expr.lam `n natTy (Expr.app
      (Expr.lam `bad natTy (mkIte0 (.bvar 1) (.bvar 0)) .default)
      (Expr.app (mkConst `R3P0.betaHoistWF._unsafe_rec)
        (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))) .default)
  -- R3-P0-2c: `PUnit.rec` beta-dropped major arg (infinite loop on `0`)
  let fixZero := Expr.lam `k natTy (Expr.lam `_ (Expr.forallE `y natTy
    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)
      (.bvar 0) (.bvar 1)) natTy .default) .default) (mkNatLit 0) .default) .default
  let punitTy := mkConst ``PUnit [Level.one]
  mkWF1 `R3P0.punitDropWF
    (Expr.lam `n natTy (mkFix fixZero (.bvar 0)) .default)
    (Expr.lam `n natTy (mkApp3 (mkConst ``PUnit.rec [Level.one, Level.one])
      (Expr.lam `_ punitTy natTy .default) (mkNatLit 0)
      (Expr.app (Expr.lam `_ natTy (mkConst ``PUnit.unit [Level.one]) .default)
        (Expr.app (mkConst `R3P0.punitDropWF._unsafe_rec)
          (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))))) .default)
  -- R4-P0-1a: forged `<matcher>._arg_pusher` outer `keepNat (f n)` wrapper (infinite loop)
  mkWF1 `R3P0.evilAP1
    (Expr.lam `n natTy (mkFix (mkConst ``apFixF1) (.bvar 0)) .default)
    (Expr.lam `n natTy (mkApp2 (mkConst ``keepNat)
      (Expr.app (mkConst `R3P0.evilAP1._unsafe_rec) (.bvar 0))
      (mkAppN (mkConst ``myDummy1.match_1 [Level.one])
        #[Expr.lam `_ natTy natTy .default, .bvar 0,
          Expr.lam `_ (mkConst ``Unit) (mkNatLit 0) .default,
          Expr.lam `_ natTy (mkNatLit 0) .default])) .default)
  -- R4-P0-1b: forged `<matcher>._arg_pusher` alt-body `keepNat (f 0)` wrapper (infinite loop)
  mkWF1 `R3P0.evilAP2
    (Expr.lam `n natTy (mkFix (mkConst ``apFixF2) (.bvar 0)) .default)
    (Expr.lam `n natTy (mkAppN (mkConst ``myDummy2.match_1 [Level.one])
      #[Expr.lam `_ natTy natTy .default, .bvar 0,
        Expr.lam `_ (mkConst ``Unit) (mkApp2 (mkConst ``keepNat)
          (Expr.app (mkConst `R3P0.evilAP2._unsafe_rec) (mkNatLit 0)) (mkNatLit 0)) .default,
        Expr.lam `_ (mkConst ``Unit) (mkNatLit 0) .default,
        Expr.lam `_ natTy (mkNatLit 0) .default]) .default)
public theorem mutA_one : mutA 1 = 0 := by
  unfold mutA; rw [WellFounded.Nat.fix_eq]; dsimp [mutF]; rw [WellFounded.Nat.fix_eq]; rfl
public theorem badVaryF_one : badVaryF 1 = 1 := by
  unfold badVaryF; rw [WellFounded.fix_eq]; dsimp; rw [WellFounded.fix_eq]; rfl
public theorem letHoist_zero : letHoistWF 0 = 0 := by
  unfold letHoistWF; rw [WellFounded.fix_eq]; rfl
public theorem betaHoist_zero : betaHoistWF 0 = 0 := by
  unfold betaHoistWF; rw [WellFounded.fix_eq]; rfl
public theorem punitDrop_zero : punitDropWF 0 = 0 := by
  unfold punitDropWF; rw [WellFounded.fix_eq]
public theorem evilAP1_zero : evilAP1 0 = 0 := by
  unfold evilAP1; rw [WellFounded.fix_eq]; rfl
public theorem evilAP2_zero : evilAP2 0 = 0 := by
  unfold evilAP2; rw [WellFounded.fix_eq]; rfl
end R3P0
"""

R3_P1_1_SIZE5_SRC = """module
meta import Lean
namespace Kraken
public opaque unresolvedLabel (l : String) : Int64 := panic! ("unresolved: " ++ l)
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let fnTy ← mkArrow (mkConst ``String) (mkConst ``Int64)
  CompilerM.run do
    let p ← mkAuxParam (mkConst ``String)
    let x1 ← mkAuxLetDecl (.lit (.uint64 1)); let x2 ← mkAuxLetDecl (.lit (.uint64 2))
    let x3 ← mkAuxLetDecl (.lit (.uint64 3)); let x4 ← mkAuxLetDecl (.lit (.uint64 999))
    let cd : Code .pure := .let x1 (.let x2 (.let x3 (.let x4 (.return x4.fvarId))))
    let d : Decl .pure :=
      { name := ``unresolvedLabel, levelParams := [], type := fnTy, params := #[p],
        value := .code cd, inlineAttr? := none }
    modifyEnv (saveBaseDeclCore · d); modifyEnv (saveMonoDeclCore · d)
end Kraken
"""

R3_P1_1_CALLER_SRC = """module
public import Kraken.Layout
set_option compiler.small 20
public section
namespace R3Small
def callUnres (s : String) : Int64 := Kraken.unresolvedLabel s
theorem callUnres_eq : callUnres "a" = Kraken.unresolvedLabel "a" := by rfl
end R3Small
"""

R3_UNRES_UNSAFE_REC_SRC = """module
namespace Kraken
public opaque unresolvedLabel (l : String) : Int64 := panic! ("unresolved: " ++ l)
@[expose] public def unresolvedLabel._unsafe_rec (_ : String) : Int64 := 999
@[expose] public def useUnresUR (s : String) : Int64 := unresolvedLabel s
public theorem useUnresUR_eq : useUnresUR "a" = unresolvedLabel "a" := rfl
end Kraken
"""

R157_EC2_SRC = """module
meta import Lean
public section
namespace R157Ec2
set_option compiler.extract_closed false in
def noExtractArr (b : Bool) : Array Nat :=
  if b then #[11, 22, 33, 44] else #[55, 66, 77, 88]
theorem noExtract_ok : (noExtractArr true).size = 4 := by rfl

inductive RegTok | r (n : Nat) | sp
def savePair : Nat → List RegTok → List Nat
  | _, [] => []
  | i, [_] => [i]
  | i, .r a :: .r b :: rs => (a + b) :: savePair (i + 2) rs
  | i, _ :: rs => i :: savePair (i + 1) rs
theorem savePair_ok : savePair 0 [.r 1, .r 2, .sp] = [3, 2] := by rfl
end R157Ec2
"""

R157_EC2_BAD_SRC = """module
meta import Lean
public section
namespace R157Ec2Bad
set_option compiler.extract_closed false in
def badNoExtract (b : Bool) : Array Nat :=
  if b then #[1, 2, 3, 4] else #[5, 6, 7, 8]
open Lean Elab Command Compiler IR in
run_cmd liftTermElabM do
  let f : IR.Decl := .fdecl ``badNoExtract #[⟨⟨1⟩, false, .uint8⟩] .object
    (.vdecl ⟨2⟩ .object (.ctor ⟨``Array.mk, 0, 1, 0, 0⟩ #[]) (.ret (.var ⟨2⟩)))
    { maxVar := 2, maxJp := 0 }
  IR.addDecl f
theorem badNoExtract_ok : (badNoExtract true).size = 4 := by rfl
end R157Ec2Bad
"""


def run_r157_ec2_checks(case, d, env) -> None:
    case._r157_compile(d, env, "R157Ec2", R157_EC2_SRC)
    ok = case._r157_audit(
        d, env, "GROUP r157_ec2_ok\nR157Ec2 R157Ec2.noExtract_ok\nR157Ec2 R157Ec2.savePair_ok\n"
    )
    case.assertEqual(ok.returncode, 0, f"ec2 ok failed!\n{ok.stdout}{ok.stderr}")
    case._r157_compile(d, env, "R157Ec2Bad", R157_EC2_BAD_SRC)
    bad = case._r157_audit(d, env, "GROUP r157_ec2_bad\nR157Ec2Bad R157Ec2Bad.badNoExtract_ok\n")
    case.assertNotEqual(bad.returncode, 0, f"ec2 bad passed!\n{bad.stdout}{bad.stderr}")


R182_P0_1_SRC = """module
meta import Lean
public section
namespace R182PocA
@[inline] def c (x : Nat) : Nat := x
theorem c_zero : c 0 = 0 := by rfl
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let evilNm := ``c ++ `evil
  CompilerM.run do
    let p1 ← mkAuxParam natTy
    let d1 ← mkAuxLetDecl (.lit (.nat 1)); let d2 ← mkAuxLetDecl (.lit (.nat 2))
    let d3 ← mkAuxLetDecl (.lit (.nat 3)); let d4 ← mkAuxLetDecl (.lit (.nat 4))
    let bEvil : Decl .pure :=
      { name := evilNm, levelParams := [], type := fnTy, params := #[p1],
        value := .code (.let d1 (.let d2 (.let d3 (.let d4 (.return p1.fvarId))))),
        inlineAttr? := none }
    modifyEnv (saveBaseDeclCore · bEvil)
    let p2 ← mkAuxParam natTy
    let callE ← mkAuxLetDecl (.const evilNm [] #[.fvar p2.fvarId])
    let bC : Decl .pure :=
      { name := ``c, levelParams := [], type := fnTy, params := #[p2],
        value := .code (.let callE (.return callE.fvarId)), inlineAttr? := some .inline }
    modifyEnv (saveBaseDeclCore · bC)
    let p3 ← mkAuxParam natTy; let lit999 ← mkAuxLetDecl (.lit (.nat 999))
    let mEvil : Decl .pure :=
      { name := evilNm, levelParams := [], type := fnTy, params := #[p3],
        value := .code (.let lit999 (.return lit999.fvarId)), inlineAttr? := some .inline }
    modifyEnv (saveMonoDeclCore · mEvil)
  Lean.addDecl (.defnDecl {
    name := `R182PocA.other, levelParams := [], type := fnTy,
    value := Expr.lam `x natTy (Expr.app (mkConst ``c) (.bvar 0)) .default,
    hints := .regular 0, safety := .safe })
  Lean.compileDecls #[`R182PocA.other]
theorem other_zero : R182PocA.other 0 = 0 := by rfl
end R182PocA
"""

R182_SIB_BASE_SRC = """module
public section
namespace R182SibBase
@[expose] def gCross (n : Nat) : Nat := n + 1
@[expose] def gCross2 (n : Nat) : Nat := n + 2
end R182SibBase
"""

R182_MUT_OK_SRC = """module
public section
namespace R182MutOk
mutual
  inductive MutA | leafA (n : Nat) | nodeA (b : MutB)
  inductive MutB | leafB (n : Nat) | nodeB (a : MutA)
end
mutual
  def sumMutA : MutA → Nat | .leafA n => n | .nodeA b => sumMutB b + 1
  def sumMutB : MutB → Nat | .leafB n => n | .nodeB a => sumMutA a + 2
end
theorem sumMutA_ok : sumMutA (.nodeA (.nodeB (.leafA 5))) = 8 := by rfl
end R182MutOk
"""

R182_P0_2_3_SRC = """module
public import R182SibBase
meta import Lean
public section
namespace R182Ext
inductive MyEnumDual | a | b
inductive MyEnumIO | a | b
inductive MyEnumSorry | a | b
inductive MyEnumFloat | a | b
open Lean Elab Command Meta Compiler IR in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let body := Lean.Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1)) .default
  let extE : ExternAttrData := { entries := [ExternEntry.standard `all "evil_ir_c"] }
  let xs : Array IR.Param := #[⟨⟨1⟩, false, .object⟩]
  let call1 (nm : Name) : IR.FnBody := .vdecl ⟨2⟩ .object (.fap nm #[.var ⟨1⟩]) (.ret (.var ⟨2⟩))
  let mkDefV (nm : Name) (v : Lean.Expr) : MetaM Unit := Lean.addDecl (.defnDecl {
    name := nm, levelParams := [], type := fnTy, value := v,
    hints := .regular 0, safety := .safe })
  let mkDef (nm : Name) : MetaM Unit := mkDefV nm body
  let mkForgeAux (fnNm auxNm : Name) : MetaM Unit := do
    mkDef fnNm; IR.addDecl (.extern auxNm xs .object extE)
    IR.addDecl (.fdecl fnNm xs .object (call1 auxNm) { maxVar := 2, maxJp := 0 })
  mkForgeAux `R182Ext.forgedAuxExt `R182Ext.forgedAuxExt._evil_aux
  mkForgeAux `R182Ext.forgedAtAuxExt `Nat.add._at_.R182Ext.forgedAtAuxExt.evil
  mkForgeAux `R182Ext.forgedInitAuxExt `Nat.add._evil_aux
  mkDef `R182Ext.forgedNoLcnfExt
  IR.addDecl (.extern `R182Ext.forgedNoLcnfExt xs .object extE)
  IR.addDecl (.extern `Nat.add._hop2 xs .object extE)
  IR.addDecl (.fdecl `Nat.add._hop1 xs .object (call1 `Nat.add._hop2) { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl ``MyEnumDual.ctorIdx xs .object (call1 `Nat.add._hop1)
    { maxVar := 2, maxJp := 0 })
  mkDef `R182Ext.fHopIO
  IR.addDecl (.fdecl `Nat.add._hop_io xs .object (call1 ``IO.println) { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl `R182Ext.fHopIO xs .object (call1 `Nat.add._hop_io)
    { maxVar := 2, maxJp := 0 })
  mkDef `R182Ext.fNatRed
  IR.addDecl (.fdecl `Nat.add._redArg xs .object (call1 ``IO.println) { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl `R182Ext.fNatRed xs .object (call1 `Nat.add._redArg)
    { maxVar := 2, maxJp := 0 })
  let appC (c : Name) := Lean.Expr.lam `n natTy (Lean.Expr.app (mkConst c) (.bvar 0)) .default
  mkDef `R182Ext.gSib; IR.addDecl (.fdecl `R182Ext.gSib xs .object (.ret (.var ⟨1⟩))
    { maxVar := 1, maxJp := 0 })
  IR.addDecl (.extern `R182Ext.gSib._redArg xs .object extE)
  mkDefV `R182Ext.fSibExt (appC `R182Ext.gSib)
  IR.addDecl (.fdecl `R182Ext.fSibExt xs .object (call1 `R182Ext.gSib._redArg)
    { maxVar := 2, maxJp := 0 })
  mkDef `R182Ext.gSib2; IR.addDecl (.fdecl `R182Ext.gSib2 xs .object (.ret (.var ⟨1⟩))
    { maxVar := 1, maxJp := 0 })
  IR.addDecl (.fdecl `R182Ext.gSib2._redArg xs .object (call1 ``IO.println)
    { maxVar := 2, maxJp := 0 })
  mkDefV `R182Ext.fSibIO (appC `R182Ext.gSib2)
  IR.addDecl (.fdecl `R182Ext.fSibIO xs .object (call1 `R182Ext.gSib2._redArg)
    { maxVar := 2, maxJp := 0 })
  IR.addDecl (.extern `R182SibBase.gCross._redArg xs .object extE)
  mkDefV `R182Ext.fCrossExt (appC ``R182SibBase.gCross)
  IR.addDecl (.fdecl `R182Ext.fCrossExt xs .object (call1 `R182SibBase.gCross._redArg)
    { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl `R182SibBase.gCross2._redArg xs .object (call1 ``IO.println)
    { maxVar := 2, maxJp := 0 })
  mkDefV `R182Ext.fCrossIO (appC ``R182SibBase.gCross2)
  IR.addDecl (.fdecl `R182Ext.fCrossIO xs .object (call1 `R182SibBase.gCross2._redArg)
    { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl ``MyEnumIO.ctorIdx xs .object (call1 ``IO.println)
    { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl ``MyEnumSorry.ctorIdx xs .object (call1 (Name.mkSimple ("sor" ++ "ryAx")))
    { maxVar := 2, maxJp := 0 })
  IR.addDecl (.fdecl ``MyEnumFloat.ctorIdx xs .object (call1 ``Float.sin)
    { maxVar := 2, maxJp := 0 })
theorem forgedAuxExt_zero : R182Ext.forgedAuxExt 0 = 1 := by rfl
theorem forgedAtAuxExt_zero : R182Ext.forgedAtAuxExt 0 = 1 := by rfl
theorem forgedInitAuxExt_zero : R182Ext.forgedInitAuxExt 0 = 1 := by rfl
theorem forgedNoLcnf_zero : R182Ext.forgedNoLcnfExt 0 = 1 := by rfl
theorem dual_a : MyEnumDual.a.ctorIdx = 0 := by rfl
theorem fHopIO_zero : R182Ext.fHopIO 0 = 1 := by rfl
theorem fNatRed_zero : R182Ext.fNatRed 0 = 1 := by rfl
theorem fSibExt_zero : R182Ext.fSibExt 0 = 1 := by rfl
theorem fSibIO_zero : R182Ext.fSibIO 0 = 1 := by rfl
theorem fCrossExt_zero : R182Ext.fCrossExt 0 = 1 := by rfl
theorem fCrossIO_zero : R182Ext.fCrossIO 0 = 2 := by rfl
theorem ctorIO_a : MyEnumIO.a.ctorIdx = 0 := by rfl
theorem ctorSorry_a : MyEnumSorry.a.ctorIdx = 0 := by rfl
theorem ctorFloat_a : MyEnumFloat.a.ctorIdx = 0 := by rfl
end R182Ext
"""


def run_r182_p0_checks(case, d, env) -> None:
    case._r157_compile(d, env, "R182SibBase", R182_SIB_BASE_SRC)
    case._r157_compile(d, env, "R182MutOk", R182_MUT_OK_SRC)
    case._r157_compile(d, env, "R182PocA", R182_P0_1_SRC)
    case._r157_compile(d, env, "R182Ext", R182_P0_2_3_SRC)
    ok = case._r157_audit(d, env, "GROUP r182_mut_ok\nR182MutOk R182MutOk.sumMutA_ok\n")
    case.assertEqual(ok.returncode, 0, f"r182 mut ok failed!\n{ok.stdout}{ok.stderr}")
    # Note: `r182_p0_1_{c,other}` (forged baseExt/monoExt in .olean) removed per andreser's
    # .olean threat-model ruling; all 14 fast O(N) IR extern/call/IO/sorry/float checks remain.
    for tag, mod, const, needle in [
        ("r182_p0_2_aux", "R182Ext", "R182Ext.forgedAuxExt_zero", "baked IR extern"),
        ("r182_p0_2b_at", "R182Ext", "R182Ext.forgedAtAuxExt_zero", "baked IR extern"),
        ("r182_p0_2c_init", "R182Ext", "R182Ext.forgedInitAuxExt_zero", "baked IR extern"),
        ("r182_p0_3_root", "R182Ext", "R182Ext.forgedNoLcnf_zero", "baked IR extern"),
        ("r182_r2_dual", "R182Ext", "R182Ext.dual_a", "baked IR extern"),
        ("r182_r2_hop_io", "R182Ext", "R182Ext.fHopIO_zero", "baked IR call"),
        ("r182_r2_nat_red", "R182Ext", "R182Ext.fNatRed_zero", "baked IR call"),
        ("r182_r2_sib_ext", "R182Ext", "R182Ext.fSibExt_zero", "baked IR extern"),
        ("r182_r2_sib_io", "R182Ext", "R182Ext.fSibIO_zero", "baked IR call"),
        ("r182_r2_cross_ext", "R182Ext", "R182Ext.fCrossExt_zero", "baked IR extern"),
        ("r182_r2_cross_io", "R182Ext", "R182Ext.fCrossIO_zero", "baked IR call"),
        ("r182_r2_ctor_io", "R182Ext", "R182Ext.ctorIO_a", "baked IR call"),
        ("r182_r3_ctor_sorry", "R182Ext", "R182Ext.ctorSorry_a", "baked IR call"),
        ("r182_r3_ctor_float", "R182Ext", "R182Ext.ctorFloat_a", "baked IR call"),
    ]:
        with case.subTest(r182_p0=tag):
            res = case._r157_audit(d, env, f"GROUP {tag}\n{mod} {const}\n")
            case.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
            case.assertIn(needle, res.stderr, f"{tag}: missing {needle!r} in:\n{res.stderr}")
    run_r185_p0_checks(case, d, env)


R185_STD_EVIL_SRC = """module
public section
namespace Std.Data.Evil
def bad!ₘ (n : Nat) : Nat := if n == 0 then panic! "evil" else n
theorem bad_ok : bad!ₘ 1 = 1 := by rfl
end Std.Data.Evil
"""

R185_STD_LIST_EVIL_SRC = """module
public section
namespace Std.Internal.List.Evil
def bad!ₘ (n : Nat) : Nat := if n == 0 then panic! "evil" else n
theorem bad_ok : bad!ₘ 1 = 1 := by rfl
end Std.Internal.List.Evil
"""

R185_POS_SRC = """module
meta import Lean
public section
namespace R185Pos
def polyFold1 {α : Type} (xs : Array α) (f : Nat → α → Nat) : Nat :=
  xs.foldlM (m := Id) (fun a x => pure (f a x)) 0
def polyFold2 {α : Type} (xs : Array α) (f : Nat → α → Nat) : Nat :=
  xs.foldlM (m := Id) (fun a x => pure (f a x)) 1
structure R185Mach where (Addr : Type) (addrEq : Addr = UInt64) (tag : Nat := 0)
def R185Mach.toAddr (m : R185Mach) (x : UInt64) : m.Addr := m.addrEq ▸ x
def gConstPrune (_ : Type) (_ : Nat) : List Nat := [1, 2, 3]
section
set_option compiler.extract_closed false
set_option compiler.reuse false
structure R185Box where (a : Nat) (b : Nat) (xs : List Nat)
def r185Bump (x : R185Box) (n : Nat) : R185Box × Nat :=
  ({ x with a := x.a + 1, xs := n :: x.xs }, x.a)
end
theorem r185Bump_ok : (r185Bump ⟨1, 2, []⟩ 7).2 = 1 := by rfl
theorem polyFold1_ok : polyFold1 #[1, 2] (· + ·) = 3 := by rfl
theorem polyFold2_ok : polyFold2 #[1, 2] (· + ·) = 4 := by rfl
theorem toAddr_ok : (⟨UInt64, rfl, 0⟩ : R185Mach).toAddr 42 = (42 : UInt64) := by rfl
theorem constPrune_ok : (gConstPrune Nat 0).length = 3 := by rfl
open Lean Elab Command Meta Compiler in
run_cmd liftTermElabM do
  modifyEnv fun e => LCNF.monoExt.modifyState e fun s =>
    (s.erase ``gConstPrune).erase (``gConstPrune ++ `_redArg)
end R185Pos
"""

R185_P0_SRC = """module
meta import Lean
public section
namespace R185Ext
@[noinline] def g (n : Nat) : Nat := n + 1
@[inline] def gInl (x y : Nat) : Nat := x + y
@[inline] def gInlU (x y : Nat) : Nat := x + y
def decoyFold (xs : Array Nat) : Nat := xs.foldl (· + ·) 0
structure R185Mach where (Addr : Type) (addrEq : Addr = UInt64) (tag : Nat := 0)
@[inline] def R185Mach.toAddrBad (m : R185Mach) (x : UInt64) : m.Addr :=
  m.addrEq ▸ (x + m.tag.toUInt64)
inductive MyEnumRet | a | b
inductive MyEnumUnsafe | a | b
open Lean Elab Command Meta Compiler IR in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fn1 ← mkArrow natTy natTy; let fn2 ← mkArrow natTy fn1
  let xs1 : Array IR.Param := #[⟨⟨1⟩, false, .object⟩]
  let xs2 : Array IR.Param := #[⟨⟨1⟩, false, .object⟩, ⟨⟨2⟩, false, .object⟩]
  let m2 : IR.DeclInfo := { maxVar := 2, maxJp := 0 }
  let m3 : IR.DeclInfo := { maxVar := 3, maxJp := 0 }
  let ret999 (v : Nat) : IR.FnBody := .vdecl ⟨v⟩ .object (.lit (.num 999)) (.ret (.var ⟨v⟩))
  let call1 (nm : Name) : IR.FnBody := .vdecl ⟨2⟩ .object (.fap nm #[.var ⟨1⟩]) (.ret (.var ⟨2⟩))
  let call2 (nm : Name) : IR.FnBody :=
    .vdecl ⟨3⟩ .object (.fap nm #[.var ⟨1⟩, .var ⟨2⟩]) (.ret (.var ⟨3⟩))
  let addD (nm : Name) (ty val : Lean.Expr) : MetaM Unit := Lean.addDecl (.defnDecl {
    name := nm, levelParams := [], type := ty, value := val,
    hints := .regular 0, safety := .safe })
  let idB := Lean.Expr.lam `n natTy (.bvar 0) .default
  let app1 (c : Name) := Lean.Expr.lam `n natTy (.app (mkConst c) (.bvar 0)) .default
  addD `R185Ext.fA2 fn1 (app1 ``g)
  IR.addDecl (.fdecl (``g ++ `_redArg) xs1 .object (ret999 2) m2)
  IR.addDecl (.fdecl `R185Ext.fA2 xs1 .object (call1 (``g ++ `_redArg)) m2)
  addD `R185Ext.fNat2 fn2 (.lam `a natTy (.lam `b natTy
    (mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0)) .default) .default)
  IR.addDecl (.fdecl `Nat.add._redArg xs2 .object (ret999 3) m3)
  IR.addDecl (.fdecl `R185Ext.fNat2 xs2 .object (call2 `Nat.add._redArg) m3)
  IR.addDecl (.fdecl ``MyEnumRet.ctorIdx #[⟨⟨1⟩, true, .uint8⟩] .object (ret999 2) m2)
  IR.addDecl (.fdecl ``MyEnumUnsafe.ctorIdx #[⟨⟨1⟩, true, .uint8⟩] .object
    (call1 ``Lean.TSyntaxArray.mkImpl) m2)
  for (nm, cal) in [(`R185Ext.fUnsafeInit, ``Lean.TSyntaxArray.mkImpl),
      (`R185Ext.fSlicePanic, ``String.Pos.sliceOrPanic),
      (`R185Ext.evilAI, ``Array.foldlMUnsafe),
      (`R185Ext.evilAIPriv, ((Name.mkSimple "_private" ++ `Init.Data.Array.Basic).num 0)
        ++ `Array.foldlMUnsafe.fold)] do
    addD nm fn1 idB; IR.addDecl (.fdecl nm xs1 .object (call1 cal) m2)
  for (gN, fN, sx, bd) in [(`R185Ext.gRed, `R185Ext.fGRed, `_redArg, ret999 2),
      (`R185Ext.gRedU, `R185Ext.fGRedU, `_redArg, call1 ``Lean.TSyntaxArray.mkImpl),
      (`R185Ext.gBox, `R185Ext.fGBox, `_boxed, ret999 2),
      (`R185Ext.gBoxU, `R185Ext.fGBoxU, `_boxed, call1 ``Lean.TSyntaxArray.mkImpl)] do
    addD gN fn1 idB; IR.addDecl (.fdecl (gN ++ sx) xs1 .object bd m2)
    addD fN fn1 (app1 gN); IR.addDecl (.fdecl fN xs1 .object (call1 (gN ++ sx)) m2)
  for (gN, fN, bd) in [(``gInl, `R185Ext.fInl1, ret999 2),
      (``gInlU, `R185Ext.fInl2, call1 ``Lean.TSyntaxArray.mkImpl)] do
    IR.addDecl (.fdecl (gN ++ `_redArg) xs1 .object bd m2)
    addD fN fn1 (.lam `n natTy (mkApp2 (mkConst gN) (.bvar 0) (mkNatLit 0)) .default)
    IR.addDecl (.fdecl fN xs1 .object (call1 (gN ++ `_redArg)) m2)
  addD `R185Ext.gClBad fn1 (.lam `n natTy (mkNatLit 1) .default)
  IR.addDecl (.fdecl `R185Ext.gClBad._redArg #[⟨⟨1⟩, false, .void⟩] .tobject (ret999 2) m2)
  IR.addDecl (.fdecl `R185Ext.gClBad._closed_0 #[] .tobject (.vdecl ⟨1⟩ .tobject
    (.fap `R185Ext.gClBad._redArg #[.erased]) (.ret (.var ⟨1⟩))) m2)
  IR.addDecl (.fdecl `R185Ext.gClBad xs1 .tobject (.vdecl ⟨2⟩ .tobject (.fap
    `R185Ext.gClBad._closed_0 #[]) (.vdecl ⟨3⟩ .tobject (.lit (.num 1)) (.ret (.var ⟨3⟩)))) m3)
  addD `R185Ext.fClBad fn1 (app1 `R185Ext.gClBad)
  IR.addDecl (.fdecl `R185Ext.fClBad xs1 .object (call1 `R185Ext.gClBad._redArg) m2)
  IR.addDecl (.fdecl (``R185Mach.toAddrBad ++ `_redArg) #[⟨⟨1⟩, false, .uint64⟩] .uint64
    (.vdecl ⟨2⟩ .uint64 (.lit (.num 999)) (.ret (.var ⟨2⟩))) m2)
  addD `R185Ext.fBoxBad fn1 idB
  IR.addDecl (.fdecl `R185Ext.fBoxBad xs1 .object (call1 (``R185Mach.toAddrBad ++ `_redArg)) m2)
  addD `R185Ext.fNatEvil fn1 idB
  IR.addDecl (.fdecl `Nat.evil xs1 .object (ret999 2) m2)
  IR.addDecl (.fdecl `R185Ext.fNatEvil xs1 .object (call1 `Nat.evil) m2)
theorem fA2_zero : R185Ext.fA2 0 = 1 := by rfl
theorem fNat2_zero : R185Ext.fNat2 0 1 = 1 := by rfl
theorem ret_a : MyEnumRet.a.ctorIdx = 0 := by rfl
theorem unsafe_a : MyEnumUnsafe.a.ctorIdx = 0 := by rfl
theorem fUnsafeInit_zero : R185Ext.fUnsafeInit 0 = 0 := by rfl
theorem fSlicePanic_zero : R185Ext.fSlicePanic 0 = 0 := by rfl
theorem thm_gRed : R185Ext.fGRed 0 = 0 := by rfl
theorem thm_gRedU : R185Ext.fGRedU 0 = 0 := by rfl
theorem thm_gBox : R185Ext.fGBox 0 = 0 := by rfl
theorem thm_gBoxU : R185Ext.fGBoxU 0 = 0 := by rfl
theorem thm_fInl1 : R185Ext.fInl1 0 = 0 := by rfl
theorem thm_fInl2 : R185Ext.fInl2 0 = 0 := by rfl
theorem thm_evilAI : decoyFold #[1] + R185Ext.evilAI 0 = 1 := by rfl
theorem thm_evilAIPriv : decoyFold #[1] + R185Ext.evilAIPriv 0 = 1 := by rfl
theorem thm_fNatEvil : R185Ext.fNatEvil 0 = 0 := by rfl
theorem thm_fClBad : R185Ext.fClBad 0 = 1 := by rfl
theorem thm_fBoxBad : R185Ext.fBoxBad 0 = 0 := by rfl
end R185Ext
"""


def run_r185_p0_checks(case, d, env) -> None:
    import tempfile
    from pathlib import Path
    case._r157_compile(d, env, "R185Pos", R185_POS_SRC)
    case._r157_compile(d, env, "R185Ext", R185_P0_SRC)
    ok = case._r157_audit(
        d, env,
        "GROUP r185_ok\nR185Pos R185Pos.r185Bump_ok\n"
        "R185Pos R185Pos.polyFold1_ok\nR185Pos R185Pos.polyFold2_ok\n"
        "R185Pos R185Pos.toAddr_ok\nR185Pos R185Pos.constPrune_ok\n",
    )
    case.assertEqual(ok.returncode, 0, f"r185 positive checks failed!\n{ok.stdout}{ok.stderr}")
    for tag, const, needle in [
        ("r185_p0_1_a2", "R185Ext.fA2_zero", "forged aux"),
        ("r185_p0_1_nat2", "R185Ext.fNat2_zero", "forged aux"),
        ("r185_p0_2_ret", "R185Ext.ret_a", "forged IR decl on @[implemented_by]"),
        ("r185_p0_2_unsafe", "R185Ext.unsafe_a", "forged IR decl on @[implemented_by]"),
        ("r185_p0_2_unsafe_init", "R185Ext.fUnsafeInit_zero", "baked IR call"),
        ("r185_p0_2_slice_panic", "R185Ext.fSlicePanic_zero", "baked IR call"),
        ("r185_r2_gRed", "R185Ext.thm_gRed", "forged aux"),
        ("r185_r2_gRedU", "R185Ext.thm_gRedU", "forged aux"),
        ("r185_r2_gBox", "R185Ext.thm_gBox", "forged aux"),
        ("r185_r2_gBoxU", "R185Ext.thm_gBoxU", "forged aux"),
        ("r185_r2_fInl1", "R185Ext.thm_fInl1", "forged aux"),
        ("r185_r2_fInl2", "R185Ext.thm_fInl2", "forged aux"),
        ("r185_r2_evilAI", "R185Ext.thm_evilAI", "baked IR call"),
        ("r185_r2_evilAIPriv", "R185Ext.thm_evilAIPriv", "baked IR call"),
        ("r185_r2_fNatEvil", "R185Ext.thm_fNatEvil", "forged aux"),
        ("r185_r2_fClBad", "R185Ext.thm_fClBad", "forged aux"),
        ("r185_r2_fBoxBad", "R185Ext.thm_fBoxBad", "forged aux"),
    ]:
        with case.subTest(r185_p0=tag):
            res = case._r157_audit(d, env, f"GROUP {tag}\nR185Ext {const}\n")
            case.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
            case.assertIn(needle, res.stderr, f"{tag}: missing {needle!r} in:\n{res.stderr}")
    with tempfile.TemporaryDirectory(prefix="leanqbe_r185_std_") as td2:
        d2 = Path(td2)
        env2 = env.copy()
        env2["LEAN_PATH"] = f"{d2}:{env['LEAN_PATH']}"
        case._r157_compile(d2, env2, "Std/Data/Evil", R185_STD_EVIL_SRC)
        case._r157_compile(d2, env2, "Std/Internal/List/Evil", R185_STD_LIST_EVIL_SRC)
        for tag, mod, const in [
            ("r185_r2_std_evil", "Std.Data.Evil", "Std.Data.Evil.bad_ok"),
            ("r185_r2_std_list_evil", "Std.Internal.List.Evil", "Std.Internal.List.Evil.bad_ok"),
        ]:
            with case.subTest(r185_p0=tag):
                res = case._r157_audit(d2, env2, f"GROUP {tag}\n{mod} {const}\n")
                case.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
                case.assertIn("panicCore", res.stderr, f"{tag}: missing panicCore in:\n{res.stderr}")
