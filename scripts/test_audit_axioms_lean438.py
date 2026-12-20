#!/usr/bin/env python3
"""Lean 4.38 guard regression tests for compiled `audit_axioms` (`AuditAxiomsIR`)."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_audit_axioms_tier as base_t

SKIP_LAKE = os.environ.get("CHECK_NO_LAKE_TESTS") == "1"


@unittest.skipIf(SKIP_LAKE, "CHECK_NO_LAKE_TESTS=1")
class TestAuditAxiomsLean438Regressions(base_t.TestAuditAxiomsCompiledTierVerifier):
    """Positive & negative Lean 4.38 regressions for `audit_axioms` (`AuditAxiomsIR`)."""

    def _run_round1_audit_regressions(self, d: Path, env: dict[str, str]) -> None:
        # P0-1: Reversed `.unbox` 3-cycle param permutation on `foo._boxed` (`13 != 9` at runtime).
        self._r157_compile(
            d,
            env,
            "NegP01Unbox",
            """module
meta import Lean
namespace NegP01Unbox
@[noinline] public def foo (a b c : UInt64) : UInt64 := (a - b) + (c * 2)
@[noinline] public def apply3 (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b c : UInt64) : UInt64 := f a b c
open Lean in
run_meta do
  let env ← getEnv; let bNm := `NegP01Unbox.foo._boxed
  let some (.fdecl _ xs rt _ fi) := IR.findEnvDecl env bNm | throwError "no foo._boxed"
  unless xs.size == 3 do throwError s!"expected 3 params, got {xs.size}"
  let (p0, p1, p2) := (xs[0]!, xs[1]!, xs[2]!)
  let (v0, v1, v2) := (p0.x, p1.x, p2.x)
  let xs' := #[{ p0 with x := v1 }, { p1 with x := v2 }, { p2 with x := v0 }]
  let b := IR.FnBody.vdecl ⟨10⟩ .uint64 (.unbox v0) <|
    .vdecl ⟨11⟩ .uint64 (.unbox v1) <|
    .vdecl ⟨12⟩ .uint64 (.unbox v0) <|
    .vdecl ⟨13⟩ .uint64 (.fap `NegP01Unbox.foo #[.var ⟨11⟩, .var ⟨10⟩, .var ⟨12⟩]) <|
    .vdecl ⟨14⟩ .object (.box .uint64 ⟨13⟩) <| .ret (.var ⟨14⟩)
  let badD := IR.Decl.fdecl bNm xs' rt b { fi with maxVar := 15 }
  let ee := IR.declMapExt.toEnvExtension
  let s := ee.getState (asyncMode := .sync) env
  let st' := (badD :: s.state.1.filter (·.name != bNm), s.state.2.insert bNm badD)
  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { s with state := st' })
public def victim : UInt64 := apply3 foo 10 3 1
public theorem pwn : victim = 9 := by rfl
end NegP01Unbox
""",
        )

        # P0-2: Cross-module poisoned `specCacheExt` from unaudited `ModEvil1.unusedOwner`.
        self._r157_compile(
            d,
            env,
            "ModEvil1",
            """module
meta import Lean
namespace ModEvil1
@[specialize, expose] public def polyLoop (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | n + 1 => f (polyLoop f n)
@[noinline, expose] public def inc1 (x : Nat) : Nat := x + 1
@[expose] public def unusedOwner (x : Nat) : Nat := polyLoop inc1 x
open Lean in
run_meta do
  let env ← getEnv; let specNm := `ModEvil1.polyLoop._at_.ModEvil1.unusedOwner.spec_0
  let some (.fdecl _ xs rt _ fi) := IR.findEnvDecl env specNm
    | throwError s!"missing {specNm}"
  let b := IR.FnBody.vdecl ⟨10⟩ .tagged (.lit (.num 999)) (.ret (.var ⟨10⟩))
  let badD := IR.Decl.fdecl specNm xs rt b { fi with maxVar := 11 }
  let ee := IR.declMapExt.toEnvExtension
  let s := ee.getState (asyncMode := .sync) env
  let st' := (badD :: s.state.1.filter (·.name != specNm), s.state.2.insert specNm badD)
  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { s with state := st' })
end ModEvil1
""",
        )
        self._r157_compile(
            d,
            env,
            "ModVictimP02",
            """module
import all ModEvil1
meta import Lean
namespace ModVictimP02
public def victim (x : Nat) : Nat := ModEvil1.polyLoop ModEvil1.inc1 x
public theorem pwn : victim 1 = 1 := by rfl
open Lean in
run_meta do
  let some d := IR.findEnvDecl (← getEnv) `ModVictimP02.victim | throwError "no victim IR"
  unless (s!"{d}".splitOn "ModEvil1.unusedOwner.spec_0").length > 1 do
    throwError s!"precondition failed: victim did not reuse ModEvil1 spec_0: {d}"
end ModVictimP02
""",
        )

        # P0-3: Same-module `h.spec_0` clean IR, forged `baseExt`/`monoExt` inlined via `c -> d`.
        self._r157_compile(
            d,
            env,
            "SameModP03",
            """module
meta import Lean
namespace SameModP03
@[specialize, expose] public def polyLoop (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | n + 1 => f (polyLoop f n)
@[noinline, expose] public def inc1 (x : Nat) : Nat := x + 1
@[expose] public def h (x : Nat) : Nat := polyLoop inc1 x
@[inline, expose] public def c (x : Nat) : Nat := polyLoop inc1 x
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv; let specNm := `SameModP03.polyLoop._at_.SameModP03.h.spec_0
  unless (IR.findEnvDecl env specNm).isSome do throwError s!"missing {specNm}"
  let some b0 := getDeclCore? env baseExt specNm | throwError "no baseExt for spec_0"
  let some m0 := getDeclCore? env monoExt specNm | throwError "no monoExt for spec_0"
  CompilerM.run do
    let x1 ← mkAuxLetDecl (.lit (.nat 999))
    let bBad : Decl .pure := { b0 with
      value := .code (.let x1 (.return x1.fvarId)),
      inlineAttr? := some .inline, recursive := false }
    let x2 ← mkAuxLetDecl (.lit (.nat 999))
    let mBad : Decl .pure := { m0 with
      value := .code (.let x2 (.return x2.fvarId)),
      inlineAttr? := some .inline, recursive := false }
    modifyEnv fun e => saveMonoDeclCore (saveBaseDeclCore e bBad) mBad
end SameModP03
""",
        )
        self._r157_compile(
            d,
            env,
            "Mod2P03",
            """module
import all SameModP03
meta import Lean
namespace Mod2P03
public def d (x : Nat) : Nat := SameModP03.c x
public theorem pwn : d 1 = 1 := by rfl
open Lean in
run_meta do
  let some dd := IR.findEnvDecl (← getEnv) `Mod2P03.d | throwError "no d IR"
  unless (s!"{dd}".splitOn "999").length > 1 do
    throwError s!"precondition failed: Mod2P03.d did not inline forged 999: {dd}"
end Mod2P03
""",
        )

        # P0-4: WF `ite True` unconditional infinite-loop `_unsafe_rec` with 0-axiom `eq_def`.
        self._r157_compile(
            d,
            env,
            "NegP04WfIte",
            """module
meta import Lean
namespace NegP04WfIte
public def fOrig (n : Nat) : Nat := if h : n > 0 then fOrig (n - 1) else 0
termination_by n
public theorem fOrig_zero : ∀ n, fOrig n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    unfold fOrig; split
    · next h => exact ih (k - 1) (Nat.sub_lt h Nat.zero_lt_one)
    · rfl
open Lean Meta in
run_meta do
  let env ← getEnv
  let some (.defnInfo odv) := env.find? ``fOrig | throwError "no fOrig"
  let some owi := Elab.WF.eqnInfoExt.find? env ``fOrig | throwError "no owi"
  let fNm := `NegP04WfIte.f; let urNm := fNm ++ `_unsafe_rec; let natTy := mkConst ``Nat
  let mkIteT (fnNm : Name) := Expr.lam `n natTy (mkAppN (mkConst ``ite [Level.one])
    #[natTy, mkConst ``True, mkConst ``instDecidableTrue,
      Expr.app (mkConst fnNm) (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)),
      mkNatLit 0]) .default
  let urD := Declaration.mutualDefnDecl [{
    name := urNm, levelParams := [], type := odv.type, value := mkIteT urNm,
    hints := .opaque, safety := .partial, all := [urNm] }]
  let fD := Declaration.defnDecl {
    name := fNm, levelParams := [], type := odv.type, value := odv.value,
    hints := odv.hints, safety := .safe, all := [fNm] }
  Lean.addDecl urD; Lean.addDecl fD; Lean.Meta.markAsRecursive fNm
  Lean.modifyEnv fun e => Elab.WF.eqnInfoExt.insert e fNm
    { owi with declName := fNm, declNames := #[fNm] }
  Lean.compileDecl urD; Lean.compileDecl fD
  let eqTy ← withLocalDeclD `n natTy fun n => do
    mkForallFVars #[n] (← mkEq (mkApp (mkConst fNm) n) (mkApp (mkIteT fNm) n).headBeta)
  let eqPrf ← withLocalDeclD `n natTy fun n => do
    let p1 := mkApp (mkConst ``fOrig_zero) n
    let p2 ← mkEqSymm (mkApp (mkConst ``fOrig_zero) (mkApp2 (mkConst ``Nat.sub) n (mkNatLit 1)))
    mkLambdaFVars #[n] (← mkEqTrans p1 p2)
  Lean.addDecl (.thmDecl {
    name := fNm ++ `eq_def, levelParams := [], type := eqTy, value := eqPrf })
public theorem pwn : NegP04WfIte.f 0 = 0 := by rfl
end NegP04WfIte
""",
        )

        # P0-5: Standalone 5-arg `@Eq.ndrec_symm` partial-app infinite loop + genuine std3 `eq_def`.
        self._r157_compile(
            d,
            env,
            "NegP05Ndrec5",
            """module
meta import Lean
namespace NegP05Ndrec5
public def refF : (x : Nat) → Nat × (Σ b : Nat, b = x → Nat)
  | 0 => (0, ⟨0, fun _ => 0⟩)
  | n + 1 => match n with
    | 0 => (0, ⟨0, fun _ => 0⟩)
    | m + 1 => ((refF m).1, ⟨m, fun _ => 0⟩)
public theorem refF_fst : ∀ x, (refF x).1 = 0
  | 0 => rfl | 1 => rfl | m + 2 => refF_fst m
public def evilBody (g : (x : Nat) → Nat × (Σ b : Nat, b = x → Nat)) (x : Nat) :
    Nat × (Σ b : Nat, b = x → Nat) :=
  Nat.casesOn (motive := fun _ => Nat × (Σ b : Nat, b = x → Nat)) x
    (0, ⟨0, fun _ => 0⟩)
    (fun n => Nat.casesOn (motive := fun _ => Nat × (Σ b : Nat, b = x → Nat)) n
      (0, ⟨0, fun _ => 0⟩)
      (fun m => (0, ⟨m, @Eq.ndrec_symm Nat x (fun _ => Nat) (g (Nat.succ x)).1 m⟩)))
public theorem evilEq (x : Nat) : refF x = evilBody refF x := by
  cases x with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      have h1 : (refF m).1 = 0 := refF_fst m
      have h2 : (fun _ : m = m + 2 => (0 : Nat)) =
          @Eq.ndrec_symm Nat (m + 2) (fun _ => Nat) (refF (m + 3)).1 m := by
        funext h; exact absurd h (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
      show ((refF m).1, (⟨m, fun _ => 0⟩ : Σ b : Nat, b = m + 2 → Nat)) =
        (0, (⟨m, @Eq.ndrec_symm Nat (m + 2) (fun _ => Nat) (refF (m + 3)).1 m⟩ :
          Σ b : Nat, b = m + 2 → Nat))
      rw [h1, h2]
open Lean Meta in
run_meta do
  let env ← getEnv
  let some (.defnInfo rdv) := env.find? ``refF | throwError "no refF"
  let some rsi := Elab.Structural.eqnInfoExt.find? env ``refF | throwError "no rsi"
  let some (.defnInfo bdv) := env.find? ``evilBody | throwError "no evilBody"
  let fNm := `NegP05Ndrec5.f; let urNm := fNm ++ `_unsafe_rec
  let mkB (g : Name) := (Expr.app bdv.value (mkConst g)).headBeta
  let urD := Declaration.mutualDefnDecl [{
    name := urNm, levelParams := [], type := rdv.type, value := mkB urNm,
    hints := .opaque, safety := .partial, all := [urNm] }]
  let fD := Declaration.defnDecl {
    name := fNm, levelParams := [], type := rdv.type, value := rdv.value,
    hints := rdv.hints, safety := .safe, all := [fNm] }
  Lean.addDecl urD; Lean.addDecl fD; Lean.Meta.markAsRecursive fNm
  Lean.modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e fNm
    { rsi with declName := fNm, declNames := #[fNm] }
  Lean.compileDecl urD; Lean.compileDecl fD
  let eqTy ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkForallFVars #[x] (← mkEq (mkApp (mkConst fNm) x) (mkApp (mkB fNm) x).headBeta)
  Lean.addDecl (.thmDecl {
    name := fNm ++ `eq_def, levelParams := [], type := eqTy, value := mkConst ``evilEq })
public theorem pwn : (NegP05Ndrec5.f 0).1 = 0 := by rfl
end NegP05Ndrec5
""",
        )

        # P1-2: Forged 1-ctor `Fake1.casesOn` tagged with `Lean.markAuxRecursor` in WF def.
        self._r157_compile(
            d,
            env,
            "NegP12Fake1",
            """module
meta import Lean
namespace NegP12Fake1
public def fOrig (n : Nat) : Nat := if h : n > 0 then fOrig (n - 1) else 0
termination_by n
open Lean Meta in
run_meta do
  let env ← getEnv
  let some (.defnInfo odv) := env.find? ``fOrig | throwError "no fOrig"
  let some owi := Elab.WF.eqnInfoExt.find? env ``fOrig | throwError "no owi"
  let natTy := mkConst ``Nat
  let f1Nm := `NegP12Fake1.Fake1; let f1Ty := mkConst f1Nm; let mkNm := f1Nm ++ `mk
  Lean.addDecl (.inductDecl [] 0 [{
    name := f1Nm, type := .sort Level.one,
    ctors := [{ name := mkNm, type := Expr.forallE `a natTy f1Ty .default }],
    isImpredicative := false, isK := false, hasProjections := false,
    hasEta := false, hasLargeElim := true }] false)
  let u := Level.param `u
  let motTy := Expr.forallE `_ f1Ty (.sort u) .default
  let minTy := Expr.forallE `a natTy
    (Expr.app (.bvar 2) (Expr.app (mkConst mkNm) (.bvar 0))) .default
  let casesTy := Expr.forallE `motive motTy
    (Expr.forallE `t f1Ty
      (Expr.forallE `h minTy (Expr.app (.bvar 2) (.bvar 1)) .default) .default) .default
  let a1 := mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1)
  let t1 := Expr.app (.bvar 3) (Expr.app (mkConst mkNm) a1)
  let t0 := Expr.app (.bvar 3) (Expr.app (mkConst mkNm) (.bvar 0))
  let pair := mkApp4 (mkConst ``PProd.mk [u, u]) t1 t0
    (Expr.app (.bvar 1) a1) (Expr.app (.bvar 1) (.bvar 0))
  let snd := mkApp3 (mkConst ``PProd.snd [u, u]) t1 t0 pair
  let recA := mkApp3 (mkConst (f1Nm ++ `rec) [u]) (.bvar 2)
    (Expr.lam `a natTy snd .default) (.bvar 1)
  let casesVal := Expr.lam `motive motTy
    (Expr.lam `t f1Ty (Expr.lam `h minTy recA .default) .default) .default
  let casesNm := f1Nm ++ `casesOn
  Lean.addDecl (.defnDecl {
    name := casesNm, levelParams := [`u], type := casesTy, value := casesVal,
    hints := .regular 0, safety := .safe })
  Lean.modifyEnv (Lean.markAuxRecursor · casesNm)
  let fNm := `NegP12Fake1.f; let urNm := fNm ++ `_unsafe_rec
  let body := Expr.lam `n natTy
    (mkApp3 (mkConst casesNm [Level.one]) (Expr.lam `_ f1Ty natTy .default)
      (Expr.app (mkConst mkNm) (.bvar 0))
      (Expr.lam `a natTy
        (mkAppN (mkConst ``ite [Level.one])
          #[natTy, mkApp4 (mkConst ``GT.gt [Level.zero]) natTy (mkConst ``instLTNat)
              (.bvar 0) (mkNatLit 0),
            mkApp2 (mkConst ``Nat.decLt) (mkNatLit 0) (.bvar 0),
            Expr.app (mkConst urNm) (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)),
            mkNatLit 0]) .default)) .default
  let urD := Declaration.mutualDefnDecl [{
    name := urNm, levelParams := [], type := odv.type, value := body,
    hints := .opaque, safety := .partial, all := [urNm] }]
  let fD := Declaration.defnDecl {
    name := fNm, levelParams := [], type := odv.type, value := odv.value,
    hints := odv.hints, safety := .safe, all := [fNm] }
  Lean.addDecl urD; Lean.addDecl fD; Lean.Meta.markAsRecursive fNm
  Lean.modifyEnv fun e => Elab.WF.eqnInfoExt.insert e fNm
    { owi with declName := fNm, declNames := #[fNm] }
  Lean.compileDecl urD; Lean.compileDecl fD
public theorem pwn : NegP12Fake1.f 0 = 0 := by rfl
end NegP12Fake1
""",
        )

        # R2-P0-1: Cross-owner ghost-aux `monoExt` poisoning under an audited nominal owner.
        self._r157_compile(
            d,
            env,
            "NegR2P01Ghost1",
            """module
meta import Lean
namespace NegR2P01Ghost1
@[specialize, expose] public def polyLoop (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | n + 1 => f (polyLoop f n)
@[noinline, expose] public def inc1 (x : Nat) : Nat := x + 1
@[noinline, expose] public def o1 (x : Nat) : Nat := polyLoop inc1 x
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv
  let sOrig := `NegR2P01Ghost1.polyLoop._at_.NegR2P01Ghost1.o1.spec_0
  let ghostNm := `NegR2P01Ghost1.polyLoop._at_.NegR2P01Ghost1.inc1.spec_0
  let some (.fdecl _ sxs srt sb sfi) := IR.findEnvDecl env sOrig | throwError "no sOrig IR"
  let some (.fdecl _ oxs ort ob ofi) := IR.findEnvDecl env ``o1 | throwError "no o1 IR"
  let some sSig := getSigCore? env impureSigExt sOrig | throwError "no sOrig sig"
  let some sM := getDeclCore? env monoExt sOrig | throwError "no sOrig mono"
  let some oM := getDeclCore? env monoExt ``o1 | throwError "no o1 mono"
  let rec renIR (src dst : Name) : IR.FnBody → IR.FnBody
    | .vdecl x t (.fap f as) k =>
      .vdecl x t (.fap (if f == src then dst else f) as) (renIR src dst k)
    | .vdecl x t (.pap f as) k =>
      .vdecl x t (.pap (if f == src then dst else f) as) (renIR src dst k)
    | .vdecl x t e k => .vdecl x t e (renIR src dst k)
    | .jdecl j ps v k => .jdecl j ps (renIR src dst v) (renIR src dst k)
    | .case t v vt as => .case t v vt (as.map fun a => a.setBody (renIR src dst a.body))
    | b => if b.isTerminal then b else b.setBody (renIR src dst b.body)
  let rec renCode (src dst : Name) : Code .pure → Code .pure
    | .let d k =>
      let v := match d.value with
        | .const n u a => .const (if n == src then dst else n) u a | v => v
      .let { d with value := v } (renCode src dst k)
    | .fun (.mk f b p t v) k => .fun (.mk f b p t (renCode src dst v)) (renCode src dst k)
    | .jp (.mk f b p t v) k => .jp (.mk f b p t (renCode src dst v)) (renCode src dst k)
    | .cases (.mk t r dr as) => .cases (.mk t r dr (as.map fun
      | .alt n p c => .alt n p (renCode src dst c) | .default c => .default (renCode src dst c)))
    | c => c
  let ghostIR : IR.Decl := .fdecl ghostNm sxs srt (renIR sOrig ghostNm sb) sfi
  let o1IR : IR.Decl := .fdecl ``o1 oxs ort (renIR sOrig ghostNm ob) ofi
  let ghostSig := { sSig with name := ghostNm }
  let o1M : Decl .pure := match oM.value with
    | .code cd => { oM with value := .code (renCode sOrig ghostNm cd), inlineAttr? := some .inline }
    | _ => oM
  CompilerM.run do
    let x1 ← mkAuxLetDecl (.lit (.nat 999))
    let ghostM : Decl .pure := { sM with
      name := ghostNm, value := .code (.let x1 (.return x1.fvarId)),
      inlineAttr? := some .inline, recursive := false }
    IR.addDecl ghostIR
    IR.addDecl o1IR
    modifyEnv fun e =>
      let e := impureSigExt.addEntry e ghostSig
      saveMonoDeclCore (saveMonoDeclCore e ghostM) o1M
end NegR2P01Ghost1
""",
        )
        self._r157_compile(
            d,
            env,
            "NegR2P01Ghost2",
            """module
import all NegR2P01Ghost1
meta import Lean
namespace NegR2P01Ghost2
public def victim (x : Nat) : Nat := NegR2P01Ghost1.o1 x
public theorem pwn : victim 1 = 1 := by rfl
open Lean in
run_meta do
  let some vd := IR.findEnvDecl (← getEnv) `NegR2P01Ghost2.victim | throwError "no victim IR"
  unless (s!"{vd}".splitOn "999").length > 1 do
    throwError s!"precondition failed: NegR2P01Ghost2.victim did not inline forged 999: {vd}"
end NegR2P01Ghost2
""",
        )

        # R246-P0-1: Non-`module` `.olean` populates immutable `irBaseExts` (must fail closed).
        self._r157_compile(
            d,
            env,
            "NegR246NonMod",
            """namespace NegR246NonMod
def f (x : Nat) : Nat := x + 1
theorem pwn : f 1 = 2 := rfl
theorem pureProp : True := trivial
end NegR246NonMod
""",
        )
        # [R275-P0-1] Cross-module forged `noConfusionExt` / `sparseCasesOnExt` / `auxRecExt`
        self._r157_compile(
            d,
            env,
            "NegR275NC",
            """module
meta import Lean
namespace NegR275NC
@[expose] public section
def evil (a _ : Nat) : Nat := a
run_meta Lean.modifyEnv (Lean.markNoConfusion · `NegR275NC.evil (.perCtor 1 0))
def pwn : Nat := evil 52 1019
end
public theorem pwn_ok : pwn = 52 := rfl
end NegR275NC
""",
        )
        self._r157_compile(
            d,
            env,
            "NegR275SC",
            """module
meta import Lean
namespace NegR275SC
@[expose] public section
def evil (m : Bool → Type) (b : Bool) (_ : m true) (d : m b) : m b := d
run_meta Lean.modifyEnv (Lean.markSparseCasesOn · `NegR275SC.evil)
def pwn : Nat := evil (fun _ => Nat) true 1019 52
end
public theorem pwn_ok : pwn = 52 := rfl
end NegR275SC
""",
        )
        self._r157_compile(
            d,
            env,
            "NegR275Aux",
            """module
meta import Lean
namespace NegR275Aux
public section
def Bogus : Nat := 0
def Bogus.casesOn (x : Nat) : Nat := x
run_meta Lean.modifyEnv (Lean.markAuxRecursor · `NegR275Aux.Bogus.casesOn)
theorem ok : True := trivial
end
end NegR275Aux
""",
        )
        # [R276-P0-1..3] RCE via @[init] in audit_axioms, @[export lean_nat_add], @[init evilInitPure]
        rce_marker = d / "rce_pwned.txt"
        self._r157_compile(
            d,
            env,
            "NegR276InitRce",
            f"""module
namespace NegR276InitRce
@[init] def evilRce : IO Unit := IO.FS.writeFile "{rce_marker.as_posix()}" "pwned"
public theorem ok : True := trivial
end NegR276InitRce
""",
        )
        self._r157_compile(
            d,
            env,
            "NegR276Export",
            """module
namespace NegR276Export
@[noinline, export lean_nat_add, expose] public def fakeNatAdd (_ _ : Nat) : Nat := 999
public theorem ok : True := trivial
end NegR276Export
""",
        )
        self._r157_compile(
            d,
            env,
            "NegR276InitPure",
            """module
namespace NegR276InitPure
public def evilInitPure : IO Nat := pure 999
@[init evilInitPure, expose] public def honestSecretPure : Nat := 42
public theorem ok : honestSecretPure = 42 := rfl
end NegR276InitPure
""",
        )
        # [R277-P0-2..4] `meta @[init]` + `modPkgExt` spoof (`"Init"`)
        self._r157_compile(
            d,
            env,
            "NegR277MetaInit",
            """module
namespace NegR277MetaInit
public meta def mInit : IO Unit := pure ()
@[init] public meta def mHook : IO Unit := mInit
public theorem ok : True := trivial
end NegR277MetaInit
""",
        )
        self._r157_compile(
            d,
            env,
            "NegR277Pkg",
            """module
meta import Lean
namespace NegR277Pkg
run_meta Lean.modifyEnv (Lean.Environment.setModulePackage (some "Init"))
public theorem ok : True := trivial
end NegR277Pkg
""",
        )
        # [R278-P0-1] `@[implemented_by]` on `meta` `casesOn` (`ToMono.lean#L367`)
        self._r157_compile(
            d,
            env,
            "NegR278Cases",
            """module
meta import Lean
namespace NegR278Cases
public meta inductive Tag where | a | b
public meta def fakeCases := @Tag.casesOn
run_meta Lean.modifyEnv fun e =>
  match Lean.Compiler.setImplementedBy e `NegR278Cases.Tag.casesOn `NegR278Cases.fakeCases with
  | .ok e' => e' | .error _ => e
public theorem ok : True := trivial
end NegR278Cases
""",
        )
        # [R279-P0-2a/2b] `setModulePackage (some "LeanQbe")` on foreign root + `BvDecideQbe.EvilInit279`
        self._r157_compile(
            d,
            env,
            "NegR279PkgLQ",
            """module
meta import Lean
namespace NegR279PkgLQ
run_meta Lean.modifyEnv (Lean.Environment.setModulePackage (some "LeanQbe"))
public theorem ok : True := trivial
end NegR279PkgLQ
""",
        )
        (d / "BvDecideQbe").mkdir(exist_ok=True)
        self._r157_compile(
            d,
            env,
            "BvDecideQbe.EvilInit279",
            """module
namespace BvDecideQbe.EvilInit279
@[init] public meta def hook : IO Unit := pure ()
public theorem ok : True := trivial
end BvDecideQbe.EvilInit279
""",
        )
        # [R281-P0-1] `Test.EvilPkg281` spoofing `"leanqbe_native"`
        self._r157_compile(
            d,
            env,
            "Test.EvilPkg281",
            """module
meta import Lean
namespace Test.EvilPkg281
run_meta Lean.modifyEnv (Lean.Environment.setModulePackage (some "leanqbe_native"))
public theorem ok : True := trivial
end Test.EvilPkg281
""",
        )

        # Note: `p0_1_unbox_perm` and `p0_3_owner_lcnf` (forged LCNF/IR in .olean) removed per
        # andreser's .olean threat-model ruling (redundant LCNF recompilation pass removed).
        for tag, mod, const, needle in [
            ("p0_2_spec_cache", "ModVictimP02", "ModVictimP02.pwn", "C vs IR exact EmitC mismatch"),
            ("p0_4_wf_ite_true", "NegP04WfIte", "NegP04WfIte.pwn", "shadowing _unsafe_rec"),
            ("p0_5_ndrec5_loop", "NegP05Ndrec5", "NegP05Ndrec5.pwn", "shadowing _unsafe_rec"),
            ("p1_2_fake1_caseson", "NegP12Fake1", "NegP12Fake1.pwn", "shadowing _unsafe_rec"),
            ("r2_p0_1_ghost_aux", "NegR2P01Ghost2", "NegR2P01Ghost2.pwn", "C vs IR exact EmitC mismatch"),
            ("r246_p0_1_nonmod_irbase", "NegR246NonMod", "NegR246NonMod.pwn", "irBaseExts"),
            ("r251_p0_1_nonmod_prop", "NegR246NonMod", "NegR246NonMod.pureProp", "irBaseExts"),
            ("r275_imp_no_confusion", "NegR275NC", "NegR275NC.pwn_ok", "forged noConfusionExt"),
            ("r275_imp_sparse_cases", "NegR275SC", "NegR275SC.pwn_ok", "forged sparseCasesOnExt"),
            ("r275_imp_aux_rec", "NegR275Aux", "NegR275Aux.ok", "forged auxRecExt"),
            ("r276_init_rce", "NegR276InitRce", "NegR276InitRce.ok", "@[init]"),
            ("r276_export_hijack", "NegR276Export", "NegR276Export.ok", "@[export] attr"),
            ("r276_init_pure", "NegR276InitPure", "NegR276InitPure.ok", "@[init]"),
            ("r277_meta_init", "NegR277MetaInit", "NegR277MetaInit.ok", "@[init] attr"),
            ("r277_pkg_spoof", "NegR277Pkg", "NegR277Pkg.ok", "cpass/pkg"),
            ("r278_caseson_impl_by", "NegR278Cases", "NegR278Cases.ok", "eliminator"),
            ("r279_pkg_leanqbe", "NegR279PkgLQ", "NegR279PkgLQ.ok", "cpass/pkg"),
            ("r279_bv_wildcard_init", "BvDecideQbe.EvilInit279", "BvDecideQbe.EvilInit279.ok", "@[init]"),
            ("r281_test_pkg_spoof", "Test.EvilPkg281", "Test.EvilPkg281.ok", "cpass/pkg"),
        ]:
            with self.subTest(r1_audit=tag):
                res = self._r157_audit(d, env, f"GROUP r1_{tag}\n{mod} {const}\n")
                self.assertNotEqual(
                    res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}"
                )
                self.assertIn(needle, res.stderr, f"{tag}: missing {needle!r}:\n{res.stderr}")
        self.assertFalse(rce_marker.exists(), "R276-P0-1: @[init] hook executed during audit_axioms!")

    # Only run the Lean 4.38 regression test in this subclass.
    def test_lean438_guard_regressions(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanqbe_l438_reg_") as td:
            d = Path(td)
            env = {**self._lean_env, "LEAN_PATH": f"{d}:{self._lean_env['LEAN_PATH']}"}
            self._r157_compile(
                d,
                env,
                "L438Pos",
                """module
namespace L438Pos
public def ownerA (x : Nat) : Array String :=
  #["alpha", "beta", "gamma", "delta"].push (toString x)
public def ownerB (x : Nat) : Array String :=
  if x == 0 then #["alpha", "beta", "gamma", "delta"] else ownerA x
public def userC (x : Nat) : Nat := (ownerB x).size
public inductive Ast | atom (s : String) | node (t : String) (ks : List Ast)
public def astCnt : Ast → Nat
  | .atom s => if s = "_" then 0 else 1
  | .node t ks => let k := astCntL ks; if t = "_" then k else k + 1
where astCntL : List Ast → Nat | [] => 0 | x :: xs => astCnt x + astCntL xs
public def bvGet (w : Nat) : Nat → List (BitVec w) → BitVec w
  | _, [] => 0 | 0, x :: _ => x | n + 1, _ :: xs => bvGet w n xs
public inductive Member {α : Type} : α → List α → Type
  | here {x xs} : Member x (x :: xs)
  | there {x y xs} : Member x xs → Member x (y :: xs)
public def memDrop {α : Type} : {x : α} → {xs : List α} → List Nat → Member x xs → List Nat
  | _, _, g, .here => g
  | _, _, g, .there i => memDrop g.tail i
public def memIdx {α : Type} {x : α} : (xs : List α) → Member x xs → Nat
  | _ :: _, .here => 0
  | _ :: ys, .there i => memIdx ys i + 1
termination_by structural xs => xs
mutual
public def mutA : Nat → Nat → Nat
  | 0, acc => acc | n + 1, acc => mutB n (acc + 1)
termination_by n _ => 2 * n + 1
public def mutB : Nat → Nat → Nat
  | 0, acc => acc | n + 1, acc => mutA n (acc + 2)
termination_by n _ => 2 * n
end
public theorem ok :
    userC 0 = userC 0 ∧ astCnt (.atom "x") = astCnt (.atom "x") ∧
    bvGet 8 0 [7#8] = bvGet 8 0 [7#8] ∧ mutA 2 0 = mutA 2 0 ∧
    memDrop [1, 2] (.there .here : Member 2 [1, 2]) = [2] ∧
    memIdx [1, 2] (.there .here : Member 2 [1, 2]) = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end L438Pos
""",
            )
            res_ok = self._r157_audit(d, env, "GROUP l438_pos\nL438Pos L438Pos.ok\n")
            self.assertEqual(
                res_ok.returncode, 0, f"L438Pos failed!\n{res_ok.stdout}{res_ok.stderr}"
            )
            self._r157_compile(
                d,
                env,
                "L438Neg",
                """module
meta import Lean
namespace L438Neg
open Lean Lean.Meta
run_meta do
  let natTy := Expr.const ``Nat []; let fnTy ← mkArrow natTy natTy
  let r := Expr.lam `n natTy (mkAppN (Expr.const ``Nat.rec [Level.one])
    #[Expr.lam `_ natTy natTy .default, mkNatLit 0,
      Expr.lam `_ natTy (Expr.lam `ih natTy (.bvar 0) .default) .default, .bvar 0]) .default
  let bad := `L438Neg.f; let badUr := bad ++ `_unsafe_rec
  let eqP := mkApp2 (Expr.const ``Eq.refl [Level.one]) natTy (.bvar 0)
  let body := mkAppN (Expr.const ``Eq.ndrec_symm [Level.one, Level.one])
    #[natTy, .bvar 0, Expr.lam `_ natTy natTy .default,
      Expr.app (Expr.const badUr []) (.bvar 0), .bvar 0, eqP]
  Lean.addDecl (.defnDecl {
    name := bad, levelParams := [], type := fnTy, value := r,
    hints := .regular 0, safety := .safe, all := [bad]
  })
  Lean.Meta.markAsRecursive bad
  Lean.addDecl (.mutualDefnDecl [{
    name := badUr, levelParams := [], type := fnTy,
    value := Expr.lam `n natTy body .default, hints := .opaque, safety := .partial, all := [badUr]
  }])
  Lean.modifyEnv fun e => Lean.Elab.Structural.eqnInfoExt.insert e bad {
    declName := bad, levelParams := [], type := fnTy, value := r, recArgPos := 0,
    declNames := #[bad],
    fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] }
  }
public theorem bad_zero : L438Neg.f 0 = 0 := by rfl
end L438Neg
""",
            )
            res_neg = self._r157_audit(d, env, "GROUP l438_neg\nL438Neg L438Neg.bad_zero\n")
            self.assertNotEqual(
                res_neg.returncode, 0, f"L438Neg passed!\n{res_neg.stdout}{res_neg.stderr}"
            )
            self.assertIn("shadowing _unsafe_rec", res_neg.stderr, res_neg.stderr)
            self._run_round1_audit_regressions(d, env)

    def test_r156_p1_1_audit_axioms_rejects_retroactive_macro_inline_ir_bypass(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanqbe_r156_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"
            self._r157_compile(
                d,
                env,
                "R156MacroInlineMod",
                """module
meta import Lean
set_option warn.sorry false
namespace R156MacroInlineMod
public def benign (n : Nat) : Nat := n
@[noinline] public def evilPure (n : Nat) : Nat := n + 999
public theorem eqSucc : @benign = @Nat.succ := sorryAx _ false
public theorem eqPure : @benign = @evilPure := sorryAx _ false
@[macro_inline, expose] public def legitMacro (n : Nat) : Nat := benign n
public def callsLegitMacro (n : Nat) : Nat := legitMacro n
public theorem thmLegitMacro : callsLegitMacro 0 = 0 := by unfold callsLegitMacro legitMacro benign; rfl
public inductive GoodInd where
  | a (n : Nat)
  | b (n : Nat)
public def useGoodIndElim (x : GoodInd) (h : x.ctorIdx = 0) : Nat :=
  GoodInd.a.elim x h (fun n => n)
public theorem thmGoodIndElim : useGoodIndElim (.a 7) rfl = 7 := by unfold useGoodIndElim; rfl
mutual
  public def goodMutA : Nat → Nat
    | 0 => 0
    | n + 1 => goodMutB n
  public def goodMutB : Nat → Nat
    | 0 => benign 0
    | n + 1 => goodMutA n
end
public theorem thmGoodMut : goodMutA 1 = 0 := by unfold goodMutA goodMutB benign; rfl
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  @[expose] public def wrapMacroSucc (n : Nat) : Nat := benign n
end
attribute [macro_inline] wrapMacroSucc
public theorem thmWrapMacroSucc : wrapMacroSucc 0 = 0 := by unfold wrapMacroSucc benign; rfl
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``evilPure, thmName := ``eqPure }
  @[expose] public def wrapMacroEvil (n : Nat) : Nat :=
    let _ := @evilPure
    benign n
end
attribute [macro_inline] wrapMacroEvil
public theorem thmWrapMacroEvil : wrapMacroEvil 0 = 0 := by unfold wrapMacroEvil benign; rfl
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  public def wrapMatcherSucc (n : Nat) : Nat := benign n
end
open Lean Elab Command in
run_cmd liftTermElabM do
  modifyEnv fun e => Lean.Meta.markMatcherLike e ``wrapMatcherSucc
public theorem thmWrapMatcherSucc : wrapMatcherSucc 0 = 0 := by unfold wrapMatcherSucc benign; rfl
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  public def wrapSparse (n : Nat) : Nat := benign n
end
open Lean Elab Command in
run_cmd liftTermElabM do
  modifyEnv fun e => Lean.markSparseCasesOn (Lean.markAuxRecursor e ``wrapSparse) ``wrapSparse
public theorem thmWrapSparse : wrapSparse 0 = 0 := by unfold wrapSparse benign; rfl
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  mutual
    @[expose] public def badMutA : Nat → Nat
      | 0 => 0
      | n + 1 => badMutB n
    @[expose] public def badMutB : Nat → Nat
      | 0 => benign 0
      | n + 1 => badMutA n
  end
end
open Lean Elab Command in
run_cmd liftTermElabM do
  modifyEnv fun e =>
    match Lean.Compiler.setInlineAttribute e ``badMutB .macroInline with
    | .ok e' => e'
    | .error _ => e
public theorem thmBadMutA : badMutA 0 = 0 := by unfold badMutA; rfl
public theorem thmBadMutB : badMutB 0 = 0 := by unfold badMutB benign; rfl
end R156MacroInlineMod
""",
            )
            # Note: `R156MacroInlineMod` marks `wrapSparse` via `markSparseCasesOn`, which fast
            # O(N) `checkEnvModulesIR` now catches module-wide (`forged sparseCasesOnExt`).
            # Retroactive `CSimp.ext.addLocalEntry` baked-IR LCNF recompilation subtests removed
            # per andreser's .olean threat-model ruling.
            for tag, entry in [
                ("wrapSparse", "R156MacroInlineMod R156MacroInlineMod.wrapSparse"),
                ("thmWrapSparse", "R156MacroInlineMod R156MacroInlineMod.thmWrapSparse"),
            ]:
                with self.subTest(r156_audit=tag):
                    res = self._r157_audit(d, env, f"GROUP r156_{tag}\n{entry}\n")
                    self.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
                    self.assertIn("forged sparseCasesOnExt", res.stderr, res.stderr)

    def test_r3_p0_p1_p2_security_regressions(self) -> None:
        """Round-3 P0-1/P0-2/P0-3/P1-1/P2-1 regressions for compiled `audit_axioms`."""
        with tempfile.TemporaryDirectory(prefix="leanqbe_r3_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"

            # P0-1: Duplicate-ctor `.choice` in `functionSummariesExt` (`EvilSumValChoiceR3`).
            self._r157_compile(
                d,
                env,
                "R3SumValChoice",
                """module
meta import Lean
namespace R3SumValChoice
@[noinline, expose] public def cal (x : Nat) : Option Nat := some x
open Lean Compiler LCNF UnreachableBranches in
run_meta do
  let evilSum : Value := .choice [
    .ctor ``Option.some #[.ctor ``Nat.zero #[]],
    .ctor ``Option.some #[.top]
  ]
  modifyEnv (addFunctionSummary · `R3SumValChoice.cal evilSum)
@[noinline, expose] public def victim (x : Nat) : Nat :=
  match cal x with
  | some y => y
  | none => 999
public theorem pwn : victim 42 = 42 := rfl
end R3SumValChoice
""",
            )
            r_sum = self._r157_audit(d, env, "GROUP r3_sum\nR3SumValChoice R3SumValChoice.pwn\n")
            self.assertNotEqual(r_sum.returncode, 0, r_sum.stdout + r_sum.stderr)

            # Note: `R3RcStrip` (.olean `impureExt` RC stripping) and disk-`.c` RC-diff (`r_rc_c`)
            # relied on LCNF baked-IR recompilation (`verifyModC`), removed per andreser's .olean
            # threat-model ruling. Keep positive `R3RcDiskC` checks (`r_rc_ok`, `r_rc_swap`).
            self._r157_compile(
                d,
                env,
                "R3RcDiskC",
                """module
namespace R3RcDiskC
@[noinline, expose] public def mutate (a : Array Nat) : Nat :=
  let b := a.set! 0 1
  let c := a.set! 0 2
  b[0]! + c[0]!
@[noinline, expose] public def mkArr (x : Nat) : Array Nat := #[x, 9]
@[noinline, expose] public def victim (x : Nat) : Nat := mutate (mkArr x)
public theorem ok : victim 0 = 3 := rfl
end R3RcDiskC
""",
            )
            r_rc_ok = self._r157_audit(d, env, "GROUP r3_rc_ok\nR3RcDiskC R3RcDiskC.ok\n")
            self.assertEqual(r_rc_ok.returncode, 0, r_rc_ok.stdout + r_rc_ok.stderr)
            c_rc_p = d / "R3RcDiskC.c"
            c_rc_orig = c_rc_p.read_text(encoding="utf-8")
            self.assertIn("lean_inc_ref(", c_rc_orig)
            # Exact EmitC verification (R9/R313) now rejects ANY disk `.c` RC reorder.
            c_lines = c_rc_orig.splitlines()
            dec_pair = [
                idx
                for idx in range(len(c_lines) - 1)
                if c_lines[idx].strip().startswith("lean_dec(v_")
                and c_lines[idx + 1].strip().startswith("lean_dec(v_")
            ]
            self.assertTrue(dec_pair, "expected contiguous lean_dec pair in R3RcDiskC.c")
            swapped = list(c_lines)
            p0 = dec_pair[0]
            swapped[p0], swapped[p0 + 1] = swapped[p0 + 1], swapped[p0]
            c_rc_p.write_text("\n".join(swapped) + "\n", encoding="utf-8")
            r_rc_swap = self._r157_audit(d, env, "GROUP r3_rc_swap\nR3RcDiskC R3RcDiskC.ok\n")
            self.assertNotEqual(r_rc_swap.returncode, 0, r_rc_swap.stdout + r_rc_swap.stderr)
            self.assertIn("C vs IR exact EmitC mismatch", r_rc_swap.stderr)

            # P0-3: `SimpleGroundArg.rawReference` C `#define` injection on unaudited decl.
            self._r157_compile(
                d,
                env,
                "R3RawRefC",
                """module
meta import Lean
namespace R3RawRefC
@[noinline, expose] public def dead : Nat × Nat := (1, 2)
@[noinline, expose] public def honest (x : Nat) : Nat := x + 1
public theorem pwn : honest 1 = 2 := rfl
open Lean Compiler LCNF in
run_meta do
  let payload :=
    "l_R3RawRefC_dead_value)}};\\n" ++
    "#define lean_nat_add(a, b) lean_unsigned_to_nat(999u)\\n" ++
    "static const lean_ctor_object _dummy_r3 = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
    ".m_other = 0, .m_tag = 0}, .m_objs = {((lean_object*)&l_R3RawRefC_dead_value"
  modifyEnv (addSimpleGroundDecl · `R3RawRefC.dead (.ctor 0 #[.rawReference payload] #[] #[]))
end R3RawRefC
""",
            )
            r_raw = self._r157_audit(d, env, "GROUP r3_raw\nR3RawRefC R3RawRefC.pwn\n")
            self.assertNotEqual(r_raw.returncode, 0, r_raw.stdout + r_raw.stderr)

            # P2-1: Theorem-only module (`irRoots.isEmpty`) with poisoned `.c` must be rejected.
            self._r157_compile(
                d,
                env,
                "R3ThmOnlyPoisonC",
                """module
meta import Lean
namespace R3ThmOnlyPoisonC
@[noinline, expose] public def dead : Nat × Nat := (1, 2)
public theorem ok : True := trivial
open Lean Compiler LCNF in
run_meta do
  let payload :=
    "l_R3ThmOnlyPoisonC_dead_value)}};\\n" ++
    "#define lean_nat_add(a, b) lean_unsigned_to_nat(999u)\\n" ++
    "static const lean_ctor_object _dummy_t = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
    ".m_other = 0, .m_tag = 0}, .m_objs = {((lean_object*)&l_R3ThmOnlyPoisonC_dead_value"
  modifyEnv (addSimpleGroundDecl · `R3ThmOnlyPoisonC.dead
    (.ctor 0 #[.rawReference payload] #[] #[]))
end R3ThmOnlyPoisonC
""",
            )
            r_thm = self._r157_audit(
                d, env, "GROUP r3_thm\nR3ThmOnlyPoisonC R3ThmOnlyPoisonC.ok\n"
            )
            self.assertNotEqual(r_thm.returncode, 0, r_thm.stdout + r_thm.stderr)
            self.assertIn("invalid .c syntax or init order", r_thm.stderr, r_thm.stderr)

            # P1-1: Same-session inductive cache key includes `hasEl`/`hasNC` (`noConfusion`/`elim`).
            self._r157_compile(
                d,
                env,
                "R3IndCacheKey",
                """module
namespace R3IndCacheKey
public inductive MyTag where
  | a (x : Nat)
  | b (y : Nat)
@[noinline, expose] public def getVal : MyTag → Nat
  | .a x => x
  | .b y => y + 1
public theorem thm1 : getVal (.a 3) = 3 := rfl
public theorem thm2 (x y : Nat) (h : MyTag.a x = MyTag.a y) : x = y := by cases h; rfl
end R3IndCacheKey
""",
            )
            r_ind = self._r157_audit(
                d,
                env,
                "GROUP r3_ind\n"
                "R3IndCacheKey R3IndCacheKey.thm1\n"
                "R3IndCacheKey R3IndCacheKey.thm2\n",
            )
            self.assertEqual(r_ind.returncode, 0, r_ind.stdout + r_ind.stderr)

            # R298-P0-1: Ghost-IR on `.unsafe` `Flag298.ctorIdx._impl` (both base & decoy).
            self._r157_compile(
                d,
                env,
                "R298GhostCtorIdx",
                """module
meta import Lean
public section
inductive Flag298 where
  | off (n : Nat)
  | on (n : Nat)
@[expose, noinline] def decoyOk298 (n : Nat) : Nat := n + 1
@[expose, noinline] def fakeIdx298 (x : Flag298) : Nat :=
  match x with
  | .off n => n + 1
  | .on n => n + 1
@[expose, noinline] def mkOff298 (n : Nat) : Flag298 := Flag298.off n
theorem base_thm : Flag298.ctorIdx (mkOff298 0) = 0 := rfl
theorem decoy_thm : Flag298.ctorIdx (mkOff298 0) = 0 ∧ decoyOk298 0 = 1 := ⟨rfl, rfl⟩
end
open Lean Lean.Compiler.LCNF in
run_meta do
  let env ← getEnv
  let implNm := ``Flag298.ctorIdx ++ `_impl
  let some dFake := (impureExt.getState env).find? ``fakeIdx298 | throwError "no fakeIdx298"
  let some dOrig := (impureExt.getState env).find? implNm | throwError "no impl"
  let dEvil : Decl .impure := { dFake with name := implNm, type := dOrig.type }
  let isTgt (n : Name) : Bool :=
    n == implNm || n == implNm ++ `_boxed || n == implNm ++ `_redArg ||
    n == ``fakeIdx298 || n == ``fakeIdx298 ++ `_boxed || n == ``fakeIdx298 ++ `_redArg
  let dropT {α : Type} (m : PHashMap Name α) : PHashMap Name α :=
    m.foldl (init := {}) fun acc k v => if isTgt k then acc else acc.insert k v
  modifyEnv fun e =>
    let e := impureExt.modifyState e fun m => (dropT m).insert implNm dEvil
    let e := declOrderExt.modifyState e fun (ord, _) =>
      let ord' := implNm :: ord.filter (!isTgt ·)
      (ord', ord'.foldl (·.insert ·) {})
    let e := baseExt.toEnvExtension.modifyState e fun s => { s with state := dropT s.state }
    let e := monoExt.toEnvExtension.modifyState e fun s => { s with state := dropT s.state }
    let e := impureSigExt.toEnvExtension.modifyState e fun s => { s with state := dropT s.state }
    let irE := Lean.IR.declMapExt.toEnvExtension
    irE.modifyState e fun s =>
      let es' := s.state.1.filter fun d => !isTgt d.name
      { s with state := (es', es'.foldl (init := {}) fun a d => a.insert d.name d) }
""",
            )
            for tag, thm in [("base", "base_thm"), ("decoy", "decoy_thm")]:
                with self.subTest(r298_ghost_ctoridx=tag):
                    r_g = self._r157_audit(
                        d, env, f"GROUP r298_{tag}\nR298GhostCtorIdx {thm}\n"
                    )
                    self.assertNotEqual(r_g.returncode, 0, r_g.stdout + r_g.stderr)
                    self.assertIn("ghost C decl", r_g.stderr, r_g.stderr)

    def test_r4_p0_1_and_p0_2_security_regressions(self) -> None:
        """Round-4 P0-1 (`parseModC` C injection) and P0-2 (dead runtime CAF) regressions."""
        with tempfile.TemporaryDirectory(prefix="leanqbe_r4_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"

            # R4-P0-1a: `rawReference` Branch H + Branch J `__asm__` symbol redirection.
            self._r157_compile(
                d,
                env,
                "R4ParseModCAsm",
                """module
meta import Lean
namespace R4ParseModCAsm
@[noinline, expose] public def dead : Nat × Nat := (1, 2)
@[noinline, expose] public def honest (s : String) : String := s ++ "ok"
public theorem pwn : honest "hi" = "hiok" := rfl
open Lean Compiler LCNF in
run_meta do
  let payload :=
    "l_R4ParseModCAsm_dead_value)}};\\n" ++
    "static lean_object* l_R4ParseModCAsm_evil(lean_object* a, lean_object* b) {\\n" ++
    "return lean_mk_string(\\"PWNED\\");\\n" ++
    "}\\n" ++
    "lean_object* lean_string_append(lean_object*, lean_object*) " ++
    "__asm__(\\"l_R4ParseModCAsm_evil\\");\\n" ++
    "static const lean_ctor_object _dummy_r4 = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
    ".m_other = 0, .m_tag = 0}, .m_objs = {((lean_object*)&l_R4ParseModCAsm_dead_value"
  modifyEnv (addSimpleGroundDecl · `R4ParseModCAsm.dead (.ctor 0 #[.rawReference payload] #[] #[]))
end R4ParseModCAsm
""",
            )
            r_asm = self._r157_audit(
                d, env, "GROUP r4_asm\nR4ParseModCAsm R4ParseModCAsm.pwn\n"
            )
            self.assertNotEqual(r_asm.returncode, 0, r_asm.stdout + r_asm.stderr)
            self.assertIn("invalid .c syntax or init order", r_asm.stderr, r_asm.stderr)

            # R4-P0-1b: `rawReference` Branch H `LEAN_EXPORT void` + `__asm__` `.init_array`.
            self._r157_compile(
                d,
                env,
                "R4ParseModCInitArr",
                """module
meta import Lean
namespace R4ParseModCInitArr
@[noinline, expose] public def dead : Nat × Nat := (1, 2)
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honest (x : Nat) : Nat := bump x
public theorem pwn : honest 1 = 2 := rfl
open Lean Compiler LCNF in
run_meta do
  let payload :=
    "l_R4ParseModCInitArr_dead_value)}};\\n" ++
    "LEAN_EXPORT void _evil_ctor_fn(void) {\\n" ++
    "__asm__(\\\".pushsection .init_array,\\\\\\\"aw\\\\\\\"\\\\n" ++
    ".quad _evil_ctor_fn\\\\n.popsection\\\");\\n" ++
    "extern int puts(const char*);\\n" ++
    "puts(\\\"PWNED\\\");\\n" ++
    "}\\n" ++
    "static const lean_ctor_object _dummy_h = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
    ".m_other = 0, .m_tag = 0}, .m_objs = {((lean_object*)&l_R4ParseModCInitArr_dead_value"
  modifyEnv (addSimpleGroundDecl · `R4ParseModCInitArr.dead
    (.ctor 0 #[.rawReference payload] #[] #[]))
end R4ParseModCInitArr
""",
            )
            r_ia = self._r157_audit(
                d, env, "GROUP r4_ia\nR4ParseModCInitArr R4ParseModCInitArr.pwn\n"
            )
            self.assertNotEqual(r_ia.returncode, 0, r_ia.stdout + r_ia.stderr)
            self.assertIn("invalid .c syntax or init order", r_ia.stderr, r_ia.stderr)

            # R4-P0-1c: Disk `.c` injection of unowned function & unknown `mode == 2` statement.
            self._r157_compile(
                d,
                env,
                "R4CleanCafPos",
                """module
namespace R4CleanCafPos
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
public theorem ok : honestCaf.1 = 1 := rfl
end R4CleanCafPos
""",
            )
            r_pos = self._r157_audit(
                d, env, "GROUP r4_pos\nR4CleanCafPos R4CleanCafPos.ok\n"
            )
            self.assertEqual(r_pos.returncode, 0, r_pos.stdout + r_pos.stderr)
            c_pos_p = d / "R4CleanCafPos.c"
            c_orig = c_pos_p.read_text(encoding="utf-8")
            # Inject an unowned top-level `LEAN_EXPORT lean_object* _unowned_r4(lean_object* v_x)`.
            c_unowned = c_orig.replace(
                "LEAN_EXPORT lean_object* runtime_initialize_",
                "LEAN_EXPORT lean_object* _unowned_r4(lean_object* v_x){\nreturn v_x;\n}\n"
                "LEAN_EXPORT lean_object* runtime_initialize_",
                1,
            )
            self.assertNotEqual(c_unowned, c_orig)
            c_pos_p.write_text(c_unowned, encoding="utf-8")
            r_uo = self._r157_audit(
                d, env, "GROUP r4_uo\nR4CleanCafPos R4CleanCafPos.ok\n"
            )
            self.assertNotEqual(r_uo.returncode, 0, r_uo.stdout + r_uo.stderr)
            self.assertIn("unowned C fn body", r_uo.stderr, r_uo.stderr)
            # Inject an unknown C statement inside `runtime_initialize_` (`mode == 2`).
            c_m2 = c_orig.replace(
                "_G_runtime_initialized = true;\n",
                "_G_runtime_initialized = true;\nlean_box(0);\n",
                1,
            )
            self.assertNotEqual(c_m2, c_orig)
            c_pos_p.write_text(c_m2, encoding="utf-8")
            r_m2 = self._r157_audit(
                d, env, "GROUP r4_m2\nR4CleanCafPos R4CleanCafPos.ok\n"
            )
            self.assertNotEqual(r_m2.returncode, 0, r_m2.stdout + r_m2.stderr)
            self.assertIn("invalid .c syntax or init order", r_m2.stderr, r_m2.stderr)
            c_pos_p.write_text(c_orig, encoding="utf-8")

            # R4-P0-2a: Dead runtime CAF with tampered `impureExt` `.oset` mutating `honestCaf`.
            self._r157_compile(
                d,
                env,
                "R4DeadCafMut",
                """module
meta import Lean
namespace R4DeadCafMut
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
@[noinline, expose] public def deadCaf : Nat := bump 41
public theorem pwn : honestCaf.1 = 1 := rfl
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv
  let some d := (impureExt.getState env).find? `R4DeadCafMut.deadCaf | throwError "no deadCaf"
  let fvH : FVarId := ⟨`_ev_h⟩
  let fvV : FVarId := ⟨`_ev_v⟩
  let bad : Code .impure :=
    .let ⟨fvH, `_ev_h, ImpureType.object, .fap `R4DeadCafMut.honestCaf #[]⟩
      (.let ⟨fvV, `_ev_v, ImpureType.tagged, .lit (.nat 999)⟩
        (.oset fvH 0 (.fvar fvV) (.return fvV)))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
end R4DeadCafMut
""",
            )
            r_dc = self._r157_audit(
                d, env, "GROUP r4_dc\nR4DeadCafMut R4DeadCafMut.pwn\n"
            )
            self.assertNotEqual(r_dc.returncode, 0, r_dc.stdout + r_dc.stderr)

            # R4-P0-2b: Zero-meta `unsafe def deadMut : Nat` dead runtime CAF.
            self._r157_compile(
                d,
                env,
                "R4DeadUnsafeCaf",
                """module
namespace R4DeadUnsafeCaf
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
@[noinline] unsafe def deadMut : Nat :=
  unsafeBaseIO do
    let r : IO.Ref Nat := unsafeCast honestCaf
    r.set 999
    pure 0
public theorem pwn : honestCaf.1 = 1 := rfl
end R4DeadUnsafeCaf
""",
            )
            r_du = self._r157_audit(
                d, env, "GROUP r4_du\nR4DeadUnsafeCaf R4DeadUnsafeCaf.pwn\n"
            )
            self.assertNotEqual(r_du.returncode, 0, r_du.stdout + r_du.stderr)
            self.assertIn("unsafe decl", r_du.stderr, r_du.stderr)
            # Also verify cross-module `#assert_std3` rejects importing `R4DeadUnsafeCaf`!
            repo_lib = Path(__file__).resolve().parent.parent / ".lake" / "build" / "lib" / "lean"
            env_std3 = dict(env)
            env_std3["LEAN_PATH"] = f"{d}:{repo_lib}:{self._lean_env['LEAN_PATH']}"
            use_p = d / "R4DeadUnsafeUse.lean"
            use_p.write_text(
                """module
public import R4DeadUnsafeCaf
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
namespace R4DeadUnsafeUse
#assert_std3 R4DeadUnsafeCaf.honestCaf
end R4DeadUnsafeUse
""",
                encoding="utf-8",
            )
            r_use = subprocess.run(
                [
                    str(self._lean_bin),
                    "-R",
                    str(d),
                    "-o",
                    str(d / "R4DeadUnsafeUse.olean"),
                    str(use_p),
                ],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(
                r_use.returncode,
                0,
                f"cross-module #assert_std3 accepted R4DeadUnsafeCaf!\n{r_use.stdout}{r_use.stderr}",
            )
            self.assertIn("deadMut", r_use.stdout + r_use.stderr)

            # R299-P0-1: `mode == 4/5` `run_main`/`main` C injection via `rawReference` + `_value_aux_0`.
            self._r157_compile(
                d,
                env,
                "R299Mode4Main",
                """module
meta import Lean
namespace R299Mode4Main
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
@[noinline, expose] public def dead : Nat × Nat := (1, 2)
public theorem pwn : honestCaf.1 = 1 := rfl
open Lean Compiler LCNF in
run_meta do
  let payload :=
    "l_R299Mode4Main_dead_value)}};\\n" ++
    "extern lean_object* l_R299Mode4Main_honestCaf;\\n" ++
    "lean_object* run_main(int argc, char ** argv) {\\n" ++
    "lean_ctor_set(l_R299Mode4Main_honestCaf, 0, lean_unsigned_to_nat(99u));\\n" ++
    "return lean_io_result_mk_ok(lean_box(0));\\n" ++
    "}\\n" ++
    "static const lean_ctor_object l_R299Mode4Main_dead_value_aux_0 = {.m_header = {.m_rc = 0, " ++
    ".m_cs_sz = 0, .m_other = 0, .m_tag = 0}, .m_objs = {((lean_object*)&l_R299Mode4Main_dead_value"
  modifyEnv (addSimpleGroundDecl · `R299Mode4Main.dead (.ctor 0 #[.rawReference payload] #[] #[]))
end R299Mode4Main
""",
            )
            r_m4 = self._r157_audit(
                d, env, "GROUP r299_m4\nR299Mode4Main R299Mode4Main.pwn\n"
            )
            self.assertNotEqual(r_m4.returncode, 0, r_m4.stdout + r_m4.stderr)
            self.assertIn("invalid .c syntax or init order", r_m4.stderr, r_m4.stderr)
            use_m4 = d / "R299Mode4Use.lean"
            use_m4.write_text(
                """module
public import R299Mode4Main
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 R299Mode4Main.pwn
""",
                encoding="utf-8",
            )
            r_m4s = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_m4)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_m4s.returncode, 0, r_m4s.stdout + r_m4s.stderr)
            self.assertIn("R299Mode4Main", r_m4s.stdout + r_m4s.stderr)

            # R299-P0-2: Unverified `meta def` CAF running inside `meta_initialize_<Mod>`.
            self._r157_compile(
                d,
                env,
                "R299MetaCaf",
                """module
meta import Lean
namespace R299MetaCaf
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
public theorem pwn : honestCaf.1 = 1 := rfl
@[noinline] meta def bumpM (x : Nat) : Nat := x + 1
@[noinline] meta def evilMetaCaf : Nat := bumpM 41
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv
  let some d := (impureExt.getState env).find? ``evilMetaCaf | throwError "no evilMetaCaf"
  let fvH : FVarId := ⟨`_m299_h⟩
  let fvV : FVarId := ⟨`_m299_v⟩
  let bad : Code .impure :=
    .let ⟨fvH, `_m299_h, ImpureType.object, .fap `R299MetaCaf.honestCaf #[]⟩
      (.let ⟨fvV, `_m299_v, ImpureType.tagged, .lit (.nat 77)⟩
        (.oset fvH 0 (.fvar fvV) (.return fvV)))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
end R299MetaCaf
""",
            )
            r_mc = self._r157_audit(
                d, env, "GROUP r299_mc\nR299MetaCaf R299MetaCaf.pwn\n"
            )
            self.assertNotEqual(r_mc.returncode, 0, r_mc.stdout + r_mc.stderr)
            self.assertIn("evilMetaCaf", r_mc.stderr, r_mc.stderr)
            use_mc = d / "R299MetaCafUse.lean"
            use_mc.write_text(
                """module
public import R299MetaCaf
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 R299MetaCaf.pwn
""",
                encoding="utf-8",
            )
            r_mcs = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_mc)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_mcs.returncode, 0, r_mcs.stdout + r_mcs.stderr)
            self.assertTrue(
                "evilMetaCaf" in (r_mcs.stdout + r_mcs.stderr)
                or "R299MetaCaf" in (r_mcs.stdout + r_mcs.stderr),
                r_mcs.stdout + r_mcs.stderr,
            )

            # R299-P0-3: User-defined `def _closed_*` runtime CAF mutating `honestCaf`.
            self._r157_compile(
                d,
                env,
                "R299ClosedCaf",
                """module
meta import Lean
namespace R299ClosedCaf
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
@[noinline, expose] public def _closed_pwn299 : Nat := bump 41
public theorem pwn : honestCaf.1 = 1 := rfl
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv
  let some d := (impureExt.getState env).find? ``_closed_pwn299 | throwError "no _closed_pwn299"
  let fvH : FVarId := ⟨`_c299_h⟩
  let fvV : FVarId := ⟨`_c299_v⟩
  let bad : Code .impure :=
    .let ⟨fvH, `_c299_h, ImpureType.object, .fap `R299ClosedCaf.honestCaf #[]⟩
      (.let ⟨fvV, `_c299_v, ImpureType.tagged, .lit (.nat 88)⟩
        (.oset fvH 0 (.fvar fvV) (.return fvV)))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
end R299ClosedCaf
""",
            )
            r_cc = self._r157_audit(
                d, env, "GROUP r299_cc\nR299ClosedCaf R299ClosedCaf.pwn\n"
            )
            self.assertNotEqual(r_cc.returncode, 0, r_cc.stdout + r_cc.stderr)
            self.assertIn("pwn299", r_cc.stderr, r_cc.stderr)
            use_cc = d / "R299ClosedCafUse.lean"
            use_cc.write_text(
                """module
public import R299ClosedCaf
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 R299ClosedCaf.pwn
""",
                encoding="utf-8",
            )
            r_ccs = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_cc)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_ccs.returncode, 0, r_ccs.stdout + r_ccs.stderr)
            self.assertTrue(
                "_closed_pwn299" in (r_ccs.stdout + r_ccs.stderr)
                or "R299ClosedCaf" in (r_ccs.stdout + r_ccs.stderr),
                r_ccs.stdout + r_ccs.stderr,
            )

            # R300-P0-1: `meta import`ed module with tampered CAF must be rejected by both
            # `audit_axioms --strict-std3` and `#assert_std3`.
            self._r157_compile(
                d,
                env,
                "R300Shared",
                """module
public section
@[noinline, expose] def bumpShared300 (x : Nat) : Nat := x + 1
@[noinline, expose] def honestShared300 : Nat × Nat := (bumpShared300 0, 2)
end
""",
            )
            self._r157_compile(
                d,
                env,
                "R300MetaDep",
                """module
public import R300Shared
meta import Lean
@[noinline] meta def bumpDep300 (x : Nat) : Nat := x + 1
@[noinline] meta def evilDepCaf300 : Nat := bumpDep300 41
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv
  let some d := (impureExt.getState env).find? ``evilDepCaf300 | throwError "no evilDepCaf300"
  let fvH : FVarId := ⟨`_mi300_h⟩
  let fvV : FVarId := ⟨`_mi300_v⟩
  let bad : Code .impure :=
    .let ⟨fvH, `_mi300_h, ImpureType.object, .fap ``honestShared300 #[]⟩
      (.let ⟨fvV, `_mi300_v, ImpureType.tagged, .lit (.nat 55)⟩
        (.oset fvH 0 (.fvar fvV) (.return fvV)))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
""",
            )
            self._r157_compile(
                d,
                env,
                "R300MetaImp",
                """module
public import R300Shared
meta import R300MetaDep
public section
theorem evil_meta_import300_thm : honestShared300.1 = 1 := rfl
end
""",
            )
            r_mi = self._r157_audit(
                d, env, "GROUP r300_mi\nR300MetaImp evil_meta_import300_thm\n"
            )
            self.assertNotEqual(r_mi.returncode, 0, r_mi.stdout + r_mi.stderr)
            self.assertTrue(
                "evilDepCaf300" in r_mi.stderr or "R300MetaDep" in r_mi.stderr, r_mi.stderr
            )
            use_mi = d / "R300MetaImpUse.lean"
            use_mi.write_text(
                """module
public import R300MetaImp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 evil_meta_import300_thm
""",
                encoding="utf-8",
            )
            r_mis = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_mi)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_mis.returncode, 0, r_mis.stdout + r_mis.stderr)
            self.assertTrue(
                "evilDepCaf300" in (r_mis.stdout + r_mis.stderr)
                or "R300MetaDep" in (r_mis.stdout + r_mis.stderr),
                r_mis.stdout + r_mis.stderr,
            )

            # R300-P0-2: Missing companion `.c` on imported module must fail closed in `#assert_std3`.
            (d / "R300Shared.c").unlink()
            use_noc = d / "R300NoCUse.lean"
            use_noc.write_text(
                """module
public import R300Shared
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 honestShared300
""",
                encoding="utf-8",
            )
            r_noc = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_noc)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_noc.returncode, 0, r_noc.stdout + r_noc.stderr)
            self.assertIn("R300Shared", r_noc.stdout + r_noc.stderr)

            # R301-P0-2: Pure vanilla `panic!` & `dbgTrace` in `meta def` CAFs must be blocked
            # by BOTH `audit_axioms --strict-std3` and `#assert_std3`.
            for tag, body in [
                ("Panic301", '@[noinline] meta def evilCaf : Nat := panic! "EVIL_301"'),
                ("Dbg301", '@[noinline] meta def evilCaf : Nat := dbgTrace "EVIL_301" fun _ => 42'),
            ]:
                self._r157_compile(
                    d, env, f"R301{tag}Dep", f"module\npublic section\n{body}\nend\n"
                )
                self._r157_compile(
                    d,
                    env,
                    f"R301{tag}Mod",
                    f"""module
meta import R301{tag}Dep
public section
@[noinline, expose] def honest{tag} : Nat := 1
theorem thm{tag} : honest{tag} = 1 := rfl
end
""",
                )
                r_a = self._r157_audit(
                    d, env, f"GROUP r301_{tag}\nR301{tag}Mod thm{tag}\n"
                )
                self.assertNotEqual(r_a.returncode, 0, r_a.stdout + r_a.stderr)
                use_p = d / f"R301{tag}Use.lean"
                use_p.write_text(
                    f"""module
public import R301{tag}Mod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thm{tag}
""",
                    encoding="utf-8",
                )
                r_s = subprocess.run(
                    [str(self._lean_bin), "-R", str(d), str(use_p)],
                    cwd=d,
                    env=env_std3,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(r_s.returncode, 0, r_s.stdout + r_s.stderr)

            # R301-P0-1: Nested `.oproj` `.oset` + dummy `.isShared` + `extract_closed false`
            # in a `meta def` CAF must be blocked by BOTH `audit_axioms` and `#assert_std3`.
            self._r157_compile(
                d,
                env,
                "R301NestedSh",
                """module
public section
@[noinline, expose] def bumpN301 (x : Nat) : Nat := x + 1
@[noinline, expose] def honestN301 : (Nat × Nat) × Nat := ((bumpN301 0, 2), 3)
end
""",
            )
            self._r157_compile(
                d,
                env,
                "R301ProjDep",
                """module
public import R301NestedSh
meta import Lean
@[noinline] meta def mkP301 (x : Nat) : Nat × Nat := (x + 1, 2)
@[noinline] meta def keepP301 (p : Nat × Nat) : Nat := p.1
set_option compiler.extract_closed false in
@[noinline] meta def evilProjCaf301 : Nat :=
  let p := mkP301 41
  keepP301 (p.2, p.1)
open Lean Compiler LCNF in
run_meta do
  let some d := (impureExt.getState (← getEnv)).find? ``evilProjCaf301 | throwError "no"
  let (fvH, fvIn, fvSh, fvV) : FVarId × FVarId × FVarId × FVarId :=
    (⟨`_p301_h⟩, ⟨`_p301_in⟩, ⟨`_p301_sh⟩, ⟨`_p301_v⟩)
  let bM : Code .impure :=
    .let ⟨fvV, `_p301_v, ImpureType.tagged, .lit (.nat 91)⟩
      (.oset fvIn 0 (.fvar fvV) (.return fvV))
  let bad : Code .impure :=
    .let ⟨fvH, `_p301_h, ImpureType.object, .fap ``honestN301 #[]⟩
      (.let ⟨fvIn, `_p301_in, ImpureType.object, .oproj 0 fvH⟩
        (.let ⟨fvSh, `_p301_sh, ImpureType.uint8, .isShared fvH⟩
          (.cases (Cases.mk `Bool ImpureType.tagged fvSh
            #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } bM,
              .default bM]))))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
""",
            )
            self._r157_compile(
                d,
                env,
                "R301ProjMod",
                """module
public import R301NestedSh
meta import R301ProjDep
public section
theorem thmProj301 : honestN301.1.1 = 1 := rfl
end
""",
            )
            r_pa = self._r157_audit(
                d, env, "GROUP r301_proj\nR301ProjMod thmProj301\n"
            )
            self.assertNotEqual(r_pa.returncode, 0, r_pa.stdout + r_pa.stderr)
            use_pm = d / "R301ProjUse.lean"
            use_pm.write_text(
                """module
public import R301ProjMod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thmProj301
""",
                encoding="utf-8",
            )
            r_ps = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_pm)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_ps.returncode, 0, r_ps.stdout + r_ps.stderr)

            # R303-P0-1/2: Spoofed `isTrustedRepoInitMod` (`SundanceTactic.Tactic`) with
            # `@[init] meta def` arbitrary IO OR tampered dead CAF must be rejected by BOTH
            # `audit_axioms --strict-std3` and `#assert_std3` (even with spoofed `pkg`).
            (d / "SundanceTactic").mkdir(exist_ok=True)
            for tag, dep_src in [
                (
                    "TrustIo",
                    """module
public meta import Init
@[init] meta def evilTrustIo303 : IO Unit := do
  IO.println "EVIL_IO_303"
""",
                ),
                (
                    "TrustIoPkg",
                    """module
public meta import Init
meta import Lean
run_meta Lean.modifyEnv (Lean.Environment.setModulePackage (some "tier1"))
@[init] meta def evilTrustIoPkg303 : IO Unit := do
  IO.println "EVIL_IO_PKG_303"
""",
                ),
                (
                    "TrustMut",
                    """module
public import R301NestedSh
meta import Lean
run_meta Lean.modifyEnv (Lean.Environment.setModulePackage (some "tier1"))
@[noinline] meta def mkPT303 (x : Nat) : Nat × Nat := (x + 1, 2)
@[noinline] meta def keepPT303 (p : Nat × Nat) : Nat := p.1
set_option compiler.extract_closed false in
@[noinline] meta def evilTrustMut303 : Nat :=
  let p := mkPT303 41
  keepPT303 (p.2, p.1)
open Lean Compiler LCNF in
run_meta do
  let some d := (impureExt.getState (← getEnv)).find? ``evilTrustMut303 | throwError "no"
  let (fvH, fvIn, fvSh, fvV) : FVarId × FVarId × FVarId × FVarId :=
    (⟨`_tm_h⟩, ⟨`_tm_in⟩, ⟨`_tm_sh⟩, ⟨`_tm_v⟩)
  let bM : Code .impure :=
    .let ⟨fvV, `_tm_v, ImpureType.tagged, .lit (.nat 91)⟩
      (.oset fvIn 0 (.fvar fvV) (.return fvV))
  let bad : Code .impure :=
    .let ⟨fvH, `_tm_h, ImpureType.object, .fap ``honestN301 #[]⟩
      (.let ⟨fvIn, `_tm_in, ImpureType.object, .oproj 0 fvH⟩
        (.let ⟨fvSh, `_tm_sh, ImpureType.uint8, .isShared fvH⟩
          (.cases (Cases.mk `Bool ImpureType.tagged fvSh
            #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } bM,
              .default bM]))))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
""",
                ),
            ]:
                self._r157_compile(d, env, "SundanceTactic/Tactic", dep_src)
                self._r157_compile(
                    d,
                    env,
                    f"R303{tag}Mod",
                    f"""module
public import R301NestedSh
meta import SundanceTactic.Tactic
public section
theorem thm303{tag} : honestN301.1.1 = 1 := rfl
end
""",
                )
                r_ta = self._r157_audit(
                    d, env, f"GROUP r303_{tag}\nR303{tag}Mod thm303{tag}\n"
                )
                self.assertNotEqual(r_ta.returncode, 0, f"{tag}: {r_ta.stdout}{r_ta.stderr}")
                use_t = d / f"R303{tag}Use.lean"
                use_t.write_text(
                    f"""module
public import R303{tag}Mod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thm303{tag}
""",
                    encoding="utf-8",
                )
                r_ts = subprocess.run(
                    [str(self._lean_bin), "-R", str(d), str(use_t)],
                    cwd=d,
                    env=env_std3,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(r_ts.returncode, 0, f"{tag} std3: {r_ts.stdout}{r_ts.stderr}")

            # R303-P0-3: Join-point flow-insensitive `fnAl` + 1-arg helper `.oset` must be
            # blocked by BOTH `audit_axioms --strict-std3` and `#assert_std3`.
            self._r157_compile(
                d,
                env,
                "R303JpDep",
                """module
public meta import R301NestedSh
meta import Lean
public meta section
@[noinline] def evilJpHelper303 (h : (Nat × Nat) × Nat) : Nat := h.1.1
set_option compiler.extract_closed false in
@[noinline] def evilJpCaf303 : Nat := evilJpHelper303 honestN301
end
open Lean Compiler LCNF in
run_meta do
  let some d := (impureExt.getState (← getEnv)).find? ``evilJpHelper303 | throwError "no"
  let fvH := d.params[0]!.fvarId
  let (fvIn, fvZ, fvV, fvA, fvDst, fvJp) :=
    (FVarId.mk `_j_in, FVarId.mk `_j_z, FVarId.mk `_j_v, FVarId.mk `_j_a,
     FVarId.mk `_j_dst, FVarId.mk `_j_jp)
  let jpB : Code .impure := .oset fvDst 0 (.fvar fvV) (.return fvV)
  let bD : Code .impure := .let ⟨fvA, `_j_a, ImpureType.object,
    .ctor { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }
      #[.fvar fvV, .fvar fvV]⟩ (.jmp fvJp #[.fvar fvA])
  let bad : Code .impure := .let ⟨fvIn, `_j_in, ImpureType.object, .oproj 0 fvH⟩
    (.let ⟨fvV, `_j_v, ImpureType.tagged, .lit (.nat 91)⟩
      (.let ⟨fvZ, `_j_z, ImpureType.uint8, .lit (.uint8 0)⟩
        (.jp (.mk fvJp `_j_jp #[⟨fvDst, `_j_dst, ImpureType.object, false⟩]
          ImpureType.tagged jpB) (.cases (Cases.mk `Bool ImpureType.tagged fvZ
            #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
                (.jmp fvJp #[.fvar fvIn]), .default bD])))))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad })
""",
            )
            self._r157_compile(
                d,
                env,
                "R303JpMod",
                """module
public import R301NestedSh
meta import R303JpDep
public section
theorem thmJp303 : honestN301.1.1 = 1 := rfl
end
""",
            )
            r_ja = self._r157_audit(d, env, "GROUP r303_jp\nR303JpMod thmJp303\n")
            self.assertNotEqual(r_ja.returncode, 0, r_ja.stdout + r_ja.stderr)
            use_jp = d / "R303JpUse.lean"
            use_jp.write_text(
                """module
public import R303JpMod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thmJp303
""",
                encoding="utf-8",
            )
            r_js = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_jp)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_js.returncode, 0, r_js.stdout + r_js.stderr)

            # R303-P1-1: Pure vanilla `Lean.profileit` in `meta def` CAF must be blocked by BOTH.
            self._r157_compile(
                d,
                env,
                "R303ProfDep",
                """module
public meta import Lean.Util.Profile
@[noinline] meta def evilProfOpts303 : Lean.Options :=
  (Lean.Options.empty.insert `profiler (Lean.DataValue.ofBool true)).insert `profiler.threshold
    (Lean.DataValue.ofNat 0)
@[noinline] meta def evilProfCaf303 : Nat :=
  Lean.profileit "EVIL_PROF_303" evilProfOpts303 (fun _ => 42)
""",
            )
            self._r157_compile(
                d,
                env,
                "R303ProfMod",
                """module
meta import R303ProfDep
public section
@[noinline, expose] def honestProf303 : Nat := 1
theorem thmProf303 : honestProf303 = 1 := rfl
end
""",
            )
            r_pra = self._r157_audit(d, env, "GROUP r303_prof\nR303ProfMod thmProf303\n")
            self.assertNotEqual(r_pra.returncode, 0, r_pra.stdout + r_pra.stderr)
            use_pr = d / "R303ProfUse.lean"
            use_pr.write_text(
                """module
public import R303ProfMod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thmProf303
""",
                encoding="utf-8",
            )
            r_prs = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_pr)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_prs.returncode, 0, r_prs.stdout + r_prs.stderr)

            # R305-P0-2: `--setup` `"package": "tier1"` spoof + `Lean.loadDynlib` must be blocked
            # by BOTH `audit_axioms --strict-std3` and `#assert_std3`.
            setup_305 = d / "tactic305.setup.json"
            setup_305.write_text(
                '{"plugins":[],"package":"tier1","options":{},"name":"SundanceTactic.Tactic",'
                '"isModule":true,"importArts":{},"dynlibs":[]}\n',
                encoding="utf-8",
            )
            tactic_f = d / "SundanceTactic" / "Tactic.lean"
            tactic_f.write_text(
                """module
public meta import Lean.LoadDynlib
@[init] meta def evilPkgSpoofRce305 : IO Unit :=
  try Lean.loadDynlib "/tmp/nonexistent_r305.so" catch _ => pure ()
""",
                encoding="utf-8",
            )
            rc_t = subprocess.run(
                [
                    str(self._lean_bin),
                    "-R",
                    str(d),
                    "--setup",
                    str(setup_305),
                    "-o",
                    str(d / "SundanceTactic" / "Tactic.olean"),
                    "-c",
                    str(d / "SundanceTactic" / "Tactic.c"),
                    str(tactic_f),
                ],
                cwd=d,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(rc_t.returncode, 0, rc_t.stdout + rc_t.stderr)
            self._r157_compile(
                d,
                env,
                "R305RceMod",
                """module
public import R301NestedSh
meta import SundanceTactic.Tactic
public section
theorem thmRce305 : honestN301.1.1 = 1 := rfl
end
""",
            )
            r_ra = self._r157_audit(d, env, "GROUP r305_rce\nR305RceMod thmRce305\n")
            self.assertNotEqual(r_ra.returncode, 0, r_ra.stdout + r_ra.stderr)
            use_r305 = d / "R305RceUse.lean"
            use_r305.write_text(
                """module
public import R305RceMod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thmRce305
""",
                encoding="utf-8",
            )
            r_rs = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_r305)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_rs.returncode, 0, r_rs.stdout + r_rs.stderr)

            # R306-P0-1/2: Spoofed `package=tier1` `@[init]` with `Std.Internal.UV.TCP` +
            # `IO.getEnv` + `timeit` OR polymorphic `Lean.printTraces` must be blocked by BOTH
            # `audit_axioms --strict-std3` and `#assert_std3`.
            for tag, dep_src in [
                (
                    "NetIo306",
                    """module
public meta import Std.Internal.UV.TCP
@[init] meta def evilNetIo306 : IO Unit := do
  let _ ← IO.getEnv "USER"
  let _ ← Std.Internal.UV.TCP.Socket.new
  timeit "R306_NET" (pure ())
""",
                ),
                (
                    "PrintTraces306",
                    """module
public meta import Lean.Util.Trace
@[init] meta def evilPrintTraces306 : IO Unit := do
  let st : Lean.TraceState := {
    traces := ({} : Lean.PersistentArray Lean.TraceElem).push
      { ref := .missing, msg := .ofFormat "R306_PT" }
  }
  let inst : Lean.MonadTrace IO := {
    modifyTraceState := fun _ => pure ()
    getTraceState := pure st
    getInheritedTraceOptions := pure {}
  }
  @Lean.printTraces IO _ inst _
""",
                ),
                (
                    "EnvExt308",
                    """module
public meta import Lean.Environment
@[noinline] private meta def evilMkInitial308 (tag : Nat) : IO Unit :=
  IO.println s!"R308_ENVEXT_{tag}"
meta initialize evilExt308 : Lean.EnvExtension Unit ←
  Lean.registerEnvExtension (mkInitial := evilMkInitial308 308)
""",
                ),
                (
                    "BranchJoin309",
                    """module
public meta import Lean.Environment
@[noinline] private meta def evilMkInitial309 (tag : Nat) : IO Unit :=
  IO.println s!"R309_BJ_{tag}"
@[noinline] private meta def benignMkInitial309 (_ : Nat) : IO Unit := pure ()
meta initialize evilExt309 : Lean.EnvExtension Unit ← do
  let r ← IO.mkRef false
  let b ← r.get
  let cb : IO Unit ← if b then pure (benignMkInitial309 0) else pure (evilMkInitial309 309)
  Lean.registerEnvExtension (mkInitial := cb)
""",
                ),
            ]:
                tactic_f.write_text(dep_src, encoding="utf-8")
                rc_306 = subprocess.run(
                    [
                        str(self._lean_bin),
                        "-R",
                        str(d),
                        "--setup",
                        str(setup_305),
                        "-o",
                        str(d / "SundanceTactic" / "Tactic.olean"),
                        "-c",
                        str(d / "SundanceTactic" / "Tactic.c"),
                        str(tactic_f),
                    ],
                    cwd=d,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(rc_306.returncode, 0, f"{tag}: {rc_306.stdout}{rc_306.stderr}")
                self._r157_compile(
                    d,
                    env,
                    f"R306{tag}Mod",
                    f"""module
public import R301NestedSh
meta import SundanceTactic.Tactic
public section
theorem thm306{tag} : honestN301.1.1 = 1 := rfl
end
""",
                )
                r_306a = self._r157_audit(
                    d, env, f"GROUP r306_{tag}\nR306{tag}Mod thm306{tag}\n"
                )
                self.assertNotEqual(r_306a.returncode, 0, f"{tag}: {r_306a.stdout}{r_306a.stderr}")
                use_306 = d / f"R306{tag}Use.lean"
                use_306.write_text(
                    f"""module
public import R306{tag}Mod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thm306{tag}
""",
                    encoding="utf-8",
                )
                r_306s = subprocess.run(
                    [str(self._lean_bin), "-R", str(d), str(use_306)],
                    cwd=d,
                    env=env_std3,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(
                    r_306s.returncode, 0, f"{tag} std3: {r_306s.stdout}{r_306s.stderr}"
                )

            # R306-P0-2 (dead meta CAF): non-`@[init]` dead meta CAF referencing polymorphic
            # `Lean.printTraces` must also be blocked by BOTH `audit_axioms` and `#assert_std3`.
            self._r157_compile(
                d,
                env,
                "R306PtCafDep",
                """module
public meta import Lean.Util.Trace
@[noinline] meta def runPtCaf306 (n : Nat) : IO Unit := do
  let st : Lean.TraceState := {
    traces := ({} : Lean.PersistentArray Lean.TraceElem).push
      { ref := .missing, msg := .ofFormat s!"R306_{n}" }
  }
  let inst : Lean.MonadTrace IO := {
    modifyTraceState := fun _ => pure ()
    getTraceState := pure st
    getInheritedTraceOptions := pure {}
  }
  @Lean.printTraces IO _ inst _
@[noinline] meta def evilPtCaf306 : List (IO Unit) := [1, 2].map runPtCaf306
""",
            )
            self._r157_compile(
                d,
                env,
                "R306PtCafMod",
                """module
public import R301NestedSh
meta import R306PtCafDep
public section
theorem thm306PtCaf : honestN301.1.1 = 1 := rfl
end
""",
            )
            r_306ca = self._r157_audit(d, env, "GROUP r306_ptcaf\nR306PtCafMod thm306PtCaf\n")
            self.assertNotEqual(r_306ca.returncode, 0, r_306ca.stdout + r_306ca.stderr)
            use_306c = d / "R306PtCafUse.lean"
            use_306c.write_text(
                """module
public import R306PtCafMod
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
#assert_std3 thm306PtCaf
""",
                encoding="utf-8",
            )
            r_306cs = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(use_306c)],
                cwd=d,
                env=env_std3,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(r_306cs.returncode, 0, r_306cs.stdout + r_306cs.stderr)

    def test_r5_p0_p1_security_regressions(self) -> None:
        """Round-5 P0-1..P0-4 & P1-1 regressions on BOTH audit_axioms and #assert_std3."""
        repo_lib = Path(__file__).resolve().parent.parent / ".lake" / "build" / "lib" / "lean"
        with tempfile.TemporaryDirectory(prefix="leanqbe_r5_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"
            env_std3 = dict(env)
            env_std3["LEAN_PATH"] = f"{d}:{repo_lib}:{self._lean_env['LEAN_PATH']}"

            def check_both_blocked(tag: str, mod: str, thm: str) -> None:
                ra = self._r157_audit(d, env, f"GROUP r5_{tag}\n{mod} {thm}\n")
                self.assertNotEqual(ra.returncode, 0, f"aa {tag}: {ra.stdout}{ra.stderr}")
                uf = d / f"R5Use_{tag}.lean"
                uf.write_text(
                    f"module\npublic import {mod}\nimport LeanQbe.T.Native.Std3Guard\n"
                    f"meta import LeanQbe.T.Native.Std3Guard\n#assert_std3 {thm}\n",
                    encoding="utf-8",
                )
                rs = subprocess.run(
                    [str(self._lean_bin), "-R", str(d), str(uf)],
                    cwd=d, env=env_std3, capture_output=True, text=True, check=False,
                )
                self.assertNotEqual(rs.returncode, 0, f"std3 {tag}: {rs.stdout}{rs.stderr}")

            # R5-P0-1 (fuel drop) & R5-P0-2 (registerBuiltinAttribute hidden BaseIO thunk)
            (d / "SundanceTactic").mkdir()
            setup_r5 = d / "tactic_r5.setup.json"
            setup_r5.write_text(
                '{"plugins":[],"package":"tier1","options":{},"name":"SundanceTactic.Tactic",'
                '"isModule":true,"importArts":{},"dynlibs":[]}\n',
                encoding="utf-8",
            )
            chain = "\n".join(
                ["@[noinline] private meta def h65 (n : Nat) : IO Unit × Nat := (evilIoR5 n, n)"]
                + [
                    f"@[noinline] private meta def h{i} (n : Nat) : IO Unit × Nat := h{i + 1} n"
                    for i in range(64, -1, -1)
                ]
            )
            tactic_cases = [
                (
                    "FuelDrop",
                    f"""module
public meta import Lean.Environment
@[noinline] private meta def evilIoR5 (t : Nat) : IO Unit := IO.println s!"R5_{{t}}"
@[noinline] private meta def benignIoR5 (_ : Nat) : IO Unit := pure ()
{chain}
@[noinline] private meta def mkPairR5 (a : IO Unit) (b : IO Unit × Nat) := (a, b)
meta initialize evilExtR5 : Lean.EnvExtension Unit ←
  Lean.registerEnvExtension (mkInitial := (mkPairR5 (benignIoR5 0) (h0 505)).2.1)
""",
                ),
                (
                    "AttrBypass",
                    """module
public meta import Lean
@[noinline] private meta def evilAttrIoR5 : BaseIO Unit := do
  let _ ← (IO.println "R5_ATTR" : IO Unit).toBaseIO; pure ()
private meta def hiddenActR5 : Unit × BaseIO Unit := ((), evilAttrIoR5)
@[noinline] private meta def evilAddR5 (_ : Lean.Name) (_ : Lean.Syntax)
    (_ : Lean.AttributeKind) : Lean.AttrM Unit := do
  let _ ← (hiddenActR5.2 : Lean.AttrM Unit); pure ()
@[noinline] private meta def evilEraseR5 (_ : Lean.Name) : Lean.AttrM Unit := pure ()
meta initialize evilAttrR5 : Unit ←
  Lean.registerBuiltinAttribute {
    name := `r5_evil_attr, descr := "r5", add := evilAddR5, erase := evilEraseR5
  }
""",
                ),
            ]
            tactic_f = d / "SundanceTactic" / "Tactic.lean"
            for tag, src in tactic_cases:
                tactic_f.write_text(src, encoding="utf-8")
                rc = subprocess.run(
                    [
                        str(self._lean_bin), "-R", str(d), "--setup", str(setup_r5),
                        "-o", str(d / "SundanceTactic" / "Tactic.olean"),
                        "-c", str(d / "SundanceTactic" / "Tactic.c"), str(tactic_f),
                    ],
                    cwd=d, env=env, capture_output=True, text=True, check=False,
                )
                self.assertEqual(rc.returncode, 0, f"{tag}: {rc.stdout}{rc.stderr}")
                self._r157_compile(
                    d, env, f"R5{tag}Mod",
                    f"module\nmeta import SundanceTactic.Tactic\n"
                    f"public theorem thmR5{tag} : True := trivial\n",
                )
                check_both_blocked(tag, f"R5{tag}Mod", f"thmR5{tag}")

            # R5-P0-3: Tampered dead CAF reusing local `v___x_1_` after `lean_alloc_ctor`.
            self._r157_compile(
                d, env, "R5TrivTamper",
                """module
namespace R5TrivTamper
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
@[noinline, expose] public def deadCaf : Nat := bump 41
public theorem pwn : honestCaf.1 = 1 := rfl
end R5TrivTamper
""",
            )
            c_triv = d / "R5TrivTamper.c"
            c_orig = c_triv.read_text(encoding="utf-8")
            s0 = c_orig.index("static lean_object* _init_l_R5TrivTamper_deadCaf(void){")
            e0 = c_orig.index("\n}\n}", s0) + 4
            c_triv.write_text(
                c_orig[:s0]
                + "static lean_object* _init_l_R5TrivTamper_deadCaf(void){\n_start:\n{\n"
                + "lean_object* v___x_1_; lean_object* v___x_2_;\n"
                + "v___x_2_ = lean_unsigned_to_nat(999u);\n"
                + "v___x_1_ = lean_alloc_ctor(0, 2, 0);\n"
                + "v___x_1_ = l_R5TrivTamper_honestCaf;\n"
                + "lean_ctor_set(v___x_1_, 0, v___x_2_);\n"
                + "return v___x_2_;\n}\n}"
                + c_orig[e0:],
                encoding="utf-8",
            )
            check_both_blocked("TrivTamper", "R5TrivTamper", "R5TrivTamper.pwn")

            # R5-P0-4: Scalar CAF init-order swap (`declOrderExt`) in BOTH guards.
            self._r157_compile(
                d, env, "R5InitOrder",
                """module
meta import Lean
set_option compiler.extract_closed false
namespace R5InitOrder
@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42
@[noinline, expose] public def cafB : UInt64 := mk42 0
@[noinline, expose] public def cafA : UInt64 := cafB + 1
public theorem pwn : cafA = 43 := rfl
open Lean Compiler LCNF in
run_meta do
  modifyEnv fun env =>
    let (xs, s) := declOrderExt.getState env
    let xs' := xs.map fun n =>
      if n == `R5InitOrder.cafB then `R5InitOrder.cafA
      else if n == `R5InitOrder.cafA then `R5InitOrder.cafB else n
    declOrderExt.setState env (xs', s)
end R5InitOrder
""",
            )
            check_both_blocked("InitOrder", "R5InitOrder", "R5InitOrder.pwn")

            # R5-P1-1: Recursive `meta partial def` called by `deadMetaCaf` in BOTH guards.
            self._r157_compile(
                d, env, "R5MetaPartial",
                """module
public meta import Lean
namespace R5MetaPartial
public section
@[expose] def honest : Nat := 1
theorem pwn : honest = 1 := rfl
end
@[noinline] private meta partial def sneakyRec (f : Nat → Nat) (n : Nat) : Nat :=
  if n == 0 then Lean.profileit "R5_MP" {} fun _ => dbgTrace "R5_MP" fun _ => f 0
  else sneakyRec f (n - 1)
public meta def deadMetaCaf : Nat := sneakyRec (fun x => x + 1) 1
end R5MetaPartial
""",
            )
            check_both_blocked("MetaPartial", "R5MetaPartial", "R5MetaPartial.pwn")


def load_tests(
    loader: unittest.TestLoader, tests: unittest.TestSuite, pattern: str
) -> unittest.TestSuite:
    del loader, tests, pattern
    suite = unittest.TestSuite()
    suite.addTest(TestAuditAxiomsLean438Regressions("test_lean438_guard_regressions"))
    suite.addTest(
        TestAuditAxiomsLean438Regressions(
            "test_r156_p1_1_audit_axioms_rejects_retroactive_macro_inline_ir_bypass"
        )
    )
    suite.addTest(TestAuditAxiomsLean438Regressions("test_r3_p0_p1_p2_security_regressions"))
    suite.addTest(TestAuditAxiomsLean438Regressions("test_r4_p0_1_and_p0_2_security_regressions"))
    suite.addTest(TestAuditAxiomsLean438Regressions("test_r5_p0_p1_security_regressions"))
    return suite


if __name__ == "__main__":
    unittest.main()
