/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified System-T-to-`VEnv` Compiler (`Spec/FaithfulLqb0Compiler`)

Pure-`Spec` (`0` ISA imports, `0` `import Lean`, `<= std3`, `0` `sorry`) verified compiler from
intrinsically-typed Gödel System T (`STy`, `STerm`, `SDefEnv`) over `Nat`, `Bool`, `Prod`, and
`List` into `VDecl.defn` chains in declarative CIC `VEnv` (extending `envLqb0Base`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Compiler

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs

public section

/-! ## 2. Verified System-T-to-`VEnv` Compiler (`STy`, `STerm`, `ValRel`, `SDefEnv`) -/

/-- Simple types of our verified System-T calculus over `Nat`, `Bool`, `Prod`, and `List`. -/
inductive STy where
  | nat
  | bool
  | prod (a b : STy)
  | list (a : STy)
  | arrow (a b : STy)
  deriving DecidableEq, Repr

/-- Meta-level Lean 4 denotation of `STy`. -/
@[reducible, expose] def STy.denote : STy → Type
  | .nat => Nat
  | .bool => Bool
  | .prod a b => a.denote × b.denote
  | .list a => List a.denote
  | .arrow a b => a.denote → b.denote

/-- Compilation of `STy` to a closed `Type 0` (`Sort 1`) `VExpr`. -/
@[expose] def STy.toVExpr : STy → VExpr
  | .nat => .const vNameNat []
  | .bool => .const vNameBool []
  | .prod a b => VExpr.apps (.const vNameProd [.zero, .zero]) [a.toVExpr, b.toVExpr]
  | .list a => .app (.const vNameList []) a.toVExpr
  | .arrow a b => .forallE a.toVExpr b.toVExpr

theorem STy.toVExpr_wf : ∀ τ : STy, τ.toVExpr.WF 0 0
  | .nat => ⟨(fun _ h => by cases h), trivial⟩
  | .bool => ⟨(fun _ h => by cases h), trivial⟩
  | .prod a b =>
    let ha := a.toVExpr_wf; let hb := b.toVExpr_wf
    ⟨⟨⟨(fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial), ha.1⟩, hb.1⟩, ⟨⟨trivial, ha.2⟩, hb.2⟩⟩
  | .list a =>
    let ha := a.toVExpr_wf
    ⟨⟨(fun _ h => by cases h), ha.1⟩, ⟨trivial, ha.2⟩⟩
  | .arrow a b =>
    let ha := a.toVExpr_wf; let hb := b.toVExpr_wf
    ⟨⟨ha.1, hb.1⟩, ⟨ha.2, VExpr.closedN_mono (Nat.zero_le 1) hb.2⟩⟩

theorem STy.toVExpr_hasConst {bud : VBudget} {env : VEnv} (hS : VEnvHasSystemT bud env) :
    ∀ τ : STy, τ.toVExpr.hasConst (fun n => (env.constants n).isNone) = false
  | .nat => by simp [STy.toVExpr, VExpr.hasConst, hS.nat_const]
  | .bool => by simp [STy.toVExpr, VExpr.hasConst, hS.hasBool.bool_const]
  | .prod a b => by
    simp [STy.toVExpr, VExpr.apps, VExpr.hasConst, hS.prod_const,
      a.toVExpr_hasConst hS, b.toVExpr_hasConst hS]
  | .list a => by simp [STy.toVExpr, VExpr.hasConst, hS.list_const, a.toVExpr_hasConst hS]
  | .arrow a b => by
    simp [STy.toVExpr, VExpr.hasConst, a.toVExpr_hasConst hS, b.toVExpr_hasConst hS]

theorem STy.toVExpr_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) :
    ∀ τ : STy, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ τ.toVExpr (.sort (.succ .zero))
  | .nat => hNatTyB hS
  | .bool => hBoolTyB hS
  | .prod a b => hProdTyB hS (a.toVExpr_hasTypeB hS) (b.toVExpr_hasTypeB hS)
  | .list a => hListTyB hS (a.toVExpr_hasTypeB hS)
  | .arrow a b => hArrowTyB hS.closed b.toVExpr_wf.2 (a.toVExpr_hasTypeB hS) (b.toVExpr_hasTypeB hS)

/-- Named typed constant in a System-T definition signature `sig`. -/
structure SConst where
  name : VName
  ty   : STy
  deriving DecidableEq, Repr

/-- Typed reference into a System-T signature `sig`. -/
inductive SRef : List SConst → STy → Type where
  | zero {nm : VName} {τ : STy} {sig : List SConst} : SRef (⟨nm, τ⟩ :: sig) τ
  | succ {c : SConst} {τ : STy} {sig : List SConst} : SRef sig τ → SRef (c :: sig) τ

/-- Typed de Bruijn variable into a local System-T context `Γ`. -/
inductive SVar : List STy → STy → Type where
  | zero {τ : STy} {Γ : List STy} : SVar (τ :: Γ) τ
  | succ {a τ : STy} {Γ : List STy} : SVar Γ τ → SVar (a :: Γ) τ

@[expose] def SRef.name : ∀ {sig : List SConst} {τ : STy}, SRef sig τ → VName
  | ⟨nm, _⟩ :: _, _, .zero => nm
  | _ :: _, _, .succ r => r.name

@[expose] def SVar.idx : ∀ {Γ : List STy} {τ : STy}, SVar Γ τ → Nat
  | _ :: _, _, .zero => 0
  | _ :: _, _, .succ v => v.idx + 1

@[reducible, expose] def SVarEnv : List STy → Type
  | [] => Unit
  | a :: Γ => a.denote × SVarEnv Γ

@[expose] def SVar.get : ∀ {Γ : List STy} {τ : STy}, SVar Γ τ → SVarEnv Γ → τ.denote
  | _ :: _, _, .zero, (x, _) => x
  | _ :: _, _, .succ v, (_, ρ) => SVar.get v ρ

@[reducible, expose] def SConstSem : List SConst → Type
  | [] => Unit
  | c :: sig => c.ty.denote × SConstSem sig

@[expose] def SRef.get : ∀ {sig : List SConst} {τ : STy}, SRef sig τ → SConstSem sig → τ.denote
  | _ :: _, _, .zero, (x, _) => x
  | _ :: _, _, .succ r, (_, sem) => SRef.get r sem

/-- Intrinsically-typed Gödel System-T terms over `Nat`, `Bool`, `Prod`, `List`, and named
previously-defined constants in `sig`. -/
inductive STerm (sig : List SConst) : List STy → STy → Type where
  | var {Γ : List STy} {τ : STy} (v : SVar Γ τ) : STerm sig Γ τ
  | const {Γ : List STy} {τ : STy} (r : SRef sig τ) : STerm sig Γ τ
  | lam {Γ : List STy} {a b : STy} (body : STerm sig (a :: Γ) b) : STerm sig Γ (.arrow a b)
  | app {Γ : List STy} {a b : STy} (f : STerm sig Γ (.arrow a b)) (x : STerm sig Γ a) :
      STerm sig Γ b
  | zero {Γ : List STy} : STerm sig Γ .nat
  | succ {Γ : List STy} (n : STerm sig Γ .nat) : STerm sig Γ .nat
  | natRec {Γ : List STy} {τ : STy}
      (z : STerm sig Γ τ) (s : STerm sig Γ (.arrow .nat (.arrow τ τ))) (n : STerm sig Γ .nat) :
      STerm sig Γ τ
  | bfalse {Γ : List STy} : STerm sig Γ .bool
  | btrue {Γ : List STy} : STerm sig Γ .bool
  | ite {Γ : List STy} {τ : STy}
      (c : STerm sig Γ .bool) (eT eF : STerm sig Γ τ) : STerm sig Γ τ
  | mkPair {Γ : List STy} {a b : STy} (x : STerm sig Γ a) (y : STerm sig Γ b) :
      STerm sig Γ (.prod a b)
  | fst {Γ : List STy} {a b : STy} (p : STerm sig Γ (.prod a b)) : STerm sig Γ a
  | snd {Γ : List STy} {a b : STy} (p : STerm sig Γ (.prod a b)) : STerm sig Γ b
  | nil {Γ : List STy} {a : STy} : STerm sig Γ (.list a)
  | cons {Γ : List STy} {a : STy} (hd : STerm sig Γ a) (tl : STerm sig Γ (.list a)) :
      STerm sig Γ (.list a)
  | listRec {Γ : List STy} {a τ : STy}
      (hNil : STerm sig Γ τ) (hCons : STerm sig Γ (.arrow a (.arrow (.list a) (.arrow τ τ))))
      (xs : STerm sig Γ (.list a)) : STerm sig Γ τ

/-- Computable recursor on `Nat` for `STerm.eval`. -/
@[expose] def sNatRec {α : Type} (z : α) (s : Nat → α → α) : Nat → α
  | 0 => z
  | k + 1 => s k (sNatRec z s k)

/-- Computable recursor on `List` for `STerm.eval`. -/
@[expose] def sListRec {α β : Type} (hNil : β) (hCons : α → List α → β → β) : List α → β
  | [] => hNil
  | hd :: tl => hCons hd tl (sListRec hNil hCons tl)

/-- Meta-level Lean 4 evaluator of `STerm`. -/
@[expose] def STerm.eval {sig : List SConst} :
    ∀ {Γ : List STy} {τ : STy}, STerm sig Γ τ → SConstSem sig → SVarEnv Γ → τ.denote
  | _, _, .var v, _, ρ => v.get ρ
  | _, _, .const r, sem, _ => r.get sem
  | _, _, .lam body, sem, ρ => fun x => body.eval sem (x, ρ)
  | _, _, .app f x, sem, ρ => (f.eval sem ρ) (x.eval sem ρ)
  | _, _, .zero, _, _ => (0 : Nat)
  | _, _, .succ n, sem, ρ => Nat.succ (n.eval sem ρ)
  | _, _, .natRec z s n, sem, ρ => sNatRec (z.eval sem ρ) (s.eval sem ρ) (n.eval sem ρ)
  | _, _, .bfalse, _, _ => false
  | _, _, .btrue, _, _ => true
  | _, _, .ite c eT eF, sem, ρ =>
    match c.eval sem ρ with | true => eT.eval sem ρ | false => eF.eval sem ρ
  | _, _, .mkPair x y, sem, ρ => (x.eval sem ρ, y.eval sem ρ)
  | _, _, .fst p, sem, ρ => (p.eval sem ρ).1
  | _, _, .snd p, sem, ρ => (p.eval sem ρ).2
  | _, _, .nil, _, _ => []
  | _, _, .cons hd tl, sem, ρ => hd.eval sem ρ :: tl.eval sem ρ
  | _, _, .listRec hNil hCons xs, sem, ρ =>
    sListRec (hNil.eval sem ρ) (hCons.eval sem ρ) (xs.eval sem ρ)

/-- Compilation of `STerm` to a pure 6-constructor `VExpr`. -/
@[expose] def STerm.toVExpr {sig : List SConst} :
    ∀ {Γ : List STy} {τ : STy}, STerm sig Γ τ → VExpr
  | _, _, .var v => .bvar v.idx
  | _, _, .const r => .const r.name []
  | _, _, .lam (a := a) body => .lam a.toVExpr body.toVExpr
  | _, _, .app f x => .app f.toVExpr x.toVExpr
  | _, _, .zero => vNatZero
  | _, _, .succ n => .app vNatSucc n.toVExpr
  | _, _, .natRec (τ := τ) z s n => vNatRec τ.toVExpr z.toVExpr s.toVExpr n.toVExpr
  | _, _, .bfalse => .const vNameBoolFalse []
  | _, _, .btrue => .const vNameBoolTrue []
  | _, _, .ite (τ := τ) c eT eF => vBoolIte τ.toVExpr eF.toVExpr eT.toVExpr c.toVExpr
  | _, _, .mkPair (a := a) (b := b) x y =>
    VExpr.apps (.const vNameProdMk [.zero, .zero]) [a.toVExpr, b.toVExpr, x.toVExpr, y.toVExpr]
  | _, _, .fst (a := a) (b := b) p => vProdFst a.toVExpr b.toVExpr p.toVExpr
  | _, _, .snd (a := a) (b := b) p => vProdSnd a.toVExpr b.toVExpr p.toVExpr
  | _, _, .nil (a := a) => .app (.const vNameListNil []) a.toVExpr
  | _, _, .cons (a := a) hd tl =>
    VExpr.apps (.const vNameListCons []) [a.toVExpr, hd.toVExpr, tl.toVExpr]
  | _, _, .listRec (a := a) (τ := τ) hNil hCons xs =>
    vListRec a.toVExpr τ.toVExpr hNil.toVExpr hCons.toVExpr xs.toVExpr

private theorem SVar.idx_lt : ∀ {Γ : List STy} {τ : STy} (v : SVar Γ τ), v.idx < Γ.length
  | _ :: _, _, .zero => Nat.zero_lt_succ _
  | _ :: _, _, .succ v => Nat.succ_lt_succ v.idx_lt

theorem STerm.toVExpr_wf {sig : List SConst} :
    ∀ {Γ : List STy} {τ : STy} (t : STerm sig Γ τ), t.toVExpr.WF 0 Γ.length
  | _, _, .var v => ⟨trivial, v.idx_lt⟩
  | _, _, .const _ => ⟨(fun _ h => by cases h), trivial⟩
  | _, _, .lam (a := a) body =>
    let ha := a.toVExpr_wf; let hb := body.toVExpr_wf
    ⟨⟨ha.1, hb.1⟩, ⟨VExpr.closedN_mono (Nat.zero_le _) ha.2, hb.2⟩⟩
  | _, _, .app f x =>
    let hf := f.toVExpr_wf; let hx := x.toVExpr_wf; ⟨⟨hf.1, hx.1⟩, ⟨hf.2, hx.2⟩⟩
  | _, _, .zero => ⟨(fun _ h => by cases h), trivial⟩
  | _, _, .succ n => let hn := n.toVExpr_wf; ⟨⟨(fun _ h => by cases h), hn.1⟩, ⟨trivial, hn.2⟩⟩
  | _, _, .natRec (τ := τ) z s n =>
    let hτ := τ.toVExpr_wf; let hz := z.toVExpr_wf; let hs := s.toVExpr_wf; let hn := n.toVExpr_wf
    ⟨⟨⟨⟨⟨(fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial),
        ⟨(fun _ h => by cases h), hτ.1⟩⟩, hz.1⟩, hs.1⟩, hn.1⟩,
     ⟨⟨⟨⟨trivial, ⟨trivial, VExpr.closedN_mono (Nat.zero_le _) hτ.2⟩⟩, hz.2⟩, hs.2⟩, hn.2⟩⟩
  | _, _, .bfalse => ⟨(fun _ h => by cases h), trivial⟩
  | _, _, .btrue => ⟨(fun _ h => by cases h), trivial⟩
  | _, _, .ite (τ := τ) c eT eF =>
    let hτ := τ.toVExpr_wf; let hc := c.toVExpr_wf; let hT := eT.toVExpr_wf; let hF := eF.toVExpr_wf
    ⟨⟨⟨⟨⟨(fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial),
        ⟨(fun _ h => by cases h), hτ.1⟩⟩, hF.1⟩, hT.1⟩, hc.1⟩,
     ⟨⟨⟨⟨trivial, ⟨trivial, VExpr.closedN_mono (Nat.zero_le _) hτ.2⟩⟩, hF.2⟩, hT.2⟩, hc.2⟩⟩
  | _, _, .mkPair (a := a) (b := b) x y =>
    let ha := a.toVExpr_wf; let hb := b.toVExpr_wf; let hx := x.toVExpr_wf; let hy := y.toVExpr_wf
    ⟨⟨⟨⟨⟨(fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> trivial), ha.1⟩, hb.1⟩, hx.1⟩, hy.1⟩,
     ⟨⟨⟨⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩,
        VExpr.closedN_mono (Nat.zero_le _) hb.2⟩, hx.2⟩, hy.2⟩⟩
  | _, _, .fst (a := a) (b := b) p =>
    let ha := a.toVExpr_wf; let hb := b.toVExpr_wf; let hp := p.toVExpr_wf
    let hab := (STy.prod a b).toVExpr_wf
    ⟨⟨⟨⟨⟨⟨(fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial), ha.1⟩, hb.1⟩,
          ⟨hab.1, ha.1⟩⟩, ⟨ha.1, ⟨hb.1, trivial⟩⟩⟩, hp.1⟩,
     ⟨⟨⟨⟨⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩,
          VExpr.closedN_mono (Nat.zero_le _) hb.2⟩,
        ⟨VExpr.closedN_mono (Nat.zero_le _) hab.2, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩⟩,
       ⟨VExpr.closedN_mono (Nat.zero_le _) ha.2,
        ⟨VExpr.closedN_mono (Nat.zero_le _) hb.2, show 1 < _ by omega⟩⟩⟩, hp.2⟩⟩
  | _, _, .snd (a := a) (b := b) p =>
    let ha := a.toVExpr_wf; let hb := b.toVExpr_wf; let hp := p.toVExpr_wf
    let hab := (STy.prod a b).toVExpr_wf
    ⟨⟨⟨⟨⟨⟨(fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial), ha.1⟩, hb.1⟩,
          ⟨hab.1, hb.1⟩⟩, ⟨ha.1, ⟨hb.1, trivial⟩⟩⟩, hp.1⟩,
     ⟨⟨⟨⟨⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩,
          VExpr.closedN_mono (Nat.zero_le _) hb.2⟩,
        ⟨VExpr.closedN_mono (Nat.zero_le _) hab.2, VExpr.closedN_mono (Nat.zero_le _) hb.2⟩⟩,
       ⟨VExpr.closedN_mono (Nat.zero_le _) ha.2,
        ⟨VExpr.closedN_mono (Nat.zero_le _) hb.2, show 0 < _ by omega⟩⟩⟩, hp.2⟩⟩
  | _, _, .nil (a := a) =>
    let ha := a.toVExpr_wf
    ⟨⟨(fun _ h => by cases h), ha.1⟩, ⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩⟩
  | _, _, .cons (a := a) hd tl =>
    let ha := a.toVExpr_wf; let hh := hd.toVExpr_wf; let ht := tl.toVExpr_wf
    ⟨⟨⟨⟨(fun _ h => by cases h), ha.1⟩, hh.1⟩, ht.1⟩,
     ⟨⟨⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩, hh.2⟩, ht.2⟩⟩
  | _, _, .listRec (a := a) (τ := τ) hNil hCons xs =>
    let ha := a.toVExpr_wf; let hτ := τ.toVExpr_wf; let hN := hNil.toVExpr_wf
    let hC := hCons.toVExpr_wf; let hx := xs.toVExpr_wf
    ⟨⟨⟨⟨⟨⟨(fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial), ha.1⟩,
        ⟨⟨(fun _ h => by cases h), ha.1⟩, hτ.1⟩⟩, hN.1⟩, hC.1⟩, hx.1⟩,
     ⟨⟨⟨⟨⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩,
        ⟨⟨trivial, VExpr.closedN_mono (Nat.zero_le _) ha.2⟩,
         VExpr.closedN_mono (Nat.zero_le _) hτ.2⟩⟩, hN.2⟩, hC.2⟩, hx.2⟩⟩

/-- Constant-environment typing witness for a System-T signature `sig`. -/
@[expose] def SConstTyped (bud : VBudget) (env : VEnv) (sig : List SConst) : Prop :=
  ∀ {τ : STy} (r : SRef sig τ),
    env.constants r.name = some ⟨0, τ.toVExpr⟩ ∧ bud.okConst r.name []

theorem STerm.toVExpr_hasConst {bud : VBudget} {env : VEnv} {sig : List SConst}
    (hS : VEnvHasSystemT bud env) (hSig : SConstTyped bud env sig) :
    ∀ {Γ : List STy} {τ : STy} (t : STerm sig Γ τ),
      t.toVExpr.hasConst (fun n => (env.constants n).isNone) = false
  | _, _, .var _ => rfl
  | _, _, .const r => by simp [STerm.toVExpr, VExpr.hasConst, (hSig r).1]
  | _, _, .lam (a := a) body => by
    simp [STerm.toVExpr, VExpr.hasConst, a.toVExpr_hasConst hS, body.toVExpr_hasConst hS hSig]
  | _, _, .app f x => by
    simp [STerm.toVExpr, VExpr.hasConst, f.toVExpr_hasConst hS hSig, x.toVExpr_hasConst hS hSig]
  | _, _, .zero => by simp [STerm.toVExpr, vNatZero, VExpr.hasConst, hS.zero_const]
  | _, _, .succ n => by
    simp [STerm.toVExpr, vNatSucc, VExpr.hasConst, hS.succ_const, n.toVExpr_hasConst hS hSig]
  | _, _, .natRec (τ := τ) z s n => by
    simp [STerm.toVExpr, vNatRec, VExpr.apps, VExpr.hasConst, hS.natRec_const, hS.nat_const,
      τ.toVExpr_hasConst hS, z.toVExpr_hasConst hS hSig, s.toVExpr_hasConst hS hSig,
      n.toVExpr_hasConst hS hSig]
  | _, _, .bfalse => by simp [STerm.toVExpr, VExpr.hasConst, hS.hasBool.false_const]
  | _, _, .btrue => by simp [STerm.toVExpr, VExpr.hasConst, hS.hasBool.true_const]
  | _, _, .ite (τ := τ) c eT eF => by
    simp [STerm.toVExpr, vBoolIte, VExpr.apps, VExpr.hasConst, hS.hasBool.rec_const,
      hS.hasBool.bool_const, τ.toVExpr_hasConst hS, c.toVExpr_hasConst hS hSig,
      eT.toVExpr_hasConst hS hSig, eF.toVExpr_hasConst hS hSig]
  | _, _, .mkPair (a := a) (b := b) x y => by
    simp [STerm.toVExpr, VExpr.apps, VExpr.hasConst, hS.prodMk_const, a.toVExpr_hasConst hS,
      b.toVExpr_hasConst hS, x.toVExpr_hasConst hS hSig, y.toVExpr_hasConst hS hSig]
  | _, _, .fst (a := a) (b := b) p => by
    simp [STerm.toVExpr, vProdFst, vProdRec, VExpr.apps, VExpr.hasConst, hS.prodRec_const,
      hS.prod_const, a.toVExpr_hasConst hS, b.toVExpr_hasConst hS, p.toVExpr_hasConst hS hSig]
  | _, _, .snd (a := a) (b := b) p => by
    simp [STerm.toVExpr, vProdSnd, vProdRec, VExpr.apps, VExpr.hasConst, hS.prodRec_const,
      hS.prod_const, a.toVExpr_hasConst hS, b.toVExpr_hasConst hS, p.toVExpr_hasConst hS hSig]
  | _, _, .nil (a := a) => by
    simp [STerm.toVExpr, VExpr.hasConst, hS.nil_const, a.toVExpr_hasConst hS]
  | _, _, .cons (a := a) hd tl => by
    simp [STerm.toVExpr, VExpr.apps, VExpr.hasConst, hS.cons_const, a.toVExpr_hasConst hS,
      hd.toVExpr_hasConst hS hSig, tl.toVExpr_hasConst hS hSig]
  | _, _, .listRec (a := a) (τ := τ) hNil hCons xs => by
    simp [STerm.toVExpr, vListRec, VExpr.apps, VExpr.hasConst, hS.listRec_const, hS.list_const,
      a.toVExpr_hasConst hS, τ.toVExpr_hasConst hS, hNil.toVExpr_hasConst hS hSig,
      hCons.toVExpr_hasConst hS hSig, xs.toVExpr_hasConst hS hSig]

private theorem sVar_lookup : ∀ {Γ : List STy} {τ : STy} (v : SVar Γ τ),
    VLookup (Γ.map STy.toVExpr) v.idx τ.toVExpr
  | a :: Γ, _, .zero => by
    simpa [List.map_cons, SVar.idx, liftN_closed0 a.toVExpr_wf.2] using
      VLookup.zero (Γ := Γ.map STy.toVExpr) (A := a.toVExpr)
  | _ :: _, τ, .succ v => by
    simpa [List.map_cons, SVar.idx, liftN_closed0 τ.toVExpr_wf.2] using VLookup.succ (sVar_lookup v)

/-- **Fundamental Typing Theorem for System T (`STerm.hasTypeB`)**: every intrinsically-typed
`STerm sig Γ τ` compiles to a bounded (`Sort 0 .. Sort 8`) well-typed `VExpr`! -/
theorem STerm.hasTypeB {bud : VBudget} {env : VEnv} {sig : List SConst}
    (hS : VEnvHasSystemT bud env) (hSig : SConstTyped bud env sig) :
    ∀ {Γ : List STy} {τ : STy} (t : STerm sig Γ τ),
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (Γ.map STy.toVExpr) t.toVExpr τ.toVExpr
  | _, _, .var v => .bvar (sVar_lookup v)
  | Γ, τ, .const r => by
    have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
      (v := fun _ => 0) (Γ := Γ.map STy.toVExpr) (hSig r).1 rfl rfl
      (fun _ h => by cases h) (fun _ h => by cases h) .nil (hSig r).2
    have h1 : τ.toVExpr.instL [] = τ.toVExpr := VExpr.instL_id (U := 0) τ.toVExpr_wf.1
    rwa [h1] at h0
  | _, _, .lam (a := a) body =>
    .lamDF (by decide) (a.toVExpr_hasTypeB hS) (body.hasTypeB hS hSig)
  | _, _, .app (b := b) f x => by
    have h := IsDefEqB.appDF (f.hasTypeB hS hSig) (x.hasTypeB hS hSig)
    rwa [inst_closed0 b.toVExpr_wf.2] at h
  | _, _, .zero => hNatZeroB hS
  | _, _, .succ n => .appDF (hNatSuccB hS) (n.hasTypeB hS hSig)
  | _, _, .natRec (τ := τ) z s n =>
    vNatRec_hasTypeB hS τ.toVExpr_wf.2 (τ.toVExpr_hasTypeB hS)
      (z.hasTypeB hS hSig) (s.hasTypeB hS hSig) (n.hasTypeB hS hSig)
  | _, _, .bfalse => hBoolFalseB hS
  | _, _, .btrue => hBoolTrueB hS
  | _, _, .ite (τ := τ) c eT eF =>
    vBoolIte_hasTypeB hS τ.toVExpr_wf.2 (τ.toVExpr_hasTypeB hS)
      (eF.hasTypeB hS hSig) (eT.hasTypeB hS hSig) (c.hasTypeB hS hSig)
  | _, _, .mkPair (a := a) (b := b) x y =>
    hProdMkB hS a.toVExpr_wf.2 b.toVExpr_wf.2 (a.toVExpr_hasTypeB hS) (b.toVExpr_hasTypeB hS)
      (x.hasTypeB hS hSig) (y.hasTypeB hS hSig)
  | _, _, .fst (a := a) (b := b) p =>
    vProdFst_hasTypeB hS a.toVExpr_wf.2 b.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
      (b.toVExpr_hasTypeB hS) (p.hasTypeB hS hSig)
  | _, _, .snd (a := a) (b := b) p =>
    vProdSnd_hasTypeB hS a.toVExpr_wf.2 b.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
      (b.toVExpr_hasTypeB hS) (p.hasTypeB hS hSig)
  | _, _, .nil (a := a) => hListNilB hS (a.toVExpr_hasTypeB hS)
  | _, _, .cons (a := a) hd tl =>
    hListConsB hS a.toVExpr_wf.2 (a.toVExpr_hasTypeB hS) (hd.hasTypeB hS hSig) (tl.hasTypeB hS hSig)
  | _, _, .listRec (a := a) (τ := τ) hNil hCons xs =>
    vListRec_hasTypeB hS a.toVExpr_wf.2 τ.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
      (τ.toVExpr_hasTypeB hS) (hNil.hasTypeB hS hSig) (hCons.hasTypeB hS hSig) (xs.hasTypeB hS hSig)

/-- Canonical `VExpr` list quotation from element `VExpr`s. -/
@[expose] def vQuoteList (a : STy) : List VExpr → VExpr
  | [] => .app (.const vNameListNil []) a.toVExpr
  | v :: vs => VExpr.apps (.const vNameListCons []) [a.toVExpr, v, vQuoteList a vs]

/-- Logical relation `ValRel bud env τ e x` tying closed `VExpr` `e` to Lean value `x : τ.denote`
via exact bounded definitional equality `IsDefEqB (fun k => k ≤ 8)`. -/
@[expose] def ValRel (bud : VBudget) (env : VEnv) : (τ : STy) → VExpr → τ.denote → Prop
  | .nat, e, n =>
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e (trNatLit n) (.const vNameNat [])
  | .bool, e, b =>
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e (vBoolCtor b) (.const vNameBool [])
  | .prod a b, e, p =>
      ∃ e1 e2,
        IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e
          (VExpr.apps (.const vNameProdMk [.zero, .zero]) [a.toVExpr, b.toVExpr, e1, e2])
          (STy.prod a b).toVExpr ∧
        ValRel bud env a e1 p.1 ∧ ValRel bud env b e2 p.2
  | .list a, e, xs =>
      ∃ vs,
        IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e (vQuoteList a vs)
          (STy.list a).toVExpr ∧
        ListRel (ValRel bud env a) vs xs
  | .arrow a b, e, f =>
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e (STy.arrow a b).toVExpr ∧
      ∀ w x, ValRel bud env a w x → ValRel bud env b (.app e w) (f x)

theorem ValRel.hasTypeB {bud : VBudget} {env : VEnv} :
    ∀ {τ : STy} {e : VExpr} {x : τ.denote},
      ValRel bud env τ e x → HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e τ.toVExpr
  | .nat, _, _, h => IsDefEqB.refl_l h
  | .bool, _, _, h => IsDefEqB.refl_l h
  | .prod _ _, _, _, ⟨_, _, h, _, _⟩ => IsDefEqB.refl_l h
  | .list _, _, _, ⟨_, h, _⟩ => IsDefEqB.refl_l h
  | .arrow _ _, _, _, ⟨h, _⟩ => h

theorem ValRel.closed {bud : VBudget} {env : VEnv} (hcl : env.Closed)
    {τ : STy} {e : VExpr} {x : τ.denote} (h : ValRel bud env τ e x) : e.ClosedN 0 :=
  (IsDefEqB.closedN hcl h.hasTypeB).1

theorem ValRel.defEq_left {bud : VBudget} {env : VEnv} :
    ∀ {τ : STy} {e1 e2 : VExpr} {x : τ.denote},
      IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e1 e2 τ.toVExpr →
      ValRel bud env τ e2 x → ValRel bud env τ e1 x
  | .nat, _, _, _, hEq, h2 => .trans hEq h2
  | .bool, _, _, _, hEq, h2 => .trans hEq h2
  | .prod _ _, _, _, _, hEq, ⟨e1', e2', h, h1, h2⟩ => ⟨e1', e2', .trans hEq h, h1, h2⟩
  | .list _, _, _, _, hEq, ⟨vs, h, hr⟩ => ⟨vs, .trans hEq h, hr⟩
  | .arrow _ b, _, _, _, hEq, ⟨_, hf⟩ =>
    ⟨IsDefEqB.refl_l hEq, fun w x hw =>
      have hApp := IsDefEqB.appDF hEq hw.hasTypeB
      ValRel.defEq_left (by rwa [inst_closed0 b.toVExpr_wf.2] at hApp) (hf w x hw)⟩

/-- Substitution relation tying closed `VExpr` list `σ` to semantic environment `ρ : SVarEnv Γ`. -/
inductive SubstRel (bud : VBudget) (env : VEnv) :
    ∀ (Γ : List STy), List VExpr → SVarEnv Γ → Prop where
  | nil : SubstRel bud env [] [] ()
  | cons {a : STy} {Γ : List STy} {w : VExpr} {x : a.denote} {σ : List VExpr} {ρ : SVarEnv Γ} :
      ValRel bud env a w x →
      SubstRel bud env Γ σ ρ →
      SubstRel bud env (a :: Γ) (w :: σ) (x, ρ)

private theorem substRel_closed {bud : VBudget} {env : VEnv} (hcl : env.Closed) :
    ∀ {Γ : List STy} {σ : List VExpr} {ρ : SVarEnv Γ},
      SubstRel bud env Γ σ ρ → ∀ w ∈ σ, w.ClosedN 0
  | _, _, _, .nil, _, h => by cases h
  | _, _, _, .cons hw hr, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hw.closed hcl
    · exact substRel_closed hcl hr z hz'

private theorem substRel_hasTypeB {bud : VBudget} {env : VEnv} :
    ∀ {Γ : List STy} {σ : List VExpr} {ρ : SVarEnv Γ},
      SubstRel bud env Γ σ ρ →
      ListRel (fun w A => HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] w A)
        σ (Γ.map STy.toVExpr)
  | _, _, _, .nil => .nil
  | _, _, _, .cons hw hr => .cons hw.hasTypeB (substRel_hasTypeB hr)

private theorem substRel_var {bud : VBudget} {env : VEnv} :
    ∀ {Γ : List STy} {τ : STy} (v : SVar Γ τ) {σ : List VExpr} {ρ : SVarEnv Γ},
      SubstRel bud env Γ σ ρ →
      ValRel bud env τ (substClosed σ 0 (.bvar v.idx)) (v.get ρ)
  | _ :: _, _, .zero, w :: _, (x, _), .cons hw _ => by
    change ValRel bud env _ (substClosed (w :: _) 0 (.bvar 0)) x
    simpa only [substClosed, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
      List.getD_cons_zero] using hw
  | _ :: _, _, .succ v, w :: σ', (_, ρ'), .cons _ hr => by
    have hEq : substClosed (w :: σ') 0 (.bvar (v.idx + 1)) = substClosed σ' 0 (.bvar v.idx) := by
      simp only [substClosed, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
        Nat.add_sub_add_right, List.getD_cons_succ]
    change ValRel bud env _ (substClosed (w :: σ') 0 (.bvar (v.idx + 1))) (v.get ρ')
    rw [hEq]
    exact substRel_var v hr

/-- Constant-environment semantic relation for `sig`. -/
@[expose] def SConstRel (bud : VBudget) (env : VEnv) (sig : List SConst)
    (sem : SConstSem sig) : Prop :=
  ∀ {τ : STy} (r : SRef sig τ), ValRel bud env τ (.const r.name []) (r.get sem)

/-- **Fundamental Soundness Theorem for System T (`STerm.sound`)**: every `STerm` reduces
definitionally (`IsDefEqB (≤ 8)`) to its exact Lean 4 denotation `STerm.eval`! -/
theorem STerm.sound {bud : VBudget} {env : VEnv} {sig : List SConst} {sem : SConstSem sig}
    (hS : VEnvHasSystemT bud env) (hSigT : SConstTyped bud env sig)
    (hSigR : SConstRel bud env sig sem) :
    ∀ {Γ : List STy} {τ : STy} (t : STerm sig Γ τ) {σ : List VExpr} {ρ : SVarEnv Γ},
      SubstRel bud env Γ σ ρ →
      ValRel bud env τ (substClosed σ 0 t.toVExpr) (t.eval sem ρ)
  | _, _, .var v, _, _, hSub => substRel_var v hSub
  | _, _, .const r, _, _, _ => hSigR r
  | Γ, _, .lam (a := a) (b := b) body, σ, ρ, hSub => by
    have hσCl := substRel_closed hS.closed hSub
    have hΓCl : ∀ B ∈ Γ.map STy.toVExpr, B.ClosedN 0 := fun B hB => by
      obtain ⟨τ', _, rfl⟩ := List.mem_map.mp hB; exact τ'.toVExpr_wf.2
    have hBodyTy := IsDefEqB.substClosed hS.closed
      (Δ := [a.toVExpr])
      (fun D hD => by
        simp only [List.mem_singleton] at hD
        subst hD
        exact a.toVExpr_wf.2)
      hΓCl hσCl (substRel_hasTypeB hSub) (body.hasTypeB hS hSigT)
    simp only [List.length_singleton,
      substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) b.toVExpr_wf.2)] at hBodyTy
    have hLamTy : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (.lam a.toVExpr (substClosed σ 1 body.toVExpr)) (STy.arrow a b).toVExpr :=
      .lamDF (by decide) (a.toVExpr_hasTypeB hS) hBodyTy
    refine ⟨by simpa [STerm.toVExpr, substClosed, substClosed_closed a.toVExpr_wf.2] using hLamTy,
      fun w x hw => ?_⟩
    have hBeta := IsDefEqB.beta (u := .succ .zero) (by decide) (a.toVExpr_hasTypeB hS) hBodyTy
      hw.hasTypeB
    rw [substClosed_inst_cons hσCl (hw.closed hS.closed), inst_closed0 b.toVExpr_wf.2] at hBeta
    exact ValRel.defEq_left
      (by simpa [STerm.toVExpr, substClosed, substClosed_closed a.toVExpr_wf.2] using hBeta)
      (body.sound hS hSigT hSigR (.cons hw hSub))
  | _, _, .app f x, _, _, hSub =>
    (f.sound hS hSigT hSigR hSub).2 _ _ (x.sound hS hSigT hSigR hSub)
  | _, _, .zero, _, _, _ => hNatZeroB hS
  | _, _, .succ n, _, _, hSub => .appDF (hNatSuccB hS) (n.sound hS hSigT hSigR hSub)
  | _, _, .natRec (τ := τ) z s n, σ, ρ, hSub => by
    have hzR := z.sound hS hSigT hSigR hSub
    have hsR := s.sound hS hSigT hSigR hSub
    have hnR := n.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0 (vNatRec τ.toVExpr z.toVExpr s.toVExpr n.toVExpr) =
        vNatRec τ.toVExpr (substClosed σ 0 z.toVExpr) (substClosed σ 0 s.toVExpr)
          (substClosed σ 0 n.toVExpr) := by
      simp [vNatRec, VExpr.apps, substClosed,
        substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) τ.toVExpr_wf.2)]
    rw [STerm.toVExpr, hEqV]
    have hCong : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vNatRec τ.toVExpr (substClosed σ 0 z.toVExpr) (substClosed σ 0 s.toVExpr)
          (substClosed σ 0 n.toVExpr))
        (vNatRec τ.toVExpr (substClosed σ 0 z.toVExpr) (substClosed σ 0 s.toVExpr)
          (trNatLit (n.eval sem ρ))) τ.toVExpr := by
      have hBase := vNatRec_hasTypeB hS τ.toVExpr_wf.2 (τ.toVExpr_hasTypeB hS)
        hzR.hasTypeB hsR.hasTypeB hnR.hasTypeB
      -- `appDF` on `Nat.rec mot z s` with `hnR`:
      let mot := VExpr.lam (.const vNameNat []) τ.toVExpr
      have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) τ.toVExpr_wf.2⟩
      have hR : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
            [mot, substClosed σ 0 z.toVExpr, substClosed σ 0 s.toVExpr])
          (.forallE (.const vNameNat []) (.app mot (.bvar 0))) := by
        have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
            (.const vNameNat.mkRec [.succ .zero]) (vNatRecType.instL [.succ .zero]) :=
          .constDF hS.natRec_const rfl rfl
            (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
            (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
            (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_natRec1)
        rw [vNatRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
        have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
            (.forallE (.const vNameNat []) (.sort (.succ .zero))) :=
          .lamDF (by decide) (hNatTyB hS)
            (hasTypeB_weaken_closed hS.closed (τ.toVExpr_hasTypeB hS) τ.toVExpr_wf.2 trivial)
        have h1 := IsDefEqB.appDF hRec hMot; simp [VExpr.inst, liftN_closed0 hMotCl] at h1
        have h2 := IsDefEqB.appDF h1 (.defeq (by decide)
          (.symm (hConstMotBeta hS.closed τ.toVExpr_wf.2 (hNatTyB hS) (τ.toVExpr_hasTypeB hS)
            (hNatZeroB hS))) hzR.hasTypeB)
        simp [VExpr.inst, inst_closed0 hMotCl] at h2
        have h3 := IsDefEqB.appDF h2
          (.defeq (by decide) (hNatStepConv hS τ.toVExpr_wf.2 (τ.toVExpr_hasTypeB hS)) hsR.hasTypeB)
        simp [VExpr.inst, inst_closed0 hMotCl] at h3; exact h3
      have hApp := IsDefEqB.appDF hR hnR
      simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at hApp
      let _ := hBase
      exact .defeq (by decide)
        (hConstMotBeta hS.closed τ.toVExpr_wf.2 (hNatTyB hS) (τ.toVExpr_hasTypeB hS) hnR.hasTypeB)
        hApp
    apply ValRel.defEq_left hCong
    obtain ⟨hRed0, hRedS⟩ := vNatRec_red hS τ.toVExpr_wf.2 (τ.toVExpr_hasTypeB hS)
      hzR.hasTypeB hsR.hasTypeB
    have hRecNat : ∀ m : Nat,
        ValRel bud env τ
          (vNatRec τ.toVExpr (substClosed σ 0 z.toVExpr) (substClosed σ 0 s.toVExpr) (trNatLit m))
          (sNatRec (z.eval sem ρ) (s.eval sem ρ) m) := by
      intro m
      induction m with
      | zero => exact ValRel.defEq_left hRed0 hzR
      | succ k ih =>
        exact ValRel.defEq_left (hRedS (trNatLit k) (hTrNatLitB hS k))
          ((hsR.2 (trNatLit k) k (hTrNatLitB hS k)).2 _ _ ih)
    exact hRecNat (n.eval sem ρ)
  | _, _, .bfalse, _, _, _ => hBoolFalseB hS
  | _, _, .btrue, _, _, _ => hBoolTrueB hS
  | _, _, .ite (τ := τ) c eT eF, σ, ρ, hSub => by
    have hcR := c.sound hS hSigT hSigR hSub
    have hTR := eT.sound hS hSigT hSigR hSub
    have hFR := eF.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0 (vBoolIte τ.toVExpr eF.toVExpr eT.toVExpr c.toVExpr) =
        vBoolIte τ.toVExpr (substClosed σ 0 eF.toVExpr) (substClosed σ 0 eT.toVExpr)
          (substClosed σ 0 c.toVExpr) := by
      simp [vBoolIte, VExpr.apps, substClosed,
        substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) τ.toVExpr_wf.2)]
    rw [STerm.toVExpr, hEqV]
    let mot := VExpr.lam (.const vNameBool []) τ.toVExpr
    have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) τ.toVExpr_wf.2⟩
    have hCong : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vBoolIte τ.toVExpr (substClosed σ 0 eF.toVExpr) (substClosed σ 0 eT.toVExpr)
          (substClosed σ 0 c.toVExpr))
        (vBoolIte τ.toVExpr (substClosed σ 0 eF.toVExpr) (substClosed σ 0 eT.toVExpr)
          (vBoolCtor (c.eval sem ρ))) τ.toVExpr := by
      have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (.const vNameBool.mkRec [.succ .zero]) (vBoolRecType.instL [.succ .zero]) :=
        .constDF hS.hasBool.rec_const rfl rfl
          (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
          (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
          (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.hasBool.ok_rec1)
      rw [vBoolRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
      have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
          (.forallE (.const vNameBool []) (.sort (.succ .zero))) :=
        .lamDF (by decide) (hBoolTyB hS)
          (hasTypeB_weaken_closed hS.closed (τ.toVExpr_hasTypeB hS) τ.toVExpr_wf.2 trivial)
      have h1 := IsDefEqB.appDF hRec hMot; simp [VExpr.inst, liftN_closed0 hMotCl] at h1
      have h2 := IsDefEqB.appDF h1 (.defeq (by decide)
        (.symm (hConstMotBeta hS.closed τ.toVExpr_wf.2 (hBoolTyB hS) (τ.toVExpr_hasTypeB hS)
          (hBoolFalseB hS))) hFR.hasTypeB)
      simp [VExpr.inst, inst_closed0 hMotCl] at h2
      have h3 := IsDefEqB.appDF h2 (.defeq (by decide)
        (.symm (hConstMotBeta hS.closed τ.toVExpr_wf.2 (hBoolTyB hS) (τ.toVExpr_hasTypeB hS)
          (hBoolTrueB hS))) hTR.hasTypeB)
      simp [VExpr.inst, inst_closed0 hMotCl] at h3
      have h4 := IsDefEqB.appDF h3 hcR
      simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h4
      exact .defeq (by decide)
        (hConstMotBeta hS.closed τ.toVExpr_wf.2 (hBoolTyB hS) (τ.toVExpr_hasTypeB hS) hcR.hasTypeB)
        h4
    apply ValRel.defEq_left hCong
    obtain ⟨hRF, hRT⟩ := vBoolIte_red hS τ.toVExpr_wf.2 (τ.toVExpr_hasTypeB hS)
      hFR.hasTypeB hTR.hasTypeB
    cases hcv : c.eval sem ρ with
    | false =>
      simp only [STerm.eval, hcv, vBoolCtor, Bool.false_eq_true, ↓reduceIte]
      exact ValRel.defEq_left hRF hFR
    | true =>
      simp only [STerm.eval, hcv, vBoolCtor, ↓reduceIte]
      exact ValRel.defEq_left hRT hTR
  | _, _, .mkPair (a := a) (b := b) x y, σ, ρ, hSub => by
    have hxR := x.sound hS hSigT hSigR hSub
    have hyR := y.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0
        (VExpr.apps (.const vNameProdMk [.zero, .zero])
          [a.toVExpr, b.toVExpr, x.toVExpr, y.toVExpr]) =
        VExpr.apps (.const vNameProdMk [.zero, .zero])
          [a.toVExpr, b.toVExpr, substClosed σ 0 x.toVExpr, substClosed σ 0 y.toVExpr] := by
      simp [VExpr.apps, substClosed, substClosed_closed a.toVExpr_wf.2,
        substClosed_closed b.toVExpr_wf.2]
    rw [STerm.toVExpr, hEqV]
    exact ⟨_, _, hProdMkB hS a.toVExpr_wf.2 b.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
      (b.toVExpr_hasTypeB hS) hxR.hasTypeB hyR.hasTypeB, hxR, hyR⟩
  | _, _, .fst (a := a) (b := b) p, σ, ρ, hSub => by
    obtain ⟨e1, e2, hpEq, h1R, h2R⟩ := p.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0 (vProdFst a.toVExpr b.toVExpr p.toVExpr) =
        vProdFst a.toVExpr b.toVExpr (substClosed σ 0 p.toVExpr) := by
      simp [vProdFst, vProdRec, VExpr.apps, substClosed, substClosed_closed a.toVExpr_wf.2,
        substClosed_closed b.toVExpr_wf.2,
        substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) a.toVExpr_wf.2),
        substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) b.toVExpr_wf.2)]
    rw [STerm.toVExpr, hEqV]
    let pTy := (STy.prod a b).toVExpr
    let mot := VExpr.lam pTy a.toVExpr
    have hMotCl : mot.ClosedN 0 :=
      ⟨(STy.prod a b).toVExpr_wf.2, VExpr.closedN_mono (Nat.zero_le 1) a.toVExpr_wf.2⟩
    have hCong : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vProdFst a.toVExpr b.toVExpr (substClosed σ 0 p.toVExpr))
        (vProdFst a.toVExpr b.toVExpr
          (VExpr.apps (.const vNameProdMk [.zero, .zero]) [a.toVExpr, b.toVExpr, e1, e2]))
        a.toVExpr := by
      have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
          (vProdRecType.instL [.succ .zero, .zero, .zero]) :=
        .constDF hS.prodRec_const rfl rfl
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial)
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial)
          (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil)))
          (by simpa [VLevel.eval] using hS.ok_prodRec100)
      rw [vProdRecType_instL100] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
      have h1 := IsDefEqB.appDF hRec (a.toVExpr_hasTypeB hS)
      simp [VExpr.inst, VExpr.apps, liftN_closed0 a.toVExpr_wf.2] at h1
      have h2 := IsDefEqB.appDF h1 (b.toVExpr_hasTypeB hS)
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, liftN_closed0 b.toVExpr_wf.2] at h2
      have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
          (.forallE pTy (.sort (.succ .zero))) :=
        .lamDF (by decide) ((STy.prod a b).toVExpr_hasTypeB hS)
          (hasTypeB_weaken_closed hS.closed (a.toVExpr_hasTypeB hS) a.toVExpr_wf.2 trivial)
      have h3 := IsDefEqB.appDF h2 hMot
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, inst_closed0 b.toVExpr_wf.2,
        liftN_closed0 hMotCl] at h3
      have hF : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (.lam a.toVExpr (.lam b.toVExpr (.bvar 1)))
          (.forallE a.toVExpr (.forallE b.toVExpr a.toVExpr)) :=
        .lamDF (by decide) (a.toVExpr_hasTypeB hS)
          (.lamDF (by decide) (hasTypeB_weaken_closed hS.closed (b.toVExpr_hasTypeB hS)
            b.toVExpr_wf.2 trivial) (bvar1_closed a.toVExpr_wf.2))
      have h4 := IsDefEqB.appDF h3 (.defeq (by decide)
        (hProdMinorConv hS a.toVExpr_wf.2 b.toVExpr_wf.2 a.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
          (b.toVExpr_hasTypeB hS) (a.toVExpr_hasTypeB hS)) hF)
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, inst_closed0 b.toVExpr_wf.2,
        inst_closed0 hMotCl] at h4
      have h5 := IsDefEqB.appDF h4 hpEq
      simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h5
      exact .defeq (by decide)
        (hConstMotBeta hS.closed a.toVExpr_wf.2 ((STy.prod a b).toVExpr_hasTypeB hS)
          (a.toVExpr_hasTypeB hS) (IsDefEqB.refl_l hpEq)) h5
    exact ValRel.defEq_left (.trans hCong (vProdFst_red hS a.toVExpr_wf.2 b.toVExpr_wf.2
      (a.toVExpr_hasTypeB hS) (b.toVExpr_hasTypeB hS) h1R.hasTypeB h2R.hasTypeB)) h1R
  | _, _, .snd (a := a) (b := b) p, σ, ρ, hSub => by
    obtain ⟨e1, e2, hpEq, h1R, h2R⟩ := p.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0 (vProdSnd a.toVExpr b.toVExpr p.toVExpr) =
        vProdSnd a.toVExpr b.toVExpr (substClosed σ 0 p.toVExpr) := by
      simp [vProdSnd, vProdRec, VExpr.apps, substClosed, substClosed_closed a.toVExpr_wf.2,
        substClosed_closed b.toVExpr_wf.2,
        substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) b.toVExpr_wf.2)]
    rw [STerm.toVExpr, hEqV]
    let pTy := (STy.prod a b).toVExpr
    let mot := VExpr.lam pTy b.toVExpr
    have hMotCl : mot.ClosedN 0 :=
      ⟨(STy.prod a b).toVExpr_wf.2, VExpr.closedN_mono (Nat.zero_le 1) b.toVExpr_wf.2⟩
    have hCong : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vProdSnd a.toVExpr b.toVExpr (substClosed σ 0 p.toVExpr))
        (vProdSnd a.toVExpr b.toVExpr
          (VExpr.apps (.const vNameProdMk [.zero, .zero]) [a.toVExpr, b.toVExpr, e1, e2]))
        b.toVExpr := by
      have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
          (vProdRecType.instL [.succ .zero, .zero, .zero]) :=
        .constDF hS.prodRec_const rfl rfl
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial)
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial)
          (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil)))
          (by simpa [VLevel.eval] using hS.ok_prodRec100)
      rw [vProdRecType_instL100] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
      have h1 := IsDefEqB.appDF hRec (a.toVExpr_hasTypeB hS)
      simp [VExpr.inst, VExpr.apps, liftN_closed0 a.toVExpr_wf.2] at h1
      have h2 := IsDefEqB.appDF h1 (b.toVExpr_hasTypeB hS)
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, liftN_closed0 b.toVExpr_wf.2] at h2
      have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
          (.forallE pTy (.sort (.succ .zero))) :=
        .lamDF (by decide) ((STy.prod a b).toVExpr_hasTypeB hS)
          (hasTypeB_weaken_closed hS.closed (b.toVExpr_hasTypeB hS) b.toVExpr_wf.2 trivial)
      have h3 := IsDefEqB.appDF h2 hMot
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, inst_closed0 b.toVExpr_wf.2,
        liftN_closed0 hMotCl] at h3
      have hF : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (.lam a.toVExpr (.lam b.toVExpr (.bvar 0)))
          (.forallE a.toVExpr (.forallE b.toVExpr b.toVExpr)) :=
        .lamDF (by decide) (a.toVExpr_hasTypeB hS)
          (.lamDF (by decide) (hasTypeB_weaken_closed hS.closed (b.toVExpr_hasTypeB hS)
            b.toVExpr_wf.2 trivial) (bvar0_closed b.toVExpr_wf.2))
      have h4 := IsDefEqB.appDF h3 (.defeq (by decide)
        (hProdMinorConv hS a.toVExpr_wf.2 b.toVExpr_wf.2 b.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
          (b.toVExpr_hasTypeB hS) (b.toVExpr_hasTypeB hS)) hF)
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, inst_closed0 b.toVExpr_wf.2,
        inst_closed0 hMotCl] at h4
      have h5 := IsDefEqB.appDF h4 hpEq
      simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h5
      exact .defeq (by decide)
        (hConstMotBeta hS.closed b.toVExpr_wf.2 ((STy.prod a b).toVExpr_hasTypeB hS)
          (b.toVExpr_hasTypeB hS) (IsDefEqB.refl_l hpEq)) h5
    exact ValRel.defEq_left (.trans hCong (vProdSnd_red hS a.toVExpr_wf.2 b.toVExpr_wf.2
      (a.toVExpr_hasTypeB hS) (b.toVExpr_hasTypeB hS) h1R.hasTypeB h2R.hasTypeB)) h2R
  | _, _, .nil (a := a), σ, _, _ => by
    have hEqV : substClosed σ 0 (.app (.const vNameListNil []) a.toVExpr) =
        .app (.const vNameListNil []) a.toVExpr := by
      simp [substClosed, substClosed_closed a.toVExpr_wf.2]
    rw [STerm.toVExpr, hEqV]
    exact ⟨[], hListNilB hS (a.toVExpr_hasTypeB hS), .nil⟩
  | _, _, .cons (a := a) hd tl, σ, ρ, hSub => by
    have hHdR := hd.sound hS hSigT hSigR hSub
    obtain ⟨vs, hTlEq, hTlRel⟩ := tl.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0
        (VExpr.apps (.const vNameListCons []) [a.toVExpr, hd.toVExpr, tl.toVExpr]) =
        VExpr.apps (.const vNameListCons [])
          [a.toVExpr, substClosed σ 0 hd.toVExpr, substClosed σ 0 tl.toVExpr] := by
      simp [VExpr.apps, substClosed, substClosed_closed a.toVExpr_wf.2]
    rw [STerm.toVExpr, hEqV]
    have hC := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 0)
      (v := fun _ => 0) (Γ := []) hS.cons_const rfl rfl
      (fun _ h => by cases h) (fun _ h => by cases h) .nil hS.ok_cons
    simp only [VExpr.instL, List.map_nil] at hC
    have h1 := IsDefEqB.appDF hC (a.toVExpr_hasTypeB hS)
    simp [VExpr.inst, liftN_closed0 a.toVExpr_wf.2] at h1
    have h2 := IsDefEqB.appDF h1 hHdR.hasTypeB
    simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2] at h2
    have h3 := IsDefEqB.appDF h2 hTlEq
    simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2] at h3
    exact ⟨substClosed σ 0 hd.toVExpr :: vs, h3, .cons hHdR hTlRel⟩
  | _, _, .listRec (a := a) (τ := τ) hNil hCons xs, σ, ρ, hSub => by
    have hNR := hNil.sound hS hSigT hSigR hSub
    have hCR := hCons.sound hS hSigT hSigR hSub
    obtain ⟨vs, hXsEq, hXsRel⟩ := xs.sound hS hSigT hSigR hSub
    have hEqV : substClosed σ 0
        (vListRec a.toVExpr τ.toVExpr hNil.toVExpr hCons.toVExpr xs.toVExpr) =
        vListRec a.toVExpr τ.toVExpr (substClosed σ 0 hNil.toVExpr)
          (substClosed σ 0 hCons.toVExpr) (substClosed σ 0 xs.toVExpr) := by
      simp [vListRec, VExpr.apps, substClosed, substClosed_closed a.toVExpr_wf.2,
        substClosed_closed (VExpr.closedN_mono (Nat.zero_le 1) τ.toVExpr_wf.2)]
    rw [STerm.toVExpr, hEqV]
    let lTy := (STy.list a).toVExpr
    let mot := VExpr.lam lTy τ.toVExpr
    have hMotCl : mot.ClosedN 0 :=
      ⟨(STy.list a).toVExpr_wf.2, VExpr.closedN_mono (Nat.zero_le 1) τ.toVExpr_wf.2⟩
    have hCong : IsDefEqB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
        (vListRec a.toVExpr τ.toVExpr (substClosed σ 0 hNil.toVExpr)
          (substClosed σ 0 hCons.toVExpr) (substClosed σ 0 xs.toVExpr))
        (vListRec a.toVExpr τ.toVExpr (substClosed σ 0 hNil.toVExpr)
          (substClosed σ 0 hCons.toVExpr) (vQuoteList a vs)) τ.toVExpr := by
      have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
          (.const vNameList.mkRec [.succ .zero]) (vListRecType.instL [.succ .zero]) :=
        .constDF hS.listRec_const rfl rfl
          (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
          (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
          (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_listRec1)
      rw [vListRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
      have h1 := IsDefEqB.appDF hRec (a.toVExpr_hasTypeB hS)
      simp [VExpr.inst, VExpr.apps, liftN_closed0 a.toVExpr_wf.2] at h1
      have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] mot
          (.forallE lTy (.sort (.succ .zero))) :=
        .lamDF (by decide) ((STy.list a).toVExpr_hasTypeB hS)
          (hasTypeB_weaken_closed hS.closed (τ.toVExpr_hasTypeB hS) τ.toVExpr_wf.2 trivial)
      have h2 := IsDefEqB.appDF h1 hMot
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, liftN_closed0 hMotCl] at h2
      have h3 := IsDefEqB.appDF h2 (.defeq (by decide)
        (.symm (hConstMotBeta hS.closed τ.toVExpr_wf.2 ((STy.list a).toVExpr_hasTypeB hS)
          (τ.toVExpr_hasTypeB hS) (hListNilB hS (a.toVExpr_hasTypeB hS)))) hNR.hasTypeB)
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, inst_closed0 hMotCl] at h3
      have h4 := IsDefEqB.appDF h3 (.defeq (by decide)
        (hListConsConv hS a.toVExpr_wf.2 τ.toVExpr_wf.2 (a.toVExpr_hasTypeB hS)
          (τ.toVExpr_hasTypeB hS)) hCR.hasTypeB)
      simp [VExpr.inst, inst_closed0 a.toVExpr_wf.2, inst_closed0 hMotCl] at h4
      have h5 := IsDefEqB.appDF h4 hXsEq
      simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h5
      exact .defeq (by decide)
        (hConstMotBeta hS.closed τ.toVExpr_wf.2 ((STy.list a).toVExpr_hasTypeB hS)
          (τ.toVExpr_hasTypeB hS) (IsDefEqB.refl_l hXsEq)) h5
    apply ValRel.defEq_left hCong
    obtain ⟨hRedN, hRedC⟩ := vListRec_red hS a.toVExpr_wf.2 τ.toVExpr_wf.2
      (a.toVExpr_hasTypeB hS) (τ.toVExpr_hasTypeB hS) hNR.hasTypeB hCR.hasTypeB
    have hQuoteTy : ∀ {vs' : List VExpr} {xs' : List a.denote},
        ListRel (ValRel bud env a) vs' xs' →
        HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] (vQuoteList a vs') lTy := by
      intro vs' xs' hrel
      induction hrel with
      | nil => exact hListNilB hS (a.toVExpr_hasTypeB hS)
      | cons hHd _ ih =>
        exact hListConsB hS a.toVExpr_wf.2 (a.toVExpr_hasTypeB hS) hHd.hasTypeB ih
    have hRecList : ∀ {vs' : List VExpr} {xs' : List a.denote},
        ListRel (ValRel bud env a) vs' xs' →
        ValRel bud env τ
          (vListRec a.toVExpr τ.toVExpr (substClosed σ 0 hNil.toVExpr)
            (substClosed σ 0 hCons.toVExpr) (vQuoteList a vs'))
          (sListRec (hNil.eval sem ρ) (hCons.eval sem ρ) xs') := by
      intro vs' xs' hrel
      induction hrel with
      | nil => exact ValRel.defEq_left hRedN hNR
      | cons hHd hTl ih =>
        have hTlTy := hQuoteTy hTl
        exact ValRel.defEq_left (hRedC _ _ hHd.hasTypeB hTlTy)
          (((hCR.2 _ _ hHd).2 _ _ ⟨_, hTlTy, hTl⟩).2 _ _ ih)
    exact hRecList hXsRel

/-! ### Modular `VDecl.defn` Chain Builder (`SDefEnv`) -/

/-- Telescope of System-T definitions compiled sequentially as `VDecl.defn`s on `envLqb0Base`,
indexed by its exported signature `sig : List SConst`. -/
inductive SDefEnv : List SConst → Type where
  | base : SDefEnv []
  | defn {sig : List SConst} (prev : SDefEnv sig) (nm : VName) (τ : STy)
      (body : STerm sig [] τ) : SDefEnv (⟨nm, τ⟩ :: sig)

@[expose] def SDefEnv.sem : ∀ {sig : List SConst}, SDefEnv sig → SConstSem sig
  | _, .base => ()
  | _, .defn prev _ _ body => (body.eval prev.sem (), prev.sem)

@[expose] def SDefEnv.names : ∀ {sig : List SConst}, SDefEnv sig → List VName
  | _, .base => []
  | _, .defn prev nm _ _ => nm :: prev.names

@[expose] def SDefEnv.toVEnv (env0 : VEnv) : ∀ {sig : List SConst}, SDefEnv sig → VEnv
  | _, .base => env0
  | _, .defn prev nm τ body =>
    let e := prev.toVEnv env0
    (e.addConstRaw nm ⟨0, τ.toVExpr⟩).addDefEq ⟨0, .const nm [], body.toVExpr, τ.toVExpr⟩

@[expose] def SDefEnv.toBudget (bud0 : VBudget) : ∀ {sig : List SConst}, SDefEnv sig → VBudget
  | _, .base => bud0
  | _, .defn prev nm τ body =>
    let b := prev.toBudget bud0
    { okConst := fun c us => if c = nm then True else b.okConst c us
    , okDefEq := fun df us =>
        if df = ⟨0, .const nm [], body.toVExpr, τ.toVExpr⟩ then True else b.okDefEq df us }

/-- Freshness discipline for an `SDefEnv` over `envLqb0Base`: nodup names, rooted at `"Accel"`. -/
@[expose] def SDefEnv.AllAccelFresh {sig : List SConst} (ds : SDefEnv sig) : Prop :=
  ds.names.Nodup ∧ ∀ nm ∈ ds.names, vNameRoot nm = some "Accel".toUTF8.toList

private theorem sDefEnv_const_none_of_not_mem {sig : List SConst} (ds : SDefEnv sig) (k : VName)
    (h0 : envLqb0Base.constants k = none) (hnot : k ∉ ds.names) :
    (ds.toVEnv envLqb0Base).constants k = none := by
  induction ds with
  | base => exact h0
  | defn prev nm τ body ih =>
    have hne : k ≠ nm := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : k ∉ prev.names := fun hm => hnot (List.mem_cons_of_mem nm hm)
    simp only [SDefEnv.toVEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
    exact ih hnot'

/-- **Pass 1 (`SDefEnv.wf_and_le`)**: every `AllAccelFresh` System-T `SDefEnv` compiled on top of
`(budLqb0Base8, envLqb0Base)` satisfies BOTH bounded `WFStd3B (≤ 8)` AND unbounded `WFStd3StdHooks`,
preserves `VEnvHasSystemT`, extends `envLqb0Base` and `budLqb0Base8` monotonically, and installs
every constant + its unfolding `VDefEq`! -/
theorem SDefEnv.wf_and_le {sig : List SConst} (ds : SDefEnv sig) (hfr : ds.AllAccelFresh) :
    WFStd3B (fun k => k ≤ 8) (ds.toBudget budLqb0Base8) (ds.toVEnv envLqb0Base) ∧
    WFStd3StdHooks (ds.toVEnv envLqb0Base) ∧
    envLqb0Base.LE (ds.toVEnv envLqb0Base) ∧
    budLqb0Base8.LE (ds.toBudget budLqb0Base8) ∧
    SConstTyped (ds.toBudget budLqb0Base8) (ds.toVEnv envLqb0Base) sig := by
  induction ds with
  | base =>
    exact ⟨envLqb0Base_wfStd3B8, envLqb0Base_wfStd3StdHooks, VEnv.le_refl _,
      ⟨fun _ _ h => h, fun _ _ h => h⟩, fun r => nomatch r⟩
  | defn prev nm τ body ih =>
    obtain ⟨hnd, hrt⟩ := hfr
    rw [SDefEnv.names, List.nodup_cons] at hnd
    have hfrP : prev.AllAccelFresh :=
      ⟨hnd.2, fun c hc => hrt c (List.mem_cons_of_mem nm hc)⟩
    obtain ⟨hWfB, hWfU, hLeE, hLeB, hSigT⟩ := ih hfrP
    have hRootNm : vNameRoot nm = some "Accel".toUTF8.toList := hrt nm List.mem_cons_self
    have hBaseNone : envLqb0Base.constants nm = none :=
      envLqb0Base_const_none_of_root hRootNm
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hPrevNone : (prev.toVEnv envLqb0Base).constants nm = none :=
      sDefEnv_const_none_of_not_mem prev nm hBaseNone hnd.1
    have hSysP : VEnvHasSystemT (prev.toBudget budLqb0Base8) (prev.toVEnv envLqb0Base) :=
      envLqb0Base_hasSystemT_bud8.mono hLeB hLeE hWfU.closed
    have hBodyTyB : HasTypeB (fun k => k ≤ 8) (prev.toBudget budLqb0Base8) (prev.toVEnv envLqb0Base)
        0 (fun _ => 0) [] body.toVExpr τ.toVExpr := body.hasTypeB hSysP hSigT
    have hTySort : (prev.toVEnv envLqb0Base).HasType 0 [] τ.toVExpr (.sort (.succ .zero)) :=
      (τ.toVExpr_hasTypeB hSysP).toIsDefEq
    have hHooks : RespectsStdHooks (.defn nm 0 τ.toVExpr body.toVExpr) :=
      respectsStdHooks_of_root_ne (root := "Accel")
        (fun c hc => by
          simp only [declDeclaredNames, List.mem_singleton] at hc; subst hc; exact hRootNm)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hStepLeE :
        (prev.toVEnv envLqb0Base).LE ((SDefEnv.defn prev nm τ body).toVEnv envLqb0Base) :=
      VEnv.le_trans (VEnv.le_addConstRaw hPrevNone) (VEnv.le_addDefEq _ _)
    have hStepLeB :
        (prev.toBudget budLqb0Base8).LE ((SDefEnv.defn prev nm τ body).toBudget budLqb0Base8) := by
      refine ⟨fun c us hok => ?_, fun df us hok => ?_⟩
      · dsimp only [SDefEnv.toBudget]
        split
        · trivial
        · exact hok
      · dsimp only [SDefEnv.toBudget]
        split
        · trivial
        · exact hok
    have hWfB' : WFStd3B (fun k => k ≤ 8) ((SDefEnv.defn prev nm τ body).toBudget budLqb0Base8)
        ((SDefEnv.defn prev nm τ body).toVEnv envLqb0Base) :=
      .decl hWfB (.defn hPrevNone hHooks τ.toVExpr_wf body.toVExpr_wf
        (τ.toVExpr_hasConst hSysP) (body.toVExpr_hasConst hSysP hSigT)
        (fun c us hne hok => by simp only [SDefEnv.toBudget, hne, ↓reduceIte] at hok; exact hok)
        (fun df us hne hok => by
          have hne' : df ≠ ⟨0, .const nm [], body.toVExpr, τ.toVExpr⟩ := hne
          simp only [SDefEnv.toBudget, hne', ↓reduceIte] at hok; exact hok)
        (fun us hlen _ => by
          have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
          have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
          rw [hv0]; exact hBodyTyB))
    have hWfU' : WFStd3StdHooks ((SDefEnv.defn prev nm τ body).toVEnv envLqb0Base) :=
      .decl (d := .defn nm 0 τ.toVExpr body.toVExpr) hWfU trivial hHooks
        (.defn hPrevNone hTySort hBodyTyB.toIsDefEq τ.toVExpr_wf body.toVExpr_wf)
    refine ⟨hWfB', hWfU', VEnv.le_trans hLeE hStepLeE,
      ⟨fun c us h => hStepLeB.1 c us (hLeB.1 c us h),
       fun df us h => hStepLeB.2 df us (hLeB.2 df us h)⟩, ?_⟩
    intro τ' r
    cases r with
    | zero =>
      exact ⟨by simp [SRef.name, SDefEnv.toVEnv, VEnv.addDefEq, VEnv.addConstRaw],
        by simp [SRef.name, SDefEnv.toBudget]⟩
    | succ r' => exact ⟨hStepLeE.1 _ _ (hSigT r').1, hStepLeB.1 _ _ (hSigT r').2⟩

/-- **Pass 2 (`SDefEnv.sound`)**: in ANY fixed target `(budF, envF)` extending `(ds.toBudget
budLqb0Base8, ds.toVEnv envLqb0Base)`, every compiled constant in `sig` satisfies `ValRel` with
its exact Lean 4 denotation `ds.sem`! -/
theorem SDefEnv.sound {budF : VBudget} {envF : VEnv}
    (hSF : VEnvHasSystemT budF envF)
    {sig : List SConst} (ds : SDefEnv sig)
    (hfr : ds.AllAccelFresh)
    (hLeBF : (ds.toBudget budLqb0Base8).LE budF)
    (hLeEF : (ds.toVEnv envLqb0Base).LE envF) :
    SConstRel budF envF sig ds.sem := by
  induction ds with
  | base => exact fun r => nomatch r
  | defn prev nm τ body ih =>
    obtain ⟨hnd, hrt⟩ := hfr
    rw [SDefEnv.names, List.nodup_cons] at hnd
    have hfrP : prev.AllAccelFresh := ⟨hnd.2, fun c hc => hrt c (List.mem_cons_of_mem nm hc)⟩
    obtain ⟨_, _, _, _, hSigTP⟩ := prev.wf_and_le hfrP
    have hBaseNone : envLqb0Base.constants nm = none :=
      envLqb0Base_const_none_of_root (hrt nm List.mem_cons_self)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hPrevNone := sDefEnv_const_none_of_not_mem prev nm hBaseNone hnd.1
    have hStepLeE :
        (prev.toVEnv envLqb0Base).LE ((SDefEnv.defn prev nm τ body).toVEnv envLqb0Base) :=
      VEnv.le_trans (VEnv.le_addConstRaw hPrevNone) (VEnv.le_addDefEq _ _)
    have hStepLeB :
        (prev.toBudget budLqb0Base8).LE ((SDefEnv.defn prev nm τ body).toBudget budLqb0Base8) := by
      refine ⟨fun c us hok => ?_, fun df us hok => ?_⟩
      · dsimp only [SDefEnv.toBudget]
        split
        · trivial
        · exact hok
      · dsimp only [SDefEnv.toBudget]
        split
        · trivial
        · exact hok
    have hLeEP : (prev.toVEnv envLqb0Base).LE envF := VEnv.le_trans hStepLeE hLeEF
    have hLeBP : (prev.toBudget budLqb0Base8).LE budF :=
      ⟨fun c us h => hLeBF.1 c us (hStepLeB.1 c us h),
       fun df us h => hLeBF.2 df us (hStepLeB.2 df us h)⟩
    have hPrevRel : SConstRel budF envF _ prev.sem := ih hfrP hLeBP hLeEP
    have hSigTF : SConstTyped budF envF _ :=
      fun r => ⟨hLeEP.1 _ _ (hSigTP r).1, hLeBP.1 _ _ (hSigTP r).2⟩
    have hBodyVal : ValRel budF envF τ body.toVExpr (body.eval prev.sem ()) := by
      simpa [substClosed_nil] using body.sound hSF hSigTF hPrevRel .nil
    have hUnf : IsDefEqB (fun k => k ≤ 8) budF envF 0 (fun _ => 0) []
        (.const nm []) body.toVExpr τ.toVExpr := by
      have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budF) (env := envF) (U := 0)
        (v := fun _ => 0) (Γ := []) (ls := VLevel.params 0)
        (df := ⟨0, .const nm [], body.toVExpr, τ.toVExpr⟩)
        (hLeEF.2 _ (Or.inr rfl)) rfl (fun _ h => by cases h)
        (hLeBF.2 _ _ (by simp [SDefEnv.toBudget]))
      rw [VExpr.instL_id (e := .const nm []) (fun _ h => by cases h),
        VExpr.instL_id body.toVExpr_wf.1, VExpr.instL_id τ.toVExpr_wf.1] at h0
      exact h0
    intro τ' r
    cases r with
    | zero => exact ValRel.defEq_left hUnf hBodyVal
    | succ r' => exact hPrevRel r'

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 STy.toVExpr_wf
#assert_std3 STy.toVExpr_hasConst
#assert_std3 STy.toVExpr_hasTypeB
#assert_std3 STerm.toVExpr_wf
#assert_std3 STerm.toVExpr_hasConst
#assert_std3 STerm.hasTypeB
#assert_std3 STerm.sound
#assert_std3 SDefEnv.wf_and_le
#assert_std3 SDefEnv.sound

end LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Compiler
