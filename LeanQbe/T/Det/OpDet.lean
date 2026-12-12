/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas

/-!
# Operational Determinism Check (`opsDet`) for QBE IR and Modules

Defines the computable `opCodeIsDet`-based determinism predicate across `TFlat`, `TBlocks`,
`Expr`, `Blocks`, `Func`, `Fn`, and `Module`:
- `TFlat.opsDet` / `TBlocks.opsDet` / `Func.opsDet` / `Fn.opsDet` / `Module.opsDet`: checks that
  every `OpCode` in the reified `TFlat` tree satisfies `NvKit.opCodeIsDet c = true` (no
  nondeterministic NaN-payload float operations).
- `Expr.opsDet` / `Blocks.opsDet` / `Fn.exprOpsDet` / `Module.exprOpsDet`: direct PHOAS `Unit`-ctx
  checker + `toTFlat_opsDet_eq_of_wf` / `Fn.opsDet_of_exprOpsDet` / `Module.opsDet_of_exprOpsDet`.
- `Module.opsDet_lookupFn` / `Module.opsDet_mem` / `Module.opsDet_append`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open LeanQbe.T.NvKit

/-! ## `TFlat` and `TBlocks` Determinism Check -/

mutual
/-- True iff every `OpCode` occurring in `tf : TFlat rs` satisfies `NvKit.opCodeIsDet`. -/
def TFlat.opsDet {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => opCodeIsDet op.code && k.opsDet
  | .roAddr _ k => k.opsDet
  | .fnAddr _ k => k.opsDet
  | .load _ _ k => k.opsDet
  | .store _ _ k => k.opsDet
  | .call _ _ _ k _ => k.opsDet
  | .callTable _ _ _ _ k => k.opsDet
  | .callInd _ _ _ k => k.opsDet
  | .stackalloc _ _ _ _ _ => false
  | .jnz _ t e => t.opsDet && e.opsDet
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => bodies.opsDet && k.opsDet

/-- True iff every `OpCode` occurring in `bs : TBlocks rs sig` satisfies `NvKit.opCodeIsDet`. -/
def TBlocks.opsDet {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => b.opsDet && bs.opsDet
end

/-- True iff every `OpCode` in the reified body of `f` satisfies `NvKit.opCodeIsDet`. -/
def Func.opsDet {as rs : List Ty} (f : Func as rs) : Bool :=
  (reifyFunc f).opsDet

/-- True iff `fn.body` satisfies `Func.opsDet`. -/
def Fn.opsDet (fn : Fn) : Bool :=
  fn.body.opsDet

/-- True iff every function in `M.fns` satisfies `Fn.opsDet`. -/
def Module.opsDet (M : Module) : Bool :=
  M.fns.all Fn.opsDet

/-! ## Direct PHOAS (`Unit`-context) Determinism Check and Equivalence -/

mutual
/-- Direct `Expr` determinism check (without constructing `TFlat`). -/
def Expr.opsDet {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ op k => opCodeIsDet op.code && (k (Tup.units _)).opsDet
  | .roAddr _ k => (k ()).opsDet
  | .fnAddr _ k => (k ()).opsDet
  | .load _ _ k => (k ()).opsDet
  | .store _ _ k => k.opsDet
  | .call _ (bs := bs) _ k _ => (k (Tup.units bs)).opsDet
  | .callTable _ (bs := bs) _ _ k => (k (Tup.units bs)).opsDet
  | .callInd _ (bs := bs) _ k => (k (Tup.units bs)).opsDet
  | .stackalloc _ _ _ _ => false
  | .jnz _ t e => t.opsDet && e.opsDet
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group (sig := sig) bodies k =>
      (bodies (Tup.units sig)).opsDet && (k (Tup.units sig)).opsDet

/-- Direct `Blocks` determinism check. -/
def Blocks.opsDet {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => (b (Tup.units _)).opsDet && bs.opsDet
end

/-- Direct PHOAS determinism check for a `Fn`. -/
def Fn.exprOpsDet (fn : Fn) : Bool :=
  (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).opsDet

/-- Direct PHOAS determinism check for a `Module`. -/
def Module.exprOpsDet (M : Module) : Bool :=
  M.fns.all Fn.exprOpsDet

mutual
theorem toTFlat_opsDet_eq_of_wf {rs : List Ty} {G : Ctx K (fun _ => Unit)}
    {D : Ctx KL (fun _ => Unit)} {e₁ : Expr K KL rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs} (hwf : Wf G D e₁ e₂) :
    ∀ nv nl, (toTFlat e₁ nv nl).opsDet = e₂.opsDet := by
  cases hwf with
  | let_ hop hk =>
    intro nv nl
    cases hop
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    rw [toTFlat_opsDet_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl]
  | roAddr _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf (hk nv ()) (nv + 1) nl
  | fnAddr _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf (hk nv ()) (nv + 1) nl
  | load _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf (hk nv ()) (nv + 1) nl
  | store _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf hk nv nl
  | call _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | callTable _ _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | callInd _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    exact toTFlat_opsDet_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | stackalloc _ _ _ _ => intro _ _; rfl
  | jnz _ ht he =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    rw [toTFlat_opsDet_eq_of_wf ht nv nl, toTFlat_opsDet_eq_of_wf he nv nl]
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _; rfl
  | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDet, Expr.opsDet]
    rw [toTBlocks_opsDet_eq_of_wfB (hb (Tup.levels sig nl) (Tup.units sig)) nv (nl + sig.length),
      toTFlat_opsDet_eq_of_wf (hk (Tup.levels sig nl) (Tup.units sig)) nv (nl + sig.length)]

theorem toTBlocks_opsDet_eq_of_wfB {rs : List Ty} {G : Ctx K (fun _ => Unit)}
    {D : Ctx KL (fun _ => Unit)} {sig : List (List Ty)} {bs₁ : Blocks K KL rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} (hwfb : WfB G D bs₁ bs₂) :
    ∀ nv nl, (toTBlocks bs₁ nv nl).opsDet = bs₂.opsDet := by
  cases hwfb with
  | nil => intro _ _; rfl
  | cons hb hbs =>
    intro nv nl
    dsimp only [toTBlocks, TBlocks.opsDet, Blocks.opsDet]
    rw [toTFlat_opsDet_eq_of_wf (hb (Tup.levels _ nv) (Tup.units _)) (nv + _) nl,
      toTBlocks_opsDet_eq_of_wfB hbs nv nl]
end

theorem Func.opsDet_eq_expr {as rs : List Ty} {f : Func as rs} (hwf : f.Wf) :
    f.opsDet = (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).opsDet :=
  toTFlat_opsDet_eq_of_wf (hwf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels as 0)
    (Tup.units as)) as.length 0

theorem Fn.opsDet_of_exprOpsDet {fn : Fn} (hwf : fn.Wf) (h : fn.exprOpsDet = true) :
    fn.opsDet = true := by
  rw [Fn.opsDet, Func.opsDet_eq_expr hwf]; exact h

theorem Module.opsDet_of_exprOpsDet {M : Module}
    (hwf : ∀ fn ∈ M.fns, fn.Wf) (h : M.exprOpsDet = true) :
    M.opsDet = true := by
  rw [Module.opsDet, List.all_eq_true]
  intro fn hfn
  exact Fn.opsDet_of_exprOpsDet (hwf fn hfn) (List.all_eq_true.mp h fn hfn)

/-! ## Module Extraction Helpers -/

theorem Module.opsDet_mem {M : Module} (hdet : M.opsDet = true) {fn : Fn} (hfn : fn ∈ M.fns) :
    (reifyFunc fn.body).opsDet = true :=
  List.all_eq_true.mp hdet fn hfn

theorem lookupFn_some {M : Module} {f : Sym} {as bs : List Ty} {body : Func as bs}
    (hlook : lookupFn M f as bs = some body) :
    ∃ fn ∈ M.fns, fn.name = f ∧ ∃ (ha : fn.as = as) (hr : fn.rs = bs),
      ha ▸ hr ▸ fn.body = body := by
  dsimp only [lookupFn] at hlook
  cases hfind : M.fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
      Ty.listBeq fn.rs bs) with
  | none => rw [hfind] at hlook; cases hlook
  | some fn =>
    rw [hfind] at hlook; dsimp only at hlook
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨hnm, ha⟩, hr⟩
    cases h1 : listTyDecEq fn.as as with
    | isFalse _ => rw [h1] at hlook; cases hlook
    | isTrue heq1 =>
      cases h2 : listTyDecEq fn.rs bs with
      | isFalse _ => rw [h1, h2] at hlook; cases hlook
      | isTrue heq2 =>
        rw [h1, h2] at hlook; cases hlook
        exact ⟨fn, List.mem_of_find?_eq_some hfind, hnm, heq1, heq2, rfl⟩

theorem Module.opsDet_lookupFn {M : Module} (hdet : M.opsDet = true)
    {f : Sym} {as bs : List Ty} {body : Func as bs}
    (hlook : lookupFn M f as bs = some body) :
    (reifyFunc body).opsDet = true := by
  obtain ⟨fn, hfn, _, rfl, rfl, rfl⟩ := lookupFn_some hlook
  exact Module.opsDet_mem hdet hfn

theorem fns_opsDet_append {xs ys : List Fn}
    (hx : xs.all Fn.opsDet = true) (hy : ys.all Fn.opsDet = true) :
    (xs ++ ys).all Fn.opsDet = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

theorem fns_exprOpsDet_append {xs ys : List Fn}
    (hx : xs.all Fn.exprOpsDet = true) (hy : ys.all Fn.exprOpsDet = true) :
    (xs ++ ys).all Fn.exprOpsDet = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

/-! ## Unified Core Determinism Check (`opsDetCore`, Allowing `.stackalloc`) -/

mutual
/-- True iff every `OpCode` in `tf : TFlat rs` (including inside `.stackalloc` bodies) satisfies
`NvKit.opCodeIsDet`. -/
def TFlat.opsDetCore {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => opCodeIsDet op.code && k.opsDetCore
  | .roAddr _ k => k.opsDetCore
  | .fnAddr _ k => k.opsDetCore
  | .load _ _ k => k.opsDetCore
  | .store _ _ k => k.opsDetCore
  | .call _ _ _ k _ => k.opsDetCore
  | .callTable _ _ _ _ k => k.opsDetCore
  | .callInd _ _ _ k => k.opsDetCore
  | .stackalloc _ _ _ body k => body.opsDetCore && k.opsDetCore
  | .jnz _ t e => t.opsDetCore && e.opsDetCore
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => bodies.opsDetCore && k.opsDetCore

/-- True iff every `OpCode` in `bs : TBlocks rs sig` satisfies `NvKit.opCodeIsDet`. -/
def TBlocks.opsDetCore {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => b.opsDetCore && bs.opsDetCore
end

def Func.opsDetCore {as rs : List Ty} (f : Func as rs) : Bool :=
  (reifyFunc f).opsDetCore

def Fn.opsDetCore (fn : Fn) : Bool :=
  fn.body.opsDetCore

def Module.opsDetCore (M : Module) : Bool :=
  M.fns.all Fn.opsDetCore

mutual
/-- Direct `Expr` unified determinism check allowing `.stackalloc`. -/
def Expr.opsDetCore {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ op k => opCodeIsDet op.code && (k (Tup.units _)).opsDetCore
  | .roAddr _ k => (k ()).opsDetCore
  | .fnAddr _ k => (k ()).opsDetCore
  | .load _ _ k => (k ()).opsDetCore
  | .store _ _ k => k.opsDetCore
  | .call _ (bs := bs) _ k _ => (k (Tup.units bs)).opsDetCore
  | .callTable _ (bs := bs) _ _ k => (k (Tup.units bs)).opsDetCore
  | .callInd _ (bs := bs) _ k => (k (Tup.units bs)).opsDetCore
  | .stackalloc _ _ (ts := ts) body k =>
      (body () ()).opsDetCore && (k (Tup.units ts)).opsDetCore
  | .jnz _ t e => t.opsDetCore && e.opsDetCore
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group (sig := sig) bodies k =>
      (bodies (Tup.units sig)).opsDetCore && (k (Tup.units sig)).opsDetCore

/-- Direct `Blocks` unified determinism check allowing `.stackalloc`. -/
def Blocks.opsDetCore {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => (b (Tup.units _)).opsDetCore && bs.opsDetCore
end

def Fn.exprOpsDetCore (fn : Fn) : Bool :=
  (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).opsDetCore

def Module.exprOpsDetCore (M : Module) : Bool :=
  M.fns.all Fn.exprOpsDetCore

mutual
theorem toTFlat_opsDetCore_eq_of_wf {rs : List Ty} {G : Ctx K (fun _ => Unit)}
    {D : Ctx KL (fun _ => Unit)} {e₁ : Expr K KL rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs} (hwf : Wf G D e₁ e₂) :
    ∀ nv nl, (toTFlat e₁ nv nl).opsDetCore = e₂.opsDetCore := by
  cases hwf with
  | let_ hop hk =>
    intro nv nl
    cases hop
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    rw [toTFlat_opsDetCore_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl]
  | roAddr _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf (hk nv ()) (nv + 1) nl
  | fnAddr _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf (hk nv ()) (nv + 1) nl
  | load _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf (hk nv ()) (nv + 1) nl
  | store _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf hk nv nl
  | call _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | callTable _ _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | callInd _ _ hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    exact toTFlat_opsDetCore_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | stackalloc _ _ hbody hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    rw [toTFlat_opsDetCore_eq_of_wf (hbody nv () 0 ()) (nv + 1) 1,
      toTFlat_opsDetCore_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl]
  | jnz _ ht he =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    rw [toTFlat_opsDetCore_eq_of_wf ht nv nl, toTFlat_opsDetCore_eq_of_wf he nv nl]
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _; rfl
  | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.opsDetCore, Expr.opsDetCore]
    rw [toTBlocks_opsDetCore_eq_of_wfB (hb (Tup.levels sig nl) (Tup.units sig)) nv
        (nl + sig.length),
      toTFlat_opsDetCore_eq_of_wf (hk (Tup.levels sig nl) (Tup.units sig)) nv (nl + sig.length)]

theorem toTBlocks_opsDetCore_eq_of_wfB {rs : List Ty} {G : Ctx K (fun _ => Unit)}
    {D : Ctx KL (fun _ => Unit)} {sig : List (List Ty)} {bs₁ : Blocks K KL rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} (hwfb : WfB G D bs₁ bs₂) :
    ∀ nv nl, (toTBlocks bs₁ nv nl).opsDetCore = bs₂.opsDetCore := by
  cases hwfb with
  | nil => intro _ _; rfl
  | cons hb hbs =>
    intro nv nl
    dsimp only [toTBlocks, TBlocks.opsDetCore, Blocks.opsDetCore]
    rw [toTFlat_opsDetCore_eq_of_wf (hb (Tup.levels _ nv) (Tup.units _)) (nv + _) nl,
      toTBlocks_opsDetCore_eq_of_wfB hbs nv nl]
end

theorem Func.opsDetCore_eq_expr {as rs : List Ty} {f : Func as rs} (hwf : f.Wf) :
    f.opsDetCore = (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).opsDetCore :=
  toTFlat_opsDetCore_eq_of_wf (hwf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels as 0)
    (Tup.units as)) as.length 0

theorem Fn.opsDetCore_of_exprOpsDetCore {fn : Fn} (hwf : fn.Wf) (h : fn.exprOpsDetCore = true) :
    fn.opsDetCore = true := by
  rw [Fn.opsDetCore, Func.opsDetCore_eq_expr hwf]; exact h

theorem Module.opsDetCore_of_exprOpsDetCore {M : Module}
    (hwf : ∀ fn ∈ M.fns, fn.Wf) (h : M.exprOpsDetCore = true) :
    M.opsDetCore = true := by
  rw [Module.opsDetCore, List.all_eq_true]
  intro fn hfn
  exact Fn.opsDetCore_of_exprOpsDetCore (hwf fn hfn) (List.all_eq_true.mp h fn hfn)

mutual
theorem TFlat.opsDetCore_of_opsDet {rs : List Ty} :
    (tf : TFlat rs) → tf.opsDet = true → tf.opsDetCore = true
  | .let_ op k, h => by
    simp only [TFlat.opsDet, TFlat.opsDetCore, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, TFlat.opsDetCore_of_opsDet k h.2⟩
  | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h | .store _ _ k, h
  | .call _ _ _ k _, h | .callTable _ _ _ _ k, h | .callInd _ _ _ k, h =>
    TFlat.opsDetCore_of_opsDet k h
  | .stackalloc _ _ _ _ _, h => by cases h
  | .jnz _ t e, h => by
    simp only [TFlat.opsDet, TFlat.opsDetCore, Bool.and_eq_true] at h ⊢
    exact ⟨TFlat.opsDetCore_of_opsDet t h.1, TFlat.opsDetCore_of_opsDet e h.2⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => rfl
  | .group bodies k, h => by
    simp only [TFlat.opsDet, TFlat.opsDetCore, Bool.and_eq_true] at h ⊢
    exact ⟨TBlocks.opsDetCore_of_opsDet bodies h.1, TFlat.opsDetCore_of_opsDet k h.2⟩

theorem TBlocks.opsDetCore_of_opsDet {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → bs.opsDet = true → bs.opsDetCore = true
  | _, .nil, _ => rfl
  | _, .cons b bs, h => by
    simp only [TBlocks.opsDet, TBlocks.opsDetCore, Bool.and_eq_true] at h ⊢
    exact ⟨TFlat.opsDetCore_of_opsDet b h.1, TBlocks.opsDetCore_of_opsDet bs h.2⟩
end

theorem Module.opsDetCore_of_opsDet {M : Module} (h : M.opsDet = true) :
    M.opsDetCore = true := by
  rw [Module.opsDetCore, List.all_eq_true]
  intro fn hfn
  exact TFlat.opsDetCore_of_opsDet (reifyFunc fn.body) (List.all_eq_true.mp h fn hfn)

end LeanQbe.T
