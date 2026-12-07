/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.P
public import LeanQbe.T.LeanLCNF.Sem.RcCheck
public import LeanQbe.T.LeanLCNF.LExprSem
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import Lean.Elab.Tactic

/-!
# Shared `LeanLCNF.Sem` `[scoped grind]` Pack & `LM` Stepping Tactic (`Sem.GrindAttr`)

Common semantic automation prelude imported across `Sem/Perceus*` and `Sem/LowerSound*`:
1. Re-exports `Runtime.Proofs.Lib.GrindAttr` (`withRc_*`, `PreservesMeta`, `bv_omega`, `flist`,
   `BitVec` scaling rules).
2. `[scoped grind =]` / `[scoped grind →]` packs for `PValEnv`, `PJEnv`, `RcCtx`, `RcVar`, `LcTy`,
   `Option.bind`, `List.mem_set`, and tagged-fixnum `BitVec 64` identities.
3. Exact `LM` bind reduction rules (`sem_fresh_bind_run`, `sem_freshVar_bind_run`,
   `sem_lm_bind_run`, `sem_lm_pure_run`) and the `lm_step` tactic.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Frontend.C0

public section

/-! ## 1. `PValEnv` & `PJEnv` `[scoped grind =]` Pack -/

@[scoped grind =] theorem pValEnv_empty_apply (x : Nat) :
    PValEnv.empty x = none := rfl

@[scoped grind =] theorem pValEnv_set_self (ρ : PValEnv) (x : Nat) (v : PVal) :
    (ρ.set x v) x = some v := by
  simp [PValEnv.set]

@[scoped grind =] theorem pValEnv_set_ne (ρ : PValEnv) {x y : Nat} (hne : y ≠ x) (v : PVal) :
    (ρ.set x v) y = ρ y := by
  simp [PValEnv.set, hne]

@[scoped grind =] theorem pValEnv_evalArg_erased (ρ : PValEnv) :
    ρ.evalArg .erased = some .erased := rfl

@[scoped grind =] theorem pValEnv_evalArg_var (ρ : PValEnv) (x : Nat) :
    ρ.evalArg (.var x) = ρ x := rfl

@[scoped grind =] theorem pJEnv_empty_apply (j : Nat) (vs : List PVal) :
    PJEnv.empty j vs = False := rfl

@[scoped grind =] theorem pJEnv_set_self (J : PJEnv) (j : Nat) (Jj : List PVal → Prop) :
    (J.set j Jj) j = Jj := by
  simp [PJEnv.set]

@[scoped grind =] theorem pJEnv_set_ne (J : PJEnv) {j i : Nat} (hne : i ≠ j)
    (Jj : List PVal → Prop) :
    (J.set j Jj) i = J i := by
  simp [PJEnv.set, hne]

/-! ## 2. `RcCtx` & `RcVar` `[scoped grind]` Pack -/

@[scoped grind =] theorem rcCtx_get?_empty (x : Nat) :
    ({} : RcCtx).get? x = none := rfl

@[scoped grind =] theorem rcCtx_put_sharedPreds (ctx : RcCtx) (v : RcVar) :
    (ctx.put v).sharedPreds = ctx.sharedPreds := rfl

@[scoped grind =] theorem rcCtx_invalidateChildren_sharedPreds (ctx : RcCtx) (p : Nat) :
    (ctx.invalidateChildren p).sharedPreds =
      ctx.sharedPreds.filter fun (_, tgt) => tgt != p := rfl

@[scoped grind →] theorem rcVar_isLive_of_noRc {v : RcVar} (h : v.noRc = true) :
    v.isLive = true := by
  simp [RcVar.isLive, h]

@[scoped grind →] theorem rcVar_isLive_of_persistent {v : RcVar} (h : v.persistent = true) :
    v.isLive = true := by
  simp [RcVar.isLive, h]

@[scoped grind →] theorem rcVar_isLive_of_owned {v : RcVar} (h : 0 < v.owned) :
    v.isLive = true := by
  simp [RcVar.isLive, h]

@[scoped grind →] theorem rcVar_isLive_of_borrowed {v : RcVar} (h : v.borrowed = true) :
    v.isLive = true := by
  simp [RcVar.isLive, h]

@[scoped grind →] theorem rcVar_isLive_of_resetTok {v : RcVar} (h : v.resetTok = true) :
    v.isLive = true := by
  simp [RcVar.isLive, h]

/-! ## 3. `LcTy`, `Option`, `List`, and Tagged-Word Helpers -/

@[scoped grind =] theorem lcTy_toTTy_eq (t : LcTy) :
    t.toTTy = .bits t.width := rfl

@[scoped grind →] theorem lcTy_width_eq_64_of_not_isScalar {t : LcTy}
    (h : t.isScalar = false) : t.width = 64 := by
  cases t <;> simp [LcTy.isScalar, LcTy.width] at h ⊢

@[scoped grind →] theorem lcTy_width_eq_64_of_bang_isScalar {t : LcTy}
    (h : (!t.isScalar) = true) : t.width = 64 := by
  cases t <;> simp [LcTy.isScalar, LcTy.width] at h ⊢

theorem lcTy_width_le_64 (t : LcTy) : t.width ≤ 64 := by
  cases t <;> decide

@[scoped grind =] theorem opt_bind_some_left {α β : Type} (x : α) (f : α → Option β) :
    (some x).bind f = f x := rfl

@[scoped grind =] theorem opt_bind_none_left {α β : Type} (f : α → Option β) :
    (none : Option α).bind f = none := rfl

@[scoped grind →] theorem bv64_and1_eq_zero_of_mod2 {p : BitVec 64} (h : p.toNat % 2 = 0) :
    p &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  simp only [BitVec.toNat_and, h1, h0]
  have hband := Nat.and_one_is_mod p.toNat
  omega

@[scoped grind →] theorem bv64_and1_eq_zero_of_mod8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    p &&& 1#64 = 0#64 :=
  bv64_and1_eq_zero_of_mod2 (by omega)

@[scoped grind =] theorem bv64_tagged_and1_of_nat (n : Nat) :
    (BitVec.ofNat 64 (2 * n + 1) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 = 1 from by decide, Nat.and_one_is_mod]
  omega

theorem bv64_tagged_and1_ne_zero (n : Nat) :
    (BitVec.ofNat 64 (2 * n + 1) &&& 1#64) ≠ 0#64 := by
  rw [bv64_tagged_and1_of_nat]
  decide

@[scoped grind =] theorem bv64_tagged_shr1_toNat {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1) >>> 1).toNat = n := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  omega

/-! ## 4. `LM` Monad Stepping Equations & `lm_step` Tactic -/

theorem sem_lm_pure_run {α : Type} (a : α) (n : Nat) {r : α × Nat} :
    (pure a : LM α).run n = .ok r ↔ a = r.1 ∧ n = r.2 := by
  rcases r with ⟨a', n'⟩
  simp [Pure.pure, StateT.pure, Except.pure, StateT.run]

theorem sem_lm_fresh_run (n : Nat) {r : Nat × Nat} :
    LeanLCNF.fresh.run n = .ok r ↔ n = r.1 ∧ n + 1 = r.2 := by
  rcases r with ⟨a', n'⟩
  simp [LeanLCNF.fresh, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run,
    Pure.pure, Except.pure]

theorem sem_lm_freshVar_run (t : Ty) (n : Nat) {r : LVar × Nat} :
    (LeanLCNF.freshVar t).run n = .ok r ↔
      { id := n, name := "", ty := t } = r.1 ∧ n + 1 = r.2 := by
  rcases r with ⟨v', n'⟩
  simp [LeanLCNF.freshVar, LeanLCNF.fresh, Bind.bind, StateT.bind, Except.bind,
    Pure.pure, StateT.pure, Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run]

theorem sem_lm_bind_run {α β : Type} (m : LM α) (f : α → LM β) (n : Nat) {r : β × Nat} :
    (m >>= f).run n = .ok r ↔ ∃ a n1, m.run n = .ok (a, n1) ∧ (f a).run n1 = .ok r := by
  show (Except.bind (m.run n) (fun x => (f x.1).run x.2) = .ok r) ↔ _
  cases hm : m.run n with
  | error e => simp [Except.bind]
  | ok p =>
    rcases p with ⟨a, n1⟩
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, n1, ⟨rfl, rfl⟩, h⟩,
      fun ⟨a', n1', h1, h2⟩ => by cases h1.1; cases h1.2; exact h2⟩

theorem sem_pure_bind_run {α β : Type} (a : α) (f : α → LM β) (n : Nat) {r : β × Nat} :
    ((pure a : LM α) >>= f).run n = .ok r ↔ (f a).run n = .ok r := Iff.rfl

theorem sem_fresh_bind_run {β : Type} (f : Nat → LM β) (n : Nat) {r : β × Nat} :
    (LeanLCNF.fresh >>= f).run n = .ok r ↔ (f n).run (n + 1) = .ok r := Iff.rfl

theorem sem_freshVar_bind_run {β : Type} (t : Ty) (f : LVar → LM β) (n : Nat) {r : β × Nat} :
    (LeanLCNF.freshVar t >>= f).run n = .ok r ↔
      (f { id := n, name := "", ty := t }).run (n + 1) = .ok r := by
  simp [LeanLCNF.freshVar, LeanLCNF.fresh, Bind.bind, StateT.bind, Except.bind,
    Pure.pure, StateT.pure, Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run]

theorem sem_lm_bind_pure_run {α β : Type} (m : LM α) (g : α → β) (n : Nat) {b : β} {n' : Nat} :
    (m >>= fun x => pure (g x)).run n = .ok (b, n') ↔
      ∃ a, m.run n = .ok (a, n') ∧ g a = b := by
  rw [sem_lm_bind_run]
  constructor
  · rintro ⟨a, n1, ha, hp⟩
    rw [sem_lm_pure_run] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, n', ha, (sem_lm_pure_run (g a) n').mpr ⟨hb, rfl⟩⟩

/-- Simplify `fresh`/`freshVar`/`pure` chains in an `LM` run hypothesis. -/
syntax "lm_step" " at " ident : tactic

/-- Peel leading `fresh`/`freshVar`/`pure` binds then destruct `(m >>= f).run = .ok _`, keeping
the remaining continuation in the same hypothesis `h`. -/
syntax "lm_bind " ident " => " ident ppSpace ident ppSpace ident : tactic

/-- Peel leading `fresh`/`freshVar`/`pure` binds then destruct `(m >>= fun x => pure (g x)).run =
.ok (e, n')`, substituting `e := g a` when `e` is a variable. -/
syntax "lm_bind_pure " ident " => " ident ppSpace ident : tactic

/-- Simplify `(pure e).run n = .ok (ek, n')`, substituting `ek := e` when `ek` is an `FVar`. -/
syntax "lm_pure " ident : tactic

macro_rules
  | `(tactic| lm_step at $h:ident) =>
    `(tactic|
      simp only [sem_freshVar_bind_run, sem_fresh_bind_run, sem_pure_bind_run,
        sem_lm_pure_run, sem_lm_fresh_run, sem_lm_freshVar_run] at $h:ident)

elab_rules : tactic
  | `(tactic| lm_bind $h:ident => $a:ident $n1:ident $ha:ident) => do
    Lean.Elab.Tactic.evalTactic
      (← `(tactic|
        try simp only [sem_freshVar_bind_run, sem_fresh_bind_run, sem_pure_bind_run] at $h:ident))
    Lean.Elab.Tactic.evalTactic (← `(tactic| rw [sem_lm_bind_run] at $h:ident))
    let g ← Lean.Elab.Tactic.getMainGoal
    let g' ← g.withContext do
      let decl ← Lean.Meta.getLocalDeclFromUserName h.getId
      let #[sg1] ← g.cases decl.fvarId #[{ varNames := [a.getId, h.getId] }]
        | throwError "lm_bind: expected ∃ a, ..."
      let #[sg2] ← sg1.mvarId.cases sg1.fields[1]!.fvarId! #[{ varNames := [n1.getId, h.getId] }]
        | throwError "lm_bind: expected ∃ n1, ..."
      let #[sg3] ← sg2.mvarId.cases sg2.fields[1]!.fvarId! #[{ varNames := [ha.getId, h.getId] }]
        | throwError "lm_bind: expected _ ∧ _"
      pure sg3.mvarId
    Lean.Elab.Tactic.replaceMainGoal [g']
  | `(tactic| lm_bind_pure $h:ident => $a:ident $ha:ident) => do
    Lean.Elab.Tactic.evalTactic
      (← `(tactic|
        try simp only [sem_freshVar_bind_run, sem_fresh_bind_run, sem_pure_bind_run] at $h:ident))
    Lean.Elab.Tactic.evalTactic (← `(tactic| rw [sem_lm_bind_pure_run] at $h:ident))
    let g ← Lean.Elab.Tactic.getMainGoal
    let g' ← g.withContext do
      let decl ← Lean.Meta.getLocalDeclFromUserName h.getId
      let #[sg1] ← g.cases decl.fvarId #[{ varNames := [a.getId, h.getId] }]
        | throwError "lm_bind_pure: expected ∃ a, ..."
      let #[sg2] ← sg1.mvarId.cases sg1.fields[1]!.fvarId! #[{ varNames := [ha.getId, h.getId] }]
        | throwError "lm_bind_pure: expected _ ∧ _"
      let eqFvar := sg2.fields[1]!.fvarId!
      match ← Lean.observing? (Lean.Meta.subst sg2.mvarId eqFvar) with
      | some m' => pure m'
      | none => pure sg2.mvarId
    Lean.Elab.Tactic.replaceMainGoal [g']
  | `(tactic| lm_pure $h:ident) => do
    Lean.Elab.Tactic.evalTactic (← `(tactic| rw [sem_lm_pure_run] at $h:ident))
    let g ← Lean.Elab.Tactic.getMainGoal
    let g' ← g.withContext do
      let decl ← Lean.Meta.getLocalDeclFromUserName h.getId
      let #[sg] ← g.cases decl.fvarId #[{ varNames := [h.getId, `_lm_n_eq] }]
        | throwError "lm_pure: expected _ ∧ _"
      let valEq := sg.fields[0]!.fvarId!
      match ← Lean.observing? (Lean.Meta.subst sg.mvarId valEq) with
      | some m' => pure m'
      | none => pure sg.mvarId
    Lean.Elab.Tactic.replaceMainGoal [g']

end

end LeanQbe.T.LeanLCNF.Sem
