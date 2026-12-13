/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VName
public import LeanQbe.T.Examples.LeanKernel.Spec.VLevel

/-!
# Pure 6-Constructor Core Expressions (`LeanKernel/Spec/VExpr`)

Layer 1A pure de Bruijn CIC expression calculus (`0` C0/ISA/`Lean`/`batteries` imports):
- 6-constructor `VExpr` (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`),
- Lifting `liftN`, substitution `inst`, telescope substitution `instList`, level instantiation
  `instL`,
- Scope & level well-formedness (`ClosedN`, `LevelWF`, `WF`),
- Telescope builders (`apps`, `foralls`, `lams`, `bvars`, `getAppFn`, `getAppArgs`, `hasConst`),
- Core lifting/substitution/level-instantiation commutation lemmas (`liftN_zero`, `liftN_liftN_*`,
  `inst_liftN_*`, `liftN_inst_*`, `inst_inst`, `instL_*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Pure 6-constructor de Bruijn CIC expressions. -/
inductive VExpr where
  | bvar (i : Nat)
  | sort (u : VLevel)
  | const (c : VName) (ls : List VLevel)
  | app (f a : VExpr)
  | lam (ty body : VExpr)
  | forallE (ty body : VExpr)
  deriving DecidableEq, Repr

/-- Lift free de Bruijn indices `≥ k` upward by `n`. -/
@[expose] def VExpr.liftN (n : Nat) : VExpr → (k : Nat := 0) → VExpr
  | .bvar i, k => if k ≤ i then .bvar (i + n) else .bvar i
  | .sort u, _ => .sort u
  | .const c ls, _ => .const c ls
  | .app f a, k => .app (f.liftN n k) (a.liftN n k)
  | .lam ty body, k => .lam (ty.liftN n k) (body.liftN n (k + 1))
  | .forallE ty body, k => .forallE (ty.liftN n k) (body.liftN n (k + 1))

/-- Lift all free de Bruijn indices upward by 1. -/
@[expose] def VExpr.lift (e : VExpr) : VExpr :=
  e.liftN 1 0

/-- Substitute `e0` for de Bruijn index `k` and lower indices `> k` by 1. -/
@[expose] def VExpr.inst : VExpr → VExpr → (k : Nat := 0) → VExpr
  | .bvar i, e0, k =>
    if i < k then .bvar i
    else if i = k then e0.liftN k 0
    else .bvar (i - 1)
  | .sort u, _, _ => .sort u
  | .const c ls, _, _ => .const c ls
  | .app f a, e0, k => .app (f.inst e0 k) (a.inst e0 k)
  | .lam ty body, e0, k => .lam (ty.inst e0 k) (body.inst e0 (k + 1))
  | .forallE ty body, e0, k => .forallE (ty.inst e0 k) (body.inst e0 (k + 1))

/-- Instantiate outermost-to-innermost telescope variables `[a_0, ..., a_{n-1}]` where `a_0`
replaces `.bvar (n - 1)` and `a_{n-1}` replaces `.bvar 0`. -/
@[expose] def VExpr.instList (e : VExpr) : List VExpr → VExpr
  | [] => e
  | a :: as => (e.inst a as.length).instList as

/-- Instantiate universe level parameters in `e` using `ls`. -/
@[expose] def VExpr.instL (ls : List VLevel) : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (u.inst ls)
  | .const c us => .const c (us.map (VLevel.inst ls))
  | .app f a => .app (f.instL ls) (a.instL ls)
  | .lam ty body => .lam (ty.instL ls) (body.instL ls)
  | .forallE ty body => .forallE (ty.instL ls) (body.instL ls)

/-- Apply `f` to argument spine `args` left-to-right. -/
@[expose] def VExpr.apps (f : VExpr) (args : List VExpr) : VExpr :=
  args.foldl VExpr.app f

/-- Wrap `body` in nested `forallE` binders with domains `tys` (outermost first). -/
@[expose] def VExpr.foralls (tys : List VExpr) (body : VExpr) : VExpr :=
  tys.foldr VExpr.forallE body

/-- Wrap `body` in nested `lam` binders with domains `tys` (outermost first). -/
@[expose] def VExpr.lams (tys : List VExpr) (body : VExpr) : VExpr :=
  tys.foldr VExpr.lam body

/-- Telescope variable list `[.bvar (off + n - 1), ..., .bvar off]` (outermost first). -/
@[expose] def VExpr.bvars : Nat → (off : Nat := 0) → List VExpr
  | 0, _ => []
  | n + 1, off => .bvar (off + n) :: VExpr.bvars n off

/-- Return the head of an application spine. -/
@[expose] def VExpr.getAppFn : VExpr → VExpr
  | .app f _ => f.getAppFn
  | e => e

/-- Accumulator helper for `VExpr.getAppArgs`. -/
@[expose] def VExpr.getAppArgsAcc : VExpr → List VExpr → List VExpr
  | .app f a, acc => f.getAppArgsAcc (a :: acc)
  | _, acc => acc

/-- Return the argument list of an application spine (outermost first). -/
@[expose] def VExpr.getAppArgs (e : VExpr) : List VExpr :=
  e.getAppArgsAcc []

/-- Check whether any constant satisfying `p` occurs anywhere in `e`. -/
@[expose] def VExpr.hasConst (p : VName → Bool) : VExpr → Bool
  | .bvar _ => false
  | .sort _ => false
  | .const c _ => p c
  | .app f a => f.hasConst p || a.hasConst p
  | .lam ty body => ty.hasConst p || body.hasConst p
  | .forallE ty body => ty.hasConst p || body.hasConst p

/-- Check whether loose bound variable `idx` occurs free in `e`. -/
@[expose] def VExpr.hasBVar : VExpr → Nat → Bool
  | .bvar i, idx => i == idx
  | .sort _, _ => false
  | .const _ _, _ => false
  | .app f a, idx => f.hasBVar idx || a.hasBVar idx
  | .lam ty body, idx => ty.hasBVar idx || body.hasBVar (idx + 1)
  | .forallE ty body, idx => ty.hasBVar idx || body.hasBVar (idx + 1)

/-- De Bruijn scope well-formedness: every free bound variable has index `< n`. -/
@[expose] def VExpr.ClosedN : VExpr → Nat → Prop
  | .bvar i, n => i < n
  | .sort _, _ => True
  | .const _ _, _ => True
  | .app f a, n => f.ClosedN n ∧ a.ClosedN n
  | .lam ty body, n => ty.ClosedN n ∧ body.ClosedN (n + 1)
  | .forallE ty body, n => ty.ClosedN n ∧ body.ClosedN (n + 1)

/-- Universe-level scope well-formedness: every universe parameter index is `< U`. -/
@[expose] def VExpr.LevelWF (U : Nat) : VExpr → Prop
  | .bvar _ => True
  | .sort u => u.WF U
  | .const _ ls => ∀ l ∈ ls, l.WF U
  | .app f a => f.LevelWF U ∧ a.LevelWF U
  | .lam ty body => ty.LevelWF U ∧ body.LevelWF U
  | .forallE ty body => ty.LevelWF U ∧ body.LevelWF U

/-- Combined universe-level and de Bruijn scope well-formedness. -/
@[expose] def VExpr.WF (U n : Nat) (e : VExpr) : Prop :=
  e.LevelWF U ∧ e.ClosedN n

/-- Decidable Boolean mirror of `VExpr.ClosedN`. -/
@[expose] def VExpr.closedNBool : VExpr → Nat → Bool
  | .bvar i, n => decide (i < n)
  | .sort _, _ => true
  | .const _ _, _ => true
  | .app f a, n => f.closedNBool n && a.closedNBool n
  | .lam ty body, n => ty.closedNBool n && body.closedNBool (n + 1)
  | .forallE ty body, n => ty.closedNBool n && body.closedNBool (n + 1)

/-- Decidable Boolean mirror of `VExpr.LevelWF`. -/
@[expose] def VExpr.levelWFBool (U : Nat) : VExpr → Bool
  | .bvar _ => true
  | .sort u => u.wfBool U
  | .const _ ls => ls.all (VLevel.wfBool U)
  | .app f a => f.levelWFBool U && a.levelWFBool U
  | .lam ty body => ty.levelWFBool U && body.levelWFBool U
  | .forallE ty body => ty.levelWFBool U && body.levelWFBool U

/-- Decidable Boolean mirror of `VExpr.WF`. -/
@[expose] def VExpr.wfBool (U n : Nat) (e : VExpr) : Bool :=
  e.levelWFBool U && e.closedNBool n

/-! ## Scope & Well-Formedness Lemmas -/

theorem VExpr.closedNBool_eq_true_iff (e : VExpr) (n : Nat) :
    e.closedNBool n = true ↔ e.ClosedN n := by
  induction e generalizing n with
  | bvar i => simp [closedNBool, ClosedN]
  | sort _ => simp [closedNBool, ClosedN]
  | const _ _ => simp [closedNBool, ClosedN]
  | app f a ihf iha => simp [closedNBool, ClosedN, ihf, iha]
  | lam ty b iht ihb => simp [closedNBool, ClosedN, iht, ihb]
  | forallE ty b iht ihb => simp [closedNBool, ClosedN, iht, ihb]

theorem VExpr.levelWFBool_eq_true_iff (U : Nat) (e : VExpr) :
    e.levelWFBool U = true ↔ e.LevelWF U := by
  induction e with
  | bvar _ => simp [levelWFBool, LevelWF]
  | sort u => simp [levelWFBool, LevelWF, VLevel.wfBool_eq_true_iff]
  | const _ ls => simp [levelWFBool, LevelWF, VLevel.wfBool_eq_true_iff]
  | app f a ihf iha => simp [levelWFBool, LevelWF, ihf, iha]
  | lam ty b iht ihb => simp [levelWFBool, LevelWF, iht, ihb]
  | forallE ty b iht ihb => simp [levelWFBool, LevelWF, iht, ihb]

theorem VExpr.wf_of_wfBool {U n : Nat} {e : VExpr} (h : e.wfBool U n = true) :
    e.WF U n := by
  simp only [wfBool, Bool.and_eq_true] at h
  exact ⟨(levelWFBool_eq_true_iff U e).mp h.1, (closedNBool_eq_true_iff e n).mp h.2⟩

theorem VExpr.closedN_mono {e : VExpr} {n n' : Nat} (h : n ≤ n') (hc : e.ClosedN n) :
    e.ClosedN n' := by
  induction e generalizing n n' with
  | bvar i => exact Nat.lt_of_lt_of_le hc h
  | sort _ => trivial
  | const _ _ => trivial
  | app f a ihf iha => exact ⟨ihf h hc.1, iha h hc.2⟩
  | lam ty b iht ihb => exact ⟨iht h hc.1, ihb (Nat.succ_le_succ h) hc.2⟩
  | forallE ty b iht ihb => exact ⟨iht h hc.1, ihb (Nat.succ_le_succ h) hc.2⟩

theorem VExpr.levelWF_mono {e : VExpr} {U U' : Nat} (h : U ≤ U') (hw : e.LevelWF U) :
    e.LevelWF U' := by
  induction e with
  | bvar _ => trivial
  | sort u => exact VLevel.wf_mono h hw
  | const _ ls => intro l hl; exact VLevel.wf_mono h (hw l hl)
  | app f a ihf iha => exact ⟨ihf hw.1, iha hw.2⟩
  | lam ty b iht ihb => exact ⟨iht hw.1, ihb hw.2⟩
  | forallE ty b iht ihb => exact ⟨iht hw.1, ihb hw.2⟩

theorem VExpr.closedN_liftN {e : VExpr} {n k m : Nat} (hc : e.ClosedN m) :
    (e.liftN n k).ClosedN (m + n) := by
  induction e generalizing k m with
  | bvar i =>
    simp only [liftN]
    split
    · exact Nat.add_lt_add_right hc n
    · exact Nat.lt_of_lt_of_le hc (Nat.le_add_right m n)
  | sort _ => trivial
  | const _ _ => trivial
  | app f a ihf iha => exact ⟨ihf hc.1, iha hc.2⟩
  | lam ty b iht ihb =>
    refine ⟨iht hc.1, ?_⟩
    have hb := ihb (k := k + 1) hc.2
    simpa [Nat.add_right_comm] using hb
  | forallE ty b iht ihb =>
    refine ⟨iht hc.1, ?_⟩
    have hb := ihb (k := k + 1) hc.2
    simpa [Nat.add_right_comm] using hb

theorem VExpr.levelWF_liftN {U n k : Nat} {e : VExpr} (hw : e.LevelWF U) :
    (e.liftN n k).LevelWF U := by
  induction e generalizing k with
  | bvar _ =>
    simp only [liftN]
    split <;> trivial
  | sort _ => exact hw
  | const _ _ => exact hw
  | app f a ihf iha => exact ⟨ihf hw.1, iha hw.2⟩
  | lam ty b iht ihb => exact ⟨iht hw.1, ihb hw.2⟩
  | forallE ty b iht ihb => exact ⟨iht hw.1, ihb hw.2⟩

theorem VExpr.closedN_inst {e e0 : VExpr} {k m : Nat}
    (he : e.ClosedN (m + 1)) (he0 : e0.ClosedN (m - k)) (hk : k ≤ m) :
    (e.inst e0 k).ClosedN m := by
  induction e generalizing k m with
  | bvar i =>
    simp only [inst, ClosedN] at he ⊢
    split
    · next hlt => exact Nat.lt_of_lt_of_le hlt hk
    · split
      · next _ =>
        have h1 : (e0.liftN k 0).ClosedN ((m - k) + k) := closedN_liftN he0
        have heq : (m - k) + k = m := Nat.sub_add_cancel hk
        exact heq ▸ h1
      · next hge hne =>
        have hgt : k < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm hne)
        have : i - 1 < m := by omega
        exact this
  | sort _ => trivial
  | const _ _ => trivial
  | app f a ihf iha => exact ⟨ihf he.1 he0 hk, iha he.2 he0 hk⟩
  | lam ty b iht ihb =>
    refine ⟨iht he.1 he0 hk, ?_⟩
    have hsub : m + 1 - (k + 1) = m - k := by omega
    exact ihb he.2 (hsub ▸ he0) (Nat.succ_le_succ hk)
  | forallE ty b iht ihb =>
    refine ⟨iht he.1 he0 hk, ?_⟩
    have hsub : m + 1 - (k + 1) = m - k := by omega
    exact ihb he.2 (hsub ▸ he0) (Nat.succ_le_succ hk)

theorem VExpr.levelWF_inst {U k : Nat} {e e0 : VExpr}
    (he : e.LevelWF U) (he0 : e0.LevelWF U) : (e.inst e0 k).LevelWF U := by
  induction e generalizing k with
  | bvar i =>
    simp only [inst]
    split
    · trivial
    · split
      · exact levelWF_liftN he0
      · trivial
  | sort _ => exact he
  | const _ _ => exact he
  | app f a ihf iha => exact ⟨ihf he.1, iha he.2⟩
  | lam ty b iht ihb => exact ⟨iht he.1, ihb he.2⟩
  | forallE ty b iht ihb => exact ⟨iht he.1, ihb he.2⟩

theorem VExpr.closedN_instL {ls : List VLevel} {e : VExpr} {n : Nat} (hc : e.ClosedN n) :
    (e.instL ls).ClosedN n := by
  induction e generalizing n with
  | bvar _ => exact hc
  | sort _ => trivial
  | const _ _ => trivial
  | app f a ihf iha => exact ⟨ihf hc.1, iha hc.2⟩
  | lam ty b iht ihb => exact ⟨iht hc.1, ihb hc.2⟩
  | forallE ty b iht ihb => exact ⟨iht hc.1, ihb hc.2⟩

theorem VExpr.levelWF_instL {U : Nat} {ls : List VLevel} (e : VExpr)
    (hls : ∀ l ∈ ls, l.WF U) : (e.instL ls).LevelWF U := by
  induction e with
  | bvar _ => trivial
  | sort u => exact VLevel.inst_wf u hls
  | const _ us =>
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨u, _, rfl⟩ := hl
    exact VLevel.inst_wf u hls
  | app f a ihf iha => exact ⟨ihf, iha⟩
  | lam ty b iht ihb => exact ⟨iht, ihb⟩
  | forallE ty b iht ihb => exact ⟨iht, ihb⟩

theorem VExpr.closedN_apps {f : VExpr} {args : List VExpr} {n : Nat}
    (hf : f.ClosedN n) (hargs : ∀ a ∈ args, a.ClosedN n) :
    (VExpr.apps f args).ClosedN n := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    apply ih (f := .app f a) ⟨hf, hargs a List.mem_cons_self⟩
    intro x hx
    exact hargs x (List.mem_cons_of_mem a hx)

theorem VExpr.levelWF_apps {U : Nat} {f : VExpr} {args : List VExpr}
    (hf : f.LevelWF U) (hargs : ∀ a ∈ args, a.LevelWF U) :
    (VExpr.apps f args).LevelWF U := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    apply ih (f := .app f a) ⟨hf, hargs a List.mem_cons_self⟩
    intro x hx
    exact hargs x (List.mem_cons_of_mem a hx)

theorem VExpr.closedN_bvars {n off m : Nat} (h : off + n ≤ m) :
    ∀ e ∈ VExpr.bvars n off, e.ClosedN m := by
  induction n with
  | zero => intro _ hm; cases hm
  | succ k ih =>
    intro e hm
    simp only [bvars, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [ClosedN]; omega
    · exact ih (by omega) e hm

theorem VExpr.levelWF_bvars (U n off : Nat) :
    ∀ e ∈ VExpr.bvars n off, e.LevelWF U := by
  induction n with
  | zero => intro _ hm; cases hm
  | succ k ih =>
    intro e hm
    simp only [bvars, List.mem_cons] at hm
    rcases hm with rfl | hm
    · trivial
    · exact ih e hm

theorem VExpr.bvars_length (n off : Nat) : (VExpr.bvars n off).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [bvars, ih]

theorem VExpr.closedN_foralls {tys : List VExpr} {body : VExpr} {n : Nat}
    (htys : ∀ (i : Nat) (hi : i < tys.length), tys[i].ClosedN (n + i))
    (hbody : body.ClosedN (n + tys.length)) :
    (VExpr.foralls tys body).ClosedN n := by
  induction tys generalizing n with
  | nil => exact hbody
  | cons ty rest ih =>
    refine ⟨htys 0 (Nat.zero_lt_succ _), ?_⟩
    apply ih
    · intro i hi
      have h := htys (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hbody

theorem VExpr.closedN_lams {tys : List VExpr} {body : VExpr} {n : Nat}
    (htys : ∀ (i : Nat) (hi : i < tys.length), tys[i].ClosedN (n + i))
    (hbody : body.ClosedN (n + tys.length)) :
    (VExpr.lams tys body).ClosedN n := by
  induction tys generalizing n with
  | nil => exact hbody
  | cons ty rest ih =>
    refine ⟨htys 0 (Nat.zero_lt_succ _), ?_⟩
    apply ih
    · intro i hi
      have h := htys (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hbody

theorem VExpr.levelWF_foralls {U : Nat} {tys : List VExpr} {body : VExpr}
    (htys : ∀ ty ∈ tys, ty.LevelWF U) (hbody : body.LevelWF U) :
    (VExpr.foralls tys body).LevelWF U := by
  induction tys with
  | nil => exact hbody
  | cons ty rest ih =>
    exact ⟨htys ty List.mem_cons_self, ih fun x hx => htys x (List.mem_cons_of_mem _ hx)⟩

theorem VExpr.levelWF_lams {U : Nat} {tys : List VExpr} {body : VExpr}
    (htys : ∀ ty ∈ tys, ty.LevelWF U) (hbody : body.LevelWF U) :
    (VExpr.lams tys body).LevelWF U := by
  induction tys with
  | nil => exact hbody
  | cons ty rest ih =>
    exact ⟨htys ty List.mem_cons_self, ih fun x hx => htys x (List.mem_cons_of_mem _ hx)⟩

/-! ## Core Lifting, Substitution, & Level-Instantiation Commutation Lemmas -/

theorem VExpr.liftN_zero (e : VExpr) (k : Nat) : e.liftN 0 k = e := by
  induction e generalizing k with
  | bvar i => simp [liftN]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftN, ihf, iha]
  | lam ty b iht ihb => simp [liftN, iht, ihb]
  | forallE ty b iht ihb => simp [liftN, iht, ihb]

theorem VExpr.liftN_closed {e : VExpr} {n k : Nat} (hc : e.ClosedN k) :
    e.liftN n k = e := by
  induction e generalizing k with
  | bvar i =>
    simp only [ClosedN] at hc
    simp [liftN, Nat.not_le_of_gt hc]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftN, ihf hc.1, iha hc.2]
  | lam ty b iht ihb => simp [liftN, iht hc.1, ihb hc.2]
  | forallE ty b iht ihb => simp [liftN, iht hc.1, ihb hc.2]

theorem VExpr.inst_closed {e e0 : VExpr} {k : Nat} (hc : e.ClosedN k) :
    e.inst e0 k = e := by
  induction e generalizing k with
  | bvar i =>
    simp only [ClosedN] at hc
    simp [inst, hc]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [inst, ihf hc.1, iha hc.2]
  | lam ty b iht ihb => simp [inst, iht hc.1, ihb hc.2]
  | forallE ty b iht ihb => simp [inst, iht hc.1, ihb hc.2]

theorem VExpr.liftN_liftN_add (e : VExpr) (n1 n2 k1 k2 : Nat)
    (h1 : k1 ≤ k2) (h2 : k2 ≤ k1 + n1) :
    (e.liftN n1 k1).liftN n2 k2 = e.liftN (n1 + n2) k1 := by
  induction e generalizing k1 k2 with
  | bvar i =>
    simp only [liftN]
    split
    · next hki =>
      have hk2 : k2 ≤ i + n1 := by omega
      simp [liftN, hk2, Nat.add_assoc]
    · next hlt =>
      have hk2 : ¬ (k2 ≤ i) := by omega
      simp [liftN, hk2]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftN, ihf k1 k2 h1 h2, iha k1 k2 h1 h2]
  | lam ty b iht ihb =>
    simp [liftN, iht k1 k2 h1 h2, ihb (k1 + 1) (k2 + 1) (by omega) (by omega)]
  | forallE ty b iht ihb =>
    simp [liftN, iht k1 k2 h1 h2, ihb (k1 + 1) (k2 + 1) (by omega) (by omega)]

theorem VExpr.liftN_liftN_same (e : VExpr) (n1 n2 k : Nat) :
    (e.liftN n1 k).liftN n2 k = e.liftN (n1 + n2) k :=
  liftN_liftN_add e n1 n2 k k (Nat.le_refl k) (Nat.le_add_right k n1)

theorem VExpr.liftN_liftN_comm (e : VExpr) (n1 n2 k1 k2 : Nat) (h : k1 ≤ k2) :
    (e.liftN n1 k1).liftN n2 (k2 + n1) = (e.liftN n2 k2).liftN n1 k1 := by
  induction e generalizing k1 k2 with
  | bvar i =>
    by_cases h1 : k1 ≤ i
    · by_cases h2 : k2 ≤ i
      · have h3 : k2 + n1 ≤ i + n1 := by omega
        have h4 : k1 ≤ i + n2 := by omega
        simp [liftN, h1, h2, h3, h4, Nat.add_right_comm]
      · have h3 : ¬ (k2 + n1 ≤ i + n1) := by omega
        simp [liftN, h1, h2, h3]
    · have h2 : ¬ (k2 ≤ i) := by omega
      have h3 : ¬ (k2 + n1 ≤ i) := by omega
      simp [liftN, h1, h2, h3]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftN, ihf k1 k2 h, iha k1 k2 h]
  | lam ty b iht ihb =>
    have hsucc : k2 + 1 + n1 = k2 + n1 + 1 := by omega
    simp only [liftN, iht k1 k2 h]
    rw [← hsucc, ihb (k1 + 1) (k2 + 1) (Nat.succ_le_succ h)]
  | forallE ty b iht ihb =>
    have hsucc : k2 + 1 + n1 = k2 + n1 + 1 := by omega
    simp only [liftN, iht k1 k2 h]
    rw [← hsucc, ihb (k1 + 1) (k2 + 1) (Nat.succ_le_succ h)]

theorem VExpr.inst_liftN_ge (e e0 : VExpr) (n k j : Nat)
    (h1 : k ≤ j) (h2 : j ≤ k + n) :
    (e.liftN (n + 1) k).inst e0 j = e.liftN n k := by
  induction e generalizing k j with
  | bvar i =>
    simp only [liftN]
    by_cases hki : k ≤ i
    · have hgt : j < i + (n + 1) := by omega
      have hnl : ¬ (i + (n + 1) < j) := by omega
      have hne : i + (n + 1) ≠ j := by omega
      simp [hki, inst, hnl, hne]
    · have hlt : i < j := by omega
      simp [hki, inst, hlt]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftN, inst, ihf k j h1 h2, iha k j h1 h2]
  | lam ty b iht ihb =>
    simp [liftN, inst, iht k j h1 h2, ihb (k + 1) (j + 1) (by omega) (by omega)]
  | forallE ty b iht ihb =>
    simp [liftN, inst, iht k j h1 h2, ihb (k + 1) (j + 1) (by omega) (by omega)]

theorem VExpr.inst_liftN (e e0 : VExpr) (k : Nat) :
    (e.liftN 1 k).inst e0 k = e := by
  have h := inst_liftN_ge e e0 0 k k (Nat.le_refl k) (Nat.le_refl k)
  simpa [liftN_zero] using h

theorem VExpr.liftN_inst_le (e e0 : VExpr) (n j k : Nat) (h : j ≤ k) :
    (e.inst e0 j).liftN n k = (e.liftN n (k + 1)).inst (e0.liftN n (k - j)) j := by
  induction e generalizing j k with
  | bvar i =>
    by_cases hij : i < j
    · have h1 : ¬ (k ≤ i) := by omega
      have h2 : ¬ (k + 1 ≤ i) := by omega
      simp [inst, liftN, hij, h1, h2]
    · by_cases heq : i = j
      · subst heq
        have h2 : ¬ (k + 1 ≤ i) := by omega
        simp only [inst, liftN, Nat.lt_irrefl, ↓reduceIte, h2]
        have hcomm := liftN_liftN_comm e0 i n 0 (k - i) (Nat.zero_le _)
        have hadd : k - i + i = k := Nat.sub_add_cancel h
        rw [hadd] at hcomm
        exact hcomm
      · by_cases hki : k + 1 ≤ i
        · have h1 : k ≤ i - 1 := by omega
          have h2 : ¬ (i + n < j) := by omega
          have h3 : i + n ≠ j := by omega
          have h4 : i - 1 + n = i + n - 1 := by omega
          simp [inst, liftN, hij, heq, hki, h1, h2, h3, h4]
        · have h1 : ¬ (k ≤ i - 1) := by omega
          simp [inst, liftN, hij, heq, hki, h1]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [inst, liftN, ihf j k h, iha j k h]
  | lam ty b iht ihb =>
    have hsub : k + 1 - (j + 1) = k - j := by omega
    simp only [inst, liftN, iht j k h]
    rw [ihb (j + 1) (k + 1) (Nat.succ_le_succ h), hsub]
  | forallE ty b iht ihb =>
    have hsub : k + 1 - (j + 1) = k - j := by omega
    simp only [inst, liftN, iht j k h]
    rw [ihb (j + 1) (k + 1) (Nat.succ_le_succ h), hsub]

theorem VExpr.liftN_inst_ge (e e0 : VExpr) (n k j : Nat) (h : k ≤ j) :
    (e.inst e0 j).liftN n k = (e.liftN n k).inst e0 (j + n) := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hik : i < k
    · have h1 : ¬ (k ≤ i) := by omega
      have h2 : i < j := by omega
      have h3 : i < j + n := by omega
      simp [inst, liftN, h1, h2, h3]
    · have hki : k ≤ i := Nat.le_of_not_lt hik
      by_cases hij : i < j
      · have h1 : i + n < j + n := by omega
        simp [inst, liftN, hki, hij, h1]
      · by_cases heq : i = j
        · subst heq
          simp only [inst, liftN, Nat.lt_irrefl, ↓reduceIte, hki]
          exact liftN_liftN_add e0 i n 0 k (Nat.zero_le k) (by omega)
        · have h1 : k ≤ i - 1 := by omega
          have h2 : ¬ (i + n < j + n) := by omega
          have h4 : i - 1 + n = i + n - 1 := by omega
          simp [inst, liftN, hki, hij, heq, h1, h2, h4]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [inst, liftN, ihf k j h, iha k j h]
  | lam ty b iht ihb =>
    have hsucc : j + 1 + n = j + n + 1 := by omega
    simp only [inst, liftN, iht k j h]
    rw [ihb (k + 1) (j + 1) (Nat.succ_le_succ h), hsucc]
  | forallE ty b iht ihb =>
    have hsucc : j + 1 + n = j + n + 1 := by omega
    simp only [inst, liftN, iht k j h]
    rw [ihb (k + 1) (j + 1) (Nat.succ_le_succ h), hsucc]

theorem VExpr.inst_liftN_le (e e0 : VExpr) (j k : Nat) (h : j ≤ k) :
    (e.liftN j 0).inst e0 k = (e.inst e0 (k - j)).liftN j 0 := by
  have h1 := liftN_inst_ge e e0 j 0 (k - j) (Nat.zero_le _)
  have hadd : k - j + j = k := Nat.sub_add_cancel h
  rw [hadd] at h1
  exact h1.symm

theorem VExpr.inst_inst (e e1 e2 : VExpr) (j k : Nat) (h : j ≤ k) :
    (e.inst e1 j).inst e2 k = (e.inst e2 (k + 1)).inst (e1.inst e2 (k - j)) j := by
  induction e generalizing j k with
  | bvar i =>
    by_cases hij : i < j
    · have h1 : i < k := by omega
      have h2 : i < k + 1 := by omega
      simp [inst, hij, h1, h2]
    · by_cases heq : i = j
      · subst heq
        have h1 : i < k + 1 := by omega
        simp only [inst, Nat.lt_irrefl, ↓reduceIte, h1]
        exact inst_liftN_le e1 e2 i k h
      · by_cases hik : i < k + 1
        · have h1 : i - 1 < k := by omega
          simp [inst, hij, heq, hik, h1]
        · by_cases heqk : i = k + 1
          · subst heqk
            have h2 : k + 1 - 1 = k := by omega
            simp only [inst, hij, heq, hik, h2, Nat.lt_irrefl, ↓reduceIte]
            exact (inst_liftN_ge e2 (e1.inst e2 (k - j)) k 0 j (Nat.zero_le j) (by omega)).symm
          · have h1 : ¬ (i - 1 < k) := by omega
            have h2 : i - 1 ≠ k := by omega
            have h3 : ¬ (i - 1 < j) := by omega
            have h4 : i - 1 ≠ j := by omega
            simp [inst, hij, heq, hik, heqk, h1, h2, h3, h4]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [inst, ihf j k h, iha j k h]
  | lam ty b iht ihb =>
    have hsub : k + 1 - (j + 1) = k - j := by omega
    simp only [inst, iht j k h]
    rw [ihb (j + 1) (k + 1) (Nat.succ_le_succ h), hsub]
  | forallE ty b iht ihb =>
    have hsub : k + 1 - (j + 1) = k - j := by omega
    simp only [inst, iht j k h]
    rw [ihb (j + 1) (k + 1) (Nat.succ_le_succ h), hsub]

theorem VExpr.instL_liftN (ls : List VLevel) (e : VExpr) (n k : Nat) :
    (e.liftN n k).instL ls = (e.instL ls).liftN n k := by
  induction e generalizing k with
  | bvar i =>
    simp only [liftN, instL]
    split <;> rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftN, instL, ihf, iha]
  | lam ty b iht ihb => simp [liftN, instL, iht, ihb]
  | forallE ty b iht ihb => simp [liftN, instL, iht, ihb]

theorem VExpr.instL_inst (ls : List VLevel) (e e0 : VExpr) (k : Nat) :
    (e.inst e0 k).instL ls = (e.instL ls).inst (e0.instL ls) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [inst, instL]
    split
    · rfl
    · split
      · exact instL_liftN ls e0 k 0
      · rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [inst, instL, ihf, iha]
  | lam ty b iht ihb => simp [inst, instL, iht, ihb]
  | forallE ty b iht ihb => simp [inst, instL, iht, ihb]

theorem VExpr.instL_instL (ls1 ls2 : List VLevel) (e : VExpr) :
    (e.instL ls1).instL ls2 = e.instL (ls1.map (VLevel.inst ls2)) := by
  induction e with
  | bvar _ => rfl
  | sort u => simp [instL, VLevel.inst_comp]
  | const c us =>
    simp only [instL, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact VLevel.inst_comp u ls1 ls2
  | app f a ihf iha => simp [instL, ihf, iha]
  | lam ty b iht ihb => simp [instL, iht, ihb]
  | forallE ty b iht ihb => simp [instL, iht, ihb]

theorem VExpr.instL_id {U : Nat} {e : VExpr} (hw : e.LevelWF U) :
    e.instL (VLevel.params U) = e := by
  induction e with
  | bvar _ => rfl
  | sort u => simp [instL, VLevel.inst_id hw]
  | const c us =>
    simp only [instL]
    congr 1
    induction us with
    | nil => rfl
    | cons u rest ih =>
      simp only [List.map_cons, VLevel.inst_id (hw u List.mem_cons_self)]
      congr 1
      exact ih fun x hx => hw x (List.mem_cons_of_mem u hx)
  | app f a ihf iha => simp [instL, ihf hw.1, iha hw.2]
  | lam ty b iht ihb => simp [instL, iht hw.1, ihb hw.2]
  | forallE ty b iht ihb => simp [instL, iht hw.1, ihb hw.2]

theorem VExpr.instL_apps (ls : List VLevel) (f : VExpr) (args : List VExpr) :
    (VExpr.apps f args).instL ls = VExpr.apps (f.instL ls) (args.map (VExpr.instL ls)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [apps, List.foldl_cons, List.map_cons]
    exact ih (.app f a)

theorem VExpr.liftN_apps (n k : Nat) (f : VExpr) (args : List VExpr) :
    (VExpr.apps f args).liftN n k = VExpr.apps (f.liftN n k) (args.map (fun a => a.liftN n k)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [apps, List.foldl_cons, List.map_cons]
    exact ih (.app f a)

theorem VExpr.inst_apps (e0 : VExpr) (k : Nat) (f : VExpr) (args : List VExpr) :
    (VExpr.apps f args).inst e0 k = VExpr.apps (f.inst e0 k) (args.map (fun a => a.inst e0 k)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [apps, List.foldl_cons, List.map_cons]
    exact ih (.app f a)

theorem VExpr.apps_append (f : VExpr) (as bs : List VExpr) :
    VExpr.apps f (as ++ bs) = VExpr.apps (VExpr.apps f as) bs := by
  simp [apps, List.foldl_append]

theorem VExpr.foralls_append (as bs : List VExpr) (body : VExpr) :
    VExpr.foralls (as ++ bs) body = VExpr.foralls as (VExpr.foralls bs body) := by
  simp [foralls, List.foldr_append]

theorem VExpr.lams_append (as bs : List VExpr) (body : VExpr) :
    VExpr.lams (as ++ bs) body = VExpr.lams as (VExpr.lams bs body) := by
  simp [lams, List.foldr_append]

theorem VExpr.closedN_instList {e : VExpr} {es : List VExpr} {m : Nat}
    (he : e.ClosedN (m + es.length)) (hes : ∀ a ∈ es, a.ClosedN m) :
    (e.instList es).ClosedN m := by
  induction es generalizing e with
  | nil => exact he
  | cons a as ih =>
    apply ih
    · have h1 : (e.inst a as.length).ClosedN (m + as.length) := by
        apply closedN_inst (k := as.length) (m := m + as.length)
        · simpa [Nat.add_assoc, Nat.add_comm 1] using he
        · rw [Nat.add_sub_cancel]
          exact hes a List.mem_cons_self
        · exact Nat.le_add_left as.length m
      exact h1
    · intro x hx
      exact hes x (List.mem_cons_of_mem a hx)

theorem VExpr.levelWF_instList {U : Nat} {e : VExpr} {es : List VExpr}
    (he : e.LevelWF U) (hes : ∀ a ∈ es, a.LevelWF U) :
    (e.instList es).LevelWF U := by
  induction es generalizing e with
  | nil => exact he
  | cons a as ih =>
    apply ih (levelWF_inst he (hes a List.mem_cons_self))
    intro x hx
    exact hes x (List.mem_cons_of_mem a hx)

end

end LeanQbe.T.Examples.LeanKernel.Spec
