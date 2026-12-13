/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.P
public import LeanQbe.T.LeanLCNF.Sem.RcCheck
public import LeanQbe.T.LeanLCNF.Lower1
public import LeanQbe.T.LeanLCNF.LExprSem
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import Lean.Elab.Tactic

/-!
# Shared `LeanLCNF.Sem` `[scoped grind]` Pack & `LM` Stepping Tactic (`Sem.GrindAttr`)

Common semantic automation prelude imported across `Sem/Perceus*` and `Sem/LowerSound*`:
1. Re-exports `Runtime.Proofs.Lib.GrindAttr` (`withRc_*`, `PreservesMeta`, `wnf_omega`, `flist`,
   `BitVec` scaling rules).
2. `[scoped grind =]` / `[scoped grind →]` packs for `PValEnv`, `PJEnv`, `VEnv`, `JEnv`, `LCtx`,
   `RcCtx.{get?_mem,put_mem_iff,put_get?}`, `RcVar`, `LcTy`, `Nodup` uniqueness,
   `Option.bind`/`ite`/`Except.bind`, `splitDot_inj`, and tagged-fixnum `BitVec 64` identities.
3. Exact `LM` bind reduction rules (`sem_fresh_bind_run`, `sem_freshVar_bind_run`,
   `sem_lm_bind_run`, `sem_lm_pure_run`) and the `lm_step`/`lm_bind`/`lm_bind_pure`/`lm_pure`
   tactics.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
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

@[scoped grind =] theorem pValEnv_evalArgs_nil (ρ : PValEnv) :
    ρ.evalArgs [] = some [] := rfl

@[scoped grind =] theorem pValEnv_evalArgs_cons (ρ : PValEnv) (a : LcArg) (as : List LcArg) :
    ρ.evalArgs (a :: as) =
      match ρ.evalArg a, ρ.evalArgs as with
      | some v, some vs => some (v :: vs)
      | _, _ => none := rfl

@[scoped grind =] theorem pValEnv_bindAll_nil (ρ : PValEnv) (vs : List PVal) :
    ρ.bindAll [] vs = ρ := rfl

@[scoped grind =] theorem pValEnv_bindAll_cons_nil (ρ : PValEnv) (p : LcParam) (ps : List LcParam) :
    ρ.bindAll (p :: ps) [] = ρ := rfl

@[scoped grind =] theorem pValEnv_bindAll_cons (ρ : PValEnv) (p : LcParam) (ps : List LcParam)
    (v : PVal) (vs : List PVal) :
    ρ.bindAll (p :: ps) (v :: vs) = (ρ.set p.id v).bindAll ps vs := rfl

@[scoped grind =] theorem pJEnv_empty_apply (j : Nat) (vs : List PVal) :
    PJEnv.empty j vs = False := rfl

@[scoped grind =] theorem pJEnv_set_self (J : PJEnv) (j : Nat) (Jj : List PVal → Prop) :
    (J.set j Jj) j = Jj := by
  simp [PJEnv.set]

@[scoped grind =] theorem pJEnv_set_ne (J : PJEnv) {j i : Nat} (hne : i ≠ j)
    (Jj : List PVal → Prop) :
    (J.set j Jj) i = J i := by
  simp [PJEnv.set, hne]

/-! ## 1b. `VEnv`, `JEnv`, and `LCtx` `[scoped grind =]` Pack -/

private theorem castTy_self' {V : Ty → Type} : (t : Ty) → (v : V t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; simp
  | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, _ => by
    dsimp only [castTy]
    cases ha : tyDecEq a a with
    | isFalse hne => exact absurd rfl hne
    | isTrue ea =>
      cases hb : tyDecEq b b with
      | isFalse hne => exact absurd rfl hne
      | isTrue eb =>
        have ha' : ea = rfl := rfl
        have hb' : eb = rfl := rfl
        rw [ha', hb']

private theorem castListTy_self' {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue heq =>
    have h' : heq = rfl := rfl
    rw [h']

@[scoped grind =] theorem c0VEnv_get_set_self (ρ : Frontend.C0.VEnv) (id : Nat) (t : Ty)
    (v : Val t) :
    (ρ.set id t v).get id t = some v := by
  simp only [Frontend.C0.VEnv.get, Frontend.C0.VEnv.set, ↓reduceIte]
  exact castTy_self' t v

@[scoped grind =] theorem c0VEnv_get_set_ne (ρ : Frontend.C0.VEnv) {id id' : Nat} (hne : id ≠ id')
    (t u : Ty) (v : Val t) :
    (ρ.set id' t v).get id u = ρ.get id u := by
  simp only [Frontend.C0.VEnv.get, Frontend.C0.VEnv.set, hne, ↓reduceIte]

@[scoped grind =] theorem LArg.eval_vArg_set_self (ρ : Frontend.C0.VEnv) (v : Frontend.C0.LVar)
    (val : Val v.ty) :
    LArg.eval (ρ.set v.id v.ty val) v.ty (vArg v) = some val := by
  simp only [LArg.eval, vArg, ↓reduceIte]
  exact c0VEnv_get_set_self ρ v.id v.ty val

@[scoped grind =] theorem LArg.eval_imm_self (ρ : Frontend.C0.VEnv) (t : Ty) (v : Val t) :
    LArg.eval ρ t (.imm t v) = some v := by
  simp only [LArg.eval, ↓reduceDIte]

@[scoped grind =] theorem JEnv.get_set_self (J : JEnv) (lid : Nat) (ts : List Ty) (k : Cont ts) :
    (J.set lid ts k).get lid ts = some k := by
  simp only [JEnv.get, JEnv.set, ↓reduceIte]
  exact castListTy_self' ts k

@[scoped grind =] theorem JEnv.get_set_ne (J : JEnv) {lid lid' : Nat} (hne : lid ≠ lid')
    (ts us : List Ty) (k : Cont ts) :
    (J.set lid' ts k).get lid us = J.get lid us := by
  simp only [JEnv.get, JEnv.set, hne, ↓reduceIte]

@[scoped grind =] theorem lCtx_bind_rt (c : LCtx) (x : Nat) (a : LArg) (t : LcTy) :
    (c.bind x a t).rt = c.rt := rfl

@[scoped grind =] theorem lCtx_bind_jps (c : LCtx) (x : Nat) (a : LArg) (t : LcTy) :
    (c.bind x a t).jps = c.jps := rfl

@[scoped grind =] theorem lCtx_bind_loop? (c : LCtx) (x : Nat) (a : LArg) (t : LcTy) :
    (c.bind x a t).loop? = c.loop? := rfl

@[scoped grind =] theorem lCtx_vars_lookup_bind_self (c : LCtx) (x : Nat) (a : LArg) (t : LcTy) :
    (c.bind x a t).vars.lookup x = some (a, t) := by
  simp [LCtx.bind]

@[scoped grind =] theorem lCtx_vars_lookup_bind_ne (c : LCtx) {x y : Nat} (hne : y ≠ x)
    (a : LArg) (t : LcTy) :
    (c.bind x a t).vars.lookup y = c.vars.lookup y := by
  simp [LCtx.bind, List.lookup, beq_false_of_ne hne]

/-! ## 2. `RcCtx` & `RcVar` `[scoped grind]` Pack -/

@[scoped grind =] theorem rcCtx_get?_empty (x : Nat) :
    ({} : RcCtx).get? x = none := rfl

@[scoped grind =] theorem rcCtx_put_sharedPreds (ctx : RcCtx) (v : RcVar) :
    (ctx.put v).sharedPreds = ctx.sharedPreds := rfl

@[scoped grind =] theorem rcCtx_bindOwned_sharedPreds (ctx : RcCtx) (x : Nat) (ty : LcTy)
    (excl pers rtok : Bool) :
    (ctx.bindOwned x ty excl pers rtok).sharedPreds = ctx.sharedPreds := rfl

@[scoped grind =] theorem rcCtx_bindBorrowed_sharedPreds (ctx : RcCtx) (x : Nat) (ty : LcTy)
    (parent? : Option Nat) (pers : Bool) :
    (ctx.bindBorrowed x ty parent? pers).sharedPreds = ctx.sharedPreds := rfl

@[scoped grind =] theorem rcCtx_invalidateChildren_sharedPreds (ctx : RcCtx) (p : Nat) :
    (ctx.invalidateChildren p).sharedPreds =
      ctx.sharedPreds.filter fun (_, tgt) => tgt != p := rfl

private theorem put_go_nodup {v : RcVar} :
    ∀ {xs : List RcVar}, (xs.map RcVar.id).Nodup →
      ((RcCtx.put.go v xs).map RcVar.id).Nodup
  | [], _ => by simp [RcCtx.put.go]
  | u :: us, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    unfold RcCtx.put.go
    split
    · next heq =>
      have hid : u.id = v.id := beq_iff_eq.mp heq
      simp only [List.map_cons, List.nodup_cons, List.mem_map, ← hid]
      exact hnd
    · next hne =>
      have hnev : u.id ≠ v.id := fun h => hne (beq_iff_eq.mpr h)
      have ih := put_go_nodup (v := v) hnd.2
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at ih ⊢
      refine ⟨?_, ih⟩
      rintro ⟨w, hw, heqw⟩
      have hmem : ∀ {xs : List RcVar} {w : RcVar}, w ∈ RcCtx.put.go v xs → w = v ∨ w ∈ xs := by
        intro xs
        induction xs with
        | nil => intro w hw'; simp [RcCtx.put.go] at hw'; exact Or.inl hw'
        | cons x xs ihx =>
          intro w hw'
          unfold RcCtx.put.go at hw'
          split at hw'
          · rcases List.mem_cons.mp hw' with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ h')
          · rcases List.mem_cons.mp hw' with rfl | h'
            · exact Or.inr List.mem_cons_self
            · rcases ihx h' with rfl | hm
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hm)
      rcases hmem hw with rfl | hmus
      · exact hnev heqw.symm
      · exact hnd.1 ⟨w, hmus, heqw⟩

theorem RcCtx.put_nodup {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup) (v : RcVar) :
    ((ctx.put v).vars.map RcVar.id).Nodup :=
  put_go_nodup hnd

private theorem put_go_mem_iff {v w : RcVar} :
    ∀ {xs : List RcVar}, (xs.map RcVar.id).Nodup →
      (w ∈ RcCtx.put.go v xs ↔ w = v ∨ (w ∈ xs ∧ w.id ≠ v.id))
  | [], _ => by simp [RcCtx.put.go]
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    unfold RcCtx.put.go
    split
    · next heq =>
      have hxid : x.id = v.id := beq_iff_eq.mp heq
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hxs
        · exact Or.inl rfl
        · refine Or.inr ⟨List.mem_cons_of_mem _ hxs, fun hid => ?_⟩
          exact hnd.1 ⟨w, hxs, hid.trans hxid.symm⟩
      · rintro (rfl | ⟨hm, hne⟩)
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hm with rfl | hxs
          · exact absurd hxid hne
          · exact List.mem_cons_of_mem _ hxs
    · next hne =>
      have hxne : x.id ≠ v.id := fun h => hne (beq_iff_eq.mpr h)
      have ih := put_go_mem_iff (v := v) (w := w) hnd.2
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hxs
        · exact Or.inr ⟨List.mem_cons_self, hxne⟩
        · rcases ih.mp hxs with rfl | ⟨hm, hwne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hwne⟩
      · rintro (rfl | ⟨hm, hwne⟩)
        · exact List.mem_cons_of_mem _ (ih.mpr (Or.inl rfl))
        · rcases List.mem_cons.mp hm with rfl | hxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.mpr (Or.inr ⟨hxs, hwne⟩))

@[scoped grind =] theorem RcCtx.put_mem_iff {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {v w : RcVar} : w ∈ (ctx.put v).vars ↔ w = v ∨ (w ∈ ctx.vars ∧ w.id ≠ v.id) :=
  put_go_mem_iff hnd

private theorem find?_id_mem_iff (v : RcVar) :
    ∀ (vars : List RcVar), (vars.map RcVar.id).Nodup →
      (List.find? (fun x => x.id == v.id) vars = some v ↔ v ∈ vars)
  | [], _ => by simp
  | u :: us, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.find?_cons]
    by_cases huv : u.id = v.id
    · have hbeq : (u.id == v.id) = true := beq_iff_eq.mpr huv
      rw [hbeq]
      constructor
      · intro h; simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hus
        · rfl
        · exact absurd huv (fun heq => hnd.1 ⟨v, hus, heq.symm⟩)
    · have hbeq : (u.id == v.id) = false := by simp [huv]
      rw [hbeq, find?_id_mem_iff v us hnd.2]
      constructor
      · intro hm; exact List.mem_cons_of_mem _ hm
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hus
        · exact absurd rfl huv
        · exact hus

@[scoped grind =] theorem RcCtx.mem_get?_iff {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {v : RcVar} :
    ctx.get? v.id = some v ↔ v ∈ ctx.vars :=
  find?_id_mem_iff v ctx.vars hnd

theorem RcCtx.get?_mem {ctx : RcCtx} {x : Nat} {v : RcVar} (h : ctx.get? x = some v) :
    v ∈ ctx.vars ∧ v.id = x := by
  unfold RcCtx.get? at h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (by simpa using List.find?_some h)⟩

@[scoped grind →] theorem RcCtx.get?_mem_vars {ctx : RcCtx} {x : Nat} {v : RcVar}
    (h : ctx.get? x = some v) : v ∈ ctx.vars :=
  (RcCtx.get?_mem h).1

@[scoped grind →] theorem RcCtx.get?_id {ctx : RcCtx} {x : Nat} {v : RcVar}
    (h : ctx.get? x = some v) : v.id = x :=
  (RcCtx.get?_mem h).2

@[scoped grind =] theorem RcCtx.put_get? {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (v : RcVar) (x : Nat) :
    (ctx.put v).get? x = if x == v.id then some v else ctx.get? x := by
  have hnd' := ctx.put_nodup hnd v
  split
  · next heq =>
    have hid : x = v.id := beq_iff_eq.mp heq
    subst hid
    exact (RcCtx.mem_get?_iff hnd').mpr ((ctx.put_mem_iff hnd).mpr (Or.inl rfl))
  · next hne =>
    have hxne : x ≠ v.id := fun h => hne (beq_iff_eq.mpr h)
    cases hcx : ctx.get? x with
    | none =>
      cases hpx : (ctx.put v).get? x with
      | none => rfl
      | some w =>
        obtain ⟨hwm, rfl⟩ := RcCtx.get?_mem hpx
        rcases (ctx.put_mem_iff hnd).mp hwm with rfl | ⟨hwc, _⟩
        · exact absurd rfl hxne
        · have := (RcCtx.mem_get?_iff hnd).mpr hwc
          rw [this] at hcx; cases hcx
    | some w =>
      obtain ⟨hwc, rfl⟩ := RcCtx.get?_mem hcx
      exact (RcCtx.mem_get?_iff hnd').mpr ((ctx.put_mem_iff hnd).mpr (Or.inr ⟨hwc, hxne⟩))

@[scoped grind =] theorem RcCtx.get?_put_self {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (v : RcVar) :
    (ctx.put v).get? v.id = some v := by
  rw [RcCtx.put_get? hnd]; simp

@[scoped grind =] theorem RcCtx.get?_put_ne {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (v : RcVar) {x : Nat} (hne : x ≠ v.id) :
    (ctx.put v).get? x = ctx.get? x := by
  rw [RcCtx.put_get? hnd, beq_false_of_ne hne]; rfl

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

attribute [scoped grind =]
  List.count_replicate
  LArg.eval_vArg_set_self LArg.eval_imm_self
  JEnv.get_set_self JEnv.get_set_ne
  RcCtx.put_mem_iff RcCtx.mem_get?_iff RcCtx.put_get?
  RcCtx.get?_put_self RcCtx.get?_put_ne

attribute [scoped grind →]
  RcCtx.get?_mem_vars RcCtx.get?_id

attribute [scoped grind ←]
  RcCtx.put_nodup

/-! ## 3. `LcTy`, `Nodup` Uniqueness, `Option`/`Except`/`ite`, `splitDot`, Tagged Helpers -/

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

@[scoped grind →] theorem eq_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x y : α}, x ∈ xs → y ∈ xs → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | _ :: xs, hnd, _, _, hx, hy, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd ⟨_, hy', heq.symm⟩ hnd.1
    · exact absurd ⟨_, hx', heq⟩ hnd.1
    · exact eq_of_nodup_map f hnd.2 hx' hy' heq

theorem find?_eq_some_of_nodup_map {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x : α}, x ∈ xs →
      xs.find? (fun y => f y == f x) = some x
  | [], _, _, hx => by cases hx
  | a :: xs, hnd, x, hx => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [List.find?]
    · have hne : f a ≠ f x := fun heq => hnd.1 ⟨x, hx', heq.symm⟩
      simp only [List.find?, beq_false_of_ne hne]
      exact find?_eq_some_of_nodup_map f hnd.2 hx'

theorem nodup_map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat), (xs.map f).Nodup → ((xs.eraseIdx k).map f).Nodup
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp only [List.map_cons, List.nodup_cons] at h; exact h.2
  | _ :: xs, k + 1, h => by
    simp only [List.map_cons, List.nodup_cons, List.eraseIdx_cons_succ] at h ⊢
    refine ⟨fun hmem => h.1 ?_, nodup_map_eraseIdx f xs k h.2⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
    exact List.mem_map.mpr ⟨y, List.mem_of_mem_eraseIdx hy, hyEq⟩

theorem mem_eraseIdx_of_ne {α : Type} :
    ∀ (xs : List α) {k : Nat} (hk : k < xs.length) {x : α},
      x ∈ xs → x ≠ xs[k]'hk → x ∈ xs.eraseIdx k
  | [], _, hk, _, _, _ => by cases hk
  | _ :: _, 0, _, _, hx, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hne
    · exact hx'
  | _ :: xs, k + 1, hk, _, hx, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (mem_eraseIdx_of_ne xs (Nat.lt_of_succ_lt_succ hk) hx' hne)

theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    dsimp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have heq : k = k' := eq_of_beq hk
      subst heq; subst h
      exact List.mem_cons_self ..
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

@[scoped grind =] theorem opt_bind_some_left {α β : Type} (x : α) (f : α → Option β) :
    (some x).bind f = f x := rfl

@[scoped grind =] theorem opt_bind_none_left {α β : Type} (f : α → Option β) :
    (none : Option α).bind f = none := rfl

@[scoped grind =] theorem opt_map_some_eq {α β : Type} (x : α) (f : α → β) :
    Option.map f (some x) = some (f x) := rfl

@[scoped grind =] theorem opt_map_none_eq {α β : Type} (f : α → β) :
    Option.map f (none : Option α) = none := rfl

@[scoped grind =] theorem except_bind_ok_left {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

@[scoped grind =] theorem except_bind_error_left {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

@[scoped grind =] theorem except_pure_eq {ε α : Type} (a : α) :
    (pure a : Except ε α) = Except.ok a := rfl

theorem except_bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = Except.ok b ↔ ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', ha, hf⟩ => by cases ha; exact hf⟩

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = Except.ok b) : ∃ a, x = Except.ok a ∧ f a = Except.ok b :=
  except_bind_ok_iff.mp h

private def joinDotCharsSem : List String → List Char
  | [] => []
  | [s] => s.toList
  | s :: t :: rs => s.toList ++ ['.'] ++ joinDotCharsSem (t :: rs)

private theorem splitDot_go_nonempty_sem (cs acc : List Char) : splitDot.go cs acc ≠ [] := by
  induction cs generalizing acc with
  | nil => simp [splitDot.go]
  | cons c cs ih =>
    by_cases hc : c = '.'
    · subst hc; simp [splitDot.go]
    · simp only [splitDot.go, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: acc)

private theorem splitDot_go_join_sem (cs acc : List Char) :
    joinDotCharsSem (splitDot.go cs acc) = acc.reverse ++ cs := by
  induction cs generalizing acc with
  | nil => simp [splitDot.go, joinDotCharsSem]
  | cons c cs ih =>
    by_cases hc : c = '.'
    · subst hc
      simp only [splitDot.go, beq_self_eq_true, ↓reduceIte]
      have hne := splitDot_go_nonempty_sem cs []
      cases h : splitDot.go cs [] with
      | nil => exact absurd h hne
      | cons t rs =>
        have ih' := ih []; rw [h] at ih'
        simp only [joinDotCharsSem, String.toList_ofList, List.append_assoc,
          List.cons_append, List.nil_append] at ih' ⊢
        simp [ih']
    · simp only [splitDot.go, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
      rw [ih (c :: acc)]; simp

theorem splitDot_inj {s1 s2 : String} (h : splitDot s1 = splitDot s2) : s1 = s2 := by
  have h1 := splitDot_go_join_sem s1.toList []
  have h2 := splitDot_go_join_sem s2.toList []
  simp only [splitDot] at h
  rw [h] at h1
  simp only [List.reverse_nil, List.nil_append] at h1 h2
  exact String.ext (h1.symm.trans h2)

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
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  omega

theorem tag_le_244_ne_special {t : Nat} (ht : t ≤ 244) :
    t ≠ closureTag ∧ t ≠ arrayTag ∧ t ≠ sarrayTag ∧ t ≠ stringTag ∧ t ≠ mpzTag := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at ht; exact absurd ht (by decide))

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

/-! ### `LMMono` Fresh-Counter Monotonicity & `[scoped grind ←]` Pack -/

/-- Monotonicity predicate for `LM` fresh-counter state. -/
@[expose] def LMMono {α : Type} (m : LM α) : Prop :=
  ∀ n a n', m.run n = .ok (a, n') → n ≤ n'

@[scoped grind ←] theorem pure_mono {α : Type} (a : α) : LMMono (pure a : LM α) := by
  intro n a' n' h
  exact (sem_lm_pure_run a n).mp h |>.2 ▸ Nat.le_refl n

@[scoped grind ←] theorem bind_mono {α β : Type} {x : LM α} {f : α → LM β}
    (hx : LMMono x) (hf : ∀ a, LMMono (f a)) : LMMono (x >>= f) := by
  intro n b n' h
  rcases (sem_lm_bind_run x f n).mp h with ⟨a, n1, ha, hb⟩
  exact Nat.le_trans (hx n a n1 ha) (hf a n1 b n' hb)

@[scoped grind ←] theorem lfail_mono {α : Type} {msg : String} : LMMono (lfail msg : LM α) := by
  intro _ _ _ h; cases h

@[scoped grind ←] theorem fresh_mono : LMMono LeanLCNF.fresh := by
  intro n a n' h
  have := (sem_lm_fresh_run n).mp h; omega

@[scoped grind ←] theorem freshVar_mono (t : Ty) : LMMono (LeanLCNF.freshVar t) :=
  bind_mono fresh_mono fun _ => pure_mono _

@[scoped grind ←] theorem var_mono (c : LCtx) (x : Nat) : LMMono (c.var x) := by
  intro n p n' h; dsimp only [LCtx.var] at h
  cases hlu : List.lookup x c.vars with
  | none => rw [hlu] at h; cases h
  | some r => rw [hlu] at h; exact pure_mono r n p n' h

@[scoped grind ←] theorem argAt_mono (c : LCtx) (a : LcArg) (t : LcTy) : LMMono (argAt c a t) := by
  cases a with
  | erased => exact pure_mono _
  | var x =>
    dsimp only [argAt]
    refine bind_mono (var_mono c x) fun ⟨_, _⟩ => ?_
    split <;> first | exact pure_mono _ | exact lfail_mono

@[scoped grind ←] theorem argOwn_mono (c : LCtx) (a : LcArg) : LMMono (argOwn c a) := by
  cases a with
  | erased => exact pure_mono _
  | var x => exact bind_mono (var_mono c x) fun _ => pure_mono _

@[scoped grind ←] theorem mapM_mono {α β : Type} {f : α → LM β} :
    ∀ (xs : List α), (∀ x ∈ xs, LMMono (f x)) → LMMono (xs.mapM f)
  | [], _ => pure_mono []
  | x :: xs, hf => by
    rw [List.mapM_cons]
    exact bind_mono (hf x List.mem_cons_self) fun _ =>
      bind_mono (mapM_mono xs fun y hy => hf y (List.mem_cons_of_mem _ hy)) fun _ => pure_mono _

theorem lmMono_dite {c : Prop} [Decidable c]
    {t : c → LM LExpr} {e : ¬c → LM LExpr}
    (ht : ∀ h, LMMono (t h)) (he : ∀ h, LMMono (e h)) : LMMono (dite c t e) := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact ht hc
  · rw [dite_eq_right hc]; exact he hc

theorem dite_true_imp {c : Prop} [Decidable c] {t : c → Bool} {e : ¬c → Bool}
    {P : Prop} (ht : ∀ h : c, t h = true → P) (he : ∀ h : ¬c, e h = true → P) :
    dite c t e = true → P := by
  intro h; by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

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
