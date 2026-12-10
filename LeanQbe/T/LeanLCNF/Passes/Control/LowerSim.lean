module

public import LeanQbe.T.LeanLCNF.Basic
public import LeanQbe.T.LeanLCNF.Lower1
public import LeanQbe.T.LeanLCNF.LExprSem

/-!
# Relational `Lower.lean` ↔ `LExprSem` Simulation Kit for LCNF Control Passes

Provides total structural equality `codeEq` (`codeEq_eq`) and two-counter relational `LM LExpr`
simulation (`NoPanic`, `ArgSim`, `ArgsSim`, `LblSim`, `LMSim`, `CPS0Sim`, `CPS1Sim`) across all
builder combinators and runtime primitives in `LeanQbe.T.LeanLCNF.Lower`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ## 1. Lawful `LcCode` Structural Equality -/

/-- Total structural equality on `LcVal`. -/
@[expose] public def valEq (v₁ v₂ : LcVal) : Bool := decide (v₁ = v₂)
public theorem valEq_eq {v₁ v₂ : LcVal} (h : valEq v₁ v₂ = true) : v₁ = v₂ :=
  of_decide_eq_true h
mutual
/-- Total structural equality on `LcCode`. -/
@[expose] public def codeEq : LcCode → LcCode → Bool
  | .let_ x₁ t₁ v₁ k₁, .let_ x₂ t₂ v₂ k₂ =>
    decide (x₁ = x₂ ∧ t₁ = t₂ ∧ v₁ = v₂) && codeEq k₁ k₂
  | .jp j₁ ps₁ b₁ k₁, .jp j₂ ps₂ b₂ k₂ =>
    decide (j₁ = j₂ ∧ ps₁ = ps₂) && codeEq b₁ b₂ && codeEq k₁ k₂
  | .jmp j₁ as₁, .jmp j₂ as₂ => decide (j₁ = j₂ ∧ as₁ = as₂)
  | .cases x₁ alts₁, .cases x₂ alts₂ => decide (x₁ = x₂) && altsEq alts₁ alts₂
  | .ret a₁, .ret a₂ => decide (a₁ = a₂)
  | .unreach, .unreach => true
  | .oset x₁ i₁ y₁ k₁, .oset x₂ i₂ y₂ k₂ =>
    decide (x₁ = x₂ ∧ i₁ = i₂ ∧ y₁ = y₂) && codeEq k₁ k₂
  | .uset x₁ i₁ y₁ k₁, .uset x₂ i₂ y₂ k₂ =>
    decide (x₁ = x₂ ∧ i₁ = i₂ ∧ y₁ = y₂) && codeEq k₁ k₂
  | .sset x₁ n₁ o₁ y₁ t₁ k₁, .sset x₂ n₂ o₂ y₂ t₂ k₂ =>
    decide (x₁ = x₂ ∧ n₁ = n₂ ∧ o₁ = o₂ ∧ y₁ = y₂ ∧ t₁ = t₂) && codeEq k₁ k₂
  | .setTag x₁ c₁ k₁, .setTag x₂ c₂ k₂ =>
    decide (x₁ = x₂ ∧ c₁ = c₂) && codeEq k₁ k₂
  | .inc x₁ n₁ c₁ k₁, .inc x₂ n₂ c₂ k₂ =>
    decide (x₁ = x₂ ∧ n₁ = n₂ ∧ c₁ = c₂) && codeEq k₁ k₂
  | .dec x₁ n₁ c₁ k₁, .dec x₂ n₂ c₂ k₂ =>
    decide (x₁ = x₂ ∧ n₁ = n₂ ∧ c₁ = c₂) && codeEq k₁ k₂
  | .del x₁ k₁, .del x₂ k₂ => decide (x₁ = x₂) && codeEq k₁ k₂
  | _, _ => false
/-- Structural equality across `cases` alternatives. -/
@[expose] public def altsEq : List (LcPat × LcCode) → List (LcPat × LcCode) → Bool
  | [], [] => true
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    decide (p₁ = p₂) && codeEq b₁ b₂ && altsEq r₁ r₂
  | _, _ => false
end
mutual
public theorem codeEq_eq (c₁ c₂ : LcCode) (h : codeEq c₁ c₂ = true) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | (cases h; done) | skip
  all_goals
    try change (decide _ && codeEq _ _ && codeEq _ _) = true at h
    try change (decide _ && codeEq _ _) = true at h
    try change (decide _ && altsEq _ _) = true at h
    try change decide _ = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    first
      | rw [h.1.1.1, h.1.1.2, codeEq_eq _ _ h.1.2, codeEq_eq _ _ h.2]
      | rw [h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, codeEq_eq _ _ h.2]
      | rw [h.1.1, h.1.2.1, h.1.2.2, codeEq_eq _ _ h.2]
      | rw [h.1.1, h.1.2, codeEq_eq _ _ h.2]
      | rw [h.1, codeEq_eq _ _ h.2]
      | rw [h.1, altsEq_eq _ _ h.2]
      | rw [h.1, h.2]
      | rw [h]
public theorem altsEq_eq : ∀ (a₁ a₂ : List (LcPat × LcCode)), altsEq a₁ a₂ = true → a₁ = a₂
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | (_, b₁) :: r₁, (_, b₂) :: r₂, h => by
    change (decide _ && codeEq _ _ && altsEq _ _) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, codeEq_eq b₁ b₂ h.1.2, altsEq_eq r₁ r₂ h.2]
end
/-! ## 2. `Lower1` ↔ `LExprSem` Relational Simulation Foundation -/
/-- Exit postcondition forbids `"lcnf_panic"` (holds automatically for `fun _ _ _ _ => False`). -/
@[expose] public def NoPanic (X : XPost) : Prop :=
  ∀ xs m, ¬ X "lcnf_panic" [i64, i64] xs m
/-- Relational predicate over source `(ρ₁, J₁)` and target `(ρ₂, J₂)` named environments. -/
public abbrev EnvPred : Type := VEnv → JEnv → VEnv → JEnv → Prop
/-- Every SSA variable ID referenced by `a` is strictly below fresh counter `n`. -/
@[expose] public def argIdsBelow (a : LArg) (n : Nat) : Prop :=
  match a with
  | .var id _ => id < n
  | .imm _ _ => True
public theorem argIdsBelow_mono {a : LArg} {n m : Nat} (hle : n ≤ m) (h : argIdsBelow a n) :
    argIdsBelow a m := by
  cases a with | var _ _ => exact Nat.lt_of_lt_of_le h hle | imm _ _ => trivial
private theorem castTy_self {V : Ty → Type} : (t : Ty) → (v : V t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, _ => by
    dsimp only [castTy]
    cases ha : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue ea =>
      cases hb : tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue eb => cases ea; cases eb; rfl
private theorem castListTy_self {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne | isTrue heq => cases heq; rfl
public theorem venv_get_set_self (ρ : VEnv) (id : Nat) (t : Ty) (v : Val t) :
    (ρ.set id t v).get id t = some v := by
  dsimp only [VEnv.get, VEnv.set]; rw [ite_eq_left rfl]; exact castTy_self t v
public theorem venv_get_set_ne (ρ : VEnv) {id id' : Nat} (hne : id ≠ id') (t u : Ty) (v : Val t) :
    (ρ.set id' t v).get id u = ρ.get id u := by
  dsimp only [VEnv.get, VEnv.set]; rw [ite_eq_right hne]
public theorem larg_eval_vArg_set (ρ : VEnv) (id : Nat) (t τ : Ty) (v : Val t) :
    LArg.eval (ρ.set id t v) τ (.var id t) =
      if h : t = τ then some (h ▸ v) else none := by
  dsimp only [LArg.eval]; by_cases h : t = τ
  · subst h; rw [ite_eq_left rfl, dite_eq_left rfl, venv_get_set_self]
  · rw [ite_eq_right h, dite_eq_right h]
public theorem larg_eval_set_below {ρ : VEnv} {a : LArg} {n id : Nat} {t τ : Ty} {v : Val t}
    (ha : argIdsBelow a n) (hle : n ≤ id) : LArg.eval (ρ.set id t v) τ a = LArg.eval ρ τ a := by
  cases a with
  | imm _ _ => rfl
  | var _ _ =>
    dsimp only [LArg.eval]; rw [venv_get_set_ne ρ (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hle))]
public theorem jenv_get_set_self (J : JEnv) (lid : Nat) (ts : List Ty) (k : Cont ts) :
    (J.set lid ts k).get lid ts = some k := by
  dsimp only [JEnv.get, JEnv.set]; rw [ite_eq_left rfl]; exact castListTy_self ts k
public theorem jenv_get_set_ne (J : JEnv) {lid lid' : Nat} (hne : lid ≠ lid')
    (ts us : List Ty) (k : Cont ts) : (J.set lid' ts k).get lid us = J.get lid us := by
  dsimp only [JEnv.get, JEnv.set]; rw [ite_eq_right hne]
/-- Relational agreement between two SSA operands `a₁` (`< n₁`) and `a₂` (`< n₂`) under `P`. -/
@[expose] public def ArgSim (P : EnvPred) (n₁ n₂ : Nat) (a₁ a₂ : LArg) : Prop :=
  argIdsBelow a₁ n₁ ∧
  argIdsBelow a₂ n₂ ∧
  argBitsWidth a₁ = argBitsWidth a₂ ∧
  ∀ ρ₁ J₁ ρ₂ J₂, P ρ₁ J₁ ρ₂ J₂ → ∀ τ : Ty, LArg.eval ρ₂ τ a₂ = LArg.eval ρ₁ τ a₁
/-- Pointwise `ArgSim` across two operand lists. -/
@[expose] public def ArgsSim (P : EnvPred) (n₁ n₂ : Nat) : List LArg → List LArg → Prop
  | [], [] => True
  | a :: as, b :: bs => ArgSim P n₁ n₂ a b ∧ ArgsSim P n₁ n₂ as bs
  | _, _ => False
/-- Relational refinement between two SSA join labels `l₁` (`< n₁`) and `l₂` (`< n₂`) under `P`. -/
@[expose] public def LblSim (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) (l₁ l₂ : Nat) : Prop :=
  l₁ < n₁ ∧
  l₂ < n₂ ∧
  ∀ ρ₁ J₁ ρ₂ J₂, P ρ₁ J₁ ρ₂ J₂ →
    ∀ k₁, J₁.get l₁ ts = some k₁ →
      ∃ k₂, J₂.get l₂ ts = some k₂ ∧ ∀ xs m, k₁ xs m → k₂ xs m
public theorem ArgSim.mono {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {a₁ a₂ : LArg}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hP : ∀ ρ₁ J₁ ρ₂ J₂, P' ρ₁ J₁ ρ₂ J₂ → P ρ₁ J₁ ρ₂ J₂)
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim P' m₁ m₂ a₁ a₂ :=
  ⟨argIdsBelow_mono h₁ h.1, argIdsBelow_mono h₂ h.2.1, h.2.2.1,
   fun ρ₁ J₁ ρ₂ J₂ hp => h.2.2.2 ρ₁ J₁ ρ₂ J₂ (hP ρ₁ J₁ ρ₂ J₂ hp)⟩
private theorem ArgSim.le {P : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {a₁ a₂ : LArg}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim P m₁ m₂ a₁ a₂ :=
  h.mono h₁ h₂ fun _ _ _ _ hp => hp
public theorem ArgsSim.lift {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat}
    (f : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) :
    ∀ {as₁ as₂ : List LArg}, ArgsSim P n₁ n₂ as₁ as₂ → ArgsSim P' m₁ m₂ as₁ as₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨f h, ArgsSim.lift f hs⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h
public theorem ArgsSim.nil (P : EnvPred) (n₁ n₂ : Nat) : ArgsSim P n₁ n₂ [] [] := trivial
public theorem ArgsSim.cons {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ : LArg} {as₁ as₂ : List LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    ArgsSim P n₁ n₂ (a₁ :: as₁) (a₂ :: as₂) := ⟨ha, has⟩
public theorem ArgsSim.one {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) : ArgsSim P n₁ n₂ [a₁] [a₂] := ⟨ha, trivial⟩
public theorem ArgsSim.two {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    ArgsSim P n₁ n₂ [a₁, b₁] [a₂, b₂] := ⟨ha, hb, trivial⟩
public theorem ArgsSim.three {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hc : ArgSim P n₁ n₂ c₁ c₂) :
    ArgsSim P n₁ n₂ [a₁, b₁, c₁] [a₂, b₂, c₂] := ⟨ha, hb, hc, trivial⟩
public theorem ArgsSim.four {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    (hc : ArgSim P n₁ n₂ c₁ c₂) (hd : ArgSim P n₁ n₂ d₁ d₂) :
    ArgsSim P n₁ n₂ [a₁, b₁, c₁, d₁] [a₂, b₂, c₂, d₂] := ⟨ha, hb, hc, hd, trivial⟩
public theorem ArgSim.imm (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) (v : Val t) :
    ArgSim P n₁ n₂ (.imm t v) (.imm t v) :=
  ⟨trivial, trivial, rfl, fun _ _ _ _ _ _ => rfl⟩
public theorem imm_sim (P : EnvPred) (n₁ n₂ w m : Nat) :
    ArgSim P n₁ n₂ (LeanLCNF.imm w m) (LeanLCNF.imm w m) :=
  ArgSim.imm P n₁ n₂ (.bits w) (BitVec.ofNat w m)
public theorem imm64_sim (P : EnvPred) (n₁ n₂ m : Nat) : ArgSim P n₁ n₂ (imm64 m) (imm64 m) :=
  imm_sim P n₁ n₂ 64 m
public theorem LblSim.mono {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {ts : List Ty} {l₁ l₂ : Nat}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hP : ∀ ρ₁ J₁ ρ₂ J₂, P' ρ₁ J₁ ρ₂ J₂ → P ρ₁ J₁ ρ₂ J₂)
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim P' m₁ m₂ ts l₁ l₂ :=
  ⟨Nat.lt_of_lt_of_le h.1 h₁, Nat.lt_of_lt_of_le h.2.1 h₂,
   fun ρ₁ J₁ ρ₂ J₂ hp => h.2.2 ρ₁ J₁ ρ₂ J₂ (hP ρ₁ J₁ ρ₂ J₂ hp)⟩
private theorem LblSim.le {P : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {ts : List Ty} {l₁ l₂ : Nat}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim P m₁ m₂ ts l₁ l₂ :=
  h.mono h₁ h₂ fun _ _ _ _ hp => hp
public theorem evalArgs_eq_of_argsSim {P : EnvPred} {n₁ n₂ : Nat} {ρ₁ ρ₂ : VEnv} {J₁ J₂ : JEnv}
    (hp : P ρ₁ J₁ ρ₂ J₂) : ∀ {as₁ as₂ : List LArg} (ts : List Ty),
      ArgsSim P n₁ n₂ as₁ as₂ → evalArgs ρ₂ ts as₂ = evalArgs ρ₁ ts as₁
  | [], [], [], _ | [], [], _ :: _, _ | _ :: _, _ :: _, [], _ => rfl
  | _ :: _, _ :: _, t :: ts, ⟨ha, has⟩ => by
    dsimp only [evalArgs]; rw [ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp t, evalArgs_eq_of_argsSim hp ts has]
  | [], _ :: _, _, h | _ :: _, [], _, h => False.elim h
/-- Fresh binders allocated by `ts.mapM freshVar` starting from counter `n`. -/
@[expose] public def mkFreshVars : List Ty → Nat → List LVar
  | [], _ => []
  | t :: ts, n => { id := n, name := "", ty := t } :: mkFreshVars ts (n + 1)
public theorem mapM_freshVar_run : ∀ (ts : List Ty) (n : Nat),
    (ts.mapM freshVar).run n = .ok (mkFreshVars ts n, n + ts.length)
  | [], _ => rfl
  | t :: ts, n => by
    have ih := mapM_freshVar_run ts (n + 1)
    rw [List.mapM_cons]
    dsimp only [mkFreshVars, List.length, StateT.run, Bind.bind, StateT.bind, Except.bind,
      Pure.pure, StateT.pure, Except.pure, freshVar, fresh, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet] at ih ⊢
    rw [ih]; dsimp only; congr 2; omega
public theorem mkFreshVars_map_ty : ∀ (ts : List Ty) (n : Nat), (mkFreshVars ts n).map (·.ty) = ts
  | [], _ => rfl
  | t :: ts, n => congrArg (t :: ·) (mkFreshVars_map_ty ts (n + 1))
public theorem mkFreshVars_length (ts : List Ty) (n : Nat) :
    (mkFreshVars ts n).length = ts.length := by
  rw [← List.length_map (f := (·.ty)), mkFreshVars_map_ty]
public theorem mkFreshVars_id_bounds : ∀ (ts : List Ty) (n : Nat) (v : LVar),
    v ∈ mkFreshVars ts n → n ≤ v.id ∧ v.id < n + ts.length
  | [], _, _, h => by cases h
  | _ :: ts, n, v, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨Nat.le_refl _, by dsimp only [List.length]; omega⟩
    · obtain ⟨hge, hlt⟩ := mkFreshVars_id_bounds ts (n + 1) v h'
      exact ⟨by omega, by dsimp only [List.length]; omega⟩
public theorem larg_eval_bind_below {ρ : VEnv} {a : LArg} {n : Nat} {τ : Ty}
    (ha : argIdsBelow a n) : ∀ {bs : List LVar} {ts : List Ty} (xs : Tup Val ts),
      (∀ b ∈ bs, n ≤ b.id) → LArg.eval (ρ.bind bs ts xs) τ a = LArg.eval ρ τ a
  | [], _, _, _ | _ :: _, [], _, _ => rfl
  | b :: bs, _ :: _, (_, xs), hge => by
    dsimp only [VEnv.bind]
    rw [larg_eval_bind_below ha xs (fun b' hb' => hge b' (List.mem_cons_of_mem _ hb'))]
    exact larg_eval_set_below ha (hge b (List.mem_cons_self ..))
/-- Push one fresh variable pair `(n₁, n₂)` of type `t` onto `P`. -/
@[expose] public def EnvPred.pushVar (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂' J₂ =>
    ∃ (ρ₁ ρ₂ : VEnv) (v : Val t),
      P ρ₁ J₁ ρ₂ J₂ ∧ ρ₁' = ρ₁.set n₁ t v ∧ ρ₂' = ρ₂.set n₂ t v
/-- Push fresh variable tuples `mkFreshVars ts n₁` and `mkFreshVars ts n₂` onto `P`. -/
@[expose] public def EnvPred.pushVars (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂' J₂ =>
    ∃ (ρ₁ ρ₂ : VEnv) (xs : Tup Val ts), P ρ₁ J₁ ρ₂ J₂ ∧
      ρ₁' = ρ₁.bind (mkFreshVars ts n₁) ts xs ∧
      ρ₂' = ρ₂.bind (mkFreshVars ts n₂) ts xs
/-- Push one fresh join-label pair `(n₁, n₂)` with identical continuation `K : Cont ts`. -/
@[expose] public def EnvPred.pushLbl (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁ J₁' ρ₂ J₂' =>
    ∃ (J₁ J₂ : JEnv) (K : Cont ts),
      P ρ₁ J₁ ρ₂ J₂ ∧ J₁' = J₁.set n₁ ts K ∧ J₂' = J₂.set n₂ ts K
public theorem ArgSim.pushVar_old {P : EnvPred} {n₁ n₂ : Nat} {t : Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) a₁ a₂ :=
  ⟨argIdsBelow_mono (Nat.le_succ _) h.1, argIdsBelow_mono (Nat.le_succ _) h.2.1, h.2.2.1, by
    rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, rfl, rfl⟩ τ
    rw [larg_eval_set_below h.2.1 (Nat.le_refl _), larg_eval_set_below h.1 (Nat.le_refl _)]
    exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ⟩
public theorem ArgSim.pushVar_new (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) :
    ArgSim (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) (.var n₁ t) (.var n₂ t) :=
  ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, by cases t <;> rfl, by
    rintro _ _ _ _ ⟨_, _, _, _, rfl, rfl⟩ τ; rw [larg_eval_vArg_set, larg_eval_vArg_set]⟩
public theorem LblSim.pushVar_old {P : EnvPred} {n₁ n₂ : Nat} {t : Ty} {ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) ts l₁ l₂ :=
  ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1,
   fun _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩ => h.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
public theorem ArgSim.pushVars_old {P : EnvPred} {n₁ n₂ : Nat} {ts : List Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) :
    ArgSim (P.pushVars n₁ n₂ ts) (n₁ + ts.length) (n₂ + ts.length) a₁ a₂ :=
  ⟨argIdsBelow_mono (Nat.le_add_right _ _) h.1, argIdsBelow_mono (Nat.le_add_right _ _) h.2.1,
   h.2.2.1, by
    rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, xs, hp, rfl, rfl⟩ τ
    rw [larg_eval_bind_below h.2.1 xs (fun b hb => (mkFreshVars_id_bounds ts n₂ b hb).1),
        larg_eval_bind_below h.1 xs (fun b hb => (mkFreshVars_id_bounds ts n₁ b hb).1)]
    exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ⟩
public theorem LblSim.pushVars_old {P : EnvPred} {n₁ n₂ : Nat} {us ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) :
    LblSim (P.pushVars n₁ n₂ us) (n₁ + us.length) (n₂ + us.length) ts l₁ l₂ :=
  ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _), Nat.lt_of_lt_of_le h.2.1 (Nat.le_add_right _ _),
   fun _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩ => h.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
public theorem ArgSim.pushVars_new (P : EnvPred) : ∀ (ts : List Ty) (n₁ n₂ : Nat),
      ArgsSim (P.pushVars n₁ n₂ ts) (n₁ + ts.length) (n₂ + ts.length)
        ((mkFreshVars ts n₁).map vArg) ((mkFreshVars ts n₂).map vArg)
  | [], _, _ => trivial
  | t :: ts, n₁, n₂ => by
    dsimp only [mkFreshVars, List.map, List.length, ArgsSim]
    refine ⟨?_, ?_⟩
    · refine ⟨by dsimp [argIdsBelow, vArg]; omega, by dsimp [argIdsBelow, vArg]; omega,
        by cases t <;> rfl, ?_⟩
      rintro _ _ _ _ ⟨ρ₁, ρ₂, ⟨x, xs⟩, _, rfl, rfl⟩ τ
      dsimp only [mkFreshVars, VEnv.bind, vArg]
      rw [larg_eval_bind_below (n := n₂ + 1) (Nat.lt_succ_self _) xs
            (fun b hb => (mkFreshVars_id_bounds ts (n₂ + 1) b hb).1),
          larg_eval_bind_below (n := n₁ + 1) (Nat.lt_succ_self _) xs
            (fun b hb => (mkFreshVars_id_bounds ts (n₁ + 1) b hb).1),
          larg_eval_vArg_set, larg_eval_vArg_set]
    · have ih := ArgSim.pushVars_new (P.pushVar n₁ n₂ t) ts (n₁ + 1) (n₂ + 1)
      have hlen₁ : n₁ + 1 + ts.length = n₁ + (ts.length + 1) := by omega
      have hlen₂ : n₂ + 1 + ts.length = n₂ + (ts.length + 1) := by omega
      rw [hlen₁, hlen₂] at ih
      refine ArgsSim.lift (fun ha => ha.mono (Nat.le_refl _) (Nat.le_refl _) ?_) ih
      rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, ⟨x, xs⟩, hp, rfl, rfl⟩
      exact ⟨ρ₁.set n₁ t x, ρ₂.set n₂ t x, xs, ⟨ρ₁, ρ₂, x, hp, rfl, rfl⟩, rfl, rfl⟩
public theorem ArgSim.pushLbl_old {P : EnvPred} {n₁ n₂ : Nat} {ts : List Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushLbl n₁ n₂ ts) (n₁ + 1) (n₂ + 1) a₁ a₂ :=
  ⟨argIdsBelow_mono (Nat.le_succ _) h.1, argIdsBelow_mono (Nat.le_succ _) h.2.1, h.2.2.1,
   fun ρ₁ _ ρ₂ _ ⟨J₁, J₂, _, hp, _, _⟩ => h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
public theorem LblSim.pushLbl_old {P : EnvPred} {n₁ n₂ : Nat} {us ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim (P.pushLbl n₁ n₂ us) (n₁ + 1) (n₂ + 1) ts l₁ l₂ :=
  ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, by
    rintro ρ₁ _ ρ₂ _ ⟨J₁, J₂, _, hp, rfl, rfl⟩ k₁ hget
    rw [jenv_get_set_ne J₁ (Nat.ne_of_lt h.1)] at hget
    rw [jenv_get_set_ne J₂ (Nat.ne_of_lt h.2.1)]; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget⟩
public theorem LblSim.pushLbl_new (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) :
    LblSim (P.pushLbl n₁ n₂ ts) (n₁ + 1) (n₂ + 1) ts n₁ n₂ :=
  ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, by
    rintro _ _ _ _ ⟨_, J₂, K, _, rfl, rfl⟩ k₁ hget
    rw [jenv_get_set_self] at hget; injection hget with hk
    rw [← hk]; exact ⟨K, jenv_get_set_self J₂ n₂ ts K, fun _ _ h => h⟩⟩
/-- Relational `LM LExpr` simulation against `LExpr.wp`. -/
@[expose] public def LMSim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (act₁ act₂ : LM LExpr) : Prop :=
  ∀ {n₁' : Nat} {e₁ : LExpr},
    act₁.run n₁ = .ok (e₁, n₁') → n₁ ≤ n₁' ∧ ∃ e₂ n₂', act₂.run n₂ = .ok (e₂, n₂') ∧ n₂ ≤ n₂' ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
        (noPanic = true → NoPanic X) →
        P ρ₁ J₁ ρ₂ J₂ →
        LExpr.wp Γ Q X e₁ ρ₁ J₁ m →
        LExpr.wp Γ Q X e₂ ρ₂ J₂ m
/-- 0-result CPS builder simulation (`LM LExpr → LM LExpr`). -/
@[expose] public def CPS0Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (W₁ W₂ : LM LExpr → LM LExpr) : Prop :=
  ∀ {k₁ k₂ : LM LExpr},
    (∀ (P' : EnvPred) (m₁ m₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      LMSim noPanic P' m₁ m₂ k₁ k₂) → LMSim noPanic P n₁ n₂ (W₁ k₁) (W₂ k₂)
/-- 1-result CPS builder simulation (`(LArg → LM LExpr) → LM LExpr`). -/
@[expose] public def CPS1Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (B₁ B₂ : (LArg → LM LExpr) → LM LExpr) : Prop :=
  ∀ {k₁ k₂ : LArg → LM LExpr},
    (∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ →
      LMSim noPanic P' m₁ m₂ (k₁ r₁) (k₂ r₂)) → LMSim noPanic P n₁ n₂ (B₁ k₁) (B₂ k₂)
public theorem CPS0Sim.id {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    CPS0Sim noPanic P n₁ n₂ (fun k => k) (fun k => k) :=
  fun hk => hk P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
public theorem CPS0Sim.comp {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {W₁ W₂ U₁ U₂ : LM LExpr → LM LExpr} (hW : CPS0Sim noPanic P n₁ n₂ W₁ W₂)
    (hU : ∀ (P' : EnvPred) (m₁ m₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      CPS0Sim noPanic P' m₁ m₂ U₁ U₂) :
    CPS0Sim noPanic P n₁ n₂ (fun k => W₁ (U₁ k)) (fun k => W₂ (U₂ k)) :=
  fun hk => hW fun P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁ =>
    hU P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁ fun P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ =>
      hk P₂ q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h))
public theorem CPS1Sim.pure {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {r₁ r₂ : LArg}
    (hr : ArgSim P n₁ n₂ r₁ r₂) : CPS1Sim noPanic P n₁ n₂ (fun k => k r₁) (fun k => k r₂) :=
  fun hk => hk P n₁ n₂ r₁ r₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h) hr
private theorem CPS1Sim.bind {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {A₁ A₂ : (LArg → LM LExpr) → LM LExpr} {B₁ B₂ : LArg → (LArg → LM LExpr) → LM LExpr}
    (hA : CPS1Sim noPanic P n₁ n₂ A₁ A₂)
    (hB : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ → CPS1Sim noPanic P' m₁ m₂ (B₁ r₁) (B₂ r₂)) :
    CPS1Sim noPanic P n₁ n₂ (fun k => A₁ fun r => B₁ r k) (fun k => A₂ fun r => B₂ r k) :=
  fun hk => hA fun P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr =>
    hB P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr fun P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs =>
      hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hs
private theorem CPS1Sim.bind0 {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {A₁ A₂ : (LArg → LM LExpr) → LM LExpr} {W₁ W₂ : LArg → LM LExpr → LM LExpr}
    (hA : CPS1Sim noPanic P n₁ n₂ A₁ A₂)
    (hW : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ → CPS0Sim noPanic P' m₁ m₂ (W₁ r₁) (W₂ r₂)) :
    CPS1Sim noPanic P n₁ n₂
      (fun k => A₁ fun r => W₁ r (k r)) (fun k => A₂ fun r => W₂ r (k r)) :=
  fun hk => hA fun P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr =>
    hW P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr fun P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ =>
      hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) (hA₂ hr)
public theorem LMSim.lfail {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (msg : String) (act₂ : LM LExpr) : LMSim noPanic P n₁ n₂ (LeanLCNF.lfail msg) act₂ := by
  intro _ _ h; cases h
public theorem CPS1Sim.lfail {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (msg : String) (B₂ : (LArg → LM LExpr) → LM LExpr) :
    CPS1Sim noPanic P n₁ n₂ (fun _ => LeanLCNF.lfail msg) B₂ :=
  fun _ => LMSim.lfail msg _
private abbrev WPRel (noPanic : Bool) (P : EnvPred) (e₁ e₂ : LExpr) : Prop :=
  ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
    (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
    LExpr.wp Γ Q X e₁ ρ₁ J₁ m → LExpr.wp Γ Q X e₂ ρ₂ J₂ m
public theorem lm_pure_run {α : Type} (x : α) (n : Nat) : (pure x : LM α).run n = .ok (x, n) := rfl
private theorem lm_pure_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {e₁ e₂ : LExpr}
    (hwp : WPRel noPanic P e₁ e₂) : LMSim noPanic P n₁ n₂ (pure e₁) (pure e₂) := by
  intro _ _ h; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, e₂, n₂, rfl, Nat.le_refl _, hwp⟩
public theorem LMSim.hlt {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    LMSim noPanic P n₁ n₂ (pure .hlt) (pure .hlt) :=
  lm_pure_sim fun _ _ _ _ _ _ _ _ _ _ _ hwp => hwp
public theorem lm_bind_run {α β : Type} (m : LM α) (f : α → LM β) (n : Nat) {r : β × Nat} :
    ((m >>= f).run n = .ok r) ↔
      ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  cases hm : m n with
  | error _ => simp
  | ok p =>
    rcases p with ⟨a, n₁⟩; constructor
    · intro hf; exact ⟨a, n₁, rfl, hf⟩
    · rintro ⟨a', n₁', heq, hf⟩
      injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hf
private theorem lm_map_sim {noPanic : Bool} {P P' : EnvPred} {n₁ n₂ m₁ m₂ : Nat}
    {act₁ act₂ : LM LExpr} {F₁ F₂ : LExpr → LExpr}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hact : LMSim noPanic P' m₁ m₂ act₁ act₂)
    (hF : ∀ e₁ e₂, WPRel noPanic P' e₁ e₂ → WPRel noPanic P (F₁ e₁) (F₂ e₂)) :
    ∀ {n₁' e₁}, (do let e ← act₁; pure (F₁ e)).run m₁ = .ok (e₁, n₁') →
      n₁ ≤ n₁' ∧ ∃ e₂ n₂', (do let e ← act₂; pure (F₂ e)).run m₂ = .ok (e₂, n₂') ∧ n₂ ≤ n₂' ∧
        WPRel noPanic P e₁ e₂ := by
  intro _ _ h; rw [lm_bind_run] at h; rcases h with ⟨b₁, q₁, hb₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hq₁, b₂, q₂, hb₂, hq₂, hwp⟩ := hact hb₁
  exact ⟨Nat.le_trans h₁ hq₁, F₂ b₂, q₂, by rw [lm_bind_run]; exact ⟨b₂, q₂, hb₂, rfl⟩,
    Nat.le_trans h₂ hq₂, hF b₁ b₂ hwp⟩
private theorem lm_bind2_sim {noPanic : Bool} {P P₁ P₂ : EnvPred} {n₁ n₂ m₁ m₂ : Nat}
    {a₁ a₂ b₁ b₂ : LM LExpr} {F₁ F₂ : LExpr → LExpr → LExpr}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (ha : LMSim noPanic P₁ m₁ m₂ a₁ a₂)
    (hb : ∀ q₁ q₂, m₁ ≤ q₁ → m₂ ≤ q₂ → LMSim noPanic P₂ q₁ q₂ b₁ b₂)
    (hF : ∀ e₁ e₂ f₁ f₂, WPRel noPanic P₁ e₁ e₂ → WPRel noPanic P₂ f₁ f₂ →
      WPRel noPanic P (F₁ e₁ f₁) (F₂ e₂ f₂)) :
    ∀ {n₁' e₁}, (do let e ← a₁; let f ← b₁; pure (F₁ e f)).run m₁ = .ok (e₁, n₁') →
      n₁ ≤ n₁' ∧ ∃ e₂ n₂', (do let e ← a₂; let f ← b₂; pure (F₂ e f)).run m₂ = .ok (e₂, n₂') ∧
        n₂ ≤ n₂' ∧ WPRel noPanic P e₁ e₂ := by
  intro _ _ h; rw [lm_bind_run] at h; rcases h with ⟨e₁, q₁, he₁, hrest⟩
  obtain ⟨hq₁, e₂, q₂, he₂, hq₂, hewp⟩ := ha he₁
  obtain ⟨hr₁, out₂, r₂, hout₂, hr₂, hwp⟩ :=
    lm_map_sim (Nat.le_trans h₁ hq₁) (Nat.le_trans h₂ hq₂) (hb q₁ q₂ hq₁ hq₂)
      (fun f₁ f₂ hfwp => hF e₁ e₂ f₁ f₂ hewp hfwp) hrest
  exact ⟨hr₁, out₂, r₂, by rw [lm_bind_run]; exact ⟨e₂, q₂, he₂, hout₂⟩, hr₂, hwp⟩
public theorem LMSim.ret {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rs : List Ty} {as₁ as₂ : List LArg} (has : ArgsSim P n₁ n₂ as₁ as₂) :
    LMSim noPanic P n₁ n₂ (pure (.ret rs as₁)) (pure (.ret rs as₂)) := by
  apply lm_pure_sim; rintro _ _ _ _ ρ₁ J₁ ρ₂ J₂ _ _ hp ⟨rfl, xs, hev, hQ⟩
  exact ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hp rs has]; exact hev, hQ⟩
public theorem LMSim.exit {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {f : Sym} {ts : List Ty} {as₁ as₂ : List LArg} (has : ArgsSim P n₁ n₂ as₁ as₂) :
    LMSim noPanic P n₁ n₂ (pure (.exit f ts as₁)) (pure (.exit f ts as₂)) := by
  apply lm_pure_sim; rintro _ _ _ _ ρ₁ J₁ ρ₂ J₂ _ _ hp ⟨xs, hev, hX⟩
  exact ⟨xs, by rw [evalArgs_eq_of_argsSim hp ts has]; exact hev, hX⟩
public theorem LMSim.jump {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {l₁ l₂ : Nat} {ts : List Ty} {as₁ as₂ : List LArg} (hl : LblSim P n₁ n₂ ts l₁ l₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    LMSim noPanic P n₁ n₂ (pure (.jump l₁ ts as₁)) (pure (.jump l₂ ts as₂)) := by
  apply lm_pure_sim; rintro _ _ _ _ ρ₁ J₁ ρ₂ J₂ m _ hp ⟨k₁, xs, hget, hev, hk⟩
  obtain ⟨k₂, hget₂, hk₂⟩ := hl.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget
  exact ⟨k₂, xs, hget₂, by rw [evalArgs_eq_of_argsSim hp ts has]; exact hev, hk₂ xs m hk⟩
private theorem toJump {noPanic : Bool} {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat} {t : Ty}
    {B₁ B₂ : (LArg → LM LExpr) → LM LExpr}
    (hB : CPS1Sim noPanic P n₁ n₂ B₁ B₂) (hl : LblSim P n₁ n₂ [t] l₁ l₂) :
    LMSim noPanic P n₁ n₂
      (B₁ fun r => pure (LExpr.jump l₁ [t] [r])) (B₂ fun r => pure (LExpr.jump l₂ [t] [r])) :=
  hB fun _ _ _ _ _ _ _ _ hL hr => LMSim.jump (hL hl) (ArgsSim.one hr)
private theorem toJump0 {noPanic : Bool} {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat}
    {W₁ W₂ : LM LExpr → LM LExpr}
    (hW : CPS0Sim noPanic P n₁ n₂ W₁ W₂) (hl : LblSim P n₁ n₂ [] l₁ l₂) :
    LMSim noPanic P n₁ n₂
      (W₁ (pure (LExpr.jump l₁ [] []))) (W₂ (pure (LExpr.jump l₂ [] []))) :=
  hW fun _ _ _ _ _ _ hL => LMSim.jump (hL hl) (ArgsSim.nil ..)
private theorem jnz_wp {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LArg}
    {t₁ t₂ f₁ f₂ : LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : WPRel noPanic P t₁ t₂) (hf : WPRel noPanic P f₁ f₂) :
    WPRel noPanic P (.jnz c₁ t₁ f₁) (.jnz c₂ t₂ f₂) :=
  fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨b, hev, htb, hfb⟩ =>
    ⟨b, by rw [hc.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev,
     fun hb => ht Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (htb hb),
     fun hb => hf Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hfb hb)⟩
public theorem LMSim.bind_jnz {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {tAct₁ tAct₂ fAct₁ fAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : LMSim noPanic P n₁ n₂ tAct₁ tAct₂)
    (hf : ∀ m₁ m₂, n₁ ≤ m₁ → n₂ ≤ m₂ → LMSim noPanic P m₁ m₂ fAct₁ fAct₂) :
    LMSim noPanic P n₁ n₂
      (do let t ← tAct₁; let f ← fAct₁; pure (.jnz c₁ t f))
      (do let t ← tAct₂; let f ← fAct₂; pure (.jnz c₂ t f)) :=
  lm_bind2_sim (Nat.le_refl _) (Nat.le_refl _) ht hf fun _ _ _ _ => jnz_wp hc
public theorem LMSim.bind_jnz_swap {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {fAct₁ fAct₂ tAct₁ tAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (hf : LMSim noPanic P n₁ n₂ fAct₁ fAct₂)
    (ht : ∀ m₁ m₂, n₁ ≤ m₁ → n₂ ≤ m₂ → LMSim noPanic P m₁ m₂ tAct₁ tAct₂) :
    LMSim noPanic P n₁ n₂
      (do let f ← fAct₁; let t ← tAct₁; pure (.jnz c₁ t f))
      (do let f ← fAct₂; let t ← tAct₂; pure (.jnz c₂ t f)) :=
  lm_bind2_sim (Nat.le_refl _) (Nat.le_refl _) hf ht fun _ _ _ _ hfwp htwp => jnz_wp hc htwp hfwp
/-! ### Core `Lower.lean` Builder Combinator Simulations -/
public theorem freshVar_run (t : Ty) (n : Nat) :
    (freshVar t).run n = .ok ({ id := n, name := "", ty := t }, n + 1) := rfl
public theorem fresh_run (n : Nat) : fresh.run n = .ok (n, n + 1) := rfl
private theorem lm_freshVar_run {α : Type} (t : Ty) (f : LVar → LM α) (n : Nat) :
    (freshVar t >>= f).run n = (f { id := n, name := "", ty := t }).run (n + 1) := rfl
private theorem lm_fresh_run {α : Type} (f : Nat → LM α) (n : Nat) :
    (fresh >>= f).run n = (f n).run (n + 1) := rfl
public theorem op1_concrete_sim {noPanic : Bool} {P : EnvPred} {u₁ u₂ : Nat}
    (t : Ty) {sig : List Ty} (code : OpCode sig [t]) {as₁ as₂ : List LArg}
    (has : ArgsSim P u₁ u₂ as₁ as₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : LMSim noPanic (P.pushVar u₁ u₂ t) (u₁ + 1) (u₂ + 1)
      (k₁ (.var u₁ t)) (k₂ (.var u₂ t))) :
    LMSim noPanic P u₁ u₂ (LeanLCNF.op1 t code as₁ k₁) (LeanLCNF.op1 t code as₂ k₂) := by
  intro _ _ h; dsimp only [LeanLCNF.op1] at h ⊢; rw [lm_freshVar_run] at h ⊢
  refine lm_map_sim (Nat.le_succ _) (Nat.le_succ _) hk ?_ h
  rintro _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, hev, hop⟩
  exact ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hp sig has]; exact hev,
    OpCode.wp_mono code xs (fun ⟨val, ()⟩ hr =>
      hwpk Γ Q X (ρ₁.set u₁ t val) J₁ (ρ₂.set u₂ t val) J₂ m hnp ⟨ρ₁, ρ₂, val, hp, rfl, rfl⟩ hr)
      hop⟩
public theorem op1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {sig : List Ty} (code : OpCode sig [t]) {as₁ as₂ : List LArg}
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (LeanLCNF.op1 t code as₁) (LeanLCNF.op1 t code as₂) :=
  fun hk => op1_concrete_sim t code has <|
    hk (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) (.var n₁ t) (.var n₂ t)
      (Nat.le_succ _) (Nat.le_succ _) (fun h => h.pushVar_old) (fun h => h.pushVar_old)
      (ArgSim.pushVar_new P n₁ n₂ t)
public theorem op2_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t u : Ty) {sig : List Ty} (code : OpCode sig [t, u]) {as₁ as₂ : List LArg}
    (has : ArgsSim P n₁ n₂ as₁ as₂) {k₁ k₂ : LArg → LArg → LM LExpr}
    (hk : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ s₁ s₂ : LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ → ArgSim P' m₁ m₂ s₁ s₂ →
      LMSim noPanic P' m₁ m₂ (k₁ r₁ s₁) (k₂ r₂ s₂)) : LMSim noPanic P n₁ n₂
      (LeanLCNF.op2 t u code as₁ k₁) (LeanLCNF.op2 t u code as₂ k₂) := by
  intro _ _ h; dsimp only [LeanLCNF.op2] at h ⊢
  rw [lm_freshVar_run, lm_freshVar_run] at h ⊢
  refine lm_map_sim (by omega) (by omega)
    (hk ((P.pushVar n₁ n₂ t).pushVar (n₁ + 1) (n₂ + 1) u) (n₁ + 2) (n₂ + 2)
      (.var n₁ t) (.var n₂ t) (.var (n₁ + 1) u) (.var (n₂ + 1) u) (by omega) (by omega)
      (fun h => h.pushVar_old.pushVar_old) (fun h => h.pushVar_old.pushVar_old)
      (ArgSim.pushVar_new P n₁ n₂ t).pushVar_old
      (ArgSim.pushVar_new (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) u)) ?_ h
  rintro _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, hev, hop⟩
  exact ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hp sig has]; exact hev,
    OpCode.wp_mono code xs (fun ⟨v, w, ()⟩ hr =>
      hwpk Γ Q X ((ρ₁.set n₁ t v).set (n₁ + 1) u w) J₁ ((ρ₂.set n₂ t v).set (n₂ + 1) u w) J₂ m
        hnp ⟨ρ₁.set n₁ t v, ρ₂.set n₂ t v, w, ⟨ρ₁, ρ₂, v, hp, rfl, rfl⟩, rfl, rfl⟩ hr) hop⟩
public theorem add64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (add64 a₁ b₁) (add64 a₂ b₂) :=
  op1_sim i64 (.add i64) (ArgsSim.two ha hb)
public theorem sub64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (sub64 a₁ b₁) (sub64 a₂ b₂) :=
  op1_sim i64 (.sub i64) (ArgsSim.two ha hb)
public theorem and64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (and64 a₁ b₁) (and64 a₂ b₂) :=
  op1_sim i64 (.and i64) (ArgsSim.two ha hb)
public theorem or64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (or64 a₁ b₁) (or64 a₂ b₂) := op1_sim i64 (.or i64) (ArgsSim.two ha hb)
public theorem shl64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (shl64 a₁ b₁) (shl64 a₂ b₂) :=
  op1_sim i64 (.shl i64) (ArgsSim.two ha hb)
public theorem lshr64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (lshr64 a₁ b₁) (lshr64 a₂ b₂) :=
  op1_sim i64 (.lshr i64) (ArgsSim.two ha hb)
public theorem cmpOp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (cmpOp o w a₁ b₁) (cmpOp o w a₂ b₂) :=
  op1_sim .bool (.cmp o (.bits w)) (ArgsSim.two ha hb)
public theorem addrOf_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg} (off : Nat)
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (addrOf x₁ off) (addrOf x₂ off) := by
  unfold addrOf; by_cases h : (off == 0) = true
  · simp only [h, ↓reduceIte]; exact CPS1Sim.pure hx
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact add64_sim hx (ArgSim.imm P n₁ n₂ _ _)
public theorem loadAt_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {x₁ x₂ : LArg} (off : Nat) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (loadAt t x₁ off) (loadAt t x₂ off) := by
  intro k₁ k₂ hk; dsimp only [loadAt]
  refine addrOf_sim off hx fun P₁ m₁ m₂ a₁ a₂ hm₁ hm₂ hA hL ha _ _ h => ?_
  rw [lm_freshVar_run] at h ⊢
  refine lm_map_sim (Nat.le_succ _) (Nat.le_succ _)
    (hk (P₁.pushVar m₁ m₂ t) (m₁ + 1) (m₂ + 1) (.var m₁ t) (.var m₂ t)
      (Nat.le_trans hm₁ (Nat.le_succ _)) (Nat.le_trans hm₂ (Nat.le_succ _))
      (fun h => (hA h).pushVar_old) (fun h => (hL h).pushVar_old)
      (ArgSim.pushVar_new P₁ m₁ m₂ t)) ?_ h
  rintro _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, p, hev, val, hload, hwpb⟩
  exact ⟨rfl, p, by rw [ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp i64]; exact hev, val, hload,
    hwpk Γ Q X (ρ₁.set m₁ t val) J₁ (ρ₂.set m₂ t val) J₂ m hnp ⟨ρ₁, ρ₂, val, hp, rfl, rfl⟩ hwpb⟩
public theorem storeAt_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {v₁ v₂ x₁ x₂ : LArg} (off : Nat)
    (hv : ArgSim P n₁ n₂ v₁ v₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS0Sim noPanic P n₁ n₂ (storeAt t v₁ x₁ off) (storeAt t v₂ x₂ off) := by
  intro k₁ k₂ hk; dsimp only [storeAt]
  refine addrOf_sim off hx fun P₁ m₁ m₂ a₁ a₂ hm₁ hm₂ hA hL ha => ?_
  refine lm_map_sim (Nat.le_refl _) (Nat.le_refl _) (hk P₁ m₁ m₂ hm₁ hm₂ hA hL) ?_
  rintro _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨xval, p, hevv, heva, hok, hwpb⟩
  exact ⟨xval, p, by rw [(hA hv).2.2.2 ρ₁ J₁ ρ₂ J₂ hp t]; exact hevv,
    by rw [ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp i64]; exact heva, hok,
    hwpk Γ Q X ρ₁ J₁ ρ₂ J₂ (storeMem m t p xval) hnp hp hwpb⟩
public theorem callN_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (f : Sym) (as bs : List Ty) {args₁ args₂ : List LArg} (hargs : ArgsSim P n₁ n₂ args₁ args₂)
    {k₁ k₂ : List LArg → LM LExpr} (hk : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (rs₁ rs₂ : List LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      rs₁.length = bs.length → rs₂.length = bs.length →
      ArgsSim P' m₁ m₂ rs₁ rs₂ →
      LMSim noPanic P' m₁ m₂ (k₁ rs₁) (k₂ rs₂)) :
    LMSim noPanic P n₁ n₂ (callN f as bs args₁ k₁) (callN f as bs args₂ k₂) := by
  intro _ _ h; dsimp only [callN] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨vs₁, m₁, hvs₁, h1⟩
  rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hvs₁; rcases hvs₁ with ⟨rfl, rfl⟩
  have hl (n : Nat) : ((mkFreshVars bs n).map vArg).length = bs.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hs₁, e₂, q₂, he₂, hs₂, hwp⟩ :=
    lm_map_sim (F₁ := LExpr.call f as bs args₁ (mkFreshVars bs n₁))
      (F₂ := LExpr.call f as bs args₂ (mkFreshVars bs n₂))
      (Nat.le_add_right n₁ bs.length) (Nat.le_add_right n₂ bs.length)
      (hk (P.pushVars n₁ n₂ bs) (n₁ + bs.length) (n₂ + bs.length)
        ((mkFreshVars bs n₁).map vArg) ((mkFreshVars bs n₂).map vArg)
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) (fun h => h.pushVars_old)
        (fun h => h.pushVars_old) (hl n₁) (hl n₂) (ArgSim.pushVars_new P bs n₁ n₂))
      (fun _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, hev, Ppost, Epost, hΓ, hP, hE⟩ =>
        ⟨mkFreshVars_map_ty bs n₂, xs, by rw [evalArgs_eq_of_argsSim hp as hargs]; exact hev,
         Ppost, Epost, hΓ, fun r m' hr => hwpk Γ Q X (ρ₁.bind (mkFreshVars bs n₁) bs r) J₁
           (ρ₂.bind (mkFreshVars bs n₂) bs r) J₂ m' hnp ⟨ρ₁, ρ₂, r, hp, rfl, rfl⟩ (hP r m' hr),
         hE⟩) h1
  exact ⟨hs₁, e₂, q₂, by rw [lm_bind_run]; exact ⟨_, _, mapM_freshVar_run bs n₂, he₂⟩, hs₂, hwp⟩
private theorem list_len_one {α : Type} : ∀ {xs : List α}, xs.length = 1 → ∃ x, xs = [x]
  | [x], _ => ⟨x, rfl⟩
public theorem call1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (f : Sym) (as : List Ty) (b : Ty) {args₁ args₂ : List LArg}
    (hargs : ArgsSim P n₁ n₂ args₁ args₂) :
    CPS1Sim noPanic P n₁ n₂ (call1 f as b args₁) (call1 f as b args₂) := by
  intro k₁ k₂ hk; dsimp only [call1]
  refine callN_sim f as [b] hargs fun P' m₁ m₂ rs₁ rs₂ hm₁ hm₂ hA hL hl₁ hl₂ hrs => ?_
  obtain ⟨r₁, rfl⟩ := list_len_one hl₁; obtain ⟨r₂, rfl⟩ := list_len_one hl₂
  exact hk P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hrs.1
public theorem call0_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (f : Sym) (as : List Ty) {args₁ args₂ : List LArg} (hargs : ArgsSim P n₁ n₂ args₁ args₂) :
    CPS0Sim noPanic P n₁ n₂ (call0 f as args₁) (call0 f as args₂) := by
  intro k₁ k₂ hk; dsimp only [call0]
  exact callN_sim f as [] hargs fun P' m₁ m₂ _ _ hm₁ hm₂ hA hL _ _ _ =>
    hk P' m₁ m₂ hm₁ hm₂ hA hL
private theorem jenv_set_cast {us ts : List Ty} (h : us = ts) (J : JEnv) (n : Nat) (K : Cont us) :
    J.set n us K = J.set n ts (h ▸ K) := by
  subst h; rfl
private theorem venv_bind_cast {us ts : List Ty} (h : us = ts) (ρ : VEnv) (ps : List LVar)
    (xs : Tup Val ts) : ρ.bind ps us (h.symm ▸ xs) = ρ.bind ps ts xs := by
  subst h; rfl
private theorem cont_apply_cast {us ts : List Ty} (h : us = ts) (K : Cont us)
    (xs : Tup Val ts) (m : Mem 64) : K (h.symm ▸ xs) m → (h ▸ K) xs m := by
  subst h; exact id
public theorem group1_wp_sim {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {n₁ n₂ : Nat} {ps₁ ps₂ : List LVar} {blk₁ blk₂ body₁ body₂ : LExpr}
    {ρ₁ ρ₂ : VEnv} {J₁ J₂ : JEnv} {m : Mem 64}
    (hty₁ : ps₁.map (·.ty) = ts) (hty₂ : ps₂.map (·.ty) = ts)
    (hB : ∀ (xs : Tup Val ts) (m' : Mem 64) (K₂ : Cont ts),
      LExpr.wp Γ Q X blk₁ (ρ₁.bind ps₁ ts xs) (J₁.set n₁ ts K₂) m' →
      LExpr.wp Γ Q X blk₂ (ρ₂.bind ps₂ ts xs) (J₂.set n₂ ts K₂) m') (hK : ∀ (K₂ : Cont ts),
      LExpr.wp Γ Q X body₁ ρ₁ (J₁.set n₁ ts K₂) m →
      LExpr.wp Γ Q X body₂ ρ₂ (J₂.set n₂ ts K₂) m)
    (hG : LExpr.wp Γ Q X (.group [(n₁, ps₁, blk₁)] body₁) ρ₁ J₁ m) :
    LExpr.wp Γ Q X (.group [(n₂, ps₂, blk₂)] body₂) ρ₂ J₂ m := by
  dsimp only [LExpr.wp, LExpr.closed, lBlockSig, lBlockIds, List.map, JEnv.bind] at hG ⊢
  subst hty₁; intro ⟨K₂, ()⟩ ⟨hcl₂, _⟩
  let K₂' : Cont (ps₁.map (·.ty)) := hty₂ ▸ K₂
  have hset₂ : J₂.set n₂ (ps₂.map (·.ty)) K₂ = J₂.set n₂ (ps₁.map (·.ty)) K₂' :=
    jenv_set_cast hty₂ J₂ n₂ K₂
  have hcl₁ : ∀ xs m',
      LExpr.wp Γ Q X blk₁ (ρ₁.bind ps₁ (ps₁.map (·.ty)) xs)
        (J₁.set n₁ (ps₁.map (·.ty)) K₂') m' → K₂' xs m' := by
    intro xs m' hwb₁
    have hwb₂ := hB xs m' K₂' hwb₁
    rw [← hset₂, ← venv_bind_cast hty₂ ρ₂ ps₂ xs] at hwb₂
    exact cont_apply_cast hty₂ K₂ xs m' (hcl₂ (hty₂.symm ▸ xs) m' hwb₂)
  have hbody := hK K₂' (hG (K₂', ()) ⟨hcl₁, trivial⟩)
  rw [← hset₂] at hbody; exact hbody
public theorem withJoin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (ts : List Ty) {rest₁ rest₂ : List LArg → LM LExpr}
    {pre₁ pre₂ : (List LArg → LExpr) → LM LExpr}
    (hrest : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (ps₁ ps₂ : List LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us l₁ l₂}, LblSim P n₁ n₂ us l₁ l₂ → LblSim P' m₁ m₂ us l₁ l₂) →
      ps₁.length = ts.length → ps₂.length = ts.length →
      ArgsSim P' m₁ m₂ ps₁ ps₂ →
      LMSim noPanic P' m₁ m₂ (rest₁ ps₁) (rest₂ ps₂))
    (hpre : ∀ (P' : EnvPred) (m₁ m₂ l₁ l₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us a b}, LblSim P n₁ n₂ us a b → LblSim P' m₁ m₂ us a b) →
      LblSim P' m₁ m₂ ts l₁ l₂ →
      LMSim noPanic P' m₁ m₂
        (pre₁ (fun args => .jump l₁ ts args))
        (pre₂ (fun args => .jump l₂ ts args))) :
    LMSim noPanic P n₁ n₂ (withJoin ts rest₁ pre₁) (withJoin ts rest₂ pre₂) := by
  intro _ _ h; dsimp only [withJoin] at h ⊢; rw [lm_fresh_run] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨ps₁, m₁, hps₁, h2⟩
  rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hps₁; rcases hps₁ with ⟨rfl, rfl⟩
  let Pl := P.pushLbl n₁ n₂ ts
  have hl (n : Nat) : ((mkFreshVars ts (n + 1)).map vArg).length = ts.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hr₁, e₂, r₂, he₂, hr₂, hwp⟩ :=
    lm_bind2_sim (F₁ := fun blk body => .group [(n₁, mkFreshVars ts (n₁ + 1), blk)] body)
      (F₂ := fun blk body => .group [(n₂, mkFreshVars ts (n₂ + 1), blk)] body)
      (by omega : n₁ ≤ n₁ + 1 + ts.length) (by omega : n₂ ≤ n₂ + 1 + ts.length)
      (hrest (Pl.pushVars (n₁ + 1) (n₂ + 1) ts) (n₁ + 1 + ts.length) (n₂ + 1 + ts.length)
        ((mkFreshVars ts (n₁ + 1)).map vArg) ((mkFreshVars ts (n₂ + 1)).map vArg)
        (by omega) (by omega) (fun h => h.pushLbl_old.pushVars_old)
        (fun h => h.pushLbl_old.pushVars_old) (hl n₁) (hl n₂)
        (ArgSim.pushVars_new Pl ts (n₁ + 1) (n₂ + 1)))
      (fun q₁ q₂ hq₁ hq₂ => hpre Pl q₁ q₂ n₁ n₂ (by omega) (by omega)
        (fun h => h.pushLbl_old.le (by omega) (by omega))
        (fun h => h.pushLbl_old.le (by omega) (by omega))
        ((LblSim.pushLbl_new P n₁ n₂ ts).le (by omega) (by omega)))
      (fun _ _ _ _ hwpBlk hwpBody Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp =>
        group1_wp_sim (mkFreshVars_map_ty ts (n₁ + 1)) (mkFreshVars_map_ty ts (n₂ + 1))
          (fun xs m' K₂ hwb₁ => hwpBlk Γ Q X (ρ₁.bind (mkFreshVars ts (n₁ + 1)) ts xs)
            (J₁.set n₁ ts K₂) (ρ₂.bind (mkFreshVars ts (n₂ + 1)) ts xs) (J₂.set n₂ ts K₂) m' hnp
            ⟨ρ₁, ρ₂, xs, ⟨J₁, J₂, K₂, hp, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
          (fun K₂ hwb₁ => hwpBody Γ Q X ρ₁ (J₁.set n₁ ts K₂) ρ₂ (J₂.set n₂ ts K₂) m hnp
            ⟨J₁, J₂, K₂, hp, rfl, rfl⟩ hwb₁) hwp) h2
  exact ⟨hr₁, e₂, r₂, by rw [lm_bind_run]; exact ⟨_, _, mapM_freshVar_run ts (n₂ + 1), he₂⟩,
    hr₂, hwp⟩
public theorem withJoin1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (t : Ty)
    {pre₁ pre₂ : (LArg → LExpr) → LM LExpr} (hpre : ∀ (P' : EnvPred) (m₁ m₂ l₁ l₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us a b}, LblSim P n₁ n₂ us a b → LblSim P' m₁ m₂ us a b) →
      LblSim P' m₁ m₂ [t] l₁ l₂ →
      LMSim noPanic P' m₁ m₂
        (pre₁ (fun r => .jump l₁ [t] [r]))
        (pre₂ (fun r => .jump l₂ [t] [r]))) :
    CPS1Sim noPanic P n₁ n₂ (fun k => withJoin1 t k pre₁) (fun k => withJoin1 t k pre₂) := by
  intro k₁ k₂ hk; dsimp only [withJoin1]
  refine withJoin_sim [t] (fun P' m₁ m₂ ps₁ ps₂ hm₁ hm₂ hA hL hl₁ hl₂ hps => ?_) hpre
  obtain ⟨r₁, rfl⟩ := list_len_one hl₁; obtain ⟨r₂, rfl⟩ := list_len_one hl₂
  exact hk P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hps.1
public theorem LMSim.bind_jnz_left {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {tAct₁ tAct₂ : LM LExpr} {f₁ f₂ : LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : LMSim noPanic P n₁ n₂ tAct₁ tAct₂)
    (hf : ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
      (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
      LExpr.wp Γ Q X f₁ ρ₁ J₁ m → LExpr.wp Γ Q X f₂ ρ₂ J₂ m) : LMSim noPanic P n₁ n₂
      (do let t ← tAct₁; pure (.jnz c₁ t f₁)) (do let t ← tAct₂; pure (.jnz c₂ t f₂)) :=
  lm_map_sim (Nat.le_refl _) (Nat.le_refl _) ht fun _ _ htwp => jnz_wp hc htwp hf
public theorem LMSim.bind_jnz_right {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {t₁ t₂ : LExpr} {fAct₁ fAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
      (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
      LExpr.wp Γ Q X t₁ ρ₁ J₁ m → LExpr.wp Γ Q X t₂ ρ₂ J₂ m)
    (hf : LMSim noPanic P n₁ n₂ fAct₁ fAct₂) : LMSim noPanic P n₁ n₂
      (do let f ← fAct₁; pure (.jnz c₁ t₁ f)) (do let f ← fAct₂; pure (.jnz c₂ t₂ f)) :=
  lm_map_sim (Nat.le_refl _) (Nat.le_refl _) hf fun _ _ hfwp => jnz_wp hc ht hfwp
public theorem jump_wp_sim {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat} {ts : List Ty} {as₁ as₂ : List LArg}
    (hl : LblSim P n₁ n₂ ts l₁ l₂) (has : ArgsSim P n₁ n₂ as₁ as₂)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ρ₁ ρ₂ : VEnv} {J₁ J₂ : JEnv} {m : Mem 64} (hp : P ρ₁ J₁ ρ₂ J₂)
    (hwp : LExpr.wp Γ Q X (.jump l₁ ts as₁) ρ₁ J₁ m) :
    LExpr.wp Γ Q X (.jump l₂ ts as₂) ρ₂ J₂ m := by
  rcases hwp with ⟨k₁, xs, hget, hev, hk⟩
  obtain ⟨k₂, hget₂, hk₂⟩ := hl.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget
  exact ⟨k₂, xs, hget₂, by rw [evalArgs_eq_of_argsSim hp ts has]; exact hev, hk₂ xs m hk⟩
private theorem jump_wp {noPanic : Bool} {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat}
    {ts : List Ty} {as₁ as₂ : List LArg} (hl : LblSim P n₁ n₂ ts l₁ l₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) : WPRel noPanic P (.jump l₁ ts as₁) (.jump l₂ ts as₂) :=
  fun _ _ _ _ _ _ _ _ _ _ hp => jump_wp_sim hl has hp
public theorem isScalarObj_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (isScalarObj x₁) (isScalarObj x₂) :=
  CPS1Sim.bind (and64_sim hx (ArgSim.imm ..)) fun _ _ _ _ _ _ _ _ _ hb =>
    cmpOp_sim .ne 64 hb (ArgSim.imm ..)
public theorem convW_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (m n : Nat) {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (convW m n x₁) (convW m n x₂) := by
  unfold convW
  by_cases h1 : (m == n) = true
  · simp only [h1, ↓reduceIte]; exact CPS1Sim.pure hx
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : m < n
    · simp only [h2, ↓reduceIte]; exact op1_sim (.bits n) (.zext m n) (ArgsSim.one hx)
    · simp only [h2, ↓reduceIte]; exact op1_sim (.bits n) (.trunc m n) (ArgsSim.one hx)
public theorem argsSim_append {P : EnvPred} {n₁ n₂ : Nat} : ∀ {xs₁ xs₂ ys₁ ys₂ : List LArg},
      ArgsSim P n₁ n₂ xs₁ xs₂ → ArgsSim P n₁ n₂ ys₁ ys₂ → ArgsSim P n₁ n₂ (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | _ :: _, _ :: _, _, _, ⟨hx, hxs⟩, hy => ⟨hx, argsSim_append hxs hy⟩
  | [], _ :: _, _, _, hx, _ | _ :: _, [], _, _, hx, _ => False.elim hx
public theorem argsSim_length {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {xs₁ xs₂ : List LArg}, ArgsSim P n₁ n₂ xs₁ xs₂ → xs₁.length = xs₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (argsSim_length h)
  | [], _ :: _, h | _ :: _, [], h => False.elim h
private theorem rtCall1_go_sim {noPanic : Bool} {fn : Sym} {resW : Nat} :
    ∀ {as₁ as₂ : List LArg} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg} {acc₁ acc₂ : List LArg},
      ArgSim P n₁ n₂ rt₁ rt₂ → ArgsSim P n₁ n₂ as₁ as₂ → ArgsSim P n₁ n₂ acc₁ acc₂ →
      CPS1Sim noPanic P n₁ n₂ (fun k => rtCall1.go rt₁ fn resW k as₁ acc₁)
        (fun k => rtCall1.go rt₂ fn resW k as₂ acc₂)
  | [], [], _, _, _, _, _, _, _, hrt, _, hacc => fun hk => by
    dsimp only [rtCall1.go]; rw [argsSim_length hacc]
    exact CPS1Sim.bind (call1_sim fn _ i64 (ArgsSim.cons hrt hacc))
      (fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 resW hr) hk
  | _ :: _, a₂ :: _, _, _, _, _, _, _, _, hrt, ⟨ha, hrest⟩, hacc => fun hk => by
    dsimp only [rtCall1.go]; rw [ha.2.2.1]
    exact CPS1Sim.bind (convW_sim (argBitsWidth a₂) 64 ha) (fun _ _ _ _ _ _ _ hA _ hx =>
      rtCall1_go_sim (hA hrt) (ArgsSim.lift hA hrest)
        (argsSim_append (ArgsSim.lift hA hacc) (ArgsSim.one hx))) hk
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _
  | _ :: _, [], _, _, _, _, _, _, _, _, h, _ => False.elim h
public theorem rtCall1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (fn : Sym) {as₁ as₂ : List LArg} (resW : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (rtCall1 rt₁ fn as₁ resW) (rtCall1 rt₂ fn as₂ resW) :=
  rtCall1_go_sim hrt has (ArgsSim.nil ..)
public theorem boolToU8_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {b₁ b₂ : LArg}
    (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂ (boolToU8 b₁) (boolToU8 b₂) :=
  op1_sim i8 (.ofBool 8) (ArgsSim.one hb)
public theorem boxSmall_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (boxSmall x₁) (boxSmall x₂) :=
  CPS1Sim.bind (shl64_sim hx (ArgSim.imm ..)) fun _ _ _ _ _ _ _ _ _ hs =>
    or64_sim hs (ArgSim.imm ..)
public theorem incRef_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg} (n : Nat)
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS0Sim noPanic P n₁ n₂ (incRef x₁ n) (incRef x₂ n) := by
  intro k₁ k₂ hk; dsimp only [incRef]
  refine loadAt_sim i32 0 hx fun P₁ m₁ m₂ rc₁ rc₂ hm₁ hm₂ hA₁ hL₁ hrc => ?_
  refine cmpOp_sim .sgt 32 hrc (ArgSim.imm ..) fun P₂ q₁ q₂ pos₁ pos₂ hq₁ hq₂ hA₂ hL₂ hpos => ?_
  refine op1_sim i32 (.ofBool 32) (ArgsSim.one hpos) fun P₃ s₁ s₂ b₁ b₂ hs₁ hs₂ hA₃ hL₃ hb => ?_
  have hStep : CPS1Sim noPanic P₃ s₁ s₂
      (if n == 1 then fun k' => k' b₁ else LeanLCNF.op1 i32 (.mul i32) [b₁, imm 32 n])
      (if n == 1 then fun k' => k' b₂ else LeanLCNF.op1 i32 (.mul i32) [b₂, imm 32 n]) := by
    cases n == 1
    · exact op1_sim i32 (.mul i32) (ArgsSim.two hb (imm_sim ..))
    · exact CPS1Sim.pure hb
  apply hStep; intro P₄ u₁ u₂ d₁ d₂ hu₁ hu₂ hA₄ hL₄ hd
  apply op1_sim i32 (.add i32) (ArgsSim.two (hA₄ (hA₃ (hA₂ hrc))) hd)
  intro P₅ v₁ v₂ rc₁' rc₂' hv₁ hv₂ hA₅ hL₅ hrc'
  apply storeAt_sim i32 0 hrc' (hA₅ (hA₄ (hA₃ (hA₂ (hA₁ hx))))); intro P₆ w₁ w₂ hw₁ hw₂ hA₆ hL₆
  exact hk P₆ w₁ w₂ (by omega) (by omega)
    (fun h => hA₆ (hA₅ (hA₄ (hA₃ (hA₂ (hA₁ h))))))
    (fun h => hL₆ (hL₅ (hL₄ (hL₃ (hL₂ (hL₁ h))))))
public theorem decRefJ_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) (hl : LblSim P n₁ n₂ [] l₁ l₂) :
    LMSim noPanic P n₁ n₂
      (decRefJ rt₁ x₁ (.jump l₁ [] [])) (decRefJ rt₂ x₂ (.jump l₂ [] [])) := by
  dsimp only [decRefJ]; apply loadAt_sim i32 0 hx; intro P₁ m₁ m₂ rc₁ rc₂ _ _ hA₁ hL₁ hrc
  apply cmpOp_sim .eq 32 hrc (imm_sim ..); intro P₂ q₁ q₂ is1₁ is1₂ _ _ hA₂ hL₂ his1
  refine LMSim.bind_jnz his1
    (toJump0 (call0_sim "lcnf_dec_ref_cold" [i64, i64]
      (ArgsSim.two (hA₂ (hA₁ hrt)) (hA₂ (hA₁ hx)))) (hL₂ (hL₁ hl)))
    fun s₁ s₂ hs₁ hs₂ => ?_
  have hrc' := (hA₂ hrc).le hs₁ hs₂
  have hx' := (hA₂ (hA₁ hx)).le hs₁ hs₂; have hl' := (hL₂ (hL₁ hl)).le hs₁ hs₂
  apply cmpOp_sim .sgt 32 hrc' (imm_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ hgt
  apply op1_sim i32 (.ofBool 32) (ArgsSim.one hgt); intro _ _ _ _ _ _ _ hA₄ hL₄ hb
  apply op1_sim i32 (.sub i32) (ArgsSim.two (hA₄ (hA₃ hrc')) hb); intro _ _ _ _ _ _ _ hA₅ hL₅ hrc''
  exact toJump0 (storeAt_sim i32 0 hrc'' (hA₅ (hA₄ (hA₃ hx')))) (hL₅ (hL₄ (hL₃ hl')))
private theorem skipIfScalar_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    {b₁ b₂ : LExpr → LM LExpr} (hx : ArgSim P n₁ n₂ x₁ x₂)
    (hb : ∀ (P' : EnvPred) (m₁ m₂ l₁ l₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us a b}, LblSim P n₁ n₂ us a b → LblSim P' m₁ m₂ us a b) →
      LblSim P' m₁ m₂ [] l₁ l₂ →
      LMSim noPanic P' m₁ m₂ (b₁ (.jump l₁ [] [])) (b₂ (.jump l₂ [] []))) :
    CPS0Sim noPanic P n₁ n₂
      (fun k => isScalarObj x₁ fun s => withJoin [] (fun _ => k) fun j => do
        let e ← b₁ (j []); pure (.jnz s (j []) e))
      (fun k => isScalarObj x₂ fun s => withJoin [] (fun _ => k) fun j => do
        let e ← b₂ (j []); pure (.jnz s (j []) e)) := fun hk =>
  isScalarObj_sim hx fun _ _ _ _ _ hm₁ hm₂ hA₁ hL₁ hs =>
    withJoin_sim []
      (fun P₂ q₁ q₂ _ _ hq₁ hq₂ hA₂ hL₂ _ _ _ =>
        hk P₂ q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
          (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)))
      (fun P₂ q₁ q₂ l₁ l₂ hq₁ hq₂ hA₂ hL₂ hl =>
        LMSim.bind_jnz_right (hA₂ hs) (jump_wp hl (ArgsSim.nil ..))
          (hb P₂ q₁ q₂ l₁ l₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
            (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hl))
public theorem emitInc_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (ty : LcTy) (n : Nat) (chk : Bool) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS0Sim noPanic P n₁ n₂ (emitInc x₁ ty n chk) (emitInc x₂ ty n chk) := by
  intro k₁ k₂ hk; dsimp only [emitInc]; split
  · exact CPS0Sim.id hk
  · split
    · exact incRef_sim n hx hk
    · exact skipIfScalar_sim (b₁ := fun e => incRef x₁ n (pure e))
        (b₂ := fun e => incRef x₂ n (pure e)) hx
        (fun _ _ _ _ _ _ _ hA _ hl => toJump0 (incRef_sim n (hA hx)) hl) hk
public theorem emitDec1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (ty : LcTy) (chk : Bool) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS0Sim noPanic P n₁ n₂ (emitDec1 rt₁ x₁ ty chk) (emitDec1 rt₂ x₂ ty chk) := by
  intro k₁ k₂ hk; dsimp only [emitDec1]; split
  · exact CPS0Sim.id hk
  · split
    · exact withJoin_sim [] (fun P₂ q₁ q₂ _ _ hq₁ hq₂ hA₂ hL₂ _ _ _ => hk P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂)
        (fun _ _ _ _ _ _ _ hA₂ _ hl => decRefJ_sim (hA₂ hrt) (hA₂ hx) hl)
    · exact skipIfScalar_sim (b₁ := decRefJ rt₁ x₁) (b₂ := decRefJ rt₂ x₂) hx
        (fun _ _ _ _ _ _ _ hA _ hl => decRefJ_sim (hA hrt) (hA hx) hl) hk
public theorem emitDec_sim {noPanic : Bool} (ty : LcTy) (chk : Bool) :
    ∀ (n : Nat) {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg},
      ArgSim P n₁ n₂ rt₁ rt₂ → ArgSim P n₁ n₂ x₁ x₂ →
      CPS0Sim noPanic P n₁ n₂ (emitDec rt₁ x₁ ty n chk) (emitDec rt₂ x₂ ty n chk)
  | 0, _, _, _, _, _, _, _, _, _ => CPS0Sim.id
  | n + 1, _, _, _, _, _, _, _, hrt, hx =>
    CPS0Sim.comp (emitDec1_sim ty chk hrt hx) fun _ _ _ _ _ hA _ =>
      emitDec_sim ty chk n (hA hrt) (hA hx)
public theorem allocObj_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (sz hdr : Nat) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) :
    CPS1Sim noPanic P n₁ n₂ (allocObj rt₁ sz hdr) (allocObj rt₂ sz hdr) :=
  CPS1Sim.bind0 (call1_sim "lcnf_alloc" [i64, i64] i64 (ArgsSim.two hrt (ArgSim.imm ..)))
    fun _ _ _ _ _ _ _ _ _ hp => storeAt_sim i64 0 (ArgSim.imm ..) hp
public theorem storeFields_sim {noPanic : Bool} :
    ∀ {vs₁ vs₂ : List LArg} (off : Nat) {P : EnvPred} {n₁ n₂ : Nat} {p₁ p₂ : LArg},
      ArgSim P n₁ n₂ p₁ p₂ → ArgsSim P n₁ n₂ vs₁ vs₂ →
      CPS0Sim noPanic P n₁ n₂ (storeFields p₁ off vs₁) (storeFields p₂ off vs₂)
  | [], [], _, _, _, _, _, _, _, _ => CPS0Sim.id
  | _ :: _, _ :: _, off, _, _, _, _, _, hp, ⟨hv, hvs⟩ =>
    CPS0Sim.comp (storeAt_sim i64 off hv hp) fun _ _ _ _ _ hA _ =>
      storeFields_sim (off + 8) (hA hp) (ArgsSim.lift hA hvs)
  | [], _ :: _, _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, _, h => False.elim h
public theorem boxU64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (boxU64 rt₁ x₁) (boxU64 rt₂ x₂) :=
  CPS1Sim.bind0 (allocObj_sim 16 (1 + 16 * 2 ^ 32) hrt)
    fun _ _ _ _ _ _ _ hA _ hp => storeAt_sim i64 8 (hA hx) hp
public theorem tagBin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (fn : Sym) (code resW : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    {fast₁ fast₂ : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ (P' : EnvPred) (q₁ q₂ l₁ l₂ : Nat) (slow₁ slow₂ : LM LExpr),
      n₁ ≤ q₁ → n₂ ≤ q₂ →
      (∀ {x₁ x₂}, ArgSim P n₁ n₂ x₁ x₂ → ArgSim P' q₁ q₂ x₁ x₂) →
      (∀ {us x y}, LblSim P n₁ n₂ us x y → LblSim P' q₁ q₂ us x y) →
      LblSim P' q₁ q₂ [.bits resW] l₁ l₂ →
      (∀ (P'' : EnvPred) (u₁ u₂ : Nat),
        q₁ ≤ u₁ → q₂ ≤ u₂ →
        (∀ {x₁ x₂}, ArgSim P' q₁ q₂ x₁ x₂ → ArgSim P'' u₁ u₂ x₁ x₂) →
        (∀ {us x y}, LblSim P' q₁ q₂ us x y → LblSim P'' u₁ u₂ us x y) →
        LMSim noPanic P'' u₁ u₂ slow₁ slow₂) →
      LMSim noPanic P' q₁ q₂
        (fast₁ slow₁ (fun r => .jump l₁ [.bits resW] [r]))
        (fast₂ slow₂ (fun r => .jump l₂ [.bits resW] [r]))) : CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ fn code resW a₁ b₁ fast₁)
      (tagBin rt₂ fn code resW a₂ b₂ fast₂) := by
  intro k₁ k₂ hk; dsimp only [tagBin]; apply and64_sim ha hb
  intro P₁ m₁ m₂ ab₁ ab₂ hm₁ hm₂ hA₁ hL₁ hab; apply isScalarObj_sim hab
  intro P₂ s₁ s₂ both₁ both₂ hs₁ hs₂ hA₂ hL₂ hboth
  refine withJoin1_sim (.bits resW) (fun P₃ q₁ q₂ l₁ l₂ hq₁ hq₂ hA₃ hL₃ hl => ?_)
    (fun P₃ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₃ hL₃ hr =>
      hk P₃ q₁ q₂ r₁ r₂ (by omega) (by omega)
        (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hr)
  have hSlow : ∀ (P'' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x₁ x₂}, ArgSim P₃ q₁ q₂ x₁ x₂ → ArgSim P'' u₁ u₂ x₁ x₂) →
      (∀ {us x y}, LblSim P₃ q₁ q₂ us x y → LblSim P'' u₁ u₂ us x y) →
      LMSim noPanic P'' u₁ u₂
        (call1 fn [i64, i64, i64, i64] i64 [rt₁, imm64 code, a₁, b₁] fun r =>
          convW 64 resW r fun r' => pure (.jump l₁ [.bits resW] [r']))
        (call1 fn [i64, i64, i64, i64] i64 [rt₂, imm64 code, a₂, b₂] fun r =>
          convW 64 resW r fun r' => pure (.jump l₂ [.bits resW] [r'])) := by
    intro _ _ _ _ _ hAS hLS
    exact toJump (CPS1Sim.bind (call1_sim fn [i64, i64, i64, i64] i64 (ArgsSim.four
      (hAS (hA₃ (hA₂ (hA₁ hrt)))) (imm64_sim ..) (hAS (hA₃ (hA₂ (hA₁ ha))))
      (hAS (hA₃ (hA₂ (hA₁ hb)))))) fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 resW hr) (hLS hl)
  apply LMSim.bind_jnz (hA₃ hboth)
  · exact hfast P₃ q₁ q₂ l₁ l₂ _ _ (by omega) (by omega)
      (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hl hSlow
  · exact fun u₁ u₂ hu₁ hu₂ =>
      hSlow P₃ u₁ u₂ hu₁ hu₂ (fun h => h.le hu₁ hu₂) (fun h => h.le hu₁ hu₂)
public theorem natBin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (op : String) (resW : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    {fast₁ fast₂ : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ (P' : EnvPred) (q₁ q₂ l₁ l₂ : Nat) (slow₁ slow₂ : LM LExpr),
      n₁ ≤ q₁ → n₂ ≤ q₂ →
      (∀ {x₁ x₂}, ArgSim P n₁ n₂ x₁ x₂ → ArgSim P' q₁ q₂ x₁ x₂) →
      (∀ {us x y}, LblSim P n₁ n₂ us x y → LblSim P' q₁ q₂ us x y) →
      LblSim P' q₁ q₂ [.bits resW] l₁ l₂ →
      (∀ (P'' : EnvPred) (u₁ u₂ : Nat),
        q₁ ≤ u₁ → q₂ ≤ u₂ →
        (∀ {x₁ x₂}, ArgSim P' q₁ q₂ x₁ x₂ → ArgSim P'' u₁ u₂ x₁ x₂) →
        (∀ {us x y}, LblSim P' q₁ q₂ us x y → LblSim P'' u₁ u₂ us x y) →
        LMSim noPanic P'' u₁ u₂ slow₁ slow₂) →
      LMSim noPanic P' q₁ q₂
        (fast₁ slow₁ (fun r => .jump l₁ [.bits resW] [r]))
        (fast₂ slow₂ (fun r => .jump l₂ [.bits resW] [r]))) : CPS1Sim noPanic P n₁ n₂
      (natBin rt₁ op resW a₁ b₁ fast₁) (natBin rt₂ op resW a₂ b₂ fast₂) :=
  tagBin_sim "lcnf_nat_slow" (natOpCode op) resW hrt ha hb hfast
private theorem natCmpFast_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (op : String) (o : CmpOp)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂
      (natBin rt₁ op 8 a₁ b₁
        (fun _ j => cmpOp o 64 a₁ b₁ fun c => boolToU8 c fun r => pure (j r)))
      (natBin rt₂ op 8 a₂ b₂
        (fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r))) :=
  natBin_sim op 8 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA _ hl _ =>
    toJump (CPS1Sim.bind (cmpOp_sim o 64 (hA ha) (hA hb)) fun _ _ _ _ _ _ _ _ _ hc =>
      boolToU8_sim hc) hl
private theorem natDivModFast_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ z₁ z₂ : LArg} (op : String) (code : OpCode [i64, i64] [i64])
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂)
    (hb : ArgSim P n₁ n₂ b₁ b₂) (hz : ArgSim P n₁ n₂ z₁ z₂) : CPS1Sim noPanic P n₁ n₂
      (natBin rt₁ op 64 a₁ b₁ (fun _ j =>
        lshr64 b₁ (imm64 1) fun y => cmpOp .eq 64 y (imm64 0) fun z => do
          let e ← lshr64 a₁ (imm64 1) fun x =>
            LeanLCNF.op1 i64 code [x, y] fun q => boxSmall q fun r => pure (j r)
          pure (.jnz z (j z₁) e)))
      (natBin rt₂ op 64 a₂ b₂ (fun _ j =>
        lshr64 b₂ (imm64 1) fun y => cmpOp .eq 64 y (imm64 0) fun z => do
          let e ← lshr64 a₂ (imm64 1) fun x =>
            LeanLCNF.op1 i64 code [x, y] fun q => boxSmall q fun r => pure (j r)
          pure (.jnz z (j z₂) e))) := by
  refine natBin_sim op 64 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => ?_
  apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₂ hL₂ hy
  apply cmpOp_sim .eq 64 hy (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ hcz
  refine LMSim.bind_jnz_right hcz (jump_wp (hL₃ (hL₂ hl)) (ArgsSim.one (hA₃ (hA₂ (hA₁ hz))))) ?_
  exact toJump (CPS1Sim.bind (lshr64_sim (hA₃ (hA₂ (hA₁ ha))) (imm64_sim ..)) fun _ _ _ _ _ _ _ hA₄
    _ hx => CPS1Sim.bind (op1_sim i64 code (ArgsSim.two hx (hA₄ (hA₃ hy)))) fun _ _ _ _ _ _ _ _ _
      hqv => boxSmall_sim hqv) (hL₃ (hL₂ hl))
public theorem lm_dite {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {Q : Prop} [Decidable Q]
    {t₁ t₂ : Q → LM LExpr} {e₁ e₂ : ¬ Q → LM LExpr}
    (ht : ∀ h : Q, LMSim noPanic P n₁ n₂ (t₁ h) (t₂ h))
    (he : ∀ h : ¬ Q, LMSim noPanic P n₁ n₂ (e₁ h) (e₂ h)) :
    LMSim noPanic P n₁ n₂ (if h : Q then t₁ h else e₁ h) (if h : Q then t₂ h else e₂ h) := by
  by_cases h : Q
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

private theorem dite_hd {α : Type} {f : List String → α} {x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (y :: tl)) h else f (x :: tl)) =
      f (x :: tl) := if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd2 {α : Type} {f : List String → α} {a x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (a :: y :: tl)) h
     else f (a :: x :: tl)) = f (a :: x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd3 {α : Type} {f : List String → α} {a b x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (a :: b :: y :: tl)) h
     else f (a :: b :: x :: tl)) = f (a :: b :: x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_f2 {α : Type} {f : String → String → α} {x y b : String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y b) h else f x b) = f x b :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_f2r {α : Type} {f : String → String → α} {a x y : String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f a y) h else f a x) = f a x :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h

section ArgsDispatch
variable {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
private def Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat) (m₁ m₂ : LM LExpr) : Prop :=
  True → LMSim noPanic P n₁ n₂ m₁ m₂
private theorem Sim.mk {m₁ m₂ : LM LExpr} (h : LMSim noPanic P n₁ n₂ m₁ m₂) :
    Sim noPanic P n₁ n₂ m₁ m₂ := fun _ => h
private theorem Sim.out {m₁ m₂ : LM LExpr} (h : Sim noPanic P n₁ n₂ m₁ m₂) :
    LMSim noPanic P n₁ n₂ m₁ m₂ := h trivial
private theorem Sim.lf {msg : String} {y : LM LExpr} :
    Sim noPanic P n₁ n₂ (LeanLCNF.lfail msg) y := fun _ => LMSim.lfail msg y
private theorem eqSim {α : Type} [DecidableEq α] (f₁ f₂ : α → LM LExpr) (x s : α)
    (ht : Sim noPanic P n₁ n₂ (f₁ s) (f₂ s)) (he : x ≠ s → Sim noPanic P n₁ n₂ (f₁ x) (f₂ x)) :
    Sim noPanic P n₁ n₂ (f₁ x) (f₂ x) := if h : x = s then h ▸ ht else he h
section
variable {f₁ f₂ : List LArg → LM LExpr} {as₁ as₂ : List LArg}
private theorem by_args_nil (hc : ∀ a t y, Sim noPanic P n₁ n₂ (f₁ (a :: t)) y)
    (h0 : Sim noPanic P n₁ n₂ (f₁ []) (f₂ [])) :
    ArgsSim P n₁ n₂ as₁ as₂ → Sim noPanic P n₁ n₂ (f₁ as₁) (f₂ as₂) := by
  intro has; cases as₁ with
  | nil => cases as₂ with | nil => exact h0 | cons _ _ => exact False.elim has
  | cons a t => exact hc a t _
private theorem by_args_step (h0 : ∀ y, Sim noPanic P n₁ n₂ (f₁ []) y)
    (hc : ∀ {a₁ t₁ a₂ t₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgsSim P n₁ n₂ t₁ t₂ →
      Sim noPanic P n₁ n₂ (f₁ (a₁ :: t₁)) (f₂ (a₂ :: t₂))) :
    ArgsSim P n₁ n₂ as₁ as₂ → Sim noPanic P n₁ n₂ (f₁ as₁) (f₂ as₂) := by
  intro has; cases as₁ with
  | nil => exact h0 _
  | cons a₁ t₁ =>
    cases as₂ with | nil => exact False.elim has | cons a₂ t₂ => exact hc has.1 has.2
private theorem by_args_step' (h0 : Sim noPanic P n₁ n₂ (f₁ []) (f₂ []))
    (hc : ∀ {a₁ t₁ a₂ t₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgsSim P n₁ n₂ t₁ t₂ →
      Sim noPanic P n₁ n₂ (f₁ (a₁ :: t₁)) (f₂ (a₂ :: t₂))) :
    ArgsSim P n₁ n₂ as₁ as₂ → Sim noPanic P n₁ n₂ (f₁ as₁) (f₂ as₂) := by
  intro has; cases as₁ with
  | nil => cases as₂ with | nil => exact h0 | cons _ _ => exact False.elim has
  | cons a₁ t₁ =>
    cases as₂ with | nil => exact False.elim has | cons a₂ t₂ => exact hc has.1 has.2
private theorem by_args_nil' (hc : ∀ {a₁ t₁ a₂ t₂}, ArgSim P n₁ n₂ a₁ a₂ →
      ArgsSim P n₁ n₂ t₁ t₂ → Sim noPanic P n₁ n₂ (f₁ (a₁ :: t₁)) (f₂ (a₂ :: t₂)))
    (h0 : Sim noPanic P n₁ n₂ (f₁ []) (f₂ [])) :
    ArgsSim P n₁ n₂ as₁ as₂ → Sim noPanic P n₁ n₂ (f₁ as₁) (f₂ as₂) :=
  by_args_step' h0 hc
end
end ArgsDispatch

private theorem ArgsSim.length_eq {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {as₁ as₂ : List LArg}, ArgsSim P n₁ n₂ as₁ as₂ → as₁.length = as₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hs⟩ => congrArg (· + 1) (ArgsSim.length_eq hs)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem ArgsSim.getD {P : EnvPred} {n₁ n₂ : Nat} {d₁ d₂ : LArg}
    (hd : ArgSim P n₁ n₂ d₁ d₂) :
    ∀ {as₁ as₂ : List LArg} (idx : Nat),
      ArgsSim P n₁ n₂ as₁ as₂ → ArgSim P n₁ n₂ (as₁.getD idx d₁) (as₂.getD idx d₂)
  | [], [], _, _ => hd
  | _ :: _, _ :: _, 0, ⟨hab, _⟩ => hab
  | _ :: _, _ :: _, idx + 1, ⟨_, hs⟩ => ArgsSim.getD hd idx hs
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

private theorem evalExtArgSpecs_sim {P : EnvPred} {n₁ n₂ : Nat} {as₁ as₂ : List LArg}
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    ∀ (specs : List ExtArgSpec),
      ArgsSim P n₁ n₂ (specs.map (evalExtArgSpec as₁)) (specs.map (evalExtArgSpec as₂))
  | [] => trivial
  | .arg idx :: rest => ⟨ArgsSim.getD (imm64_sim ..) idx has, evalExtArgSpecs_sim has rest⟩
  | .imm v :: rest => ⟨imm64_sim P n₁ n₂ v, evalExtArgSpecs_sim has rest⟩

private theorem runExtPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (parts : List String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (runExtPrim rt₁ parts as₁) (runExtPrim rt₂ parts as₂) := by
  intro k₁ k₂ hk; unfold runExtPrim; rw [ArgsSim.length_eq has]
  cases extPrimSpec? parts as₂.length with
  | none => dsimp only; exact LMSim.lfail _ _
  | some act =>
    cases act with
    | rtCall fn specs rw =>
      dsimp only
      exact rtCall1_sim fn rw hrt (evalExtArgSpecs_sim has specs) hk
    | rtSpill0Call sidx fn specs rw =>
      dsimp only
      have hsarg := ArgsSim.getD (imm64_sim P n₁ n₂ 0) sidx has
      rw [hsarg.2.2.1]
      apply convW_sim (argBitsWidth (as₂.getD sidx (imm64 0))) 64 hsarg
      intro P₁ m₁ m₂ s64₁ s64₂ hm₁ hm₂ hA₁ hL₁ hs64
      refine storeAt_sim i64 0 hs64 (hA₁ hrt) fun P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ => ?_
      exact rtCall1_sim fn rw (hA₂ (hA₁ hrt))
        (ArgsSim.lift (fun h => hA₂ (hA₁ h)) (evalExtArgSpecs_sim has specs))
        fun P₃ z₁ z₂ r₁ r₂ hz₁ hz₂ hA₃ hL₃ hr =>
          hk P₃ z₁ z₂ r₁ r₂
            (Nat.le_trans hm₁ (Nat.le_trans hq₁ hz₁))
            (Nat.le_trans hm₂ (Nat.le_trans hq₂ hz₂))
            (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hr
    | constImm w v =>
      dsimp only
      exact CPS1Sim.pure (imm_sim P n₁ n₂ w v) hk

local macro "args_sim" : tactic =>
  `(tactic| repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩)

public theorem natPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (natPrim rt₁ op as₁) (natPrim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (natPrim rt₁ · as₁ k₁) (natPrim rt₂ · as₂ k₂) op
  refine g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ => g "div" ?_ fun _ =>
    g "mod" ?_ fun _ => g "decEq" ?_ fun _ => g "beq" ?_ fun _ => g "decLt" ?_ fun _ =>
    g "blt" ?_ fun _ => g "decLe" ?_ fun _ => g "ble" ?_ fun _ => g "shiftRight" ?_ fun _ =>
    g "land" ?_ fun _ => g "lor" ?_ fun _ => g "xor" ?_ fun _ => g "shiftLeft" ?_ fun _ =>
    g "pred" ?_ fun _ => g "pow" ?_ fun _ => g "gcd" ?_ fun _ => g "log2" ?_ fun _ =>
    g "reprFast" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22} :
        natPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 h21 h22 = h22 op as₁ := by
      unfold natPrim.match_1; simp only [*, dite_false]
    unfold natPrim; rw [hm]; exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals (apply by_args_nil; exact fun _ _ _ => Sim.lf)
  · rename_i ha _ _ _ _ hb; refine Sim.mk ?_
    refine natBin_sim _ 64 hrt ha hb (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
    apply sub64_sim (hA₁ ha) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₂ hL₂ hs
    apply add64_sim hs (hA₂ (hA₁ hb)); intro _ _ _ _ _ _ _ hA₃ hL₃ hr
    apply cmpOp_sim .ult 64 hr (hA₃ (hA₂ (hA₁ hb))); intro P₄ w₁ w₂ _ _ _ _ hA₄ hL₄ hovf
    exact LMSim.bind_jnz_left hovf
      (hSlow P₄ w₁ w₂ (by omega) (by omega)
        (fun h => hA₄ (hA₃ (hA₂ h))) (fun h => hL₄ (hL₃ (hL₂ h))))
      (jump_wp (hL₄ (hL₃ (hL₂ hl))) (ArgsSim.one (hA₄ hr)))
  · rename_i ha _ _ _ _ hb; refine Sim.mk ?_
    refine natBin_sim _ 64 hrt ha hb (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => ?_) hk
    apply cmpOp_sim .ult 64 (hA₁ ha) (hA₁ hb); intro _ _ _ _ _ _ _ hA₂ hL₂ hlt
    exact LMSim.bind_jnz_right hlt (jump_wp (hL₂ hl) (ArgsSim.one (imm64_sim ..)))
      (toJump (CPS1Sim.bind (sub64_sim (hA₂ (hA₁ ha)) (hA₂ (hA₁ hb))) fun _ _ _ _ _ _ _ _ _ hd =>
        add64_sim hd (imm64_sim ..)) (hL₂ hl))
  · rename_i ha _ _ _ _ hb; refine Sim.mk ?_
    refine natBin_sim _ 64 hrt ha hb (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
    apply lshr64_sim (hA₁ ha) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₂ hL₂ hx
    apply lshr64_sim (hA₂ (hA₁ hb)) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ hy
    refine op2_sim i64 i64 (.umulw 64) (ArgsSim.two (hA₃ hx) hy)
      fun _ _ _ _ _ _ _ _ _ hA₄ hL₄ hlo hhi => ?_
    apply lshr64_sim hlo (imm64_sim ..); intro _ _ _ _ _ _ _ hA₅ hL₅ htop
    apply or64_sim (hA₅ hhi) htop; intro _ _ _ _ _ _ _ hA₆ hL₆ hbad
    apply cmpOp_sim .ne 64 hbad (imm64_sim ..); intro P₇ _ _ _ _ _ _ hA₇ hL₇ hovf
    exact LMSim.bind_jnz_swap hovf
      (toJump (boxSmall_sim (hA₇ (hA₆ (hA₅ hlo)))) (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl)))))))
      fun k₁' k₂' hk₁' hk₂' => hSlow P₇ k₁' k₂' (by omega) (by omega)
        (fun h => (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))).le hk₁' hk₂')
        (fun h => (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))).le hk₁' hk₂')
  · exact Sim.mk (natDivModFast_sim _ (.udiv 64) hrt ‹_› ‹_› (imm64_sim ..) hk)
  · rename_i ha _ _ _ _ hb; exact Sim.mk (natDivModFast_sim _ (.urem 64) hrt ha hb ha hk)
  rotate_left 6
  · rename_i ha _ _ _ _ hb; refine Sim.mk ?_
    refine natBin_sim _ 64 hrt ha hb (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => ?_) hk
    apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₂ hL₂ hy
    apply cmpOp_sim .ult 64 hy (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ hok
    exact LMSim.bind_jnz_left hok
      (toJump (CPS1Sim.bind (add64_sim (hA₃ hy) (imm64_sim ..)) fun _ _ _ _ _ _ _ hA₄ _ hy1 =>
        CPS1Sim.bind (lshr64_sim (hA₄ (hA₃ (hA₂ (hA₁ ha)))) hy1) fun _ _ _ _ _ _ _ _ _ hx =>
          boxSmall_sim hx) (hL₃ (hL₂ hl)))
      (jump_wp (hL₃ (hL₂ hl)) (ArgsSim.one (imm64_sim ..)))
  · rename_i ha _ _ _ _ hb
    exact Sim.mk (natBin_sim _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => toJump (and64_sim (hA₁ ha) (hA₁ hb)) hl) hk)
  · rename_i ha _ _ _ _ hb
    exact Sim.mk (natBin_sim _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => toJump (or64_sim (hA₁ ha) (hA₁ hb)) hl) hk)
  · rename_i ha _ _ _ _ hb
    exact Sim.mk (natBin_sim _ 64 hrt ha hb (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ =>
      toJump (CPS1Sim.bind (op1_sim i64 (.xor i64) (ArgsSim.two (hA₁ ha) (hA₁ hb)))
        fun _ _ _ _ _ _ _ _ _ hx => or64_sim hx (imm64_sim ..)) hl) hk)
  · rename_i ha _ _ _ _ hb; refine Sim.mk ?_
    refine natBin_sim _ 64 hrt ha hb (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
    apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₂ hL₂ hy
    apply cmpOp_sim .ult 64 hy (imm64_sim ..); intro P₃ _ _ _ _ _ _ hA₃ hL₃ hok
    apply LMSim.bind_jnz hok
    · apply lshr64_sim (hA₃ (hA₂ (hA₁ ha))) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₄ hL₄ hx
      apply shl64_sim hx (hA₄ (hA₃ hy)); intro _ _ _ _ _ _ _ hA₅ hL₅ hz
      apply lshr64_sim hz (hA₅ (hA₄ (hA₃ hy))); intro _ _ _ _ _ _ _ hA₆ hL₆ hx'
      apply cmpOp_sim .eq 64 hx' (hA₆ (hA₅ hx)); intro _ _ _ _ _ _ _ hA₇ hL₇ hok1
      apply lshr64_sim (hA₇ (hA₆ hz)) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₈ hL₈ htop
      apply cmpOp_sim .eq 64 htop (imm64_sim ..); intro P₉ c₁' c₂' _ _ _ _ hA₉ hL₉ hok2
      intro _ _ hrun; rw [lm_bind_run] at hrun; rcases hrun with ⟨bx₁, d₁', hbx₁, hr1⟩
      obtain ⟨hd₁', bx₂, d₂', hbx₂, hd₂', hwpbx⟩ :=
        toJump (boxSmall_sim (hA₉ (hA₈ (hA₇ (hA₆ hz)))))
          (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl)))))))) hbx₁
      have hSl (u₁ u₂ : Nat) (hu₁ : c₁' ≤ u₁) (hu₂ : c₂' ≤ u₂) : LMSim noPanic P₉ u₁ u₂ _ _ :=
        hSlow P₉ u₁ u₂ (by omega) (by omega)
          (fun h => (hA₉ (hA₈ (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))))).le hu₁ hu₂)
          (fun h => (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))))).le hu₁ hu₂)
      obtain ⟨hg₁', e₂, g₂', he₂, hg₂', hwp⟩ :=
        lm_bind2_sim hd₁' hd₂' (hSl d₁' d₂' hd₁' hd₂')
          (fun f₁' f₂' hf₁' hf₂' => hSl f₁' f₂' (Nat.le_trans hd₁' hf₁') (Nat.le_trans hd₂' hf₂'))
          (fun _ _ _ _ hwps1 hwps2 => jnz_wp (hA₉ (hA₈ hok1)) (jnz_wp hok2 hwpbx hwps1) hwps2) hr1
      exact ⟨hg₁', e₂, g₂', by rw [lm_bind_run]; exact ⟨bx₂, d₂', hbx₂, he₂⟩, hg₂', hwp⟩
    · exact fun m₁ m₂ hm₁ hm₂ => hSlow P₃ m₁ m₂ (by omega) (by omega)
        (fun h => (hA₃ (hA₂ h)).le hm₁ hm₂) (fun h => (hL₃ (hL₂ h)).le hm₁ hm₂)
  · rename_i ha; refine Sim.mk ?_
    refine CPS1Sim.bind (isScalarObj_sim ha) (fun _ _ _ _ _ _ _ hA₁ _ hs =>
      withJoin1_sim i64 fun _ _ _ _ _ _ _ hA₂ _ hl => ?_) hk
    refine LMSim.bind_jnz_swap (hA₂ hs)
      (toJump (rtCall1_sim "lcnf_nat_slow" 64 (hA₂ (hA₁ hrt))
        (ArgsSim.three (imm64_sim ..) (hA₂ (hA₁ ha)) (imm64_sim ..))) hl)
      fun u₁ u₂ hu₁ hu₂ => ?_
    have ha' := (hA₂ (hA₁ ha)).le hu₁ hu₂; have hl' := hl.le hu₁ hu₂
    apply cmpOp_sim .eq 64 ha' (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ hz
    exact LMSim.bind_jnz_right hz (jump_wp (hL₃ hl') (ArgsSim.one (imm64_sim ..)))
      (toJump (sub64_sim (hA₃ ha') (imm64_sim ..)) (hL₃ hl'))
  all_goals first
    | exact Sim.mk (natCmpFast_sim _ _ hrt ‹_› ‹_› hk)
    | (refine Sim.mk (rtCall1_sim _ _ hrt ?_ hk)
       repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption))

public theorem uintOfNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (w : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂ (uintOfNat rt₁ w a₁) (uintOfNat rt₂ w a₂) := by
  intro k₁ k₂ hk; dsimp only [uintOfNat]
  refine (CPS1Sim.bind (isScalarObj_sim ha) fun _ _ _ _ _ _ _ hA₁ _ hs =>
    withJoin1_sim (.bits w) fun _ _ _ _ _ _ _ hA₂ _ hl => ?_) hk
  refine LMSim.bind_jnz_swap (hA₂ hs)
    (toJump (CPS1Sim.bind (call1_sim "lcnf_nat_slow" [i64, i64, i64, i64] i64 (ArgsSim.four
      (hA₂ (hA₁ hrt)) (imm64_sim ..) (hA₂ (hA₁ ha)) (imm64_sim ..)))
      fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 w hr) hl)
    fun u₁ u₂ hu₁ hu₂ =>
      toJump (CPS1Sim.bind (lshr64_sim ((hA₂ (hA₁ ha)).le hu₁ hu₂) (imm64_sim ..))
        fun _ _ _ _ _ _ _ _ _ hx => convW_sim 64 w hx) (hl.le hu₁ hu₂)
public theorem ArgSim.pushVar_ge {P : EnvPred} {q₁ q₂ v₁ v₂ : Nat} {t : Ty} {a₁ a₂ : LArg}
    (h₁ : q₁ ≤ v₁) (h₂ : q₂ ≤ v₂) (h : ArgSim P q₁ q₂ a₁ a₂) :
    ArgSim (P.pushVar v₁ v₂ t) q₁ q₂ a₁ a₂ := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, rfl, rfl⟩ τ
  rw [larg_eval_set_below h.2.1 h₂, larg_eval_set_below h.1 h₁]; exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ
public theorem LblSim.pushVar_ge {P : EnvPred} {q₁ q₂ v₁ v₂ : Nat} {t : Ty}
    {ts : List Ty} {l₁ l₂ : Nat} (h : LblSim P q₁ q₂ ts l₁ l₂) :
    LblSim (P.pushVar v₁ v₂ t) q₁ q₂ ts l₁ l₂ :=
  ⟨h.1, h.2.1, fun _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩ => h.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
public theorem prebuilt1_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
    {eAct₁ eAct₂ : LM LExpr} (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg} {t₁ t₂ : LExpr}
    (ha : ArgSim P q₁ q₂ a₁ a₂) (hb : ArgSim P q₁ q₂ b₁ b₂) (he : ∀ (P' : EnvPred),
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' q₁ q₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' q₁ q₂ ts x y) →
      LMSim noPanic P' q₁ q₂ eAct₁ eAct₂)
    (ht : ∀ (P' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' u₁ u₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) →
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
        (noPanic = true → NoPanic X) → P' ρ₁ J₁ ρ₂ J₂ →
        LExpr.wp Γ Q X t₁ ρ₁ J₁ m → LExpr.wp Γ Q X t₂ ρ₂ J₂ m) : LMSim noPanic P q₁ q₂
      (do let e ← eAct₁; cmpOp o w a₁ b₁ fun z => pure (.jnz z t₁ e))
      (do let e ← eAct₂; cmpOp o w a₂ b₂ fun z => pure (.jnz z t₂ e)) := by
  intro end₁ eOut₁ hrun; rw [lm_bind_run] at hrun; rcases hrun with ⟨fe₁, u₁, hfe₁, hcmp⟩
  obtain ⟨hu₁, fe₂, u₂, hfe₂, hu₂, _⟩ := he P (fun h => h) (fun h => h) hfe₁
  let P₃ := P.pushVar u₁ u₂ .bool
  obtain ⟨_, fe₂', _, hfe₂', _, hwpfe⟩ :=
    he P₃ (fun h => h.pushVar_ge hu₁ hu₂) (fun h => h.pushVar_ge) hfe₁
  rw [hfe₂] at hfe₂'; injection hfe₂' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  have hTail : LMSim noPanic P u₁ u₂
      (cmpOp o w a₁ b₁ fun z => pure (.jnz z t₁ fe₁))
      (cmpOp o w a₂ b₂ fun z => pure (.jnz z t₂ fe₂)) :=
    op1_concrete_sim .bool (.cmp o (.bits w)) (ArgsSim.two (ha.le hu₁ hu₂) (hb.le hu₁ hu₂)) <|
      lm_pure_sim <| jnz_wp (ArgSim.pushVar_new P u₁ u₂ .bool)
        (ht P₃ (u₁ + 1) (u₂ + 1) (by omega) (by omega)
          (fun h => (h.le hu₁ hu₂).pushVar_old) (fun h => (h.le hu₁ hu₂).pushVar_old)) hwpfe
  obtain ⟨hcmp₁, eOut₂, end₂, heOut₂, hcmp₂, hwpe⟩ := hTail hcmp
  exact ⟨Nat.le_trans hu₁ hcmp₁, eOut₂, end₂, by rw [lm_bind_run]; exact ⟨fe₂, u₂, hfe₂, heOut₂⟩,
    Nat.le_trans hu₂ hcmp₂, hwpe⟩
public theorem prebuilt2_op_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
    {sAct₁ sAct₂ fAct₁ fAct₂ : LM LExpr}
    {sig : List Ty} (code1 : OpCode sig [i64]) {as₁ as₂ : List LArg}
    (o : CmpOp) {b₁ b₂ : LArg} (flip : Bool)
    (has : ArgsSim P q₁ q₂ as₁ as₂) (hb : ArgSim P q₁ q₂ b₁ b₂) (hs : ∀ (P' : EnvPred),
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' q₁ q₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' q₁ q₂ ts x y) →
      LMSim noPanic P' q₁ q₂ sAct₁ sAct₂)
    (hf : ∀ (P' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' u₁ u₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) →
      LMSim noPanic P' u₁ u₂ fAct₁ fAct₂) : LMSim noPanic P q₁ q₂
      (do
        let sl ← sAct₁; let fa ← fAct₁
        LeanLCNF.op1 i64 code1 as₁ fun t => cmpOp o 64 t b₁ fun ok =>
          pure (.jnz ok (if flip then fa else sl) (if flip then sl else fa)))
      (do
        let sl ← sAct₂; let fa ← fAct₂
        LeanLCNF.op1 i64 code1 as₂ fun t => cmpOp o 64 t b₂ fun ok =>
          pure (.jnz ok (if flip then fa else sl) (if flip then sl else fa))) := by
  intro end₁ eOut₁ hrun; rw [lm_bind_run] at hrun; rcases hrun with ⟨sl₁, u₁, hsl₁, h1⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨fa₁, v₁, hfa₁, h2⟩
  obtain ⟨hu₁, sl₂, u₂, hsl₂, hu₂, _⟩ := hs P (fun h => h) (fun h => h) hsl₁
  obtain ⟨hv₁, fa₂, v₂, hfa₂, hv₂, _⟩ :=
    hf P u₁ u₂ hu₁ hu₂ (fun h => h.le hu₁ hu₂) (fun h => h.le hu₁ hu₂) hfa₁
  let P₃ := P.pushVar v₁ v₂ i64; let P₄ := P₃.pushVar (v₁ + 1) (v₂ + 1) .bool
  have hqv₁ : q₁ ≤ v₁ := Nat.le_trans hu₁ hv₁; have hqv₂ : q₂ ≤ v₂ := Nat.le_trans hu₂ hv₂
  obtain ⟨_, sl₂', _, hsl₂', _, hwpsl⟩ :=
    hs P₄ (fun h => (h.pushVar_ge hqv₁ hqv₂).pushVar_ge (by omega) (by omega))
      (fun h => h.pushVar_ge.pushVar_ge) hsl₁
  rw [hsl₂] at hsl₂'; injection hsl₂' with hp1; rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
  obtain ⟨_, fa₂', _, hfa₂', _, hwpfa⟩ := hf P₄ u₁ u₂ hu₁ hu₂
    (fun h => ((h.le hu₁ hu₂).pushVar_ge hv₁ hv₂).pushVar_ge (by omega) (by omega))
    (fun h => (h.le hu₁ hu₂).pushVar_ge.pushVar_ge) hfa₁
  rw [hfa₂] at hfa₂'; injection hfa₂' with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
  have hTail : LMSim noPanic P v₁ v₂
      (LeanLCNF.op1 i64 code1 as₁ fun t => cmpOp o 64 t b₁ fun ok =>
        pure (.jnz ok (if flip then fa₁ else sl₁) (if flip then sl₁ else fa₁)))
      (LeanLCNF.op1 i64 code1 as₂ fun t => cmpOp o 64 t b₂ fun ok =>
        pure (.jnz ok (if flip then fa₂ else sl₂) (if flip then sl₂ else fa₂))) := by
    refine op1_concrete_sim i64 code1 (ArgsSim.lift (fun h => h.le hqv₁ hqv₂) has) <|
      op1_concrete_sim .bool (.cmp o (.bits 64))
        (ArgsSim.two (ArgSim.pushVar_new P v₁ v₂ i64) ((hb.le hqv₁ hqv₂).pushVar_old)) <|
      lm_pure_sim <| jnz_wp (ArgSim.pushVar_new P₃ (v₁ + 1) (v₂ + 1) .bool) ?_ ?_
    · cases flip; exact hwpsl; exact hwpfa
    · cases flip; exact hwpfa; exact hwpsl
  obtain ⟨ht₁, eOut₂, end₂, heOut₂, ht₂, hwpe⟩ := hTail h2
  refine ⟨by omega, eOut₂, end₂, ?_, by omega, hwpe⟩
  rw [lm_bind_run]; refine ⟨sl₂, u₂, hsl₂, ?_⟩; rw [lm_bind_run]; exact ⟨fa₂, v₂, hfa₂, heOut₂⟩
public theorem uintToNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (w : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂ (uintToNat rt₁ w a₁) (uintToNat rt₂ w a₂) := by
  unfold uintToNat; by_cases hw : w < 64
  · simp only [hw, ↓reduceIte]
    exact CPS1Sim.bind (convW_sim w 64 ha) fun _ _ _ _ _ _ _ _ _ hx => boxSmall_sim hx
  · simp only [hw, ↓reduceIte]
    refine CPS1Sim.bind (convW_sim w 64 ha) fun _ _ _ _ _ _ _ hA₁ _ hx =>
      withJoin1_sim i64 fun _ _ _ _ _ _ _ hA₂ _ hl =>
        prebuilt2_op_cmp_jnz_sim (.lshr i64) .eq true (ArgsSim.two (hA₂ hx) (imm64_sim ..))
          (imm64_sim ..)
          (fun _ hAS hLS => toJump (call1_sim "lcnf_nat_slow" [i64, i64, i64, i64] i64 (ArgsSim.four
            (hAS (hA₂ (hA₁ hrt))) (imm64_sim ..) (hAS (hA₂ hx)) (imm64_sim ..))) (hLS hl))
          (fun _ _ _ _ _ hAF hLF => toJump (boxSmall_sim (hAF (hA₂ hx))) (hLF hl))
private theorem uintCmp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂
      (fun k => cmpOp o w a₁ b₁ fun c => boolToU8 c k)
      (fun k => cmpOp o w a₂ b₂ fun c => boolToU8 c k) :=
  CPS1Sim.bind (cmpOp_sim o w ha hb) fun _ _ _ _ _ _ _ _ _ hc => boolToU8_sim hc
private theorem uintShift_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w]) {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂
      (fun k => LeanLCNF.op1 (.bits w) (.and (.bits w)) [b₁, imm w (w - 1)]
        fun s => LeanLCNF.op1 (.bits w) code [a₁, s] k)
      (fun k => LeanLCNF.op1 (.bits w) (.and (.bits w)) [b₂, imm w (w - 1)]
        fun s => LeanLCNF.op1 (.bits w) code [a₂, s] k) :=
  CPS1Sim.bind (op1_sim (.bits w) (.and (.bits w)) (ArgsSim.two hb (imm_sim ..)))
    fun _ _ _ _ _ _ _ hA _ hs => op1_sim (.bits w) code (ArgsSim.two (hA ha) hs)
private theorem uintDivMod_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w]) {a₁ a₂ b₁ b₂ z₁ z₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hz : ArgSim P n₁ n₂ z₁ z₂) :
    CPS1Sim noPanic P n₁ n₂
      (fun k => withJoin1 (.bits w) k fun j => do
        let e ← LeanLCNF.op1 (.bits w) code [a₁, b₁] fun q => pure (j q)
        cmpOp .eq w b₁ (imm w 0) fun z => pure (.jnz z (j z₁) e))
      (fun k => withJoin1 (.bits w) k fun j => do
        let e ← LeanLCNF.op1 (.bits w) code [a₂, b₂] fun q => pure (j q)
        cmpOp .eq w b₂ (imm w 0) fun z => pure (.jnz z (j z₂) e)) :=
  withJoin1_sim (.bits w) fun _ _ _ _ _ _ _ hA₁ _ hl =>
    prebuilt1_cmp_jnz_sim .eq w (hA₁ hb) (imm_sim ..)
      (fun _ hAE hLE =>
        toJump (op1_sim (.bits w) code (ArgsSim.two (hAE (hA₁ ha)) (hAE (hA₁ hb)))) (hLE hl))
      (fun _ _ _ _ _ hAT hLT => jump_wp (hLT hl) (ArgsSim.one (hAT (hA₁ hz))))
public theorem uintPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (w : Nat) (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (uintPrim rt₁ w op as₁) (uintPrim rt₂ w op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (uintPrim rt₁ w · as₁ k₁) (uintPrim rt₂ w · as₂ k₂) op
  refine g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ => g "land" ?_ fun _ =>
    g "lor" ?_ fun _ => g "xor" ?_ fun _ => g "shiftLeft" ?_ fun _ => g "shiftRight" ?_ fun _ =>
    g "complement" ?_ fun _ => g "neg" ?_ fun _ => g "div" ?_ fun _ => g "mod" ?_ fun _ =>
    g "decEq" ?_ fun _ => g "beq" ?_ fun _ => g "decLt" ?_ fun _ => g "blt" ?_ fun _ =>
    g "decLe" ?_ fun _ => g "ble" ?_ fun _ => g "ofNat" ?_ fun _ => g "ofNatLT" ?_ fun _ =>
    g "ofBitVec" ?_ fun _ => g "toNat" ?_ fun _ => g "toBitVec" ?_ fun _ => g "repr" ?_ fun _ =>
    g "toUInt8" ?_ fun _ => g "toUInt16" ?_ fun _ => g "toUInt32" ?_ fun _ =>
    g "toUInt64" ?_ fun _ => g "toUSize" ?_ fun _ => g "toFloat" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
         h24 h25 h26 h27 h28 h29 h30 h31 h32} :
        uintPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 = h32 op as₁ := by
      unfold uintPrim.match_1; simp only [*, dite_false]
    unfold uintPrim; rw [hm]; exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals try (apply by_args_nil; exact fun _ _ _ => Sim.lf)
  all_goals first
    | exact Sim.mk (op1_sim (.bits w) _ (ArgsSim.two ‹_› ‹_›) hk)
    | exact Sim.mk (op1_sim (.bits w) _ (ArgsSim.one ‹_›) hk)
    | exact Sim.mk (convW_sim w _ ‹_› hk)
    | exact Sim.mk (uintToNat_sim w hrt ‹_› hk)
    | skip
  · exact Sim.mk (uintShift_sim w (.shl _) ‹_› ‹_› hk)
  · exact Sim.mk (uintShift_sim w (.lshr _) ‹_› ‹_› hk)
  · exact Sim.mk (uintDivMod_sim w (.udiv w) ‹_› ‹_› (imm_sim ..) hk)
  · rename_i ha _ _ _ _ hb; exact Sim.mk (uintDivMod_sim w (.urem w) ha hb ha hk)
  rotate_left 6
  · exact Sim.mk (uintOfNat_sim w hrt ‹_› hk)
  · intro ht; rename_i t₁ _ t₂ ha
    rcases t₁ with _ | ⟨_, _ | _⟩ <;> rcases t₂ with _ | ⟨_, _ | _⟩ <;>
      first | exact Sim.mk (uintOfNat_sim w hrt ha hk) | exact Sim.lf
            | exact False.elim ht | exact False.elim ht.2
  · rename_i ha; exact Sim.mk (CPS1Sim.bind0 (uintOfNat_sim w hrt ha)
      (fun _ _ _ _ _ _ _ hA _ _ => emitDec1_sim .tobject true (hA hrt) (hA ha)) hk)
  · exact Sim.mk (CPS1Sim.bind (uintToNat_sim w hrt ‹_›)
      (fun _ _ _ _ _ _ _ hA _ hr => rtCall1_sim "lcnf_nat_to_str" 64 (hA hrt) (ArgsSim.one hr)) hk)
  · exact Sim.mk (CPS1Sim.bind (convW_sim w 64 ‹_›)
      (fun _ _ _ _ _ _ _ hA _ hx =>
        rtCall1_sim "lcnf_float_un" 64 (hA hrt) (ArgsSim.two (imm64_sim ..) hx)) hk)
  all_goals exact Sim.mk (uintCmp_sim _ w ‹_› ‹_› hk)
public theorem arrayPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (arrayPrim rt₁ op as₁) (arrayPrim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (arrayPrim rt₁ · as₁ k₁) (arrayPrim rt₂ · as₂ k₂) op
  refine g "empty" ?_ fun _ => g "mkEmpty" ?_ fun _ => g "emptyWithCapacity" ?_ fun _ =>
    g "mk" ?_ fun _ => g "toList" ?_ fun _ => g "push" ?_ fun _ => g "replicate" ?_ fun _ =>
    g "size" ?_ fun _ => g "usize" ?_ fun _ => g "get!Internal" ?_ fun _ =>
    g "get!InternalBorrowed" ?_ fun _ => g "getInternal" ?_ fun _ =>
    g "getInternalBorrowed" ?_ fun _ => g "uget" ?_ fun _ => g "ugetBorrowed" ?_ fun _ =>
    g "set!" ?_ fun _ => g "set" ?_ fun _ => g "uset" ?_ fun _ => g "pop" ?_ fun _ =>
    g "swap" ?_ fun _ => g "swapIfInBounds" ?_ fun _ => g "propagateMark" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23} :
        arrayPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 h21 h22 h23 = h23 op as₁ := by
      unfold arrayPrim.match_1; simp only [*, dite_false]
    unfold arrayPrim; rw [hm]; exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals (apply by_args_nil; exact fun _ _ _ => Sim.lf)
  all_goals first
    | (refine Sim.mk (rtCall1_sim _ _ hrt ?_ hk)
       repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption))
    | exact Sim.mk (CPS1Sim.bind (loadAt_sim i64 8 ‹_›)
        (fun _ _ _ _ _ _ _ _ _ hsz => boxSmall_sim hsz) hk)
    | exact Sim.mk (loadAt_sim i64 8 ‹_› hk)
    | exact Sim.mk (CPS1Sim.pure ‹_› hk)
public theorem stringPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (parts : List String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (stringPrim rt₁ parts as₁) (stringPrim rt₂ parts as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  rcases as₁ with _ | ⟨s₁, _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩⟩
  · rcases as₂ with _ | _ <;> try exact False.elim has
    exact Sim.mk (runExtPrim_sim _ hrt has hk)
  · rcases as₂ with _ | ⟨s₂, _ | _⟩ <;> try first | exact False.elim has | exact False.elim has.2
    rcases has with ⟨hs, _⟩
    let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
      (stringPrim rt₁ · [s₁] k₁) (stringPrim rt₂ · [s₂] k₂) parts
    refine g ["length"] ?_ fun h1 => g ["Internal", "length"] ?_ fun h2 =>
      g ["utf8ByteSize"] ?_ fun h3 => g ["toListImpl"] ?_ fun h4 => g ["data"] ?_ fun h5 =>
      g ["ofList"] ?_ fun h6 => g ["mk"] ?_ fun h7 => ?_
    rotate_right 1
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8} :
          stringPrim.match_1 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 = f8 parts := by
        unfold stringPrim.match_1
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h3 h4 h5 h6 h7
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h2
          by_cases hp0 : p0 = "Internal"
          · subst hp0; simp only [true_and] at h2
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd]
        · simp only [dite_hd, dite_hd2]
      unfold stringPrim; dsimp only; rw [hm, hm]
      exact Sim.mk (runExtPrim_sim _ hrt (ArgsSim.one hs) hk)
    all_goals first
      | exact Sim.mk (CPS1Sim.bind (loadAt_sim i64 24 hs)
          (fun _ _ _ _ _ _ _ _ _ hr => boxSmall_sim hr) hk)
      | exact Sim.mk (CPS1Sim.bind (loadAt_sim i64 8 hs) (fun _ _ _ _ _ _ _ _ _ hr =>
          CPS1Sim.bind (sub64_sim hr (imm64_sim ..))
            fun _ _ _ _ _ _ _ _ _ hu => boxSmall_sim hu) hk)
      | (refine Sim.mk (rtCall1_sim _ 64 hrt ?_ hk)
         repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption))
  · rcases as₂ with _ | ⟨s₂, _ | ⟨a₂, _ | _⟩⟩ <;>
      try first | exact False.elim has | exact False.elim has.2 | exact False.elim has.2.2
    rcases has with ⟨hs, ha, _⟩
    let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
      (stringPrim rt₁ · [s₁, a₁] k₁) (stringPrim rt₂ · [s₂, a₂] k₂) parts
    refine g ["push"] ?_ fun h1 => g ["propagateMark"] ?_ fun h2 => g ["append"] ?_ fun h3 =>
      g ["Internal", "append"] ?_ fun h4 => g ["decEq"] ?_ fun h5 =>
      g ["decidableLT"] ?_ fun h6 => g ["compare"] ?_ fun h7 =>
      g ["Pos", "Raw", "get"] ?_ fun h8 => g ["Pos", "Raw", "get!"] ?_ fun h9 =>
      g ["get"] ?_ fun h10 => g ["get!"] ?_ fun h11 => g ["Internal", "get"] ?_ fun h12 =>
      g ["Pos", "Raw", "next"] ?_ fun h13 => g ["next"] ?_ fun h14 =>
      g ["Internal", "next"] ?_ fun h15 => g ["Pos", "Raw", "atEnd"] ?_ fun h16 =>
      g ["atEnd"] ?_ fun h17 => g ["Internal", "atEnd"] ?_ fun h18 =>
      g ["Pos", "Raw", "isValid"] ?_ fun h19 => ?_
    rotate_right 1
    · have hm {α : Type}
          {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20} :
          stringPrim.match_3 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
            f16 f17 f18 f19 f20 = f20 parts := by
        unfold stringPrim.match_3
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h2 h3 h5 h6 h7 h10 h11 h14 h17
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h4 h12 h15 h18
          by_cases hp0 : p0 = "Internal"
          · subst hp0; simp only [true_and] at h4 h12 h15 h18
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h8 h9 h13 h16 h19
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h8 h9 h13 h16 h19
            by_cases hp1 : p1 = "Raw"
            · subst hp1; simp only [true_and] at h8 h9 h13 h16 h19
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [dite_hd, dite_hd2, dite_hd3]
      unfold stringPrim; dsimp only; rw [hm, hm]
      exact Sim.mk (runExtPrim_sim _ hrt (ArgsSim.two hs ha) hk)
    all_goals first
      | exact Sim.mk (CPS1Sim.pure ha hk)
      | (refine Sim.mk (rtCall1_sim _ _ hrt ?_ hk)
         repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption))
  · rcases as₂ with _ | ⟨s₂, _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
      try first | exact False.elim has | exact False.elim has.2
                | exact False.elim has.2.2 | exact False.elim has.2.2.2
    rcases has with ⟨hs, ha, hb, _⟩
    let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
      (stringPrim rt₁ · [s₁, a₁, b₁] k₁) (stringPrim rt₂ · [s₂, a₂, b₂] k₂) parts
    refine g ["Pos", "Raw", "get'"] ?_ fun h1 => g ["get'"] ?_ fun h2 =>
      g ["decodeChar"] ?_ fun h3 => g ["Pos", "Raw", "next'"] ?_ fun h4 =>
      g ["Pos", "next"] ?_ fun h5 => g ["Pos", "Raw", "extract"] ?_ fun h6 =>
      g ["extract"] ?_ fun h7 => g ["Internal", "extract"] ?_ fun h8 =>
      g ["getUTF8Byte"] ?_ fun h9 => g ["getUtf8Byte"] ?_ fun h10 =>
      g ["Internal", "getUTF8Byte"] ?_ fun h11 => ?_
    rotate_right 1
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12} :
          stringPrim.match_5 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 =
            f12 parts := by
        unfold stringPrim.match_5
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h2 h3 h7 h9 h10
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h5 h8 h11
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h5
            simp only [*, dite_false, dite_true, String.reduceEq, dite_hd2]
          · by_cases hp0' : p0 = "Internal"
            · subst hp0'; simp only [true_and] at h8 h11
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h4 h6
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h1 h4 h6
            by_cases hp1 : p1 = "Raw"
            · subst hp1; simp only [true_and] at h1 h4 h6
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_true, String.reduceEq, dite_hd2]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [dite_hd, dite_hd2, dite_hd3]
      unfold stringPrim; dsimp only; rw [hm, hm]
      exact Sim.mk (runExtPrim_sim _ hrt (ArgsSim.three hs ha hb) hk)
    all_goals
      refine Sim.mk (rtCall1_sim _ _ hrt ?_ hk)
      repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption)
  · rcases as₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
      try first | exact False.elim has | exact False.elim has.2
                | exact False.elim has.2.2 | exact False.elim has.2.2.2
    exact Sim.mk (runExtPrim_sim _ hrt has hk)
public theorem byteArrayPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (byteArrayPrim rt₁ op as₁) (byteArrayPrim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (byteArrayPrim rt₁ · as₁ k₁) (byteArrayPrim rt₂ · as₂ k₂) op
  refine g "empty" ?_ fun _ => g "emptyWithCapacity" ?_ fun _ => g "mk" ?_ fun _ =>
    g "data" ?_ fun _ => g "push" ?_ fun _ => g "size" ?_ fun _ => g "usize" ?_ fun _ =>
    g "get!" ?_ fun _ => g "get" ?_ fun _ => g "uget" ?_ fun _ => g "set!" ?_ fun _ =>
    g "set" ?_ fun _ => g "uset" ?_ fun _ => g "beq" ?_ fun _ => g "decEq" ?_ fun _ =>
    g "decidableLT" ?_ fun _ => g "compare" ?_ fun _ => g "propagateMark" ?_ fun _ =>
    g "hash" ?_ fun _ => g "validateUTF8" ?_ fun _ => g "copySlice" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22} :
        byteArrayPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
          h15 h16 h17 h18 h19 h20 h21 h22 = h22 op as₁ := by
      unfold byteArrayPrim.match_1; simp only [*, dite_false]
    unfold byteArrayPrim; rw [hm]; exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals (apply by_args_nil; exact fun _ _ _ => Sim.lf)
  all_goals first
    | exact Sim.mk (runExtPrim_sim _ hrt (by args_sim) hk)
    | (refine Sim.mk (rtCall1_sim _ _ hrt ?_ hk)
       repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption))
    | exact Sim.mk (CPS1Sim.bind (loadAt_sim i64 8 ‹_›)
        (fun _ _ _ _ _ _ _ _ _ hsz => boxSmall_sim hsz) hk)
    | exact Sim.mk (loadAt_sim i64 8 ‹_› hk)
    | exact Sim.mk (CPS1Sim.pure ‹_› hk)
public theorem floatPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (floatPrim rt₁ op as₁) (floatPrim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (floatPrim rt₁ · as₁ k₁) (floatPrim rt₂ · as₂ k₂) op
  refine g "toBits" ?_ fun _ => g "ofBits" ?_ fun _ => g "toModel" ?_ fun _ =>
    g "ofModel" ?_ fun _ => g "ofScientific" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {as} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op as h1 h2 h3 h4 h5 h6 h7 h8 =
          match as with | [a, b] => h6 op a b | [a] => h7 op a | x => h8 op x := by
      unfold floatPrim.match_3; simp only [*, dite_false]
      rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
    unfold floatPrim; rw [hm, hm]
    rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩
    · exact Sim.lf
    · rcases as₂ with _ | ⟨a₂, _ | _⟩ <;> try first | exact False.elim has | exact False.elim has.2
      cases floatUnCode op with
      | none => exact Sim.lf
      | some p => exact Sim.mk (rtCall1_sim "lcnf_float_un" p.2 hrt
          (ArgsSim.two (imm64_sim ..) has.1) hk)
    · rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
        try first | exact False.elim has | exact False.elim has.2 | exact False.elim has.2.2
      cases floatBinCode op with
      | none => exact Sim.lf
      | some p => exact Sim.mk (rtCall1_sim "lcnf_float_bin" p.2 hrt
          (ArgsSim.three (imm64_sim ..) has.1 has.2.1) hk)
    · exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals first
    | (apply by_args_nil; exact fun _ _ _ => Sim.lf
       exact Sim.mk (rtCall1_sim _ _ hrt (ArgsSim.three ‹_› ‹_› ‹_›) hk))
    | (apply by_args_nil; (intro _ t _; cases t <;> exact Sim.lf)
       exact Sim.mk (CPS1Sim.pure ‹_› hk))
public theorem charPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (charPrim rt₁ op as₁) (charPrim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (charPrim rt₁ · as₁ k₁) (charPrim rt₂ · as₂ k₂) op
  refine g "ofNat" ?_ fun _ => g "ofNatAux" ?_ fun _ => g "utf8Size" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {h1 h2 h3 h4} :
        charPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 = h4 op as₁ := by
      unfold charPrim.match_1; simp only [*, dite_false]
    unfold charPrim; rw [hm]; exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals (apply by_args_nil; exact fun _ _ _ => Sim.lf)
  all_goals first
    | exact Sim.mk (rtCall1_sim _ _ hrt (ArgsSim.two (imm64_sim ..) ‹_›) hk)
    | exact Sim.mk (CPS1Sim.bind (uintPrim_sim 64 "ofNat" hrt (ArgsSim.one ‹_›))
        (fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 32 hr) hk)
public theorem intFitsSmall_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (intFitsSmall x₁) (intFitsSmall x₂) :=
  CPS1Sim.bind (add64_sim hx (imm64_sim ..)) fun _ _ _ _ _ _ _ _ _ ht =>
    cmpOp_sim .ult 64 ht (imm64_sim ..)
private theorem intAddSub_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (op : String) (code : OpCode [i64, i64] [i64])
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_int_op" (intOpCode op) 64 a₁ b₁ (fun slow j =>
        LeanLCNF.op1 i64 (.ashr i64) [a₁, imm64 1] fun x =>
        LeanLCNF.op1 i64 (.ashr i64) [b₁, imm64 1] fun y =>
        LeanLCNF.op1 i64 code [x, y] fun s => intFitsSmall s fun ok => do
          let e ← boxSmall s fun r => pure (j r); pure (.jnz ok e (← slow))))
      (tagBin rt₂ "lcnf_int_op" (intOpCode op) 64 a₂ b₂ (fun slow j =>
        LeanLCNF.op1 i64 (.ashr i64) [a₂, imm64 1] fun x =>
        LeanLCNF.op1 i64 (.ashr i64) [b₂, imm64 1] fun y =>
        LeanLCNF.op1 i64 code [x, y] fun s => intFitsSmall s fun ok => do
          let e ← boxSmall s fun r => pure (j r); pure (.jnz ok e (← slow)))) := by
  refine tagBin_sim "lcnf_int_op" (intOpCode op) 64 hrt ha hb
    fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA₁ _ hl hSlow => ?_
  apply op1_sim i64 (.ashr i64) (ArgsSim.two (hA₁ ha) (imm64_sim ..))
  intro P₂ _ _ x₁ x₂ _ _ hA₂ hL₂ hx
  apply op1_sim i64 (.ashr i64) (ArgsSim.two (hA₂ (hA₁ hb)) (imm64_sim ..))
  intro P₃ _ _ y₁ y₂ _ _ hA₃ hL₃ hy
  apply op1_sim i64 code (ArgsSim.two (hA₃ hx) hy); intro P₄ _ _ s₁ s₂ _ _ hA₄ hL₄ hs
  apply intFitsSmall_sim hs; intro P₅ _ _ _ _ _ _ hA₅ hL₅ hok
  exact LMSim.bind_jnz hok
    (toJump (boxSmall_sim (hA₅ hs)) (hL₅ (hL₄ (hL₃ (hL₂ hl)))))
    fun m₁ m₂ hm₁ hm₂ => hSlow P₅ m₁ m₂ (by omega) (by omega)
      (fun h => (hA₅ (hA₄ (hA₃ (hA₂ h)))).le hm₁ hm₂)
      (fun h => (hL₅ (hL₄ (hL₃ (hL₂ h)))).le hm₁ hm₂)
private theorem intCmp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (op : String) (o : CmpOp)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_int_op" (intOpCode op) 8 a₁ b₁
        (fun _ j => cmpOp o 64 a₁ b₁ fun c => boolToU8 c fun r => pure (j r)))
      (tagBin rt₂ "lcnf_int_op" (intOpCode op) 8 a₂ b₂
        (fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r))) :=
  tagBin_sim "lcnf_int_op" (intOpCode op) 8 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ =>
    toJump (uintCmp_sim o 64 (hA₁ ha) (hA₁ hb)) hl
private theorem intNatLike_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (op : String)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) : CPS1Sim noPanic P n₁ n₂
      (fun k => isScalarObj a₁ fun s => withJoin1 i64 k fun j => do
        let slow : LM LExpr := intCall rt₁ op a₁ (imm64 1) 64 fun r => pure (j r)
        let fast ← lshr64 a₁ (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
          pure (.jnz ok (j a₁) (← slow))
        pure (.jnz s fast (← slow)))
      (fun k => isScalarObj a₂ fun s => withJoin1 i64 k fun j => do
        let slow : LM LExpr := intCall rt₂ op a₂ (imm64 1) 64 fun r => pure (j r)
        let fast ← lshr64 a₂ (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
          pure (.jnz ok (j a₂) (← slow))
        pure (.jnz s fast (← slow))) := by
  refine CPS1Sim.bind (isScalarObj_sim ha) fun _ _ _ _ _ _ _ hA₁ _ hs =>
    withJoin1_sim i64 fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_
  have hSlow (P' : EnvPred) (u₁ u₂ : Nat)
      (hAS : ∀ {x y}, ArgSim P₂ q₁ q₂ x y → ArgSim P' u₁ u₂ x y)
      (hLS : ∀ {ts x y}, LblSim P₂ q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) :
      LMSim noPanic P' u₁ u₂
        (intCall rt₁ op a₁ (imm64 1) 64 fun r => pure (.jump l₁ [i64] [r]))
        (intCall rt₂ op a₂ (imm64 1) 64 fun r => pure (.jump l₂ [i64] [r])) :=
    toJump (rtCall1_sim "lcnf_int_op" 64 (hAS (hA₂ (hA₁ hrt)))
      (ArgsSim.three (imm64_sim ..) (hAS (hA₂ (hA₁ ha))) (imm64_sim ..))) (hLS hl)
  apply LMSim.bind_jnz (hA₂ hs)
  · apply lshr64_sim (hA₂ (hA₁ ha)) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ ht
    apply cmpOp_sim .eq 64 ht (imm64_sim ..); intro P₄ v₁ v₂ _ _ _ _ hA₄ hL₄ hok
    exact LMSim.bind_jnz_right hok (jump_wp (hL₄ (hL₃ hl)) (ArgsSim.one (hA₄ (hA₃ (hA₂ (hA₁ ha))))))
      (hSlow P₄ v₁ v₂ (fun h => hA₄ (hA₃ h)) (fun h => hL₄ (hL₃ h)))
  · exact fun u₁ u₂ hu₁ hu₂ =>
      hSlow P₂ u₁ u₂ (fun h => h.le hu₁ hu₂) (fun h => h.le hu₁ hu₂)
public theorem intPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (intPrim rt₁ op as₁) (intPrim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (intPrim rt₁ · as₁ k₁) (intPrim rt₂ · as₂ k₂) op
  refine g "ofNat" ?_ fun _ => g "natAbs" ?_ fun _ => g "add" ?_ fun _ => g "sub" ?_ fun _ =>
    g "decEq" ?_ fun _ => g "decLt" ?_ fun _ => g "decLe" ?_ fun _ => g "negSucc" ?_ fun _ =>
    g "neg" ?_ fun _ => g "decNonneg" ?_ fun _ => g "mul" ?_ fun _ => g "ediv" ?_ fun _ =>
    g "emod" ?_ fun _ => g "tdiv" ?_ fun _ => g "tmod" ?_ fun _ => g "divExact" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17} :
        intPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 = h17 op as₁ := by
      unfold intPrim.match_1; simp only [*, dite_false]
    unfold intPrim; rw [hm]; exact Sim.lf
  all_goals revert has
  all_goals repeat (apply by_args_step; exact fun _ => Sim.lf; refine fun _ => ?_)
  all_goals (apply by_args_nil; exact fun _ _ _ => Sim.lf)
  · exact Sim.mk (intNatLike_sim _ hrt ‹_› hk)
  · exact Sim.mk (intNatLike_sim _ hrt ‹_› hk)
  · exact Sim.mk (intAddSub_sim _ (.add i64) hrt ‹_› ‹_› hk)
  · exact Sim.mk (intAddSub_sim _ (.sub i64) hrt ‹_› ‹_› hk)
  · exact Sim.mk (intCmp_sim _ .eq hrt ‹_› ‹_› hk)
  · exact Sim.mk (intCmp_sim _ .slt hrt ‹_› ‹_› hk)
  · exact Sim.mk (intCmp_sim _ .sle hrt ‹_› ‹_› hk)
  all_goals
    refine Sim.mk (rtCall1_sim _ _ hrt ?_ hk)
    repeat' first | exact trivial | (refine ⟨?_, ?_⟩; first | exact imm64_sim .. | assumption)
private theorem int64ToInt_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂
      (fun k => convW (argBitsWidth a₁) 64 a₁ fun x => withJoin1 i64 k fun j => do
        let slow ← intCall rt₁ "ofInt64" x (imm64 1) 64 fun r => pure (j r)
        let fast ← boxSmall x fun r => pure (j r)
        intFitsSmall x fun ok => pure (.jnz ok fast slow))
      (fun k => convW (argBitsWidth a₂) 64 a₂ fun x => withJoin1 i64 k fun j => do
        let slow ← intCall rt₂ "ofInt64" x (imm64 1) 64 fun r => pure (j r)
        let fast ← boxSmall x fun r => pure (j r)
        intFitsSmall x fun ok => pure (.jnz ok fast slow)) := by
  intro k₁ k₂ hk; rw [ha.2.2.1]
  refine CPS1Sim.bind (convW_sim (argBitsWidth a₂) 64 ha) (fun P₁ m₁ m₂ x₁ x₂ _ _ hA₁ _ hx =>
    withJoin1_sim i64 fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_) hk
  refine prebuilt2_op_cmp_jnz_sim (.add i64) .ult true
    (ArgsSim.two (hA₂ hx) (imm64_sim ..)) (imm64_sim ..)
    (fun _ hAS hLS => toJump (rtCall1_sim "lcnf_int_op" 64 (hAS (hA₂ (hA₁ hrt)))
      (ArgsSim.three (imm64_sim ..) (hAS (hA₂ hx)) (imm64_sim ..))) (hLS hl))
    (fun _ _ _ _ _ hAF hLF => toJump (boxSmall_sim (hAF (hA₂ hx))) (hLF hl))
public theorem int64Prim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (int64Prim rt₁ op as₁) (int64Prim rt₂ op as₂) := by
  intro k₁ k₂ hk; apply Sim.out
  let g := eqSim (noPanic := noPanic) (P := P) (n₁ := n₁) (n₂ := n₂)
    (int64Prim rt₁ · as₁ k₁) (int64Prim rt₂ · as₂ k₂) op
  refine g "ofNat" ?_ fun _ => g "decEq" ?_ fun _ => g "decLt" ?_ fun _ => g "decLe" ?_ fun _ =>
    g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ => g "land" ?_ fun _ =>
    g "lor" ?_ fun _ => g "xor" ?_ fun _ => g "neg" ?_ fun _ => g "complement" ?_ fun _ =>
    g "toInt" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {as} {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14} :
        int64Prim.match_1 (fun _ _ => α) op as h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =
          h14 op as := by
      unfold int64Prim.match_1; simp only [*, dite_false]
    unfold int64Prim; rw [hm, hm]; exact Sim.mk (runExtPrim_sim _ hrt has hk)
  all_goals try exact Sim.mk (uintPrim_sim 64 _ hrt has hk)
  all_goals revert has
  all_goals repeat
    (apply by_args_step'; exact Sim.mk (runExtPrim_sim _ hrt (by args_sim) hk)
     refine fun _ => ?_)
  all_goals
    (apply by_args_nil'; exact fun _ _ => Sim.mk (runExtPrim_sim _ hrt (by args_sim) hk))
  all_goals first
    | exact Sim.mk (uintOfNat_sim 64 hrt ‹_› hk)
    | exact Sim.mk (int64ToInt_sim hrt ‹_› hk)
    | exact Sim.mk (uintCmp_sim _ 64 ‹_› ‹_› hk)
public theorem objTagNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (objTagNat x₁) (objTagNat x₂) :=
  CPS1Sim.bind (isScalarObj_sim hx) fun _ _ _ _ _ _ _ hA₁ _ hs =>
    withJoin1_sim i64 fun _ _ _ _ _ _ _ hA₂ _ hl =>
      LMSim.bind_jnz_right (hA₂ hs) (jump_wp hl (ArgsSim.one (hA₂ (hA₁ hx))))
        (toJump (CPS1Sim.bind (loadAt_sim i8 7 (hA₂ (hA₁ hx))) fun _ _ _ _ _ _ _ _ _ ht =>
          CPS1Sim.bind (convW_sim 8 64 ht) fun _ _ _ _ _ _ _ _ _ ht64 =>
            boxSmall_sim ht64) hl)
public theorem externPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (name : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (externPrim rt₁ name as₁) (externPrim rt₂ name as₂) := by
  intro k₁ k₂ hk; apply Sim.out; unfold externPrim
  generalize splitDot name = sp
  rcases sp with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, ps⟩⟩⟩⟩
  · exact Sim.mk (runExtPrim_sim _ hrt has hk)
  · by_cases h0 : p0 = "String"; · subst h0; exact Sim.mk (stringPrim_sim [] hrt has hk)
    by_cases h1 : p0 = "getObjTagNat"
    · subst h1; rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩
      · exact Sim.lf
      · rcases as₂ with _ | ⟨a₂, _ | _⟩ <;>
          try first | exact False.elim has | exact False.elim has.2
        exact Sim.mk (objTagNat_sim has.1 hk)
      · rcases as₂ with _ | ⟨_, _ | ⟨b₂, _ | _⟩⟩ <;>
          try first | exact False.elim has | exact False.elim has.2 | exact False.elim has.2.2
        exact Sim.mk (objTagNat_sim has.2.1 hk)
      · exact Sim.lf
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f13 [p0] := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        simp only [*, dite_false, dite_hd]
      rw [hm, hm]; exact Sim.mk (runExtPrim_sim _ hrt has hk)
  · by_cases h0 : p0 = "Nat"; · subst h0; exact Sim.mk (natPrim_sim p1 hrt has hk)
    by_cases h1 : p0 = "Array"; · subst h1; exact Sim.mk (arrayPrim_sim p1 hrt has hk)
    by_cases h2 : p0 = "String"; · subst h2; exact Sim.mk (stringPrim_sim [p1] hrt has hk)
    by_cases h3 : p0 = "ByteArray"; · subst h3; exact Sim.mk (byteArrayPrim_sim p1 hrt has hk)
    by_cases h4 : p0 = "Float"; · subst h4; exact Sim.mk (floatPrim_sim p1 hrt has hk)
    by_cases h5 : p0 = "Char"; · subst h5; exact Sim.mk (charPrim_sim p1 hrt has hk)
    by_cases h6 : p0 = "Int"; · subst h6; exact Sim.mk (intPrim_sim p1 hrt has hk)
    by_cases h7 : p0 = "Int64"; · subst h7; exact Sim.mk (int64Prim_sim p1 hrt has hk)
    by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
    · rcases hoob with ⟨rfl, rfl⟩
      revert has; apply by_args_step; exact fun _ => Sim.lf; refine fun ha => ?_
      apply by_args_nil; exact fun _ _ _ => Sim.lf
      exact Sim.mk (rtCall1_sim _ _ hrt (ArgsSim.one ha) hk)
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0, p1] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f12 p0 p1 := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        by_cases h8 : p0 = "outOfBounds"
        · subst h8; simp only [true_and] at hoob
          simp only [*, dite_false, dite_true, String.reduceEq]
        · simp only [*, dite_false, dite_f2, dite_f2r]
      rw [hm, hm]
      cases uintWidth? p0 with
      | none => exact Sim.mk (runExtPrim_sim _ hrt has hk)
      | some w => exact Sim.mk (uintPrim_sim w p1 hrt has hk)
  · by_cases h0 : p0 = "String"; · subst h0; exact Sim.mk (stringPrim_sim [p1, p2] hrt has hk)
    by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
    · rcases hsys with ⟨rfl, rfl, rfl⟩; exact Sim.mk (CPS1Sim.pure (imm64_sim ..) hk)
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0, p1, p2] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f13 [p0, p1, p2] := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        by_cases h1 : p0 = "System"
        · subst h1; simp only [true_and] at hsys
          by_cases h2 : p1 = "Platform"
          · subst h2; simp only [true_and] at hsys
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_true, String.reduceEq]
        · simp only [*, dite_false, dite_hd, dite_hd2]
      rw [hm, hm]; exact Sim.mk (runExtPrim_sim _ hrt has hk)
  · by_cases h0 : p0 = "String"; · subst h0; exact Sim.mk (stringPrim_sim _ hrt has hk)
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) (p0 :: p1 :: p2 :: p3 :: ps) f1 f2 f3 f4 f5 f6 f7 f8 f9
            f10 f11 f12 f13 = f13 (p0 :: p1 :: p2 :: p3 :: ps) := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        simp only [*, dite_false, dite_hd, dite_hd2, dite_hd3]
      rw [hm, hm]; exact Sim.mk (runExtPrim_sim _ hrt has hk)

end LeanQbe.T.LeanLCNF.Passes.Control
