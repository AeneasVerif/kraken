module

public import LeanQbe.T.LeanLCNF.Basic
public import LeanQbe.T.LeanLCNF.Lower1
public import LeanQbe.T.LeanLCNF.LExprSem

/-!
# Relational `Lower.lean` ↔ `LExprSem` Simulation Kit for LCNF Control Passes
Total structural equality `codeEq` (`codeEq_eq`) and two-counter relational `LM LExpr` simulation
(`NoPanic`, `ArgSim`, `ArgsSim`, `LblSim`, `LMSim`, `CPS0Sim`, `CPS1Sim`) across `Lower`.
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
public theorem valEq_eq {v₁ v₂ : LcVal} (h : valEq v₁ v₂ = true) : v₁ = v₂ := of_decide_eq_true h
mutual
/-- Total structural equality on `LcCode`. -/
@[expose] public def codeEq : LcCode → LcCode → Bool
  | .let_ x₁ t₁ v₁ k₁, .let_ x₂ t₂ v₂ k₂ => decide (x₁ = x₂ ∧ t₁ = t₂ ∧ v₁ = v₂) && codeEq k₁ k₂
  | .jp j₁ ps₁ b₁ k₁, .jp j₂ ps₂ b₂ k₂ =>
    decide (j₁ = j₂ ∧ ps₁ = ps₂) && codeEq b₁ b₂ && codeEq k₁ k₂
  | .jmp j₁ as₁, .jmp j₂ as₂ => decide (j₁ = j₂ ∧ as₁ = as₂)
  | .cases x₁ alts₁, .cases x₂ alts₂ => decide (x₁ = x₂) && altsEq alts₁ alts₂
  | .ret a₁, .ret a₂ => decide (a₁ = a₂)
  | .unreach, .unreach => true
  | .oset x₁ i₁ y₁ k₁, .oset x₂ i₂ y₂ k₂ => decide (x₁ = x₂ ∧ i₁ = i₂ ∧ y₁ = y₂) && codeEq k₁ k₂
  | .uset x₁ i₁ y₁ k₁, .uset x₂ i₂ y₂ k₂ => decide (x₁ = x₂ ∧ i₁ = i₂ ∧ y₁ = y₂) && codeEq k₁ k₂
  | .sset x₁ n₁ o₁ y₁ t₁ k₁, .sset x₂ n₂ o₂ y₂ t₂ k₂ =>
    decide (x₁ = x₂ ∧ n₁ = n₂ ∧ o₁ = o₂ ∧ y₁ = y₂ ∧ t₁ = t₂) && codeEq k₁ k₂
  | .setTag x₁ c₁ k₁, .setTag x₂ c₂ k₂ => decide (x₁ = x₂ ∧ c₁ = c₂) && codeEq k₁ k₂
  | .inc x₁ n₁ c₁ k₁, .inc x₂ n₂ c₂ k₂ => decide (x₁ = x₂ ∧ n₁ = n₂ ∧ c₁ = c₂) && codeEq k₁ k₂
  | .dec x₁ n₁ c₁ k₁, .dec x₂ n₂ c₂ k₂ => decide (x₁ = x₂ ∧ n₁ = n₂ ∧ c₁ = c₂) && codeEq k₁ k₂
  | .del x₁ k₁, .del x₂ k₂ => decide (x₁ = x₂) && codeEq k₁ k₂
  | _, _ => false
/-- Structural equality across `cases` alternatives. -/
@[expose] public def altsEq : List (LcPat × LcCode) → List (LcPat × LcCode) → Bool
  | [], [] => true
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ => decide (p₁ = p₂) && codeEq b₁ b₂ && altsEq r₁ r₂
  | _, _ => false
end
private theorem and_dec {p : Prop} [Decidable p] {b : Bool} (h : (decide p && b) = true) :
    p ∧ b = true :=
  ⟨of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1, (Bool.and_eq_true .. |>.mp h).2⟩
private theorem and_dec2 {p : Prop} [Decidable p] {b c : Bool} (h : (decide p && b && c) = true) :
    p ∧ b = true ∧ c = true :=
  let h1 := Bool.and_eq_true .. |>.mp h; let h2 := and_dec h1.1; ⟨h2.1, h2.2, h1.2⟩
mutual
public theorem codeEq_eq (c₁ c₂ : LcCode) (h : codeEq c₁ c₂ = true) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | exact False.elim (Bool.false_ne_true h) | skip
  · obtain ⟨⟨rfl, rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨⟨rfl, rfl⟩, hb, hk⟩ := and_dec2 h; rw [codeEq_eq _ _ hb, codeEq_eq _ _ hk]
  · obtain ⟨rfl, rfl⟩ := of_decide_eq_true h; rfl
  · obtain ⟨rfl, ha⟩ := and_dec h; exact congrArg _ (altsEq_eq _ _ ha)
  · exact congrArg _ (of_decide_eq_true h)
  · obtain ⟨⟨rfl, rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨⟨rfl, rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨⟨rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨⟨rfl, rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨⟨rfl, rfl, rfl⟩, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
  · obtain ⟨rfl, hk⟩ := and_dec h; exact congrArg _ (codeEq_eq _ _ hk)
public theorem altsEq_eq : ∀ (a₁ a₂ : List (LcPat × LcCode)), altsEq a₁ a₂ = true → a₁ = a₂ := by
  intro a₁ a₂ h; cases a₁ with
  | nil => cases a₂ with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true h)
  | cons p₁ r₁ => cases a₂ with
    | nil => exact False.elim (Bool.false_ne_true h)
    | cons p₂ r₂ =>
      cases p₁; cases p₂; obtain ⟨rfl, hb, hr⟩ := and_dec2 h
      rw [codeEq_eq _ _ hb, altsEq_eq _ _ hr]
end
/-! ## 2. `Lower1` ↔ `LExprSem` Relational Simulation Foundation -/
/-- Exit postcondition forbids `"lcnf_panic"` (holds automatically for `fun _ _ _ _ => False`). -/
@[expose] public def NoPanic (X : XPost) : Prop := ∀ xs m, ¬ X "lcnf_panic" [i64, i64] xs m
/-- Relational predicate over source `(ρ₁, J₁)` and target `(ρ₂, J₂)` named environments. -/
public abbrev EnvPred : Type := VEnv → JEnv → VEnv → JEnv → Prop
/-- Every SSA variable ID referenced by `a` is strictly below fresh counter `n`. -/
@[expose] public def argIdsBelow (a : LArg) (n : Nat) : Prop :=
  match a with | .var id _ => id < n | .imm _ _ => True
public theorem argIdsBelow_mono {a : LArg} {n m : Nat} (hle : n ≤ m) (h : argIdsBelow a n) :
    argIdsBelow a m := by
  cases a with | var _ _ => exact Nat.lt_of_lt_of_le h hle | imm _ _ => trivial
private theorem castTy_self {V : Ty → Type} : (t : Ty) → (v : V t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, _ => by
    dsimp only [castTy]; cases ha : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue ea => cases hb : tyDecEq b b with
      | isFalse h => exact absurd rfl h | isTrue eb => cases ea; cases eb; rfl
private theorem castListTy_self {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]; cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne | isTrue heq => cases heq; rfl
public theorem venv_get_set_self (ρ : VEnv) (id : Nat) (t : Ty) (v : Val t) :
    (ρ.set id t v).get id t = some v := by
  dsimp only [VEnv.get, VEnv.set]; rw [ite_eq_left rfl]; exact castTy_self t v
public theorem venv_get_set_ne (ρ : VEnv) {id id' : Nat} (hne : id ≠ id') (t u : Ty) (v : Val t) :
    (ρ.set id' t v).get id u = ρ.get id u := by
  dsimp only [VEnv.get, VEnv.set]; rw [ite_eq_right hne]
public theorem larg_eval_vArg_set (ρ : VEnv) (id : Nat) (t τ : Ty) (v : Val t) :
    LArg.eval (ρ.set id t v) τ (.var id t) = if h : t = τ then some (h ▸ v) else none := by
  dsimp only [LArg.eval]; by_cases h : t = τ
  · subst h; rw [ite_eq_left rfl, dite_eq_left rfl, venv_get_set_self]
  · rw [ite_eq_right h, dite_eq_right h]
public theorem larg_eval_set_below {ρ : VEnv} {a : LArg} {n id : Nat} {t τ : Ty} {v : Val t}
    (ha : argIdsBelow a n) (hle : n ≤ id) : LArg.eval (ρ.set id t v) τ a = LArg.eval ρ τ a := by
  cases a with | imm _ _ => rfl | var _ _ =>
    dsimp only [LArg.eval]; rw [venv_get_set_ne ρ (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hle))]
public theorem jenv_get_set_self (J : JEnv) (lid : Nat) (ts : List Ty) (k : Cont ts) :
    (J.set lid ts k).get lid ts = some k := by
  dsimp only [JEnv.get, JEnv.set]; rw [ite_eq_left rfl]; exact castListTy_self ts k
public theorem jenv_get_set_ne (J : JEnv) {lid lid' : Nat} (hne : lid ≠ lid')
    (ts us : List Ty) (k : Cont ts) : (J.set lid' ts k).get lid us = J.get lid us := by
  dsimp only [JEnv.get, JEnv.set]; rw [ite_eq_right hne]
/-- Relational agreement between two SSA operands `a₁` (`< n₁`) and `a₂` (`< n₂`) under `P`. -/
@[expose] public def ArgSim (P : EnvPred) (n₁ n₂ : Nat) (a₁ a₂ : LArg) : Prop :=
  argIdsBelow a₁ n₁ ∧ argIdsBelow a₂ n₂ ∧ argBitsWidth a₁ = argBitsWidth a₂ ∧
  ∀ ρ₁ J₁ ρ₂ J₂, P ρ₁ J₁ ρ₂ J₂ → ∀ τ : Ty, LArg.eval ρ₂ τ a₂ = LArg.eval ρ₁ τ a₁
/-- Pointwise `ArgSim` across two operand lists. -/
@[expose] public def ArgsSim (P : EnvPred) (n₁ n₂ : Nat) : List LArg → List LArg → Prop
  | [], [] => True
  | a :: as, b :: bs => ArgSim P n₁ n₂ a b ∧ ArgsSim P n₁ n₂ as bs
  | _, _ => False
/-- Relational refinement between two SSA join labels `l₁` (`< n₁`) and `l₂` (`< n₂`) under `P`. -/
@[expose] public def LblSim (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) (l₁ l₂ : Nat) : Prop :=
  l₁ < n₁ ∧ l₂ < n₂ ∧ ∀ ρ₁ J₁ ρ₂ J₂, P ρ₁ J₁ ρ₂ J₂ → ∀ k₁, J₁.get l₁ ts = some k₁ →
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
    (f : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂)
    {as₁ as₂ : List LArg} (h : ArgsSim P n₁ n₂ as₁ as₂) : ArgsSim P' m₁ m₂ as₁ as₂ := by
  induction as₁ generalizing as₂ with
  | nil => cases as₂ with | nil => trivial | cons _ _ => exact False.elim h
  | cons _ _ ih =>
    cases as₂ with | nil => exact False.elim h | cons _ _ => exact ⟨f h.1, ih h.2⟩
public theorem ArgsSim.nil (P : EnvPred) (n₁ n₂ : Nat) : ArgsSim P n₁ n₂ [] [] := trivial
public theorem ArgsSim.cons {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ : LArg} {as₁ as₂ : List LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    ArgsSim P n₁ n₂ (a₁ :: as₁) (a₂ :: as₂) := ⟨ha, has⟩
public theorem ArgsSim.one {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ : LArg} (ha : ArgSim P n₁ n₂ a₁ a₂) :
    ArgsSim P n₁ n₂ [a₁] [a₂] := ⟨ha, trivial⟩
public theorem ArgsSim.two {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    ArgsSim P n₁ n₂ [a₁, b₁] [a₂, b₂] := ⟨ha, hb, trivial⟩
public theorem ArgsSim.three {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hc : ArgSim P n₁ n₂ c₁ c₂) :
    ArgsSim P n₁ n₂ [a₁, b₁, c₁] [a₂, b₂, c₂] := ⟨ha, hb, hc, trivial⟩
public theorem ArgsSim.four {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hc : ArgSim P n₁ n₂ c₁ c₂)
    (hd : ArgSim P n₁ n₂ d₁ d₂) : ArgsSim P n₁ n₂ [a₁, b₁, c₁, d₁] [a₂, b₂, c₂, d₂] :=
  ⟨ha, hb, hc, hd, trivial⟩
public theorem ArgSim.imm (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) (v : Val t) :
    ArgSim P n₁ n₂ (.imm t v) (.imm t v) := ⟨trivial, trivial, rfl, fun _ _ _ _ _ _ => rfl⟩
public theorem imm_sim (P : EnvPred) (n₁ n₂ w m : Nat) :
    ArgSim P n₁ n₂ (LeanLCNF.imm w m) (LeanLCNF.imm w m) := ArgSim.imm P n₁ n₂ (.bits w) _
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
    (hp : P ρ₁ J₁ ρ₂ J₂) {as₁ as₂ : List LArg} (ts : List Ty) (h : ArgsSim P n₁ n₂ as₁ as₂) :
    evalArgs ρ₂ ts as₂ = evalArgs ρ₁ ts as₁ := by
  induction ts generalizing as₁ as₂ with
  | nil => cases as₁ <;> cases as₂ <;> first | rfl | exact False.elim h
  | cons t ts ih =>
    cases as₁ with
    | nil => cases as₂ with | nil => rfl | cons _ _ => exact False.elim h
    | cons _ _ =>
      cases as₂ with
      | nil => exact False.elim h
      | cons _ _ => dsimp only [evalArgs]; rw [h.1.2.2.2 ρ₁ J₁ ρ₂ J₂ hp t, ih h.2]
/-- Fresh binders allocated by `ts.mapM freshVar` starting from counter `n`. -/
@[expose] public def mkFreshVars : List Ty → Nat → List LVar
  | [], _ => []
  | t :: ts, n => { id := n, name := "", ty := t } :: mkFreshVars ts (n + 1)
public theorem mapM_freshVar_run (ts : List Ty) (n : Nat) :
    (ts.mapM freshVar).run n = .ok (mkFreshVars ts n, n + ts.length) := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    have h := ih (n + 1)
    rw [List.mapM_cons]
    dsimp only [mkFreshVars, List.length, StateT.run, Bind.bind, StateT.bind, Except.bind,
      Pure.pure, StateT.pure, Except.pure, freshVar, fresh, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet] at h ⊢
    rw [h]; dsimp only; rw [Nat.add_right_comm n 1 ts.length, Nat.add_assoc]
public theorem mkFreshVars_map_ty : ∀ (ts : List Ty) (n : Nat), (mkFreshVars ts n).map (·.ty) = ts
  | [], _ => rfl
  | t :: ts, n => congrArg (t :: ·) (mkFreshVars_map_ty ts (n + 1))
public theorem mkFreshVars_length (ts : List Ty) (n : Nat) :
    (mkFreshVars ts n).length = ts.length := by
  rw [← List.length_map (f := (·.ty)), mkFreshVars_map_ty]
public theorem mkFreshVars_id_bounds (ts : List Ty) (n : Nat) (v : LVar)
    (h : v ∈ mkFreshVars ts n) : n ≤ v.id ∧ v.id < n + ts.length := by
  induction ts generalizing n with
  | nil => cases h
  | cons _ ts ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    · obtain ⟨hge, hlt⟩ := ih (n + 1) h'
      exact ⟨Nat.le_trans (Nat.le_succ _) hge, Nat.add_right_comm n 1 ts.length ▸ hlt⟩
public theorem larg_eval_bind_below {ρ : VEnv} {a : LArg} {n : Nat} {τ : Ty}
    (ha : argIdsBelow a n) {bs : List LVar} {ts : List Ty} (xs : Tup Val ts)
    (hge : ∀ b ∈ bs, n ≤ b.id) : LArg.eval (ρ.bind bs ts xs) τ a = LArg.eval ρ τ a := by
  induction bs generalizing ts ρ with
  | nil => rfl
  | cons b bs ih =>
    cases ts with
    | nil => rfl
    | cons _ ts =>
      dsimp only [VEnv.bind]
      rw [ih xs.2 fun b' hb' => hge b' (List.mem_cons_of_mem _ hb')]
      exact larg_eval_set_below ha (hge b (List.mem_cons_self ..))
/-- Push one fresh variable pair `(n₁, n₂)` of type `t` onto `P`. -/
@[expose] public def EnvPred.pushVar (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂' J₂ =>
    ∃ (ρ₁ ρ₂ : VEnv) (v : Val t), P ρ₁ J₁ ρ₂ J₂ ∧ ρ₁' = ρ₁.set n₁ t v ∧ ρ₂' = ρ₂.set n₂ t v
/-- Push fresh variable tuples `mkFreshVars ts n₁` and `mkFreshVars ts n₂` onto `P`. -/
@[expose] public def EnvPred.pushVars (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂' J₂ => ∃ (ρ₁ ρ₂ : VEnv) (xs : Tup Val ts), P ρ₁ J₁ ρ₂ J₂ ∧
    ρ₁' = ρ₁.bind (mkFreshVars ts n₁) ts xs ∧ ρ₂' = ρ₂.bind (mkFreshVars ts n₂) ts xs
/-- Push one fresh join-label pair `(n₁, n₂)` with identical continuation `K : Cont ts`. -/
@[expose] public def EnvPred.pushLbl (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁ J₁' ρ₂ J₂' =>
    ∃ (J₁ J₂ : JEnv) (K : Cont ts), P ρ₁ J₁ ρ₂ J₂ ∧ J₁' = J₁.set n₁ ts K ∧ J₂' = J₂.set n₂ ts K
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
  ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, by
    rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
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
  ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _),
   Nat.lt_of_lt_of_le h.2.1 (Nat.le_add_right _ _), by
    rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
public theorem ArgSim.pushVars_new (P : EnvPred) (ts : List Ty) (n₁ n₂ : Nat) :
    ArgsSim (P.pushVars n₁ n₂ ts) (n₁ + ts.length) (n₂ + ts.length)
      ((mkFreshVars ts n₁).map vArg) ((mkFreshVars ts n₂).map vArg) := by
  induction ts generalizing P n₁ n₂ with
  | nil => trivial
  | cons t ts ih =>
    dsimp only [mkFreshVars, List.map, List.length, ArgsSim]
    refine ⟨⟨Nat.lt_add_of_pos_right (Nat.succ_pos _), Nat.lt_add_of_pos_right (Nat.succ_pos _),
      by cases t <;> rfl, ?_⟩, ?_⟩
    · rintro _ _ _ _ ⟨ρ₁, ρ₂, ⟨x, xs⟩, _, rfl, rfl⟩ τ
      dsimp only [mkFreshVars, VEnv.bind, vArg]
      rw [larg_eval_bind_below (n := n₂ + 1) (Nat.lt_succ_self _) xs
            (fun b hb => (mkFreshVars_id_bounds ts (n₂ + 1) b hb).1),
          larg_eval_bind_below (n := n₁ + 1) (Nat.lt_succ_self _) xs
            (fun b hb => (mkFreshVars_id_bounds ts (n₁ + 1) b hb).1),
          larg_eval_vArg_set, larg_eval_vArg_set]
    · have ih' := ih (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1)
      rw [Nat.add_right_comm n₁ 1 ts.length, Nat.add_right_comm n₂ 1 ts.length] at ih'
      refine ArgsSim.lift (fun ha => ha.mono (Nat.le_refl _) (Nat.le_refl _) ?_) ih'
      rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, ⟨x, xs⟩, hp, rfl, rfl⟩
      exact ⟨ρ₁.set n₁ t x, ρ₂.set n₂ t x, xs, ⟨ρ₁, ρ₂, x, hp, rfl, rfl⟩, rfl, rfl⟩
public theorem ArgSim.pushLbl_old {P : EnvPred} {n₁ n₂ : Nat} {ts : List Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushLbl n₁ n₂ ts) (n₁ + 1) (n₂ + 1) a₁ a₂ :=
  ⟨argIdsBelow_mono (Nat.le_succ _) h.1, argIdsBelow_mono (Nat.le_succ _) h.2.1, h.2.2.1, by
    rintro ρ₁ _ ρ₂ _ ⟨J₁, J₂, _, hp, _, _⟩; exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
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
  ∀ {n₁' : Nat} {e₁ : LExpr}, act₁.run n₁ = .ok (e₁, n₁') →
    n₁ ≤ n₁' ∧ ∃ e₂ n₂', act₂.run n₂ = .ok (e₂, n₂') ∧ n₂ ≤ n₂' ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (ρ₁ : VEnv) (J₁ : JEnv)
        (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64), (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
        LExpr.wp Γ Q X e₁ ρ₁ J₁ m → LExpr.wp Γ Q X e₂ ρ₂ J₂ m
/-- 0-result CPS builder simulation (`LM LExpr → LM LExpr`). -/
@[expose] public def CPS0Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (W₁ W₂ : LM LExpr → LM LExpr) : Prop :=
  ∀ {k₁ k₂ : LM LExpr}, (∀ (P' : EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
    (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
    (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
    LMSim noPanic P' m₁ m₂ k₁ k₂) → LMSim noPanic P n₁ n₂ (W₁ k₁) (W₂ k₂)
/-- 1-result CPS builder simulation (`(LArg → LM LExpr) → LM LExpr`). -/
@[expose] public def CPS1Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (B₁ B₂ : (LArg → LM LExpr) → LM LExpr) : Prop :=
  ∀ {k₁ k₂ : LArg → LM LExpr}, (∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
    (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
    (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
    ArgSim P' m₁ m₂ r₁ r₂ → LMSim noPanic P' m₁ m₂ (k₁ r₁) (k₂ r₂)) →
    LMSim noPanic P n₁ n₂ (B₁ k₁) (B₂ k₂)
public theorem CPS0Sim.id {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    CPS0Sim noPanic P n₁ n₂ (fun k => k) (fun k => k) :=
  fun hk => hk P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
public theorem CPS0Sim.comp {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {W₁ W₂ U₁ U₂ : LM LExpr → LM LExpr} (hW : CPS0Sim noPanic P n₁ n₂ W₁ W₂)
    (hU : ∀ (P' : EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      CPS0Sim noPanic P' m₁ m₂ U₁ U₂) :
    CPS0Sim noPanic P n₁ n₂ (fun k => W₁ (U₁ k)) (fun k => W₂ (U₂ k)) :=
  fun hk => hW fun P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁ => hU P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁ fun P₂ q₁ q₂ hq₁ hq₂
    hA₂ hL₂ => hk P₂ q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h))
public theorem CPS1Sim.pure {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {r₁ r₂ : LArg}
    (hr : ArgSim P n₁ n₂ r₁ r₂) : CPS1Sim noPanic P n₁ n₂ (fun k => k r₁) (fun k => k r₂) :=
  fun hk => hk P n₁ n₂ r₁ r₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h) hr
private theorem CPS1Sim.bind {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {A₁ A₂ : (LArg → LM LExpr) → LM LExpr} {B₁ B₂ : LArg → (LArg → LM LExpr) → LM LExpr}
    (hA : CPS1Sim noPanic P n₁ n₂ A₁ A₂)
    (hB : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ → CPS1Sim noPanic P' m₁ m₂ (B₁ r₁) (B₂ r₂)) :
    CPS1Sim noPanic P n₁ n₂ (fun k => A₁ fun r => B₁ r k) (fun k => A₂ fun r => B₂ r k) :=
  fun hk => hA fun P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr => hB P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr fun
    P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs => hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁)
      (Nat.le_trans hm₂ hq₂) (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hs
private theorem CPS1Sim.bind0 {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {A₁ A₂ : (LArg → LM LExpr) → LM LExpr} {W₁ W₂ : LArg → LM LExpr → LM LExpr}
    (hA : CPS1Sim noPanic P n₁ n₂ A₁ A₂)
    (hW : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ → CPS0Sim noPanic P' m₁ m₂ (W₁ r₁) (W₂ r₂)) :
    CPS1Sim noPanic P n₁ n₂ (fun k => A₁ fun r => W₁ r (k r)) (fun k => A₂ fun r => W₂ r (k r)) :=
  fun hk => hA fun P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr => hW P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr fun
    P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ => hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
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
    LMSim noPanic P n₁ n₂ (pure .hlt) (pure .hlt) := lm_pure_sim fun _ _ _ _ _ _ _ _ _ _ _ h => h
private theorem lmBind_mp {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : (m >>= f).run n = .ok r) : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind] at h; cases hm : m.run n with
  | error e => rw [show m n = .error e from hm] at h; cases h
  | ok p => rw [show m n = .ok p from hm] at h; exact ⟨p.1, p.2, rfl, h⟩
private theorem lmBind_mpr {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r) : (m >>= f).run n = .ok r := by
  obtain ⟨a, n₁, hm, hf⟩ := h; dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  rw [show m n = .ok (a, n₁) from hm]; exact hf
public theorem lm_bind_run {α β : Type} (m : LM α) (f : α → LM β) (n : Nat) {r : β × Nat} :
    ((m >>= f).run n = .ok r) ↔ ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r :=
  ⟨lmBind_mp, lmBind_mpr⟩
private theorem lm_map_sim {noPanic : Bool} {P P' : EnvPred} {n₁ n₂ m₁ m₂ : Nat}
    {act₁ act₂ : LM LExpr} {F₁ F₂ : LExpr → LExpr}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hact : LMSim noPanic P' m₁ m₂ act₁ act₂)
    (hF : ∀ e₁ e₂, WPRel noPanic P' e₁ e₂ → WPRel noPanic P (F₁ e₁) (F₂ e₂)) :
    ∀ {n₁' e₁}, (do let e ← act₁; pure (F₁ e)).run m₁ = .ok (e₁, n₁') →
      n₁ ≤ n₁' ∧ ∃ e₂ n₂', (do let e ← act₂; pure (F₂ e)).run m₂ = .ok (e₂, n₂') ∧ n₂ ≤ n₂' ∧
        WPRel noPanic P e₁ e₂ := by
  intro _ _ h; obtain ⟨b₁, q₁, hb₁, hp⟩ := lmBind_mp h
  injection hp with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨hq₁, b₂, q₂, hb₂, hq₂, hwp⟩ := hact hb₁
  exact ⟨Nat.le_trans h₁ hq₁, F₂ b₂, q₂, lmBind_mpr ⟨b₂, q₂, hb₂, rfl⟩,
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
  intro _ _ h; obtain ⟨e₁, q₁, he₁, hrest⟩ := lmBind_mp h
  obtain ⟨hq₁, e₂, q₂, he₂, hq₂, hewp⟩ := ha he₁
  obtain ⟨hr₁, out₂, r₂, hout₂, hr₂, hwp⟩ :=
    lm_map_sim (Nat.le_trans h₁ hq₁) (Nat.le_trans h₂ hq₂) (hb q₁ q₂ hq₁ hq₂)
      (fun f₁ f₂ hfwp => hF e₁ e₂ f₁ f₂ hewp hfwp) hrest
  exact ⟨hr₁, out₂, r₂, lmBind_mpr ⟨e₂, q₂, he₂, hout₂⟩, hr₂, hwp⟩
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
    WPRel noPanic P (.jnz c₁ t₁ f₁) (.jnz c₂ t₂ f₂) := by
  rintro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨b, hev, htb, hfb⟩
  exact ⟨b, by rw [hc.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev,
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
    OpCode.wp_mono code xs (fun rv hr =>
      hwpk Γ Q X (ρ₁.set u₁ t rv.1) J₁ (ρ₂.set u₂ t rv.1) J₂ m hnp ⟨ρ₁, ρ₂, rv.1, hp, rfl, rfl⟩ hr)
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
  refine lm_map_sim (Nat.le_add_right n₁ 2) (Nat.le_add_right n₂ 2)
    (hk ((P.pushVar n₁ n₂ t).pushVar (n₁ + 1) (n₂ + 1) u) (n₁ + 2) (n₂ + 2)
      (.var n₁ t) (.var n₂ t) (.var (n₁ + 1) u) (.var (n₂ + 1) u)
      (Nat.le_add_right n₁ 2) (Nat.le_add_right n₂ 2)
      (fun h => h.pushVar_old.pushVar_old) (fun h => h.pushVar_old.pushVar_old)
      (ArgSim.pushVar_new P n₁ n₂ t).pushVar_old
      (ArgSim.pushVar_new (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) u)) ?_ h
  rintro _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, hev, hop⟩
  exact ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hp sig has]; exact hev,
    OpCode.wp_mono code xs (fun rv hr =>
      hwpk Γ Q X ((ρ₁.set n₁ t rv.1).set (n₁ + 1) u rv.2.1) J₁
        ((ρ₂.set n₂ t rv.1).set (n₂ + 1) u rv.2.1) J₂ m hnp
        ⟨ρ₁.set n₁ t rv.1, ρ₂.set n₂ t rv.1, rv.2.1, ⟨ρ₁, ρ₂, rv.1, hp, rfl, rfl⟩, rfl, rfl⟩ hr)
      hop⟩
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
public theorem cmpOp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (o : CmpOp) (w : Nat)
    {a₁ a₂ b₁ b₂ : LArg} (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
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
  obtain ⟨vs₁, m₁, hvs₁, h1⟩ := lmBind_mp h
  rw [mapM_freshVar_run] at hvs₁; injection hvs₁ with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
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
      (by
        rintro _ _ hwpk Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, hev, Ppost, Epost, hΓ, hP, hE⟩
        exact ⟨mkFreshVars_map_ty bs n₂, xs, by rw [evalArgs_eq_of_argsSim hp as hargs]; exact hev,
          Ppost, Epost, hΓ, fun r m' hr => hwpk Γ Q X (ρ₁.bind (mkFreshVars bs n₁) bs r) J₁
            (ρ₂.bind (mkFreshVars bs n₂) bs r) J₂ m' hnp ⟨ρ₁, ρ₂, r, hp, rfl, rfl⟩ (hP r m' hr),
          hE⟩) h1
  exact ⟨hs₁, e₂, q₂, lmBind_mpr ⟨_, _, mapM_freshVar_run bs n₂, he₂⟩, hs₂, hwp⟩
private theorem list_len_one {α : Type} {xs : List α} (h : xs.length = 1) : ∃ x, xs = [x] := by
  cases xs with
  | nil => cases h
  | cons x t => cases t with | nil => exact ⟨x, rfl⟩ | cons _ _ => cases h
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
    J.set n us K = J.set n ts (h ▸ K) := by subst h; rfl
private theorem venv_bind_cast {us ts : List Ty} (h : us = ts) (ρ : VEnv) (ps : List LVar)
    (xs : Tup Val ts) : ρ.bind ps us (h.symm ▸ xs) = ρ.bind ps ts xs := by subst h; rfl
private theorem cont_apply_cast {us ts : List Ty} (h : us = ts) (K : Cont us)
    (xs : Tup Val ts) (m : Mem 64) : K (h.symm ▸ xs) m → (h ▸ K) xs m := by subst h; exact id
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
  subst hty₁; intro Ks hcl; let K₂ := Ks.1; let hcl₂ := hcl.1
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
private theorem le_add1 (n k : Nat) : n ≤ n + 1 + k :=
  Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ k)
private theorem le_of_add1 {n k q : Nat} (h : n + 1 + k ≤ q) : n + 1 ≤ q :=
  Nat.le_trans (Nat.le_add_right _ k) h
public theorem withJoin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (ts : List Ty)
    {rest₁ rest₂ : List LArg → LM LExpr} {pre₁ pre₂ : (List LArg → LExpr) → LM LExpr}
    (hrest : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (ps₁ ps₂ : List LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us l₁ l₂}, LblSim P n₁ n₂ us l₁ l₂ → LblSim P' m₁ m₂ us l₁ l₂) →
      ps₁.length = ts.length → ps₂.length = ts.length → ArgsSim P' m₁ m₂ ps₁ ps₂ →
      LMSim noPanic P' m₁ m₂ (rest₁ ps₁) (rest₂ ps₂))
    (hpre : ∀ (P' : EnvPred) (m₁ m₂ l₁ l₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us a b}, LblSim P n₁ n₂ us a b → LblSim P' m₁ m₂ us a b) →
      LblSim P' m₁ m₂ ts l₁ l₂ →
      LMSim noPanic P' m₁ m₂ (pre₁ (fun args => .jump l₁ ts args))
        (pre₂ (fun args => .jump l₂ ts args))) :
    LMSim noPanic P n₁ n₂ (withJoin ts rest₁ pre₁) (withJoin ts rest₂ pre₂) := by
  intro _ _ h; dsimp only [withJoin] at h ⊢; rw [lm_fresh_run] at h ⊢
  obtain ⟨ps₁, m₁, hps₁, h2⟩ := lmBind_mp h
  rw [mapM_freshVar_run] at hps₁; injection hps₁ with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  let Pl := P.pushLbl n₁ n₂ ts
  have hl (n : Nat) : ((mkFreshVars ts (n + 1)).map vArg).length = ts.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hr₁, e₂, r₂, he₂, hr₂, hwp⟩ :=
    lm_bind2_sim (F₁ := fun blk body => .group [(n₁, mkFreshVars ts (n₁ + 1), blk)] body)
      (F₂ := fun blk body => .group [(n₂, mkFreshVars ts (n₂ + 1), blk)] body)
      (le_add1 n₁ ts.length) (le_add1 n₂ ts.length)
      (hrest (Pl.pushVars (n₁ + 1) (n₂ + 1) ts) (n₁ + 1 + ts.length) (n₂ + 1 + ts.length)
        ((mkFreshVars ts (n₁ + 1)).map vArg) ((mkFreshVars ts (n₂ + 1)).map vArg)
        (le_add1 n₁ ts.length) (le_add1 n₂ ts.length) (fun h => h.pushLbl_old.pushVars_old)
        (fun h => h.pushLbl_old.pushVars_old) (hl n₁) (hl n₂)
        (ArgSim.pushVars_new Pl ts (n₁ + 1) (n₂ + 1)))
      (fun q₁ q₂ hq₁ hq₂ => hpre Pl q₁ q₂ n₁ n₂
        (Nat.le_trans (le_add1 n₁ ts.length) hq₁) (Nat.le_trans (le_add1 n₂ ts.length) hq₂)
        (fun h => h.pushLbl_old.le (le_of_add1 hq₁) (le_of_add1 hq₂))
        (fun h => h.pushLbl_old.le (le_of_add1 hq₁) (le_of_add1 hq₂))
        ((LblSim.pushLbl_new P n₁ n₂ ts).le (le_of_add1 hq₁) (le_of_add1 hq₂)))
      (fun _ _ _ _ hwpBlk hwpBody Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp =>
        group1_wp_sim (mkFreshVars_map_ty ts (n₁ + 1)) (mkFreshVars_map_ty ts (n₂ + 1))
          (fun xs m' K₂ hwb₁ => hwpBlk Γ Q X (ρ₁.bind (mkFreshVars ts (n₁ + 1)) ts xs)
            (J₁.set n₁ ts K₂) (ρ₂.bind (mkFreshVars ts (n₂ + 1)) ts xs) (J₂.set n₂ ts K₂) m' hnp
            ⟨ρ₁, ρ₂, xs, ⟨J₁, J₂, K₂, hp, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
          (fun K₂ hwb₁ => hwpBody Γ Q X ρ₁ (J₁.set n₁ ts K₂) ρ₂ (J₂.set n₂ ts K₂) m hnp
            ⟨J₁, J₂, K₂, hp, rfl, rfl⟩ hwb₁) hwp) h2
  exact ⟨hr₁, e₂, r₂, lmBind_mpr ⟨_, _, mapM_freshVar_run ts (n₂ + 1), he₂⟩, hr₂, hwp⟩
public theorem withJoin1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (t : Ty)
    {pre₁ pre₂ : (LArg → LExpr) → LM LExpr} (hpre : ∀ (P' : EnvPred) (m₁ m₂ l₁ l₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ → (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {us a b}, LblSim P n₁ n₂ us a b → LblSim P' m₁ m₂ us a b) → LblSim P' m₁ m₂ [t] l₁ l₂ →
      LMSim noPanic P' m₁ m₂ (pre₁ fun r => .jump l₁ [t] [r]) (pre₂ fun r => .jump l₂ [t] [r])) :
    CPS1Sim noPanic P n₁ n₂ (fun k => withJoin1 t k pre₁) (fun k => withJoin1 t k pre₂) := by
  intro k₁ k₂ hk; dsimp only [withJoin1]
  refine withJoin_sim [t] (fun P' m₁ m₂ ps₁ ps₂ hm₁ hm₂ hA hL hl₁ hl₂ hps => ?_) hpre
  obtain ⟨r₁, rfl⟩ := list_len_one hl₁; obtain ⟨r₂, rfl⟩ := list_len_one hl₂
  exact hk P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hps.1
public theorem LMSim.bind_jnz_left {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {tAct₁ tAct₂ : LM LExpr} {f₁ f₂ : LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : LMSim noPanic P n₁ n₂ tAct₁ tAct₂)
    (hf : ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (ρ₁ : VEnv) (J₁ : JEnv)
      (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64), (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
      LExpr.wp Γ Q X f₁ ρ₁ J₁ m → LExpr.wp Γ Q X f₂ ρ₂ J₂ m) : LMSim noPanic P n₁ n₂
      (do let t ← tAct₁; pure (.jnz c₁ t f₁)) (do let t ← tAct₂; pure (.jnz c₂ t f₂)) :=
  lm_map_sim (Nat.le_refl _) (Nat.le_refl _) ht fun _ _ htwp => jnz_wp hc htwp hf
public theorem LMSim.bind_jnz_right {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {t₁ t₂ : LExpr} {fAct₁ fAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (ρ₁ : VEnv) (J₁ : JEnv)
      (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64), (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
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
public theorem argsSim_append {P : EnvPred} {n₁ n₂ : Nat} {xs₁ xs₂ ys₁ ys₂ : List LArg}
    (hx : ArgsSim P n₁ n₂ xs₁ xs₂) (hy : ArgsSim P n₁ n₂ ys₁ ys₂) :
    ArgsSim P n₁ n₂ (xs₁ ++ ys₁) (xs₂ ++ ys₂) := by
  induction xs₁ generalizing xs₂ with
  | nil => cases xs₂ with | nil => exact hy | cons _ _ => exact False.elim hx
  | cons _ _ ih =>
    cases xs₂ with | nil => exact False.elim hx | cons _ _ => exact ⟨hx.1, ih hx.2⟩
public theorem argsSim_length {P : EnvPred} {n₁ n₂ : Nat} {xs₁ xs₂ : List LArg}
    (h : ArgsSim P n₁ n₂ xs₁ xs₂) : xs₁.length = xs₂.length := by
  induction xs₁ generalizing xs₂ with
  | nil => cases xs₂ with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ _ ih =>
    cases xs₂ with | nil => exact False.elim h | cons _ _ => exact congrArg Nat.succ (ih h.2)
private theorem rtCall1_go_sim {noPanic : Bool} {fn : Sym} {resW : Nat}
    {as₁ as₂ : List LArg} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg} {acc₁ acc₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂)
    (hacc : ArgsSim P n₁ n₂ acc₁ acc₂) :
    CPS1Sim noPanic P n₁ n₂ (fun k => rtCall1.go rt₁ fn resW k as₁ acc₁)
      (fun k => rtCall1.go rt₂ fn resW k as₂ acc₂) := by
  induction as₁ generalizing as₂ P n₁ n₂ rt₁ rt₂ acc₁ acc₂ with
  | nil =>
    cases as₂ with
    | cons _ _ => exact False.elim has
    | nil =>
      intro k₁ k₂ hk; dsimp only [rtCall1.go]; rw [argsSim_length hacc]
      exact CPS1Sim.bind (call1_sim fn _ i64 (ArgsSim.cons hrt hacc))
        (fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 resW hr) hk
  | cons _ _ ih =>
    cases as₂ with
    | nil => exact False.elim has
    | cons a₂ _ =>
      intro k₁ k₂ hk; dsimp only [rtCall1.go]; rw [has.1.2.2.1]
      exact CPS1Sim.bind (convW_sim (argBitsWidth a₂) 64 has.1) (fun _ _ _ _ _ _ _ hA _ hx =>
        ih (hA hrt) (ArgsSim.lift hA has.2)
          (argsSim_append (ArgsSim.lift hA hacc) (ArgsSim.one hx))) hk
public theorem rtCall1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg} (fn : Sym)
    {as₁ as₂ : List LArg} (resW : Nat) (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (rtCall1 rt₁ fn as₁ resW) (rtCall1 rt₂ fn as₂ resW) :=
  rtCall1_go_sim hrt has (ArgsSim.nil ..)
public theorem boolToU8_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {b₁ b₂ : LArg}
    (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂ (boolToU8 b₁) (boolToU8 b₂) :=
  op1_sim i8 (.ofBool 8) (ArgsSim.one hb)
public theorem boxSmall_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (boxSmall x₁) (boxSmall x₂) :=
  CPS1Sim.bind (shl64_sim hx (imm64_sim ..)) fun _ _ _ _ _ _ _ _ _ hs => or64_sim hs (imm64_sim ..)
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
  exact hk P₆ w₁ w₂
    (Nat.le_trans hm₁ <| Nat.le_trans hq₁ <| Nat.le_trans hs₁ <|
      Nat.le_trans hu₁ <| Nat.le_trans hv₁ hw₁)
    (Nat.le_trans hm₂ <| Nat.le_trans hq₂ <| Nat.le_trans hs₂ <|
      Nat.le_trans hu₂ <| Nat.le_trans hv₂ hw₂)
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
    ∀ (n : Nat) {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}, ArgSim P n₁ n₂ rt₁ rt₂ →
      ArgSim P n₁ n₂ x₁ x₂ → CPS0Sim noPanic P n₁ n₂ (emitDec rt₁ x₁ ty n chk)
        (emitDec rt₂ x₂ ty n chk) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _; exact CPS0Sim.id
  | succ n ih =>
    intro _ _ _ _ _ _ _ hrt hx
    exact CPS0Sim.comp (emitDec1_sim ty chk hrt hx) fun _ _ _ _ _ hA _ => ih (hA hrt) (hA hx)
public theorem allocObj_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (sz hdr : Nat) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) :
    CPS1Sim noPanic P n₁ n₂ (allocObj rt₁ sz hdr) (allocObj rt₂ sz hdr) :=
  CPS1Sim.bind0 (call1_sim "lcnf_alloc" [i64, i64] i64 (ArgsSim.two hrt (ArgSim.imm ..)))
    fun _ _ _ _ _ _ _ _ _ hp => storeAt_sim i64 0 (ArgSim.imm ..) hp
public theorem storeFields_sim {noPanic : Bool} {vs₁ vs₂ : List LArg} (off : Nat)
    {P : EnvPred} {n₁ n₂ : Nat} {p₁ p₂ : LArg} (hp : ArgSim P n₁ n₂ p₁ p₂)
    (hvs : ArgsSim P n₁ n₂ vs₁ vs₂) :
    CPS0Sim noPanic P n₁ n₂ (storeFields p₁ off vs₁) (storeFields p₂ off vs₂) := by
  induction vs₁ generalizing vs₂ off P n₁ n₂ p₁ p₂ with
  | nil => cases vs₂ with | nil => exact CPS0Sim.id | cons _ _ => exact False.elim hvs
  | cons _ _ ih => cases vs₂ with
    | nil => exact False.elim hvs
    | cons _ _ =>
      exact CPS0Sim.comp (storeAt_sim i64 off hvs.1 hp) fun _ _ _ _ _ hA _ =>
        ih (off + 8) (hA hp) (ArgsSim.lift hA hvs.2)
public theorem boxU64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (boxU64 rt₁ x₁) (boxU64 rt₂ x₂) :=
  CPS1Sim.bind0 (allocObj_sim 16 (1 + 16 * 2 ^ 32) hrt)
    fun _ _ _ _ _ _ _ hA _ hp => storeAt_sim i64 8 (hA hx) hp
public theorem tagBin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (fn : Sym) (code resW : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    {fast₁ fast₂ : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ (P' : EnvPred) (q₁ q₂ l₁ l₂ : Nat) (slow₁ slow₂ : LM LExpr), n₁ ≤ q₁ → n₂ ≤ q₂ →
      (∀ {x₁ x₂}, ArgSim P n₁ n₂ x₁ x₂ → ArgSim P' q₁ q₂ x₁ x₂) →
      (∀ {us x y}, LblSim P n₁ n₂ us x y → LblSim P' q₁ q₂ us x y) →
      LblSim P' q₁ q₂ [.bits resW] l₁ l₂ → (∀ (P'' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
        (∀ {x₁ x₂}, ArgSim P' q₁ q₂ x₁ x₂ → ArgSim P'' u₁ u₂ x₁ x₂) →
        (∀ {us x y}, LblSim P' q₁ q₂ us x y → LblSim P'' u₁ u₂ us x y) →
        LMSim noPanic P'' u₁ u₂ slow₁ slow₂) →
      LMSim noPanic P' q₁ q₂ (fast₁ slow₁ (fun r => .jump l₁ [.bits resW] [r]))
        (fast₂ slow₂ (fun r => .jump l₂ [.bits resW] [r]))) : CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ fn code resW a₁ b₁ fast₁) (tagBin rt₂ fn code resW a₂ b₂ fast₂) := by
  intro k₁ k₂ hk; dsimp only [tagBin]; apply and64_sim ha hb
  intro P₁ m₁ m₂ ab₁ ab₂ hm₁ hm₂ hA₁ hL₁ hab; apply isScalarObj_sim hab
  intro P₂ s₁ s₂ both₁ both₂ hs₁ hs₂ hA₂ hL₂ hboth
  refine withJoin1_sim (.bits resW) (fun P₃ q₁ q₂ l₁ l₂ hq₁ hq₂ hA₃ hL₃ hl => ?_)
    (fun P₃ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₃ hL₃ hr => hk P₃ q₁ q₂ r₁ r₂
      (Nat.le_trans hm₁ (Nat.le_trans hs₁ hq₁)) (Nat.le_trans hm₂ (Nat.le_trans hs₂ hq₂))
      (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hr)
  have hSlow : ∀ (P'' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x₁ x₂}, ArgSim P₃ q₁ q₂ x₁ x₂ → ArgSim P'' u₁ u₂ x₁ x₂) →
      (∀ {us x y}, LblSim P₃ q₁ q₂ us x y → LblSim P'' u₁ u₂ us x y) → LMSim noPanic P'' u₁ u₂
        (call1 fn [i64, i64, i64, i64] i64 [rt₁, imm64 code, a₁, b₁] fun r =>
          convW 64 resW r fun r' => pure (.jump l₁ [.bits resW] [r']))
        (call1 fn [i64, i64, i64, i64] i64 [rt₂, imm64 code, a₂, b₂] fun r =>
          convW 64 resW r fun r' => pure (.jump l₂ [.bits resW] [r'])) := fun _ _ _ _ _ hAS hLS =>
    toJump (CPS1Sim.bind (call1_sim fn [i64, i64, i64, i64] i64 (ArgsSim.four
      (hAS (hA₃ (hA₂ (hA₁ hrt)))) (imm64_sim ..) (hAS (hA₃ (hA₂ (hA₁ ha))))
      (hAS (hA₃ (hA₂ (hA₁ hb)))))) fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 resW hr) (hLS hl)
  apply LMSim.bind_jnz (hA₃ hboth)
  · exact hfast P₃ q₁ q₂ l₁ l₂ _ _ (Nat.le_trans hm₁ (Nat.le_trans hs₁ hq₁))
      (Nat.le_trans hm₂ (Nat.le_trans hs₂ hq₂)) (fun h => hA₃ (hA₂ (hA₁ h)))
      (fun h => hL₃ (hL₂ (hL₁ h))) hl hSlow
  · exact fun u₁ u₂ hu₁ hu₂ =>
      hSlow P₃ u₁ u₂ hu₁ hu₂ (fun h => h.le hu₁ hu₂) (fun h => h.le hu₁ hu₂)
public theorem natBin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (op : String) (resW : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    {fast₁ fast₂ : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ (P' : EnvPred) (q₁ q₂ l₁ l₂ : Nat) (slow₁ slow₂ : LM LExpr), n₁ ≤ q₁ → n₂ ≤ q₂ →
      (∀ {x₁ x₂}, ArgSim P n₁ n₂ x₁ x₂ → ArgSim P' q₁ q₂ x₁ x₂) →
      (∀ {us x y}, LblSim P n₁ n₂ us x y → LblSim P' q₁ q₂ us x y) →
      LblSim P' q₁ q₂ [.bits resW] l₁ l₂ → (∀ (P'' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
        (∀ {x₁ x₂}, ArgSim P' q₁ q₂ x₁ x₂ → ArgSim P'' u₁ u₂ x₁ x₂) →
        (∀ {us x y}, LblSim P' q₁ q₂ us x y → LblSim P'' u₁ u₂ us x y) →
        LMSim noPanic P'' u₁ u₂ slow₁ slow₂) →
      LMSim noPanic P' q₁ q₂ (fast₁ slow₁ (fun r => .jump l₁ [.bits resW] [r]))
        (fast₂ slow₂ (fun r => .jump l₂ [.bits resW] [r]))) : CPS1Sim noPanic P n₁ n₂
      (natBin rt₁ op resW a₁ b₁ fast₁) (natBin rt₂ op resW a₂ b₂ fast₂) :=
  tagBin_sim "lcnf_nat_slow" (natOpCode op) resW hrt ha hb hfast
private theorem natCmpFast_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (code : Nat) (o : CmpOp)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_nat_slow" code 8 a₁ b₁
        (fun _ j => cmpOp o 64 a₁ b₁ fun c => boolToU8 c fun r => pure (j r)))
      (tagBin rt₂ "lcnf_nat_slow" code 8 a₂ b₂
        (fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r))) :=
  tagBin_sim "lcnf_nat_slow" code 8 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA _ hl _ =>
    toJump (CPS1Sim.bind (cmpOp_sim o 64 (hA ha) (hA hb)) fun _ _ _ _ _ _ _ _ _ hc =>
      boolToU8_sim hc) hl
private theorem natDivModFast_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ z₁ z₂ : LArg} (code : Nat) (opCode : OpCode [i64, i64] [i64])
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂)
    (hb : ArgSim P n₁ n₂ b₁ b₂) (hz : ArgSim P n₁ n₂ z₁ z₂) : CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_nat_slow" code 64 a₁ b₁ (fun _ j =>
        lshr64 b₁ (imm64 1) fun y => cmpOp .eq 64 y (imm64 0) fun z => do
          let e ← lshr64 a₁ (imm64 1) fun x =>
            LeanLCNF.op1 i64 opCode [x, y] fun q => boxSmall q fun r => pure (j r)
          pure (.jnz z (j z₁) e)))
      (tagBin rt₂ "lcnf_nat_slow" code 64 a₂ b₂ (fun _ j =>
        lshr64 b₂ (imm64 1) fun y => cmpOp .eq 64 y (imm64 0) fun z => do
          let e ← lshr64 a₂ (imm64 1) fun x =>
            LeanLCNF.op1 i64 opCode [x, y] fun q => boxSmall q fun r => pure (j r)
          pure (.jnz z (j z₂) e))) := by
  refine tagBin_sim "lcnf_nat_slow" code 64 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => ?_
  apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₂ hL₂ hy
  apply cmpOp_sim .eq 64 hy (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ hcz
  refine LMSim.bind_jnz_right hcz (jump_wp (hL₃ (hL₂ hl)) (ArgsSim.one (hA₃ (hA₂ (hA₁ hz))))) ?_
  exact toJump (CPS1Sim.bind (lshr64_sim (hA₃ (hA₂ (hA₁ ha))) (imm64_sim ..)) fun _ _ _ _ _ _ _ hA₄
    _ hx => CPS1Sim.bind (op1_sim i64 opCode (ArgsSim.two hx (hA₄ (hA₃ hy)))) fun _ _ _ _ _ _ _ _ _
      hqv => boxSmall_sim hqv) (hL₃ (hL₂ hl))
public theorem lm_dite {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {Q : Prop} [Decidable Q]
    {t₁ t₂ : Q → LM LExpr} {e₁ e₂ : ¬ Q → LM LExpr}
    (ht : ∀ h : Q, LMSim noPanic P n₁ n₂ (t₁ h) (t₂ h))
    (he : ∀ h : ¬ Q, LMSim noPanic P n₁ n₂ (e₁ h) (e₂ h)) :
    LMSim noPanic P n₁ n₂ (if h : Q then t₁ h else e₁ h) (if h : Q then t₂ h else e₂ h) := by
  by_cases h : Q
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h
/-! ### `OptSim` / `ArgsSim` Prim Dispatch & Runtime Primitive Simulations -/
section OptDispatch
private abbrev PrimFn := LArg → (LArg → LM LExpr) → List LArg → Option (LM LExpr)
private abbrev ContSim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat) (k₁ k₂ : LArg → LM LExpr) :
    Prop :=
  ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
    (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
    (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
    ArgSim P' m₁ m₂ r₁ r₂ → LMSim noPanic P' m₁ m₂ (k₁ r₁) (k₂ r₂)
private theorem argsSim_nil_eq {P : EnvPred} {n₁ n₂ : Nat} {as₂ : List LArg}
    (h : ArgsSim P n₁ n₂ [] as₂) : as₂ = [] := by
  cases as₂ with | nil => rfl | cons _ _ => exact False.elim h
private theorem argsSim_cons_ex {P : EnvPred} {n₁ n₂ : Nat} {a₁ : LArg} {t₁ as₂ : List LArg}
    (h : ArgsSim P n₁ n₂ (a₁ :: t₁) as₂) :
    ∃ a₂ t₂, as₂ = a₂ :: t₂ ∧ ArgSim P n₁ n₂ a₁ a₂ ∧ ArgsSim P n₁ n₂ t₁ t₂ := by
  cases as₂ with | nil => exact False.elim h | cons a₂ t₂ => exact ⟨a₂, t₂, rfl, h.1, h.2⟩
private def OptSim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (o₁ o₂ : Option (LM LExpr)) : Prop :=
  match o₁, o₂ with
  | some m₁, some m₂ => LMSim noPanic P n₁ n₂ m₁ m₂ | none, none => True | _, _ => False
private def OptArgsSim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (f₁ f₂ : List LArg → Option (LM LExpr)) : Prop :=
  ∀ (as₁ as₂ : List LArg), ArgsSim P n₁ n₂ as₁ as₂ → OptSim noPanic P n₁ n₂ (f₁ as₁) (f₂ as₂)
private def OptArgsSimF (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat) (rt₁ rt₂ : LArg)
    (k₁ k₂ : LArg → LM LExpr) (F : PrimFn) : Prop :=
  OptArgsSim noPanic P n₁ n₂ (F rt₁ k₁) (F rt₂ k₂)
private def ArgsSimFn (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (f₁ f₂ : List LArg → LM LExpr) : Prop :=
  ∀ (as₁ as₂ : List LArg), ArgsSim P n₁ n₂ as₁ as₂ → LMSim noPanic P n₁ n₂ (f₁ as₁) (f₂ as₂)
variable {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
private theorem OptSim.elim {o₁ o₂ : Option (LM LExpr)} {fb₁ fb₂ : LM LExpr} :
    OptSim noPanic P n₁ n₂ o₁ o₂ → LMSim noPanic P n₁ n₂ fb₁ fb₂ →
    LMSim noPanic P n₁ n₂ (match o₁ with | some m => m | none => fb₁)
                          (match o₂ with | some m => m | none => fb₂) := by
  intro ho hfb _ _ h; cases o₁ with
  | none => cases o₂ with | none => exact hfb h | some _ => exact False.elim ho
  | some _ => cases o₂ with | none => exact False.elim ho | some _ => exact ho h
private theorem OptSim.ofParse {α : Type} {p : Option α} {F₁ F₂ : α → Option (LM LExpr)}
    {fb₁ fb₂ : LM LExpr} : (∀ tag, OptSim noPanic P n₁ n₂ (F₁ tag) (F₂ tag)) →
    LMSim noPanic P n₁ n₂ fb₁ fb₂ →
    LMSim noPanic P n₁ n₂ (match p.bind F₁ with | some m => m | none => fb₁)
                          (match p.bind F₂ with | some m => m | none => fb₂) := by
  intro hF hfb _ _ h; cases p with | none => exact hfb h | some tag => exact (hF tag).elim hfb h
private theorem optSim0_raw {f₁ f₂ : List LArg → Option (LM LExpr)} {m₁ m₂ : LM LExpr}
    (hm : LMSim noPanic P n₁ n₂ m₁ m₂) (h0₁ : f₁ [] = some m₁) (h0₂ : f₂ [] = some m₂)
    (hn₁ : ∀ a t, f₁ (a :: t) = none) (hn₂ : ∀ a t, f₂ (a :: t) = none) :
    OptArgsSim noPanic P n₁ n₂ f₁ f₂ := by
  intro as₁ as₂ has; cases as₁ with
  | nil => rw [argsSim_nil_eq has, h0₁, h0₂]; exact hm
  | cons _ _ => obtain ⟨_, _, rfl, _, _⟩ := argsSim_cons_ex has; rw [hn₁, hn₂]; trivial
private theorem optSimS {f₁ f₂ : List LArg → Option (LM LExpr)}
    (hc : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ →
      OptArgsSim noPanic P n₁ n₂ (fun t => f₁ (a₁ :: t)) (fun t => f₂ (a₂ :: t)))
    (h0₁ : f₁ [] = none) (h0₂ : f₂ [] = none) : OptArgsSim noPanic P n₁ n₂ f₁ f₂ := by
  intro as₁ as₂ has; cases as₁ with
  | nil => rw [argsSim_nil_eq has, h0₁, h0₂]; trivial
  | cons _ _ => obtain ⟨_, _, rfl, ha, ht⟩ := argsSim_cons_ex has; exact hc ha _ _ ht
section OptK
variable {rt₁ rt₂ : LArg} {k₁ k₂ : LArg → LM LExpr} {F : PrimFn}
private theorem optSim0 {G : LArg → (LArg → LM LExpr) → LM LExpr}
    (hm : LMSim noPanic P n₁ n₂ (G rt₁ k₁) (G rt₂ k₂))
    (h0 : ∀ rt k, F rt k [] = some (G rt k) := by intros; rfl)
    (hn : ∀ rt k a t, F rt k (a :: t) = none := by intros; rfl) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ F :=
  optSim0_raw hm (h0 _ _) (h0 _ _) (hn _ _) (hn _ _)
private theorem optSim1 {G : LArg → (LArg → LM LExpr) → LArg → LM LExpr}
    (hc : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → LMSim noPanic P n₁ n₂ (G rt₁ k₁ a₁) (G rt₂ k₂ a₂))
    (h1 : ∀ rt k a, F rt k [a] = some (G rt k a) := by intros; rfl)
    (h0 : ∀ rt k, F rt k [] = none := by intros; rfl)
    (hn : ∀ rt k a b t, F rt k (a :: b :: t) = none := by intros; rfl) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ F :=
  optSimS (fun ha => optSim0_raw (hc ha) (h1 _ _ _) (h1 _ _ _) (hn _ _ _) (hn _ _ _))
    (h0 _ _) (h0 _ _)
private theorem optSim2 {G : LArg → (LArg → LM LExpr) → LArg → LArg → LM LExpr}
    (hc : ∀ {a₁ a₂ b₁ b₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P n₁ n₂ b₁ b₂ →
      LMSim noPanic P n₁ n₂ (G rt₁ k₁ a₁ b₁) (G rt₂ k₂ a₂ b₂))
    (h2 : ∀ rt k a b, F rt k [a, b] = some (G rt k a b) := by intros; rfl)
    (h0 : ∀ rt k, F rt k [] = none := by intros; rfl)
    (h1 : ∀ rt k a, F rt k [a] = none := by intros; rfl)
    (hn : ∀ rt k a b c t, F rt k (a :: b :: c :: t) = none := by intros; rfl) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ F :=
  optSimS (fun ha => optSimS (fun hb => optSim0_raw (hc ha hb) (h2 _ _ _ _) (h2 _ _ _ _)
    (hn _ _ _ _) (hn _ _ _ _)) (h1 _ _ _) (h1 _ _ _)) (h0 _ _) (h0 _ _)
private theorem optSim3 {G : LArg → (LArg → LM LExpr) → LArg → LArg → LArg → LM LExpr}
    (hc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P n₁ n₂ b₁ b₂ →
      ArgSim P n₁ n₂ c₁ c₂ → LMSim noPanic P n₁ n₂ (G rt₁ k₁ a₁ b₁ c₁) (G rt₂ k₂ a₂ b₂ c₂))
    (h3 : ∀ rt k a b c, F rt k [a, b, c] = some (G rt k a b c) := by intros; rfl)
    (h0 : ∀ rt k, F rt k [] = none := by intros; rfl)
    (h1 : ∀ rt k a, F rt k [a] = none := by intros; rfl)
    (h2 : ∀ rt k a b, F rt k [a, b] = none := by intros; rfl)
    (hn : ∀ rt k a b c d t, F rt k (a :: b :: c :: d :: t) = none := by intros; rfl) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ F :=
  optSimS (fun ha => optSimS (fun hb => optSimS (fun hc' => optSim0_raw (hc ha hb hc')
    (h3 _ _ _ _ _) (h3 _ _ _ _ _) (hn _ _ _ _ _) (hn _ _ _ _ _)) (h2 _ _ _ _) (h2 _ _ _ _))
    (h1 _ _ _) (h1 _ _ _)) (h0 _ _) (h0 _ _)
private theorem optSim4 {G : LArg → (LArg → LM LExpr) → LArg → LArg → LArg → LArg → LM LExpr}
    (hc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P n₁ n₂ b₁ b₂ →
      ArgSim P n₁ n₂ c₁ c₂ → ArgSim P n₁ n₂ d₁ d₂ →
      LMSim noPanic P n₁ n₂ (G rt₁ k₁ a₁ b₁ c₁ d₁) (G rt₂ k₂ a₂ b₂ c₂ d₂))
    (h4 : ∀ rt k a b c d, F rt k [a, b, c, d] = some (G rt k a b c d) := by intros; rfl)
    (h0 : ∀ rt k, F rt k [] = none := by intros; rfl)
    (h1 : ∀ rt k a, F rt k [a] = none := by intros; rfl)
    (h2 : ∀ rt k a b, F rt k [a, b] = none := by intros; rfl)
    (h3 : ∀ rt k a b c, F rt k [a, b, c] = none := by intros; rfl)
    (hn : ∀ rt k a b c d e t, F rt k (a :: b :: c :: d :: e :: t) = none := by intros; rfl) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ F :=
  optSimS (fun ha => optSimS (fun hb => optSimS (fun hc' => optSimS (fun hd =>
    optSim0_raw (hc ha hb hc' hd) (h4 _ _ _ _ _ _) (h4 _ _ _ _ _ _) (hn _ _ _ _ _ _)
      (hn _ _ _ _ _ _)) (h3 _ _ _ _ _) (h3 _ _ _ _ _)) (h2 _ _ _ _) (h2 _ _ _ _))
    (h1 _ _ _) (h1 _ _ _)) (h0 _ _) (h0 _ _)
end OptK
end OptDispatch
private theorem ArgsSim.getD {P : EnvPred} {n₁ n₂ : Nat} {d₁ d₂ : LArg}
    (hd : ArgSim P n₁ n₂ d₁ d₂) {as₁ as₂ : List LArg} (idx : Nat)
    (h : ArgsSim P n₁ n₂ as₁ as₂) : ArgSim P n₁ n₂ (as₁.getD idx d₁) (as₂.getD idx d₂) := by
  induction as₁ generalizing as₂ idx with
  | nil => rw [argsSim_nil_eq h]; exact hd
  | cons _ _ ih =>
    obtain ⟨_, _, rfl, ha, ht⟩ := argsSim_cons_ex h
    cases idx with | zero => exact ha | succ i => exact ih i ht
private theorem evalExtArgSpecs_sim {P : EnvPred} {n₁ n₂ : Nat} {as₁ as₂ : List LArg}
    (has : ArgsSim P n₁ n₂ as₁ as₂) (specs : List ExtArgSpec) :
    ArgsSim P n₁ n₂ (specs.map (evalExtArgSpec as₁)) (specs.map (evalExtArgSpec as₂)) := by
  induction specs with
  | nil => trivial
  | cons s _ ih => cases s with
    | arg idx => exact ⟨ArgsSim.getD (imm64_sim ..) idx has, ih⟩
    | imm v => exact ⟨imm64_sim P n₁ n₂ v, ih⟩
private theorem runExtPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (parts : List String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (runExtPrim rt₁ parts as₁) (runExtPrim rt₂ parts as₂) := by
  intro k₁ k₂ hk; unfold runExtPrim; rw [argsSim_length has]
  cases extPrimSpec? parts as₂.length with
  | none => dsimp only; exact LMSim.lfail _ _
  | some act => cases act with
    | rtCall fn specs rw => exact rtCall1_sim fn rw hrt (evalExtArgSpecs_sim has specs) hk
    | rtSpill0Call sidx fn specs rw =>
      dsimp only; have hsarg := ArgsSim.getD (imm64_sim P n₁ n₂ 0) sidx has; rw [hsarg.2.2.1]
      apply convW_sim (argBitsWidth (as₂.getD sidx (imm64 0))) 64 hsarg
      intro P₁ m₁ m₂ s64₁ s64₂ hm₁ hm₂ hA₁ hL₁ hs64
      refine storeAt_sim i64 0 hs64 (hA₁ hrt) fun P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ => ?_
      exact rtCall1_sim fn rw (hA₂ (hA₁ hrt))
        (ArgsSim.lift (fun h => hA₂ (hA₁ h)) (evalExtArgSpecs_sim has specs))
        fun P₃ z₁ z₂ r₁ r₂ hz₁ hz₂ hA₃ hL₃ hr => hk P₃ z₁ z₂ r₁ r₂
          (Nat.le_trans hm₁ (Nat.le_trans hq₁ hz₁)) (Nat.le_trans hm₂ (Nat.le_trans hq₂ hz₂))
          (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hr
    | constImm w v => dsimp only; exact CPS1Sim.pure (imm_sim P n₁ n₂ w v) hk
private theorem natPrimOp?_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (tag : NatPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ (fun rt k as => natPrimOp? rt tag as k) := by
  cases tag with
  | add =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow => sub64_sim (hA₁ ha) (imm64_sim ..) fun _ _ _ _ _
        h2₁ h2₂ hA₂ hL₂ hs => add64_sim hs (hA₂ (hA₁ hb)) fun _ _ _ _ _ h3₁ h3₂ hA₃ hL₃ hr =>
        cmpOp_sim .ult 64 hr (hA₃ (hA₂ (hA₁ hb))) fun P₄ w₁ w₂ _ _ h4₁ h4₂ hA₄ hL₄ hovf =>
          LMSim.bind_jnz_left hovf (hSlow P₄ w₁ w₂ (Nat.le_trans h2₁ (Nat.le_trans h3₁ h4₁))
            (Nat.le_trans h2₂ (Nat.le_trans h3₂ h4₂)) (fun h => hA₄ (hA₃ (hA₂ h)))
            (fun h => hL₄ (hL₃ (hL₂ h)))) (jump_wp (hL₄ (hL₃ (hL₂ hl))) (ArgsSim.one (hA₄ hr)))) hk
  | sub =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => cmpOp_sim .ult 64 (hA₁ ha) (hA₁ hb) fun _ _ _ _ _ _ _
        hA₂ hL₂ hlt => LMSim.bind_jnz_right hlt (jump_wp (hL₂ hl) (ArgsSim.one (imm64_sim ..)))
        (toJump (CPS1Sim.bind (sub64_sim (hA₂ (hA₁ ha)) (hA₂ (hA₁ hb))) fun _ _ _ _ _ _ _ _ _ hd =>
          add64_sim hd (imm64_sim ..)) (hL₂ hl))) hk
  | mul =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow =>
        lshr64_sim (hA₁ ha) (imm64_sim ..) fun _ _ _ _ _ h2₁ h2₂ hA₂ hL₂ hx =>
        lshr64_sim (hA₂ (hA₁ hb)) (imm64_sim ..) fun _ _ _ _ _ h3₁ h3₂ hA₃ hL₃ hy =>
        op2_sim i64 i64 (.umulw 64) (ArgsSim.two (hA₃ hx) hy) fun _ _ _ _ _ _ _ h4₁ h4₂ hA₄ hL₄
          hlo hhi => lshr64_sim hlo (imm64_sim ..) fun _ _ _ _ _ h5₁ h5₂ hA₅ hL₅ htop =>
        or64_sim (hA₅ hhi) htop fun _ _ _ _ _ h6₁ h6₂ hA₆ hL₆ hbad =>
        cmpOp_sim .ne 64 hbad (imm64_sim ..) fun P₇ _ _ _ _ h7₁ h7₂ hA₇ hL₇ hovf =>
          LMSim.bind_jnz_swap hovf (toJump (boxSmall_sim (hA₇ (hA₆ (hA₅ hlo))))
              (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl))))))) fun k₁' k₂' hk₁' hk₂' => hSlow P₇ k₁' k₂'
            (Nat.le_trans h2₁ <| Nat.le_trans h3₁ <| Nat.le_trans h4₁ <| Nat.le_trans h5₁ <|
              Nat.le_trans h6₁ <| Nat.le_trans h7₁ hk₁')
            (Nat.le_trans h2₂ <| Nat.le_trans h3₂ <| Nat.le_trans h4₂ <| Nat.le_trans h5₂ <|
              Nat.le_trans h6₂ <| Nat.le_trans h7₂ hk₂')
            (fun h => (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))).le hk₁' hk₂')
            (fun h => (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))).le hk₁' hk₂')) hk
  | div => exact optSim2 fun ha hb => natDivModFast_sim _ (.udiv 64) hrt ha hb (imm64_sim ..) hk
  | mod => exact optSim2 fun ha hb => natDivModFast_sim _ (.urem 64) hrt ha hb ha hk
  | decEq => exact optSim2 fun ha hb => natCmpFast_sim _ .eq hrt ha hb hk
  | decLt => exact optSim2 fun ha hb => natCmpFast_sim _ .ult hrt ha hb hk
  | decLe => exact optSim2 fun ha hb => natCmpFast_sim _ .ule hrt ha hb hk
  | shiftRight =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ =>
        lshr64_sim (hA₁ hb) (imm64_sim ..) fun _ _ _ _ _ _ _ hA₂ hL₂ hy =>
        cmpOp_sim .ult 64 hy (imm64_sim ..) fun _ _ _ _ _ _ _ hA₃ hL₃ hok =>
          LMSim.bind_jnz_left hok (toJump (CPS1Sim.bind (add64_sim (hA₃ hy) (imm64_sim ..))
            fun _ _ _ _ _ _ _ hA₄ _ hy1 => CPS1Sim.bind (lshr64_sim (hA₄ (hA₃ (hA₂ (hA₁ ha)))) hy1)
            fun _ _ _ _ _ _ _ _ _ hx => boxSmall_sim hx) (hL₃ (hL₂ hl)))
            (jump_wp (hL₃ (hL₂ hl)) (ArgsSim.one (imm64_sim ..)))) hk
  | shiftLeft =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow =>
        lshr64_sim (hA₁ hb) (imm64_sim ..) fun _ _ _ _ _ h2₁ h2₂ hA₂ hL₂ hy =>
        cmpOp_sim .ult 64 hy (imm64_sim ..) fun P₃ _ _ _ _ h3₁ h3₂ hA₃ hL₃ hok =>
          LMSim.bind_jnz hok
            (lshr64_sim (hA₃ (hA₂ (hA₁ ha))) (imm64_sim ..) fun _ _ _ _ _ h4₁ h4₂ hA₄ hL₄ hx =>
             shl64_sim hx (hA₄ (hA₃ hy)) fun _ _ _ _ _ h5₁ h5₂ hA₅ hL₅ hz =>
             lshr64_sim hz (hA₅ (hA₄ (hA₃ hy))) fun _ _ _ _ _ h6₁ h6₂ hA₆ hL₆ hx' =>
             cmpOp_sim .eq 64 hx' (hA₆ (hA₅ hx)) fun _ _ _ _ _ h7₁ h7₂ hA₇ hL₇ hok1 =>
             lshr64_sim (hA₇ (hA₆ hz)) (imm64_sim ..) fun _ _ _ _ _ h8₁ h8₂ hA₈ hL₈ htop =>
             cmpOp_sim .eq 64 htop (imm64_sim ..) fun P₉ c₁' c₂' _ _ h9₁ h9₂ hA₉ hL₉ hok2 => by
              intro _ _ hrun; obtain ⟨bx₁, d₁', hbx₁, hr1⟩ := lmBind_mp hrun
              obtain ⟨hd₁', bx₂, d₂', hbx₂, hd₂', hwpbx⟩ :=
                toJump (boxSmall_sim (hA₉ (hA₈ (hA₇ (hA₆ hz)))))
                  (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl)))))))) hbx₁
              have hle₁ := Nat.le_trans h2₁ <| Nat.le_trans h3₁ <| Nat.le_trans h4₁ <|
                Nat.le_trans h5₁ <| Nat.le_trans h6₁ <| Nat.le_trans h7₁ <| Nat.le_trans h8₁ h9₁
              have hle₂ := Nat.le_trans h2₂ <| Nat.le_trans h3₂ <| Nat.le_trans h4₂ <|
                Nat.le_trans h5₂ <| Nat.le_trans h6₂ <| Nat.le_trans h7₂ <| Nat.le_trans h8₂ h9₂
              have hSl (u₁ u₂ : Nat) (hu₁ : c₁' ≤ u₁) (hu₂ : c₂' ≤ u₂) :
                  LMSim noPanic P₉ u₁ u₂ _ _ :=
                hSlow P₉ u₁ u₂ (Nat.le_trans hle₁ hu₁) (Nat.le_trans hle₂ hu₂)
                  (fun h => (hA₉ (hA₈ (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))))).le hu₁ hu₂)
                  (fun h => (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))))).le hu₁ hu₂)
              obtain ⟨hg₁', e₂, g₂', he₂, hg₂', hwp⟩ :=
                lm_bind2_sim hd₁' hd₂' (hSl d₁' d₂' hd₁' hd₂') (fun f₁' f₂' hf₁' hf₂' =>
                    hSl f₁' f₂' (Nat.le_trans hd₁' hf₁') (Nat.le_trans hd₂' hf₂'))
                  (fun _ _ _ _ hwps1 hwps2 =>
                    jnz_wp (hA₉ (hA₈ hok1)) (jnz_wp hok2 hwpbx hwps1) hwps2) hr1
              exact ⟨hg₁', e₂, g₂', lmBind_mpr ⟨bx₂, d₂', hbx₂, he₂⟩, hg₂', hwp⟩)
            (fun m₁ m₂ hm₁ hm₂ => hSlow P₃ m₁ m₂ (Nat.le_trans h2₁ (Nat.le_trans h3₁ hm₁))
              (Nat.le_trans h2₂ (Nat.le_trans h3₂ hm₂))
              (fun h => (hA₃ (hA₂ h)).le hm₁ hm₂) (fun h => (hL₃ (hL₂ h)).le hm₁ hm₂))) hk
  | land =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => toJump (and64_sim (hA₁ ha) (hA₁ hb)) hl) hk
  | lor =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => toJump (or64_sim (hA₁ ha) (hA₁ hb)) hl) hk
  | xor =>
    exact optSim2 fun ha hb => tagBin_sim "lcnf_nat_slow" _ 64 hrt ha hb
      (fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ => toJump (CPS1Sim.bind (op1_sim i64 (.xor i64)
        (ArgsSim.two (hA₁ ha) (hA₁ hb)))
        fun _ _ _ _ _ _ _ _ _ hx => or64_sim hx (imm64_sim ..)) hl) hk
  | pow | gcd =>
    exact optSim2 fun ha hb =>
      rtCall1_sim "lcnf_nat_slow" 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
  | pred =>
    exact optSim1 fun ha => (CPS1Sim.bind (isScalarObj_sim ha) fun _ _ _ _ _ _ _ hA₁ _ hs =>
      withJoin1_sim i64 fun _ _ _ _ _ _ _ hA₂ _ hl => LMSim.bind_jnz_swap (hA₂ hs)
        (toJump (rtCall1_sim "lcnf_nat_slow" 64 (hA₂ (hA₁ hrt))
          (ArgsSim.three (imm64_sim ..) (hA₂ (hA₁ ha)) (imm64_sim ..))) hl) fun u₁ u₂ hu₁ hu₂ =>
          have ha' := (hA₂ (hA₁ ha)).le hu₁ hu₂; have hl' := hl.le hu₁ hu₂
          cmpOp_sim .eq 64 ha' (imm64_sim ..) fun _ _ _ _ _ _ _ hA₃ hL₃ hz =>
            LMSim.bind_jnz_right hz (jump_wp (hL₃ hl') (ArgsSim.one (imm64_sim ..)))
              (toJump (sub64_sim (hA₃ ha') (imm64_sim ..)) (hL₃ hl'))) hk
  | log2 =>
    exact optSim1 fun ha =>
      rtCall1_sim "lcnf_nat_slow" 64 hrt (ArgsSim.three (imm64_sim ..) ha (imm64_sim ..)) hk
  | reprFast => exact optSim1 fun ha => rtCall1_sim "lcnf_nat_to_str" 64 hrt (ArgsSim.one ha) hk
public theorem natPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (natPrim rt₁ op as₁) (natPrim rt₂ op as₂) :=
  fun hk => OptSim.ofParse (fun tag => natPrimOp?_sim tag hrt hk as₁ as₂ has) (LMSim.lfail _ _)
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
  ⟨h.1, h.2.1, by rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
public theorem prebuilt1_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
    {eAct₁ eAct₂ : LM LExpr} (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg} {t₁ t₂ : LExpr}
    (ha : ArgSim P q₁ q₂ a₁ a₂) (hb : ArgSim P q₁ q₂ b₁ b₂) (he : ∀ (P' : EnvPred),
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' q₁ q₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' q₁ q₂ ts x y) →
      LMSim noPanic P' q₁ q₂ eAct₁ eAct₂)
    (ht : ∀ (P' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' u₁ u₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) →
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (ρ₁ : VEnv) (J₁ : JEnv)
        (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64), (noPanic = true → NoPanic X) → P' ρ₁ J₁ ρ₂ J₂ →
        LExpr.wp Γ Q X t₁ ρ₁ J₁ m → LExpr.wp Γ Q X t₂ ρ₂ J₂ m) : LMSim noPanic P q₁ q₂
      (do let e ← eAct₁; cmpOp o w a₁ b₁ fun z => pure (.jnz z t₁ e))
      (do let e ← eAct₂; cmpOp o w a₂ b₂ fun z => pure (.jnz z t₂ e)) := by
  intro end₁ eOut₁ hrun; obtain ⟨fe₁, u₁, hfe₁, hcmp⟩ := lmBind_mp hrun
  obtain ⟨hu₁, fe₂, u₂, hfe₂, hu₂, _⟩ := he P (fun h => h) (fun h => h) hfe₁
  let P₃ := P.pushVar u₁ u₂ .bool
  obtain ⟨_, fe₂', _, hfe₂', _, hwpfe⟩ :=
    he P₃ (fun h => h.pushVar_ge hu₁ hu₂) (fun h => h.pushVar_ge) hfe₁
  rw [hfe₂] at hfe₂'; injection hfe₂' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hTail : LMSim noPanic P u₁ u₂ (cmpOp o w a₁ b₁ fun z => pure (.jnz z t₁ fe₁))
      (cmpOp o w a₂ b₂ fun z => pure (.jnz z t₂ fe₂)) :=
    op1_concrete_sim .bool (.cmp o (.bits w)) (ArgsSim.two (ha.le hu₁ hu₂) (hb.le hu₁ hu₂)) <|
      lm_pure_sim <| jnz_wp (ArgSim.pushVar_new P u₁ u₂ .bool)
        (ht P₃ (u₁ + 1) (u₂ + 1) (Nat.le_succ_of_le hu₁) (Nat.le_succ_of_le hu₂)
          (fun h => (h.le hu₁ hu₂).pushVar_old) (fun h => (h.le hu₁ hu₂).pushVar_old)) hwpfe
  obtain ⟨hcmp₁, eOut₂, end₂, heOut₂, hcmp₂, hwpe⟩ := hTail hcmp
  exact ⟨Nat.le_trans hu₁ hcmp₁, eOut₂, end₂, lmBind_mpr ⟨fe₂, u₂, hfe₂, heOut₂⟩,
    Nat.le_trans hu₂ hcmp₂, hwpe⟩
private theorem jnz_flip_wp {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LArg}
    {s₁ s₂ f₁ f₂ : LExpr} (flip : Bool) (hc : ArgSim P n₁ n₂ c₁ c₂)
    (hs : WPRel noPanic P s₁ s₂) (hf : WPRel noPanic P f₁ f₂) :
    WPRel noPanic P (.jnz c₁ (if flip then f₁ else s₁) (if flip then s₁ else f₁))
      (.jnz c₂ (if flip then f₂ else s₂) (if flip then s₂ else f₂)) := by
  cases flip with | false => exact jnz_wp hc hs hf | true => exact jnz_wp hc hf hs
public theorem prebuilt2_op_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
    {sAct₁ sAct₂ fAct₁ fAct₂ : LM LExpr} {sig : List Ty} (code1 : OpCode sig [i64])
    {as₁ as₂ : List LArg} (o : CmpOp) {b₁ b₂ : LArg} (flip : Bool)
    (has : ArgsSim P q₁ q₂ as₁ as₂) (hb : ArgSim P q₁ q₂ b₁ b₂) (hs : ∀ (P' : EnvPred),
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' q₁ q₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' q₁ q₂ ts x y) →
      LMSim noPanic P' q₁ q₂ sAct₁ sAct₂)
    (hf : ∀ (P' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' u₁ u₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) →
      LMSim noPanic P' u₁ u₂ fAct₁ fAct₂) : LMSim noPanic P q₁ q₂
      (do let sl ← sAct₁; let fa ← fAct₁; LeanLCNF.op1 i64 code1 as₁ fun t => cmpOp o 64 t b₁
            fun ok => pure (.jnz ok (if flip then fa else sl) (if flip then sl else fa)))
      (do let sl ← sAct₂; let fa ← fAct₂; LeanLCNF.op1 i64 code1 as₂ fun t => cmpOp o 64 t b₂
            fun ok => pure (.jnz ok (if flip then fa else sl) (if flip then sl else fa))) := by
  intro end₁ eOut₁ hrun; obtain ⟨sl₁, u₁, hsl₁, h1⟩ := lmBind_mp hrun
  obtain ⟨fa₁, v₁, hfa₁, h2⟩ := lmBind_mp h1
  obtain ⟨hu₁, sl₂, u₂, hsl₂, hu₂, _⟩ := hs P (fun h => h) (fun h => h) hsl₁
  obtain ⟨hv₁, fa₂, v₂, hfa₂, hv₂, _⟩ :=
    hf P u₁ u₂ hu₁ hu₂ (fun h => h.le hu₁ hu₂) (fun h => h.le hu₁ hu₂) hfa₁
  let P₃ := P.pushVar v₁ v₂ i64; let P₄ := P₃.pushVar (v₁ + 1) (v₂ + 1) .bool
  have hqv₁ : q₁ ≤ v₁ := Nat.le_trans hu₁ hv₁; have hqv₂ : q₂ ≤ v₂ := Nat.le_trans hu₂ hv₂
  obtain ⟨_, sl₂', _, hsl₂', _, hwpsl⟩ :=
    hs P₄ (fun h => (h.pushVar_ge hqv₁ hqv₂).pushVar_ge (Nat.le_succ_of_le hqv₁)
      (Nat.le_succ_of_le hqv₂)) (fun h => h.pushVar_ge.pushVar_ge) hsl₁
  rw [hsl₂] at hsl₂'; injection hsl₂' with hp1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1
  obtain ⟨_, fa₂', _, hfa₂', _, hwpfa⟩ := hf P₄ u₁ u₂ hu₁ hu₂
    (fun h => ((h.le hu₁ hu₂).pushVar_ge hv₁ hv₂).pushVar_ge (Nat.le_succ_of_le hv₁)
      (Nat.le_succ_of_le hv₂)) (fun h => (h.le hu₁ hu₂).pushVar_ge.pushVar_ge) hfa₁
  rw [hfa₂] at hfa₂'; injection hfa₂' with hp2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2
  have hTail : LMSim noPanic P v₁ v₂
      (LeanLCNF.op1 i64 code1 as₁ fun t => cmpOp o 64 t b₁ fun ok =>
        pure (.jnz ok (if flip then fa₁ else sl₁) (if flip then sl₁ else fa₁)))
      (LeanLCNF.op1 i64 code1 as₂ fun t => cmpOp o 64 t b₂ fun ok =>
        pure (.jnz ok (if flip then fa₂ else sl₂) (if flip then sl₂ else fa₂))) :=
    op1_concrete_sim i64 code1 (ArgsSim.lift (fun h => h.le hqv₁ hqv₂) has) <|
      op1_concrete_sim .bool (.cmp o (.bits 64))
        (ArgsSim.two (ArgSim.pushVar_new P v₁ v₂ i64) ((hb.le hqv₁ hqv₂).pushVar_old)) <|
      lm_pure_sim <| jnz_flip_wp flip (ArgSim.pushVar_new P₃ (v₁ + 1) (v₂ + 1) .bool) hwpsl hwpfa
  obtain ⟨ht₁, eOut₂, end₂, heOut₂, ht₂, hwpe⟩ := hTail h2
  exact ⟨Nat.le_trans hqv₁ ht₁, eOut₂, end₂,
    lmBind_mpr ⟨sl₂, u₂, hsl₂, lmBind_mpr ⟨fa₂, v₂, hfa₂, heOut₂⟩⟩, Nat.le_trans hqv₂ ht₂, hwpe⟩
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
      (fun _ hAE hLE => toJump (op1_sim (.bits w) code (ArgsSim.two (hAE (hA₁ ha)) (hAE (hA₁ hb))))
        (hLE hl)) (fun _ _ _ _ _ hAT hLT => jump_wp (hLT hl) (ArgsSim.one (hAT (hA₁ hz))))
private theorem uintPrimOp?_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (w : Nat) (tag : UintPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ (fun rt k as => uintPrimOp? rt w tag as k) := by
  cases tag with
  | ofNatLT =>
    refine optSimS (fun ha t₁ t₂ ht => ?_) rfl rfl
    cases t₁ with
    | nil => rw [argsSim_nil_eq ht]; exact uintOfNat_sim w hrt ha hk
    | cons _ t₁' =>
      obtain ⟨_, t₂', rfl, _, ht'⟩ := argsSim_cons_ex ht; cases t₁' with
      | nil => rw [argsSim_nil_eq ht']; exact uintOfNat_sim w hrt ha hk
      | cons _ _ => obtain ⟨_, _, rfl, _, _⟩ := argsSim_cons_ex ht'; trivial
  | add | sub | mul | land | lor | xor =>
    exact optSim2 fun ha hb => op1_sim (.bits w) _ (ArgsSim.two ha hb) hk
  | shiftLeft | shiftRight => exact optSim2 fun ha hb => uintShift_sim w _ ha hb hk
  | div => exact optSim2 fun ha hb => uintDivMod_sim w (.udiv w) ha hb (imm_sim ..) hk
  | mod => exact optSim2 fun ha hb => uintDivMod_sim w (.urem w) ha hb ha hk
  | decEq | decLt | decLe => exact optSim2 fun ha hb => uintCmp_sim _ w ha hb hk
  | complement | neg => exact optSim1 fun ha => op1_sim (.bits w) _ (ArgsSim.one ha) hk
  | fromNat => exact optSim1 fun ha => uintOfNat_sim w hrt ha hk
  | ofBitVec =>
    exact optSim1 fun ha => CPS1Sim.bind0 (uintOfNat_sim w hrt ha)
      (fun _ _ _ _ _ _ _ hA _ _ => emitDec1_sim .tobject true (hA hrt) (hA ha)) hk
  | toNat => exact optSim1 fun ha => uintToNat_sim w hrt ha hk
  | repr =>
    exact optSim1 fun ha => CPS1Sim.bind (uintToNat_sim w hrt ha)
      (fun _ _ _ _ _ _ _ hA _ hr => rtCall1_sim "lcnf_nat_to_str" 64 (hA hrt) (ArgsSim.one hr)) hk
  | toUInt8 | toUInt16 | toUInt32 | toUInt64 => exact optSim1 fun ha => convW_sim w _ ha hk
  | toFloat =>
    exact optSim1 fun ha => CPS1Sim.bind (convW_sim w 64 ha)
      (fun _ _ _ _ _ _ _ hA _ hx => rtCall1_sim "lcnf_float_un" 64 (hA hrt)
        (ArgsSim.two (imm64_sim ..) hx)) hk
public theorem uintPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (w : Nat) (op : String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (uintPrim rt₁ w op as₁) (uintPrim rt₂ w op as₂) :=
  fun hk => OptSim.ofParse (fun tag => uintPrimOp?_sim w tag hrt hk as₁ as₂ has) (LMSim.lfail _ _)
private theorem arrayPrimOp?_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (tag : ArrayPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ (fun rt k as => arrayPrimOp? rt tag as k) := by
  cases tag with
  | empty => exact optSim1 fun _ => rtCall1_sim _ 64 hrt (ArgsSim.one (imm64_sim ..)) hk
  | mkEmpty | mk | toList | pop =>
    exact optSim2 fun _ hb => rtCall1_sim _ 64 hrt (ArgsSim.one hb) hk
  | push | replicate => exact optSim3 fun _ hb hc => rtCall1_sim _ 64 hrt (ArgsSim.two hb hc) hk
  | size =>
    exact optSim2 fun _ ha =>
      CPS1Sim.bind (loadAt_sim i64 8 ha) (fun _ _ _ _ _ _ _ _ _ hsz => boxSmall_sim hsz) hk
  | usize => exact optSim2 fun _ ha => loadAt_sim i64 8 ha hk
  | getBang | getBangBorrowed =>
    exact optSim4 fun _ hd ha hi => rtCall1_sim _ 64 hrt (ArgsSim.four hd ha hi (imm64_sim ..)) hk
  | get | getBorrowed | uget | ugetBorrowed =>
    exact optSim4 fun _ ha hi _ =>
      rtCall1_sim _ 64 hrt (ArgsSim.four (imm64_sim ..) ha hi (imm64_sim ..)) hk
  | setBang | swapIfInBounds =>
    exact optSim4 fun _ ha hi hv => rtCall1_sim _ 64 hrt (ArgsSim.four ha hi hv (imm64_sim ..)) hk
  | set | uset =>
    exact optSimS (fun _ => optSimS (fun ha => optSimS (fun hi => optSimS (fun hv =>
      optSimS (fun _ => optSim0_raw (rtCall1_sim _ 64 hrt (ArgsSim.four ha hi hv (imm64_sim ..)) hk)
        rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl
  | swap =>
    exact optSimS (fun _ => optSimS (fun ha => optSimS (fun hi => optSimS (fun hj =>
      optSimS (fun _ => optSimS (fun _ => optSim0_raw
        (rtCall1_sim _ 64 hrt (ArgsSim.four ha hi hj (imm64_sim ..)) hk)
        rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
        rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl
  | propagateMark => exact optSim4 fun _ _ _ hy => CPS1Sim.pure hy hk
public theorem arrayPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (arrayPrim rt₁ op as₁) (arrayPrim rt₂ op as₂) :=
  fun hk => OptSim.ofParse (fun tag => arrayPrimOp?_sim tag hrt hk as₁ as₂ has) (LMSim.lfail _ _)
private theorem stringPrimOp?_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (tag : StringPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ (fun rt k as => stringPrimOp? rt tag as k) := by
  cases tag with
  | length =>
    exact optSim1 fun hs =>
      CPS1Sim.bind (loadAt_sim i64 24 hs) (fun _ _ _ _ _ _ _ _ _ hr => boxSmall_sim hr) hk
  | utf8ByteSize =>
    exact optSim1 fun hs => CPS1Sim.bind (loadAt_sim i64 8 hs)
      (fun _ _ _ _ _ _ _ _ _ hr => CPS1Sim.bind (sub64_sim hr (imm64_sim ..))
        fun _ _ _ _ _ _ _ _ _ hu => boxSmall_sim hu) hk
  | toList | ofList => exact optSim1 fun hs => rtCall1_sim _ 64 hrt (ArgsSim.one hs) hk
  | push | append => exact optSim2 fun hs hi => rtCall1_sim _ 64 hrt (ArgsSim.two hs hi) hk
  | propagateMark => exact optSim2 fun _ hi => CPS1Sim.pure hi hk
  | decEq | decidableLT | compare =>
    exact optSim2 fun h1 h2 => rtCall1_sim _ 8 hrt (ArgsSim.three (imm64_sim ..) h1 h2) hk
  | posGet2 | posNext2 | posAtEnd | posIsValid =>
    exact optSim2 fun hs hi =>
      rtCall1_sim _ _ hrt (ArgsSim.four (imm64_sim ..) hs hi (imm64_sim ..)) hk
  | posGet3 | posNext3 | posUtf8Byte =>
    exact optSim3 fun hs hi _ =>
      rtCall1_sim _ _ hrt (ArgsSim.four (imm64_sim ..) hs hi (imm64_sim ..)) hk
  | posExtract =>
    exact optSim3 fun hs h1 h2 => rtCall1_sim _ 64 hrt (ArgsSim.four (imm64_sim ..) hs h1 h2) hk
public theorem stringPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (parts : List String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (stringPrim rt₁ parts as₁) (stringPrim rt₂ parts as₂) :=
  fun hk => OptSim.ofParse (fun tag => stringPrimOp?_sim tag hrt hk as₁ as₂ has)
    (runExtPrim_sim _ hrt has hk)
private theorem byteArrayPrimOp?_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (tag : ByteArrayPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ (fun rt k as => byteArrayPrimOp? rt tag as k) := by
  cases tag with
  | empty => exact optSim0 (rtCall1_sim _ 64 hrt (ArgsSim.nil ..) hk)
  | emptyWithCapacity | mk | data =>
    exact optSim1 fun ha => rtCall1_sim _ 64 hrt (ArgsSim.one ha) hk
  | size =>
    exact optSim1 fun hba =>
      CPS1Sim.bind (loadAt_sim i64 8 hba) (fun _ _ _ _ _ _ _ _ _ hsz => boxSmall_sim hsz) hk
  | usize => exact optSim1 fun hba => loadAt_sim i64 8 hba hk
  | push => exact optSim2 fun hba hb => rtCall1_sim _ 64 hrt (ArgsSim.two hba hb) hk
  | getBang =>
    exact optSim2 fun hba hi => rtCall1_sim _ 8 hrt (ArgsSim.three hba hi (imm64_sim ..)) hk
  | get | uget =>
    exact optSim3 fun hba hi _ => rtCall1_sim _ 8 hrt (ArgsSim.three hba hi (imm64_sim ..)) hk
  | setBang =>
    exact optSim3 fun hba hi hb => rtCall1_sim _ 64 hrt (ArgsSim.four hba hi hb (imm64_sim ..)) hk
  | set | uset =>
    exact optSim4 fun hba hi hb _ => rtCall1_sim _ 64 hrt (ArgsSim.four hba hi hb (imm64_sim ..)) hk
  | decEq | decidableLT | compare =>
    exact optSim2 fun ha hb => rtCall1_sim _ 8 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
  | propagateMark => exact optSim2 fun _ hb => CPS1Sim.pure hb hk
public theorem byteArrayPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (byteArrayPrim rt₁ op as₁) (byteArrayPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  refine OptSim.ofParse (fun tag => byteArrayPrimOp?_sim tag hrt hk as₁ as₂ has) ?_
  rw [argsSim_length has]
  by_cases hc : (((op == "hash" || op == "validateUTF8") && as₂.length == 1) ||
      (op == "copySlice" && as₂.length == 6)) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact runExtPrim_sim _ hrt has hk
  · rw [ite_eq_right hc, ite_eq_right hc]; exact LMSim.lfail _ _
private def floatPrimAux (op : String) (p : Option FloatPrimOp) (rt : LArg) (as : List LArg)
    (k : LArg → LM LExpr) : LM LExpr :=
  match p, as with
  | some .idCast, [a] => k a
  | some .ofScientific, [m, s, e] => rtCall1 rt "lcnf_float_of_sci" [m, s, e] 64 k
  | some tag, [a, b] => match tag.binCode? with
    | some (c, rw) => rtCall1 rt "lcnf_float_bin" [imm64 c, a, b] rw k
    | none => LeanLCNF.lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/2"
  | some tag, [a] => match tag.unCode? with
    | some (c, rw) => rtCall1 rt "lcnf_float_un" [imm64 c, a] rw k
    | none => LeanLCNF.lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/1"
  | _, _ => LeanLCNF.lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/{as.length}"
private theorem floatPrim_cases {P : FloatPrimOp → Prop} (hId : P .idCast) (hSci : P .ofScientific)
    (hOther : ∀ tag, (∀ op rt a k, floatPrimAux op (some tag) rt [a] k = match tag.unCode? with
        | some (c, rw) => rtCall1 rt "lcnf_float_un" [imm64 c, a] rw k
        | none => LeanLCNF.lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/1") →
      (∀ op rt a b k, floatPrimAux op (some tag) rt [a, b] k = match tag.binCode? with
        | some (c, rw) => rtCall1 rt "lcnf_float_bin" [imm64 c, a, b] rw k
        | none => LeanLCNF.lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/2") →
      (∀ op rt k, floatPrimAux op (some tag) rt [] k = LeanLCNF.lfail
        s!"LeanLCNF: unsupported Float primitive Float.{op}/{([] : List LArg).length}") →
      (∀ op rt a b c t k, floatPrimAux op (some tag) rt (a :: b :: c :: t) k = LeanLCNF.lfail
        s!"LeanLCNF: unsupported Float primitive Float.{op}/{(a :: b :: c :: t).length}") →
      P tag) (tag : FloatPrimOp) : P tag := by
  cases tag with
  | idCast => exact hId
  | ofScientific => exact hSci
  | _ =>
    exact hOther _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => rfl)
private theorem floatPrimAux_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) (p : Option FloatPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    {k₁ k₂ : LArg → LM LExpr} (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    ArgsSimFn noPanic P n₁ n₂ (floatPrimAux op p rt₁ · k₁) (floatPrimAux op p rt₂ · k₂) := by
  cases p with
  | none => exact fun _ _ _ => LMSim.lfail _ _
  | some tag =>
    refine floatPrim_cases (P := fun t => ArgsSimFn noPanic P n₁ n₂
      (floatPrimAux op (some t) rt₁ · k₁) (floatPrimAux op (some t) rt₂ · k₂)) ?_ ?_ ?_ tag
    · intro as₁ as₂ has; dsimp only
      rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact LMSim.lfail _ _ | skip
      obtain ⟨_, t₂, rfl, ha, ht⟩ := argsSim_cons_ex has; rw [argsSim_nil_eq ht]
      exact CPS1Sim.pure ha hk
    · intro as₁ as₂ has; dsimp only
      rcases as₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> first | exact LMSim.lfail _ _ | skip
      obtain ⟨_, _, rfl, ha, ht1⟩ := argsSim_cons_ex has
      obtain ⟨_, _, rfl, hb, ht2⟩ := argsSim_cons_ex ht1
      obtain ⟨_, _, rfl, hc, ht3⟩ := argsSim_cons_ex ht2; rw [argsSim_nil_eq ht3]
      exact rtCall1_sim "lcnf_float_of_sci" 64 hrt (ArgsSim.three ha hb hc) hk
    · intro tag h1 h2 h0 h3 as₁ as₂ has; dsimp only; rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
      · rw [h0]; exact LMSim.lfail _ _
      · obtain ⟨_, t₂, rfl, ha, ht⟩ := argsSim_cons_ex has; rw [argsSim_nil_eq ht, h1, h1]
        cases tag.unCode? with
        | none => exact LMSim.lfail _ _
        | some p => exact rtCall1_sim "lcnf_float_un" p.2 hrt (ArgsSim.two (imm64_sim ..) ha) hk
      · obtain ⟨_, _, rfl, ha, ht1⟩ := argsSim_cons_ex has
        obtain ⟨_, t₂, rfl, hb, ht2⟩ := argsSim_cons_ex ht1; rw [argsSim_nil_eq ht2, h2, h2]
        cases tag.binCode? with
        | none => exact LMSim.lfail _ _
        | some p =>
          exact rtCall1_sim "lcnf_float_bin" p.2 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
      · rw [h3]; exact LMSim.lfail _ _
public theorem floatPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (floatPrim rt₁ op as₁) (floatPrim rt₂ op as₂) :=
  fun hk => floatPrimAux_sim op (parseFloatOp? op) hrt hk as₁ as₂ has
private def charPrimAux (op : String) (p : Option CharPrimOp) (rt : LArg) (as : List LArg)
    (k : LArg → LM LExpr) : LM LExpr :=
  match p, as with
  | some .fromNat, [n] => rtCall1 rt "lcnf_char_op" [imm64 0, n] 32 k
  | some .ofNatAux, [n, _] => uintOfNat rt 64 n fun r => convW 64 32 r k
  | some .utf8Size, [c] => rtCall1 rt "lcnf_char_op" [imm64 1, c] 64 k
  | _, _ => LeanLCNF.lfail s!"LeanLCNF: unsupported Char primitive Char.{op}/{as.length}"
private theorem charPrimAux_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) (p : Option CharPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    {k₁ k₂ : LArg → LM LExpr} (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    ArgsSimFn noPanic P n₁ n₂ (charPrimAux op p rt₁ · k₁) (charPrimAux op p rt₂ · k₂) := by
  cases p with
  | none => exact fun _ _ _ => LMSim.lfail _ _
  | some tag => cases tag with
    | fromNat | utf8Size =>
      intro as₁ as₂ has; rcases as₁ with _ | ⟨_, _ | _⟩ <;> first | exact LMSim.lfail _ _ | skip
      obtain ⟨_, t₂, rfl, ha, ht⟩ := argsSim_cons_ex has; rw [argsSim_nil_eq ht]
      exact rtCall1_sim _ _ hrt (ArgsSim.two (imm64_sim ..) ha) hk
    | ofNatAux =>
      intro as₁ as₂ has
      rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact LMSim.lfail _ _ | skip
      obtain ⟨_, _, rfl, ha, ht1⟩ := argsSim_cons_ex has
      obtain ⟨_, t₂, rfl, _, ht2⟩ := argsSim_cons_ex ht1; rw [argsSim_nil_eq ht2]
      exact CPS1Sim.bind (uintOfNat_sim 64 hrt ha)
        (fun _ _ _ _ _ _ _ _ _ hr => convW_sim 64 32 hr) hk
public theorem charPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (charPrim rt₁ op as₁) (charPrim rt₂ op as₂) :=
  fun hk => charPrimAux_sim op (parseCharOp? op) hrt hk as₁ as₂ has
public theorem intFitsSmall_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (intFitsSmall x₁) (intFitsSmall x₂) :=
  CPS1Sim.bind (add64_sim hx (imm64_sim ..)) fun _ _ _ _ _ _ _ _ _ ht =>
    cmpOp_sim .ult 64 ht (imm64_sim ..)
private theorem intAddSub_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (code : Nat) (opCode : OpCode [i64, i64] [i64])
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_int_op" code 64 a₁ b₁ fun slow j =>
        LeanLCNF.op1 i64 (.ashr i64) [a₁, imm64 1] fun x =>
        LeanLCNF.op1 i64 (.ashr i64) [b₁, imm64 1] fun y => LeanLCNF.op1 i64 opCode [x, y] fun s =>
        intFitsSmall s fun ok => do
          let e ← boxSmall s fun r => pure (j r); pure (.jnz ok e (← slow)))
      (tagBin rt₂ "lcnf_int_op" code 64 a₂ b₂ fun slow j =>
        LeanLCNF.op1 i64 (.ashr i64) [a₂, imm64 1] fun x =>
        LeanLCNF.op1 i64 (.ashr i64) [b₂, imm64 1] fun y => LeanLCNF.op1 i64 opCode [x, y] fun s =>
        intFitsSmall s fun ok => do
          let e ← boxSmall s fun r => pure (j r); pure (.jnz ok e (← slow))) :=
  tagBin_sim "lcnf_int_op" code 64 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA₁ _ hl hSlow =>
    op1_sim i64 (.ashr i64) (ArgsSim.two (hA₁ ha) (imm64_sim ..))
      fun _ _ _ _ _ h2₁ h2₂ hA₂ hL₂ hx =>
    op1_sim i64 (.ashr i64) (ArgsSim.two (hA₂ (hA₁ hb)) (imm64_sim ..))
      fun _ _ _ _ _ h3₁ h3₂ hA₃ hL₃ hy =>
    op1_sim i64 opCode (ArgsSim.two (hA₃ hx) hy) fun _ _ _ _ _ h4₁ h4₂ hA₄ hL₄ hs =>
    intFitsSmall_sim hs fun P₅ _ _ _ _ h5₁ h5₂ hA₅ hL₅ hok =>
      LMSim.bind_jnz hok (toJump (boxSmall_sim (hA₅ hs)) (hL₅ (hL₄ (hL₃ (hL₂ hl)))))
        fun m₁ m₂ hm₁ hm₂ => hSlow P₅ m₁ m₂
          (Nat.le_trans h2₁ (Nat.le_trans h3₁ (Nat.le_trans h4₁ (Nat.le_trans h5₁ hm₁))))
          (Nat.le_trans h2₂ (Nat.le_trans h3₂ (Nat.le_trans h4₂ (Nat.le_trans h5₂ hm₂))))
          (fun h => (hA₅ (hA₄ (hA₃ (hA₂ h)))).le hm₁ hm₂)
          (fun h => (hL₅ (hL₄ (hL₃ (hL₂ h)))).le hm₁ hm₂)
private theorem intCmp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg}
    (code : Nat) (o : CmpOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂)
    (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_int_op" code 8 a₁ b₁
        fun _ j => cmpOp o 64 a₁ b₁ fun c => boolToU8 c fun r => pure (j r))
      (tagBin rt₂ "lcnf_int_op" code 8 a₂ b₂
        fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r)) :=
  tagBin_sim "lcnf_int_op" code 8 hrt ha hb fun _ _ _ _ _ _ _ _ _ hA₁ _ hl _ =>
    toJump (uintCmp_sim o 64 (hA₁ ha) (hA₁ hb)) hl
private theorem intNatLike_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ a₁ a₂ : LArg}
    (code : Nat) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂
      (fun k => isScalarObj a₁ fun s => withJoin1 i64 k fun j => do
        let slow : LM LExpr :=
          rtCall1 rt₁ "lcnf_int_op" [imm64 code, a₁, imm64 1] 64 fun r => pure (j r)
        let fast ← lshr64 a₁ (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
          pure (.jnz ok (j a₁) (← slow))
        pure (.jnz s fast (← slow)))
      (fun k => isScalarObj a₂ fun s => withJoin1 i64 k fun j => do
        let slow : LM LExpr :=
          rtCall1 rt₂ "lcnf_int_op" [imm64 code, a₂, imm64 1] 64 fun r => pure (j r)
        let fast ← lshr64 a₂ (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
          pure (.jnz ok (j a₂) (← slow))
        pure (.jnz s fast (← slow))) := by
  refine CPS1Sim.bind (isScalarObj_sim ha) fun _ _ _ _ _ _ _ hA₁ _ hs =>
    withJoin1_sim i64 fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_
  have hSlow (P' : EnvPred) (u₁ u₂ : Nat)
      (hAS : ∀ {x y}, ArgSim P₂ q₁ q₂ x y → ArgSim P' u₁ u₂ x y)
      (hLS : ∀ {ts x y}, LblSim P₂ q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) : LMSim noPanic P' u₁ u₂
        (rtCall1 rt₁ "lcnf_int_op" [imm64 code, a₁, imm64 1] 64 fun r => pure (.jump l₁ [i64] [r]))
        (rtCall1 rt₂ "lcnf_int_op" [imm64 code, a₂, imm64 1] 64
          fun r => pure (.jump l₂ [i64] [r])) :=
    toJump (rtCall1_sim "lcnf_int_op" 64 (hAS (hA₂ (hA₁ hrt)))
      (ArgsSim.three (imm64_sim ..) (hAS (hA₂ (hA₁ ha))) (imm64_sim ..))) (hLS hl)
  apply LMSim.bind_jnz (hA₂ hs)
  · apply lshr64_sim (hA₂ (hA₁ ha)) (imm64_sim ..); intro _ _ _ _ _ _ _ hA₃ hL₃ ht
    apply cmpOp_sim .eq 64 ht (imm64_sim ..); intro P₄ v₁ v₂ _ _ _ _ hA₄ hL₄ hok
    exact LMSim.bind_jnz_right hok (jump_wp (hL₄ (hL₃ hl)) (ArgsSim.one (hA₄ (hA₃ (hA₂ (hA₁ ha))))))
      (hSlow P₄ v₁ v₂ (fun h => hA₄ (hA₃ h)) (fun h => hL₄ (hL₃ h)))
  · exact fun u₁ u₂ hu₁ hu₂ => hSlow P₂ u₁ u₂ (fun h => h.le hu₁ hu₂) (fun h => h.le hu₁ hu₂)
private theorem intPrimOp?_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (tag : IntPrimOp) (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    {k₁ k₂ : LArg → LM LExpr} (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    OptArgsSimF noPanic P n₁ n₂ rt₁ rt₂ k₁ k₂ (fun rt k as => intPrimOp? rt tag as k) := by
  cases tag with
  | fromNat | natAbs => exact optSim1 fun ha => intNatLike_sim _ hrt ha hk
  | add | sub => exact optSim2 fun ha hb => intAddSub_sim _ _ hrt ha hb hk
  | decEq | decLt | decLe => exact optSim2 fun ha hb => intCmp_sim _ _ hrt ha hb hk
  | negSucc | neg | decNonneg =>
    exact optSim1 fun ha =>
      rtCall1_sim _ _ hrt (ArgsSim.three (imm64_sim ..) ha (imm64_sim ..)) hk
  | mul | ediv | emod | tdiv | tmod =>
    exact optSim2 fun ha hb => rtCall1_sim _ 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
  | divExact =>
    exact optSim3 fun ha hb _ => rtCall1_sim _ 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
public theorem intPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (intPrim rt₁ op as₁) (intPrim rt₂ op as₂) :=
  fun hk => OptSim.ofParse (fun tag => intPrimOp?_sim tag hrt hk as₁ as₂ has) (LMSim.lfail _ _)
private theorem int64ToInt_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂
      (fun k => convW (argBitsWidth a₁) 64 a₁ fun x => withJoin1 i64 k fun j => do
        let slow ← rtCall1 rt₁ "lcnf_int_op" [imm64 13, x, imm64 1] 64 fun r => pure (j r)
        let fast ← boxSmall x fun r => pure (j r)
        intFitsSmall x fun ok => pure (.jnz ok fast slow))
      (fun k => convW (argBitsWidth a₂) 64 a₂ fun x => withJoin1 i64 k fun j => do
        let slow ← rtCall1 rt₂ "lcnf_int_op" [imm64 13, x, imm64 1] 64 fun r => pure (j r)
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
private theorem simOverride1 {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {G₁ G₂ : LArg → LM LExpr} {fb₁ fb₂ : LM LExpr}
    (h1 : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → LMSim noPanic P n₁ n₂ (G₁ a₁) (G₂ a₂))
    (hfb : LMSim noPanic P n₁ n₂ fb₁ fb₂) : ArgsSimFn noPanic P n₁ n₂
      (fun as => match as with | [a] => G₁ a | _ => fb₁)
      (fun as => match as with | [a] => G₂ a | _ => fb₂) := by
  intro as₁ as₂ has; rcases as₁ with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rw [argsSim_nil_eq has]; exact hfb
  · obtain ⟨_, t₂, rfl, ha, ht⟩ := argsSim_cons_ex has; rw [argsSim_nil_eq ht]; exact h1 ha
  · obtain ⟨_, _, rfl, _, ht⟩ := argsSim_cons_ex has
    obtain ⟨_, _, rfl, _, _⟩ := argsSim_cons_ex ht; exact hfb
private theorem simOverride2 {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {G₁ G₂ : LArg → LArg → LM LExpr} {fb₁ fb₂ : LM LExpr}
    (h2 : ∀ {a₁ a₂ b₁ b₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P n₁ n₂ b₁ b₂ →
      LMSim noPanic P n₁ n₂ (G₁ a₁ b₁) (G₂ a₂ b₂)) (hfb : LMSim noPanic P n₁ n₂ fb₁ fb₂) :
    ArgsSimFn noPanic P n₁ n₂
      (fun as => match as with | [a, b] => G₁ a b | _ => fb₁)
      (fun as => match as with | [a, b] => G₂ a b | _ => fb₂) := by
  intro as₁ as₂ has; rcases as₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · rw [argsSim_nil_eq has]; exact hfb
  · obtain ⟨_, t₂, rfl, _, ht⟩ := argsSim_cons_ex has; rw [argsSim_nil_eq ht]; exact hfb
  · obtain ⟨_, _, rfl, ha, ht⟩ := argsSim_cons_ex has
    obtain ⟨_, t₂, rfl, hb, ht2⟩ := argsSim_cons_ex ht; rw [argsSim_nil_eq ht2]; exact h2 ha hb
  · obtain ⟨_, _, rfl, _, ht1⟩ := argsSim_cons_ex has
    obtain ⟨_, _, rfl, _, ht2⟩ := argsSim_cons_ex ht1
    obtain ⟨_, _, rfl, _, _⟩ := argsSim_cons_ex ht2; exact hfb
public theorem int64Prim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (int64Prim rt₁ op as₁) (int64Prim rt₂ op as₂) := by
  intro k₁ k₂ hk; have hfb : LMSim noPanic P n₁ n₂ _ _ := runExtPrim_sim ["Int64", op] hrt has hk
  unfold int64Prim; cases parseInt64Op? op with
  | none => exact @hfb
  | some tag => cases tag with
    | fromNat => intro _ _ h; exact simOverride1 (uintOfNat_sim 64 hrt · hk) @hfb _ _ has h
    | toInt => intro _ _ h; exact simOverride1 (int64ToInt_sim hrt · hk) @hfb _ _ has h
    | decEq => intro _ _ h; exact simOverride2 (uintCmp_sim .eq 64 · · hk) @hfb _ _ has h
    | decLt => intro _ _ h; exact simOverride2 (uintCmp_sim .slt 64 · · hk) @hfb _ _ has h
    | decLe => intro _ _ h; exact simOverride2 (uintCmp_sim .sle 64 · · hk) @hfb _ _ has h
    | add | sub | mul | land | lor | xor | neg | complement =>
      dsimp only [Int64PrimOp.toUintOp?]
      intro _ _ h; exact (uintPrimOp?_sim 64 _ hrt hk as₁ as₂ has).elim (LMSim.lfail _ _) h
public theorem objTagNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (objTagNat x₁) (objTagNat x₂) :=
  CPS1Sim.bind (isScalarObj_sim hx) fun _ _ _ _ _ _ _ hA₁ _ hs =>
    withJoin1_sim i64 fun _ _ _ _ _ _ _ hA₂ _ hl =>
      LMSim.bind_jnz_right (hA₂ hs) (jump_wp hl (ArgsSim.one (hA₂ (hA₁ hx))))
        (toJump (CPS1Sim.bind (loadAt_sim i8 7 (hA₂ (hA₁ hx))) fun _ _ _ _ _ _ _ _ _ ht =>
          CPS1Sim.bind (convW_sim 8 64 ht) fun _ _ _ _ _ _ _ _ _ ht64 =>
            boxSmall_sim ht64) hl)
private theorem getObjTagNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {k₁ k₂ : LArg → LM LExpr} (hk : ContSim noPanic P n₁ n₂ k₁ k₂) : ArgsSimFn noPanic P n₁ n₂
      (fun as => match as with
        | [_, x] | [x] => objTagNat x k₁
        | _ => LeanLCNF.lfail s!"LeanLCNF: unsupported getObjTagNat arity {as.length}")
      (fun as => match as with
        | [_, x] | [x] => objTagNat x k₂
        | _ => LeanLCNF.lfail s!"LeanLCNF: unsupported getObjTagNat arity {as.length}") := by
  intro as₁ as₂ has
  rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact LMSim.lfail _ _ | skip
  · obtain ⟨_, t₂, rfl, ha, ht⟩ := argsSim_cons_ex has
    cases t₂ with | nil => exact objTagNat_sim ha hk | cons _ _ => exact False.elim ht
  · obtain ⟨_, _, rfl, _, ht⟩ := argsSim_cons_ex has
    obtain ⟨_, t₂, rfl, hb, ht2⟩ := argsSim_cons_ex ht
    cases t₂ with | nil => exact objTagNat_sim hb hk | cons _ _ => exact False.elim ht2
private theorem outOfBounds_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) {k₁ k₂ : LArg → LM LExpr} (hk : ContSim noPanic P n₁ n₂ k₁ k₂) :
    ArgsSimFn noPanic P n₁ n₂
      (fun as => match as with
        | [dv] => rtCall1 rt₁ "lcnf_oob" [dv] 64 k₁
        | _ => LeanLCNF.lfail s!"LeanLCNF: unsupported outOfBounds arity {as.length}")
      (fun as => match as with
        | [dv] => rtCall1 rt₂ "lcnf_oob" [dv] 64 k₂
        | _ => LeanLCNF.lfail s!"LeanLCNF: unsupported outOfBounds arity {as.length}") := by
  intro as₁ as₂ has; rcases as₁ with _ | ⟨_, _ | _⟩ <;> first | exact LMSim.lfail _ _ | skip
  obtain ⟨_, t₂, rfl, ha, ht⟩ := argsSim_cons_ex has; rw [argsSim_nil_eq ht]
  exact rtCall1_sim "lcnf_oob" 64 hrt (ArgsSim.one ha) hk
public theorem externPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (name : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (externPrim rt₁ name as₁) (externPrim rt₂ name as₂) := by
  intro k₁ k₂ hk; unfold externPrim; dsimp only; cases classifyPrimParts (splitDot name) with
  | none => exact runExtPrim_sim _ hrt has hk
  | some fam => cases fam with
    | nat op => exact natPrim_sim op hrt has hk
    | array op => exact arrayPrim_sim op hrt has hk
    | string rest => exact stringPrim_sim rest hrt has hk
    | byteArray op => exact byteArrayPrim_sim op hrt has hk
    | float op => exact floatPrim_sim op hrt has hk
    | char op => exact charPrim_sim op hrt has hk
    | int op => exact intPrim_sim op hrt has hk
    | int64 op => exact int64Prim_sim op hrt has hk
    | uint w op => exact uintPrim_sim w op hrt has hk
    | getObjTagNat => exact getObjTagNat_sim hk as₁ as₂ has
    | getNumBits => exact CPS1Sim.pure (imm64_sim ..) hk
    | outOfBounds => exact outOfBounds_sim hrt hk as₁ as₂ has

end LeanQbe.T.LeanLCNF.Passes.Control
