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

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ## 1. Lawful `LcCode` Structural Equality -/

/-- Total structural equality on `LcVal`. -/
@[expose] def valEq : LcVal → LcVal → Bool
  | .lit a, .lit b => decide (a = b)
  | .erased, .erased => true
  | .ap f₁ as₁, .ap f₂ as₂ => decide (f₁ = f₂ ∧ as₁ = as₂)
  | .ctor c₁ as₁, .ctor c₂ as₂ => decide (c₁ = c₂ ∧ as₁ = as₂)
  | .oproj i₁ x₁, .oproj i₂ x₂ => decide (i₁ = i₂ ∧ x₁ = x₂)
  | .uproj i₁ x₁, .uproj i₂ x₂ => decide (i₁ = i₂ ∧ x₁ = x₂)
  | .sproj n₁ o₁ x₁, .sproj n₂ o₂ x₂ => decide (n₁ = n₂ ∧ o₁ = o₂ ∧ x₁ = x₂)
  | .fap f₁ as₁, .fap f₂ as₂ => decide (f₁ = f₂ ∧ as₁ = as₂)
  | .pap f₁ as₁, .pap f₂ as₂ => decide (f₁ = f₂ ∧ as₁ = as₂)
  | .reset n₁ x₁, .reset n₂ x₂ => decide (n₁ = n₂ ∧ x₁ = x₂)
  | .reuse x₁ c₁ u₁ as₁, .reuse x₂ c₂ u₂ as₂ =>
    decide (x₁ = x₂ ∧ c₁ = c₂ ∧ u₁ = u₂ ∧ as₁ = as₂)
  | .box t₁ x₁, .box t₂ x₂ => decide (t₁ = t₂ ∧ x₁ = x₂)
  | .unbox x₁, .unbox x₂ => decide (x₁ = x₂)
  | .isShared x₁, .isShared x₂ => decide (x₁ = x₂)
  | _, _ => false
theorem valEq_eq {v₁ v₂ : LcVal} (h : valEq v₁ v₂ = true) : v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp [valEq] at h <;> simp [h]
mutual
/-- Total structural equality on `LcCode`. -/
@[expose] def codeEq : LcCode → LcCode → Bool
  | .let_ x₁ t₁ v₁ k₁, .let_ x₂ t₂ v₂ k₂ =>
    decide (x₁ = x₂ ∧ t₁ = t₂) && valEq v₁ v₂ && codeEq k₁ k₂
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
@[expose] def altsEq : List (LcPat × LcCode) → List (LcPat × LcCode) → Bool
  | [], [] => true
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    decide (p₁ = p₂) && codeEq b₁ b₂ && altsEq r₁ r₂
  | _, _ => false
end
mutual
theorem codeEq_eq (c₁ c₂ : LcCode) (h : codeEq c₁ c₂ = true) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> try (cases h; done)
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1, h.1.1.2, valEq_eq h.1.2]; congr; exact codeEq_eq _ _ h.2
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1, h.1.1.2, codeEq_eq _ _ h.1.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, decide_eq_true_eq] at h; rw [h.1, h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, altsEq_eq _ _ h.2]
  · simp only [codeEq, decide_eq_true_eq] at h; rw [h]
  · rfl
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2, codeEq_eq _ _ h.2]
  · simp only [codeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, codeEq_eq _ _ h.2]
theorem altsEq_eq : ∀ (a₁ a₂ : List (LcPat × LcCode)), altsEq a₁ a₂ = true → a₁ = a₂
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | (_, b₁) :: r₁, (_, b₂) :: r₂, h => by
    simp only [altsEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, codeEq_eq b₁ b₂ h.1.2, altsEq_eq r₁ r₂ h.2]
end
/-! ## 2. `Lower1` ↔ `LExprSem` Relational Simulation Foundation -/
/-- Exit postcondition forbids `"lcnf_panic"` (holds automatically for `fun _ _ _ _ => False`). -/
@[expose] def NoPanic (X : XPost) : Prop :=
  ∀ xs m, ¬ X "lcnf_panic" [i64, i64] xs m
/-- Relational predicate over source `(ρ₁, J₁)` and target `(ρ₂, J₂)` named environments. -/
abbrev EnvPred : Type := VEnv → JEnv → VEnv → JEnv → Prop
/-- Every SSA variable ID referenced by `a` is strictly below fresh counter `n`. -/
@[expose] def argIdsBelow (a : LArg) (n : Nat) : Prop :=
  match a with
  | .var id _ => id < n
  | .imm _ _ => True
theorem argIdsBelow_mono {a : LArg} {n m : Nat} (hle : n ≤ m) (h : argIdsBelow a n) :
    argIdsBelow a m := by
  cases a with
  | var _ _ => exact Nat.lt_of_lt_of_le h hle
  | imm _ _ => trivial
private theorem castTy_self {V : Ty → Type} : (t : Ty) → (v : V t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; simp
  | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, _ => by
    dsimp only [castTy]; cases ha : tyDecEq a a with
    | isFalse hne => exact absurd rfl hne
    | isTrue ea =>
      cases hb : tyDecEq b b with
      | isFalse hne => exact absurd rfl hne
      | isTrue eb =>
        have ha' : ea = rfl := rfl
        have hb' : eb = rfl := rfl
        rw [ha', hb']
private theorem castListTy_self {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue heq =>
    have h' : heq = rfl := rfl
    rw [h']
theorem venv_get_set_self (ρ : VEnv) (id : Nat) (t : Ty) (v : Val t) :
    (ρ.set id t v).get id t = some v := by
  simp only [VEnv.get, VEnv.set, ↓reduceIte]
  exact castTy_self t v
theorem venv_get_set_ne (ρ : VEnv) {id id' : Nat} (hne : id ≠ id') (t u : Ty) (v : Val t) :
    (ρ.set id' t v).get id u = ρ.get id u := by
  simp only [VEnv.get, VEnv.set, hne, ↓reduceIte]
theorem larg_eval_vArg_set (ρ : VEnv) (id : Nat) (t τ : Ty) (v : Val t) :
    LArg.eval (ρ.set id t v) τ (.var id t) =
      if h : t = τ then some (h ▸ v) else none := by
  dsimp only [LArg.eval]
  by_cases h : t = τ
  · subst h
    simp only [↓reduceIte, ↓reduceDIte, venv_get_set_self]
  · simp [h]
theorem larg_eval_set_below {ρ : VEnv} {a : LArg} {n id : Nat} {t τ : Ty} {v : Val t}
    (ha : argIdsBelow a n) (hle : n ≤ id) : LArg.eval (ρ.set id t v) τ a = LArg.eval ρ τ a := by
  cases a with
  | imm _ _ => rfl
  | var vid vt =>
    have hne : vid ≠ id := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hle)
    simp only [LArg.eval, venv_get_set_ne ρ hne]
theorem jenv_get_set_self (J : JEnv) (lid : Nat) (ts : List Ty) (k : Cont ts) :
    (J.set lid ts k).get lid ts = some k := by
  simp only [JEnv.get, JEnv.set, ↓reduceIte]
  exact castListTy_self ts k
theorem jenv_get_set_ne (J : JEnv) {lid lid' : Nat} (hne : lid ≠ lid')
    (ts us : List Ty) (k : Cont ts) : (J.set lid' ts k).get lid us = J.get lid us := by
  simp only [JEnv.get, JEnv.set, hne, ↓reduceIte]
/-- Relational agreement between two SSA operands `a₁` (`< n₁`) and `a₂` (`< n₂`) under `P`. -/
@[expose] def ArgSim (P : EnvPred) (n₁ n₂ : Nat) (a₁ a₂ : LArg) : Prop :=
  argIdsBelow a₁ n₁ ∧
  argIdsBelow a₂ n₂ ∧
  argBitsWidth a₁ = argBitsWidth a₂ ∧
  ∀ ρ₁ J₁ ρ₂ J₂, P ρ₁ J₁ ρ₂ J₂ → ∀ τ : Ty, LArg.eval ρ₂ τ a₂ = LArg.eval ρ₁ τ a₁
/-- Pointwise `ArgSim` across two operand lists. -/
@[expose] def ArgsSim (P : EnvPred) (n₁ n₂ : Nat) : List LArg → List LArg → Prop
  | [], [] => True
  | a :: as, b :: bs => ArgSim P n₁ n₂ a b ∧ ArgsSim P n₁ n₂ as bs
  | _, _ => False
/-- Relational refinement between two SSA join labels `l₁` (`< n₁`) and `l₂` (`< n₂`) under `P`. -/
@[expose] def LblSim (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) (l₁ l₂ : Nat) : Prop :=
  l₁ < n₁ ∧
  l₂ < n₂ ∧
  ∀ ρ₁ J₁ ρ₂ J₂, P ρ₁ J₁ ρ₂ J₂ →
    ∀ k₁, J₁.get l₁ ts = some k₁ →
      ∃ k₂, J₂.get l₂ ts = some k₂ ∧ ∀ xs m, k₁ xs m → k₂ xs m
theorem ArgSim.mono {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {a₁ a₂ : LArg}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hP : ∀ ρ₁ J₁ ρ₂ J₂, P' ρ₁ J₁ ρ₂ J₂ → P ρ₁ J₁ ρ₂ J₂)
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim P' m₁ m₂ a₁ a₂ :=
  ⟨argIdsBelow_mono h₁ h.1, argIdsBelow_mono h₂ h.2.1, h.2.2.1,
   fun ρ₁ J₁ ρ₂ J₂ hp => h.2.2.2 ρ₁ J₁ ρ₂ J₂ (hP ρ₁ J₁ ρ₂ J₂ hp)⟩
theorem ArgsSim.lift {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat}
    (f : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) :
    ∀ {as₁ as₂ : List LArg}, ArgsSim P n₁ n₂ as₁ as₂ → ArgsSim P' m₁ m₂ as₁ as₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨f h, ArgsSim.lift f hs⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
theorem ArgsSim.nil (P : EnvPred) (n₁ n₂ : Nat) : ArgsSim P n₁ n₂ [] [] := trivial
theorem ArgsSim.cons {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ : LArg} {as₁ as₂ : List LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    ArgsSim P n₁ n₂ (a₁ :: as₁) (a₂ :: as₂) := ⟨ha, has⟩
theorem ArgsSim.one {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) : ArgsSim P n₁ n₂ [a₁] [a₂] := ⟨ha, trivial⟩
theorem ArgsSim.two {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    ArgsSim P n₁ n₂ [a₁, b₁] [a₂, b₂] := ⟨ha, hb, trivial⟩
theorem ArgsSim.three {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hc : ArgSim P n₁ n₂ c₁ c₂) :
    ArgsSim P n₁ n₂ [a₁, b₁, c₁] [a₂, b₂, c₂] := ⟨ha, hb, hc, trivial⟩
theorem ArgsSim.four {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    (hc : ArgSim P n₁ n₂ c₁ c₂) (hd : ArgSim P n₁ n₂ d₁ d₂) :
    ArgsSim P n₁ n₂ [a₁, b₁, c₁, d₁] [a₂, b₂, c₂, d₂] := ⟨ha, hb, hc, hd, trivial⟩
theorem ArgSim.imm (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) (v : Val t) :
    ArgSim P n₁ n₂ (.imm t v) (.imm t v) :=
  ⟨trivial, trivial, rfl, fun _ _ _ _ _ _ => rfl⟩
theorem imm_sim (P : EnvPred) (n₁ n₂ w m : Nat) :
    ArgSim P n₁ n₂ (LeanLCNF.imm w m) (LeanLCNF.imm w m) :=
  ArgSim.imm P n₁ n₂ (.bits w) (BitVec.ofNat w m)
theorem imm64_sim (P : EnvPred) (n₁ n₂ m : Nat) : ArgSim P n₁ n₂ (imm64 m) (imm64 m) :=
  imm_sim P n₁ n₂ 64 m
theorem LblSim.mono {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {ts : List Ty} {l₁ l₂ : Nat}
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hP : ∀ ρ₁ J₁ ρ₂ J₂, P' ρ₁ J₁ ρ₂ J₂ → P ρ₁ J₁ ρ₂ J₂)
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim P' m₁ m₂ ts l₁ l₂ :=
  ⟨Nat.lt_of_lt_of_le h.1 h₁, Nat.lt_of_lt_of_le h.2.1 h₂,
   fun ρ₁ J₁ ρ₂ J₂ hp => h.2.2 ρ₁ J₁ ρ₂ J₂ (hP ρ₁ J₁ ρ₂ J₂ hp)⟩
theorem evalArgs_eq_of_argsSim {P : EnvPred} {n₁ n₂ : Nat} {ρ₁ ρ₂ : VEnv} {J₁ J₂ : JEnv}
    (hp : P ρ₁ J₁ ρ₂ J₂) : ∀ {as₁ as₂ : List LArg} (ts : List Ty),
      ArgsSim P n₁ n₂ as₁ as₂ →
      evalArgs ρ₂ ts as₂ = evalArgs ρ₁ ts as₁
  | [], [], [], _ => rfl
  | [], [], _ :: _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | _ :: _, _ :: _, t :: ts, ⟨ha, has⟩ => by
    dsimp only [evalArgs]
    rw [ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp t, evalArgs_eq_of_argsSim hp ts has]
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
/-- Fresh binders allocated by `ts.mapM freshVar` starting from counter `n`. -/
@[expose] def mkFreshVars : List Ty → Nat → List LVar
  | [], _ => []
  | t :: ts, n => { id := n, name := "", ty := t } :: mkFreshVars ts (n + 1)
theorem mapM_freshVar_run : ∀ (ts : List Ty) (n : Nat),
    (ts.mapM freshVar).run n = .ok (mkFreshVars ts n, n + ts.length)
  | [], n => by
    simp only [List.mapM_nil, Pure.pure, StateT.pure, Except.pure, StateT.run,
      mkFreshVars, List.length_nil, Nat.add_zero]
  | t :: ts, n => by
    have ih := mapM_freshVar_run ts (n + 1)
    simp only [StateT.run] at ih
    simp only [List.mapM_cons, mkFreshVars, List.length_cons, StateT.run, Bind.bind,
      StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure, freshVar, fresh,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ih]; congr 2; omega
theorem mkFreshVars_map_ty : ∀ (ts : List Ty) (n : Nat), (mkFreshVars ts n).map (·.ty) = ts
  | [], _ => rfl
  | _ :: ts, n => by simp [mkFreshVars, mkFreshVars_map_ty ts (n + 1)]
theorem mkFreshVars_length (ts : List Ty) (n : Nat) :
    (mkFreshVars ts n).length = ts.length := by
  have h := congrArg List.length (mkFreshVars_map_ty ts n)
  simpa using h
theorem mkFreshVars_id_bounds : ∀ (ts : List Ty) (n : Nat) (v : LVar),
    v ∈ mkFreshVars ts n → n ≤ v.id ∧ v.id < n + ts.length
  | [], _, _, h => by cases h
  | _ :: ts, n, v, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨Nat.le_refl _, by simp⟩
    · obtain ⟨hge, hlt⟩ := mkFreshVars_id_bounds ts (n + 1) v h'
      exact ⟨by omega, by simp; omega⟩
theorem larg_eval_bind_below {ρ : VEnv} {a : LArg} {n : Nat} {τ : Ty} (ha : argIdsBelow a n) :
    ∀ {bs : List LVar} {ts : List Ty} (xs : Tup Val ts),
      (∀ b ∈ bs, n ≤ b.id) → LArg.eval (ρ.bind bs ts xs) τ a = LArg.eval ρ τ a
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | b :: bs, _ :: _, (x, xs), hge => by
    dsimp only [VEnv.bind]
    rw [larg_eval_bind_below ha xs (fun b' hb' => hge b' (List.mem_cons_of_mem _ hb'))]
    exact larg_eval_set_below ha (hge b (List.mem_cons_self ..))
/-- Push one fresh variable pair `(n₁, n₂)` of type `t` onto `P`. -/
@[expose] def EnvPred.pushVar (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂' J₂ =>
    ∃ (ρ₁ ρ₂ : VEnv) (v : Val t),
      P ρ₁ J₁ ρ₂ J₂ ∧ ρ₁' = ρ₁.set n₁ t v ∧ ρ₂' = ρ₂.set n₂ t v
/-- Push fresh variable tuples `mkFreshVars ts n₁` and `mkFreshVars ts n₂` onto `P`. -/
@[expose] def EnvPred.pushVars (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂' J₂ =>
    ∃ (ρ₁ ρ₂ : VEnv) (xs : Tup Val ts), P ρ₁ J₁ ρ₂ J₂ ∧
      ρ₁' = ρ₁.bind (mkFreshVars ts n₁) ts xs ∧
      ρ₂' = ρ₂.bind (mkFreshVars ts n₂) ts xs
/-- Push one fresh join-label pair `(n₁, n₂)` with identical continuation `K : Cont ts`. -/
@[expose] def EnvPred.pushLbl (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁ J₁' ρ₂ J₂' =>
    ∃ (J₁ J₂ : JEnv) (K : Cont ts),
      P ρ₁ J₁ ρ₂ J₂ ∧ J₁' = J₁.set n₁ ts K ∧ J₂' = J₂.set n₂ ts K
theorem ArgSim.pushVar_old {P : EnvPred} {n₁ n₂ : Nat} {t : Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) a₁ a₂ := by
  refine ⟨argIdsBelow_mono (Nat.le_succ _) h.1, argIdsBelow_mono (Nat.le_succ _) h.2.1,
    h.2.2.1, ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, v, hp, rfl, rfl⟩ τ
  rw [larg_eval_set_below h.2.1 (Nat.le_refl _), larg_eval_set_below h.1 (Nat.le_refl _)]
  exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ
theorem ArgSim.pushVar_new (P : EnvPred) (n₁ n₂ : Nat) (t : Ty) :
    ArgSim (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) (.var n₁ t) (.var n₂ t) := by
  refine ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, ?_, ?_⟩
  · cases t <;> rfl
  · rintro _ _ _ _ ⟨ρ₁, ρ₂, v, _, rfl, rfl⟩ τ
    rw [larg_eval_vArg_set, larg_eval_vArg_set]
theorem LblSim.pushVar_old {P : EnvPred} {n₁ n₂ : Nat} {t : Ty} {ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) ts l₁ l₂ := by
  refine ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩
  exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp
theorem ArgSim.pushVars_old {P : EnvPred} {n₁ n₂ : Nat} {ts : List Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) :
    ArgSim (P.pushVars n₁ n₂ ts) (n₁ + ts.length) (n₂ + ts.length) a₁ a₂ := by
  refine ⟨argIdsBelow_mono (Nat.le_add_right _ _) h.1,
    argIdsBelow_mono (Nat.le_add_right _ _) h.2.1, h.2.2.1, ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, xs, hp, rfl, rfl⟩ τ
  rw [larg_eval_bind_below h.2.1 xs (fun b hb => (mkFreshVars_id_bounds ts n₂ b hb).1),
      larg_eval_bind_below h.1 xs (fun b hb => (mkFreshVars_id_bounds ts n₁ b hb).1)]
  exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ
theorem LblSim.pushVars_old {P : EnvPred} {n₁ n₂ : Nat} {us ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) :
    LblSim (P.pushVars n₁ n₂ us) (n₁ + us.length) (n₂ + us.length) ts l₁ l₂ := by
  refine ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le h.2.1 (Nat.le_add_right _ _), ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩
  exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp
theorem ArgSim.pushVars_new (P : EnvPred) : ∀ (ts : List Ty) (n₁ n₂ : Nat),
      ArgsSim (P.pushVars n₁ n₂ ts) (n₁ + ts.length) (n₂ + ts.length)
        ((mkFreshVars ts n₁).map vArg) ((mkFreshVars ts n₂).map vArg)
  | [], _, _ => trivial
  | t :: ts, n₁, n₂ => by
    simp only [mkFreshVars, List.map_cons, List.length_cons, ArgsSim]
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
theorem ArgSim.pushLbl_old {P : EnvPred} {n₁ n₂ : Nat} {ts : List Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushLbl n₁ n₂ ts) (n₁ + 1) (n₂ + 1) a₁ a₂ := by
  refine ⟨argIdsBelow_mono (Nat.le_succ _) h.1, argIdsBelow_mono (Nat.le_succ _) h.2.1,
    h.2.2.1, ?_⟩
  rintro ρ₁ _ ρ₂ _ ⟨J₁, J₂, _, hp, _, _⟩
  exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp
theorem LblSim.pushLbl_old {P : EnvPred} {n₁ n₂ : Nat} {us ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim (P.pushLbl n₁ n₂ us) (n₁ + 1) (n₂ + 1) ts l₁ l₂ := by
  refine ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, ?_⟩
  rintro ρ₁ _ ρ₂ _ ⟨J₁, J₂, K, hp, rfl, rfl⟩ k₁ hget
  rw [jenv_get_set_ne J₁ (Nat.ne_of_lt h.1)] at hget
  rw [jenv_get_set_ne J₂ (Nat.ne_of_lt h.2.1)]; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget
theorem LblSim.pushLbl_new (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) :
    LblSim (P.pushLbl n₁ n₂ ts) (n₁ + 1) (n₂ + 1) ts n₁ n₂ := by
  refine ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, ?_⟩
  rintro _ _ _ _ ⟨J₁, J₂, K, _, rfl, rfl⟩ k₁ hget
  rw [jenv_get_set_self] at hget
  injection hget with hk
  rw [← hk]; exact ⟨K, jenv_get_set_self J₂ n₂ ts K, fun _ _ h => h⟩
/-- Relational `LM LExpr` simulation against `LExpr.wp`. -/
@[expose] def LMSim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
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
@[expose] def CPS0Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (W₁ W₂ : LM LExpr → LM LExpr) : Prop :=
  ∀ {k₁ k₂ : LM LExpr},
    (∀ (P' : EnvPred) (m₁ m₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      LMSim noPanic P' m₁ m₂ k₁ k₂) → LMSim noPanic P n₁ n₂ (W₁ k₁) (W₂ k₂)
/-- 1-result CPS builder simulation (`(LArg → LM LExpr) → LM LExpr`). -/
@[expose] def CPS1Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat)
    (B₁ B₂ : (LArg → LM LExpr) → LM LExpr) : Prop :=
  ∀ {k₁ k₂ : LArg → LM LExpr},
    (∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ →
      LMSim noPanic P' m₁ m₂ (k₁ r₁) (k₂ r₂)) → LMSim noPanic P n₁ n₂ (B₁ k₁) (B₂ k₂)
theorem CPS0Sim.id {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    CPS0Sim noPanic P n₁ n₂ (fun k => k) (fun k => k) :=
  fun hk => hk P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
theorem CPS0Sim.comp {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {W₁ W₂ U₁ U₂ : LM LExpr → LM LExpr} (hW : CPS0Sim noPanic P n₁ n₂ W₁ W₂)
    (hU : ∀ (P' : EnvPred) (m₁ m₂ : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      CPS0Sim noPanic P' m₁ m₂ U₁ U₂) :
    CPS0Sim noPanic P n₁ n₂ (fun k => W₁ (U₁ k)) (fun k => W₂ (U₂ k)) := by
  intro k₁ k₂ hk
  refine hW fun P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁ => ?_
  refine hU P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁ fun P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ => ?_
  exact hk P₂ q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h))
theorem CPS1Sim.pure {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {r₁ r₂ : LArg}
    (hr : ArgSim P n₁ n₂ r₁ r₂) : CPS1Sim noPanic P n₁ n₂ (fun k => k r₁) (fun k => k r₂) :=
  fun hk => hk P n₁ n₂ r₁ r₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h) hr
theorem LMSim.lfail {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (msg : String) (act₂ : LM LExpr) : LMSim noPanic P n₁ n₂ (LeanLCNF.lfail msg) act₂ := by
  intro _ _ h; cases h
theorem CPS1Sim.lfail {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (msg : String) (B₂ : (LArg → LM LExpr) → LM LExpr) :
    CPS1Sim noPanic P n₁ n₂ (fun _ => LeanLCNF.lfail msg) B₂ :=
  fun _ => LMSim.lfail msg _
theorem LMSim.hlt {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    LMSim noPanic P n₁ n₂ (pure .hlt) (pure .hlt) := by
  intro n₁' e₁ h
  simp only [Pure.pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨Nat.le_refl _, .hlt, n₂, rfl, Nat.le_refl _, fun _ _ _ _ _ _ _ _ _ _ _ hwp => hwp⟩
theorem lm_pure_run {α : Type} (x : α) (n : Nat) : (pure x : LM α).run n = .ok (x, n) := rfl
theorem lm_bind_run {α β : Type} (m : LM α) (f : α → LM β) (n : Nat) {r : β × Nat} :
    ((m >>= f).run n = .ok r) ↔
      ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  cases hm : m n with
  | error _ => simp
  | ok p =>
    rcases p with ⟨a, n₁⟩; constructor
    · intro hf; exact ⟨a, n₁, rfl, hf⟩
    · rintro ⟨a', n₁', heq, hf⟩
      injection heq with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact hf
theorem LMSim.ret {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rs : List Ty} {as₁ as₂ : List LArg} (has : ArgsSim P n₁ n₂ as₁ as₂) :
    LMSim noPanic P n₁ n₂ (pure (.ret rs as₁)) (pure (.ret rs as₂)) := by
  intro n₁' e₁ h; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨Nat.le_refl _, .ret rs as₂, n₂, rfl, Nat.le_refl _, ?_⟩
  intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp
  rcases hwp with ⟨rfl, xs, hev, hQ⟩
  exact ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hp rs has]; exact hev, hQ⟩
theorem LMSim.exit {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {f : Sym} {ts : List Ty} {as₁ as₂ : List LArg} (has : ArgsSim P n₁ n₂ as₁ as₂) :
    LMSim noPanic P n₁ n₂ (pure (.exit f ts as₁)) (pure (.exit f ts as₂)) := by
  intro n₁' e₁ h; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨Nat.le_refl _, .exit f ts as₂, n₂, rfl, Nat.le_refl _, ?_⟩
  intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp
  rcases hwp with ⟨xs, hev, hX⟩
  exact ⟨xs, by rw [evalArgs_eq_of_argsSim hp ts has]; exact hev, hX⟩
theorem LMSim.jump {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {l₁ l₂ : Nat} {ts : List Ty} {as₁ as₂ : List LArg} (hl : LblSim P n₁ n₂ ts l₁ l₂)
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    LMSim noPanic P n₁ n₂ (pure (.jump l₁ ts as₁)) (pure (.jump l₂ ts as₂)) := by
  intro n₁' e₁ h; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨Nat.le_refl _, .jump l₂ ts as₂, n₂, rfl, Nat.le_refl _, ?_⟩
  intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp
  rcases hwp with ⟨k₁, xs, hget, hev, hk⟩
  obtain ⟨k₂, hget₂, hk₂⟩ := hl.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget
  exact ⟨k₂, xs, hget₂, by rw [evalArgs_eq_of_argsSim hp ts has]; exact hev, hk₂ xs m hk⟩
theorem LMSim.bind_jnz {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {tAct₁ tAct₂ fAct₁ fAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : LMSim noPanic P n₁ n₂ tAct₁ tAct₂)
    (hf : ∀ m₁ m₂, n₁ ≤ m₁ → n₂ ≤ m₂ → LMSim noPanic P m₁ m₂ fAct₁ fAct₂) :
    LMSim noPanic P n₁ n₂
      (do let t ← tAct₁; let f ← fAct₁; pure (.jnz c₁ t f))
      (do let t ← tAct₂; let f ← fAct₂; pure (.jnz c₂ t f)) := by
  intro n₁' e₁ h; rw [lm_bind_run] at h
  rcases h with ⟨t₁, m₁, ht₁, hrest⟩
  rw [lm_bind_run] at hrest
  rcases hrest with ⟨f₁, q₁, hf₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure
  rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hm₁, t₂, m₂, ht₂, hm₂, htwp⟩ := ht ht₁
  obtain ⟨hq₁, f₂, q₂, hf₂, hq₂, hfwp⟩ := hf m₁ m₂ hm₁ hm₂ hf₁
  refine ⟨Nat.le_trans hm₁ hq₁, .jnz c₂ t₂ f₂, q₂, ?_, Nat.le_trans hm₂ hq₂, ?_⟩
  · rw [lm_bind_run]
    refine ⟨t₂, m₂, ht₂, ?_⟩
    rw [lm_bind_run]; exact ⟨f₂, q₂, hf₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨b, hev, htb, hfb⟩
    exact ⟨b, by
    rw [hc.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev,
      fun hb => htwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (htb hb),
      fun hb => hfwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hfb hb)⟩
theorem LMSim.bind_jnz_swap {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {fAct₁ fAct₂ tAct₁ tAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (hf : LMSim noPanic P n₁ n₂ fAct₁ fAct₂)
    (ht : ∀ m₁ m₂, n₁ ≤ m₁ → n₂ ≤ m₂ → LMSim noPanic P m₁ m₂ tAct₁ tAct₂) :
    LMSim noPanic P n₁ n₂
      (do let f ← fAct₁; let t ← tAct₁; pure (.jnz c₁ t f))
      (do let f ← fAct₂; let t ← tAct₂; pure (.jnz c₂ t f)) := by
  intro n₁' e₁ h; rw [lm_bind_run] at h; rcases h with ⟨f₁, m₁, hf₁, hrest⟩
  rw [lm_bind_run] at hrest; rcases hrest with ⟨t₁, q₁, ht₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hm₁, f₂, m₂, hf₂, hm₂, hfwp⟩ := hf hf₁
  obtain ⟨hq₁, t₂, q₂, ht₂, hq₂, htwp⟩ := ht m₁ m₂ hm₁ hm₂ ht₁
  refine ⟨Nat.le_trans hm₁ hq₁, .jnz c₂ t₂ f₂, q₂, ?_, Nat.le_trans hm₂ hq₂, ?_⟩
  · rw [lm_bind_run]; refine ⟨f₂, m₂, hf₂, ?_⟩; rw [lm_bind_run]; exact ⟨t₂, q₂, ht₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨b, hev, htb, hfb⟩
    exact ⟨b, by rw [hc.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev,
      fun hb => htwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (htb hb),
      fun hb => hfwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hfb hb)⟩
/-! ### Core `Lower.lean` Builder Combinator Simulations -/
theorem freshVar_run (t : Ty) (n : Nat) :
    (freshVar t).run n = .ok ({ id := n, name := "", ty := t }, n + 1) := rfl
theorem fresh_run (n : Nat) : fresh.run n = .ok (n, n + 1) := rfl
theorem op1_concrete_sim {noPanic : Bool} {P : EnvPred} {u₁ u₂ : Nat}
    (t : Ty) {sig : List Ty} (code : OpCode sig [t]) {as₁ as₂ : List LArg}
    (has : ArgsSim P u₁ u₂ as₁ as₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : LMSim noPanic (P.pushVar u₁ u₂ t) (u₁ + 1) (u₂ + 1)
      (k₁ (.var u₁ t)) (k₂ (.var u₂ t))) :
    LMSim noPanic P u₁ u₂ (LeanLCNF.op1 t code as₁ k₁) (LeanLCNF.op1 t code as₂ k₂) := by
  intro n₁' e₁ h; dsimp only [LeanLCNF.op1] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨v₁, m₁, hv₁, hrest⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hrest; rcases hrest with ⟨body₁, q₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hm₁, body₂, q₂, hbody₂, hm₂, hwpk⟩ := hk hbody₁
  refine ⟨Nat.le_trans (Nat.le_succ _) hm₁,
    .let_ { rs := [t], sig, code, args := as₂ } [{ id := u₂, name := "", ty := t }] body₂,
    q₂, ?_, Nat.le_trans (Nat.le_succ _) hm₂, ?_⟩
  · rw [lm_bind_run]; refine ⟨{ id := u₂, name := "", ty := t }, u₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; exact ⟨body₂, q₂, hbody₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, hev, hop⟩
    refine ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hp sig has]; exact hev, ?_⟩
    refine OpCode.wp_mono code xs (fun ⟨val, ()⟩ hr => ?_) hop
    exact hwpk Γ Q X (ρ₁.set u₁ t val) J₁ (ρ₂.set u₂ t val) J₂ m hnp
      ⟨ρ₁, ρ₂, val, hp, rfl, rfl⟩ hr
theorem op1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {sig : List Ty} (code : OpCode sig [t]) {as₁ as₂ : List LArg}
    (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (LeanLCNF.op1 t code as₁) (LeanLCNF.op1 t code as₂) :=
  fun hk => op1_concrete_sim t code has <|
    hk (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) (.var n₁ t) (.var n₂ t)
      (Nat.le_succ _) (Nat.le_succ _) (fun h => h.pushVar_old) (fun h => h.pushVar_old)
      (ArgSim.pushVar_new P n₁ n₂ t)
theorem op2_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t u : Ty) {sig : List Ty} (code : OpCode sig [t, u]) {as₁ as₂ : List LArg}
    (has : ArgsSim P n₁ n₂ as₁ as₂) {k₁ k₂ : LArg → LArg → LM LExpr}
    (hk : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (r₁ r₂ s₁ s₂ : LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      ArgSim P' m₁ m₂ r₁ r₂ → ArgSim P' m₁ m₂ s₁ s₂ →
      LMSim noPanic P' m₁ m₂ (k₁ r₁ s₁) (k₂ r₂ s₂)) : LMSim noPanic P n₁ n₂
      (LeanLCNF.op2 t u code as₁ k₁) (LeanLCNF.op2 t u code as₂ k₂) := by
  intro n₁' e₁ h; dsimp only [LeanLCNF.op2] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨v₁, m₁, hv₁, h1⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨w₁, m₁', hw₁, h2⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hw₁; rcases hw₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h2; rcases h2 with ⟨body₁, q₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  let P' := (P.pushVar n₁ n₂ t).pushVar (n₁ + 1) (n₂ + 1) u
  obtain ⟨hm₁, body₂, q₂, hbody₂, hm₂, hwpk⟩ :=
    hk P' (n₁ + 2) (n₂ + 2) (.var n₁ t) (.var n₂ t)
      (.var (n₁ + 1) u) (.var (n₂ + 1) u) (by omega) (by omega)
      (fun h => h.pushVar_old.pushVar_old) (fun h => h.pushVar_old.pushVar_old)
      ((ArgSim.pushVar_new P n₁ n₂ t).pushVar_old)
      (ArgSim.pushVar_new (P.pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1) u) hbody₁
  refine ⟨by omega,
    .let_ { rs := [t, u], sig, code, args := as₂ }
      [{ id := n₂, name := "", ty := t }, { id := n₂ + 1, name := "", ty := u }] body₂,
    q₂, ?_, by omega, ?_⟩
  · rw [lm_bind_run]; refine ⟨_, n₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨_, n₂ + 2, rfl, ?_⟩
    rw [lm_bind_run]; exact ⟨body₂, q₂, hbody₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨_, xs, hev, hop⟩
    refine ⟨rfl, xs, by
    rw [evalArgs_eq_of_argsSim hp sig has]; exact hev, ?_⟩
    refine OpCode.wp_mono code xs (fun ⟨v, w, ()⟩ hr => ?_) hop
    exact hwpk Γ Q X ((ρ₁.set n₁ t v).set (n₁ + 1) u w) J₁
      ((ρ₂.set n₂ t v).set (n₂ + 1) u w) J₂ m hnp
      ⟨ρ₁.set n₁ t v, ρ₂.set n₂ t v, w, ⟨ρ₁, ρ₂, v, hp, rfl, rfl⟩, rfl, rfl⟩ hr
theorem add64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (add64 a₁ b₁) (add64 a₂ b₂) :=
  op1_sim i64 (.add i64) (ArgsSim.two ha hb)
theorem sub64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (sub64 a₁ b₁) (sub64 a₂ b₂) :=
  op1_sim i64 (.sub i64) (ArgsSim.two ha hb)
theorem and64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (and64 a₁ b₁) (and64 a₂ b₂) :=
  op1_sim i64 (.and i64) (ArgsSim.two ha hb)
theorem or64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (or64 a₁ b₁) (or64 a₂ b₂) :=
  op1_sim i64 (.or i64) (ArgsSim.two ha hb)
theorem shl64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (shl64 a₁ b₁) (shl64 a₂ b₂) :=
  op1_sim i64 (.shl i64) (ArgsSim.two ha hb)
theorem lshr64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (lshr64 a₁ b₁) (lshr64 a₂ b₂) :=
  op1_sim i64 (.lshr i64) (ArgsSim.two ha hb)
theorem cmpOp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (cmpOp o w a₁ b₁) (cmpOp o w a₂ b₂) :=
  op1_sim .bool (.cmp o (.bits w)) (ArgsSim.two ha hb)
theorem addrOf_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg} (off : Nat)
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (addrOf x₁ off) (addrOf x₂ off) := by
  unfold addrOf
  by_cases h : (off == 0) = true
  · simp only [h, ↓reduceIte]; exact CPS1Sim.pure hx
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact add64_sim hx (ArgSim.imm P n₁ n₂ _ _)
theorem loadAt_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {x₁ x₂ : LArg} (off : Nat) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (loadAt t x₁ off) (loadAt t x₂ off) := by
  intro k₁ k₂ hk; dsimp only [loadAt]
  refine addrOf_sim off hx fun P₁ m₁ m₂ a₁ a₂ hm₁ hm₂ hA hL ha q₁' e₁ h => ?_
  rw [lm_bind_run] at h; rcases h with ⟨v₁, s₁, hv₁, h1⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨body₁, q₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hs₁, body₂, q₂, hbody₂, hs₂, hwpk⟩ :=
    hk (P₁.pushVar m₁ m₂ t) (m₁ + 1) (m₂ + 1) (.var m₁ t) (.var m₂ t)
      (Nat.le_trans hm₁ (Nat.le_succ _)) (Nat.le_trans hm₂ (Nat.le_succ _))
      (fun h => (hA h).pushVar_old) (fun h => (hL h).pushVar_old)
      (ArgSim.pushVar_new P₁ m₁ m₂ t) hbody₁
  refine ⟨Nat.le_trans (Nat.le_succ _) hs₁,
    .load t a₂ { id := m₂, name := "", ty := t } body₂, q₂, ?_,
    Nat.le_trans (Nat.le_succ _) hs₂, ?_⟩
  · rw [lm_bind_run]; refine ⟨_, m₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; exact ⟨body₂, q₂, hbody₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨_, p, hev, val, hload, hwpb⟩
    refine ⟨rfl, p, by
    rw [ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp i64]; exact hev, val, hload, ?_⟩
    exact hwpk Γ Q X (ρ₁.set m₁ t val) J₁ (ρ₂.set m₂ t val) J₂ m hnp
      ⟨ρ₁, ρ₂, val, hp, rfl, rfl⟩ hwpb
theorem storeAt_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {v₁ v₂ x₁ x₂ : LArg} (off : Nat)
    (hv : ArgSim P n₁ n₂ v₁ v₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS0Sim noPanic P n₁ n₂ (storeAt t v₁ x₁ off) (storeAt t v₂ x₂ off) := by
  intro k₁ k₂ hk; dsimp only [storeAt]
  refine addrOf_sim off hx fun P₁ m₁ m₂ a₁ a₂ hm₁ hm₂ hA hL ha q₁' e₁ h => ?_
  have hv₁ := hA hv
  rw [lm_bind_run] at h; rcases h with ⟨body₁, q₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hs₁, body₂, q₂, hbody₂, hs₂, hwpk⟩ :=
    hk P₁ m₁ m₂ hm₁ hm₂ hA hL hbody₁
  refine ⟨hs₁, .store t v₂ a₂ body₂, q₂, ?_, hs₂, ?_⟩
  · rw [lm_bind_run]; exact ⟨body₂, q₂, hbody₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨xval, p, hevv, heva, hok, hwpb⟩
    refine ⟨xval, p, by
    rw [hv₁.2.2.2 ρ₁ J₁ ρ₂ J₂ hp t]; exact hevv,
      by rw [ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp i64]; exact heva, hok, ?_⟩
    exact hwpk Γ Q X ρ₁ J₁ ρ₂ J₂ (storeMem m t p xval) hnp hp hwpb
theorem callN_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (f : Sym) (as bs : List Ty) {args₁ args₂ : List LArg} (hargs : ArgsSim P n₁ n₂ args₁ args₂)
    {k₁ k₂ : List LArg → LM LExpr} (hk : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (rs₁ rs₂ : List LArg),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) →
      (∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂) →
      rs₁.length = bs.length → rs₂.length = bs.length →
      ArgsSim P' m₁ m₂ rs₁ rs₂ →
      LMSim noPanic P' m₁ m₂ (k₁ rs₁) (k₂ rs₂)) :
    LMSim noPanic P n₁ n₂ (callN f as bs args₁ k₁) (callN f as bs args₂ k₂) := by
  intro n₁' e₁ h; dsimp only [callN] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨vs₁, m₁, hvs₁, h1⟩
  rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hvs₁; rcases hvs₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨body₁, q₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  have hlen₁ : ((mkFreshVars bs n₁).map vArg).length = bs.length := by
    rw [List.length_map, mkFreshVars_length]
  have hlen₂ : ((mkFreshVars bs n₂).map vArg).length = bs.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hs₁, body₂, q₂, hbody₂, hs₂, hwpk⟩ :=
    hk (P.pushVars n₁ n₂ bs) (n₁ + bs.length) (n₂ + bs.length)
      ((mkFreshVars bs n₁).map vArg) ((mkFreshVars bs n₂).map vArg)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (fun h => h.pushVars_old) (fun h => h.pushVars_old) hlen₁ hlen₂
      (ArgSim.pushVars_new P bs n₁ n₂) hbody₁
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) hs₁,
    .call f as bs args₂ (mkFreshVars bs n₂) body₂, q₂, ?_,
    Nat.le_trans (Nat.le_add_right _ _) hs₂, ?_⟩
  · rw [lm_bind_run]; refine ⟨mkFreshVars bs n₂, n₂ + bs.length, mapM_freshVar_run bs n₂, ?_⟩
    rw [lm_bind_run]; exact ⟨body₂, q₂, hbody₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨_, xs, hev, Ppost, Epost, hΓ, hP, hE⟩
    refine ⟨mkFreshVars_map_ty bs n₂, xs,
      by rw [evalArgs_eq_of_argsSim hp as hargs]; exact hev,
      Ppost, Epost, hΓ, fun r m' hr => ?_, hE⟩
    exact hwpk Γ Q X (ρ₁.bind (mkFreshVars bs n₁) bs r) J₁
      (ρ₂.bind (mkFreshVars bs n₂) bs r) J₂ m' hnp ⟨ρ₁, ρ₂, r, hp, rfl, rfl⟩ (hP r m' hr)
private theorem list_len_one {α : Type} : ∀ {xs : List α}, xs.length = 1 → ∃ x, xs = [x]
  | [x], _ => ⟨x, rfl⟩
theorem call1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (f : Sym) (as : List Ty) (b : Ty) {args₁ args₂ : List LArg}
    (hargs : ArgsSim P n₁ n₂ args₁ args₂) :
    CPS1Sim noPanic P n₁ n₂ (call1 f as b args₁) (call1 f as b args₂) := by
  intro k₁ k₂ hk; dsimp only [call1]
  refine callN_sim f as [b] hargs fun P' m₁ m₂ rs₁ rs₂ hm₁ hm₂ hA hL hl₁ hl₂ hrs => ?_
  obtain ⟨r₁, rfl⟩ := list_len_one hl₁; obtain ⟨r₂, rfl⟩ := list_len_one hl₂
  exact hk P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hrs.1
theorem call0_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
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
theorem group1_wp_sim {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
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
theorem withJoin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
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
  intro n₁' e₁ h; dsimp only [withJoin] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨lbl₁, s₁, hlbl₁, h1⟩
  rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl₁; rcases hlbl₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨ps₁, m₁, hps₁, h2⟩
  rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hps₁; rcases hps₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h2; rcases h2 with ⟨blk₁, q₁, hblk₁, h3⟩
  rw [lm_bind_run] at h3; rcases h3 with ⟨body₁, r₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  let Pl := P.pushLbl n₁ n₂ ts
  let Pb := Pl.pushVars (n₁ + 1) (n₂ + 1) ts
  have hlen₁ : ((mkFreshVars ts (n₁ + 1)).map vArg).length = ts.length := by
    rw [List.length_map, mkFreshVars_length]
  have hlen₂ : ((mkFreshVars ts (n₂ + 1)).map vArg).length = ts.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hq₁, blk₂, q₂, hblk₂, hq₂, hwpBlk⟩ :=
    hrest Pb (n₁ + 1 + ts.length) (n₂ + 1 + ts.length)
      ((mkFreshVars ts (n₁ + 1)).map vArg) ((mkFreshVars ts (n₂ + 1)).map vArg)
      (by omega) (by omega)
      (fun h => h.pushLbl_old.pushVars_old) (fun h => h.pushLbl_old.pushVars_old)
      hlen₁ hlen₂ (ArgSim.pushVars_new Pl ts (n₁ + 1) (n₂ + 1)) hblk₁
  have hle₁ : n₁ + 1 ≤ q₁ := by omega
  have hle₂ : n₂ + 1 ≤ q₂ := by omega
  obtain ⟨hr₁, body₂, r₂, hbody₂, hr₂, hwpBody⟩ :=
    hpre Pl q₁ q₂ n₁ n₂ (by omega) (by omega)
      (fun h => h.pushLbl_old.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
      (fun h => h.pushLbl_old.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
      ((LblSim.pushLbl_new P n₁ n₂ ts).mono hle₁ hle₂ fun _ _ _ _ hp => hp) hbody₁
  refine ⟨by omega, .group [(n₂, mkFreshVars ts (n₂ + 1), blk₂)] body₂, r₂, ?_, by omega, ?_⟩
  · rw [lm_bind_run]; refine ⟨n₂, n₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨mkFreshVars ts (n₂ + 1), n₂ + 1 + ts.length,
      mapM_freshVar_run ts (n₂ + 1), ?_⟩
    rw [lm_bind_run]; refine ⟨blk₂, q₂, hblk₂, ?_⟩
    rw [lm_bind_run]; exact ⟨body₂, r₂, hbody₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    exact group1_wp_sim (mkFreshVars_map_ty ts (n₁ + 1)) (mkFreshVars_map_ty ts (n₂ + 1))
      (fun xs m' K₂ hwb₁ =>
        hwpBlk Γ Q X (ρ₁.bind (mkFreshVars ts (n₁ + 1)) ts xs) (J₁.set n₁ ts K₂)
          (ρ₂.bind (mkFreshVars ts (n₂ + 1)) ts xs) (J₂.set n₂ ts K₂) m' hnp
          ⟨ρ₁, ρ₂, xs, ⟨J₁, J₂, K₂, hp, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
      (fun K₂ hwb₁ =>
        hwpBody Γ Q X ρ₁ (J₁.set n₁ ts K₂) ρ₂ (J₂.set n₂ ts K₂) m hnp
          ⟨J₁, J₂, K₂, hp, rfl, rfl⟩ hwb₁)
      hwp
theorem withJoin1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (t : Ty)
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
theorem LMSim.bind_jnz_left {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {tAct₁ tAct₂ : LM LExpr} {f₁ f₂ : LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : LMSim noPanic P n₁ n₂ tAct₁ tAct₂)
    (hf : ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
      (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
      LExpr.wp Γ Q X f₁ ρ₁ J₁ m → LExpr.wp Γ Q X f₂ ρ₂ J₂ m) : LMSim noPanic P n₁ n₂
      (do let t ← tAct₁; pure (.jnz c₁ t f₁))
      (do let t ← tAct₂; pure (.jnz c₂ t f₂)) := by
  intro n₁' e₁ h; rw [lm_bind_run] at h; rcases h with ⟨t₁, m₁, ht₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hm₁, t₂, m₂, ht₂, hm₂, htwp⟩ := ht ht₁
  refine ⟨hm₁, .jnz c₂ t₂ f₂, m₂, ?_, hm₂, ?_⟩
  · rw [lm_bind_run]; exact ⟨t₂, m₂, ht₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨b, hev, htb, hfb⟩
    exact ⟨b, by
    rw [hc.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev,
      fun hb => htwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (htb hb),
      fun hb => hf Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hfb hb)⟩
theorem LMSim.bind_jnz_right {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LArg} {t₁ t₂ : LExpr} {fAct₁ fAct₂ : LM LExpr} (hc : ArgSim P n₁ n₂ c₁ c₂)
    (ht : ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
      (noPanic = true → NoPanic X) → P ρ₁ J₁ ρ₂ J₂ →
      LExpr.wp Γ Q X t₁ ρ₁ J₁ m → LExpr.wp Γ Q X t₂ ρ₂ J₂ m)
    (hf : LMSim noPanic P n₁ n₂ fAct₁ fAct₂) : LMSim noPanic P n₁ n₂
      (do let f ← fAct₁; pure (.jnz c₁ t₁ f))
      (do let f ← fAct₂; pure (.jnz c₂ t₂ f)) := by
  intro n₁' e₁ h; rw [lm_bind_run] at h; rcases h with ⟨f₁, m₁, hf₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hm₁, f₂, m₂, hf₂, hm₂, hfwp⟩ := hf hf₁
  refine ⟨hm₁, .jnz c₂ t₂ f₂, m₂, ?_, hm₂, ?_⟩
  · rw [lm_bind_run]; exact ⟨f₂, m₂, hf₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    rcases hwp with ⟨b, hev, htb, hfb⟩
    exact ⟨b, by
    rw [hc.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev,
      fun hb => ht Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (htb hb),
      fun hb => hfwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hfb hb)⟩
theorem jump_wp_sim {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat} {ts : List Ty} {as₁ as₂ : List LArg}
    (hl : LblSim P n₁ n₂ ts l₁ l₂) (has : ArgsSim P n₁ n₂ as₁ as₂)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ρ₁ ρ₂ : VEnv} {J₁ J₂ : JEnv} {m : Mem 64} (hp : P ρ₁ J₁ ρ₂ J₂)
    (hwp : LExpr.wp Γ Q X (.jump l₁ ts as₁) ρ₁ J₁ m) :
    LExpr.wp Γ Q X (.jump l₂ ts as₂) ρ₂ J₂ m := by
  rcases hwp with ⟨k₁, xs, hget, hev, hk⟩
  obtain ⟨k₂, hget₂, hk₂⟩ := hl.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget
  exact ⟨k₂, xs, hget₂, by rw [evalArgs_eq_of_argsSim hp ts has]; exact hev, hk₂ xs m hk⟩
theorem isScalarObj_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (isScalarObj x₁) (isScalarObj x₂) := by
  intro k₁ k₂ hk; dsimp only [isScalarObj]
  refine and64_sim hx (ArgSim.imm ..) fun P₁ m₁ m₂ b₁ b₂ hm₁ hm₂ hA hL hb => ?_
  refine cmpOp_sim .ne 64 hb (ArgSim.imm ..) fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr => ?_
  exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA h)) (fun h => hL₂ (hL h)) hr
theorem convW_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (m n : Nat) {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (convW m n x₁) (convW m n x₂) := by
  unfold convW
  by_cases h1 : (m == n) = true
  · simp only [h1, ↓reduceIte]; exact CPS1Sim.pure hx
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : m < n
    · simp only [h2, ↓reduceIte]; exact op1_sim (.bits n) (.zext m n) (ArgsSim.one hx)
    · simp only [h2, ↓reduceIte]; exact op1_sim (.bits n) (.trunc m n) (ArgsSim.one hx)
theorem argsSim_append {P : EnvPred} {n₁ n₂ : Nat} : ∀ {xs₁ xs₂ ys₁ ys₂ : List LArg},
      ArgsSim P n₁ n₂ xs₁ xs₂ → ArgsSim P n₁ n₂ ys₁ ys₂ →
      ArgsSim P n₁ n₂ (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | _ :: _, _ :: _, _, _, ⟨hx, hxs⟩, hy => ⟨hx, argsSim_append hxs hy⟩
  | [], _ :: _, _, _, hx, _ => False.elim hx
  | _ :: _, [], _, _, hx, _ => False.elim hx
theorem argsSim_length {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {xs₁ xs₂ : List LArg}, ArgsSim P n₁ n₂ xs₁ xs₂ → xs₁.length = xs₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (argsSim_length h)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
private theorem rtCall1_go_sim {noPanic : Bool} {fn : Sym} {resW : Nat} :
    ∀ {as₁ as₂ : List LArg} {P : EnvPred} {n₁ n₂ : Nat}
      {rt₁ rt₂ : LArg} {acc₁ acc₂ : List LArg},
      ArgSim P n₁ n₂ rt₁ rt₂ →
      ArgsSim P n₁ n₂ as₁ as₂ →
      ArgsSim P n₁ n₂ acc₁ acc₂ →
      CPS1Sim noPanic P n₁ n₂
        (fun k => rtCall1.go rt₁ fn resW k as₁ acc₁)
        (fun k => rtCall1.go rt₂ fn resW k as₂ acc₂)
  | [], [], _, _, _, _, _, _, _, hrt, _, hacc => by
    intro hk
    dsimp only [rtCall1.go]; rw [argsSim_length hacc]
    apply call1_sim fn _ i64 (ArgsSim.cons hrt hacc); intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hr
    apply convW_sim 64 resW hr; intro P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs
    exact hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA h)) (fun h => hL₂ (hL h)) hs
  | a₁ :: rest₁, a₂ :: rest₂, P, n₁, n₂, _, _, _, _, hrt, ⟨ha, hrest⟩, hacc => by
    intro hk
    dsimp only [rtCall1.go]; rw [ha.2.2.1]; apply convW_sim (argBitsWidth a₂) 64 ha
    intro P₁ m₁ m₂ x₁ x₂ hm₁ hm₂ hA hL hx
    apply rtCall1_go_sim (hA hrt) (ArgsSim.lift hA hrest)
      (argsSim_append (ArgsSim.lift hA hacc) (ArgsSim.one hx))
    intro P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs
    exact hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA h)) (fun h => hL₂ (hL h)) hs
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, _, _, _, _, h, _ => False.elim h
theorem rtCall1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (fn : Sym) {as₁ as₂ : List LArg} (resW : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (rtCall1 rt₁ fn as₁ resW) (rtCall1 rt₂ fn as₂ resW) := by
  intro k₁ k₂ hk; dsimp only [rtCall1]; exact rtCall1_go_sim hrt has (ArgsSim.nil ..) hk
theorem boolToU8_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {b₁ b₂ : LArg}
    (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂ (boolToU8 b₁) (boolToU8 b₂) :=
  op1_sim i8 (.ofBool 8) (ArgsSim.one hb)
theorem boxSmall_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (boxSmall x₁) (boxSmall x₂) := by
  intro k₁ k₂ hk; dsimp only [boxSmall]
  refine shl64_sim hx (ArgSim.imm ..) fun P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA hL hs => ?_
  refine or64_sim hs (ArgSim.imm ..) fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr => ?_
  exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA h)) (fun h => hL₂ (hL h)) hr
theorem incRef_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg} (n : Nat)
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS0Sim noPanic P n₁ n₂ (incRef x₁ n) (incRef x₂ n) := by
  intro k₁ k₂ hk; dsimp only [incRef]
  refine loadAt_sim i32 0 hx fun P₁ m₁ m₂ rc₁ rc₂ hm₁ hm₂ hA₁ hL₁ hrc => ?_
  refine cmpOp_sim .sgt 32 hrc (ArgSim.imm ..) fun P₂ q₁ q₂ pos₁ pos₂ hq₁ hq₂ hA₂ hL₂ hpos => ?_
  refine op1_sim i32 (.ofBool 32) (ArgsSim.one hpos) fun P₃ s₁ s₂ b₁ b₂ hs₁ hs₂ hA₃ hL₃ hb => ?_
  have hStep : ∀ {g₁ g₂ : LArg → LM LExpr},
      (∀ (P₄ : EnvPred) (u₁ u₂ : Nat) (d₁ d₂ : LArg),
        s₁ ≤ u₁ → s₂ ≤ u₂ →
        (∀ {a₁ a₂}, ArgSim P₃ s₁ s₂ a₁ a₂ → ArgSim P₄ u₁ u₂ a₁ a₂) →
        (∀ {ts l₁ l₂}, LblSim P₃ s₁ s₂ ts l₁ l₂ → LblSim P₄ u₁ u₂ ts l₁ l₂) →
        ArgSim P₄ u₁ u₂ d₁ d₂ →
        LMSim noPanic P₄ u₁ u₂ (g₁ d₁) (g₂ d₂)) →
      LMSim noPanic P₃ s₁ s₂
        ((if n == 1 then fun k' => k' b₁ else LeanLCNF.op1 i32 (.mul i32) [b₁, imm 32 n]) g₁)
        ((if n == 1 then fun k' => k' b₂ else LeanLCNF.op1 i32 (.mul i32) [b₂, imm 32 n]) g₂) := by
    intro g₁ g₂ hg
    cases hn : n == 1
    (case _ => exact op1_sim i32 (.mul i32) (ArgsSim.two hb (imm_sim ..)) hg)
    (case _ => exact CPS1Sim.pure hb hg)
  apply hStep; intro P₄ u₁ u₂ d₁ d₂ hu₁ hu₂ hA₄ hL₄ hd
  apply op1_sim i32 (.add i32) (ArgsSim.two (hA₄ (hA₃ (hA₂ hrc))) hd)
  intro P₅ v₁ v₂ rc₁' rc₂' hv₁ hv₂ hA₅ hL₅ hrc'
  apply storeAt_sim i32 0 hrc' (hA₅ (hA₄ (hA₃ (hA₂ (hA₁ hx))))); intro P₆ w₁ w₂ hw₁ hw₂ hA₆ hL₆
  exact hk P₆ w₁ w₂ (by omega) (by omega)
    (fun h => hA₆ (hA₅ (hA₄ (hA₃ (hA₂ (hA₁ h))))))
    (fun h => hL₆ (hL₅ (hL₄ (hL₃ (hL₂ (hL₁ h))))))
theorem decRefJ_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ l₁ l₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) (hl : LblSim P n₁ n₂ [] l₁ l₂) :
    LMSim noPanic P n₁ n₂
      (decRefJ rt₁ x₁ (.jump l₁ [] [])) (decRefJ rt₂ x₂ (.jump l₂ [] [])) := by
  dsimp only [decRefJ]; apply loadAt_sim i32 0 hx; intro P₁ m₁ m₂ rc₁ rc₂ hm₁ hm₂ hA₁ hL₁ hrc
  apply cmpOp_sim .eq 32 hrc (imm_sim ..); intro P₂ q₁ q₂ is1₁ is1₂ hq₁ hq₂ hA₂ hL₂ his1
  refine LMSim.bind_jnz his1 ?_ (fun s₁ s₂ hs₁ hs₂ => ?_)
  · apply call0_sim "lcnf_dec_ref_cold" [i64, i64]
      (ArgsSim.two (hA₂ (hA₁ hrt)) (hA₂ (hA₁ hx))); intro P₃ u₁ u₂ _ _ _ hL₃
    exact LMSim.jump (hL₃ (hL₂ (hL₁ hl))) (ArgsSim.nil ..)
  · have hrc' := (hA₂ hrc).mono hs₁ hs₂ fun _ _ _ _ hp => hp
    have hx' := (hA₂ (hA₁ hx)).mono hs₁ hs₂ fun _ _ _ _ hp => hp
    have hl' := (hL₂ (hL₁ hl)).mono hs₁ hs₂ fun _ _ _ _ hp => hp
    apply cmpOp_sim .sgt 32 hrc' (imm_sim ..); intro P₃ u₁ u₂ gt₁ gt₂ _ _ hA₃ hL₃ hgt
    apply op1_sim i32 (.ofBool 32) (ArgsSim.one hgt); intro P₄ v₁ v₂ b₁ b₂ _ _ hA₄ hL₄ hb
    apply op1_sim i32 (.sub i32) (ArgsSim.two (hA₄ (hA₃ hrc')) hb)
    intro P₅ w₁ w₂ rc₁' rc₂' _ _ hA₅ hL₅ hrc''
    apply storeAt_sim i32 0 hrc'' (hA₅ (hA₄ (hA₃ hx'))); intro P₆ z₁ z₂ _ _ _ hL₆
    exact LMSim.jump (hL₆ (hL₅ (hL₄ (hL₃ hl')))) (ArgsSim.nil ..)
theorem emitInc_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (ty : LcTy) (n : Nat) (chk : Bool) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS0Sim noPanic P n₁ n₂ (emitInc x₁ ty n chk) (emitInc x₂ ty n chk) := by
  intro k₁ k₂ hk; dsimp only [emitInc]
  split
  · exact hk P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
  · split
    · exact incRef_sim n hx hk
    · refine isScalarObj_sim hx fun P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs => ?_
      refine withJoin_sim []
        (fun P₂ q₁ q₂ _ _ hq₁ hq₂ hA₂ hL₂ _ _ _ =>
          hk P₂ q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
            (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)))
        (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
      refine LMSim.bind_jnz_right (hA₂ hs)
        (fun _ _ _ _ _ _ _ _ _ _ hp hwp => jump_wp_sim hl (ArgsSim.nil ..) hp hwp) ?_
      refine incRef_sim n (hA₂ (hA₁ hx)) fun P₃ u₁ u₂ _ _ _ hL₃ => ?_
      exact LMSim.jump (hL₃ hl) (ArgsSim.nil ..)
theorem emitDec1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (ty : LcTy) (chk : Bool) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS0Sim noPanic P n₁ n₂ (emitDec1 rt₁ x₁ ty chk) (emitDec1 rt₂ x₂ ty chk) := by
  intro k₁ k₂ hk; dsimp only [emitDec1]
  split
  · exact hk P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
  · split
    · refine withJoin_sim []
        (fun P₂ q₁ q₂ _ _ hq₁ hq₂ hA₂ hL₂ _ _ _ => hk P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂)
        (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => decRefJ_sim (hA₂ hrt) (hA₂ hx) hl)
    · refine isScalarObj_sim hx fun P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs => ?_
      refine withJoin_sim []
        (fun P₂ q₁ q₂ _ _ hq₁ hq₂ hA₂ hL₂ _ _ _ =>
          hk P₂ q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
            (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)))
        (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
      refine LMSim.bind_jnz_right (hA₂ hs)
        (fun _ _ _ _ _ _ _ _ _ _ hp hwp => jump_wp_sim hl (ArgsSim.nil ..) hp hwp)
        (decRefJ_sim (hA₂ (hA₁ hrt)) (hA₂ (hA₁ hx)) hl)
theorem emitDec_sim {noPanic : Bool} (ty : LcTy) (chk : Bool) :
    ∀ (n : Nat) {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg},
      ArgSim P n₁ n₂ rt₁ rt₂ → ArgSim P n₁ n₂ x₁ x₂ →
      CPS0Sim noPanic P n₁ n₂ (emitDec rt₁ x₁ ty n chk) (emitDec rt₂ x₂ ty n chk)
  | 0, _, _, _, _, _, _, _, _, _ => CPS0Sim.id
  | n + 1, _, _, _, _, _, _, _, hrt, hx =>
    CPS0Sim.comp (emitDec1_sim ty chk hrt hx) fun _ _ _ _ _ hA _ =>
      emitDec_sim ty chk n (hA hrt) (hA hx)
theorem allocObj_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (sz hdr : Nat) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) :
    CPS1Sim noPanic P n₁ n₂ (allocObj rt₁ sz hdr) (allocObj rt₂ sz hdr) := by
  intro k₁ k₂ hk; dsimp only [allocObj]
  refine call1_sim "lcnf_alloc" [i64, i64] i64 (ArgsSim.two hrt (ArgSim.imm ..))
    fun P₁ m₁ m₂ p₁ p₂ hm₁ hm₂ hA₁ hL₁ hp => ?_
  refine storeAt_sim i64 0 (ArgSim.imm ..) hp fun P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂ => ?_
  exact hk P₂ q₁ q₂ p₁ p₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) (hA₂ hp)
theorem storeFields_sim {noPanic : Bool} :
    ∀ {vs₁ vs₂ : List LArg} (off : Nat) {P : EnvPred} {n₁ n₂ : Nat} {p₁ p₂ : LArg},
      ArgSim P n₁ n₂ p₁ p₂ → ArgsSim P n₁ n₂ vs₁ vs₂ →
      CPS0Sim noPanic P n₁ n₂ (storeFields p₁ off vs₁) (storeFields p₂ off vs₂)
  | [], [], _, _, _, _, _, _, _, _ => CPS0Sim.id
  | _ :: _, _ :: _, off, _, _, _, _, _, hp, ⟨hv, hvs⟩ =>
    CPS0Sim.comp (storeAt_sim i64 off hv hp) fun _ _ _ _ _ hA _ =>
      storeFields_sim (off + 8) (hA hp) (ArgsSim.lift hA hvs)
  | [], _ :: _, _, _, _, _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, _, _, _, _, h => False.elim h
theorem boxU64_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ x₁ x₂ : LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (boxU64 rt₁ x₁) (boxU64 rt₂ x₂) := by
  intro k₁ k₂ hk; dsimp only [boxU64]; apply allocObj_sim 16 (1 + 16 * 2 ^ 32) hrt
  intro P₁ m₁ m₂ p₁ p₂ hm₁ hm₂ hA₁ hL₁ hp; apply storeAt_sim i64 8 (hA₁ hx) hp
  intro P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂
  exact hk P₂ q₁ q₂ p₁ p₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) (hA₂ hp)
theorem tagBin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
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
    intro P'' u₁ u₂ _ _ hAS hLS
    have hrt' := hAS (hA₃ (hA₂ (hA₁ hrt)))
    have ha' := hAS (hA₃ (hA₂ (hA₁ ha)))
    have hb' := hAS (hA₃ (hA₂ (hA₁ hb))); have hl' := hLS hl
    apply call1_sim fn [i64, i64, i64, i64] i64
      (ArgsSim.four hrt' (imm64_sim ..) ha' hb'); intro P₄ v₁ v₂ r₁ r₂ _ _ hA₄ hL₄ hr
    apply convW_sim 64 resW hr; intro P₅ w₁ w₂ r₁' r₂' _ _ _ hL₅ hr'
    exact LMSim.jump (hL₅ (hL₄ hl')) (ArgsSim.one hr')
  apply LMSim.bind_jnz (hA₃ hboth)
  · exact hfast P₃ q₁ q₂ l₁ l₂ _ _ (by omega) (by omega)
      (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hl hSlow
  · exact fun u₁ u₂ hu₁ hu₂ =>
      hSlow P₃ u₁ u₂ hu₁ hu₂ (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
        (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
theorem natBin_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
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
        (fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r))) := by
  refine natBin_sim op 8 hrt ha hb fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA _ hl _ => ?_
  apply cmpOp_sim o 64 (hA ha) (hA hb); intro P₂ u₁ u₂ c₁ c₂ _ _ _ hL₂ hc; apply boolToU8_sim hc
  intro P₃ v₁ v₂ r₁ r₂ _ _ _ hL₃ hr; exact LMSim.jump (hL₃ (hL₂ hl)) (ArgsSim.one hr)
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
  refine natBin_sim op 64 hrt ha hb fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_
  apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro P₂ u₁ u₂ y₁ y₂ _ _ hA₂ hL₂ hy
  apply cmpOp_sim .eq 64 hy (imm64_sim ..); intro P₃ v₁ v₂ cz₁ cz₂ _ _ hA₃ hL₃ hcz
  refine LMSim.bind_jnz_right hcz
    (fun _ _ _ _ _ _ _ _ _ _ hp hwp =>
      jump_wp_sim (hL₃ (hL₂ hl)) (ArgsSim.one (hA₃ (hA₂ (hA₁ hz)))) hp hwp) ?_
  apply lshr64_sim (hA₃ (hA₂ (hA₁ ha))) (imm64_sim ..); intro P₄ w₁ w₂ x₁ x₂ _ _ hA₄ hL₄ hx
  apply op1_sim i64 code (ArgsSim.two hx (hA₄ (hA₃ hy))); intro P₅ s₁ s₂ qv₁ qv₂ _ _ _ hL₅ hqv
  apply boxSmall_sim hqv; intro P₆ t₁ t₂ r₁ r₂ _ _ _ hL₆ hr
  exact LMSim.jump (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl))))) (ArgsSim.one hr)
theorem lm_dite {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {Q : Prop} [Decidable Q]
    {t₁ t₂ : Q → LM LExpr} {e₁ e₂ : ¬ Q → LM LExpr}
    (ht : ∀ h : Q, LMSim noPanic P n₁ n₂ (t₁ h) (t₂ h))
    (he : ∀ h : ¬ Q, LMSim noPanic P n₁ n₂ (e₁ h) (e₂ h)) :
    LMSim noPanic P n₁ n₂ (if h : Q then t₁ h else e₁ h) (if h : Q then t₂ h else e₂ h) := by
  by_cases h : Q
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h
theorem natPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (natPrim rt₁ op as₁) (natPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold natPrim natPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
  · rcases has with ⟨ha, _⟩
    unfold natPrim natPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    · apply isScalarObj_sim ha
      intro P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs
      refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
        (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
          hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
            (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
      apply LMSim.bind_jnz_swap (hA₂ hs)
      · apply rtCall1_sim "lcnf_nat_slow" 64 (hA₂ (hA₁ hrt))
          (ArgsSim.three (imm64_sim ..) (hA₂ (hA₁ ha)) (imm64_sim ..))
        intro _ _ _ r₁ r₂ _ _ _ hL₃ hr; exact LMSim.jump (hL₃ hl) (ArgsSim.one hr)
      · intro u₁ u₂ hu₁ hu₂
        have ha' := (hA₂ (hA₁ ha)).mono hu₁ hu₂ fun _ _ _ _ hp => hp
        have hl' := hl.mono hu₁ hu₂ fun _ _ _ _ hp => hp
        apply cmpOp_sim .eq 64 ha' (imm64_sim ..); intro _ _ _ z₁ z₂ _ _ hA₃ hL₃ hz
        refine LMSim.bind_jnz_right hz
          (fun _ _ _ _ _ _ _ _ _ _ hp hwp =>
            jump_wp_sim (hL₃ hl') (ArgsSim.one (imm64_sim ..)) hp hwp) ?_
        apply sub64_sim (hA₃ ha') (imm64_sim ..); intro _ _ _ r₁ r₂ _ _ _ hL₄ hr
        exact LMSim.jump (hL₄ (hL₃ hl')) (ArgsSim.one hr)
    · exact rtCall1_sim "lcnf_nat_slow" 64 hrt
        (ArgsSim.three (imm64_sim ..) ha (imm64_sim ..)) hk
    · exact rtCall1_sim "lcnf_nat_to_str" 64 hrt (ArgsSim.one ha) hk
  · rcases has with ⟨ha, hb, _⟩
    unfold natPrim natPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    · refine natBin_sim _ 64 hrt ha hb
        (fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
      apply sub64_sim (hA₁ ha) (imm64_sim ..); intro P₂ _ _ s₁ s₂ _ _ hA₂ hL₂ hs
      apply add64_sim hs (hA₂ (hA₁ hb)); intro P₃ _ _ r₁ r₂ _ _ hA₃ hL₃ hr
      apply cmpOp_sim .ult 64 hr (hA₃ (hA₂ (hA₁ hb))); intro P₄ w₁ w₂ ovf₁ ovf₂ _ _ hA₄ hL₄ hovf
      refine LMSim.bind_jnz_left hovf
        (hSlow P₄ w₁ w₂ (by omega) (by omega)
          (fun h => hA₄ (hA₃ (hA₂ h))) (fun h => hL₄ (hL₃ (hL₂ h))))
        (fun _ _ _ _ _ _ _ _ _ _ hp hwp =>
          jump_wp_sim (hL₄ (hL₃ (hL₂ hl))) (ArgsSim.one (hA₄ hr)) hp hwp)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ _ _ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_) hk
      apply cmpOp_sim .ult 64 (hA₁ ha) (hA₁ hb); intro P₂ _ _ lt₁ lt₂ _ _ hA₂ hL₂ hlt
      refine LMSim.bind_jnz_right hlt
        (fun _ _ _ _ _ _ _ _ _ _ hp hwp =>
          jump_wp_sim (hL₂ hl) (ArgsSim.one (imm64_sim ..)) hp hwp) ?_
      apply sub64_sim (hA₂ (hA₁ ha)) (hA₂ (hA₁ hb)); intro P₃ _ _ d₁ d₂ _ _ _ hL₃ hd
      apply add64_sim hd (imm64_sim ..); intro P₄ _ _ r₁ r₂ _ _ _ hL₄ hr
      exact LMSim.jump (hL₄ (hL₃ (hL₂ hl))) (ArgsSim.one hr)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
      apply lshr64_sim (hA₁ ha) (imm64_sim ..); intro P₂ _ _ x₁ x₂ _ _ hA₂ hL₂ hx
      apply lshr64_sim (hA₂ (hA₁ hb)) (imm64_sim ..); intro P₃ _ _ y₁ y₂ _ _ hA₃ hL₃ hy
      refine op2_sim i64 i64 (.umulw 64) (ArgsSim.two (hA₃ hx) hy)
        fun P₄ _ _ lo₁ lo₂ hi₁ hi₂ _ _ hA₄ hL₄ hlo hhi => ?_
      apply lshr64_sim hlo (imm64_sim ..); intro P₅ _ _ top₁ top₂ _ _ hA₅ hL₅ htop
      apply or64_sim (hA₅ hhi) htop; intro P₆ _ _ bad₁ bad₂ _ _ hA₆ hL₆ hbad
      apply cmpOp_sim .ne 64 hbad (imm64_sim ..); intro P₇ z₁ z₂ ovf₁ ovf₂ _ _ hA₇ hL₇ hovf
      apply LMSim.bind_jnz_swap hovf
      · apply boxSmall_sim (hA₇ (hA₆ (hA₅ hlo))); intro _ _ _ r₁ r₂ _ _ _ hL₈ hr
        exact LMSim.jump (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl))))))) (ArgsSim.one hr)
      · exact fun k₁' k₂' hk₁' hk₂' =>
          hSlow P₇ k₁' k₂' (by omega) (by omega)
            (fun h => (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))).mono hk₁' hk₂' fun _ _ _ _ hp => hp)
            (fun h => (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))).mono hk₁' hk₂' fun _ _ _ _ hp => hp)
    (case _ => exact natDivModFast_sim _ (.udiv 64) hrt ha hb (imm64_sim ..) hk)
    (case _ => exact natDivModFast_sim _ (.urem 64) hrt ha hb ha hk)
    (case _ => exact natCmpFast_sim "decEq" .eq hrt ha hb hk)
    (case _ => exact natCmpFast_sim "decEq" .eq hrt ha hb hk)
    (case _ => exact natCmpFast_sim "decLt" .ult hrt ha hb hk)
    (case _ => exact natCmpFast_sim "decLt" .ult hrt ha hb hk)
    (case _ => exact natCmpFast_sim "decLe" .ule hrt ha hb hk)
    (case _ => exact natCmpFast_sim "decLe" .ule hrt ha hb hk)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ _ _ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_) hk
      apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro P₂ _ _ y₁ y₂ _ _ hA₂ hL₂ hy
      apply cmpOp_sim .ult 64 hy (imm64_sim ..); intro P₃ _ _ ok₁ ok₂ _ _ hA₃ hL₃ hok
      refine LMSim.bind_jnz_left hok ?_
        (fun _ _ _ _ _ _ _ _ _ _ hp hwp =>
          jump_wp_sim (hL₃ (hL₂ hl)) (ArgsSim.one (imm64_sim ..)) hp hwp)
      apply add64_sim (hA₃ hy) (imm64_sim ..); intro P₄ _ _ y1₁ y1₂ _ _ hA₄ hL₄ hy1
      apply lshr64_sim (hA₄ (hA₃ (hA₂ (hA₁ ha)))) hy1; intro P₅ _ _ x₁ x₂ _ _ _ hL₅ hx
      apply boxSmall_sim hx; intro _ _ _ r₁ r₂ _ _ _ hL₆ hr
      exact LMSim.jump (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl))))) (ArgsSim.one hr)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ _ _ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_) hk
      apply and64_sim (hA₁ ha) (hA₁ hb); intro _ _ _ r₁ r₂ _ _ _ hL₂ hr
      exact LMSim.jump (hL₂ hl) (ArgsSim.one hr)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ _ _ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_) hk
      apply or64_sim (hA₁ ha) (hA₁ hb); intro _ _ _ r₁ r₂ _ _ _ hL₂ hr
      exact LMSim.jump (hL₂ hl) (ArgsSim.one hr)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ _ _ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_) hk
      apply op1_sim i64 (.xor i64) (ArgsSim.two (hA₁ ha) (hA₁ hb)); intro _ _ _ x₁ x₂ _ _ _ hL₂ hx
      apply or64_sim hx (imm64_sim ..); intro _ _ _ r₁ r₂ _ _ _ hL₃ hr
      exact LMSim.jump (hL₃ (hL₂ hl)) (ArgsSim.one hr)
    · refine natBin_sim _ 64 hrt ha hb (fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
      apply lshr64_sim (hA₁ hb) (imm64_sim ..); intro P₂ _ _ y₁ y₂ _ _ hA₂ hL₂ hy
      apply cmpOp_sim .ult 64 hy (imm64_sim ..); intro P₃ _ _ ok₁ ok₂ _ _ hA₃ hL₃ hok
      apply LMSim.bind_jnz hok
      · apply lshr64_sim (hA₃ (hA₂ (hA₁ ha))) (imm64_sim ..); intro P₄ _ _ x₁ x₂ _ _ hA₄ hL₄ hx
        apply shl64_sim hx (hA₄ (hA₃ hy)); intro P₅ _ _ z₁ z₂ _ _ hA₅ hL₅ hz
        apply lshr64_sim hz (hA₅ (hA₄ (hA₃ hy))); intro P₆ _ _ x₁' x₂' _ _ hA₆ hL₆ hx'
        apply cmpOp_sim .eq 64 hx' (hA₆ (hA₅ hx)); intro P₇ _ _ ok1₁ ok1₂ _ _ hA₇ hL₇ hok1
        apply lshr64_sim (hA₇ (hA₆ hz)) (imm64_sim ..); intro P₈ _ _ top₁ top₂ _ _ hA₈ hL₈ htop
        apply cmpOp_sim .eq 64 htop (imm64_sim ..); intro P₉ c₁' c₂' ok2₁ ok2₂ _ _ hA₉ hL₉ hok2
        intro end₁' e₁ hrun; rw [lm_bind_run] at hrun; rcases hrun with ⟨bx₁, d₁', hbx₁, hr1⟩
        rw [lm_bind_run] at hr1; rcases hr1 with ⟨s1₁, f₁', hs1₁, hr2⟩
        rw [lm_bind_run] at hr2; rcases hr2 with ⟨s2₁, g₁', hs2₁, hpure⟩
        rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
        have hBox : LMSim noPanic P₉ c₁' c₂'
            (boxSmall z₁ fun r => pure (.jump l₁ [i64] [r]))
            (boxSmall z₂ fun r => pure (.jump l₂ [i64] [r])) := by
          apply boxSmall_sim (hA₉ (hA₈ (hA₇ (hA₆ hz)))); intro _ _ _ r₁ r₂ _ _ _ hL₁₀ hr
          exact LMSim.jump
            (hL₁₀ (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl))))))))) (ArgsSim.one hr)
        obtain ⟨hd₁', bx₂, d₂', hbx₂, hd₂', hwpbx⟩ := hBox hbx₁
        obtain ⟨hf₁', s1₂, f₂', hs1₂, hf₂', hwps1⟩ :=
          hSlow P₉ d₁' d₂' (by omega) (by omega)
            (fun h => (hA₉ (hA₈ (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))))).mono hd₁' hd₂'
              fun _ _ _ _ hp => hp)
            (fun h => (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))))).mono hd₁' hd₂'
              fun _ _ _ _ hp => hp) hs1₁
        have hdf₁ : c₁' ≤ f₁' := Nat.le_trans hd₁' hf₁'
        have hdf₂ : c₂' ≤ f₂' := Nat.le_trans hd₂' hf₂'
        obtain ⟨hg₁', s2₂, g₂', hs2₂, hg₂', hwps2⟩ :=
          hSlow P₉ f₁' f₂' (by omega) (by omega)
            (fun h => (hA₉ (hA₈ (hA₇ (hA₆ (hA₅ (hA₄ (hA₃ (hA₂ h)))))))).mono hdf₁ hdf₂
              fun _ _ _ _ hp => hp)
            (fun h => (hL₉ (hL₈ (hL₇ (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ h)))))))).mono hdf₁ hdf₂
              fun _ _ _ _ hp => hp) hs2₁
        refine ⟨by omega, .jnz ok1₂ (.jnz ok2₂ bx₂ s1₂) s2₂, g₂', ?_, by omega, ?_⟩
        · rw [lm_bind_run]; refine ⟨bx₂, d₂', hbx₂, ?_⟩
          rw [lm_bind_run]; refine ⟨s1₂, f₂', hs1₂, ?_⟩
          rw [lm_bind_run]; exact ⟨s2₂, g₂', hs2₂, rfl⟩
        · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
          rcases hwp with ⟨b1, hev1, ht1, hf1⟩
          refine ⟨b1, by rw [(hA₉ (hA₈ hok1)).2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev1,
            fun hb1 => ?_, fun hb1 => hwps2 Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hf1 hb1)⟩
          rcases ht1 hb1 with ⟨b2, hev2, ht2, hf2⟩
          exact ⟨b2, by rw [hok2.2.2.2 ρ₁ J₁ ρ₂ J₂ hp .bool]; exact hev2,
            fun hb2 => hwpbx Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (ht2 hb2),
            fun hb2 => hwps1 Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp (hf2 hb2)⟩
      · exact fun m₁ m₂ hm₁ hm₂ =>
          hSlow P₃ m₁ m₂ (by omega) (by omega)
            (fun h => (hA₃ (hA₂ h)).mono hm₁ hm₂ fun _ _ _ _ hp => hp)
            (fun h => (hL₃ (hL₂ h)).mono hm₁ hm₂ fun _ _ _ _ hp => hp)
    (case _ => exact rtCall1_sim "lcnf_nat_slow" 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk)
    (case _ => exact rtCall1_sim "lcnf_nat_slow" 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk)
  · unfold natPrim natPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
theorem uintOfNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (w : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂ (uintOfNat rt₁ w a₁) (uintOfNat rt₂ w a₂) := by
  intro k₁ k₂ hk; dsimp only [uintOfNat]; apply isScalarObj_sim ha
  intro P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs
  refine withJoin1_sim (.bits w) (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
    (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
      hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
  apply LMSim.bind_jnz_swap (hA₂ hs)
  · apply call1_sim "lcnf_nat_slow" [i64, i64, i64, i64] i64
      (ArgsSim.four (hA₂ (hA₁ hrt)) (imm64_sim ..) (hA₂ (hA₁ ha)) (imm64_sim ..))
    intro _ _ _ r₁ r₂ _ _ _ hL₃ hr
    apply convW_sim 64 w hr; intro _ _ _ r₁' r₂' _ _ _ hL₄ hr'
    exact LMSim.jump (hL₄ (hL₃ hl)) (ArgsSim.one hr')
  · intro u₁ u₂ hu₁ hu₂
    have ha' := (hA₂ (hA₁ ha)).mono hu₁ hu₂ fun _ _ _ _ hp => hp
    have hl' := hl.mono hu₁ hu₂ fun _ _ _ _ hp => hp
    apply lshr64_sim ha' (imm64_sim ..); intro _ _ _ x₁ x₂ _ _ _ hL₃ hx
    apply convW_sim 64 w hx; intro _ _ _ r₁ r₂ _ _ _ hL₄ hr
    exact LMSim.jump (hL₄ (hL₃ hl')) (ArgsSim.one hr)
theorem ArgSim.pushVar_ge {P : EnvPred} {q₁ q₂ v₁ v₂ : Nat} {t : Ty} {a₁ a₂ : LArg}
    (h₁ : q₁ ≤ v₁) (h₂ : q₂ ≤ v₂) (h : ArgSim P q₁ q₂ a₁ a₂) :
    ArgSim (P.pushVar v₁ v₂ t) q₁ q₂ a₁ a₂ := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, rfl, rfl⟩ τ
  rw [larg_eval_set_below h.2.1 h₂, larg_eval_set_below h.1 h₁]; exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ
theorem LblSim.pushVar_ge {P : EnvPred} {q₁ q₂ v₁ v₂ : Nat} {t : Ty}
    {ts : List Ty} {l₁ l₂ : Nat} (h : LblSim P q₁ q₂ ts l₁ l₂) :
    LblSim (P.pushVar v₁ v₂ t) q₁ q₂ ts l₁ l₂ := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro _ J₁ _ J₂ ⟨ρ₁, ρ₂, _, hp, _, _⟩
  exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp
theorem prebuilt1_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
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
      (cmpOp o w a₂ b₂ fun z => pure (.jnz z t₂ fe₂)) := by
    refine op1_concrete_sim .bool (.cmp o (.bits w))
      (ArgsSim.two (ha.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
        (hb.mono hu₁ hu₂ fun _ _ _ _ hp => hp)) ?_; intro z₁' ez₁ hz
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz; rcases hz with ⟨rfl, rfl⟩
    refine ⟨Nat.le_refl _, .jnz (.var u₂ .bool) t₂ fe₂, u₂ + 1, rfl, Nat.le_refl _, ?_⟩
    intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₃ hwp
    rcases hwp with ⟨b, hev, htb, hfb⟩
    have hok := ArgSim.pushVar_new P u₁ u₂ .bool
    exact ⟨b, by
    rw [hok.2.2.2 ρ₁ J₁ ρ₂ J₂ hp₃ .bool]; exact hev,
      fun hbt => ht P₃ (u₁ + 1) (u₂ + 1) (by omega) (by omega)
        (fun h => (h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_old)
        (fun h => (h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_old)
        Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₃ (htb hbt),
      fun hbf => hwpfe Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₃ (hfb hbf)⟩
  obtain ⟨hcmp₁, eOut₂, end₂, heOut₂, hcmp₂, hwpe⟩ := hTail hcmp
  refine ⟨Nat.le_trans hu₁ hcmp₁, eOut₂, end₂, ?_, Nat.le_trans hu₂ hcmp₂, hwpe⟩
  rw [lm_bind_run]; exact ⟨fe₂, u₂, hfe₂, heOut₂⟩
theorem prebuilt2_op_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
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
    hf P u₁ u₂ hu₁ hu₂ (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
      (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp) hfa₁
  let P₃ := P.pushVar v₁ v₂ i64
  let P₄ := P₃.pushVar (v₁ + 1) (v₂ + 1) .bool
  have hqv₁ : q₁ ≤ v₁ := Nat.le_trans hu₁ hv₁
  have hqv₂ : q₂ ≤ v₂ := Nat.le_trans hu₂ hv₂
  obtain ⟨_, sl₂', _, hsl₂', _, hwpsl⟩ :=
    hs P₄ (fun h => (h.pushVar_ge hqv₁ hqv₂).pushVar_ge (by omega) (by omega))
      (fun h => h.pushVar_ge.pushVar_ge) hsl₁
  rw [hsl₂] at hsl₂'; injection hsl₂' with hp1; rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
  obtain ⟨_, fa₂', _, hfa₂', _, hwpfa⟩ :=
    hf P₄ u₁ u₂ hu₁ hu₂
      (fun h => ((h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_ge hv₁ hv₂).pushVar_ge
        (by omega) (by omega))
      (fun h => (h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_ge.pushVar_ge) hfa₁
  rw [hfa₂] at hfa₂'; injection hfa₂' with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
  have hTail : LMSim noPanic P v₁ v₂
      (LeanLCNF.op1 i64 code1 as₁ fun t => cmpOp o 64 t b₁ fun ok =>
        pure (.jnz ok (if flip then fa₁ else sl₁) (if flip then sl₁ else fa₁)))
      (LeanLCNF.op1 i64 code1 as₂ fun t => cmpOp o 64 t b₂ fun ok =>
        pure (.jnz ok (if flip then fa₂ else sl₂) (if flip then sl₂ else fa₂))) := by
    refine op1_concrete_sim i64 code1
      (ArgsSim.lift (fun h => h.mono hqv₁ hqv₂ fun _ _ _ _ hp => hp) has) ?_
    refine op1_concrete_sim .bool (.cmp o (.bits 64))
      (ArgsSim.two (ArgSim.pushVar_new P v₁ v₂ i64)
        ((hb.mono hqv₁ hqv₂ fun _ _ _ _ hp => hp).pushVar_old)) ?_; intro z₁' ez₁ hz
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz; rcases hz with ⟨rfl, rfl⟩
    refine ⟨Nat.le_refl _, _, v₂ + 2, rfl, Nat.le_refl _, ?_⟩
    intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ hwp
    rcases hwp with ⟨b, hev, htb, hfb⟩
    have hok := ArgSim.pushVar_new P₃ (v₁ + 1) (v₂ + 1) .bool
    refine ⟨b, by
    rw [hok.2.2.2 ρ₁ J₁ ρ₂ J₂ hp₄ .bool]; exact hev,
      fun hbt => ?_, fun hbf => ?_⟩
    · cases flip
      (case _ => exact hwpsl Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ (htb hbt))
      (case _ => exact hwpfa Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ (htb hbt))
    · cases flip
      (case _ => exact hwpfa Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ (hfb hbf))
      (case _ => exact hwpsl Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ (hfb hbf))
  obtain ⟨ht₁, eOut₂, end₂, heOut₂, ht₂, hwpe⟩ := hTail h2
  refine ⟨by omega, eOut₂, end₂, ?_, by omega, hwpe⟩
  rw [lm_bind_run]; refine ⟨sl₂, u₂, hsl₂, ?_⟩; rw [lm_bind_run]; exact ⟨fa₂, v₂, hfa₂, heOut₂⟩
theorem uintToNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ : LArg} (w : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂ (uintToNat rt₁ w a₁) (uintToNat rt₂ w a₂) := by
  intro k₁ k₂ hk; dsimp only [uintToNat]; apply convW_sim w 64 ha
  intro P₁ m₁ m₂ x₁ x₂ hm₁ hm₂ hA₁ hL₁ hx
  by_cases hw : w < 64
  · simp only [hw, ↓reduceIte]
    apply boxSmall_sim hx; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
    exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
  · simp only [hw, ↓reduceIte]
    refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
      (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
        hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
          (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
    refine prebuilt2_op_cmp_jnz_sim (.lshr i64) .eq true
      (ArgsSim.two (hA₂ hx) (imm64_sim ..)) (imm64_sim ..)
      (fun P' hAS hLS => ?_) (fun P' u₁ u₂ _ _ hAF hLF => ?_)
    · apply call1_sim "lcnf_nat_slow" [i64, i64, i64, i64] i64
        (ArgsSim.four (hAS (hA₂ (hA₁ hrt))) (imm64_sim ..) (hAS (hA₂ hx)) (imm64_sim ..))
      intro _ _ _ r₁ r₂ _ _ _ hL₃ hr; exact LMSim.jump (hL₃ (hLS hl)) (ArgsSim.one hr)
    · apply boxSmall_sim (hAF (hA₂ hx)); intro _ _ _ r₁ r₂ _ _ _ hL₃ hr
      exact LMSim.jump (hL₃ (hLF hl)) (ArgsSim.one hr)
private theorem uintCmp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂
      (fun k => cmpOp o w a₁ b₁ fun c => boolToU8 c k)
      (fun k => cmpOp o w a₂ b₂ fun c => boolToU8 c k) := by
  intro k₁ k₂ hk; apply cmpOp_sim o w ha hb; intro P₁ m₁ m₂ c₁ c₂ hm₁ hm₂ hA₁ hL₁ hc
  apply boolToU8_sim hc; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
  exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
private theorem uintShift_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w]) {a₁ a₂ b₁ b₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂
      (fun k => LeanLCNF.op1 (.bits w) (.and (.bits w)) [b₁, imm w (w - 1)]
        fun s => LeanLCNF.op1 (.bits w) code [a₁, s] k)
      (fun k => LeanLCNF.op1 (.bits w) (.and (.bits w)) [b₂, imm w (w - 1)]
        fun s => LeanLCNF.op1 (.bits w) code [a₂, s] k) := by
  intro k₁ k₂ hk; apply op1_sim (.bits w) (.and (.bits w)) (ArgsSim.two hb (imm_sim ..))
  intro P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs
  apply op1_sim (.bits w) code (ArgsSim.two (hA₁ ha) hs)
  intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
  exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
private theorem uintDivMod_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w]) {a₁ a₂ b₁ b₂ z₁ z₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hz : ArgSim P n₁ n₂ z₁ z₂) :
    CPS1Sim noPanic P n₁ n₂
      (fun k => withJoin1 (.bits w) k fun j => do
        let e ← LeanLCNF.op1 (.bits w) code [a₁, b₁] fun q => pure (j q)
        cmpOp .eq w b₁ (imm w 0) fun z => pure (.jnz z (j z₁) e))
      (fun k => withJoin1 (.bits w) k fun j => do
        let e ← LeanLCNF.op1 (.bits w) code [a₂, b₂] fun q => pure (j q)
        cmpOp .eq w b₂ (imm w 0) fun z => pure (.jnz z (j z₂) e)) := by
  intro k₁ k₂ hk
  refine withJoin1_sim (.bits w) (fun P₁ q₁ q₂ l₁ l₂ _ _ hA₁ _ hl => ?_) hk
  refine prebuilt1_cmp_jnz_sim .eq w (hA₁ hb) (imm_sim ..)
    (fun P' hAE hLE => ?_) (fun P' _ _ _ _ hAT hLT _ _ _ _ _ _ _ _ _ _ hp hwp =>
      jump_wp_sim (hLT hl) (ArgsSim.one (hAT (hA₁ hz))) hp hwp)
  apply op1_sim (.bits w) code (ArgsSim.two (hAE (hA₁ ha)) (hAE (hA₁ hb)))
  intro _ _ _ qv₁ qv₂ _ _ _ hL₂ hqv; exact LMSim.jump (hL₂ (hLE hl)) (ArgsSim.one hqv)
theorem uintPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (w : Nat) (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (uintPrim rt₁ w op as₁) (uintPrim rt₂ w op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
  · rcases has with ⟨ha, _⟩; unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact op1_sim (.bits w) (.not (.bits w)) (ArgsSim.one ha) hk)
    (case _ => exact op1_sim (.bits w) (.neg (.bits w)) (ArgsSim.one ha) hk)
    (case _ => exact uintOfNat_sim w hrt ha hk); (case _ => exact uintOfNat_sim w hrt ha hk)
    · apply uintOfNat_sim w hrt ha; intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
      apply emitDec1_sim .tobject true (hA₁ hrt) (hA₁ ha); intro P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) (hA₂ hr)
    (case _ => exact uintToNat_sim w hrt ha hk); (case _ => exact uintToNat_sim w hrt ha hk)
    · apply uintToNat_sim w hrt ha; intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
      apply rtCall1_sim "lcnf_nat_to_str" 64 (hA₁ hrt) (ArgsSim.one hr)
      intro P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs
      exact hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hs
    (case _ => exact convW_sim w 8 ha hk); (case _ => exact convW_sim w 16 ha hk)
    (case _ => exact convW_sim w 32 ha hk); (case _ => exact convW_sim w 64 ha hk)
    (case _ => exact convW_sim w 64 ha hk)
    · apply convW_sim w 64 ha; intro P₁ m₁ m₂ x₁ x₂ hm₁ hm₂ hA₁ hL₁ hx
      apply rtCall1_sim "lcnf_float_un" 64 (hA₁ hrt) (ArgsSim.two (imm64_sim ..) hx)
      intro P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs
      exact hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hs
  · rcases has with ⟨ha, hb, _⟩; unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact op1_sim (.bits w) (.add (.bits w)) (ArgsSim.two ha hb) hk)
    (case _ => exact op1_sim (.bits w) (.sub (.bits w)) (ArgsSim.two ha hb) hk)
    (case _ => exact op1_sim (.bits w) (.mul (.bits w)) (ArgsSim.two ha hb) hk)
    (case _ => exact op1_sim (.bits w) (.and (.bits w)) (ArgsSim.two ha hb) hk)
    (case _ => exact op1_sim (.bits w) (.or (.bits w)) (ArgsSim.two ha hb) hk)
    (case _ => exact op1_sim (.bits w) (.xor (.bits w)) (ArgsSim.two ha hb) hk)
    (case _ => exact uintShift_sim w (.shl (.bits w)) ha hb hk)
    (case _ => exact uintShift_sim w (.lshr (.bits w)) ha hb hk)
    (case _ => exact uintDivMod_sim w (.udiv w) ha hb (imm_sim ..) hk)
    (case _ => exact uintDivMod_sim w (.urem w) ha hb ha hk)
    (case _ => exact uintCmp_sim .eq w ha hb hk); (case _ => exact uintCmp_sim .eq w ha hb hk)
    (case _ => exact uintCmp_sim .ult w ha hb hk); (case _ => exact uintCmp_sim .ult w ha hb hk)
    (case _ => exact uintCmp_sim .ule w ha hb hk); (case _ => exact uintCmp_sim .ule w ha hb hk)
    (case _ => exact uintOfNat_sim w hrt ha hk)
  · unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
private theorem arrGet1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ b₁ b₂ c₁ c₂ d₁ d₂ : LArg} (m : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hb : ArgSim P n₁ n₂ b₁ b₂)
    (hc : ArgSim P n₁ n₂ c₁ c₂) (hd : ArgSim P n₁ n₂ d₁ d₂) :
    CPS1Sim noPanic P n₁ n₂
      (rtCall1 rt₁ "lcnf_array_get" [b₁, c₁, d₁, imm64 m] 64)
      (rtCall1 rt₂ "lcnf_array_get" [b₂, c₂, d₂, imm64 m] 64) :=
  rtCall1_sim "lcnf_array_get" 64 hrt (ArgsSim.four hb hc hd (imm64_sim ..))
private theorem arrGet2_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ b₁ b₂ c₁ c₂ : LArg} (m : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hb : ArgSim P n₁ n₂ b₁ b₂) (hc : ArgSim P n₁ n₂ c₁ c₂) :
    CPS1Sim noPanic P n₁ n₂
      (rtCall1 rt₁ "lcnf_array_get" [imm64 1, b₁, c₁, imm64 m] 64)
      (rtCall1 rt₂ "lcnf_array_get" [imm64 1, b₂, c₂, imm64 m] 64) :=
  rtCall1_sim "lcnf_array_get" 64 hrt (ArgsSim.four (imm64_sim ..) hb hc (imm64_sim ..))
theorem arrayPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (arrayPrim rt₁ op as₁) (arrayPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | ⟨d₁, _ | ⟨e₁, _ | ⟨f₁, _ | _⟩⟩⟩⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | ⟨d₂, _ | ⟨e₂, _ | ⟨f₂, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    exact rtCall1_sim "lcnf_array_mk_empty" 64 hrt (ArgsSim.one (imm64_sim ..)) hk
  · rcases has with ⟨_, hb, _⟩; unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_array_mk_empty" 64 hrt (ArgsSim.one hb) hk)
    (case _ => exact rtCall1_sim "lcnf_array_mk_empty" 64 hrt (ArgsSim.one hb) hk)
    (case _ => exact rtCall1_sim "lcnf_array_mk" 64 hrt (ArgsSim.one hb) hk)
    (case _ => exact rtCall1_sim "lcnf_array_to_list" 64 hrt (ArgsSim.one hb) hk)
    · apply loadAt_sim i64 8 hb; intro P₁ m₁ m₂ sz₁ sz₂ hm₁ hm₂ hA₁ hL₁ hsz
      apply boxSmall_sim hsz; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
    (case _ => exact loadAt_sim i64 8 hb hk)
    (case _ => exact rtCall1_sim "lcnf_array_pop" 64 hrt (ArgsSim.one hb) hk)
  · rcases has with ⟨_, hb, hc, _⟩; unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_array_push" 64 hrt (ArgsSim.two hb hc) hk)
    (case _ => exact rtCall1_sim "lcnf_array_replicate" 64 hrt (ArgsSim.two hb hc) hk)
  · rcases has with ⟨_, hb, hc, hd, _⟩; unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact arrGet1_sim 0 hrt hb hc hd hk); (case _ => exact arrGet1_sim 1 hrt hb hc hd hk)
    (case _ => exact arrGet2_sim 0 hrt hb hc hk); (case _ => exact arrGet2_sim 1 hrt hb hc hk)
    (case _ => exact arrGet2_sim 2 hrt hb hc hk); (case _ => exact arrGet2_sim 3 hrt hb hc hk)
    (case _ => exact rtCall1_sim "lcnf_array_set" 64 hrt (ArgsSim.four hb hc hd (imm64_sim ..)) hk)
    (case _ => exact rtCall1_sim "lcnf_array_swap" 64 hrt (ArgsSim.four hb hc hd (imm64_sim ..)) hk)
    (case _ => exact CPS1Sim.pure hd hk)
  · rcases has with ⟨_, hb, hc, hd, _, _⟩; unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_array_set" 64 hrt (ArgsSim.four hb hc hd (imm64_sim ..)) hk)
    (case _ => exact rtCall1_sim "lcnf_array_set" 64 hrt (ArgsSim.four hb hc hd (imm64_sim ..)) hk)
  · rcases has with ⟨_, hb, hc, hd, _, _, _⟩; unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    exact rtCall1_sim "lcnf_array_swap" 64 hrt (ArgsSim.four hb hc hd (imm64_sim ..)) hk
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
local macro "peel_dite" : tactic => `(tactic| (
  all_goals repeat (refine lm_dite (fun _ => ?_) (fun _ => ?_); rotate_left)
  all_goals (try subst ‹_ = _›; try dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2])
  all_goals repeat (refine lm_dite (fun _ => ?_) (fun _ => ?_); rotate_left)
  all_goals (try subst ‹_ = _›; try dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2])
  all_goals repeat (refine lm_dite (fun _ => ?_) (fun _ => ?_); rotate_left)
  all_goals (try subst ‹_ = _›; try dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2])
  all_goals try exact LMSim.lfail _ _))
private theorem stringPrim1_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ s₁ s₂ : LArg} (parts : List String)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hs : ArgSim P n₁ n₂ s₁ s₂) :
    CPS1Sim noPanic P n₁ n₂ (stringPrim rt₁ parts [s₁]) (stringPrim rt₂ parts [s₂]) := by
  intro k₁ k₂ hk; unfold stringPrim stringPrim.match_1
  rcases parts with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;>
    dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
  peel_dite
  · apply loadAt_sim i64 24 hs; intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
    apply boxSmall_sim hr; intro P₂ q₁ q₂ v₁ v₂ hq₁ hq₂ hA₂ hL₂ hv
    exact hk P₂ q₁ q₂ v₁ v₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hv
  · apply loadAt_sim i64 8 hs; intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
    apply sub64_sim hr (imm64_sim ..); intro P₂ q₁ q₂ u₁ u₂ hq₁ hq₂ hA₂ hL₂ hu
    apply boxSmall_sim hu; intro P₃ z₁ z₂ v₁ v₂ hz₁ hz₂ hA₃ hL₃ hv
    exact hk P₃ z₁ z₂ v₁ v₂ (by omega) (by omega)
      (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hv
  (case _ => exact rtCall1_sim "lcnf_string_to_list" 64 hrt (ArgsSim.one hs) hk)
  (case _ => exact rtCall1_sim "lcnf_string_to_list" 64 hrt (ArgsSim.one hs) hk)
  (case _ => exact rtCall1_sim "lcnf_string_mk" 64 hrt (ArgsSim.one hs) hk)
  (case _ => exact rtCall1_sim "lcnf_string_mk" 64 hrt (ArgsSim.one hs) hk)
  · apply loadAt_sim i64 24 hs; intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
    apply boxSmall_sim hr; intro P₂ q₁ q₂ v₁ v₂ hq₁ hq₂ hA₂ hL₂ hv
    exact hk P₂ q₁ q₂ v₁ v₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hv
private theorem strPos0_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ s₁ s₂ a₁ a₂ : LArg} (c rw : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hs : ArgSim P n₁ n₂ s₁ s₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂
      (rtCall1 rt₁ "lcnf_string_pos_op" [imm64 c, s₁, a₁, imm64 0] rw)
      (rtCall1 rt₂ "lcnf_string_pos_op" [imm64 c, s₂, a₂, imm64 0] rw) :=
  rtCall1_sim "lcnf_string_pos_op" rw hrt (ArgsSim.four (imm64_sim ..) hs ha (imm64_sim ..))
private theorem strCmp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ s₁ s₂ a₁ a₂ : LArg} (c : Nat)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hs : ArgSim P n₁ n₂ s₁ s₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂
      (rtCall1 rt₁ "lcnf_string_cmp_op" [imm64 c, s₁, a₁] 8)
      (rtCall1 rt₂ "lcnf_string_cmp_op" [imm64 c, s₂, a₂] 8) :=
  rtCall1_sim "lcnf_string_cmp_op" 8 hrt (ArgsSim.three (imm64_sim ..) hs ha)
private theorem stringPrim2_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ s₁ s₂ a₁ a₂ : LArg} (parts : List String)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hs : ArgSim P n₁ n₂ s₁ s₂) (ha : ArgSim P n₁ n₂ a₁ a₂) :
    CPS1Sim noPanic P n₁ n₂ (stringPrim rt₁ parts [s₁, a₁]) (stringPrim rt₂ parts [s₂, a₂]) := by
  intro k₁ k₂ hk; unfold stringPrim stringPrim.match_3
  rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
  peel_dite
  (case _ => exact rtCall1_sim "lcnf_string_push" 64 hrt (ArgsSim.two hs ha) hk)
  (case _ => exact CPS1Sim.pure ha hk)
  (case _ => exact rtCall1_sim "lcnf_string_append" 64 hrt (ArgsSim.two hs ha) hk)
  (case _ => exact strCmp_sim 0 hrt hs ha hk); (case _ => exact strCmp_sim 1 hrt hs ha hk)
  (case _ => exact strCmp_sim 2 hrt hs ha hk)
  (case _ => exact strPos0_sim 0 32 hrt hs ha hk); (case _ => exact strPos0_sim 0 32 hrt hs ha hk)
  (case _ => exact strPos0_sim 1 64 hrt hs ha hk); (case _ => exact strPos0_sim 2 8 hrt hs ha hk)
  (case _ => exact rtCall1_sim "lcnf_string_append" 64 hrt (ArgsSim.two hs ha) hk)
  (case _ => exact strPos0_sim 0 32 hrt hs ha hk); (case _ => exact strPos0_sim 1 64 hrt hs ha hk)
  (case _ => exact strPos0_sim 2 8 hrt hs ha hk); (case _ => exact strPos0_sim 0 32 hrt hs ha hk)
  (case _ => exact strPos0_sim 0 32 hrt hs ha hk); (case _ => exact strPos0_sim 1 64 hrt hs ha hk)
  (case _ => exact strPos0_sim 2 8 hrt hs ha hk); (case _ => exact strPos0_sim 5 8 hrt hs ha hk)
private theorem stringPrim3_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ s₁ s₂ a₁ a₂ b₁ b₂ : LArg} (parts : List String)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hs : ArgSim P n₁ n₂ s₁ s₂)
    (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) : CPS1Sim noPanic P n₁ n₂
      (stringPrim rt₁ parts [s₁, a₁, b₁]) (stringPrim rt₂ parts [s₂, a₂, b₂]) := by
  intro k₁ k₂ hk; unfold stringPrim stringPrim.match_5
  rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
  peel_dite
  (case _ => exact strPos0_sim 0 32 hrt hs ha hk); (case _ => exact strPos0_sim 0 32 hrt hs ha hk)
  (case _ => exact
    rtCall1_sim "lcnf_string_pos_op" 64 hrt (ArgsSim.four (imm64_sim ..) hs ha hb) hk)
  (case _ => exact strPos0_sim 4 8 hrt hs ha hk); (case _ => exact strPos0_sim 4 8 hrt hs ha hk)
  (case _ => exact strPos0_sim 1 64 hrt hs ha hk)
  (case _ => exact
    rtCall1_sim "lcnf_string_pos_op" 64 hrt (ArgsSim.four (imm64_sim ..) hs ha hb) hk)
  (case _ => exact strPos0_sim 4 8 hrt hs ha hk); (case _ => exact strPos0_sim 0 32 hrt hs ha hk)
  (case _ => exact strPos0_sim 1 64 hrt hs ha hk)
  (case _ => exact
    rtCall1_sim "lcnf_string_pos_op" 64 hrt (ArgsSim.four (imm64_sim ..) hs ha hb) hk)
theorem stringPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (parts : List String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (stringPrim rt₁ parts as₁) (stringPrim rt₂ parts as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨s₁, _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨s₂, _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · dsimp only [stringPrim]; exact LMSim.lfail _ _
  (case _ => exact stringPrim1_sim parts hrt has.1 hk)
  (case _ => exact stringPrim2_sim parts hrt has.1 has.2.1 hk)
  (case _ => exact stringPrim3_sim parts hrt has.1 has.2.1 has.2.2.1 hk)
  · dsimp only [stringPrim]; exact LMSim.lfail _ _
theorem byteArrayPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (byteArrayPrim rt₁ op as₁) (byteArrayPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | ⟨d₁, _ | _⟩⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | ⟨d₂, _ | _⟩⟩⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    exact rtCall1_sim "lcnf_ba_empty" 64 hrt (ArgsSim.nil ..) hk
  · rcases has with ⟨ha, _⟩; unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_ba_mk_empty" 64 hrt (ArgsSim.one ha) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_mk" 64 hrt (ArgsSim.one ha) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_data" 64 hrt (ArgsSim.one ha) hk)
    · apply loadAt_sim i64 8 ha; intro P₁ m₁ m₂ sz₁ sz₂ hm₁ hm₂ hA₁ hL₁ hsz
      apply boxSmall_sim hsz; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
    · exact loadAt_sim i64 8 ha hk
  · rcases has with ⟨ha, hb, _⟩; unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_ba_push" 64 hrt (ArgsSim.two ha hb) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_get" 8 hrt (ArgsSim.three ha hb (imm64_sim ..)) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_cmp_op" 8 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_cmp_op" 8 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_cmp_op" 8 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_cmp_op" 8 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk)
    (case _ => exact CPS1Sim.pure hb hk)
  · rcases has with ⟨ha, hb, hc, _⟩; unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_ba_get" 8 hrt (ArgsSim.three ha hb (imm64_sim ..)) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_get" 8 hrt (ArgsSim.three ha hb (imm64_sim ..)) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_set" 64 hrt (ArgsSim.four ha hb hc (imm64_sim ..)) hk)
  · rcases has with ⟨ha, hb, hc, _, _⟩; unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_ba_set" 64 hrt (ArgsSim.four ha hb hc (imm64_sim ..)) hk)
    (case _ => exact rtCall1_sim "lcnf_ba_set" 64 hrt (ArgsSim.four ha hb hc (imm64_sim ..)) hk)
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
theorem floatPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (floatPrim rt₁ op as₁) (floatPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | _⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
  · rcases has with ⟨ha, _⟩; unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · cases floatUnCode op with
      | none => exact LMSim.lfail _ _
      | some p => exact rtCall1_sim "lcnf_float_un" p.2 hrt (ArgsSim.two (imm64_sim ..) ha) hk
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    all_goals exact CPS1Sim.pure ha hk
  · rcases has with ⟨ha, hb, _⟩; unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    cases floatBinCode op with
    | none => exact LMSim.lfail _ _
    | some p => exact rtCall1_sim "lcnf_float_bin" p.2 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
  · rcases has with ⟨ha, hb, hc, _⟩; unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    exact rtCall1_sim "lcnf_float_of_sci" 64 hrt (ArgsSim.three ha hb hc) hk
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
theorem charPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (charPrim rt₁ op as₁) (charPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold charPrim charPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
  · rcases has with ⟨ha, _⟩; unfold charPrim charPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact rtCall1_sim "lcnf_char_op" 32 hrt (ArgsSim.two (imm64_sim ..) ha) hk)
    (case _ => exact rtCall1_sim "lcnf_char_op" 64 hrt (ArgsSim.two (imm64_sim ..) ha) hk)
  · rcases has with ⟨ha, _, _⟩; unfold charPrim charPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    apply uintPrim_sim 64 "ofNat" hrt (ArgsSim.one ha); intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
    apply convW_sim 64 32 hr; intro P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs
    exact hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hs
  · unfold charPrim charPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
theorem intFitsSmall_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (intFitsSmall x₁) (intFitsSmall x₂) := by
  intro k₁ k₂ hk; dsimp only [intFitsSmall]
  apply add64_sim hx (imm64_sim ..); intro P₁ m₁ m₂ t₁ t₂ hm₁ hm₂ hA₁ hL₁ ht
  apply cmpOp_sim .ult 64 ht (imm64_sim ..); intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
  exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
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
  intro k₁ k₂ hk
  refine tagBin_sim "lcnf_int_op" (intOpCode op) 64 hrt ha hb
    (fun P₁ q₁ q₂ l₁ l₂ _ _ _ _ hA₁ _ hl hSlow => ?_) hk
  apply op1_sim i64 (.ashr i64) (ArgsSim.two (hA₁ ha) (imm64_sim ..))
  intro P₂ _ _ x₁ x₂ _ _ hA₂ hL₂ hx
  apply op1_sim i64 (.ashr i64) (ArgsSim.two (hA₂ (hA₁ hb)) (imm64_sim ..))
  intro P₃ _ _ y₁ y₂ _ _ hA₃ hL₃ hy
  apply op1_sim i64 code (ArgsSim.two (hA₃ hx) hy); intro P₄ _ _ s₁ s₂ _ _ hA₄ hL₄ hs
  apply intFitsSmall_sim hs; intro P₅ z₁ z₂ ok₁ ok₂ hz₁ hz₂ hA₅ hL₅ hok
  apply LMSim.bind_jnz hok
  · apply boxSmall_sim (hA₅ hs); intro _ _ _ r₁ r₂ _ _ _ hL₆ hr
    exact LMSim.jump (hL₆ (hL₅ (hL₄ (hL₃ (hL₂ hl))))) (ArgsSim.one hr)
  · exact fun m₁ m₂ hm₁ hm₂ =>
      hSlow P₅ m₁ m₂ (by omega) (by omega)
        (fun h => (hA₅ (hA₄ (hA₃ (hA₂ h)))).mono hm₁ hm₂ fun _ _ _ _ hp => hp)
        (fun h => (hL₅ (hL₄ (hL₃ (hL₂ h)))).mono hm₁ hm₂ fun _ _ _ _ hp => hp)
private theorem intCmp_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} (op : String) (o : CmpOp)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (ha : ArgSim P n₁ n₂ a₁ a₂) (hb : ArgSim P n₁ n₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂
      (tagBin rt₁ "lcnf_int_op" (intOpCode op) 8 a₁ b₁
        (fun _ j => cmpOp o 64 a₁ b₁ fun c => boolToU8 c fun r => pure (j r)))
      (tagBin rt₂ "lcnf_int_op" (intOpCode op) 8 a₂ b₂
        (fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r))) := by
  intro k₁ k₂ hk
  refine tagBin_sim "lcnf_int_op" (intOpCode op) 8 hrt ha hb
    (fun P₁ _ _ l₁ l₂ _ _ _ _ hA₁ _ hl _ => ?_) hk
  apply cmpOp_sim o 64 (hA₁ ha) (hA₁ hb); intro _ _ _ c₁ c₂ _ _ _ hL₂ hc
  apply boolToU8_sim hc; intro _ _ _ r₁ r₂ _ _ _ hL₃ hr
  exact LMSim.jump (hL₃ (hL₂ hl)) (ArgsSim.one hr)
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
  intro k₁ k₂ hk; apply isScalarObj_sim ha; intro P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs
  refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
    (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
      hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
  have hSlow : ∀ (P' : EnvPred) (u₁ u₂ : Nat),
      (∀ {x y}, ArgSim P₂ q₁ q₂ x y → ArgSim P' u₁ u₂ x y) →
      (∀ {ts x y}, LblSim P₂ q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) →
      LMSim noPanic P' u₁ u₂
        (intCall rt₁ op a₁ (imm64 1) 64 fun r => pure (.jump l₁ [i64] [r]))
        (intCall rt₂ op a₂ (imm64 1) 64 fun r => pure (.jump l₂ [i64] [r])) := by
    intro P' u₁ u₂ hAS hLS
    apply rtCall1_sim "lcnf_int_op" 64 (hAS (hA₂ (hA₁ hrt)))
      (ArgsSim.three (imm64_sim ..) (hAS (hA₂ (hA₁ ha))) (imm64_sim ..))
    intro _ _ _ r₁ r₂ _ _ _ hL₃ hr; exact LMSim.jump (hL₃ (hLS hl)) (ArgsSim.one hr)
  apply LMSim.bind_jnz (hA₂ hs)
  · apply lshr64_sim (hA₂ (hA₁ ha)) (imm64_sim ..); intro P₃ _ _ t₁ t₂ _ _ hA₃ hL₃ ht
    apply cmpOp_sim .eq 64 ht (imm64_sim ..); intro P₄ v₁ v₂ ok₁ ok₂ _ _ hA₄ hL₄ hok
    exact LMSim.bind_jnz_right hok
      (fun _ _ _ _ _ _ _ _ _ _ hp hwp =>
        jump_wp_sim (hL₄ (hL₃ hl)) (ArgsSim.one (hA₄ (hA₃ (hA₂ (hA₁ ha))))) hp hwp)
      (hSlow P₄ v₁ v₂ (fun h => hA₄ (hA₃ h)) (fun h => hL₄ (hL₃ h)))
  · exact fun u₁ u₂ hu₁ hu₂ =>
      hSlow P₂ u₁ u₂ (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
        (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
theorem intPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (intPrim rt₁ op as₁) (intPrim rt₂ op as₂) := by
  intro k₁ k₂ hk
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | _⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
    try (exfalso; simp [ArgsSim] at has; done)
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
  · rcases has with ⟨ha, _⟩; unfold intPrim intPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact intNatLike_sim _ hrt ha hk); (case _ => exact intNatLike_sim _ hrt ha hk)
    (case _ => exact
      rtCall1_sim "lcnf_int_op" 64 hrt (ArgsSim.three (imm64_sim ..) ha (imm64_sim ..)) hk)
    (case _ => exact
      rtCall1_sim "lcnf_int_op" 64 hrt (ArgsSim.three (imm64_sim ..) ha (imm64_sim ..)) hk)
    (case _ => exact
      rtCall1_sim "lcnf_int_op" 8 hrt (ArgsSim.three (imm64_sim ..) ha (imm64_sim ..)) hk)
  · rcases has with ⟨ha, hb, _⟩; unfold intPrim intPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    (case _ => exact intAddSub_sim _ (.add i64) hrt ha hb hk)
    (case _ => exact intAddSub_sim _ (.sub i64) hrt ha hb hk)
    (case _ => exact intCmp_sim _ .eq hrt ha hb hk)
    (case _ => exact intCmp_sim _ .slt hrt ha hb hk)
    (case _ => exact intCmp_sim _ .sle hrt ha hb hk)
    all_goals exact rtCall1_sim "lcnf_int_op" 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
  · rcases has with ⟨ha, hb, _, _⟩; unfold intPrim intPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMSim.lfail _ _
    all_goals subst heq; dsimp only; try exact LMSim.lfail _ _
    exact rtCall1_sim "lcnf_int_op" 64 hrt (ArgsSim.three (imm64_sim ..) ha hb) hk
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine lm_dite (fun heq => by subst heq; exact LMSim.lfail _ _) (fun _ => ?_))
    exact LMSim.lfail _ _
theorem int64Prim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (op : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (int64Prim rt₁ op as₁) (int64Prim rt₂ op as₂) := by
  intro k₁ k₂ hk; unfold int64Prim int64Prim.match_1; dsimp only
  repeat (refine lm_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
  · exact LMSim.lfail _ _
  all_goals subst heq; dsimp only
  · rcases as₁ with _ | ⟨a₁, _ | _⟩ <;> rcases as₂ with _ | ⟨a₂, _ | _⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    (case _ => exact LMSim.lfail _ _); (case _ => exact uintOfNat_sim 64 hrt has.1 hk)
    (case _ => exact LMSim.lfail _ _)
  · rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    (case _ => exact LMSim.lfail _ _); (case _ => exact LMSim.lfail _ _)
    (case _ => exact uintCmp_sim .eq 64 has.1 has.2.1 hk); (case _ => exact LMSim.lfail _ _)
  · rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    (case _ => exact LMSim.lfail _ _); (case _ => exact LMSim.lfail _ _)
    (case _ => exact uintCmp_sim .slt 64 has.1 has.2.1 hk); (case _ => exact LMSim.lfail _ _)
  · rcases as₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    (case _ => exact LMSim.lfail _ _); (case _ => exact LMSim.lfail _ _)
    (case _ => exact uintCmp_sim .sle 64 has.1 has.2.1 hk); (case _ => exact LMSim.lfail _ _)
  (case _ => exact uintPrim_sim 64 _ hrt has hk); (case _ => exact uintPrim_sim 64 _ hrt has hk)
  (case _ => exact uintPrim_sim 64 _ hrt has hk); (case _ => exact uintPrim_sim 64 _ hrt has hk)
  (case _ => exact uintPrim_sim 64 _ hrt has hk); (case _ => exact uintPrim_sim 64 _ hrt has hk)
  (case _ => exact uintPrim_sim 64 _ hrt has hk); (case _ => exact uintPrim_sim 64 _ hrt has hk)
  · rcases as₁ with _ | ⟨a₁, _ | _⟩ <;> rcases as₂ with _ | ⟨a₂, _ | _⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    · exact LMSim.lfail _ _
    · rcases has with ⟨ha, _⟩
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]; rw [ha.2.2.1]
      apply convW_sim (argBitsWidth a₂) 64 ha; intro P₁ m₁ m₂ x₁ x₂ hm₁ hm₂ hA₁ hL₁ hx
      refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
        (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
          hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
            (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
      refine prebuilt2_op_cmp_jnz_sim (.add i64) .ult true
        (ArgsSim.two (hA₂ hx) (imm64_sim ..)) (imm64_sim ..)
        (fun P' hAS hLS => ?_) (fun P' _ _ _ _ hAF hLF => ?_)
      · apply rtCall1_sim "lcnf_int_op" 64 (hAS (hA₂ (hA₁ hrt)))
          (ArgsSim.three (imm64_sim ..) (hAS (hA₂ hx)) (imm64_sim ..))
        intro _ _ _ r₁ r₂ _ _ _ hL₃ hr; exact LMSim.jump (hL₃ (hLS hl)) (ArgsSim.one hr)
      · apply boxSmall_sim (hAF (hA₂ hx)); intro _ _ _ r₁ r₂ _ _ _ hL₃ hr
        exact LMSim.jump (hL₃ (hLF hl)) (ArgsSim.one hr)
    · exact LMSim.lfail _ _
theorem objTagNat_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) : CPS1Sim noPanic P n₁ n₂ (objTagNat x₁) (objTagNat x₂) := by
  intro k₁ k₂ hk; dsimp only [objTagNat]
  apply isScalarObj_sim hx; intro P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs
  refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
    (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
      hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
  refine LMSim.bind_jnz_right (hA₂ hs)
    (fun _ _ _ _ _ _ _ _ _ _ hp hwp => jump_wp_sim hl (ArgsSim.one (hA₂ (hA₁ hx))) hp hwp) ?_
  apply loadAt_sim i8 7 (hA₂ (hA₁ hx)); intro _ _ _ t₁ t₂ _ _ _ hL₃ ht
  apply convW_sim 8 64 ht; intro _ _ _ t64₁ t64₂ _ _ _ hL₄ ht64
  apply boxSmall_sim ht64; intro _ _ _ r₁ r₂ _ _ _ hL₅ hr
  exact LMSim.jump (hL₅ (hL₄ (hL₃ hl))) (ArgsSim.one hr)
theorem externPrim_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (name : String) {as₁ as₂ : List LArg}
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (has : ArgsSim P n₁ n₂ as₁ as₂) :
    CPS1Sim noPanic P n₁ n₂ (externPrim rt₁ name as₁) (externPrim rt₂ name as₂) := by
  intro k₁ k₂ hk; unfold externPrim externPrim.match_5
  generalize splitDot name = sp
  rcases sp with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
  peel_dite
  · exact stringPrim_sim [] hrt has hk
  · rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
      rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    (case _ => exact LMSim.lfail _ _); (case _ => exact objTagNat_sim has.1 hk)
    (case _ => exact objTagNat_sim has.2.1 hk); (case _ => exact LMSim.lfail _ _)
  · cases uintWidth? p0 with
    | none => exact LMSim.lfail _ _
    | some w => exact uintPrim_sim w p1 hrt has hk
  (case _ => exact natPrim_sim p1 hrt has hk); (case _ => exact arrayPrim_sim p1 hrt has hk)
  (case _ => exact stringPrim_sim [p1] hrt has hk)
  (case _ => exact byteArrayPrim_sim p1 hrt has hk); (case _ => exact floatPrim_sim p1 hrt has hk)
  (case _ => exact charPrim_sim p1 hrt has hk); (case _ => exact intPrim_sim p1 hrt has hk)
  (case _ => exact int64Prim_sim p1 hrt has hk)
  · rcases as₁ with _ | ⟨a₁, _ | _⟩ <;> rcases as₂ with _ | ⟨a₂, _ | _⟩ <;>
      try (exfalso; simp [ArgsSim] at has; done)
    (case _ => exact LMSim.lfail _ _)
    (case _ => exact rtCall1_sim "lcnf_oob" 64 hrt (ArgsSim.one has.1) hk)
    (case _ => exact LMSim.lfail _ _)
  (case _ => exact stringPrim_sim [p1, p2] hrt has hk)
  (case _ => exact CPS1Sim.pure (imm64_sim ..) hk); (case _ => exact stringPrim_sim _ hrt has hk)

end LeanQbe.T.LeanLCNF.Passes.Control
