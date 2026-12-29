module

public import LeanQbe.T.IfOptLemmas1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit

/-!
# Store-Sinking Diamond Hoisting `WP` Soundness

Split from `LeanQbe.T.IfOptLemmas` to keep every file `< 1,800` LOC.
Proves `hoistStoreTail_*_wp`, `hoistStoreStep_{taken,untaken_E,untaken_T}_wp`,
and `hoistStoreArms_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open IfOptImpl

namespace IfOptImpl

/-! ## Store-sinking `WP` helpers -/

private theorem iargGood_of_argRel {ρ : FEnv} {b : Nat} {G : Ctx (IVal Val) Val}
    (hG : IGood ρ b G) {t : Ty} {a₁ : Arg (IVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) : IArgGood ρ b a₁ a₂.val := by
  cases ha with
  | var hm => exact hG _ hm
  | imm _ => exact ⟨rfl, rfl, trivial⟩

private theorem fev_fupd_of_not_in {ρ : FEnv} {D : Nat → Bool} {t : Ty} (vn : Nat) (v : Val t)
    (hnot : D vn = false) :
    ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev (fupd ρ vn v) = fk.fev ρ := by
  intro u fk hi
  cases fk with
  | imm _ => rfl
  | var i =>
    have hne : i ≠ vn := fun h => by subst h; simp only [KeyIn, hnot] at hi; cases hi
    exact fupd_ne ρ v hne

private theorem fev_fupdTup_of_disjoint {ρ : FEnv} {D : Nat → Bool} :
    {ts : List Ty} → (s : Nat) → (r : Tup Val ts) →
    (∀ i, s ≤ i → i < s + ts.length → D i = false) →
    ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev (fupdTup ρ s r) = fk.fev ρ := by
  intro ts; induction ts generalizing ρ with
  | nil => intro _ _ _ _ _ _; rfl
  | cons t ts ih =>
    intro s r hdisj u fk hk
    rcases r with ⟨v, r⟩
    have h1 := ih (ρ := fupd ρ s v) (s + 1) r
      (fun i hi1 hi2 => hdisj i (Nat.le_trans (Nat.le_succ s) hi1)
        (by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact hi2)) fk hk
    have h2 := fev_fupd_of_not_in (ρ := ρ) s v
      (hdisj s (Nat.le_refl _) (by
        rw [List.length_cons]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)))
      fk hk
    have h0 : fk.fev (fupdTup (ts := t :: ts) ρ s (v, r)) =
        fk.fev (fupdTup (fupd ρ s v) (s + 1) r) := by cases fk <;> rfl
    exact h0.trans (h1.trans h2)

private theorem fKeysEval_congr_in {D : Nat → Bool} {ρ ρ' : FEnv}
    (heq : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ' = fk.fev ρ) :
    {ts : List Ty} → {ks : Tup FKey ts} → fKeysIn D ks → fKeysEval ρ' ks = fKeysEval ρ ks := by
  intro ts; induction ts with
  | nil => intro ks _; cases ks; rfl
  | cons _ _ ih => intro ks h; rcases ks with ⟨k, ks⟩; exact Prod.ext (heq _ h.1) (ih h.2)

private theorem addKeys_disjoint_lt {D : Nat → Bool} {b : Nat} :
    {ts : List Ty} → {ks : Tup FKey ts} →
    fKeysLt b ks → (∀ i, D i = true → i < b) → ∀ i, addKeys D ks i = true → i < b := by
  intro ts; induction ts generalizing D with
  | nil => intro ks _ hD i hi; cases ks; exact hD i hi
  | cons _ _ ih =>
    intro ks hlt hD i hi; rcases ks with ⟨k, ks⟩
    refine ih hlt.2 (fun j hj => ?_) i hi
    cases k with
    | imm _ => exact hD j hj
    | var v =>
      simp only [addKey, addVN, Bool.or_eq_true, beq_iff_eq] at hj
      rcases hj with hj | rfl
      · exact hD j hj
      · exact hlt.1

private theorem addKey_eq_of_keyIn {D : Nat → Bool} {u : Ty} :
    {k : FKey u} → KeyIn D k → ∀ i, addKey D k i = D i := by
  intro k hk i
  cases k with
  | imm _ => rfl
  | var v =>
    dsimp only [addKey, addVN]
    by_cases h : i = v
    · subst h; simp only [KeyIn] at hk; rw [hk]; rfl
    · rw [beq_false_of_ne h, Bool.or_false]

private theorem addKeys_congr {D₁ D₂ : Nat → Bool} (h : ∀ i, D₁ i = D₂ i) :
    {ts : List Ty} → (ks : Tup FKey ts) → ∀ i, addKeys D₁ ks i = addKeys D₂ ks i := by
  intro ts; induction ts generalizing D₁ D₂ with
  | nil => intro ks i; cases ks; exact h i
  | cons _ _ ih =>
    intro ks i; rcases ks with ⟨k, ks⟩; dsimp only [addKeys]
    refine ih (fun j => ?_) ks i
    cases k with
    | imm _ => exact h j
    | var v => simp only [addKey, addVN, h j]

private theorem addKeys_eq_of_fKeysIn {D : Nat → Bool} :
    {ts : List Ty} → {ks : Tup FKey ts} →
    fKeysIn D ks → ∀ i, addKeys D ks i = D i := by
  intro ts; induction ts generalizing D with
  | nil => intro ks _ _; cases ks; rfl
  | cons _ _ ih =>
    intro ks hk i; rcases ks with ⟨k, ks⟩; dsimp only [addKeys]
    exact (addKeys_congr (addKey_eq_of_keyIn hk.1) ks i).trans (ih hk.2 i)

private theorem addKeys_freshFKeys_spec :
    (ts : List Ty) → (D : Nat → Bool) → (s i : Nat) →
    addKeys D (freshFKeys ts s) i =
      (D i || (decide (s ≤ i) && decide (i < s + ts.length))) := by
  intro ts; induction ts with
  | nil =>
    intro D s i; dsimp only [freshFKeys, addKeys, List.length_nil]
    cases D i with
    | true => rfl
    | false =>
      have hzero : (decide (s ≤ i) && decide (i < s + 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.add_zero]
        cases Nat.lt_or_ge i s with
        | inl h => exact Or.inl (Nat.not_le_of_gt h)
        | inr h => exact Or.inr (Nat.not_lt_of_ge h)
      rw [Bool.false_or, hzero]
  | cons _ ts ih =>
    intro D s i
    dsimp only [freshFKeys, addKeys, addKey, addVN, List.length_cons]
    rw [ih _ (s + 1) i]; dsimp only [addVN]
    cases D i with
    | true => rfl
    | false =>
      simp only [Bool.false_or]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
        · exact ⟨Nat.le_trans (Nat.le_succ _) h1,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h2⟩
      · rintro ⟨h1, h2⟩
        cases Nat.eq_or_lt_of_le h1 with
        | inl heq => exact Or.inl heq.symm
        | inr hlt =>
          exact Or.inr ⟨Nat.succ_le_of_lt hlt,
            by rw [Nat.add_right_comm, Nat.add_assoc]; exact h2⟩

private theorem fKeysIn_freshFKeys_of_all {D : Nat → Bool} :
    (ts : List Ty) → (s : Nat) →
    (∀ i, s ≤ i → i < s + ts.length → D i = true) →
    fKeysIn D (freshFKeys ts s) := by
  intro ts; induction ts with
  | nil => intro _ _; exact trivial
  | cons _ ts ih =>
    intro s hall
    refine ⟨hall s (Nat.le_refl _) (by
      rw [List.length_cons]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)), ?_⟩
    exact ih (s + 1) fun i h1 h2 =>
      hall i (Nat.le_trans (Nat.le_succ s) h1)
        (by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact h2)

private theorem fKeysIn_freshFKeys_addVN {D : Nat → Bool} {vn : Nat} :
    (ts : List Ty) → (s : Nat) → (vn < s ∨ s + ts.length ≤ vn) →
    fKeysIn (addVN D vn) (freshFKeys ts s) → fKeysIn D (freshFKeys ts s) := by
  intro ts; induction ts with
  | nil => intro _ _ _; exact trivial
  | cons _ ts ih =>
    intro s hdisj h
    rw [List.length_cons] at hdisj
    have hne : s ≠ vn := by
      rcases hdisj with hlt | hge
      · exact Nat.ne_of_gt hlt
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hge)
    have h1' : D s = true := by
      have h1 := h.1; simp only [KeyIn, addVN, Bool.or_eq_true, beq_iff_eq] at h1
      exact h1.resolve_right hne
    refine ⟨h1', ih (s + 1) ?_ h.2⟩
    rcases hdisj with hlt | hge
    · exact Or.inl (Nat.lt_succ_of_lt hlt)
    · exact Or.inr (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hge)

private theorem fKeysIn_freshFKeys_addKeys_disjoint {D : Nat → Bool}
    {ts₀ : List Ty} {s₀ : Nat} :
    (ts : List Ty) → (s : Nat) → (s + ts.length ≤ s₀ ∨ s₀ + ts₀.length ≤ s) →
    fKeysIn (addKeys D (freshFKeys ts₀ s₀)) (freshFKeys ts s) →
    fKeysIn D (freshFKeys ts s) := by
  intro ts; induction ts with
  | nil => intro _ _ _; exact trivial
  | cons _ ts ih =>
    intro s hdisj h
    rw [List.length_cons] at hdisj
    have h1 := h.1; simp only [KeyIn] at h1; rw [addKeys_freshFKeys_spec] at h1
    have hnot : ¬ (s₀ ≤ s ∧ s < s₀ + ts₀.length) := by
      rintro ⟨hl, hr⟩
      rcases hdisj with hle | hge
      · exact Nat.not_lt_of_ge (Nat.le_trans hle hl) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      · exact Nat.not_lt_of_ge hge hr
    have h1' : D s = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.resolve_right hnot
    refine ⟨h1', ih (s + 1) ?_ h.2⟩
    rcases hdisj with hle | hge
    · exact Or.inl (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hle)
    · exact Or.inr (Nat.le_trans hge (Nat.le_succ s))

/-! ## Compact `Wf` / `StoreTailSpec` / `StoreStepSpec` / `internOp` inversion helpers -/

private def WfShapeR {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (e₁ : Expr V₁ L₁ rs) : Expr V₂ L₂ rs → Prop
  | .let_ (ts := ts) op₂ k₂ =>
    ∃ (op₁ : Op V₁ ts) (k₁ : Tup V₁ ts → Expr V₁ L₁ rs),
      e₁ = .let_ op₁ k₁ ∧ OpRel G op₁ op₂ ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .roAddr _ _ => True
  | .fnAddr _ _ => True
  | .load t a₂ k₂ =>
    ∃ (a₁ : Arg V₁ i64) (k₁ : V₁ t → Expr V₁ L₁ rs),
      e₁ = .load t a₁ k₁ ∧ ArgRel G i64 a₁ a₂ ∧
      ∀ v₁ v₂, Wf (⟨t, v₁, v₂⟩ :: G) D (k₁ v₁) (k₂ v₂)
  | .store (t := t) v₂ a₂ k₂ =>
    ∃ (v₁ : Arg V₁ t) (a₁ : Arg V₁ i64) (k₁ : Expr V₁ L₁ rs),
      e₁ = .store v₁ a₁ k₁ ∧ ArgRel G t v₁ v₂ ∧ ArgRel G i64 a₁ a₂ ∧ Wf G D k₁ k₂
  | .call f (as := as) (bs := bs) (hint := hint) args₂ k₂ =>
    ∃ (args₁ : Tup (Arg V₁) as) (k₁ : Tup V₁ bs → Expr V₁ L₁ rs),
      e₁ = .call f (hint := hint) args₁ k₁ ∧ TRel (ArgRel G) args₁ args₂ ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .callTable tbl (as := as) (bs := bs) idx₂ args₂ k₂ =>
    ∃ (idx₁ : Arg V₁ i32) (args₁ : Tup (Arg V₁) as) (k₁ : Tup V₁ bs → Expr V₁ L₁ rs),
      e₁ = .callTable tbl idx₁ args₁ k₁ ∧ ArgRel G i32 idx₁ idx₂ ∧ TRel (ArgRel G) args₁ args₂ ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .callInd _ _ _ => True
  | .stackalloc sz al (ts := ts) _ _ =>
    ∃ (b₁ : V₁ i64 → L₁ ts → Expr V₁ L₁ rs) (k₁ : Tup V₁ ts → Expr V₁ L₁ rs),
      e₁ = .stackalloc sz al b₁ k₁
  | .jnz c₂ t₂ e₂' =>
    ∃ (c₁ : Arg V₁ .bool) (t₁ e₁' : Expr V₁ L₁ rs),
      e₁ = .jnz c₁ t₁ e₁' ∧ ArgRel G .bool c₁ c₂ ∧ Wf G D t₁ t₂ ∧ Wf G D e₁' e₂'
  | .jump (ts := ts) j₂ args₂ =>
    ∃ (j₁ : L₁ ts) (args₁ : Tup (Arg V₁) ts),
      e₁ = .jump j₁ args₁ ∧ ⟨ts, j₁, j₂⟩ ∈ D ∧ TRel (ArgRel G) args₁ args₂
  | .ret vs₂ => ∃ (vs₁ : Tup (Arg V₁) rs), e₁ = .ret vs₁ ∧ TRel (ArgRel G) vs₁ vs₂
  | .exit _ _ => True
  | .hlt => True
  | .group (sig := sig) _ _ =>
    ∃ (b₁ : Tup L₁ sig → Blocks V₁ L₁ rs sig) (k₁ : Tup L₁ sig → Expr V₁ L₁ rs),
      e₁ = .group b₁ k₁

private theorem wf_invR {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (h : Wf G D e₁ e₂) : WfShapeR G D e₁ e₂ := by
  cases h with
  | let_ hop hk => exact ⟨_, _, rfl, hop, hk⟩
  | roAddr _ _ => exact trivial
  | fnAddr _ _ => exact trivial
  | load _ ha hk => exact ⟨_, _, rfl, ha, hk⟩
  | store hv ha hk => exact ⟨_, _, _, rfl, hv, ha, hk⟩
  | call _ ha hk => exact ⟨_, _, rfl, ha, hk⟩
  | callTable _ hi ha hk => exact ⟨_, _, _, rfl, hi, ha, hk⟩
  | callInd _ _ _ => exact trivial
  | stackalloc _ _ _ _ => exact ⟨_, _, rfl⟩
  | jnz hc ht he => exact ⟨_, _, _, rfl, hc, ht, he⟩
  | jump hj ha => exact ⟨_, _, rfl, hj, ha⟩
  | ret hv => exact ⟨_, rfl, hv⟩
  | exit _ _ => exact trivial
  | hlt => exact trivial
  | group _ _ => exact ⟨_, _, rfl⟩

private def WfShapeL {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) : Expr V₁ L₁ rs → Expr V₂ L₂ rs → Prop
  | .let_ (ts := ts) op₁ k₁, e₂ =>
    ∃ (op₂ : Op V₂ ts) (k₂ : Tup V₂ ts → Expr V₂ L₂ rs),
      e₂ = .let_ op₂ k₂ ∧ OpRel G op₁ op₂ ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .roAddr sym _, e₂ => ∃ k₂, e₂ = .roAddr sym k₂
  | .fnAddr sym _, e₂ => ∃ k₂, e₂ = .fnAddr sym k₂
  | .load t a₁ k₁, e₂ =>
    ∃ (a₂ : Arg V₂ i64) (k₂ : V₂ t → Expr V₂ L₂ rs),
      e₂ = .load t a₂ k₂ ∧ ArgRel G i64 a₁ a₂ ∧
      ∀ v₁ v₂, Wf (⟨t, v₁, v₂⟩ :: G) D (k₁ v₁) (k₂ v₂)
  | .store (t := t) v₁ a₁ k₁, e₂ =>
    ∃ (v₂ : Arg V₂ t) (a₂ : Arg V₂ i64) (k₂ : Expr V₂ L₂ rs),
      e₂ = .store v₂ a₂ k₂ ∧ ArgRel G t v₁ v₂ ∧ ArgRel G i64 a₁ a₂ ∧ Wf G D k₁ k₂
  | .call f (as := as) (bs := bs) (hint := hint) args₁ k₁, e₂ =>
    ∃ (args₂ : Tup (Arg V₂) as) (k₂ : Tup V₂ bs → Expr V₂ L₂ rs),
      e₂ = .call f (hint := hint) args₂ k₂ ∧ TRel (ArgRel G) args₁ args₂ ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .callTable tbl (as := as) (bs := bs) idx₁ args₁ k₁, e₂ =>
    ∃ (idx₂ : Arg V₂ i32) (args₂ : Tup (Arg V₂) as) (k₂ : Tup V₂ bs → Expr V₂ L₂ rs),
      e₂ = .callTable tbl idx₂ args₂ k₂ ∧ ArgRel G i32 idx₁ idx₂ ∧ TRel (ArgRel G) args₁ args₂ ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .callInd (as := as) (bs := bs) _ _ _, e₂ =>
    ∃ (fn₂ : Arg V₂ i64) (args₂ : Tup (Arg V₂) as) (k₂ : Tup V₂ bs → Expr V₂ L₂ rs),
      e₂ = .callInd fn₂ args₂ k₂
  | .stackalloc sz al (ts := ts) b₁ k₁, e₂ =>
    ∃ (b₂ : V₂ i64 → L₂ ts → Expr V₂ L₂ rs) (k₂ : Tup V₂ ts → Expr V₂ L₂ rs),
      e₂ = .stackalloc sz al b₂ k₂ ∧
      (∀ p₁ p₂ d₁ d₂, Wf (⟨i64, p₁, p₂⟩ :: G) [⟨ts, d₁, d₂⟩] (b₁ p₁ d₁) (b₂ p₂ d₂)) ∧
      ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)
  | .jnz c₁ t₁ e₁', e₂ =>
    ∃ (c₂ : Arg V₂ .bool) (t₂ e₂' : Expr V₂ L₂ rs),
      e₂ = .jnz c₂ t₂ e₂' ∧ ArgRel G .bool c₁ c₂ ∧ Wf G D t₁ t₂ ∧ Wf G D e₁' e₂'
  | .jump (ts := ts) j₁ args₁, e₂ =>
    ∃ (j₂ : L₂ ts) (args₂ : Tup (Arg V₂) ts),
      e₂ = .jump j₂ args₂ ∧ ⟨ts, j₁, j₂⟩ ∈ D ∧ TRel (ArgRel G) args₁ args₂
  | .ret vs₁, e₂ => ∃ (vs₂ : Tup (Arg V₂) rs), e₂ = .ret vs₂ ∧ TRel (ArgRel G) vs₁ vs₂
  | .exit f (as := as) args₁, e₂ =>
    ∃ (args₂ : Tup (Arg V₂) as), e₂ = .exit f args₂ ∧ TRel (ArgRel G) args₁ args₂
  | .hlt, e₂ => e₂ = .hlt
  | .group (sig := sig) b₁ k₁, e₂ =>
    ∃ (b₂ : Tup L₂ sig → Blocks V₂ L₂ rs sig) (k₂ : Tup L₂ sig → Expr V₂ L₂ rs),
      e₂ = .group b₂ k₂ ∧
      (∀ Js₁ Js₂, WfB G (Tup.zip Js₁ Js₂ ++ D) (b₁ Js₁) (b₂ Js₂)) ∧
      ∀ Js₁ Js₂, Wf G (Tup.zip Js₁ Js₂ ++ D) (k₁ Js₁) (k₂ Js₂)

private theorem wf_invL {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (h : Wf G D e₁ e₂) : WfShapeL G D e₁ e₂ := by
  cases h with
  | let_ hop hk => exact ⟨_, _, rfl, hop, hk⟩
  | roAddr _ _ => exact ⟨_, rfl⟩
  | fnAddr _ _ => exact ⟨_, rfl⟩
  | load _ ha hk => exact ⟨_, _, rfl, ha, hk⟩
  | store hv ha hk => exact ⟨_, _, _, rfl, hv, ha, hk⟩
  | call _ ha hk => exact ⟨_, _, rfl, ha, hk⟩
  | callTable _ hi ha hk => exact ⟨_, _, _, rfl, hi, ha, hk⟩
  | callInd _ _ _ => exact ⟨_, _, _, rfl⟩
  | stackalloc _ _ hb hk => exact ⟨_, _, rfl, hb, hk⟩
  | jnz hc ht he => exact ⟨_, _, _, rfl, hc, ht, he⟩
  | jump hj ha => exact ⟨_, _, rfl, hj, ha⟩
  | ret hv => exact ⟨_, rfl, hv⟩
  | exit _ ha => exact ⟨_, rfl, ha⟩
  | hlt => exact rfl
  | group hb hk => exact ⟨_, _, rfl, hb, hk⟩

private theorem storeTailSpec_jump_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs}
    {e₂ : Expr Val Cont rs} (h : StoreTailSpec tgt .jump e₂) :
    ∃ (j : Cont jTs) (args₂ : Tup (Arg Val) jTs),
      tgt = .jump j ∧ e₂ = .jump j args₂ := by
  cases e₂ with
  | jump l args₂ =>
    cases tgt with
    | ret => exact False.elim h
    | jump j => rcases h with ⟨rfl, rfl⟩; exact ⟨l, args₂, rfl, rfl⟩
  | _ => exact False.elim (by cases tgt <;> exact h)

private theorem storeTailSpec_ret_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs}
    {e₂ : Expr Val Cont rs} (h : StoreTailSpec tgt .ret e₂) :
    ∃ (heq : jTs = rs) (vs₂ : Tup (Arg Val) rs),
      tgt = heq ▸ TermTarget.ret ∧ e₂ = .ret vs₂ := by
  cases e₂ with
  | ret vs₂ =>
    cases tgt with
    | jump _ => exact False.elim h
    | ret => exact ⟨rfl, vs₂, rfl, rfl⟩
  | _ => exact False.elim (by cases tgt <;> exact h)

private theorem storeTailSpec_let_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs}
    {rest : StoreTail} {e₂ : Expr Val Cont rs} (h : StoreTailSpec tgt (.let_ rest) e₂) :
    ∃ (ts : List Ty) (op : Op Val ts) (k : Tup Val ts → Expr Val Cont rs),
      e₂ = .let_ op k ∧ isSafeOp op.code = true ∧ ∀ xs, StoreTailSpec tgt rest (k xs) := by
  cases e₂ with
  | let_ op k => exact ⟨_, op, k, rfl, h.1, h.2⟩
  | _ => exact False.elim h

private theorem storeStepSpec_let_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs} {st : Ty}
    {allowNew : Bool} {Qend : List Nat → SymTbl → Prop} {rest : StoreStep} {tbl : SymTbl}
    {D : Nat → Bool} {hits : List Nat} {aGoal : FKey i64} {ρ : FEnv} {e₂ : Expr Val Cont rs}
    (h : StoreStepSpec tgt st allowNew Qend (.let_ rest) tbl D hits aGoal ρ e₂) :
    ∃ (ts : List Ty) (op : Op Val ts) (k : Tup Val ts → Expr Val Cont rs),
      e₂ = .let_ op k ∧
      StoreStepSpec tgt st allowNew Qend (.let_ rest) tbl D hits aGoal ρ (.let_ op k) := by
  cases e₂ with | let_ op k => exact ⟨_, op, k, rfl, h⟩ | _ => exact False.elim h

private theorem storeStepSpec_loadEmit_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs} {st : Ty}
    {allowNew : Bool} {Qend : List Nat → SymTbl → Prop} {rest : StoreStep} {tbl : SymTbl}
    {D : Nat → Bool} {hits : List Nat} {aGoal : FKey i64} {ρ : FEnv} {e₂ : Expr Val Cont rs}
    (h : StoreStepSpec tgt st allowNew Qend (.loadEmit rest) tbl D hits aGoal ρ e₂) :
    ∃ (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs),
      e₂ = .load t a k ∧
      StoreStepSpec tgt st allowNew Qend (.loadEmit rest) tbl D hits aGoal ρ (.load t a k) := by
  cases e₂ with | load t a k => exact ⟨t, a, k, rfl, h⟩ | _ => exact False.elim h

private theorem storeStepSpec_loadReuse_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs} {st : Ty}
    {allowNew : Bool} {Qend : List Nat → SymTbl → Prop} {slot : Nat} {rest : StoreStep}
    {tbl : SymTbl} {D : Nat → Bool} {hits : List Nat} {aGoal : FKey i64} {ρ : FEnv}
    {e₂ : Expr Val Cont rs}
    (h : StoreStepSpec tgt st allowNew Qend (.loadReuse slot rest) tbl D hits aGoal ρ e₂) :
    ∃ (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs),
      e₂ = .load t a k ∧
      StoreStepSpec tgt st allowNew Qend (.loadReuse slot rest) tbl D hits aGoal ρ
        (.load t a k) := by
  cases e₂ with | load t a k => exact ⟨t, a, k, rfl, h⟩ | _ => exact False.elim h

private theorem storeStepSpec_store_inv {rs jTs : List Ty} {tgt : TermTarget rs jTs} {st : Ty}
    {allowNew : Bool} {Qend : List Nat → SymTbl → Prop} {tail : StoreTail} {tbl : SymTbl}
    {D : Nat → Bool} {hits : List Nat} {aGoal : FKey i64} {ρ : FEnv} {e₂ : Expr Val Cont rs}
    (h : StoreStepSpec tgt st allowNew Qend (.store tail) tbl D hits aGoal ρ e₂) :
    ∃ (t : Ty) (v : Arg Val t) (a : Arg Val i64) (k : Expr Val Cont rs),
      e₂ = .store v a k ∧
      StoreStepSpec tgt st allowNew Qend (.store tail) tbl D hits aGoal ρ (.store v a k) := by
  cases e₂ with | store v a k => exact ⟨_, v, a, k, rfl, h⟩ | _ => exact False.elim h

private theorem internOp_elim (tbl : SymTbl)
    {M : ∀ {sig ts}, OpCode sig ts → Tup FKey sig → (Tup FKey ts × SymTbl) → Prop}
    (hcopy : ∀ t (k : FKey t), M (.copy t) (k, ()) ((k, ()), tbl))
    (hother : ∀ {sig ts} (code : OpCode sig ts) (args : Tup FKey sig),
      M code args (match findSymOp tbl.ops sig ts code args with
        | some res => (res, tbl)
        | none =>
          let res := freshFKeys ts tbl.vnNext
          (res, { tbl with vnNext := tbl.vnNext + ts.length,
                           ops := ⟨sig, ts, code, args, res⟩ :: tbl.ops }))) :
    ∀ {sig ts} (code : OpCode sig ts) (args : Tup FKey sig),
      M code args (tbl.internOp code args) := by
  intro sig ts code args
  cases code with
  | copy t => rcases args with ⟨k, ⟨⟩⟩; exact hcopy t k
  | _ => exact hother _ args

/-! ## Store-tail hoisting `WP` -/

private theorem hoistStoreTail_untaken_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) :
    ∀ (p : StoreTail) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
      {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreTailSpec tgt p e₂ → IGood ρ next G →
    {cont : Nat → Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ next' ρ' args₁ vs₂, next ≤ next' →
      (∀ {u} (k : FKey u), k.FLt next → k.fev ρ' = k.fev ρ) →
      IArgsGood ρ' next' args₁ vs₂ → wp Γ Q X (cont next' args₁) m) →
    wp Γ Q X (hoistStoreTail jTs p next e₁ cont) m := by
  intro p; induction p with
  | jump =>
    intro next ρ G D e₁ e₂ hwf hsp hG cont hcont
    obtain ⟨j, args₂, rfl, rfl⟩ := storeTailSpec_jump_inv hsp
    obtain ⟨j₁, args₁, rfl, _, hargs⟩ := wf_invR hwf
    rw [hoistStoreTail_jump_eq]
    exact hcont next ρ args₁ (vals args₂) (Nat.le_refl _) (fun _ _ => rfl)
      (IArgsGood.of_trel hG hargs)
  | ret =>
    intro next ρ G D e₁ e₂ hwf hsp hG cont hcont
    obtain ⟨rfl, vs₂, rfl, rfl⟩ := storeTailSpec_ret_inv hsp
    obtain ⟨vs₁, rfl, hvs⟩ := wf_invR hwf
    rw [hoistStoreTail_ret_eq]
    exact hcont next ρ vs₁ (vals vs₂) (Nat.le_refl _) (fun _ _ => rfl) (IArgsGood.of_trel hG hvs)
  | let_ rest ih =>
    intro next ρ G D e₁ e₂ hwf hsp hG cont hcont
    obtain ⟨ts, op₂, k₂, rfl, hsafe, hsp'⟩ := storeTailSpec_let_inv hsp
    obtain ⟨op₁, k₁, rfl, hop, hk⟩ := wf_invR hwf
    cases hop with
    | @mk _ _ code args₁ _ _ =>
      dsimp only [hoistStoreTail, wp, Op.wp]
      refine OpCode.wp_of_isSafeOp code hsafe (vals (tupIOut args₁)) fun r => ?_
      refine ih (next + _) (hk (freshIVals _ r next) r) (hsp' r) (hG.freshIVals r)
        fun next' ρ' args₁ vs₂ hle hev hargs' => ?_
      exact hcont next' ρ' args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
        (fun k hk => (hev k (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r hk)) hargs'

private theorem hoistStoreTail_taken_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mIn mOut : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) :
    ∀ (p : StoreTail) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
      {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreTailSpec tgt p e₂ → IGood ρ next G → wp Γ Q X e₂ mIn →
    {cont : Nat → Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ next' ρ' args₁ vs₂, next ≤ next' →
      (∀ {u} (k : FKey u), k.FLt next → k.fev ρ' = k.fev ρ) →
      IArgsGood ρ' next' args₁ vs₂ → tgt.wp Q vs₂ mIn → wp Γ Q X (cont next' args₁) mOut) →
    wp Γ Q X (hoistStoreTail jTs p next e₁ cont) mOut := by
  intro p; induction p with
  | jump =>
    intro next ρ G D e₁ e₂ hwf hsp hG hwp cont hcont
    obtain ⟨j, args₂, rfl, rfl⟩ := storeTailSpec_jump_inv hsp
    obtain ⟨j₁, args₁, rfl, _, hargs⟩ := wf_invR hwf
    rw [hoistStoreTail_jump_eq]; dsimp only [wp] at hwp
    exact hcont next ρ args₁ (vals args₂) (Nat.le_refl _) (fun _ _ => rfl)
      (IArgsGood.of_trel hG hargs) hwp
  | ret =>
    intro next ρ G D e₁ e₂ hwf hsp hG hwp cont hcont
    obtain ⟨rfl, vs₂, rfl, rfl⟩ := storeTailSpec_ret_inv hsp
    obtain ⟨vs₁, rfl, hvs⟩ := wf_invR hwf
    rw [hoistStoreTail_ret_eq]; dsimp only [wp] at hwp
    exact hcont next ρ vs₁ (vals vs₂) (Nat.le_refl _) (fun _ _ => rfl)
      (IArgsGood.of_trel hG hvs) hwp
  | let_ rest ih =>
    intro next ρ G D e₁ e₂ hwf hsp hG hwp cont hcont
    obtain ⟨ts, op₂, k₂, rfl, _, hsp'⟩ := storeTailSpec_let_inv hsp
    obtain ⟨op₁, k₁, rfl, hop, hk⟩ := wf_invR hwf
    cases hop with
    | @mk _ _ code _ args₂ hargs =>
      dsimp only [hoistStoreTail, wp, Op.wp] at hwp ⊢
      rw [TRel.iout_vals hG hargs]
      refine OpCode.wp_mono code (vals args₂) (fun r hr => ?_) hwp
      refine ih (next + _) (hk (freshIVals _ r next) r) (hsp' r) (hG.freshIVals r) hr
        fun next' ρ' args₁ vs₂ hle hev hargs' hj => ?_
      exact hcont next' ρ' args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
        (fun k hk => (hev k (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r hk))
        hargs' hj

/-! ## Symbolic table soundness (`SymTblOk`, `LoadsMatchSym`, `PartialTblOk`) -/

@[expose] def SymTblOk (m : Mem 64) (ρ : FEnv) (tbl : SymTbl) : Prop :=
  (∀ e ∈ tbl.ops, ∀ {P : Tup Val e.ts → Prop},
    OpCode.wp e.code (fKeysEval ρ e.args) P ↔ P (fKeysEval ρ e.res)) ∧
  (∀ l ∈ tbl.loads, loadVal m l.lt (l.addr.fev ρ) = some (ρ l.lt l.vn))

private theorem symTblOk_empty (m : Mem 64) (ρ : FEnv) (b : Nat) :
    SymTblOk m ρ ⟨b, [], []⟩ :=
  ⟨(fun _ h {_} => by cases h), (fun _ h => by cases h)⟩

private theorem symTblOk_congr {base : Nat} {m : Mem 64} {tbl : SymTbl} {ρ ρ' : FEnv}
    (hTwf : SymTblWf base tbl) (hOk : SymTblOk m ρ tbl)
    (heq : ∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) :
    SymTblOk m ρ' tbl := by
  refine ⟨fun e he {P} => ?_, fun l hl => ?_⟩
  · rcases hTwf.2.1 e he with ⟨s, hrs, _, hsle, _, hka⟩
    have hargsEq : fKeysEval ρ' e.args = fKeysEval ρ e.args :=
      fKeysEval_fupdTup heq (hka.le (Nat.le_trans (Nat.le_add_right s e.ts.length) hsle))
    have hresEq : fKeysEval ρ' e.res = fKeysEval ρ e.res :=
      fKeysEval_fupdTup heq (hrs ▸ (fKeysLt_freshFKeys e.ts s).le hsle)
    rw [hargsEq, hresEq]
    exact hOk.1 e he
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    have ⟨_, _, hvn, hla⟩ := hTwf.2.2.1 j l hj
    have ha : l.addr.fev ρ' = l.addr.fev ρ := heq l.addr (hla.le (Nat.le_of_lt hvn))
    have hv : ρ' l.lt l.vn = ρ l.lt l.vn := heq (.var l.vn) hvn
    rw [ha, hv]
    exact hOk.2 l hl

private theorem symTblOk_step_let {base : Nat} {m : Mem 64} {tbl : SymTbl} {ρ : FEnv}
    (hTwf : SymTblWf base tbl) (hOk : SymTblOk m ρ tbl)
    {sig ts : List Ty} (code : OpCode sig ts) (hs : isSafeOp code = true)
    (kArgs : Tup FKey sig) (hkLt : fKeysLt tbl.vnNext kArgs) (r₀ : Tup Val ts)
    (hiff : ∀ (P : Tup Val ts → Prop), OpCode.wp code (fKeysEval ρ kArgs) P ↔ P r₀) :
    ∃ ρ', (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) ∧
      fKeysEval ρ' (tbl.internOp code kArgs).1 = r₀ ∧
      SymTblOk m ρ' (tbl.internOp code kArgs).2 := by
  refine internOp_elim tbl
    (M := fun {sig ts} code kArgs res =>
      isSafeOp code = true → fKeysLt tbl.vnNext kArgs →
      ∀ (r₀ : Tup Val ts), (∀ P, OpCode.wp code (fKeysEval ρ kArgs) P ↔ P r₀) →
      ∃ ρ', (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) ∧
        fKeysEval ρ' res.1 = r₀ ∧ SymTblOk m ρ' res.2)
    (fun t k _ _ r₀ hiff =>
      ⟨ρ, fun _ _ => rfl, ((hiff (fun x => x = _)).1 rfl).symm, hOk⟩)
    (fun {sig ts} code kArgs _ hkLt r₀ hiff => ?_) code kArgs hs hkLt r₀ hiff
  cases hf : findSymOp tbl.ops sig ts code kArgs with
  | some res =>
    have hmem := findSymOp_mem tbl.ops sig ts code kArgs res hf
    have hres_eq : fKeysEval ρ res = r₀ :=
      ((hiff _).1 ((hOk.1 _ hmem (P := fun x => x = fKeysEval ρ res)).2 rfl)).symm
    exact ⟨ρ, fun _ _ => rfl, hres_eq, hOk⟩
  | none =>
    refine ⟨fupdTup ρ tbl.vnNext r₀, fun fk hfk => FKey.fev_fupdTup r₀ hfk,
      fKeysEval_freshFKeys ρ ts tbl.vnNext r₀, fun e he {P} => ?_, fun l hl => ?_⟩
    · cases he with
      | head =>
        dsimp only
        rw [fKeysEval_fupdTup (fun fk hfk => FKey.fev_fupdTup r₀ hfk) hkLt,
            fKeysEval_freshFKeys ρ ts tbl.vnNext r₀]
        exact hiff P
      | tail _ he' =>
        exact (symTblOk_congr hTwf hOk (fun fk hfk => FKey.fev_fupdTup r₀ hfk)).1 e he'
    · exact (symTblOk_congr hTwf hOk (fun fk hfk => FKey.fev_fupdTup r₀ hfk)).2 l hl

private theorem symTblOk_loadEmit {base : Nat} {m : Mem 64} {tbl : SymTbl} {ρ : FEnv}
    (hTwf : SymTblWf base tbl) (hOk : SymTblOk m ρ tbl)
    (t : Ty) (aKey : FKey i64) (haLt : aKey.FLt tbl.vnNext) (v : Val t)
    (hv : loadVal m t (aKey.fev ρ) = some v) :
    let entry : SymLoadEntry := ⟨tbl.loads.length, t, aKey, tbl.vnNext⟩
    let tbl' : SymTbl := { tbl with vnNext := tbl.vnNext + 1, loads := tbl.loads ++ [entry] }
    let ρ' := fupd ρ tbl.vnNext v
    (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) ∧
    ρ' t tbl.vnNext = v ∧
    SymTblOk m ρ' tbl' := by
  intro entry tbl' ρ'
  have hcongr := symTblOk_congr hTwf hOk
    (fun {u} fk hfk => FKey.fev_fupd (ρ := ρ) (b := tbl.vnNext) v hfk)
  refine ⟨fun {u} fk hfk => FKey.fev_fupd v hfk, by dsimp only [ρ']; exact fupd_eq ρ tbl.vnNext v,
    fun e he {P} => hcongr.1 e he, fun l hl => ?_⟩
  rcases List.mem_append.1 hl with hl | hl
  · exact hcongr.2 l hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    dsimp only [entry, ρ']
    rw [FKey.fev_fupd v haLt, fupd_eq]
    exact hv

@[expose] def LoadsMatchSym (ρh ρs : FEnv) (hn : Nat)
    (loads : List ((t : Ty) × IVal Val t)) (tblLoads : List SymLoadEntry) : Prop :=
  loads.length = tblLoads.length ∧
  ∀ (i : Nat) {t : Ty} {iv : IVal Val t} {sl : SymLoadEntry},
    loads[i]? = some ⟨t, iv⟩ → tblLoads[i]? = some sl →
    ∃ h : sl.lt = t, sl.slot = i ∧ iv.1 = .var (h ▸ ρs sl.lt sl.vn) ∧
      iv.2.fev ρh = (h ▸ ρs sl.lt sl.vn) ∧ iv.2.FLt hn

private theorem loadsMatchSym_empty (ρh ρs : FEnv) (hn : Nat) :
    LoadsMatchSym ρh ρs hn [] [] := by
  refine ⟨rfl, ?_⟩
  intro _ _ _ _ h1 _
  cases h1

private theorem loadsMatchSym_mono_h {ρh ρh' ρs : FEnv} {hn hn' : Nat}
    {loads : List ((t : Ty) × IVal Val t)} {tblLoads : List SymLoadEntry}
    (hle : hn ≤ hn') (heq : ∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh)
    (hL : LoadsMatchSym ρh ρs hn loads tblLoads) :
    LoadsMatchSym ρh' ρs hn' loads tblLoads := by
  refine ⟨hL.1, fun i {_} {_} {_} h1 h2 => ?_⟩
  rcases hL.2 i h1 h2 with ⟨h, hsl, hv1, hv2, hlt⟩
  exact ⟨h, hsl, hv1, (heq _ hlt).trans hv2, hlt.le hle⟩

private theorem loadsMatchSym_mono_s {base : Nat} {tbl : SymTbl} {ρh ρs ρs' : FEnv} {hn : Nat}
    {loads : List ((t : Ty) × IVal Val t)}
    (hTwf : SymTblWf base tbl)
    (heq : ∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρs' = fk.fev ρs)
    (hL : LoadsMatchSym ρh ρs hn loads tbl.loads) :
    LoadsMatchSym ρh ρs' hn loads tbl.loads := by
  refine ⟨hL.1, fun i {_} {_} {sl} h1 h2 => ?_⟩
  rcases hL.2 i h1 h2 with ⟨h, hsl, hv1, hv2, hlt⟩
  have hvn : sl.vn < tbl.vnNext := (hTwf.2.2.1 i sl h2).2.2.1
  have hveq : ρs' sl.lt sl.vn = ρs sl.lt sl.vn := heq (.var sl.vn) hvn
  refine ⟨h, hsl, ?_, ?_, hlt⟩
  · rw [hveq]; exact hv1
  · rw [hveq]; exact hv2

private theorem loadsMatchSym_append {ρh ρs : FEnv} {hn vn : Nat}
    {loads : List ((t : Ty) × IVal Val t)} {tblLoads : List SymLoadEntry}
    {t : Ty} (aKey : FKey i64) (v : Val t)
    (hL : LoadsMatchSym ρh ρs hn loads tblLoads)
    (ρh' ρs' : FEnv)
    (hEqH : ∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh)
    (hEqS : ∀ (sl : SymLoadEntry), sl ∈ tblLoads → ρs' sl.lt sl.vn = ρs sl.lt sl.vn)
    (hNewH : FKey.fev ρh' (.var (t := t) hn) = v) (hNewS : ρs' t vn = v) :
    LoadsMatchSym ρh' ρs' (hn + 1)
      (loads ++ [⟨t, (.var v, .var hn)⟩])
      (tblLoads ++ [⟨tblLoads.length, t, aKey, vn⟩]) := by
  refine ⟨by simp [hL.1], fun i t' iv sl h1 h2 => ?_⟩
  by_cases hi : i < loads.length
  · have hi2 : i < tblLoads.length := hL.1 ▸ hi
    rw [List.getElem?_append_left hi] at h1
    rw [List.getElem?_append_left hi2] at h2
    rcases hL.2 i h1 h2 with ⟨h, hsl, hv1, hv2, hlt⟩
    have hveq := hEqS sl (List.mem_of_getElem? h2)
    refine ⟨h, hsl, ?_, ?_, hlt.le (Nat.le_succ _)⟩
    · rw [hveq]; exact hv1
    · rw [hveq]; exact (hEqH _ hlt).trans hv2
  · have hi1 : loads.length ≤ i := Nat.le_of_not_lt hi
    have hi2 : tblLoads.length ≤ i := hL.1 ▸ hi1
    rw [List.getElem?_append_right hi1] at h1
    rw [List.getElem?_append_right hi2] at h2
    rw [hL.1] at h1
    cases hidx : i - tblLoads.length with
    | zero =>
      simp only [hidx, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      cases h1; cases h2
      refine ⟨rfl, (Nat.le_antisymm (Nat.le_of_sub_eq_zero hidx) hi2).symm, ?_, ?_,
        Nat.lt_succ_self _⟩
      · dsimp only; rw [hNewS]
      · dsimp only; rw [hNewS]; exact hNewH
    | succ k => simp [hidx] at h1

private theorem loadsMatchSym_lookup {ρh ρs : FEnv} {hn : Nat}
    {loads : List ((t : Ty) × IVal Val t)} {tblLoads : List SymLoadEntry}
    {slot : Nat} {sl : SymLoadEntry} {t : Ty}
    (hL : LoadsMatchSym ρh ρs hn loads tblLoads)
    (hsl : tblLoads[slot]? = some sl) (hlt : sl.lt = t) :
    ∃ (iv : IVal Val t),
      loads[slot]? = some ⟨t, iv⟩ ∧ iv.1 = .var (ρs t sl.vn) ∧
        iv.2.fev ρh = ρs t sl.vn ∧ iv.2.FLt hn := by
  have hslot : slot < tblLoads.length := (List.getElem?_eq_some_iff.1 hsl).1
  have hslot1 : slot < loads.length := hL.1 ▸ hslot
  cases hget : loads[slot]? with
  | none => exact absurd (List.getElem?_eq_none_iff.1 hget) (Nat.not_le_of_gt hslot1)
  | some p =>
    rcases p with ⟨t', iv⟩
    rcases hL.2 slot hget hsl with ⟨heq, _, hv1, hv2, hfl⟩
    have htt : t' = t := heq.symm.trans hlt
    subst htt
    subst hlt
    exact ⟨iv, rfl, hv1, hv2, hfl⟩

/-! ## Store-step hoisting `WP` (taken, untaken `E`, untaken `T`) -/

private theorem hoistStoreStep_taken_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) (st : Ty)
    (allowNew : Bool) (base : Nat) (Qend : List Nat → SymTbl → Prop) :
    ∀ (p : StoreStep) (hn : Nat) (loads : List ((t : Ty) × IVal Val t))
      (ρh ρs : FEnv) (tbl : SymTbl) (Dvn : Nat → Bool) (hits : List Nat) (aGoal : FKey i64)
      {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreStepSpec tgt st allowNew Qend p tbl Dvn hits aGoal ρs e₂ →
    SymTblWf base tbl → SymTblOk m ρs tbl → IGood ρh hn G →
    LoadsMatchSym ρh ρs hn loads tbl.loads →
    (∀ i, Dvn i = true → i < tbl.vnNext) → wp Γ Q X e₂ m →
    {cont : Nat → List ((t : Ty) × IVal Val t) → Arg (IVal Val) st → Arg (IVal Val) i64 →
      Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ hn' loads' ρh' ρs' tbl' hits' v₁ (v₂ : Val st) a₁ (a₂ : Arg Val i64) args₁ vs₂,
      hn ≤ hn' → tbl.vnNext ≤ tbl'.vnNext →
      (∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh) →
      (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρs' = fk.fev ρs) →
      SymTblWf base tbl' → SymTblOk m ρs' tbl' → Qend hits' tbl' →
      LoadsMatchSym ρh' ρs' hn' loads' tbl'.loads →
      IArgGood ρh' hn' v₁ v₂ → IArgGood ρh' hn' a₁ a₂.val →
      aGoal.fev ρs' = a₂.val → IArgsGood ρh' hn' args₁ vs₂ →
      tgt.wp Q vs₂ (storeMem m st a₂.val v₂) → storeOk m st a₂.val →
      wp Γ Q X (cont hn' loads' v₁ a₁ args₁) m) →
    wp Γ Q X (hoistStoreStep jTs st p hn loads e₁ cont) m := by
  intro p; induction p with
  | let_ rest ih =>
    intro hn loads ρh ρs tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hOk hG hL hDlt hwp cont hcont
    obtain ⟨ts, op₂, k₂, rfl, hsp⟩ := storeStepSpec_let_inv hsp
    obtain ⟨op₁, k₁, rfl, hop, hk⟩ := wf_invR hwf
    cases hop with
    | @mk _ _ code args₁ args₂ hargs =>
      rcases hsp with ⟨hsafe, kArgs, hkev, _, hkLt, hsp'⟩
      dsimp only [hoistStoreStep, wp, Op.wp] at hwp ⊢
      rw [TRel.iout_vals hG hargs]
      obtain ⟨r₀, hiff⟩ := OpCode.wp_isSafeOp_iff code hsafe (vals args₂)
      have hk_wp := (hiff _).1 hwp
      have hiff_k : ∀ P, OpCode.wp code (fKeysEval ρs kArgs) P ↔ P r₀ := fun P => by
        rw [hkev]; exact hiff P
      rcases symTblOk_step_let hTwf hOk code hsafe kArgs hkLt r₀ hiff_k with
        ⟨ρs', hsEq, hresEq, hOk'⟩
      have hInt := symTblWf_internOp hTwf code hsafe kArgs hkLt
      refine (hiff _).2 ?_
      have hDlt' : ∀ i, addKeys Dvn (tbl.internOp code kArgs).1 i = true →
          i < (tbl.internOp code kArgs).2.vnNext :=
        addKeys_disjoint_lt hInt.2.2.1 (fun i hi => Nat.lt_of_lt_of_le (hDlt i hi) hInt.2.1)
      have hsp_next := hsp' r₀ ρs' (fun fk hk => by
        cases fk with | imm _ => rfl | var v => exact hsEq _ (hDlt v hk)) hresEq
      refine ih (hn + _) loads (fupdTup ρh hn r₀) ρs' (tbl.internOp code kArgs).2
        (addKeys Dvn (tbl.internOp code kArgs).1) hits aGoal
        (hk (freshIVals _ r₀ hn) r₀) hsp_next hInt.1 hOk' (hG.freshIVals r₀)
        (loadsMatchSym_mono_h (Nat.le_add_right _ _)
          (fun fk hfk => FKey.fev_fupdTup r₀ hfk)
          (hInt.2.2.2.2 ▸ loadsMatchSym_mono_s hTwf hsEq hL))
        hDlt' hk_wp
        fun hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂ hleH hleS
          heqH heqS hTwf' hOk'' hQend hL'' hv ha haev hargs' htgt hstok => ?_
      exact hcont hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂
        (Nat.le_trans (Nat.le_add_right _ _) hleH) (Nat.le_trans hInt.2.1 hleS)
        (fun fk hk => (heqH fk (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r₀ hk))
        (fun fk hk => (heqS fk (hk.le hInt.2.1)).trans (hsEq fk hk))
        hTwf' hOk'' hQend hL'' hv ha haev hargs' htgt hstok
  | loadEmit rest ih =>
    intro hn loads ρh ρs tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hOk hG hL hDlt hwp cont hcont
    obtain ⟨t, a₂, k₂, rfl, hsp⟩ := storeStepSpec_loadEmit_inv hsp
    obtain ⟨a₁, k₁, rfl, ha, hk⟩ := wf_invR hwf
    rcases hsp with ⟨rfl, aKey, haev, _, haLt, _, hsp'⟩
    dsimp only [hoistStoreStep, wp] at hwp ⊢
    rcases hwp with ⟨v, hv, hk2⟩
    rw [argRel_iout_val hG ha]
    refine ⟨v, hv, ?_⟩
    have hv_sym : loadVal m t (aKey.fev ρs) = some v := by rw [haev]; exact hv
    rcases symTblOk_loadEmit hTwf hOk t aKey haLt v hv_sym with ⟨hsEq, _, hOk'⟩
    have hTwf1 := symTblWf_loadEmit hTwf t aKey haLt
    have hL' := loadsMatchSym_append aKey v hL (fupd ρh hn v) (fupd ρs tbl.vnNext v)
      (fun fk hfk => FKey.fev_fupd v hfk)
      (fun sl hsl => by
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hsl
        exact FKey.fev_fupd (ρ := ρs) (b := tbl.vnNext) (κ := .var sl.vn) v
          (hTwf.2.2.1 j sl hj).2.2.1)
      (by dsimp only [FKey.fev]; exact fupd_eq ρh hn v) (fupd_eq ρs tbl.vnNext v)
    have hDlt' : ∀ i, addVN Dvn tbl.vnNext i = true → i < tbl.vnNext + 1 := by
      intro i hi; simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with hi | rfl
      · exact Nat.lt_succ_of_lt (hDlt i hi)
      · exact Nat.lt_succ_self _
    have hsp_next := hsp' v (fupd ρs tbl.vnNext v)
      (fun fk hk => by cases fk with | imm _ => rfl | var w => exact hsEq _ (hDlt w hk))
      (fupd_eq ρs tbl.vnNext v)
    refine ih (hn + 1) (loads ++ [⟨t, (.var v, .var hn)⟩]) (fupd ρh hn v) (fupd ρs tbl.vnNext v) _
      (addVN Dvn tbl.vnNext) (tbl.loads.length :: hits) aGoal
      (hk (.var v, .var hn) v) hsp_next hTwf1 hOk' (hG.freshOne v) hL' hDlt' hk2
      fun hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂ hleH hleS
        heqH heqS hTwf' hOk'' hQend hL'' hv' ha' haev' hargs' htgt hstok => ?_
    exact hcont hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂
      (Nat.le_trans (Nat.le_succ _) hleH) (Nat.le_trans (Nat.le_succ _) hleS)
      (fun fk hk => (heqH fk (hk.le (Nat.le_succ _))).trans (FKey.fev_fupd v hk))
      (fun fk hk => (heqS fk (hk.le (Nat.le_succ _))).trans (hsEq fk hk))
      hTwf' hOk'' hQend hL'' hv' ha' haev' hargs' htgt hstok
  | loadReuse slot rest ih =>
    intro hn loads ρh ρs tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hOk hG hL hDlt hwp cont hcont
    obtain ⟨t, a₂, k₂, rfl, hsp⟩ := storeStepSpec_loadReuse_inv hsp
    obtain ⟨a₁, k₁, rfl, _, hk⟩ := wf_invR hwf
    rcases hsp with ⟨aKey, entry, haev, _, _, hfind, rfl, hsp'⟩
    dsimp only [wp] at hwp; rcases hwp with ⟨v, hv, hk2⟩
    have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
    have ⟨hsl, _, hvn, _⟩ := hTwf.2.2.1 j entry hj
    have hload_ok := hOk.2 entry hmem.1
    rw [hmem.2.1, hmem.2.2, haev] at hload_ok
    have hveq : v = ρs t entry.vn := Option.some.inj (hv.symm.trans hload_ok)
    rcases loadsMatchSym_lookup hL (hsl ▸ hj) hmem.2.1 with ⟨iv, hl_eq, hiv1, hiv2, hivlt⟩
    dsimp only [hoistStoreStep]; rw [hl_eq]; dsimp only
    cases hdec : tyDecEq t t with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      have hG' : IGood ρh hn (⟨t, iv, v⟩ :: G) := fun p hp => by
        cases hp with
        | head => exact ⟨by rw [hiv1, hveq]; rfl, hiv2.trans hveq.symm, hivlt⟩
        | tail _ hm => exact hG p hm
      have hDlt' : ∀ i, addVN Dvn entry.vn i = true → i < tbl.vnNext := by
        intro i hi; simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
        rcases hi with hi | rfl
        · exact hDlt i hi
        · exact hvn
      exact ih hn loads ρh ρs tbl (addVN Dvn entry.vn) _ aGoal (hk iv v)
        (hsp' v ρs (fun _ _ => rfl) hveq.symm) hTwf hOk hG' hL hDlt' hk2 hcont
  | store tail =>
    intro hn loads ρh ρs tbl _ _ aGoal G D e₁ e₂ hwf hsp hTwf hOk hG hL _ hwp cont hcont
    obtain ⟨t, v₂, a₂, k₂, rfl, hsp⟩ := storeStepSpec_store_inv hsp
    obtain ⟨v₁, a₁, k₁, rfl, hv, ha, hk⟩ := wf_invR hwf
    rcases hsp with ⟨hst, haev, _, hQend, htail⟩
    subst hst; dsimp only [hoistStoreStep]
    cases hdec : tyDecEq _ _ with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      dsimp only [wp] at hwp
      refine hoistStoreTail_taken_wp (mOut := m) tgt tail hn hk htail hG hwp.2
        fun hn' ρh' args₁ vs₂ hle hev hargs' htgt => ?_
      exact hcont hn' loads ρh' ρs tbl _ _ _ _ _ args₁ vs₂ hle (Nat.le_refl _) hev
        (fun _ _ => rfl) hTwf hOk hQend (loadsMatchSym_mono_h hle hev hL)
        (iargGood_mono hle hev (iargGood_of_argRel hG hv))
        (iargGood_mono hle hev (iargGood_of_argRel hG ha)) haev hargs' htgt hwp.1

private theorem hoistStoreStep_untaken_E_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) (st : Ty)
    (base : Nat) (Qend : List Nat → SymTbl → Prop) :
    ∀ (p : StoreStep) (hn : Nat) (loads : List ((t : Ty) × IVal Val t))
      (ρh ρs : FEnv) (tbl : SymTbl) (Dvn : Nat → Bool) (hits : List Nat) (aGoal : FKey i64)
      {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreStepSpec tgt st false Qend p tbl Dvn hits aGoal ρs e₂ →
    SymTblWf base tbl → SymTblOk m ρs tbl → IGood ρh hn G →
    LoadsMatchSym ρh ρs hn loads tbl.loads → (∀ i, Dvn i = true → i < tbl.vnNext) →
    {cont : Nat → List ((t : Ty) × IVal Val t) → Arg (IVal Val) st → Arg (IVal Val) i64 →
      Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ hn' ρh' v₁ (v₂ : Val st) (a₁ : Arg (IVal Val) i64) args₁ vs₂,
      hn ≤ hn' → (∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh) →
      IArgGood ρh' hn' v₁ v₂ → IArgsGood ρh' hn' args₁ vs₂ →
      wp Γ Q X (cont hn' loads v₁ a₁ args₁) m) →
    wp Γ Q X (hoistStoreStep jTs st p hn loads e₁ cont) m := by
  intro p; induction p with
  | let_ rest ih =>
    intro hn loads ρh ρs tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hOk hG hL hDlt cont hcont
    obtain ⟨ts, op₂, k₂, rfl, hsp⟩ := storeStepSpec_let_inv hsp
    obtain ⟨op₁, k₁, rfl, hop, hk⟩ := wf_invR hwf
    cases hop with
    | @mk _ _ code args₁ args₂ hargs =>
      rcases hsp with ⟨hsafe, kArgs, hkev, _, hkLt, hsp'⟩
      dsimp only [hoistStoreStep, wp, Op.wp]; rw [TRel.iout_vals hG hargs]
      obtain ⟨r₀, hiff⟩ := OpCode.wp_isSafeOp_iff code hsafe (vals args₂)
      have hiff_k : ∀ P, OpCode.wp code (fKeysEval ρs kArgs) P ↔ P r₀ := fun P => by
        rw [hkev]; exact hiff P
      rcases symTblOk_step_let hTwf hOk code hsafe kArgs hkLt r₀ hiff_k with
        ⟨ρs', hsEq, hresEq, hOk'⟩
      have hInt := symTblWf_internOp hTwf code hsafe kArgs hkLt
      refine (hiff _).2 ?_
      have hDlt' : ∀ i, addKeys Dvn (tbl.internOp code kArgs).1 i = true →
          i < (tbl.internOp code kArgs).2.vnNext :=
        addKeys_disjoint_lt hInt.2.2.1 (fun i hi => Nat.lt_of_lt_of_le (hDlt i hi) hInt.2.1)
      have hsp_next := hsp' r₀ ρs' (fun fk hk => by
        cases fk with | imm _ => rfl | var w => exact hsEq _ (hDlt w hk)) hresEq
      refine ih (hn + _) loads (fupdTup ρh hn r₀) ρs' (tbl.internOp code kArgs).2
        (addKeys Dvn (tbl.internOp code kArgs).1) hits aGoal
        (hk (freshIVals _ r₀ hn) r₀) hsp_next hInt.1 hOk' (hG.freshIVals r₀)
        (loadsMatchSym_mono_h (Nat.le_add_right _ _)
          (fun fk hfk => FKey.fev_fupdTup r₀ hfk)
          (hInt.2.2.2.2 ▸ loadsMatchSym_mono_s hTwf hsEq hL))
        hDlt' fun hn' ρh' v₁ v₂ a₁ args₁ vs₂ hle hev hv hargs' => ?_
      exact hcont hn' ρh' v₁ v₂ a₁ args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
        (fun fk hk => (hev fk (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r₀ hk))
        hv hargs'
  | loadEmit _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hsp _ _ _ _ _ _ _
    obtain ⟨_, _, _, rfl, hsp⟩ := storeStepSpec_loadEmit_inv hsp
    exact False.elim (Bool.false_ne_true hsp.1)
  | loadReuse slot rest ih =>
    intro hn loads ρh ρs tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hOk hG hL hDlt cont hcont
    obtain ⟨t, a₂, k₂, rfl, hsp⟩ := storeStepSpec_loadReuse_inv hsp
    obtain ⟨a₁, k₁, rfl, _, hk⟩ := wf_invR hwf
    rcases hsp with ⟨aKey, entry, _, _, _, hfind, rfl, hsp'⟩
    have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
    have ⟨hsl, _, hvn, _⟩ := hTwf.2.2.1 j entry hj
    rcases loadsMatchSym_lookup hL (hsl ▸ hj) hmem.2.1 with ⟨iv, hl_eq, hiv1, hiv2, hivlt⟩
    dsimp only [hoistStoreStep]; rw [hl_eq]; dsimp only
    cases hdec : tyDecEq t t with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      have hG' : IGood ρh hn (⟨t, iv, ρs t entry.vn⟩ :: G) := fun p hp => by
        cases hp with
        | head => exact ⟨by rw [hiv1]; rfl, hiv2, hivlt⟩
        | tail _ hm => exact hG p hm
      have hDlt' : ∀ i, addVN Dvn entry.vn i = true → i < tbl.vnNext := by
        intro i hi; simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
        rcases hi with hi | rfl
        · exact hDlt i hi
        · exact hvn
      exact ih hn loads ρh ρs tbl (addVN Dvn entry.vn) _ aGoal (hk iv (ρs t entry.vn))
        (hsp' (ρs t entry.vn) ρs (fun _ _ => rfl) rfl) hTwf hOk hG' hL hDlt' hcont
  | store tail =>
    intro hn loads ρh ρs tbl _ _ _ G D e₁ e₂ hwf hsp _ _ hG _ _ cont hcont
    obtain ⟨t, v₂, a₂, k₂, rfl, hsp⟩ := storeStepSpec_store_inv hsp
    obtain ⟨v₁, a₁, k₁, rfl, hv, _, hk⟩ := wf_invR hwf
    rcases hsp with ⟨hst, _, _, _, htail⟩
    subst hst; dsimp only [hoistStoreStep]
    cases hdec : tyDecEq _ _ with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      refine hoistStoreTail_untaken_wp tgt tail hn hk htail hG
        fun hn' ρh' args₁ vs₂ hle hev hargs' => ?_
      exact hcont hn' ρh' _ _ _ args₁ vs₂ hle hev
        (iargGood_mono hle hev (iargGood_of_argRel hG hv)) hargs'

@[expose] def PartialTblOk (m : Mem 64) (D : Nat → Bool) (ρ : FEnv) (tbl : SymTbl) : Prop :=
  (∀ e ∈ tbl.ops, fKeysIn D e.res →
    fKeysIn D e.args ∧
    ∀ {P : Tup Val e.ts → Prop}, OpCode.wp e.code (fKeysEval ρ e.args) P ↔ P (fKeysEval ρ e.res)) ∧
  (∀ l ∈ tbl.loads, D l.vn = true →
    KeyIn D l.addr ∧ loadVal m l.lt (l.addr.fev ρ) = some (ρ l.lt l.vn))

@[expose] def DAtom (ops : List SymOpEntry) (D : Nat → Bool) : Prop :=
  ∀ e ∈ ops, ∀ s, e.res = freshFKeys e.ts s →
    (∀ i, s ≤ i → i < s + e.ts.length → D i = true) ∨
    (∀ i, s ≤ i → i < s + e.ts.length → D i = false)

private theorem not_fKeysIn_freshFKeys_of_lt (base : Nat) :
    (ts : List Ty) → ts ≠ [] → ∀ s, base ≤ s →
    ¬ fKeysIn (fun i => decide (i < base)) (freshFKeys ts s) := by
  intro ts hne s hbs hIn
  cases ts with
  | nil => exact absurd rfl hne
  | cons _ _ =>
    dsimp only [fKeysIn, freshFKeys, KeyIn] at hIn
    exact Nat.not_lt_of_ge hbs (of_decide_eq_true hIn.1)

private theorem partialTblOk_of_symTblWf_base (m : Mem 64) (ρ : FEnv) {base : Nat}
    {tbl : SymTbl} (hTwf : SymTblWf base tbl) :
    PartialTblOk m (fun i => decide (i < base)) ρ tbl ∧
    DAtom tbl.ops (fun i => decide (i < base)) := by
  have hallF : ∀ e ∈ tbl.ops, ∀ s, e.res = freshFKeys e.ts s →
      ∀ i, s ≤ i → i < s + e.ts.length → decide (i < base) = false := by
    intro e he s hrs i hi1 _
    rcases hTwf.2.1 e he with ⟨s', hrs', hbs, _, hsafe, _⟩
    have hpos := isSafeOp_ts_pos e.code hsafe
    rcases freshFKeys_start_eq (hrs.symm.trans hrs') with hnil | rfl
    · rw [hnil] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    · exact decide_eq_false (Nat.not_lt_of_ge (Nat.le_trans hbs hi1))
  refine ⟨⟨fun e he hIn => ?_, fun l hl hIn => ?_⟩, fun e he s hrs => Or.inr (hallF e he s hrs)⟩
  · rcases hTwf.2.1 e he with ⟨s, hrs, hbs, _, hsafe, _⟩
    have hpos := isSafeOp_ts_pos e.code hsafe
    have hne : e.ts ≠ [] := by intro hnil; rw [hnil] at hpos; cases hpos
    rw [hrs] at hIn
    exact absurd hIn (not_fKeysIn_freshFKeys_of_lt base e.ts hne s hbs)
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    exact absurd (of_decide_eq_true hIn) (Nat.not_lt_of_ge (hTwf.2.2.1 j l hj).2.1)

private theorem dAtom_mono_eq {ops : List SymOpEntry} {D₁ D₂ : Nat → Bool}
    (heq : ∀ i, D₂ i = D₁ i) (hA : DAtom ops D₁) : DAtom ops D₂ := by
  intro e he s hrs
  rcases hA e he s hrs with hT | hF
  · exact Or.inl fun i h1 h2 => (heq i).symm ▸ hT i h1 h2
  · exact Or.inr fun i h1 h2 => (heq i).symm ▸ hF i h1 h2

private theorem partialTblOk_mono_eq {m : Mem 64} {D₁ D₂ : Nat → Bool} {ρ : FEnv}
    {tbl : SymTbl} (heq : ∀ i, D₂ i = D₁ i) (hOk : PartialTblOk m D₁ ρ tbl) :
    PartialTblOk m D₂ ρ tbl := by
  have hsub1 : ∀ i, D₂ i = true → D₁ i = true := fun i h => by rw [← heq i]; exact h
  have hsub2 : ∀ i, D₁ i = true → D₂ i = true := fun i h => by rw [heq i]; exact h
  refine ⟨fun e he hIn => ?_, fun l hl hIn => ?_⟩
  · rcases hOk.1 e he (fKeysIn_mono hsub1 hIn) with ⟨h1, h2⟩
    exact ⟨fKeysIn_mono hsub2 h1, h2⟩
  · rcases hOk.2 l hl (hsub1 l.vn hIn) with ⟨h1, h2⟩
    exact ⟨keyIn_mono hsub2 h1, h2⟩

private theorem symTblWf_res_eq_or_disjoint {base : Nat} {tbl : SymTbl}
    (hTwf : SymTblWf base tbl)
    {e₁ e₂ : SymOpEntry} (he₁ : e₁ ∈ tbl.ops) (he₂ : e₂ ∈ tbl.ops)
    {s₁ s₂ : Nat} (hrs₁ : e₁.res = freshFKeys e₁.ts s₁)
    (hrs₂ : e₂.res = freshFKeys e₂.ts s₂) :
    e₁ = e₂ ∧ s₁ = s₂ ∨ (s₁ + e₁.ts.length ≤ s₂ ∨ s₂ + e₂.ts.length ≤ s₁) := by
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_getElem?.1 he₁
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_getElem?.1 he₂
  by_cases h : i₁ = i₂
  · subst h; rw [hi₁] at hi₂; cases Option.some.inj hi₂
    rcases hTwf.2.1 e₁ he₁ with ⟨_, _, _, _, hsafe, _⟩
    have hpos := isSafeOp_ts_pos e₁.code hsafe
    rcases freshFKeys_start_eq (hrs₁.symm.trans hrs₂) with hnil | rfl
    · rw [hnil] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact Or.inr (Or.inr (hTwf.2.2.2.1 i₁ i₂ e₁ e₂ hlt hi₁ hi₂ s₁ s₂ hrs₁ hrs₂))
    · exact Or.inr (Or.inl (hTwf.2.2.2.1 i₂ i₁ e₂ e₁ hgt hi₂ hi₁ s₂ s₁ hrs₂ hrs₁))

private theorem not_in_range_of_disj {x s len : Nat} (h : x < s ∨ s + len ≤ x) :
    ¬ (s ≤ x ∧ x < s + len) := fun ⟨h1, h2⟩ =>
  h.elim (Nat.not_lt_of_ge h1) (Nat.not_lt_of_ge · h2)

private theorem not_range_bool {i s len : Nat} (h : i < s ∨ s + len ≤ i) :
    (decide (s ≤ i) && decide (i < s + len)) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact h.elim (fun h1 => Or.inl (Nat.not_le_of_gt h1)) (fun h2 => Or.inr (Nat.not_lt_of_ge h2))

private theorem partialTblOk_let_step {m : Mem 64} {base : Nat} {tbl : SymTbl}
    {D : Nat → Bool} {ρ : FEnv} (hTwf : SymTblWf base tbl) (hOk : PartialTblOk m D ρ tbl)
    (hDlt : ∀ i, D i = true → i < tbl.vnNext) (hAtom : DAtom tbl.ops D)
    {sig ts : List Ty} (code : OpCode sig ts) (hs : isSafeOp code = true)
    (kArgs : Tup FKey sig) (hkIn : fKeysIn D kArgs) (hkLt : fKeysLt tbl.vnNext kArgs)
    (r₀ : Tup Val ts)
    (hiff : ∀ (P : Tup Val ts → Prop), OpCode.wp code (fKeysEval ρ kArgs) P ↔ P r₀) :
    let (resKeys, tbl1) := tbl.internOp code kArgs
    let D' := addKeys D resKeys
    ∃ ρ₁, (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ) ∧
      fKeysEval ρ₁ resKeys = r₀ ∧ PartialTblOk m D' ρ₁ tbl1 ∧ DAtom tbl1.ops D' := by
  refine internOp_elim tbl
    (M := fun {sig ts} code kArgs res =>
      isSafeOp code = true → fKeysIn D kArgs → fKeysLt tbl.vnNext kArgs →
      ∀ (r₀ : Tup Val ts), (∀ P, OpCode.wp code (fKeysEval ρ kArgs) P ↔ P r₀) →
      ∃ ρ₁, (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ) ∧
        fKeysEval ρ₁ res.1 = r₀ ∧
        PartialTblOk m (addKeys D res.1) ρ₁ res.2 ∧ DAtom res.2.ops (addKeys D res.1))
    (fun t k _ hkIn _ r₀ hiff =>
      have hD_eq := addKeys_eq_of_fKeysIn hkIn
      ⟨ρ, fun _ _ => rfl, ((hiff (fun x => x = _)).1 rfl).symm,
        partialTblOk_mono_eq hD_eq hOk, dAtom_mono_eq hD_eq hAtom⟩)
    (fun {sig ts} code kArgs hs hkIn hkLt r₀ hiff => ?_) code kArgs hs hkIn hkLt r₀ hiff
  cases hf : findSymOp tbl.ops sig ts code kArgs with
  | some res =>
    have hmem := findSymOp_mem tbl.ops sig ts code kArgs res hf
    rcases hTwf.2.1 _ hmem with ⟨s, hrs, _, _, _, _⟩
    dsimp only at hrs
    have hAddSpec : ∀ i, addKeys D res i =
        (D i || (decide (s ≤ i) && decide (i < s + ts.length))) :=
      fun i => by rw [hrs]; exact addKeys_freshFKeys_spec ts D s i
    rcases hAtom _ hmem s hrs with hAllT | hAllF
    · have hIn : fKeysIn D res := hrs ▸ fKeysIn_freshFKeys_of_all ts s hAllT
      have hD_eq := addKeys_eq_of_fKeysIn hIn
      rcases hOk.1 _ hmem hIn with ⟨_, hOkE⟩
      have heq : fKeysEval ρ res = r₀ :=
        ((hiff _).1 ((hOkE (P := fun x => x = fKeysEval ρ res)).2 rfl)).symm
      exact ⟨ρ, fun _ _ => rfl, heq, partialTblOk_mono_eq hD_eq hOk, dAtom_mono_eq hD_eq hAtom⟩
    · let ρ₁ := fupdTup ρ s r₀
      have hfev1 : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ :=
        fev_fupdTup_of_disjoint s r₀ hAllF
      have hres1 : fKeysEval ρ₁ res = r₀ := by rw [hrs]; exact fKeysEval_freshFKeys ρ ts s r₀
      have hkArgs1 : fKeysEval ρ₁ kArgs = fKeysEval ρ kArgs := fKeysEval_congr_in hfev1 hkIn
      refine ⟨ρ₁, hfev1, hres1, ⟨fun e' he' hIn' => ?_, fun l hl hIn' => ?_⟩, ?_⟩
      · rcases hTwf.2.1 e' he' with ⟨s', hrs', _, _, _, _⟩
        rcases symTblWf_res_eq_or_disjoint hTwf he' hmem hrs' hrs with ⟨rfl, rfl⟩ | hdisj'
        · refine ⟨fKeysIn_mono (addKeys_sub D res) hkIn, fun {P} => ?_⟩
          dsimp only; rw [hkArgs1, hres1]; exact hiff P
        · have hIn0 : fKeysIn D e'.res :=
            hrs' ▸ fKeysIn_freshFKeys_addKeys_disjoint e'.ts s' hdisj' (hrs ▸ hrs' ▸ hIn')
          rcases hOk.1 e' he' hIn0 with ⟨hargs0, hwp0⟩
          refine ⟨fKeysIn_mono (addKeys_sub D res) hargs0, fun {P} => ?_⟩
          rw [fKeysEval_congr_in hfev1 hargs0, fKeysEval_congr_in hfev1 hIn0]; exact hwp0
      · have hdisj_l := hTwf.2.2.2.2.1 _ hmem l hl s hrs
        dsimp only at hdisj_l
        have hIn0 : D l.vn = true := by
          rw [hAddSpec] at hIn'
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIn'
          exact hIn'.resolve_right (not_in_range_of_disj hdisj_l)
        rcases hOk.2 l hl hIn0 with ⟨ha0, hld0⟩
        refine ⟨keyIn_mono (addKeys_sub D res) ha0, ?_⟩
        rw [hfev1 l.addr ha0, show ρ₁ l.lt l.vn = ρ l.lt l.vn from hfev1 (.var l.vn) hIn0]
        exact hld0
      · intro e' he' s' hrs'
        rcases symTblWf_res_eq_or_disjoint hTwf he' hmem hrs' hrs with ⟨rfl, rfl⟩ | hdisj'
        · left; intro i h1 h2; rw [hAddSpec]; simp [h1, h2]
        · dsimp only at hdisj'
          rcases hAtom e' he' s' hrs' with hT | hF
          · left; intro i h1 h2; exact addKeys_sub D res i (hT i h1 h2)
          · right; intro i h1 h2
            have hnot' : (decide (s ≤ i) && decide (i < s + ts.length)) = false :=
              not_range_bool (hdisj'.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h2 h))
                (fun h => Or.inr (Nat.le_trans h h1)))
            rw [hAddSpec, hF i h1 h2, hnot']; rfl
  | none =>
    let res := freshFKeys ts tbl.vnNext
    let ρ₁ := fupdTup ρ tbl.vnNext r₀
    have hdisj : ∀ i, tbl.vnNext ≤ i → i < tbl.vnNext + ts.length → D i = false :=
      fun i h1 _ => Bool.eq_false_iff.2 fun ht => Nat.not_lt_of_ge h1 (hDlt i ht)
    have hfev1 : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ :=
      fev_fupdTup_of_disjoint tbl.vnNext r₀ hdisj
    have hfev_lt : ∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ₁ = fk.fev ρ :=
      fun fk hfk => FKey.fev_fupdTup r₀ hfk
    have hAddSpec : ∀ i, addKeys D res i =
        (D i || (decide (tbl.vnNext ≤ i) && decide (i < tbl.vnNext + ts.length))) :=
      fun i => addKeys_freshFKeys_spec ts D tbl.vnNext i
    refine ⟨ρ₁, hfev1, fKeysEval_freshFKeys ρ ts tbl.vnNext r₀, ⟨fun e' he' hIn' => ?_,
        fun l hl hIn' => ?_⟩, ?_⟩
    · cases he' with
      | head =>
        refine ⟨fKeysIn_mono (addKeys_sub D res) hkIn, fun {P} => ?_⟩
        dsimp only
        rw [fKeysEval_fupdTup hfev_lt hkLt, fKeysEval_freshFKeys ρ ts tbl.vnNext r₀]
        exact hiff P
      | tail _ he' =>
        rcases hTwf.2.1 e' he' with ⟨s', hrs', _, hsle', _, hka'⟩
        have hIn0 : fKeysIn D e'.res :=
          hrs' ▸ fKeysIn_freshFKeys_addKeys_disjoint e'.ts s' (Or.inl hsle') (hrs' ▸ hIn')
        rcases hOk.1 e' he' hIn0 with ⟨hargs0, hwp0⟩
        refine ⟨fKeysIn_mono (addKeys_sub D res) hargs0, fun {P} => ?_⟩
        rw [fKeysEval_fupdTup hfev_lt
              (hka'.le (Nat.le_trans (Nat.le_add_right s' e'.ts.length) hsle')),
            fKeysEval_fupdTup hfev_lt (hrs' ▸ (fKeysLt_freshFKeys e'.ts s').le hsle')]
        exact hwp0
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      have hvn := (hTwf.2.2.1 j l hj).2.2.1
      have hIn0 : D l.vn = true := by
        rw [hAddSpec] at hIn'
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIn'
        exact hIn'.resolve_right (not_in_range_of_disj (Or.inl hvn))
      rcases hOk.2 l hl hIn0 with ⟨ha0, hld0⟩
      refine ⟨keyIn_mono (addKeys_sub D res) ha0, ?_⟩
      rw [hfev1 l.addr ha0, show ρ₁ l.lt l.vn = ρ l.lt l.vn from hfev_lt (.var l.vn) hvn]
      exact hld0
    · intro e' he' s' hrs'
      cases he' with
      | head =>
        dsimp only at hrs'
        have hpos := isSafeOp_ts_pos code hs
        rcases freshFKeys_start_eq hrs' with hnil | rfl
        · rw [hnil] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
        · left; intro i h1 h2; rw [hAddSpec]; simp [h1, h2]
      | tail _ he' =>
        rcases hTwf.2.1 e' he' with ⟨s₂, hrs₂, _, hsle₂, hsafe₂, _⟩
        have hpos₂ := isSafeOp_ts_pos e'.code hsafe₂
        rcases freshFKeys_start_eq (hrs'.symm.trans hrs₂) with hnil | rfl
        · rw [hnil] at hpos₂; exact absurd hpos₂ (Nat.lt_irrefl 0)
        · rcases hAtom e' he' s' hrs' with hT | hF
          · left; intro i h1 h2; exact addKeys_sub D res i (hT i h1 h2)
          · right; intro i h1 h2
            rw [hAddSpec, hF i h1 h2, not_range_bool (Or.inl (Nat.lt_of_lt_of_le h2 hsle₂))]; rfl

private theorem partialTblOk_loadReuse_step {m : Mem 64} {base : Nat} {tbl : SymTbl}
    {D : Nat → Bool} {ρ : FEnv} (hTwf : SymTblWf base tbl) (hOk : PartialTblOk m D ρ tbl)
    (hDlt : ∀ i, D i = true → i < tbl.vnNext) (hAtom : DAtom tbl.ops D)
    {t : Ty} (aKey : FKey i64) (haIn : KeyIn D aKey) {aVal : Val i64} (haev : aKey.fev ρ = aVal)
    (entry : SymLoadEntry) (hmem : entry ∈ tbl.loads) (het : entry.lt = t)
    (haddr : entry.addr = aKey) (v : Val t)
    (hv : loadVal m t aVal = some v) :
    ∃ ρ₁, (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ) ∧
      ρ₁ t entry.vn = v ∧ PartialTblOk m (addVN D entry.vn) ρ₁ tbl ∧
      (∀ i, addVN D entry.vn i = true → i < tbl.vnNext) ∧ DAtom tbl.ops (addVN D entry.vn) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
  have hvn := (hTwf.2.2.1 j entry hj).2.2.1
  by_cases hDvn : D entry.vn = true
  · have hld := (hOk.2 entry hmem hDvn).2
    rw [haddr, het, haev] at hld
    have hveq : v = ρ t entry.vn := Option.some.inj (hv.symm.trans hld)
    have hD_eq : ∀ i, addVN D entry.vn i = D i := by
      intro i
      by_cases heq : i = entry.vn
      · subst heq; simp [addVN, hDvn]
      · simp [addVN, heq]
    exact ⟨ρ, fun _ _ => rfl, hveq.symm, partialTblOk_mono_eq hD_eq hOk,
      fun i hi => hDlt i (by rw [← hD_eq i]; exact hi), dAtom_mono_eq hD_eq hAtom⟩
  · have hnot : D entry.vn = false := Bool.eq_false_iff.2 hDvn
    let ρ₁ := fupd ρ entry.vn v
    have hfev1 : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ :=
      fev_fupd_of_not_in entry.vn v hnot
    refine ⟨ρ₁, hfev1, by dsimp only [ρ₁]; exact fupd_eq ρ entry.vn v,
        ⟨fun e he hIn => ?_, fun l hl hIn => ?_⟩, ?_, ?_⟩
    · rcases hTwf.2.1 e he with ⟨s, hrs, _, _, _, _⟩
      have hdisj := hTwf.2.2.2.2.1 e he entry hmem s hrs
      have hIn0 : fKeysIn D e.res := hrs ▸ fKeysIn_freshFKeys_addVN e.ts s hdisj (hrs ▸ hIn)
      rcases hOk.1 e he hIn0 with ⟨hargs0, hwp0⟩
      refine ⟨fKeysIn_mono (addVN_sub D entry.vn) hargs0, fun {P} => ?_⟩
      rw [fKeysEval_congr_in hfev1 hargs0, fKeysEval_congr_in hfev1 hIn0]; exact hwp0
    · by_cases hvnEq : l.vn = entry.vn
      · obtain ⟨jl, hjl⟩ := List.mem_iff_getElem?.1 hl
        if hjeq : jl = j then
          subst hjeq; rw [hj] at hjl; cases Option.some.inj hjl
          refine ⟨keyIn_mono (addVN_sub D entry.vn) (haddr ▸ haIn), ?_⟩
          dsimp only [ρ₁]
          rw [het, haddr, hfev1 aKey haIn, haev, fupd_eq]
          exact hv
        else
          exact absurd hvnEq (hTwf.2.2.2.2.2 jl j l entry hjeq hjl hj)
      · have hIn0 : D l.vn = true := by
          simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hIn
          exact hIn.resolve_right hvnEq
        rcases hOk.2 l hl hIn0 with ⟨ha0, hld0⟩
        refine ⟨keyIn_mono (addVN_sub D entry.vn) ha0, ?_⟩
        have hveq : ρ₁ l.lt l.vn = ρ l.lt l.vn := fupd_ne ρ v hvnEq
        rw [hfev1 l.addr ha0, hveq]
        exact hld0
    · intro i hi
      simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with hi | rfl
      · exact hDlt i hi
      · exact hvn
    · intro e he s hrs
      have hdisj := hTwf.2.2.2.2.1 e he entry hmem s hrs
      rcases hAtom e he s hrs with hT | hF
      · left; intro i h1 h2; exact addVN_sub D entry.vn i (hT i h1 h2)
      · right; intro i h1 h2
        have hne : i ≠ entry.vn :=
          hdisj.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h h1))
            (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 h))
        simp [addVN, hF i h1 h2, hne]

private theorem storeArmE_extract_taken {Γ : Env} {rs jTs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {tgt : TermTarget rs jTs} (st : Ty) (base : Nat)
    (Qend : List Nat → SymTbl → Prop) (aGoal : FKey i64) :
    ∀ (p : StoreStep) {tbl : SymTbl} {D : Nat → Bool} {hits : List Nat} {ρ : FEnv}
      {e₂ : Expr Val Cont rs},
    StoreStepSpec tgt st false Qend p tbl D hits aGoal ρ e₂ →
    SymTblWf base tbl → PartialTblOk m D ρ tbl →
    (∀ i, D i = true → i < tbl.vnNext) → DAtom tbl.ops D →
    (∀ l ∈ tbl.loads, l.slot ∈ hits → D l.vn = true) → wp Γ Q X e₂ m →
    ∃ (D' : Nat → Bool) (ρ' : FEnv) (tbl' : SymTbl) (hits' : List Nat),
      (∀ i, D i = true → D' i = true) ∧
      (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ' = fk.fev ρ) ∧
      SymTblWf base tbl' ∧ tbl.vnNext ≤ tbl'.vnNext ∧ tbl'.loads = tbl.loads ∧
      (∀ e ∈ tbl.ops, e ∈ tbl'.ops) ∧
      PartialTblOk m D' ρ' tbl' ∧ DAtom tbl'.ops D' ∧
      (∀ l ∈ tbl'.loads, l.slot ∈ hits' → D' l.vn = true) ∧
      Qend hits' tbl' ∧ KeyIn D' aGoal := by
  intro p; induction p with
  | let_ rest ih =>
    intro tbl D hits ρ e₂ hsp hTwf hOk hDlt hAtom hHits hwp
    obtain ⟨ts, op, k, rfl, hsp⟩ := storeStepSpec_let_inv hsp
    rcases hsp with ⟨hsafe, kArgs, hkev, hkIn, hkLt, hsp'⟩
    dsimp only [wp, Op.wp] at hwp
    obtain ⟨r₀, hiff⟩ := OpCode.wp_isSafeOp_iff op.code hsafe (vals op.args)
    have hk_wp := (hiff _).1 hwp
    have hiff_k : ∀ P, OpCode.wp op.code (fKeysEval ρ kArgs) P ↔ P r₀ := fun P => by
      rw [hkev]; exact hiff P
    have hInt := symTblWf_internOp hTwf op.code hsafe kArgs hkLt
    rcases partialTblOk_let_step hTwf hOk hDlt hAtom op.code hsafe kArgs hkIn hkLt r₀ hiff_k
      with ⟨ρ₁, hfev1, hres1, hOk1, hAtom1⟩
    have hDlt1 : ∀ i, addKeys D (tbl.internOp op.code kArgs).1 i = true →
        i < (tbl.internOp op.code kArgs).2.vnNext :=
      addKeys_disjoint_lt hInt.2.2.1 (fun i hi => Nat.lt_of_lt_of_le (hDlt i hi) hInt.2.1)
    have hHits1 : ∀ l ∈ (tbl.internOp op.code kArgs).2.loads, l.slot ∈ hits →
        addKeys D (tbl.internOp op.code kArgs).1 l.vn = true :=
      fun l hl hm => addKeys_sub D _ l.vn (hHits l (hInt.2.2.2.2 ▸ hl) hm)
    rcases ih (hsp' r₀ ρ₁ hfev1 hres1) hInt.1 hOk1 hDlt1 hAtom1 hHits1 hk_wp with
      ⟨D', ρ', tbl', hits', hsub', hfev', hTwf', hle', hloads', hops', hOk', hAtom',
        hHits', hQend, haG⟩
    exact ⟨D', ρ', tbl', hits',
      fun i hi => hsub' i (addKeys_sub D _ i hi),
      fun fk hk => (hfev' fk (keyIn_mono (addKeys_sub D _) hk)).trans (hfev1 fk hk),
      hTwf', Nat.le_trans hInt.2.1 hle', hloads'.trans hInt.2.2.2.2,
      fun e he => hops' e (hInt.2.2.2.1 e he), hOk', hAtom', hHits', hQend, haG⟩
  | loadEmit _ =>
    intro _ _ _ _ _ hsp _ _ _ _ _ _
    obtain ⟨_, _, _, rfl, hsp⟩ := storeStepSpec_loadEmit_inv hsp
    exact False.elim (Bool.false_ne_true hsp.1)
  | loadReuse slot rest ih =>
    intro tbl D hits ρ e₂ hsp hTwf hOk hDlt hAtom hHits hwp
    obtain ⟨t, a, k, rfl, hsp⟩ := storeStepSpec_loadReuse_inv hsp
    rcases hsp with ⟨aKey, entry, haev, haIn, _, hfind, rfl, hsp'⟩
    dsimp only [wp] at hwp; rcases hwp with ⟨v, hv, hk2⟩
    have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
    rcases partialTblOk_loadReuse_step hTwf hOk hDlt hAtom aKey haIn haev entry
      hmem.1 hmem.2.1 hmem.2.2 v hv with ⟨ρ₁, hfev1, hveq, hOk1, hDlt1, hAtom1⟩
    have hHits1 : ∀ l ∈ tbl.loads,
        l.slot ∈ (if hits.contains entry.slot then hits else entry.slot :: hits) →
        addVN D entry.vn l.vn = true := by
      intro l hl hm
      by_cases hc : hits.contains entry.slot = true
      · simp only [hc, ↓reduceIte] at hm; exact addVN_sub D entry.vn _ (hHits l hl hm)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
        rcases hm with hslot | hm
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
          obtain ⟨jl, hjl⟩ := List.mem_iff_getElem?.1 hl
          have hjeq : j = jl :=
            (hTwf.2.2.1 j entry hj).1.symm.trans (hslot.symm.trans (hTwf.2.2.1 jl l hjl).1)
          subst hjeq; rw [hj] at hjl; cases Option.some.inj hjl; simp [addVN]
        · exact addVN_sub D entry.vn _ (hHits l hl hm)
    rcases ih (hsp' v ρ₁ hfev1 hveq) hTwf hOk1 hDlt1 hAtom1 hHits1 hk2 with
      ⟨D', ρ', tbl', hits', hsub', hfev', hTwf', hle', hloads', hops', hOk', hAtom',
        hHits', hQend, haG⟩
    exact ⟨D', ρ', tbl', hits',
      fun i hi => hsub' i (addVN_sub D entry.vn i hi),
      fun fk hk => (hfev' fk (keyIn_mono (addVN_sub D entry.vn) hk)).trans (hfev1 fk hk),
      hTwf', hle', hloads', hops', hOk', hAtom', hHits', hQend, haG⟩
  | store _ =>
    intro tbl D hits ρ e₂ hsp hTwf hOk _ hAtom hHits _
    obtain ⟨_, _, _, _, rfl, hsp⟩ := storeStepSpec_store_inv hsp
    rcases hsp with ⟨rfl, _, haIn, hQend, _⟩
    exact ⟨D, ρ, tbl, hits, fun _ h => h, fun _ _ => rfl, hTwf, Nat.le_refl _, rfl, fun _ h => h,
      hOk, hAtom, hHits, hQend, haIn⟩

private theorem opsFwd_reverse_of_symTblWf {base : Nat} {tbl : SymTbl}
    (hTwf : SymTblWf base tbl) :
    (∀ e ∈ tbl.ops.reverse, ∃ s, e.res = freshFKeys e.ts s ∧ base ≤ s ∧
      isSafeOp e.code = true ∧ fKeysLt s e.args) ∧
    (∀ (i₁ i₂ : Nat) (e₁ e₂ : SymOpEntry), i₁ < i₂ →
      tbl.ops.reverse[i₁]? = some e₁ → tbl.ops.reverse[i₂]? = some e₂ →
      ∀ s₁ s₂, e₁.res = freshFKeys e₁.ts s₁ → e₂.res = freshFKeys e₂.ts s₂ →
      s₁ + e₁.ts.length ≤ s₂) := by
  refine ⟨fun e he => ?_, fun i₁ i₂ e₁ e₂ hlt h1 h2 s₁ s₂ hrs₁ hrs₂ => ?_⟩
  · rcases hTwf.2.1 e (List.mem_reverse.1 he) with ⟨s, hrs, hbs, _, hsafe, hka⟩
    exact ⟨s, hrs, hbs, hsafe, hka⟩
  · have hl₁ := (List.getElem?_eq_some_iff.1 h1).1
    have hl₂ := (List.getElem?_eq_some_iff.1 h2).1
    rw [List.length_reverse] at hl₁ hl₂
    rw [List.getElem?_reverse (by simpa using hl₁)] at h1
    rw [List.getElem?_reverse (by simpa using hl₂)] at h2
    have hrevLt : tbl.ops.length - 1 - i₂ < tbl.ops.length - 1 - i₁ := by
      have hle2 : i₂ ≤ tbl.ops.length - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hl₂)
      exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hle2) hlt
    exact hTwf.2.2.2.1 (tbl.ops.length - 1 - i₂) (tbl.ops.length - 1 - i₁) e₂ e₁
      hrevLt h2 h1 s₂ s₁ hrs₂ hrs₁

private theorem completeSymTbl_aux (D : Nat → Bool) (ρ₀ : FEnv) :
    ∀ (ops : List SymOpEntry) (lo : Nat),
    (∀ e ∈ ops, ∃ s, e.res = freshFKeys e.ts s ∧ lo ≤ s ∧
      isSafeOp e.code = true ∧ fKeysLt s e.args) →
    (∀ (i₁ i₂ : Nat) (e₁ e₂ : SymOpEntry), i₁ < i₂ →
      ops[i₁]? = some e₁ → ops[i₂]? = some e₂ →
      ∀ s₁ s₂, e₁.res = freshFKeys e₁.ts s₁ → e₂.res = freshFKeys e₂.ts s₂ →
      s₁ + e₁.ts.length ≤ s₂) →
    (∀ e ∈ ops, fKeysIn D e.res →
      fKeysIn D e.args ∧ ∀ {P : Tup Val e.ts → Prop},
        OpCode.wp e.code (fKeysEval ρ₀ e.args) P ↔ P (fKeysEval ρ₀ e.res)) →
    DAtom ops D →
    ∀ (ρ : FEnv), (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ = fk.fev ρ₀) →
    ∃ ρ',
      (∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt lo) → fk.fev ρ' = fk.fev ρ) ∧
      (∀ e ∈ ops, ∀ {P : Tup Val e.ts → Prop},
        OpCode.wp e.code (fKeysEval ρ' e.args) P ↔ P (fKeysEval ρ' e.res)) := by
  intro ops; induction ops with
  | nil => intro _ _ _ _ _ ρ _; exact ⟨ρ, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons e rest ih =>
    intro lo hAll hOrd hOkD hAtom ρ hFix
    rcases hAll e List.mem_cons_self with ⟨s, hrs, hlo, hsafe, hka⟩
    have hstep : ∃ ρ₁,
        (∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt lo) → fk.fev ρ₁ = fk.fev ρ) ∧
        ∀ {P : Tup Val e.ts → Prop},
          OpCode.wp e.code (fKeysEval ρ₁ e.args) P ↔ P (fKeysEval ρ₁ e.res) := by
      rcases hAtom e List.mem_cons_self s hrs with hT | hF
      · have hIn := hrs ▸ fKeysIn_freshFKeys_of_all e.ts s hT
        rcases hOkD e List.mem_cons_self hIn with ⟨hArgsIn, hOkE⟩
        refine ⟨ρ, fun _ _ => rfl, fun {P} => ?_⟩
        rw [fKeysEval_congr_in hFix hArgsIn, fKeysEval_congr_in hFix hIn]
        exact hOkE
      · obtain ⟨r, hiff⟩ := OpCode.wp_isSafeOp_iff e.code hsafe (fKeysEval ρ e.args)
        let ρ₁ := fupdTup ρ s r
        have hfev1 : ∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt lo) → fk.fev ρ₁ = fk.fev ρ := by
          intro u fk hfk
          rcases hfk with hkD | hkLt
          · exact fev_fupdTup_of_disjoint s r hF fk hkD
          · exact FKey.fev_fupdTup r (hkLt.le hlo)
        refine ⟨ρ₁, hfev1, fun {P} => ?_⟩
        rw [fKeysEval_fupdTup (fun fk hfk => FKey.fev_fupdTup r hfk) hka,
            hrs, fKeysEval_freshFKeys ρ e.ts s r]
        exact hiff P
    rcases hstep with ⟨ρ₁, hfev1, hOkE⟩
    have hAll' : ∀ e' ∈ rest, ∃ s', e'.res = freshFKeys e'.ts s' ∧ s + e.ts.length ≤ s' ∧
        isSafeOp e'.code = true ∧ fKeysLt s' e'.args := by
      intro e' he'
      rcases hAll e' (List.mem_cons_of_mem _ he') with ⟨s', hrs', _, hs', hk'⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he'
      exact ⟨s', hrs', hOrd 0 (j + 1) e e' (Nat.succ_pos j) rfl hj s s' hrs hrs', hs', hk'⟩
    rcases ih (s + e.ts.length) hAll'
        (fun i₁ i₂ e₁ e₂ hlt h1 h2 => hOrd (i₁ + 1) (i₂ + 1) e₁ e₂ (Nat.succ_lt_succ hlt) h1 h2)
        (fun e' he' => hOkD e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hAtom e' (List.mem_cons_of_mem _ he')) ρ₁
        (fun fk hk => (hfev1 fk (Or.inl hk)).trans (hFix fk hk)) with ⟨ρ₂, hfev2, hDone2⟩
    refine ⟨ρ₂, fun fk hk => ?_, fun e' he' {P} => ?_⟩
    · rcases hk with hkD | hkLt
      · exact (hfev2 fk (Or.inl hkD)).trans (hfev1 fk (Or.inl hkD))
      · exact (hfev2 fk (Or.inr
          (hkLt.le (Nat.le_trans hlo (Nat.le_add_right s e.ts.length))))).trans
          (hfev1 fk (Or.inr hkLt))
    · cases he' with
      | head =>
        have hevA : fKeysEval ρ₂ e.args = fKeysEval ρ₁ e.args :=
          fKeysEval_fupdTup (fun fk hfk => hfev2 fk (Or.inr hfk)) (hka.le (Nat.le_add_right _ _))
        have hevR : fKeysEval ρ₂ e.res = fKeysEval ρ₁ e.res :=
          fKeysEval_fupdTup (fun fk hfk => hfev2 fk (Or.inr hfk))
            (hrs ▸ fKeysLt_freshFKeys e.ts s)
        rw [hevA, hevR]; exact hOkE
      | tail _ hm => exact hDone2 e' hm

private theorem completeSymTbl {m : Mem 64} {base : Nat} {tbl : SymTbl} {D : Nat → Bool}
    {ρ₀ : FEnv} (hTwf : SymTblWf base tbl) (hOk : PartialTblOk m D ρ₀ tbl)
    (hAtom : DAtom tbl.ops D) (hLoads : ∀ l ∈ tbl.loads, D l.vn = true) :
    ∃ ρ', (∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt base) → fk.fev ρ' = fk.fev ρ₀) ∧
      SymTblOk m ρ' tbl := by
  have hFwd := opsFwd_reverse_of_symTblWf hTwf
  have hOkRev : ∀ e ∈ tbl.ops.reverse, fKeysIn D e.res →
      fKeysIn D e.args ∧ ∀ {P : Tup Val e.ts → Prop},
        OpCode.wp e.code (fKeysEval ρ₀ e.args) P ↔ P (fKeysEval ρ₀ e.res) :=
    fun e he => hOk.1 e (List.mem_reverse.1 he)
  have hAtomRev : DAtom tbl.ops.reverse D := fun e he => hAtom e (List.mem_reverse.1 he)
  rcases completeSymTbl_aux D ρ₀ tbl.ops.reverse base hFwd.1 hFwd.2 hOkRev hAtomRev ρ₀
      (fun _ _ => rfl) with
    ⟨ρ', hfev, hOps⟩
  refine ⟨ρ', hfev, fun e he {P} => hOps e (List.mem_reverse.2 he), fun l hl => ?_⟩
  have hDvn := hLoads l hl
  rcases hOk.2 l hl hDvn with ⟨haD, hld⟩
  have ha : l.addr.fev ρ' = l.addr.fev ρ₀ := hfev l.addr (Or.inl haD)
  have hv : ρ' l.lt l.vn = ρ₀ l.lt l.vn := hfev (.var l.vn) (Or.inl hDvn)
  rw [ha, hv]
  exact hld

@[expose] def TblSub (t₁ t₂ : SymTbl) : Prop :=
  (∀ e ∈ t₁.ops, e ∈ t₂.ops) ∧ (∀ l ∈ t₁.loads, l ∈ t₂.loads)

private theorem internOp_sub (tbl : SymTbl) : {sig ts : List Ty} →
    (code : OpCode sig ts) → (args : Tup FKey sig) →
    (∀ e ∈ tbl.ops, e ∈ (tbl.internOp code args).2.ops) ∧
    (tbl.internOp code args).2.loads = tbl.loads :=
  internOp_elim tbl
    (M := fun _ _ res => (∀ e ∈ tbl.ops, e ∈ res.2.ops) ∧ res.2.loads = tbl.loads)
    (fun _ _ => ⟨fun _ h => h, rfl⟩)
    (fun code args => by
      cases findSymOp tbl.ops _ _ code args with
      | some _ => exact ⟨fun _ h => h, rfl⟩
      | none => exact ⟨fun _ h => List.mem_cons_of_mem _ h, rfl⟩)

private theorem symTblOk_internOp_wp {m : Mem 64} {tbl tbl₁ : SymTbl} {ρs : FEnv}
    (hOk1 : SymTblOk m ρs tbl₁)
    {sig ts : List Ty} (code : OpCode sig ts) (kArgs : Tup FKey sig)
    (hSub0 : ∀ e ∈ tbl.ops, e ∈ tbl₁.ops)
    (hSub1 : ∀ e ∈ (tbl.internOp code kArgs).2.ops, e ∈ tbl₁.ops)
    {P : Tup Val ts → Prop} :
    OpCode.wp code (fKeysEval ρs kArgs) P ↔ P (fKeysEval ρs (tbl.internOp code kArgs).1) :=
  internOp_elim tbl
    (M := fun {sig ts} code kArgs res =>
      (∀ e ∈ res.2.ops, e ∈ tbl₁.ops) → ∀ {P : Tup Val ts → Prop},
      OpCode.wp code (fKeysEval ρs kArgs) P ↔ P (fKeysEval ρs res.1))
    (fun _ _ _ => Iff.rfl)
    (fun {sig ts} code kArgs hSub1 {P} => by
      cases hf : findSymOp tbl.ops sig ts code kArgs with
      | some res =>
        exact hOk1.1 _ (hSub0 _ (findSymOp_mem tbl.ops sig ts code kArgs res hf))
      | none =>
        rw [hf] at hSub1; exact hOk1.1 _ (hSub1 _ List.mem_cons_self))
    code kArgs hSub1

private theorem tblSub_of_storeStepSpec {rs jTs : List Ty} {tgt : TermTarget rs jTs} {st : Ty}
    {tbl₁ : SymTbl} :
    ∀ (p : StoreStep) {tbl : SymTbl} {D : Nat → Bool} {hits : List Nat} {aGoal : FKey i64}
      {ρ : FEnv} {e₂ : Expr Val Cont rs},
    StoreStepSpec tgt st true (fun _ t => t = tbl₁) p tbl D hits aGoal ρ e₂ →
    TblSub tbl tbl₁ := by
  intro p; induction p with
  | let_ rest ih =>
    intro tbl _ _ _ ρ e₂ hsp
    obtain ⟨_, op, k, rfl, hsp⟩ := storeStepSpec_let_inv hsp
    rcases hsp with ⟨_, kArgs, _, _, _, hsp'⟩
    have hih : TblSub (tbl.internOp op.code kArgs).2 tbl₁ :=
      ih (hsp' (fKeysEval ρ (tbl.internOp op.code kArgs).1) ρ (fun _ _ => rfl) rfl)
    have hsub := internOp_sub tbl op.code kArgs
    exact ⟨fun e he => hih.1 e (hsub.1 e he), fun l hl => hih.2 l (by rw [hsub.2]; exact hl)⟩
  | loadEmit rest ih =>
    intro tbl _ _ _ ρ e₂ hsp
    obtain ⟨t, _, _, rfl, hsp⟩ := storeStepSpec_loadEmit_inv hsp
    rcases hsp with ⟨_, _, _, _, _, _, hsp'⟩
    have hih := ih (hsp' (ρ t tbl.vnNext) ρ (fun _ _ => rfl) rfl)
    exact ⟨hih.1, fun l hl => hih.2 l (List.mem_append_left _ hl)⟩
  | loadReuse _ rest ih =>
    intro tbl _ _ _ ρ e₂ hsp
    obtain ⟨t, _, _, rfl, hsp⟩ := storeStepSpec_loadReuse_inv hsp
    rcases hsp with ⟨_, entry, _, _, _, _, _, hsp'⟩
    exact ih (hsp' (ρ t entry.vn) ρ (fun _ _ => rfl) rfl)
  | store _ =>
    intro _ _ _ _ _ e₂ hsp
    obtain ⟨_, _, _, _, rfl, hsp⟩ := storeStepSpec_store_inv hsp
    rcases hsp with ⟨_, _, _, rfl, _⟩; exact ⟨fun _ h => h, fun _ h => h⟩

private theorem hoistStoreStep_untaken_T_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) (st : Ty)
    (base : Nat) (tbl₁ : SymTbl) (ρs : FEnv) (hOk1 : SymTblOk m ρs tbl₁) :
    ∀ (p : StoreStep) (hn : Nat) (loads : List ((t : Ty) × IVal Val t))
      (ρh : FEnv) (tbl : SymTbl) (Dvn : Nat → Bool) (hits : List Nat) (aGoal : FKey i64)
      {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreStepSpec tgt st true (fun _ t => t = tbl₁) p tbl Dvn hits aGoal ρs e₂ →
    SymTblWf base tbl → TblSub tbl tbl₁ → IGood ρh hn G →
    LoadsMatchSym ρh ρs hn loads tbl.loads →
    {cont : Nat → List ((t : Ty) × IVal Val t) → Arg (IVal Val) st → Arg (IVal Val) i64 →
      Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ hn' loads' ρh' v₁ (v₂ : Val st) a₁ (a₂ : Arg Val i64) args₁ vs₂,
      hn ≤ hn' → (∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh) →
      LoadsMatchSym ρh' ρs hn' loads' tbl₁.loads →
      IArgGood ρh' hn' v₁ v₂ → IArgGood ρh' hn' a₁ a₂.val →
      aGoal.fev ρs = a₂.val → IArgsGood ρh' hn' args₁ vs₂ →
      wp Γ Q X (cont hn' loads' v₁ a₁ args₁) m) →
    wp Γ Q X (hoistStoreStep jTs st p hn loads e₁ cont) m := by
  intro p; induction p with
  | let_ rest ih =>
    intro hn loads ρh tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hSub hG hL cont hcont
    obtain ⟨ts, op₂, k₂, rfl, hsp⟩ := storeStepSpec_let_inv hsp
    obtain ⟨op₁, k₁, rfl, hop, hk⟩ := wf_invR hwf
    cases hop with
    | @mk _ _ code args₁ args₂ hargs =>
      rcases hsp with ⟨hsafe, kArgs, hkev, _, hkLt, hsp'⟩
      dsimp only [hoistStoreStep, wp, Op.wp]; rw [TRel.iout_vals hG hargs]
      let r₀ := fKeysEval ρs (tbl.internOp code kArgs).1
      have hsp_next := hsp' r₀ ρs (fun _ _ => rfl) rfl
      have hSub1 := tblSub_of_storeStepSpec rest hsp_next
      have hInt := symTblWf_internOp hTwf code hsafe kArgs hkLt
      have hiff : ∀ (P : Tup Val _ → Prop), OpCode.wp code (vals args₂) P ↔ P r₀ := fun P => by
        rw [← hkev]; exact symTblOk_internOp_wp hOk1 code kArgs hSub.1 hSub1.1
      refine (hiff _).2 ?_
      refine ih (hn + _) loads (fupdTup ρh hn r₀) (tbl.internOp code kArgs).2
        (addKeys Dvn (tbl.internOp code kArgs).1) hits aGoal
        (hk (freshIVals _ r₀ hn) r₀) hsp_next hInt.1 hSub1 (hG.freshIVals r₀)
        (loadsMatchSym_mono_h (Nat.le_add_right _ _)
          (fun fk hfk => FKey.fev_fupdTup r₀ hfk) (hInt.2.2.2.2 ▸ hL))
        fun hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ hle hev hL'' hv ha haev hargs' => ?_
      exact hcont hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
        (fun fk hk => (hev fk (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r₀ hk))
        hL'' hv ha haev hargs'
  | loadEmit rest ih =>
    intro hn loads ρh tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf _ hG hL cont hcont
    obtain ⟨t, a₂, k₂, rfl, hsp⟩ := storeStepSpec_loadEmit_inv hsp
    obtain ⟨a₁, k₁, rfl, ha, hk⟩ := wf_invR hwf
    rcases hsp with ⟨_, aKey, haev, _, haLt, _, hsp'⟩
    dsimp only [hoistStoreStep, wp]; rw [argRel_iout_val hG ha, ← haev]
    let v : Val t := ρs t tbl.vnNext
    have hsp_next := hsp' v ρs (fun _ _ => rfl) rfl
    have hSub1 := tblSub_of_storeStepSpec rest hsp_next
    have hv : loadVal m t (aKey.fev ρs) = some v :=
      hOk1.2 ⟨tbl.loads.length, t, aKey, tbl.vnNext⟩ (hSub1.2 _ (by simp))
    refine ⟨v, hv, ?_⟩
    have hTwf1 := symTblWf_loadEmit hTwf t aKey haLt
    have hL' := loadsMatchSym_append aKey v hL (fupd ρh hn v) ρs
      (fun fk hfk => FKey.fev_fupd v hfk) (fun _ _ => rfl)
      (by dsimp only [FKey.fev]; exact fupd_eq ρh hn v) rfl
    refine ih (hn + 1) (loads ++ [⟨t, (.var v, .var hn)⟩]) (fupd ρh hn v) _
      (addVN Dvn tbl.vnNext) (tbl.loads.length :: hits) aGoal
      (hk (.var v, .var hn) v) hsp_next hTwf1 hSub1 (hG.freshOne v) hL'
      fun hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ hle hev hL'' hv' ha' haev' hargs' => ?_
    exact hcont hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ (Nat.le_trans (Nat.le_succ _) hle)
      (fun fk hk => (hev fk (hk.le (Nat.le_succ _))).trans (FKey.fev_fupd v hk))
      hL'' hv' ha' haev' hargs'
  | loadReuse slot rest ih =>
    intro hn loads ρh tbl Dvn hits aGoal G D e₁ e₂ hwf hsp hTwf hSub hG hL cont hcont
    obtain ⟨t, a₂, k₂, rfl, hsp⟩ := storeStepSpec_loadReuse_inv hsp
    obtain ⟨a₁, k₁, rfl, _, hk⟩ := wf_invR hwf
    rcases hsp with ⟨aKey, entry, _, _, _, hfind, rfl, hsp'⟩
    have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
    have hsl := (hTwf.2.2.1 j entry hj).1
    rcases loadsMatchSym_lookup hL (hsl ▸ hj) hmem.2.1 with ⟨iv, hl_eq, hiv1, hiv2, hivlt⟩
    dsimp only [hoistStoreStep]; rw [hl_eq]; dsimp only
    cases hdec : tyDecEq t t with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      have hG' : IGood ρh hn (⟨t, iv, ρs t entry.vn⟩ :: G) := fun p hp => by
        cases hp with
        | head => exact ⟨by rw [hiv1]; rfl, hiv2, hivlt⟩
        | tail _ hm => exact hG p hm
      exact ih hn loads ρh tbl (addVN Dvn entry.vn) _ aGoal (hk iv (ρs t entry.vn))
        (hsp' (ρs t entry.vn) ρs (fun _ _ => rfl) rfl) hTwf hSub hG' hL hcont
  | store tail =>
    intro hn loads ρh tbl _ _ aGoal G D e₁ e₂ hwf hsp _ _ hG hL cont hcont
    obtain ⟨t, v₂, a₂, k₂, rfl, hsp⟩ := storeStepSpec_store_inv hsp
    obtain ⟨v₁, a₁, k₁, rfl, hv, ha, hk⟩ := wf_invR hwf
    rcases hsp with ⟨hst, haev, _, htbl, htail⟩
    subst hst; subst htbl; dsimp only [hoistStoreStep]
    cases hdec : tyDecEq _ _ with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      refine hoistStoreTail_untaken_wp tgt tail hn hk htail hG
        fun hn' ρh' args₁ vs₂ hle hev hargs' => ?_
      exact hcont hn' loads ρh' _ _ _ _ args₁ vs₂ hle hev (loadsMatchSym_mono_h hle hev hL)
        (iargGood_mono hle hev (iargGood_of_argRel hG hv))
        (iargGood_mono hle hev (iargGood_of_argRel hG ha)) haev hargs'

/-! ## Store-sinking diamond hoisting `WP` (`hoistStoreArms_wp`) -/

theorem hoistStoreArms_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {jTs : List Ty} (tgt : TermTarget rs jTs) (hsig : isSelectSig jTs = true)
    (sp : StoreDiamondPlan) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
    {D_T D_E : Ctx (JLabel Cont) Cont}
    {c₁ : Arg (IVal Val) .bool} {c₂ : Arg Val .bool}
    {t₁ e₁ : Expr (IVal Val) (JLabel Cont) rs} {t₂ e₂ : Expr Val Cont rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D_T t₁ t₂) (he : Wf G D_E e₁ e₂)
    (hsp : StoreDiamondSpec tgt sp next ρ t₂ e₂) (hG : IGood ρ next G)
    (hwp : wp Γ Q X (.jnz c₂ t₂ e₂) m)
    {fin : Tup (Arg Val) jTs → Expr Val Cont rs}
    (hfin : ∀ (sel : Tup (Arg Val) jTs) (m' : Mem 64),
      tgt.wp Q (vals sel) m' → wp Γ Q X (fin sel) m') :
    wp Γ Q X (hoistStoreArms jTs sp next c₁ t₁ e₁ fin) m := by
  rcases hsp with ⟨hselTy, tbl₁, aGoal, hTwf1, _, haLt, hspT, hspE⟩
  dsimp only [hoistStoreArms]
  dsimp only [wp] at hwp
  have hce := argRel_iout_val hG hc
  refine bool_val_cases hce (fun hcv hcv1 => ?_) (fun hcv hcv1 => ?_)
  · have hspT0 := hspT ρ (fun _ _ => rfl)
    refine hoistStoreStep_taken_wp tgt sp.storeTy true next (fun _ tbl => tbl = tbl₁) sp.armT
      next [] ρ ρ ⟨next, [], []⟩ (fun i => decide (i < next)) [] aGoal ht hspT0
      (symTblWf_empty next) (symTblOk_empty m ρ next) hG (loadsMatchSym_empty ρ ρ next)
      (fun i hi => by simpa using hi) (hwp.1 hcv)
      fun hn₁ loads₁ ρh₁ ρs₁ tbl₁' _ vT₁ vT₂ aT₁ aT₂ argsT₁ vsT hleH₁ _
        heqH₁ heqS₁ _ hOk₁ htblEq hL₁ hvT haT haevT hargsT htgtT hstokT => ?_
    rw [htblEq] at hOk₁ hL₁
    have hspE1 := hspE ρs₁ (fun fk hfk => heqS₁ fk hfk)
    refine hoistStoreStep_untaken_E_wp tgt sp.storeTy next
      (fun hits tbl => tbl.loads = tbl₁.loads ∧ ∀ s, s < tbl₁.loads.length → s ∈ hits)
      sp.armE hn₁ loads₁ ρh₁ ρs₁ tbl₁ (fun i => decide (i < next)) [] aGoal he hspE1
      hTwf1 hOk₁ (hG.mono hleH₁ heqH₁) hL₁
      (fun i hi => Nat.lt_of_lt_of_le (by simpa using hi) hTwf1.1)
      fun hn₂ ρh₂ vE₁ vE₂ _ argsE₁ vsE hleH₂ heqH₂ hvE hargsE => ?_
    have hvT₂ := iargGood_mono hleH₂ heqH₂ hvT
    have haT₂ := iargGood_mono hleH₂ heqH₂ haT
    have hargsT₂ := iargsGood_mono hleH₂ heqH₂ hargsT
    refine emitSelectTy_ext_wp (iout c₁) sp.storeTy hselTy ρh₂ hn₂ hvT₂ hvE
      fun ρh₃ hn₃ selV hle₃ heq₃ hselV => ?_
    have haT₃ := iargGood_mono hle₃ heq₃ haT₂
    have hargsT₃ := iargsGood_mono hle₃ heq₃ hargsT₂
    have hargsE₃ := iargsGood_mono hle₃ heq₃ hargsE
    dsimp only [wp]
    rw [haT₃.1, hselV, hcv1]
    refine ⟨hstokT, ?_⟩
    refine emitSelectTup_wp (iout c₁) jTs hsig ρh₃ hn₃ hargsT₃ hargsE₃ fun sel hsel_eq => ?_
    refine hfin sel (storeMem m sp.storeTy aT₂.val vT₂) ?_
    simpa [hsel_eq, hcv1] using htgtT
  · have hD0_lt : ∀ i, decide (i < next) = true → i < tbl₁.vnNext :=
      fun i hi => Nat.lt_of_lt_of_le (by simpa using hi) hTwf1.1
    rcases partialTblOk_of_symTblWf_base m ρ hTwf1 with ⟨hPOk0, hAtom0⟩
    rcases storeArmE_extract_taken sp.storeTy next
      (fun hits tbl => tbl.loads = tbl₁.loads ∧ ∀ s, s < tbl₁.loads.length → s ∈ hits) aGoal
      sp.armE (hspE ρ (fun _ _ => rfl)) hTwf1 hPOk0 hD0_lt hAtom0
      (fun _ _ hm => by cases hm) (hwp.2 hcv) with
      ⟨D_E, ρ_E, tbl_E, _, hsubE, hfevE, _, _, hloadsE, hopsE, hPOkE, hAtomE, hHitsE,
        ⟨_, hallHits⟩, _⟩
    have hPOk1 : PartialTblOk m D_E ρ_E tbl₁ :=
      ⟨fun e he => hPOkE.1 e (hopsE e he), fun l hl => hPOkE.2 l (hloadsE.symm ▸ hl)⟩
    have hAtom1 : DAtom tbl₁.ops D_E := fun e he => hAtomE e (hopsE e he)
    have hLoads1 : ∀ l ∈ tbl₁.loads, D_E l.vn = true := by
      intro l hl
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      have hsl := (hTwf1.2.2.1 j l hj).1
      have hjlt : j < tbl₁.loads.length := (List.getElem?_eq_some_iff.1 hj).1
      exact hHitsE l (hloadsE.symm ▸ hl) (hsl ▸ hallHits j hjlt)
    rcases completeSymTbl hTwf1 hPOk1 hAtom1 hLoads1 with ⟨ρ_sh, hfev_sh, hOk_sh⟩
    have hEq_sh : ∀ {u} (fk : FKey u), fk.FLt next → fk.fev ρ_sh = fk.fev ρ := by
      intro u fk hfk
      have hD : KeyIn (fun i => decide (i < next)) fk := by
        cases fk with | imm _ => trivial | var i => exact decide_eq_true hfk
      have hDE : KeyIn D_E fk := keyIn_mono hsubE hD
      exact (hfev_sh fk (Or.inl hDE)).trans (hfevE fk hD)
    refine hoistStoreStep_untaken_T_wp tgt sp.storeTy next tbl₁ ρ_sh hOk_sh sp.armT
      next [] ρ ⟨next, [], []⟩ (fun i => decide (i < next)) [] aGoal ht
      (hspT ρ_sh hEq_sh) (symTblWf_empty next) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      hG (loadsMatchSym_empty ρ ρ_sh next)
      fun hn₁ loads₁ ρh₁ vT₁ vT₂ aT₁ aT₂ argsT₁ vsT hleH₁ heqH₁ hL₁ hvT haT haevT hargsT => ?_
    refine hoistStoreStep_taken_wp tgt sp.storeTy false next
      (fun hits tbl => tbl.loads = tbl₁.loads ∧ ∀ s, s < tbl₁.loads.length → s ∈ hits)
      sp.armE hn₁ loads₁ ρh₁ ρ_sh tbl₁ (fun i => decide (i < next)) [] aGoal he
      (hspE ρ_sh hEq_sh) hTwf1 hOk_sh (hG.mono hleH₁ heqH₁) hL₁
      (fun i hi => Nat.lt_of_lt_of_le (by simpa using hi) hTwf1.1) (hwp.2 hcv)
      fun hn₂ loads₂ ρh₂ ρs₂ tbl₂ _ vE₁ vE₂ _ aE₂ argsE₁ vsE hleH₂ _
        heqH₂ heqS₂ _ _ _ _ hvE _ haevE hargsE htgtE hstokE => ?_
    have hvT₂ := iargGood_mono hleH₂ heqH₂ hvT
    have haT₂ := iargGood_mono hleH₂ heqH₂ haT
    have hargsT₂ := iargsGood_mono hleH₂ heqH₂ hargsT
    have haeq : aE₂.val = aT₂.val :=
      haevE.symm.trans ((heqS₂ aGoal haLt).trans haevT)
    refine emitSelectTy_ext_wp (iout c₁) sp.storeTy hselTy ρh₂ hn₂ hvT₂ hvE
      fun ρh₃ hn₃ selV hle₃ heq₃ hselV => ?_
    have haT₃ := iargGood_mono hle₃ heq₃ haT₂
    have hargsT₃ := iargsGood_mono hle₃ heq₃ hargsT₂
    have hargsE₃ := iargsGood_mono hle₃ heq₃ hargsE
    dsimp only [wp]
    rw [haT₃.1, hselV, hcv1, ← haeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hstokE, ?_⟩
    refine emitSelectTup_wp (iout c₁) jTs hsig ρh₃ hn₃ hargsT₃ hargsE₃ fun sel hsel_eq => ?_
    refine hfin sel (storeMem m sp.storeTy aE₂.val vE₂) ?_
    simpa [hsel_eq, hcv1] using htgtE

/-! ## Short-circuit 0-parameter `.group` helpers -/

theorem isJumpTag0_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (bId : Nat) {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {D' : Ctx L₁ L₂} {e₁ : Expr (IVal V₁) (JLabel L₁) rs}
    {e₂ : Expr (IVal V₂) (JLabel L₂) rs} (hwf : Wf G D e₁ e₂) (hD : TagD D D') :
    isJumpTag0 bId e₁ = isJumpTag0 bId e₂ := by
  cases hwf with
  | @jump _ _ ts j₁ j₂ _ _ hj _ =>
    have hj' := hD _ hj
    cases ts with
    | cons _ _ => cases j₁ <;> cases j₂ <;> rfl
    | nil =>
      cases j₁ with
      | outer _ =>
        cases j₂ with
        | outer _ => rfl
        | loc _ | tag _ _ => exact False.elim hj'
      | loc _ =>
        cases j₂ with
        | loc _ => rfl
        | outer _ | tag _ _ => exact False.elim hj'
      | tag id₁ _ =>
        cases j₂ with
        | tag id₂ _ =>
          dsimp only [isJumpTag0]; rw [hj'.1]
        | outer _ | loc _ => exact False.elim hj'
  | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _
  | callTable _ _ _ _ | callInd _ _ _ | stackalloc _ _ _ _ | jnz _ _ _ | ret _
  | exit _ _ | hlt | group _ _ => rfl

theorem noTagJump_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (bId : Nat) {D : Ctx (JLabel L₁) (JLabel L₂)} {D' : Ctx L₁ L₂}
    (hD : TagD D D') :
    ∀ (fuel : Nat) {G : Ctx (IVal V₁) (IVal V₂)}
      {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs},
    Wf G D e₁ e₂ → noTagJump fuel bId e₁ = noTagJump fuel bId e₂ := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro G e₁ e₂ hwf
    cases hwf with
    | let_ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | roAddr _ hk => exact ih (hk (.imm default, .var 0) (.imm default, .var 0))
    | fnAddr _ hk => exact ih (hk (.imm default, .var 0) (.imm default, .var 0))
    | load _ _ hk => exact ih (hk (.imm default, .var 0) (.imm default, .var 0))
    | store _ _ hk => exact ih hk
    | call _ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callTable _ _ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callInd _ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | jnz _ ht he => dsimp only [noTagJump]; rw [ih ht, ih he]
    | @jump _ _ _ j₁ j₂ _ _ hj _ =>
      have hj' := hD _ hj
      cases j₁ with
      | outer _ =>
        cases j₂ with | outer _ => rfl | loc _ | tag _ _ => exact False.elim hj'
      | loc _ =>
        cases j₂ with | loc _ => rfl | outer _ | tag _ _ => exact False.elim hj'
      | tag id₁ _ =>
        cases j₂ with
        | tag id₂ _ => dsimp only [noTagJump]; rw [hj'.1]
        | outer _ | loc _ => exact False.elim hj'
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => rfl

theorem noGroupExpr_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {D : Ctx (JLabel L₁) (JLabel L₂)} :
    ∀ (fuel : Nat) {G : Ctx (IVal V₁) (IVal V₂)}
      {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs},
    Wf G D e₁ e₂ → noGroupExpr fuel e₁ = noGroupExpr fuel e₂ := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro G e₁ e₂ hwf
    cases hwf with
    | let_ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | roAddr _ hk => exact ih (hk (.imm default, .var 0) (.imm default, .var 0))
    | fnAddr _ hk => exact ih (hk (.imm default, .var 0) (.imm default, .var 0))
    | load _ _ hk => exact ih (hk (.imm default, .var 0) (.imm default, .var 0))
    | store _ _ hk => exact ih hk
    | call _ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callTable _ _ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callInd _ _ hk => exact ih (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | jnz _ ht he => dsimp only [noGroupExpr]; rw [ih ht, ih he]
    | jump _ _ | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => rfl

theorem findFirstJump_ne_of_noTagJump {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {bId : Nat} :
    ∀ {f1 f2 : Nat} {e : Expr (IVal V) (JLabel L) rs} {tgt : TaggedTarget L},
      f1 ≤ f2 → noTagJump f2 bId e = true → findFirstJump f1 e = some tgt → tgt.jId ≠ bId := by
  intro f1; induction f1 with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f1 ih =>
    intro f2 e tgt hle hno hff
    cases f2 with
    | zero => exact absurd hle (Nat.not_le_of_gt (Nat.zero_lt_succ _))
    | succ f2 =>
      cases e with
      | jump j _ =>
        cases j with
        | outer _ | loc _ => cases hff
        | tag id l =>
          dsimp only [findFirstJump] at hff; cases hff
          dsimp only [noTagJump] at hno; exact bne_iff_ne.mp hno
      | let_ _ _ => exact ih (Nat.le_of_succ_le_succ hle) hno hff
      | jnz _ _ _ =>
        dsimp only [noTagJump] at hno; rw [Bool.and_eq_true] at hno
        exact ih (Nat.le_of_succ_le_succ hle) hno.1 hff
      | _ => cases hff

theorem findFirstJumpStore_ne_of_noTagJump {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {bId : Nat} :
    ∀ {f1 f2 : Nat} {e : Expr (IVal V) (JLabel L) rs} {tgt : TaggedTarget L},
      f1 ≤ f2 → noTagJump f2 bId e = true → findFirstJumpStore f1 e = some tgt → tgt.jId ≠ bId := by
  intro f1; induction f1 with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f1 ih =>
    intro f2 e tgt hle hno hff
    cases f2 with
    | zero => exact absurd hle (Nat.not_le_of_gt (Nat.zero_lt_succ _))
    | succ f2 =>
      cases e with
      | jump j _ =>
        cases j with
        | outer _ | loc _ => cases hff
        | tag id l =>
          dsimp only [findFirstJumpStore] at hff; cases hff
          dsimp only [noTagJump] at hno; exact bne_iff_ne.mp hno
      | let_ _ _ => exact ih (Nat.le_of_succ_le_succ hle) hno hff
      | load _ _ _ => exact ih (Nat.le_of_succ_le_succ hle) hno hff
      | store _ _ _ => exact ih (Nat.le_of_succ_le_succ hle) hno hff
      | _ => cases hff

@[expose] def RelContD (D₁ D₂ : Ctx (JLabel Cont) Cont) : Prop :=
  (∀ p ∈ D₁, match p.2.1 with | .outer l => l = p.2.2 | _ => True) ∧
  (∀ p ∈ D₂, match p.2.1 with | .outer l => l = p.2.2 | _ => True) ∧
  (∀ {ts} (j : JLabel Cont ts) (c₁ c₂ : Cont ts),
    ⟨ts, j, c₁⟩ ∈ D₁ → ⟨ts, j, c₂⟩ ∈ D₂ → ∀ xs m, c₁ xs m → c₂ xs m)

theorem RelContD.of_short {bId : Nat} {J_out J_src : Cont []}
    {D₀ : Ctx (JLabel Cont) Cont} (hD₀ : TagContD bId D₀)
    (hJ : ∀ u m, J_src u m → J_out u m) :
    RelContD (⟨[], .tag bId J_out, J_src⟩ :: D₀) (⟨[], .tag bId J_out, J_out⟩ :: D₀) := by
  have hout : ∀ {p}, p ∈ D₀ → match p.2.1 with | .outer l => l = p.2.2 | _ => True := by
    intro p hm; have hd := hD₀.1 p hm
    cases hp1 : p.2.1 with
    | outer _ => rw [hp1] at hd; exact hd
    | loc _ | tag _ _ => trivial
  refine ⟨fun p hp => by cases hp with | head => trivial | tail _ hm => exact hout hm,
    fun p hp => by cases hp with | head => trivial | tail _ hm => exact hout hm,
    fun {ts} j c₁ c₂ h1 h2 xs m hc => ?_⟩
  cases h1 with
  | head =>
    cases h2 with
    | head => exact hJ xs m hc
    | tail _ h2' => exact absurd (hD₀.1 _ h2').1 (Nat.lt_irrefl bId)
  | tail _ h1' =>
    have hd1 := hD₀.1 _ h1'
    cases h2 with
    | head => exact absurd hd1.1 (Nat.lt_irrefl bId)
    | tail _ h2' =>
      have hd2 := hD₀.1 _ h2'
      cases j with
      | outer _ => dsimp only at hd1 hd2; rw [← hd2, hd1]; exact hc
      | loc _ => exact False.elim hd1
      | tag _ _ => dsimp only at hd1 hd2; rw [← hd2.2, hd1.2]; exact hc

theorem RelContD.append_outer {D₁ D₂ : Ctx (JLabel Cont) Cont} (hD : RelContD D₁ D₂) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    RelContD (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₁)
             (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₂) := by
  intro sig; induction sig with
  | nil => intro Js; cases Js; exact hD
  | cons ts0 tail ih =>
    intro Js; rcases Js with ⟨J, Js⟩
    have hih := ih Js
    have ho1 : ∀ p ∈ ⟨ts0, JLabel.outer J, J⟩ :: (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₁),
        match p.2.1 with | .outer l => l = p.2.2 | _ => True := fun p hp => by
      cases hp with | head => rfl | tail _ hm => exact hih.1 p hm
    have ho2 : ∀ p ∈ ⟨ts0, JLabel.outer J, J⟩ :: (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₂),
        match p.2.1 with | .outer l => l = p.2.2 | _ => True := fun p hp => by
      cases hp with | head => rfl | tail _ hm => exact hih.2.1 p hm
    refine ⟨ho1, ho2, fun {ts} j c₁ c₂ h1 h2 xs m hc => ?_⟩
    cases j with
    | outer l =>
      have e1 : l = c₁ := ho1 ⟨ts, .outer l, c₁⟩ h1
      have e2 : l = c₂ := ho2 ⟨ts, .outer l, c₂⟩ h2
      subst e1; subst e2; exact hc
    | loc id =>
      cases h1 with
      | tail _ h1' => cases h2 with | tail _ h2' => exact hih.2.2 (.loc id) c₁ c₂ h1' h2' xs m hc
    | tag id l =>
      cases h1 with
      | tail _ h1' => cases h2 with | tail _ h2' => exact hih.2.2 (.tag id l) c₁ c₂ h1' h2' xs m hc

private theorem wp_rel_mono_aux {Γ : Env} {rs : List Ty}
    (e₁ : Expr (IVal Val) (JLabel Cont) rs) :
    ∀ {Q : Post rs} {X : XPost} {G : Ctx (IVal Val) Val} {D₁ D₂ : Ctx (JLabel Cont) Cont}
      {e_a e_b : Expr Val Cont rs} {ρ : FEnv} {next : Nat} {m : Mem 64},
    Wf G D₁ e₁ e_a → Wf G D₂ e₁ e_b → RelContD D₁ D₂ → IGood ρ next G →
    wp Γ Q X e_a m → wp Γ Q X e_b m := by
  induction e₁ using Expr.induct with
  | let_ op k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨op_a, k_a, rfl, hop_a, hk_a⟩ := wf_invL h1
    obtain ⟨op_b, k_b, rfl, hop_b, hk_b⟩ := wf_invL h2
    cases hop_a with | mk code hargs_a => cases hop_b with | mk _ hargs_b =>
    dsimp only [wp, Op.wp] at hw ⊢
    rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hw
    exact OpCode.wp_mono code _ (fun r hr =>
      ih (freshIVals _ r next) (hk_a _ r) (hk_b _ r) hD (hG.freshIVals r) hr) hw
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ h1 _ _ _ hw
    obtain ⟨_, rfl⟩ := wf_invL h1; exact False.elim hw
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ h1 _ _ _ hw
    obtain ⟨_, rfl⟩ := wf_invL h1; exact False.elim hw
  | load t a k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨a_a, k_a, rfl, ha_a, hk_a⟩ := wf_invL h1
    obtain ⟨a_b, k_b, rfl, ha_b, hk_b⟩ := wf_invL h2
    rcases hw with ⟨v, hv, hka⟩
    rw [← argRel_iout_val hG ha_a, argRel_iout_val hG ha_b] at hv
    exact ⟨v, hv, ih (.var v, .var next) (hk_a _ v) (hk_b _ v) hD (hG.freshOne v) hka⟩
  | store v a k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨v_a, a_a, k_a, rfl, hv_a, ha_a, hk_a⟩ := wf_invL h1
    obtain ⟨v_b, a_b, k_b, rfl, hv_b, ha_b, hk_b⟩ := wf_invL h2
    dsimp only [wp] at hw ⊢
    rw [← argRel_iout_val hG hv_a, argRel_iout_val hG hv_b,
        ← argRel_iout_val hG ha_a, argRel_iout_val hG ha_b] at hw
    exact ⟨hw.1, ih hk_a hk_b hD hG hw.2⟩
  | call f args k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨args_a, k_a, rfl, hargs_a, hk_a⟩ := wf_invL h1
    obtain ⟨args_b, k_b, rfl, hargs_b, hk_b⟩ := wf_invL h2
    rcases hw with ⟨P, E, hΓ, hP, hE⟩
    rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hΓ
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshIVals _ r next) (hk_a _ r) (hk_b _ r) hD (hG.freshIVals r) (hP r m' hp), hE⟩
  | callTable tbl idx args k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨idx_a, args_a, k_a, rfl, hidx_a, hargs_a, hk_a⟩ := wf_invL h1
    obtain ⟨idx_b, args_b, k_b, rfl, hidx_b, hargs_b, hk_b⟩ := wf_invL h2
    rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
    rw [← argRel_iout_val hG hidx_a, argRel_iout_val hG hidx_b] at hf
    rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hΓ
    exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
      ih (freshIVals _ r next) (hk_a _ r) (hk_b _ r) hD (hG.freshIVals r) (hP r m' hp), hE⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ h1 _ _ _ hw
    obtain ⟨_, _, _, rfl⟩ := wf_invL h1; exact False.elim hw
  | stackalloc size align body k ihb ihk =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨b_a, k_a, rfl, hb_a, hk_a⟩ := wf_invL h1
    obtain ⟨b_b, k_b, rfl, hb_b, hk_b⟩ := wf_invL h2
    rcases hw with ⟨hok, hw⟩
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k_a res) m') →
        done res m_out := fun res m_out ⟨m', hm', hkr⟩ =>
      hdone res m_out ⟨m', hm',
        ihk (freshIVals _ res next) (hk_a _ res) (hk_b _ res) hD (hG.freshIVals res) hkr⟩
    have hD1 : RelContD [⟨_, .outer done, done⟩] [⟨_, .outer done, done⟩] :=
      ⟨(fun _ hp => by cases hp with | head => rfl | tail _ hp => nomatch hp),
       (fun _ hp => by cases hp with | head => rfl | tail _ hp => nomatch hp),
       (fun _ _ _ h1 h2 _ _ hc => by
        cases h1 with
        | head => cases h2 with | head => exact hc | tail _ h2 => nomatch h2
        | tail _ h1 => nomatch h1)⟩
    exact ihb (.var p, .var next) (.outer done) (hb_a _ p _ done) (hb_b _ p _ done)
      hD1 (hG.freshOne (t := i64) p) (hw p bs hal hlen m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨c_a, t_a, e_a', rfl, hc_a, ht_a, he_a⟩ := wf_invL h1
    obtain ⟨c_b, t_b, e_b', rfl, hc_b, ht_b, he_b⟩ := wf_invL h2
    dsimp only [wp] at hw ⊢
    rw [← argRel_iout_val hG hc_a, argRel_iout_val hG hc_b] at hw
    exact ⟨fun hc => iht ht_a ht_b hD hG (hw.1 hc), fun hc => ihe he_a he_b hD hG (hw.2 hc)⟩
  | jump j args =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨j_a, args_a, rfl, hj_a, hargs_a⟩ := wf_invL h1
    obtain ⟨j_b, args_b, rfl, hj_b, hargs_b⟩ := wf_invL h2
    dsimp only [wp] at hw ⊢
    rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hw
    exact hD.2.2 j _ _ hj_a hj_b _ m hw
  | ret vs =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 _ hG hw
    obtain ⟨vs_a, rfl, hvs_a⟩ := wf_invL h1
    obtain ⟨vs_b, rfl, hvs_b⟩ := wf_invL h2
    dsimp only [wp] at hw ⊢
    rw [← TRel.iout_vals hG hvs_a, TRel.iout_vals hG hvs_b] at hw; exact hw
  | exit f args =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 _ hG hw
    obtain ⟨args_a, rfl, hargs_a⟩ := wf_invL h1
    obtain ⟨args_b, rfl, hargs_b⟩ := wf_invL h2
    dsimp only [wp] at hw ⊢
    rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hw; exact hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _ h1 _ _ _ hw
    have heq := wf_invL h1; subst heq; exact False.elim hw
  | group bodies k ihb ihk =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    obtain ⟨b_a, k_a, rfl, hb_a, hk_a⟩ := wf_invL h1
    obtain ⟨b_b, k_b, rfl, hb_b, hk_b⟩ := wf_invL h2
    intro Js hclosed_b
    have hD' := hD.append_outer Js
    refine ihk (Js.map fun _ l => .outer l) (hk_a _ Js) (hk_b _ Js) hD' hG (hw Js ?_)
    rw [closed_iff] at hclosed_b ⊢
    intro ts i xs m' hba
    exact hclosed_b i xs m' (ihb (Js.map fun _ l => .outer l) i (freshIVals ts xs next)
      (WfB.get (hb_a _ Js) i _ xs) (WfB.get (hb_b _ Js) i _ xs) hD' (hG.freshIVals xs) hba)

theorem wp_rel_mono {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (e₁ : Expr (IVal Val) (JLabel Cont) rs) :
    ∀ {G : Ctx (IVal Val) Val} {D₁ D₂ : Ctx (JLabel Cont) Cont}
      {e_a e_b : Expr Val Cont rs} {ρ : FEnv} {next : Nat} {m : Mem 64},
    Wf G D₁ e₁ e_a → Wf G D₂ e₁ e_b → RelContD D₁ D₂ → IGood ρ next G →
    wp Γ Q X e_a m → wp Γ Q X e_b m :=
  wp_rel_mono_aux e₁

private def dummyVals0 : (ts : List Ty) → Tup Val ts
  | [] => ()
  | _ :: ts => (default, dummyVals0 ts)

private theorem findFirstJump_mem_ne {G : Ctx (IVal Val) Val}
    {bId : Nat} {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont} (hD₀ : TagContD bId D₀) :
    ∀ (fuel : Nat) {rs : List Ty}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂ →
    ∀ {jTs jId jLbl}, jId ≠ bId → findFirstJump fuel e₁ = some ⟨jTs, jId, jLbl⟩ →
      ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀ := by
  intro fuel; induction fuel generalizing G with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro rs e₁ e₂ hwf jTs jId jLbl hne h
    cases e₁ with
    | let_ _ _ =>
      obtain ⟨_, _, rfl, _, hk⟩ := wf_invL hwf
      exact ih (hk (dummyIVals _ 0) (dummyVals0 _)) hne h
    | jnz _ _ _ =>
      obtain ⟨_, _, _, rfl, _, ht, _⟩ := wf_invL hwf
      exact ih ht hne h
    | jump j₁ _ =>
      cases j₁ with
      | outer _ | loc _ => cases h
      | tag id l =>
        dsimp only [findFirstJump] at h
        obtain ⟨_, _, rfl, hj, _⟩ := wf_invL hwf
        simp only [Option.some.injEq, TaggedTarget.mk.injEq] at h
        rcases h with ⟨rfl, rfl, heq⟩
        have hfl := eq_of_heq heq; subst hfl
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' => have hd := (hD₀.1 _ hj').2; subst hd; exact hj'
    | _ => cases h

private theorem findFirstJumpStore_mem_ne {G : Ctx (IVal Val) Val}
    {bId : Nat} {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont} (hD₀ : TagContD bId D₀) :
    ∀ (fuel : Nat) {rs : List Ty}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂ →
    ∀ {jTs jId jLbl}, jId ≠ bId → findFirstJumpStore fuel e₁ = some ⟨jTs, jId, jLbl⟩ →
      ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀ := by
  intro fuel; induction fuel generalizing G with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro rs e₁ e₂ hwf jTs jId jLbl hne h
    cases e₁ with
    | let_ _ _ =>
      obtain ⟨_, _, rfl, _, hk⟩ := wf_invL hwf
      exact ih (hk (dummyIVals _ 0) (dummyVals0 _)) hne h
    | load _ _ _ =>
      obtain ⟨_, _, rfl, _, hk⟩ := wf_invL hwf
      exact ih (hk (.imm default, .var 0) default) hne h
    | store _ _ _ =>
      obtain ⟨_, _, _, rfl, _, _, hk⟩ := wf_invL hwf
      exact ih hk hne h
    | jump j₁ _ =>
      cases j₁ with
      | outer _ | loc _ => cases h
      | tag id l =>
        dsimp only [findFirstJumpStore] at h
        obtain ⟨_, _, rfl, hj, _⟩ := wf_invL hwf
        simp only [Option.some.injEq, TaggedTarget.mk.injEq] at h
        rcases h with ⟨rfl, rfl, heq⟩
        have hfl := eq_of_heq heq; subst hfl
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' => have hd := (hD₀.1 _ hj').2; subst hd; exact hj'
    | _ => cases h

private theorem armSpec_of_checkArm_tag_ne {rs : List Ty} (jId bId : Nat)
    {jTs : List Ty} (jLbl : Cont jTs) {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {G : Ctx (IVal Val) Val} {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂) (hD₀ : TagContD bId D₀)
    (hne : jId ≠ bId) (hj₀ : ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀)
    {jnzFuel letFuel next rem : Nat} {p : ArmPlan}
    (hc : checkArm (.tag jId jTs) jnzFuel letFuel next e₁ = some (p, rem)) :
    ArmSpec (.jump jLbl) p e₂ :=
  checkArm_peel (.tag jId jTs) (ArmSpec (.jump jLbl))
    (fun hs h => ⟨hs, h⟩) (fun ht he => ⟨ht, he⟩)
    (fun {_ j₁ _ _} hj hcond => by
      cases j₁ with
      | outer _ | loc _ => exact False.elim hcond
      | tag id l =>
        rcases hcond with ⟨rfl, rfl⟩
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' =>
          rcases hD₀.2 hj' hj₀ with ⟨h, heq⟩
          exact ⟨rfl, by simpa using heq⟩)
    (fun h => by cases h) hwf hc

private theorem storeTailSpec_of_checkStoreTail_tag_ne {rs : List Ty} (jId bId : Nat)
    {jTs : List Ty} (jLbl : Cont jTs) {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {G : Ctx (IVal Val) Val} {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂) (hD₀ : TagContD bId D₀)
    (hne : jId ≠ bId) (hj₀ : ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀)
    {letFuel : Nat} {p : StoreTail}
    (hc : checkStoreTail (.tag jId jTs) letFuel e₁ = some p) :
    StoreTailSpec (.jump jLbl) p e₂ :=
  checkStoreTail_peel (.tag jId jTs) (StoreTailSpec (.jump jLbl))
    (fun hs h => ⟨hs, h⟩)
    (fun {_ j₁ _ _} hj hcond => by
      cases j₁ with
      | outer _ | loc _ => exact False.elim hcond
      | tag id l =>
        rcases hcond with ⟨rfl, rfl⟩
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' =>
          rcases hD₀.2 hj' hj₀ with ⟨h, heq⟩
          exact ⟨rfl, by simpa using heq⟩)
    (fun h => by cases h) hwf hc

private theorem tryJnzDiamond_short_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bId next : Nat} {ρ : FEnv} {G : Ctx (IVal Val) Val}
    {J_out c_T c_E : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {c₁ : Arg (IVal Val) .bool} {c₂ : Arg Val .bool}
    {t₁ e₁ : Expr (IVal Val) (JLabel Cont) rs} {t₂ e₂ : Expr Val Cont rs}
    (hc : ArgRel G .bool c₁ c₂)
    (ht : Wf G (⟨[], .tag bId J_out, c_T⟩ :: D₀) t₁ t₂)
    (he : Wf G (⟨[], .tag bId J_out, c_E⟩ :: D₀) e₁ e₂)
    (hD₀ : TagContD bId D₀) (hnoT : noTagJump 32 bId t₁ = true) (hG : IGood ρ next G)
    {m : Mem 64} (hw : wp Γ Q X (.jnz c₂ t₂ e₂) m) {res : Expr Val Cont rs}
    (hd : tryJnzDiamond true next c₁ t₁ e₁ = some res) :
    wp Γ Q X res m := by
  dsimp only [tryJnzDiamond] at hd
  cases hp : tryPureJnzDiamond true next c₁ t₁ e₁ with
  | some rp =>
    rw [hp] at hd; injection hd with hd'; subst hd'
    dsimp only [tryPureJnzDiamond] at hp
    cases hff : findFirstJump 8 t₁ with
    | none =>
      rw [hff] at hp; dsimp only at hp
      cases hsel : isSelectSigWith true rs <;> rw [hsel] at hp
      · simp at hp
      · cases h1 : checkArm .ret 2 4 next t₁ with
        | none => rw [h1] at hp; simp at hp
        | some resT =>
          cases h2 : checkArm .ret 2 4 next e₁ with
          | none => rw [h1, h2] at hp; simp at hp
          | some resE =>
            rw [h1, h2] at hp; simp only [↓reduceIte, Option.some.injEq] at hp; subst hp
            exact hoistJnzArms_wp .ret (isSelectSigWith_imp true rs hsel) resT.1 resE.1 next
              hc ht he (armSpec_of_checkArm_ret ht h1) (armSpec_of_checkArm_ret he h2) hG hw
              fun _ hs => hs
    | some tgt =>
      rcases tgt with ⟨jTs, jId, jLbl⟩
      rw [hff] at hp; dsimp only at hp
      cases hsel : isSelectSigWith true jTs <;> rw [hsel] at hp
      · simp at hp
      · cases h1 : checkArm (.tag jId jTs) 2 4 next t₁ with
        | none => rw [h1] at hp; simp at hp
        | some resT =>
          cases h2 : checkArm (.tag jId jTs) 2 4 next e₁ with
          | none => rw [h1, h2] at hp; simp at hp
          | some resE =>
            rw [h1, h2] at hp; simp only [↓reduceIte, Option.some.injEq] at hp; subst hp
            have hne : jId ≠ bId := findFirstJump_ne_of_noTagJump (by decide) hnoT hff
            have hj₀ := findFirstJump_mem_ne hD₀ 8 ht hne hff
            exact hoistJnzArms_wp (.jump jLbl) (isSelectSigWith_imp true jTs hsel)
              resT.1 resE.1 next hc ht he
              (armSpec_of_checkArm_tag_ne jId bId jLbl ht hD₀ hne hj₀ h1)
              (armSpec_of_checkArm_tag_ne jId bId jLbl he hD₀ hne hj₀ h2) hG hw
              fun sel hs => hs
  | none =>
    rw [hp] at hd
    dsimp only [tryStoreJnzDiamond] at hd
    cases hff : findFirstJumpStore 16 t₁ with
    | none =>
      rw [hff] at hd; dsimp only at hd
      cases hsel : isSelectSigWith true rs <;> rw [hsel] at hd
      · simp at hd
      · simp only [↓reduceIte] at hd
        cases hsp : checkStoreArms true .ret next t₁ e₁ <;> rw [hsp] at hd
        · cases hd
        · rename_i sp
          simp only [Option.map_some, Option.some.injEq] at hd; subst hd
          have hspec := storeDiamondSpec_of_checkStoreArms true .ret .ret next ρ
            (fun hwf => checkStoreTail_peel .ret (StoreTailSpec (rs := rs) .ret)
              (fun hs h => ⟨hs, h⟩)
              (fun {_ j₁ _ _} _ hc' => by cases j₁ <;> exact False.elim hc')
              (fun _ => by dsimp only [StoreTailSpec]) hwf)
            (fun hwf => checkStoreTail_peel .ret (StoreTailSpec (rs := rs) .ret)
              (fun hs h => ⟨hs, h⟩)
              (fun {_ j₁ _ _} _ hc' => by cases j₁ <;> exact False.elim hc')
              (fun _ => by dsimp only [StoreTailSpec]) hwf)
            ht he (symGIn_of_iGood hG) hsp
          exact hoistStoreArms_wp .ret (isSelectSigWith_imp true rs hsel) sp next hc ht he hspec
            hG hw fun _ _ hs' => hs'
    | some tgt =>
      rcases tgt with ⟨jTs, jId, jLbl⟩
      rw [hff] at hd; dsimp only at hd
      cases hsel : isSelectSigWith true jTs <;> rw [hsel] at hd
      · simp at hd
      · simp only [↓reduceIte] at hd
        cases hsp : checkStoreArms true (.tag jId jTs) next t₁ e₁ <;> rw [hsp] at hd
        · cases hd
        · rename_i sp
          simp only [Option.map_some, Option.some.injEq] at hd; subst hd
          have hne : jId ≠ bId := findFirstJumpStore_ne_of_noTagJump (by decide) hnoT hff
          have hj₀ := findFirstJumpStore_mem_ne hD₀ 16 ht hne hff
          have hspec := storeDiamondSpec_of_checkStoreArms true (.tag jId jTs) (.jump jLbl) next ρ
            (fun hwf hc' => storeTailSpec_of_checkStoreTail_tag_ne jId bId jLbl hwf hD₀ hne hj₀ hc')
            (fun hwf hc' => storeTailSpec_of_checkStoreTail_tag_ne jId bId jLbl hwf hD₀ hne hj₀ hc')
            ht he (symGIn_of_iGood hG) hsp
          exact hoistStoreArms_wp (.jump jLbl) (isSelectSigWith_imp true jTs hsel) sp next
            hc ht he hspec hG hw fun sel _ hs' => hs'

private theorem wp_of_isJumpTag0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bId : Nat} {J_out J_src : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {G : Ctx (IVal Val) Val} {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G (⟨[], .tag bId J_out, J_src⟩ :: D₀) e₁ e₂) (hD₀ : TagContD bId D₀)
    (hj0 : isJumpTag0 bId e₁ = true) {m : Mem 64} (hw : wp Γ Q X e₂ m) :
    J_src () m := by
  cases e₁ with
  | @jump ts j₁ _ =>
    cases ts with
    | cons _ _ => cases j₁ <;> cases hj0
    | nil =>
      cases j₁ with
      | outer _ | loc _ => cases hj0
      | tag id l =>
        dsimp only [isJumpTag0] at hj0
        have hid : id = bId := beq_iff_eq.mp hj0; subst hid
        obtain ⟨j₂, args₂, rfl, hj, _⟩ := wf_invL hwf
        cases hj with
        | head => cases args₂; exact hw
        | tail _ hj' => exact absurd (hD₀.1 _ hj').1 (Nat.lt_irrefl id)
  | _ => cases hj0

theorem ifOptShort_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bId : Nat} {J_out J_src : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {b0₁ : Expr (IVal Val) (JLabel Cont) rs} {b0_src : Expr Val Cont rs}
    (hD₀ : TagContD bId D₀) (hnoB : noTagJump 32 bId b0₁ = true)
    (hJ : ∀ u m', J_src u m' → wp Γ Q X b0_src m' ∧ J_out u m') :
    ∀ (fuel : Nat) {G G_d : Ctx (IVal Val) Val}
      {e_d e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
      {next : Nat} {ρ : FEnv} {m : Mem 64},
    noGroupExpr fuel e_d = true →
    Wf G_d (⟨[], .tag bId J_out, J_src⟩ :: D₀) e_d e₂ →
    Wf G (⟨[], .tag bId J_out, J_src⟩ :: D₀) e₁ e₂ →
    Wf G (⟨[], .tag bId J_out, J_out⟩ :: D₀) b0₁ b0_src →
    IGood ρ next G → wp Γ Q X e₂ m →
    wp Γ Q X (ifOptShort bId b0₁ fuel next e₁) m := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hnoG _ _ _ _ _; cases hnoG
  | succ fuel ih =>
    intro G G_d e_d e₁ e₂ next ρ m hnoG hwf_d hwf hb0 hG hw
    cases hwf with
    | let_ hop hk =>
      obtain ⟨_, hk_d, rfl, _, hk_d'⟩ := wf_invR hwf_d
      cases hop with
      | @mk _ _ code _ args₂ hargs =>
        dsimp only [ifOptShort, wp, Op.wp] at hw ⊢
        rw [TRel.iout_vals hG hargs]
        exact OpCode.wp_mono code (vals args₂) (fun r hr =>
          ih hnoG (hk_d' (dummyIVals _ 0) r) (hk (freshIVals _ r next) r)
            (hb0.weaken_G fun _ h => List.mem_append_right _ h) (hG.freshIVals r) hr) hw
    | roAddr _ _ => exact False.elim hw
    | fnAddr _ _ => exact False.elim hw
    | load t ha hk =>
      obtain ⟨_, _, rfl, _, hk_d⟩ := wf_invR hwf_d
      rcases hw with ⟨v, hv, hk2⟩
      dsimp only [ifOptShort, wp]; rw [argRel_iout_val hG ha]
      exact ⟨v, hv, ih hnoG (hk_d (.imm default, .var 0) v) (hk (.var v, .var next) v)
        (hb0.weaken_G fun _ h => List.mem_cons_of_mem _ h) (hG.freshOne v) hk2⟩
    | store hv ha hk =>
      obtain ⟨_, _, _, rfl, _, _, hk_d⟩ := wf_invR hwf_d
      dsimp only [ifOptShort, wp] at hw ⊢
      rw [argRel_iout_val hG hv, argRel_iout_val hG ha]
      exact ⟨hw.1, ih hnoG hk_d hk hb0 hG hw.2⟩
    | call f hargs hk =>
      obtain ⟨_, _, rfl, _, hk_d⟩ := wf_invR hwf_d
      rcases hw with ⟨P, E, hΓ, hP, hE⟩
      dsimp only [ifOptShort, wp]; rw [TRel.iout_vals hG hargs]
      exact ⟨P, E, hΓ, fun r m' hp =>
        ih hnoG (hk_d (dummyIVals _ 0) r) (hk (freshIVals _ r next) r)
          (hb0.weaken_G fun _ h => List.mem_append_right _ h)
          (hG.freshIVals r) (hP r m' hp), hE⟩
    | callTable tbl hidx hargs hk =>
      obtain ⟨_, _, _, rfl, _, _, hk_d⟩ := wf_invR hwf_d
      rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
      dsimp only [ifOptShort, wp]; rw [argRel_iout_val hG hidx, TRel.iout_vals hG hargs]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
        ih hnoG (hk_d (dummyIVals _ 0) r) (hk (freshIVals _ r next) r)
          (hb0.weaken_G fun _ h => List.mem_append_right _ h)
          (hG.freshIVals r) (hP r m' hp), hE⟩
    | callInd _ _ _ => exact False.elim hw
    | stackalloc _ _ _ _ =>
      obtain ⟨_, _, rfl⟩ := wf_invR hwf_d; cases hnoG
    | @jnz _ _ c₁ c₂ t₁ t₂ e₁' e₂' hc ht he =>
      obtain ⟨_, _, _, rfl, _, ht_d, he_d⟩ := wf_invR hwf_d
      dsimp only [noGroupExpr] at hnoG; rw [Bool.and_eq_true] at hnoG
      have hfb : wp Γ Q X (.jnz (iout c₁) (ifOptShort bId b0₁ fuel next t₁)
          (ifOptShort bId b0₁ fuel next e₁')) m := by
        dsimp only [wp] at hw ⊢; rw [argRel_iout_val hG hc]
        exact ⟨fun h => ih hnoG.1 ht_d ht hb0 hG (hw.1 h),
               fun h => ih hnoG.2 he_d he hb0 hG (hw.2 h)⟩
      dsimp only [ifOptShort, tryShortJnz]
      by_cases h1 : (noTagJump 32 bId t₁ && noTagJump 32 bId e₁') = true
      · rw [ite_eq_left h1]
        cases hd : tryJnzDiamond true next c₁ t₁ e₁' with
        | some res =>
          rw [Bool.and_eq_true] at h1
          exact tryJnzDiamond_short_wp hc ht he hD₀ h1.1 hG hw hd
        | none => exact hfb
      · rw [ite_eq_right h1]
        by_cases h2 : (isJumpTag0 bId e₁' && noTagJump 32 bId t₁) = true
        · rw [ite_eq_left h2]
          cases hd : tryJnzDiamond true next c₁ t₁ b0₁ with
          | some res =>
            rw [Bool.and_eq_true] at h2
            have hw' : wp Γ Q X (.jnz c₂ t₂ b0_src) m :=
              ⟨hw.1, fun hcf => (hJ () m (wp_of_isJumpTag0 he hD₀ h2.1 (hw.2 hcf))).1⟩
            exact tryJnzDiamond_short_wp hc ht hb0 hD₀ h2.2 hG hw' hd
          | none => exact hfb
        · rw [ite_eq_right h2]
          by_cases h3 : (isJumpTag0 bId t₁ && noTagJump 32 bId e₁') = true
          · rw [ite_eq_left h3]
            cases hd : tryJnzDiamond true next c₁ b0₁ e₁' with
            | some res =>
              rw [Bool.and_eq_true] at h3
              have hw' : wp Γ Q X (.jnz c₂ b0_src e₂') m :=
                ⟨fun hct => (hJ () m (wp_of_isJumpTag0 ht hD₀ h3.1 (hw.1 hct))).1, hw.2⟩
              exact tryJnzDiamond_short_wp hc hb0 he hD₀ hnoB hG hw' hd
            | none => exact hfb
          · rw [ite_eq_right h3]; exact hfb
    | @jump _ _ _ j₁ j₂ args₁ args₂ hj hargs =>
      cases hj with
      | head =>
        cases args₂
        dsimp only [ifOptShort, unwrapJLabel, wp] at hw ⊢
        exact (hJ () m hw).2
      | tail _ hj' =>
        have hd := hD₀.1 _ hj'
        cases j₁ with
        | outer l =>
          dsimp only at hd; dsimp only [ifOptShort, unwrapJLabel, wp] at hw ⊢
          rw [hd, TRel.iout_vals hG hargs]; exact hw
        | tag _ l =>
          dsimp only at hd; dsimp only [ifOptShort, unwrapJLabel, wp] at hw ⊢
          rw [hd.2, TRel.iout_vals hG hargs]; exact hw
        | loc _ => exact False.elim hd
    | ret hvs =>
      dsimp only [ifOptShort, wp] at hw ⊢; rw [TRel.iout_vals hG hvs]; exact hw
    | exit f hargs =>
      dsimp only [ifOptShort, wp] at hw ⊢; rw [TRel.iout_vals hG hargs]; exact hw
    | hlt => exact hw
    | group _ _ =>
      obtain ⟨_, _, rfl⟩ := wf_invR hwf_d; cases hnoG

end IfOptImpl

end LeanQbe.T
