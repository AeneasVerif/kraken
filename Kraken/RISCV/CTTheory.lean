module

/-!
# Generic Omnisemantic Constant-Time Theory (`Kraken.RISCV.CTTheory`)

Architecture-independent formalization of the core nondeterministic constant-time theory from
**Conoly, Erbsen, and Chlipala (PLDI 2025, `ct.pdf`, arXiv:2504.15550)** inside
`namespace Kraken.RISCV.CT`:
- **Definition 6.2 (`AdmitsLeakTransformRel`)**: generalized heterogeneous, asymmetric,
  `Pub`-indexed leakage-transformation compiler specifications, constant-time preservation
  (`AdmitsLeakTransformRel.preserves_ct`), and sequential pass composition
  (`AdmitsLeakTransformRel.comp`).
- **Definition 6.3 (`AdmitsOracleTransform`)**: oracle-and-leakage transformation specifications
  covering compiler-resolved nondeterminism (`AdmitsOracleTransform.preserves_oracle_ct`,
  `AdmitsOracleTransform.comp`, `AdmitsOracleTransform.of_leakTransform`).
- **§2.2 & Definition 4.1 (`Theory.LeakItem`, `Theory.Oracle`, `Theory.OracleCompat` / `k ~ A`)**:
  interleaved leakage-and-choice traces and oracle compatibility, plus `exists_oracleCompat`.
- **§3.3 & §4 (`Theory.StepKind`, `Theory.EvalNondet` / `⇓`, `Theory.EvalOracle` / `⇓ A`,
  `Theory.EvalOracleStar` / `⇓★A`)**:
  - **Theorem 4.3 (`Theory.theorem_4_3`, Appendix B)**: `(∀ A, ⇓ A (Q A)) ↔ (∀ A, ⇓★A (Q A))`
    with zero typeclass assumptions on `Choice`.
  - **Corollary B.2 (`Theory.corollary_B_2`)**: `(∀ A, ⇓ A Q) ↔ (⇓ Q)`.
  - **`Theory.EvalNondet.forall_comm`**: nonvacuous universal quantifiers commute with `⇓`.
- **§5 (`Theory.PredAction`, `Theory.Predictor`, `Theory.Predicts` / `k ∈ P`,
  `Theory.predictorToOracleFn` / `f_P`)**:
  - **Theorem 5.3 (`Theory.theorem_5_3`)**: `∀ A k, k ~ A → (k ∈ P ↔ f_P(A) = some k)`.
  - **Corollary 5.4 (`Theory.corollary_5_4`)**: exact equivalence for a fixed predictor family `P`
    between predictor CT (`⇓ (k ∈ P(s'))`) and oracle CT (`∀ A, ⇓★A (f_{P(s')}(A) = some k')`),
    establishing the soundness direction predictor CT ⇒ oracle CT (the Theorem 5.5 converse
    synthesizing a predictor from an arbitrary oracle-CT witness is left for future work).

All theorems are strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`), with `0` ISA
dependencies.
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.CT

/-! ## 1. Leakage & Oracle Transformation Compiler Specifications (`ct.pdf` Defs. 6.2 & 6.3) -/

/-- **Generalized Leakage-Transformation Compiler Contract (`ct.pdf` Definition 6.2):**
target execution admits a `Pub`-indexed secret-independent leakage-transformation function
`γ : Pub → SrcTrace → TgtTrace` mapping every source leakage trace to the corresponding target
trace across heterogeneous input/output state types and asymmetric `(Rpre, Rpost)` relations. -/
@[expose] def AdmitsLeakTransformRel
    {Pub SrcIn SrcOut TgtIn TgtOut SrcTrace TgtTrace : Type}
    (evalSrc : SrcIn → (SrcOut → SrcTrace → Prop) → Prop)
    (evalTgt : TgtIn → (TgtOut → TgtTrace → Prop) → Prop)
    (Rpre : Pub → SrcIn → TgtIn → Prop)
    (Rpost : Pub → SrcOut → TgtOut → Prop) : Prop :=
  ∃ γ : Pub → SrcTrace → TgtTrace,
    ∀ (pub : Pub) (s : SrcIn) (t : TgtIn) (Q : SrcOut → SrcTrace → Prop),
      Rpre pub s t → evalSrc s Q →
      evalTgt t (fun t' kL => ∃ s' kH, Rpost pub s' t' ∧ Q s' kH ∧ kL = γ pub kH)

/-- Any pass satisfying `AdmitsLeakTransformRel` preserves single-copy constant time, transforming
the public leakage predictor `pubLeak` into `fun pub => γ pub (pubLeak pub)`. -/
theorem AdmitsLeakTransformRel.preserves_ct
    {Pub Sec SrcIn SrcOut TgtIn TgtOut SrcTrace TgtTrace : Type}
    {evalSrc : SrcIn → (SrcOut → SrcTrace → Prop) → Prop}
    {evalTgt : TgtIn → (TgtOut → TgtTrace → Prop) → Prop}
    {Rpre : Pub → SrcIn → TgtIn → Prop}
    {Rpost : Pub → SrcOut → TgtOut → Prop}
    (hMono : ∀ t (P Q : TgtOut → TgtTrace → Prop),
      (∀ t' k, P t' k → Q t' k) → evalTgt t P → evalTgt t Q)
    (hTrans : AdmitsLeakTransformRel evalSrc evalTgt Rpre Rpost)
    {mkSrc : Pub → Sec → SrcIn} {mkTgt : Pub → Sec → TgtIn}
    {valid : Pub → Sec → Prop}
    {srcPost : Pub → Sec → SrcOut → Prop}
    {pubLeak : Pub → SrcTrace}
    (hR : ∀ pub sec, valid pub sec → Rpre pub (mkSrc pub sec) (mkTgt pub sec))
    (hSrc : ∀ pub sec, valid pub sec →
      evalSrc (mkSrc pub sec) (fun s' kH => srcPost pub sec s' ∧ kH = pubLeak pub)) :
    ∃ γ : Pub → SrcTrace → TgtTrace, ∀ pub sec, valid pub sec →
      evalTgt (mkTgt pub sec)
        (fun t' kL => (∃ s', Rpost pub s' t' ∧ srcPost pub sec s') ∧ kL = γ pub (pubLeak pub)) := by
  obtain ⟨γ, hγ⟩ := hTrans
  refine ⟨γ, fun pub sec hv => ?_⟩
  refine hMono _ _ _ ?_ (hγ pub _ _ _ (hR pub sec hv) (hSrc pub sec hv))
  rintro t' kL ⟨s', kH, hRs', ⟨hpost, rfl⟩, rfl⟩
  exact ⟨⟨s', hRs', hpost⟩, rfl⟩

/-- Sequential composition of two `AdmitsLeakTransformRel` compiler passes. -/
theorem AdmitsLeakTransformRel.comp
    {Pub S₁I S₁O S₂I S₂O S₃I S₃O T₁ T₂ T₃ : Type}
    {eval₁ : S₁I → (S₁O → T₁ → Prop) → Prop}
    {eval₂ : S₂I → (S₂O → T₂ → Prop) → Prop}
    {eval₃ : S₃I → (S₃O → T₃ → Prop) → Prop}
    {Rpre₁₂ : Pub → S₁I → S₂I → Prop} {Rpost₁₂ : Pub → S₁O → S₂O → Prop}
    {Rpre₂₃ : Pub → S₂I → S₃I → Prop} {Rpost₂₃ : Pub → S₂O → S₃O → Prop}
    (hMono₃ : ∀ s (P Q : S₃O → T₃ → Prop), (∀ s' k, P s' k → Q s' k) → eval₃ s P → eval₃ s Q)
    (h₁₂ : AdmitsLeakTransformRel eval₁ eval₂ Rpre₁₂ Rpost₁₂)
    (h₂₃ : AdmitsLeakTransformRel eval₂ eval₃ Rpre₂₃ Rpost₂₃) :
    AdmitsLeakTransformRel eval₁ eval₃
      (fun pub s₁ s₃ => ∃ s₂, Rpre₁₂ pub s₁ s₂ ∧ Rpre₂₃ pub s₂ s₃)
      (fun pub s₁' s₃' => ∃ s₂', Rpost₁₂ pub s₁' s₂' ∧ Rpost₂₃ pub s₂' s₃') := by
  obtain ⟨γ₁, hγ₁⟩ := h₁₂
  obtain ⟨γ₂, hγ₂⟩ := h₂₃
  refine ⟨fun pub => γ₂ pub ∘ γ₁ pub, fun pub s₁ s₃ Q ⟨s₂, hr₁₂, hr₂₃⟩ hev₁ => ?_⟩
  have hev₂ := hγ₁ pub s₁ s₂ Q hr₁₂ hev₁
  have hev₃ := hγ₂ pub s₂ s₃ _ hr₂₃ hev₂
  refine hMono₃ s₃ _ _ ?_ hev₃
  rintro s₃' k₃ ⟨s₂', k₂, hr₂₃', ⟨s₁', k₁, hr₁₂', hq, rfl⟩, rfl⟩
  exact ⟨s₁', k₁, ⟨s₂', hr₁₂', hr₂₃'⟩, hq, rfl⟩

/-- **Oracle-and-Leakage Transformation Compiler Contract (`ct.pdf` Definition 6.3):**
covers passes resolving source-level compiler nondeterminism. There exist a secret-independent
oracle pullback `α : Pub → TgtOracle → SrcOracle` and leakage transformer
`γ : Pub → TgtOracle → SrcTrace → TgtTrace` simulating every target oracle `A_L` via `α pub A_L`. -/
@[expose] def AdmitsOracleTransform
    {Pub SrcOracle TgtOracle SrcIn SrcOut TgtIn TgtOut SrcTrace TgtTrace : Type}
    (evalSrc : SrcOracle → SrcIn → (SrcOut → SrcTrace → Prop) → Prop)
    (evalTgt : TgtOracle → TgtIn → (TgtOut → TgtTrace → Prop) → Prop)
    (Rpre : Pub → SrcIn → TgtIn → Prop)
    (Rpost : Pub → SrcOut → TgtOut → Prop) : Prop :=
  ∃ (α : Pub → TgtOracle → SrcOracle) (γ : Pub → TgtOracle → SrcTrace → TgtTrace),
    ∀ (pub : Pub) (A_L : TgtOracle) (s : SrcIn) (t : TgtIn) (Q : SrcOut → SrcTrace → Prop),
      Rpre pub s t → evalSrc (α pub A_L) s Q →
      evalTgt A_L t (fun t' kL => ∃ s' kH, Rpost pub s' t' ∧ Q s' kH ∧ kL = γ pub A_L kH)

/-- Any pass satisfying `AdmitsOracleTransform` preserves oracle-based constant time
(`f_L pub A_L := (f_H pub (α pub A_L)).map (γ pub A_L)`). -/
theorem AdmitsOracleTransform.preserves_oracle_ct
    {Pub Sec SrcOracle TgtOracle SrcIn SrcOut TgtIn TgtOut SrcTrace TgtTrace : Type}
    {evalSrc : SrcOracle → SrcIn → (SrcOut → SrcTrace → Prop) → Prop}
    {evalTgt : TgtOracle → TgtIn → (TgtOut → TgtTrace → Prop) → Prop}
    {Rpre : Pub → SrcIn → TgtIn → Prop}
    {Rpost : Pub → SrcOut → TgtOut → Prop}
    (hMono : ∀ A_L t (P Q : TgtOut → TgtTrace → Prop),
      (∀ t' k, P t' k → Q t' k) → evalTgt A_L t P → evalTgt A_L t Q)
    (hTrans : AdmitsOracleTransform evalSrc evalTgt Rpre Rpost)
    {mkSrc : Pub → Sec → SrcIn} {mkTgt : Pub → Sec → TgtIn}
    {valid : Pub → Sec → Prop}
    {srcPost : Pub → Sec → SrcOut → Prop}
    {fH : Pub → SrcOracle → Option SrcTrace}
    (hR : ∀ pub sec, valid pub sec → Rpre pub (mkSrc pub sec) (mkTgt pub sec))
    (hSrc : ∀ pub sec A_H, valid pub sec →
      evalSrc A_H (mkSrc pub sec) (fun s' kH => srcPost pub sec s' ∧ fH pub A_H = some kH)) :
    ∃ fL : Pub → TgtOracle → Option TgtTrace, ∀ pub sec A_L, valid pub sec →
      evalTgt A_L (mkTgt pub sec)
        (fun t' kL => (∃ s', Rpost pub s' t' ∧ srcPost pub sec s') ∧ fL pub A_L = some kL) := by
  obtain ⟨α, γ, hαγ⟩ := hTrans
  refine ⟨fun pub A_L => (fH pub (α pub A_L)).map (γ pub A_L), fun pub sec A_L hv => ?_⟩
  refine hMono A_L _ _ _ ?_ (hαγ pub A_L _ _ _ (hR pub sec hv) (hSrc pub sec (α pub A_L) hv))
  rintro t' kL ⟨s', kH, hRs', ⟨hpost, hf⟩, rfl⟩
  exact ⟨⟨s', hRs', hpost⟩, by dsimp only; rw [hf]; rfl⟩

/-- Sequential composition of two `AdmitsOracleTransform` compiler passes. -/
theorem AdmitsOracleTransform.comp
    {Pub O₁ O₂ O₃ S₁I S₁O S₂I S₂O S₃I S₃O T₁ T₂ T₃ : Type}
    {eval₁ : O₁ → S₁I → (S₁O → T₁ → Prop) → Prop}
    {eval₂ : O₂ → S₂I → (S₂O → T₂ → Prop) → Prop}
    {eval₃ : O₃ → S₃I → (S₃O → T₃ → Prop) → Prop}
    {Rpre₁₂ : Pub → S₁I → S₂I → Prop} {Rpost₁₂ : Pub → S₁O → S₂O → Prop}
    {Rpre₂₃ : Pub → S₂I → S₃I → Prop} {Rpost₂₃ : Pub → S₂O → S₃O → Prop}
    (hMono₃ : ∀ A₃ s (P Q : S₃O → T₃ → Prop),
      (∀ s' k, P s' k → Q s' k) → eval₃ A₃ s P → eval₃ A₃ s Q)
    (h₁₂ : AdmitsOracleTransform eval₁ eval₂ Rpre₁₂ Rpost₁₂)
    (h₂₃ : AdmitsOracleTransform eval₂ eval₃ Rpre₂₃ Rpost₂₃) :
    AdmitsOracleTransform eval₁ eval₃
      (fun pub s₁ s₃ => ∃ s₂, Rpre₁₂ pub s₁ s₂ ∧ Rpre₂₃ pub s₂ s₃)
      (fun pub s₁' s₃' => ∃ s₂', Rpost₁₂ pub s₁' s₂' ∧ Rpost₂₃ pub s₂' s₃') := by
  obtain ⟨α₁, γ₁, h₁⟩ := h₁₂
  obtain ⟨α₂, γ₂, h₂⟩ := h₂₃
  refine ⟨fun pub A₃ => α₁ pub (α₂ pub A₃), fun pub A₃ k₁ => γ₂ pub A₃ (γ₁ pub (α₂ pub A₃) k₁),
    fun pub A₃ s₁ s₃ Q ⟨s₂, hr₁₂, hr₂₃⟩ hev₁ => ?_⟩
  have hev₂ := h₁ pub (α₂ pub A₃) s₁ s₂ Q hr₁₂ hev₁
  have hev₃ := h₂ pub A₃ s₂ s₃ _ hr₂₃ hev₂
  refine hMono₃ A₃ s₃ _ _ ?_ hev₃
  rintro s₃' k₃ ⟨s₂', k₂, hr₂₃', ⟨s₁', k₁, hr₁₂', hq, rfl⟩, rfl⟩
  exact ⟨s₁', k₁, ⟨s₂', hr₁₂', hr₂₃'⟩, hq, rfl⟩

/-- Every oracle-free `AdmitsLeakTransformRel` embeds directly into `AdmitsOracleTransform`. -/
theorem AdmitsOracleTransform.of_leakTransform
    {Pub SrcIn SrcOut TgtIn TgtOut SrcTrace TgtTrace : Type}
    {evalSrc : SrcIn → (SrcOut → SrcTrace → Prop) → Prop}
    {evalTgt : TgtIn → (TgtOut → TgtTrace → Prop) → Prop}
    {Rpre : Pub → SrcIn → TgtIn → Prop}
    {Rpost : Pub → SrcOut → TgtOut → Prop}
    (h : AdmitsLeakTransformRel evalSrc evalTgt Rpre Rpost) :
    AdmitsOracleTransform (SrcOracle := Unit) (TgtOracle := Unit)
      (fun _ => evalSrc) (fun _ => evalTgt) Rpre Rpost := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨fun _ _ => (), fun pub _ => γ pub, fun pub _ => hγ pub⟩

/-! ## 2. Nondeterminism Theory: Oracles & Predictors (`ct.pdf` §§2.2, 3.3, 4, 5) -/

namespace Theory

/-- Trace item interleaving observable leakage events `Obs` with compiler-resolved nondeterminism
records `Choice` (`ct.pdf` §2.2, p. 5). -/
inductive LeakItem (Obs Choice : Type) where
  | leak (e : Obs)
  | compNonDet (val : Choice)
  deriving Repr, DecidableEq

/-- Trace of interleaved leakage and compiler-choice items. -/
abbrev NondetTrace (Obs Choice : Type) := List (LeakItem Obs Choice)

/-- Compiler-resolution oracle `A` (`ct.pdf` §3.3): maps the prefix trace accumulated so far to
the next compiler-resolved choice. -/
abbrev Oracle (Obs Choice : Type) := NondetTrace Obs Choice → Choice

/-- **`k ~ A` (`ct.pdf` Definition 4.1):**
trace `k` is compatible with oracle `A` iff every `compNonDet x` item after prefix `k₁` satisfies
`A k₁ = x`. -/
@[expose] def OracleCompat {Obs Choice : Type} (k : NondetTrace Obs Choice)
    (A : Oracle Obs Choice) : Prop :=
  ∀ k₁ x k₂, k = k₁ ++ [.compNonDet x] ++ k₂ → A k₁ = x

theorem oracleCompat_nil {Obs Choice : Type} (A : Oracle Obs Choice) :
    OracleCompat ([] : NondetTrace Obs Choice) A := by
  intro k₁ x k₂ h
  have hlen := congrArg List.length h
  simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
  omega

private theorem append_singleton_split_cases {α : Type} {k k₁ k₂ : List α} {a b : α}
    (h : k ++ [a] = k₁ ++ [b] ++ k₂) :
    (k₂ = [] ∧ k₁ = k ∧ b = a) ∨ ∃ k₂', k₂ = k₂' ++ [a] ∧ k = k₁ ++ [b] ++ k₂' := by
  cases hrev : k₂.reverse with
  | nil =>
    have hk2 : k₂ = [] := List.reverse_eq_nil_iff.mp hrev
    subst hk2
    simp only [List.append_nil] at h
    have hpair := List.append_inj_right' h rfl
    have hleft := List.append_inj_left' h rfl
    injection hpair with hba
    exact Or.inl ⟨rfl, hleft.symm, hba.symm⟩
  | cons last initRev =>
    have hk2 : k₂ = initRev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_cons, List.reverse_reverse] using this
    rw [hk2, ← List.append_assoc] at h
    have hlast := List.append_inj_right' h rfl
    have hpref := List.append_inj_left' h rfl
    injection hlast with hEq
    subst hEq
    exact Or.inr ⟨initRev.reverse, hk2, hpref⟩

theorem oracleCompat_append_leak {Obs Choice : Type} {k : NondetTrace Obs Choice}
    {A : Oracle Obs Choice} (hk : OracleCompat k A) (e : Obs) :
    OracleCompat (k ++ [.leak e]) A := by
  intro k₁ x k₂ h
  rcases append_singleton_split_cases h with ⟨_, _, hcontra⟩ | ⟨k₂', _, hk'⟩
  · cases hcontra
  · exact hk k₁ x k₂' hk'

theorem oracleCompat_append_choice {Obs Choice : Type} {k : NondetTrace Obs Choice}
    {A : Oracle Obs Choice} (hk : OracleCompat k A) :
    OracleCompat (k ++ [.compNonDet (A k)]) A := by
  intro k₁ x k₂ h
  rcases append_singleton_split_cases h with ⟨_, rfl, hEq⟩ | ⟨k₂', _, hk'⟩
  · injection hEq with hx
    exact hx.symm
  · exact hk k₁ x k₂' hk'

/-- Canonical oracle agreeing with a given trace `k` on every `.compNonDet` position. -/
noncomputable def oracleOfTrace {Obs Choice : Type} [hChoice : Nonempty Choice]
    (k : NondetTrace Obs Choice) : Oracle Obs Choice :=
  open Classical in
  fun p =>
    if h : ∃ x k₂, k = p ++ [.compNonDet x] ++ k₂ then
      Classical.choose h
    else
      Classical.choice hChoice

/-- Every trace `k` is compatible with at least one oracle (`ct.pdf` §5.1, Corollary 5.4). -/
theorem oracleCompat_oracleOfTrace {Obs Choice : Type} [Nonempty Choice]
    (k : NondetTrace Obs Choice) : OracleCompat k (oracleOfTrace k) := by
  open Classical in
  intro k₁ x k₂ heq
  unfold oracleOfTrace
  have hex : ∃ y k₂', k = k₁ ++ [.compNonDet y] ++ k₂' := ⟨x, k₂, heq⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨k₂', hy⟩ := Classical.choose_spec hex
  have hjoin : k₁ ++ ([.compNonDet (Classical.choose hex)] ++ k₂') =
      k₁ ++ ([.compNonDet x] ++ k₂) := by
    simp only [← List.append_assoc]
    exact hy.symm.trans heq
  have htail := List.append_cancel_left hjoin
  injection htail with hhd _
  injection hhd

theorem exists_oracleCompat {Obs Choice : Type} [Nonempty Choice]
    (k : NondetTrace Obs Choice) : ∃ A : Oracle Obs Choice, OracleCompat k A :=
  ⟨oracleOfTrace k, oracleCompat_oracleOfTrace k⟩

/-! ### 2.1 Generic Omnisemantics (`⇓`, `⇓ A`, `⇓★A`) & Theorem 4.3 (`ct.pdf` §4 & Appendix B) -/

/-- Abstract single-step descriptor for a language with demonic external nondeterminism
(`silentStep`, `leakStep`), termination (`done`), error stuckness (`stuck`), and
compiler-resolved nondeterminism (`compChoice`, modeling e.g. Bedrock2 `stackalloc`).
- `stuck` models **error stuckness** only (UB / faults — no derivation rule exists in `EvalNondet`
  or `EvalOracle`, so reaching `stuck` is unprovable).
- **Benign stuckness** (vacuous continuation) is represented by `silentStep (fun _ => False)`,
  whose universal quantification over `next` holds vacuously. -/
inductive StepKind (S Obs Choice : Type) where
  | done
  | stuck
  | silentStep (next : S → Prop)
  | leakStep (e : Obs) (next : S → Prop)
  | compChoice (next : Choice → S → Prop)

/-- Nondeterministic omnisemantics `⇓` (`ct.pdf` §2.2 & §3.3): compiler-resolved choices
universally quantify over all `x : Choice` and log `.compNonDet x`. -/
inductive EvalNondet {S Obs Choice : Type} (step : S → StepKind S Obs Choice)
    (Q : S → NondetTrace Obs Choice → Prop) : S → NondetTrace Obs Choice → Prop where
  | done {s k} : step s = .done → Q s k → EvalNondet step Q s k
  | silent {s k next} : step s = .silentStep next →
      (∀ s', next s' → EvalNondet step Q s' k) → EvalNondet step Q s k
  | leak {s k e next} : step s = .leakStep e next →
      (∀ s', next s' → EvalNondet step Q s' (k ++ [.leak e])) → EvalNondet step Q s k
  | choice {s k next} : step s = .compChoice next →
      (∀ x s', next x s' → EvalNondet step Q s' (k ++ [.compNonDet x])) →
      EvalNondet step Q s k

/-- Oracle-determinized omnisemantics `⇓ A` (`ct.pdf` §3.3): compiler-resolved choices pick
`x := A k` and log `.compNonDet (A k)`. -/
inductive EvalOracle {S Obs Choice : Type} (step : S → StepKind S Obs Choice)
    (A : Oracle Obs Choice) (Q : S → NondetTrace Obs Choice → Prop) :
    S → NondetTrace Obs Choice → Prop where
  | done {s k} : step s = .done → Q s k → EvalOracle step A Q s k
  | silent {s k next} : step s = .silentStep next →
      (∀ s', next s' → EvalOracle step A Q s' k) → EvalOracle step A Q s k
  | leak {s k e next} : step s = .leakStep e next →
      (∀ s', next s' → EvalOracle step A Q s' (k ++ [.leak e])) → EvalOracle step A Q s k
  | choice {s k next} : step s = .compChoice next →
      (∀ s', next (A k) s' → EvalOracle step A Q s' (k ++ [.compNonDet (A k)])) →
      EvalOracle step A Q s k

/-- Postcondition-wise oracle omnisemantics `⇓★A` (`ct.pdf` Definition 4.2). -/
@[expose] def EvalOracleStar {S Obs Choice : Type} (step : S → StepKind S Obs Choice)
    (A : Oracle Obs Choice) (Q : S → NondetTrace Obs Choice → Prop)
    (s : S) (k : NondetTrace Obs Choice) : Prop :=
  EvalNondet step (fun s' k' => OracleCompat k' A → Q s' k') s k

theorem EvalNondet.mono {S Obs Choice : Type} {step : S → StepKind S Obs Choice}
    {P Q : S → NondetTrace Obs Choice → Prop} (hPQ : ∀ s k, P s k → Q s k)
    {s : S} {k : NondetTrace Obs Choice} (h : EvalNondet step P s k) :
    EvalNondet step Q s k := by
  induction h with
  | done hs hp => exact .done hs (hPQ _ _ hp)
  | silent hs _ ih => exact .silent hs ih
  | leak hs _ ih => exact .leak hs ih
  | choice hs _ ih => exact .choice hs ih

theorem EvalOracle.mono {S Obs Choice : Type} {step : S → StepKind S Obs Choice}
    {A : Oracle Obs Choice} {P Q : S → NondetTrace Obs Choice → Prop}
    (hPQ : ∀ s k, P s k → Q s k) {s : S} {k : NondetTrace Obs Choice}
    (h : EvalOracle step A P s k) : EvalOracle step A Q s k := by
  induction h with
  | done hs hp => exact .done hs (hPQ _ _ hp)
  | silent hs _ ih => exact .silent hs ih
  | leak hs _ ih => exact .leak hs ih
  | choice hs _ ih => exact .choice hs ih

/-- Nonvacuous universal quantifiers commute with `EvalNondet` (`ct.pdf` §4.3). -/
theorem EvalNondet.forall_comm {ι S Obs Choice : Type} [Nonempty ι]
    (step : S → StepKind S Obs Choice) (Q : ι → S → NondetTrace Obs Choice → Prop)
    (s : S) (k : NondetTrace Obs Choice) :
    (∀ i, EvalNondet step (Q i) s k) ↔ EvalNondet step (fun s' k' => ∀ i, Q i s' k') s k := by
  constructor
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := hall i₀
    induction h0 with
    | @done s k hs _ =>
      refine .done hs fun i => ?_
      cases hall i with
      | done _ hqi => exact hqi
      | silent hs' _ | leak hs' _ | choice hs' _ => rw [hs] at hs'; cases hs'
    | @silent s k next hs _ ih =>
      refine .silent hs fun s' hnext => ih s' hnext fun i => ?_
      cases hall i with
      | silent hs' hsub =>
        rw [hs] at hs'
        injection hs' with hEq
        exact hsub s' (hEq ▸ hnext)
      | done hs' _ | leak hs' _ | choice hs' _ => rw [hs] at hs'; cases hs'
    | @leak s k e next hs _ ih =>
      refine .leak hs fun s' hnext => ih s' hnext fun i => ?_
      cases hall i with
      | leak hs' hsub =>
        rw [hs] at hs'
        injection hs' with he hEq
        subst he
        exact hsub s' (hEq ▸ hnext)
      | done hs' _ | silent hs' _ | choice hs' _ => rw [hs] at hs'; cases hs'
    | @choice s k next hs _ ih =>
      refine .choice hs fun x s' hnext => ih x s' hnext fun i => ?_
      cases hall i with
      | choice hs' hsub =>
        rw [hs] at hs'
        injection hs' with hEq
        exact hsub x s' (hEq ▸ hnext)
      | done hs' _ | silent hs' _ | leak hs' _ => rw [hs] at hs'; cases hs'
  · intro h i
    exact h.mono (fun _ _ hq => hq i)

/-- Lemma B.3 of `ct.pdf`: `⇓` implies `⇓ A` for every oracle `A`. -/
theorem evalOracle_of_evalNondet {S Obs Choice : Type} (step : S → StepKind S Obs Choice)
    (A : Oracle Obs Choice) {Q : S → NondetTrace Obs Choice → Prop}
    {s : S} {k : NondetTrace Obs Choice} (h : EvalNondet step Q s k) :
    EvalOracle step A Q s k := by
  induction h with
  | done hs hq => exact .done hs hq
  | silent hs _ ih => exact .silent hs ih
  | leak hs _ ih => exact .leak hs ih
  | choice hs _ ih => exact .choice hs (fun s' hn => ih (A _) s' hn)

/-- Lemma B.4 of `ct.pdf`: `⇓ A` preserves `OracleCompat · A` along every execution. -/
theorem evalOracle_compat {S Obs Choice : Type} (step : S → StepKind S Obs Choice)
    (A : Oracle Obs Choice) {Q : S → NondetTrace Obs Choice → Prop}
    {s : S} {k : NondetTrace Obs Choice} (h : EvalOracle step A Q s k)
    (hk : OracleCompat k A) :
    EvalOracle step A (fun s' k' => OracleCompat k' A ∧ Q s' k') s k := by
  induction h with
  | done hs hq => exact .done hs ⟨hk, hq⟩
  | silent hs _ ih => exact .silent hs (fun s' hn => ih s' hn hk)
  | leak hs _ ih => exact .leak hs (fun s' hn => ih s' hn (oracleCompat_append_leak hk _))
  | choice hs _ ih => exact .choice hs (fun s' hn => ih s' hn (oracleCompat_append_choice hk))

section ClassicalProofs

open Classical

private noncomputable def badStep {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    (cur : S × NondetTrace Obs Choice) : S × NondetTrace Obs Choice :=
  match step cur.1 with
  | .done | .stuck => cur
  | .silentStep next =>
    if h : ∃ s', next s' ∧ ¬ EvalNondet step P s' cur.2 then
      (Classical.choose h, cur.2)
    else cur
  | .leakStep e next =>
    if h : ∃ s', next s' ∧ ¬ EvalNondet step P s' (cur.2 ++ [.leak e]) then
      (Classical.choose h, cur.2 ++ [.leak e])
    else cur
  | .compChoice next =>
    if h : ∃ x s', next x s' ∧ ¬ EvalNondet step P s' (cur.2 ++ [.compNonDet x]) then
      let x := Classical.choose h
      let s' := Classical.choose (Classical.choose_spec h)
      (s', cur.2 ++ [.compNonDet x])
    else cur

private noncomputable def badSeq {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    (init : S × NondetTrace Obs Choice) : Nat → S × NondetTrace Obs Choice
  | 0 => init
  | n + 1 => badStep step P (badSeq step P init n)

private theorem badStep_preserves_bad {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    {cur : S × NondetTrace Obs Choice} (hbad : ¬ EvalNondet step P cur.1 cur.2) :
    ¬ EvalNondet step P (badStep step P cur).1 (badStep step P cur).2 := by
  unfold badStep
  cases hs : step cur.1 with
  | done | stuck => exact hbad
  | silentStep next =>
    have hex : ∃ s', next s' ∧ ¬ EvalNondet step P s' cur.2 := by
      apply Classical.byContradiction
      intro hno
      exact hbad (.silent hs fun s' hn =>
        Classical.byContradiction fun hnb => hno ⟨s', hn, hnb⟩)
    simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2
  | leakStep e next =>
    have hex : ∃ s', next s' ∧ ¬ EvalNondet step P s' (cur.2 ++ [.leak e]) := by
      apply Classical.byContradiction
      intro hno
      exact hbad (.leak hs fun s' hn =>
        Classical.byContradiction fun hnb => hno ⟨s', hn, hnb⟩)
    simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2
  | compChoice next =>
    have hex : ∃ x s', next x s' ∧ ¬ EvalNondet step P s' (cur.2 ++ [.compNonDet x]) := by
      apply Classical.byContradiction
      intro hno
      exact hbad (.choice hs fun x s' hn =>
        Classical.byContradiction fun hnb => hno ⟨x, s', hn, hnb⟩)
    simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec hex)).2

private theorem badSeq_bad {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    {init : S × NondetTrace Obs Choice} (hbad : ¬ EvalNondet step P init.1 init.2) :
    ∀ n, ¬ EvalNondet step P (badSeq step P init n).1 (badSeq step P init n).2
  | 0 => hbad
  | n + 1 => badStep_preserves_bad step P (badSeq_bad step P hbad n)

private theorem badStep_prefix {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    (cur : S × NondetTrace Obs Choice) :
    ∃ suf, (badStep step P cur).2 = cur.2 ++ suf := by
  unfold badStep
  cases step cur.1 with
  | done | stuck => dsimp only; exact ⟨[], by simp⟩
  | silentStep _ => dsimp only; split <;> exact ⟨[], by simp⟩
  | leakStep e _ =>
    dsimp only
    split
    · exact ⟨[.leak e], rfl⟩
    · exact ⟨[], by simp⟩
  | compChoice _ =>
    dsimp only
    split
    · exact ⟨[.compNonDet _], rfl⟩
    · exact ⟨[], by simp⟩

private theorem badSeq_prefix_le {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    (init : S × NondetTrace Obs Choice) {m n : Nat} (hmn : m ≤ n) :
    ∃ suf, (badSeq step P init n).2 = (badSeq step P init m).2 ++ suf := by
  induction hmn with
  | refl => exact ⟨[], by simp⟩
  | @step n' _ ih =>
    obtain ⟨suf₁, h1⟩ := ih
    obtain ⟨suf₂, h2⟩ := badStep_prefix step P (badSeq step P init n')
    exact ⟨suf₁ ++ suf₂, by simpa [badSeq, h1, List.append_assoc] using h2⟩

private theorem badSeq_len_mono {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice) (P : S → NondetTrace Obs Choice → Prop)
    (init : S × NondetTrace Obs Choice) {m n : Nat} (hmn : m ≤ n) :
    (badSeq step P init m).2.length ≤ (badSeq step P init n).2.length := by
  obtain ⟨suf, hsuf⟩ := badSeq_prefix_le step P init hmn
  rw [hsuf, List.length_append]
  omega

/-- Shared contradiction induction for `theorem_4_3`: if `badSeq` stays inside `InRange` and
agrees with oracle `A` on every `compChoice` step in range, then no `EvalOracle step A Q`
derivation can start from any `(seq n)` in range. -/
private theorem badSeq_evalOracle_contra {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice)
    (P : S → NondetTrace Obs Choice → Prop)
    (init : S × NondetTrace Obs Choice)
    (A : Oracle Obs Choice)
    (QA : S → NondetTrace Obs Choice → Prop)
    (InRange : Nat → Prop)
    (hbad : ∀ n, ¬ EvalNondet step P (badSeq step P init n).1 (badSeq step P init n).2)
    (hdone : ∀ n, InRange n → step (badSeq step P init n).1 = .done →
      QA (badSeq step P init n).1 (badSeq step P init n).2 → False)
    (hnext : ∀ n, InRange n → step (badSeq step P init n).1 ≠ .done → InRange (n + 1))
    (hchoice : ∀ n next, InRange n → step (badSeq step P init n).1 = .compChoice next →
      ∀ x, (badSeq step P init (n + 1)).2 = (badSeq step P init n).2 ++ [.compNonDet x] →
        A (badSeq step P init n).2 = x)
    {s' : S} {k' : NondetTrace Obs Choice} (hev : EvalOracle step A QA s' k') :
    ∀ n, InRange n → badSeq step P init n = (s', k') → False := by
  induction hev with
  | @done s' k' hs hq =>
    intro n hr hseq
    have hs' : step (badSeq step P init n).1 = .done := by rw [hseq]; exact hs
    have hq' : QA (badSeq step P init n).1 (badSeq step P init n).2 := by rw [hseq]; exact hq
    exact hdone n hr hs' hq'
  | @silent s' k' next hs _ ih =>
    intro n hr hseq
    have hs' : step (badSeq step P init n).1 = .silentStep next := by rw [hseq]; exact hs
    have hr' : InRange (n + 1) := hnext n hr (by rw [hs']; intro hc; cases hc)
    have hex : ∃ s₁, next s₁ ∧ ¬ EvalNondet step P s₁ (badSeq step P init n).2 := by
      apply Classical.byContradiction
      intro hno
      exact hbad n (.silent hs' fun s₁ h1 =>
        Classical.byContradiction fun hnb => hno ⟨s₁, h1, hnb⟩)
    have hstep : badSeq step P init (n + 1) = (Classical.choose hex, k') := by
      change badStep step P (badSeq step P init n) = _
      unfold badStep
      rw [hs']; dsimp only; rw [dite_eq_left hex]; simp only [hseq]
    exact ih (Classical.choose hex) (Classical.choose_spec hex).1 (n + 1) hr' hstep
  | @leak s' k' e next hs _ ih =>
    intro n hr hseq
    have hs' : step (badSeq step P init n).1 = .leakStep e next := by rw [hseq]; exact hs
    have hr' : InRange (n + 1) := hnext n hr (by rw [hs']; intro hc; cases hc)
    have hex : ∃ s₁, next s₁ ∧ ¬ EvalNondet step P s₁ ((badSeq step P init n).2 ++ [.leak e]) := by
      apply Classical.byContradiction
      intro hno
      exact hbad n (.leak hs' fun s₁ h1 =>
        Classical.byContradiction fun hnb => hno ⟨s₁, h1, hnb⟩)
    have hstep : badSeq step P init (n + 1) = (Classical.choose hex, k' ++ [.leak e]) := by
      change badStep step P (badSeq step P init n) = _
      unfold badStep
      rw [hs']; dsimp only; rw [dite_eq_left hex]; simp only [hseq]
    exact ih (Classical.choose hex) (Classical.choose_spec hex).1 (n + 1) hr' hstep
  | @choice s' k' next hs _ ih =>
    intro n hr hseq
    have hs' : step (badSeq step P init n).1 = .compChoice next := by rw [hseq]; exact hs
    have hr' : InRange (n + 1) := hnext n hr (by rw [hs']; intro hc; cases hc)
    have hex : ∃ x s₁, next x s₁ ∧
        ¬ EvalNondet step P s₁ ((badSeq step P init n).2 ++ [.compNonDet x]) := by
      apply Classical.byContradiction
      intro hno
      exact hbad n (.choice hs' fun x s₁ h1 =>
        Classical.byContradiction fun hnb => hno ⟨x, s₁, h1, hnb⟩)
    let x := Classical.choose hex
    let s₁ := Classical.choose (Classical.choose_spec hex)
    have hs₁ : next x s₁ := (Classical.choose_spec (Classical.choose_spec hex)).1
    have hstep : badSeq step P init (n + 1) = (s₁, k' ++ [.compNonDet x]) := by
      change badStep step P (badSeq step P init n) = _
      unfold badStep
      rw [hs']; dsimp only; rw [dite_eq_left hex]; dsimp only [x, s₁]; simp only [hseq]
    have hxEq : A k' = x := by
      have hk : (badSeq step P init n).2 = k' := by rw [hseq]
      rw [← hk]
      exact hchoice n next hr hs' x (by rw [hstep, hk])
    exact ih s₁ (hxEq ▸ hs₁) (n + 1) hr' (by simpa [hxEq] using hstep)

/-- **Theorem 4.3 of Conoly-Erbsen-Chlipala (PLDI 2025, `ct.pdf` §4.2 & Appendix B, `<= std3`):**
universal quantification over oracle-determinized semantics `⇓ A` is logically equivalent to
universal quantification over postcondition-wise oracle semantics `⇓★A` (with zero typeclass
assumptions on `Choice`). -/
theorem theorem_4_3 {S Obs Choice : Type}
    (step : S → StepKind S Obs Choice)
    (Q : Oracle Obs Choice → S → NondetTrace Obs Choice → Prop) (s : S) :
    (∀ A, EvalOracle step A (Q A) s []) ↔ (∀ A, EvalOracleStar step A (Q A) s []) := by
  constructor
  · intro hall A₀
    apply Classical.byContradiction
    intro hnot
    let P : S → NondetTrace Obs Choice → Prop := fun s' k' => OracleCompat k' A₀ → Q A₀ s' k'
    let seq := badSeq step P (s, [])
    have hbad : ∀ n, ¬ EvalNondet step P (seq n).1 (seq n).2 := badSeq_bad step P hnot
    have hchoice_unique : ∀ n₁ n₂ next₁ next₂,
        step (seq n₁).1 = .compChoice next₁ →
        step (seq n₂).1 = .compChoice next₂ →
        (seq n₁).2 = (seq n₂).2 → n₁ = n₂ := by
      intro n₁ n₂ next₁ next₂ hs₁ hs₂ heq
      have hinc : ∀ n next, step (seq n).1 = .compChoice next →
          (seq (n + 1)).2.length = (seq n).2.length + 1 := by
        intro n next hs
        have hex : ∃ x s', next x s' ∧ ¬ EvalNondet step P s' ((seq n).2 ++ [.compNonDet x]) := by
          apply Classical.byContradiction
          intro hno
          exact hbad n (.choice hs fun x s' hn =>
            Classical.byContradiction fun hnb => hno ⟨x, s', hn, hnb⟩)
        change (badStep step P (seq n)).2.length = _
        unfold badStep
        rw [hs]
        simp only [hex, ↓reduceDIte, List.length_append, List.length_singleton]
      rcases Nat.lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · have h1 := hinc n₁ next₁ hs₁
        have hle : (seq (n₁ + 1)).2.length ≤ (seq n₂).2.length :=
          badSeq_len_mono step P (s, []) (Nat.succ_le_of_lt hlt)
        have hlenEq : (seq n₁).2.length = (seq n₂).2.length := congrArg List.length heq
        omega
      · rfl
      · have h2 := hinc n₂ next₂ hs₂
        have hle : (seq (n₂ + 1)).2.length ≤ (seq n₁).2.length :=
          badSeq_len_mono step P (s, []) (Nat.succ_le_of_lt hgt)
        have hlenEq : (seq n₁).2.length = (seq n₂).2.length := congrArg List.length heq
        omega
    by_cases hdone : ∃ N, step (seq N).1 = .done
    · obtain ⟨N, hN⟩ := hdone
      have hbadN : ¬ P (seq N).1 (seq N).2 := fun hp => hbad N (.done hN hp)
      have hcompatN : OracleCompat (seq N).2 A₀ :=
        Classical.byContradiction fun hnc => hbadN (fun hc => absurd hc hnc)
      exact badSeq_evalOracle_contra step P (s, []) A₀ (Q A₀) (· ≤ N) hbad
        (fun n _ hs hq => hbad n (.done hs (fun _ => hq)))
        (fun n hn hne => by
          rcases Nat.lt_or_eq_of_le hn with hlt | rfl
          · exact hlt
          · exact absurd hN hne)
        (fun n _ hn hs x hstep2 => by
          have hlt : n < N := by
            rcases Nat.lt_or_eq_of_le hn with hlt | rfl
            · exact hlt
            · rw [hs] at hN; cases hN
          obtain ⟨suf, hsuf⟩ := badSeq_prefix_le step P (s, []) (Nat.succ_le_of_lt hlt)
          exact hcompatN (seq n).2 x suf (by simpa [seq, hstep2] using hsuf))
        (hall A₀) 0 (Nat.zero_le N) rfl
    · let A_seq : Oracle Obs Choice := fun p =>
        if h : ∃ n x, (seq (n + 1)).2 = p ++ [.compNonDet x] ∧ (seq n).2 = p then
          Classical.choose (Classical.choose_spec h)
        else A₀ p
      have hA_choice : ∀ n next, step (seq n).1 = .compChoice next →
          ∀ x, (seq (n + 1)).2 = (seq n).2 ++ [.compNonDet x] → A_seq (seq n).2 = x := by
        intro n next hs x hx
        have hex : ∃ m y, (seq (m + 1)).2 = (seq n).2 ++ [.compNonDet y] ∧
            (seq m).2 = (seq n).2 := ⟨n, x, hx, rfl⟩
        dsimp only [A_seq]
        simp only [hex, ↓reduceDIte]
        let m := Classical.choose hex
        let y := Classical.choose (Classical.choose_spec hex)
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        have hm1 : (seq (m + 1)).2 = (seq n).2 ++ [.compNonDet y] := hspec.1
        have hm2 : (seq m).2 = (seq n).2 := hspec.2
        have hstep_m : ∃ next_m, step (seq m).1 = .compChoice next_m := by
          cases hsm : step (seq m).1 with
          | compChoice next_m => exact ⟨next_m, rfl⟩
          | done | stuck =>
            have hsame : (seq (m + 1)).2 = (seq m).2 := by
              change (badStep step P (seq m)).2 = _; unfold badStep; rw [hsm]
            have hlen := congrArg List.length (hsame.symm.trans hm1)
            have hlen2 : (seq m).2.length = (seq n).2.length := congrArg List.length hm2
            rw [List.length_append, List.length_singleton] at hlen; omega
          | silentStep _ =>
            have hsame : (seq (m + 1)).2 = (seq m).2 := by
              change (badStep step P (seq m)).2 = _; unfold badStep; rw [hsm]; dsimp only
              split <;> rfl
            have hlen := congrArg List.length (hsame.symm.trans hm1)
            have hlen2 : (seq m).2.length = (seq n).2.length := congrArg List.length hm2
            rw [List.length_append, List.length_singleton] at hlen; omega
          | leakStep e _ =>
            have hleak : (seq (m + 1)).2 = (seq m).2 ∨
                (seq (m + 1)).2 = (seq m).2 ++ [.leak e] := by
              change (badStep step P (seq m)).2 = _ ∨ (badStep step P (seq m)).2 = _
              unfold badStep; rw [hsm]; dsimp only; split
              · exact Or.inr rfl
              · exact Or.inl rfl
            rcases hleak with heq | heq
            · have hlen := congrArg List.length (heq.symm.trans hm1)
              have hlen2 : (seq m).2.length = (seq n).2.length := congrArg List.length hm2
              rw [List.length_append, List.length_singleton] at hlen; omega
            · rw [hm2] at heq
              have htail := List.append_cancel_left (heq.symm.trans hm1)
              injection htail with hhd _; cases hhd
        obtain ⟨next_m, hsm⟩ := hstep_m
        have hmn : m = n := hchoice_unique m n next_m next hsm hs hm2
        have hm1' : (seq (n + 1)).2 = (seq n).2 ++ [.compNonDet y] := by simpa [hmn] using hm1
        have htail := List.append_cancel_left (hm1'.symm.trans hx)
        injection htail with hhd _
        injection hhd
      exact badSeq_evalOracle_contra step P (s, []) A_seq (Q A_seq) (fun _ => True) hbad
        (fun n _ hs _ => hdone ⟨n, hs⟩)
        (fun _ _ _ => trivial)
        (fun n next _ hs x hx => hA_choice n next hs x hx)
        (hall A_seq) 0 trivial rfl
  · intro hstar A
    have h1 : EvalOracle step A (fun s' k' => OracleCompat k' A → Q A s' k') s [] :=
      evalOracle_of_evalNondet step A (hstar A)
    have h2 := evalOracle_compat step A h1 (oracleCompat_nil A)
    exact h2.mono (fun _ _ ⟨hc, himp⟩ => himp hc)

/-- **Corollary B.2 of `ct.pdf`:**
for an oracle-independent postcondition `Q`, `(∀ A, ⇓ A Q) ↔ (⇓ Q)`. -/
theorem corollary_B_2 {S Obs Choice : Type} [Nonempty Choice]
    (step : S → StepKind S Obs Choice)
    (Q : S → NondetTrace Obs Choice → Prop) (s : S) :
    (∀ A, EvalOracle step A Q s []) ↔ EvalNondet step Q s [] := by
  constructor
  · intro hall
    have hstar : ∀ A, EvalNondet step (fun s' k' => OracleCompat k' A → Q s' k') s [] :=
      (theorem_4_3 step (fun _ => Q) s).mp hall
    have hcomm := (EvalNondet.forall_comm step _ s []).mp hstar
    exact hcomm.mono fun s' k' h =>
      let ⟨A, hA⟩ := exists_oracleCompat k'
      h A hA
  · intro h A
    exact evalOracle_of_evalNondet step A h

end ClassicalProofs

/-! ### 2.2 Predictors, Theorem 5.3, and Corollary 5.4 (`ct.pdf` §5) -/

/-- Next-event action output by a predictor (`ct.pdf` Definition 5.1). -/
inductive PredAction (Obs : Type) where
  | leak (e : Obs)
  | compNonDet
  | end_
  deriving Repr, DecidableEq

/-- Predictor mapping any trace prefix to its predicted next action (`ct.pdf` Def. 5.1). -/
abbrev Predictor (Obs Choice : Type) := NondetTrace Obs Choice → PredAction Obs

/-- **`k ∈ P` (`ct.pdf` Definition 5.1):** predictor `P` predicts trace `k`. -/
@[expose] def Predicts {Obs Choice : Type} (P : Predictor Obs Choice)
    (k : NondetTrace Obs Choice) : Prop :=
  (∀ k₁ e k₂, k = k₁ ++ [.leak e] ++ k₂ → P k₁ = .leak e) ∧
  (∀ k₁ x k₂, k = k₁ ++ [.compNonDet x] ++ k₂ → P k₁ = .compNonDet) ∧
  P k = .end_

/-- Fuel-bounded execution of predictor `P` with oracle `A` (`ct.pdf` Theorem 5.3 proof). -/
@[expose] def runPredictorFuel {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) : Nat → NondetTrace Obs Choice → Option (NondetTrace Obs Choice)
  | 0, _ => none
  | fuel + 1, acc =>
    match P acc with
    | .end_ => some acc
    | .leak e => runPredictorFuel P A fuel (acc ++ [.leak e])
    | .compNonDet => runPredictorFuel P A fuel (acc ++ [.compNonDet (A acc)])

private theorem runPredictorFuel_mono {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) :
    ∀ {n m : Nat} {acc k : NondetTrace Obs Choice},
      n ≤ m → runPredictorFuel P A n acc = some k → runPredictorFuel P A m acc = some k
  | 0, _, _, _, _, h => by cases h
  | n + 1, m, acc, k, hle, h => by
    cases m with
    | zero => omega
    | succ m' =>
      dsimp only [runPredictorFuel] at h ⊢
      cases hp : P acc with
      | end_ => rw [hp] at h; exact h
      | leak e => rw [hp] at h; exact runPredictorFuel_mono P A (Nat.le_of_succ_le_succ hle) h
      | compNonDet => rw [hp] at h; exact runPredictorFuel_mono P A (Nat.le_of_succ_le_succ hle) h

private theorem runPredictorFuel_det {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) {n₁ n₂ : Nat} {k₁ k₂ : NondetTrace Obs Choice}
    (h₁ : runPredictorFuel P A n₁ [] = some k₁)
    (h₂ : runPredictorFuel P A n₂ [] = some k₂) : k₁ = k₂ := by
  have hm₁ := runPredictorFuel_mono P A (Nat.le_max_left n₁ n₂) h₁
  have hm₂ := runPredictorFuel_mono P A (Nat.le_max_right n₁ n₂) h₂
  have heq := hm₁.symm.trans hm₂
  injection heq

/-- Partial function `f_P : Oracle Obs Choice → Option (NondetTrace Obs Choice)` induced by
predictor `P` (`ct.pdf` Theorem 5.3). -/
noncomputable def predictorToOracleFn {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) : Option (NondetTrace Obs Choice) :=
  open Classical in
  if h : ∃ n k, runPredictorFuel P A n [] = some k then
    some (Classical.choose (Classical.choose_spec h))
  else
    none

theorem predictorToOracleFn_eq_some_iff {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) (k : NondetTrace Obs Choice) :
    predictorToOracleFn P A = some k ↔ ∃ n, runPredictorFuel P A n [] = some k := by
  open Classical in
  constructor
  · intro h
    unfold predictorToOracleFn at h
    split at h
    · rename_i hex
      injection h with hk
      subst hk
      exact ⟨Classical.choose hex, Classical.choose_spec (Classical.choose_spec hex)⟩
    · cases h
  · rintro ⟨n, hn⟩
    unfold predictorToOracleFn
    have hex : ∃ n k', runPredictorFuel P A n [] = some k' := ⟨n, k, hn⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact runPredictorFuel_det P A (Classical.choose_spec (Classical.choose_spec hex)) hn

private theorem runPredictorFuel_of_predicts {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) (k : NondetTrace Obs Choice)
    (hcomp : OracleCompat k A) (hpred : Predicts P k) :
    ∀ (rest acc : NondetTrace Obs Choice), acc ++ rest = k →
      runPredictorFuel P A (rest.length + 1) acc = some k
  | [], acc, heq => by
    have hk : acc = k := by simpa using heq
    subst hk
    simp [runPredictorFuel, hpred.2.2]
  | .leak e :: rest, acc, heq => by
    have hsplit : k = acc ++ [.leak e] ++ rest := by simpa [List.append_assoc] using heq.symm
    have hp : P acc = .leak e := hpred.1 acc e rest hsplit
    simp only [List.length_cons, runPredictorFuel, hp]
    exact runPredictorFuel_of_predicts P A k hcomp hpred rest (acc ++ [.leak e])
      (by simpa [List.append_assoc] using heq)
  | .compNonDet x :: rest, acc, heq => by
    have hsplit : k = acc ++ [.compNonDet x] ++ rest := by simpa [List.append_assoc] using heq.symm
    have hp : P acc = .compNonDet := hpred.2.1 acc x rest hsplit
    have ha : A acc = x := hcomp acc x rest hsplit
    simp only [List.length_cons, runPredictorFuel, hp, ha]
    exact runPredictorFuel_of_predicts P A k hcomp hpred rest (acc ++ [.compNonDet x])
      (by simpa [List.append_assoc] using heq)

private theorem predicts_of_runPredictorFuel {Obs Choice : Type} (P : Predictor Obs Choice)
    (A : Oracle Obs Choice) :
    ∀ (n : Nat) (acc k : NondetTrace Obs Choice),
      (∀ k₁ e k₂, acc = k₁ ++ [.leak e] ++ k₂ → P k₁ = .leak e) →
      (∀ k₁ x k₂, acc = k₁ ++ [.compNonDet x] ++ k₂ → P k₁ = .compNonDet) →
      runPredictorFuel P A n acc = some k → Predicts P k
  | 0, _, _, _, _, h => by cases h
  | n + 1, acc, k, hleak, hnd, h => by
    dsimp only [runPredictorFuel] at h
    cases hp : P acc with
    | end_ =>
      rw [hp] at h
      injection h with hak
      subst hak
      exact ⟨hleak, hnd, hp⟩
    | leak e =>
      rw [hp] at h
      refine predicts_of_runPredictorFuel P A n (acc ++ [.leak e]) k ?_ ?_ h
      · intro k₁ e' k₂ hsp
        rcases append_singleton_split_cases hsp with ⟨_, rfl, hEq⟩ | ⟨k₂', _, hacc⟩
        · injection hEq with hee; subst hee; exact hp
        · exact hleak k₁ e' k₂' hacc
      · intro k₁ x k₂ hsp
        rcases append_singleton_split_cases hsp with ⟨_, _, hcontra⟩ | ⟨k₂', _, hacc⟩
        · cases hcontra
        · exact hnd k₁ x k₂' hacc
    | compNonDet =>
      rw [hp] at h
      refine predicts_of_runPredictorFuel P A n (acc ++ [.compNonDet (A acc)]) k ?_ ?_ h
      · intro k₁ e' k₂ hsp
        rcases append_singleton_split_cases hsp with ⟨_, _, hcontra⟩ | ⟨k₂', _, hacc⟩
        · cases hcontra
        · exact hleak k₁ e' k₂' hacc
      · intro k₁ x k₂ hsp
        rcases append_singleton_split_cases hsp with ⟨_, rfl, _⟩ | ⟨k₂', _, hacc⟩
        · exact hp
        · exact hnd k₁ x k₂' hacc

/-- **Theorem 5.3 of Conoly-Erbsen-Chlipala (PLDI 2025, `ct.pdf` §5, `<= std3`):**
for every predictor `P`, oracle `A`, and trace `k` compatible with `A` (`k ~ A`),
`k ∈ P` iff `f_P(A) = some k`. -/
theorem theorem_5_3 {Obs Choice : Type} (P : Predictor Obs Choice) :
    ∀ (A : Oracle Obs Choice) (k : NondetTrace Obs Choice),
      OracleCompat k A → (Predicts P k ↔ predictorToOracleFn P A = some k) := by
  intro A k hcomp
  rw [predictorToOracleFn_eq_some_iff]
  constructor
  · intro hpred
    exact ⟨k.length + 1, runPredictorFuel_of_predicts P A k hcomp hpred k [] rfl⟩
  · rintro ⟨n, hn⟩
    refine predicts_of_runPredictorFuel P A n [] k ?_ ?_ hn
    · intro k₁ e k₂ h
      have hl := congrArg List.length h; simp at hl
    · intro k₁ x k₂ h
      have hl := congrArg List.length h; simp at hl

/-- **Corollary 5.4 of Conoly-Erbsen-Chlipala (PLDI 2025, `ct.pdf` §5.1, `<= std3`):**
for a fixed predictor family `P`, predictor-based constant-time specifications (`⇓ (k' ∈ P(s'))`)
are logically equivalent to oracle-based constant-time specifications
(`∀ A, ⇓★A (f_{P(s')}(A) = some k')`), establishing the soundness direction predictor CT ⇒ oracle CT
(the Theorem 5.5 converse constructing a predictor from an arbitrary oracle-CT witness is noted as
future work). -/
theorem corollary_5_4 {S Obs Choice : Type} [Nonempty Choice]
    (step : S → StepKind S Obs Choice)
    (P : S → Predictor Obs Choice) (s : S) :
    EvalNondet step (fun s' k' => Predicts (P s') k') s [] ↔
      ∀ A : Oracle Obs Choice,
        EvalOracleStar step A (fun s' k' => predictorToOracleFn (P s') A = some k') s [] := by
  unfold EvalOracleStar
  rw [EvalNondet.forall_comm]
  constructor
  · intro h
    refine h.mono fun s' k' hpred A hcomp => (theorem_5_3 (P s') A k' hcomp).mp hpred
  · intro h
    refine h.mono fun s' k' hall => ?_
    obtain ⟨A, hA⟩ := exists_oracleCompat k'
    exact (theorem_5_3 (P s') A k' hA).mpr (hall A hA)

end Theory

/-! ## 3. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.CT.AdmitsLeakTransformRel.preserves_ct' does not depend on any axioms -/
#guard_msgs in #print axioms Kraken.RISCV.CT.AdmitsLeakTransformRel.preserves_ct

/-- info: 'Kraken.RISCV.CT.AdmitsLeakTransformRel.comp' does not depend on any axioms -/
#guard_msgs in #print axioms Kraken.RISCV.CT.AdmitsLeakTransformRel.comp

/-- info: 'Kraken.RISCV.CT.AdmitsOracleTransform.preserves_oracle_ct' does not depend on any axioms -/
#guard_msgs in #print axioms Kraken.RISCV.CT.AdmitsOracleTransform.preserves_oracle_ct

/-- info: 'Kraken.RISCV.CT.AdmitsOracleTransform.comp' does not depend on any axioms -/
#guard_msgs in #print axioms Kraken.RISCV.CT.AdmitsOracleTransform.comp

/-- info: 'Kraken.RISCV.CT.Theory.theorem_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.Theory.theorem_4_3

/-- info: 'Kraken.RISCV.CT.Theory.corollary_B_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.Theory.corollary_B_2

/-- info: 'Kraken.RISCV.CT.Theory.theorem_5_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.Theory.theorem_5_3

/-- info: 'Kraken.RISCV.CT.Theory.corollary_5_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.Theory.corollary_5_4

end Kraken.RISCV.CT
