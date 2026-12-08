/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Theory
public import LeanQbe.T.Examples.Vibesat.Xor.Cnf1Proofs

/-!
# BreakID Symmetry-Breaking Soundness Proofs (`Vibesat.Sym.TheoryProofs`)

Formally proves (`<= std3`, `0` sorry):
1. **Trick A (`clausesSat_pullback_of_preserves`)**: Subsuming-image clause verification
   (`∀ c ∈ F0, ∃ w ∈ F0, w ⊆ π(c)`) suffices for `ClausesSat α F0 → ClausesSat (pullback π α) F0`
   without clause-bijection or Schreier-Sims group-closure proofs.
2. **Trick B (`vsb1StreamInv_step`, `vsb1StreamInv_equisat`, `sbp_stream_extUnsatSound`)**:
   Simultaneous multi-generator equisatisfiability under a single shared variable order `ord`
   using `lexRank` minimal models and BreakID's 3-clause Tseitin + zero-aux binary encoding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Xor

/-! ## 1. Literal Map, Pullback & Subsuming-Image Automorphism Soundness -/

@[simp] public theorem evalPerm_pos (permVar : Nat → Nat) (v : Nat) :
    evalPerm permVar (2 * v) = permVar v := by
  unfold evalPerm
  have hdiv : (2 * v) / 2 = v := by omega
  have hmod : (2 * v) % 2 = 0 := by omega
  rw [hdiv, hmod, Nat.xor_zero]

public theorem evalPerm_neg (permVar : Nat → Nat) (v : Nat) :
    evalPerm permVar (2 * v + 1) = permVar v ^^^ 1 := by
  unfold evalPerm
  have hdiv : (2 * v + 1) / 2 = v := by omega
  have hmod : (2 * v + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]

private theorem nat_xor1_val (x : Nat) :
    x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  have hd := nat_xor1_div2 x
  have hm := nat_xor1_mod2 x
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have hy : x ^^^ 1 = 2 * ((x ^^^ 1) / 2) + (x ^^^ 1) % 2 := by omega
  split <;> omega

public theorem evalPerm_id_of_fixed {permVar : Nat → Nat} {l : Nat}
    (hf : permVar (l / 2) = 2 * (l / 2)) :
    evalPerm permVar l = l := by
  unfold evalPerm
  rw [hf]
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0, Nat.xor_zero]; omega
  · rw [h1, nat_xor1_val]
    simp only [show (2 * (l / 2)) % 2 = 0 by omega, ↓reduceIte]
    omega

public theorem evalPerm_lt {permVar : Nat → Nat} {twoNv l : Nat}
    (_hl : l < twoNv) (heven : twoNv % 2 = 0)
    (hp : permVar (l / 2) < twoNv) :
    evalPerm permVar l < twoNv := by
  unfold evalPerm
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0, Nat.xor_zero]; exact hp
  · rw [h1, nat_xor1_val]
    split <;> omega

public theorem litEval_pullback (permVar : Nat → Nat) (α : Nat → Bool) (l : Nat) :
    litEval (pullback permVar α) l = litEval α (evalPerm permVar l) := by
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · conv => lhs; unfold litEval; simp [h0, pullback]
    unfold evalPerm; rw [h0, Nat.xor_zero]
  · conv => lhs; unfold litEval; simp [h1, pullback]
    unfold evalPerm; rw [h1, litEval_xor_one]

public theorem clauseSat_pullback_iff (permVar : Nat → Nat) (α : Nat → Bool) (c : List Nat) :
    ClauseSat (pullback permVar α) c ↔ ClauseSat α (c.map (evalPerm permVar)) := by
  unfold ClauseSat
  constructor
  · rintro ⟨l, hl, hev⟩
    rw [litEval_pullback] at hev
    exact ⟨evalPerm permVar l, List.mem_map_of_mem hl, hev⟩
  · rintro ⟨q, hq, hev⟩
    rcases List.mem_map.mp hq with ⟨l, hl, rfl⟩
    rw [← litEval_pullback] at hev
    exact ⟨l, hl, hev⟩

/-- **Trick A**: If every clause `c ∈ cls` has some `w ∈ cls` with `w ⊆ c.map π`, then `pullback π`
maps every satisfying assignment of `cls` to a satisfying assignment of `cls`. -/
public theorem clausesSat_pullback_of_preserves {permVar : Nat → Nat} {cls : List (List Nat)}
    (hp : PermPreservesClauses permVar cls) {α : Nat → Bool}
    (hα : ClausesSat α cls) :
    ClausesSat (pullback permVar α) cls := by
  intro c hc
  rw [clauseSat_pullback_iff]
  obtain ⟨w, hw_mem, hw_sub⟩ := hp c hc
  obtain ⟨q, hq_mem, hq_sat⟩ := hα w hw_mem
  exact ⟨q, hw_sub q hq_mem, hq_sat⟩

/-! ## 2. Shared-Order `lexRank` & Minimal Model Existence -/

public theorem lexRank_lt_pow2 (ord : List Nat) (α : Nat → Bool) :
    lexRank ord α < 2 ^ ord.length := by
  induction ord with
  | nil => simp [lexRank]
  | cons v vs ih =>
    simp only [lexRank, List.length_cons, Nat.pow_succ]
    cases α v <;> simp <;> omega

public theorem lexRank_cons_le {v : Nat} {vs : List Nat} {α β : Nat → Bool}
    (hle : lexRank (v :: vs) α ≤ lexRank (v :: vs) β) :
    (α v = true → β v = true) ∧ (α v = β v → lexRank vs α ≤ lexRank vs β) := by
  have hα := lexRank_lt_pow2 vs α
  have hβ := lexRank_lt_pow2 vs β
  simp only [lexRank] at hle
  cases hvα : α v <;> cases hvβ : β v <;> simp_all <;> omega

/-- Every satisfiable clause list `F0` admits a model `α0` minimizing `lexRank ord` among all
models of `F0`. -/
public theorem exists_min_lexRank_model (ord : List Nat) {F0 : List (List Nat)}
    (hsat : SatExists F0) :
    ∃ α0 : Nat → Bool, IsMinLexModel ord F0 α0 := by
  obtain ⟨αInit, hInit⟩ := hsat
  suffices ∀ r : Nat, (∃ α, ClausesSat α F0 ∧ lexRank ord α = r) →
      ∃ α0, IsMinLexModel ord F0 α0 from
    this (lexRank ord αInit) ⟨αInit, hInit, rfl⟩
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rintro ⟨α, hα, hr⟩
    by_cases hlt : ∃ β, ClausesSat β F0 ∧ lexRank ord β < r
    · obtain ⟨β, hβ, hβlt⟩ := hlt
      exact ih (lexRank ord β) hβlt ⟨β, hβ, rfl⟩
    · refine ⟨α, hα, fun β hβ => ?_⟩
      rw [hr]
      exact Nat.not_lt.mp (fun hc => hlt ⟨β, hβ, hc⟩)

/-! ## 3. Active-Support Prefix Inequality & BreakID 3-Clause Tseitin Extension -/

/-- Recursive lexicographic inequality `(α u_0, ..., α u_{L-1}) ≤_lex (litEval α l_0, ...)`. -/
@[expose] public def PairsLexLe (α : Nat → Bool) : List (Nat × Nat) → Prop
  | [] => True
  | (u, l) :: rest =>
    (α u = true → litEval α l = true) ∧
    (α u = litEval α l → PairsLexLe α rest)

public theorem ordPrefixPairs_lexLe {permVar : Nat → Nat} {ord : List Nat}
    {pairs : List (Nat × Nat)} {α : Nat → Bool}
    (hord : OrdPrefixPairs permVar ord pairs)
    (hle : lexRank ord α ≤ lexRank ord (pullback permVar α)) :
    PairsLexLe α pairs := by
  induction hord with
  | done _ => trivial
  | @skip v ordRest ps hfix _ ih =>
    have hpb : (pullback permVar α) v = α v := by
      unfold pullback
      rw [hfix, litEval_pos]
    have hstep := (lexRank_cons_le hle).2 hpb.symm
    exact ih hstep
  | @take u ordRest ps _ ih =>
    have hcons := lexRank_cons_le hle
    have hpb : (pullback permVar α) u = litEval α (permVar u) := rfl
    rw [hpb] at hcons
    exact ⟨hcons.1, fun heq => ih (hcons.2 heq)⟩

/-- Deterministic assignment extension setting fresh Tseitin variables `[auxVar, auxVar + len)`
to the prefix-equality indicators of `α0` along `(prevU, prevL) :: rest`. -/
@[expose] public def extendTailAux (α0 : Nat → Bool) (auxVar : Nat) (eqPrev : Bool)
    (prevU prevL : Nat) : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], α => α
  | (u, l) :: more, α =>
    let eqNow := eqPrev && (α0 prevU == litEval α0 prevL)
    let α' : Nat → Bool := fun w => if w = auxVar then eqNow else α w
    extendTailAux α0 (auxVar + 1) eqNow u l more α'

private theorem extendTailAux_lt {α0 : Nat → Bool} {auxVar : Nat} {eqPrev : Bool}
    {prevU prevL : Nat} (rest : List (Nat × Nat)) (α : Nat → Bool) {w : Nat}
    (hw : w < auxVar) :
    extendTailAux α0 auxVar eqPrev prevU prevL rest α w = α w := by
  induction rest generalizing auxVar eqPrev prevU prevL α with
  | nil => rfl
  | cons p more ih =>
    rcases p with ⟨u, l⟩
    dsimp only [extendTailAux]
    rw [ih (auxVar := auxVar + 1) _ (by omega)]
    have hne : w ≠ auxVar := by omega
    simp [hne]

private theorem litEval_congr_lt {α β : Nat → Bool} {mv l : Nat}
    (hl : l < 2 * mv) (heq : ∀ v < mv, α v = β v) :
    litEval α l = litEval β l := by
  unfold litEval
  rw [heq (l / 2) (by omega)]

private theorem sbpTailClauses_varsBounded {auxVar prevU prevL : Nat} {prevY? : Option Nat}
    {rest : List (Nat × Nat)} {mv0 : Nat}
    (hmv : mv0 ≤ auxVar)
    (hprev : prevU < mv0 ∧ prevL < 2 * mv0)
    (hpy : ∀ py, prevY? = some py → py < auxVar)
    (hrest : ∀ p ∈ rest, p.1 < mv0 ∧ p.2 < 2 * mv0) :
    VarsBounded (auxVar + rest.length) (sbpTailClauses auxVar prevU prevL prevY? rest) := by
  induction rest generalizing auxVar prevU prevL prevY? with
  | nil => intro _ hc; nomatch hc
  | cons p more ih =>
    rcases p with ⟨u, l⟩
    have hp := hrest (u, l) List.mem_cons_self
    have hmore : ∀ q ∈ more, q.1 < mv0 ∧ q.2 < 2 * mv0 :=
      fun q hq => hrest q (List.mem_cons_of_mem _ hq)
    have ih' := ih (auxVar := auxVar + 1) (prevU := u) (prevL := l) (prevY? := some auxVar)
      (by omega) hp (fun py h => by injection h with h'; omega) hmore
    have hlen : auxVar + ((u, l) :: more).length = (auxVar + 1) + more.length := by
      simp [List.length_cons]; omega
    rw [hlen]
    dsimp only [sbpTailClauses]
    intro c hc lit hlit
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | htail
    · cases hpy_eq : prevY? with
      | none =>
        simp only [hpy_eq, List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl <;> (unfold litVar; omega)
      | some py =>
        have hpy_lt := hpy py hpy_eq
        simp only [hpy_eq, List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl | rfl <;> (unfold litVar; omega)
    · cases hpy_eq : prevY? with
      | none =>
        simp only [hpy_eq, List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl <;> (unfold litVar; omega)
      | some py =>
        have hpy_lt := hpy py hpy_eq
        simp only [hpy_eq, List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl | rfl <;> (unfold litVar; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl <;> (unfold litVar; omega)
    · exact ih' c htail lit hlit

public theorem sbpGenClauses_varsBounded {auxBase mv0 : Nat} {pairs : List (Nat × Nat)}
    (hmv : mv0 ≤ auxBase)
    (hpairs : ∀ p ∈ pairs, p.1 < mv0 ∧ p.2 < 2 * mv0) :
    VarsBounded (auxBase + sbpAuxCount pairs) (sbpGenClauses auxBase pairs) := by
  cases pairs with
  | nil => intro _ hc; nomatch hc
  | cons p0 rest =>
    rcases p0 with ⟨u0, l0⟩
    have hp0 := hpairs (u0, l0) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < mv0 ∧ p.2 < 2 * mv0 :=
      fun p hp => hpairs p (List.mem_cons_of_mem _ hp)
    have htail := sbpTailClauses_varsBounded (prevY? := none) hmv hp0 (by intro _ h; cases h) hrest
    dsimp only [sbpGenClauses, sbpAuxCount]
    intro c hc lit hlit
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl <;> (unfold litVar; omega)
    · exact htail c hc' lit hlit

private theorem sbpTailClauses_sat {α0 : Nat → Bool} {mv0 auxVar prevU prevL : Nat}
    {prevY? : Option Nat} {eqPrev : Bool} {rest : List (Nat × Nat)} {α : Nat → Bool}
    (hmv : mv0 ≤ auxVar)
    (hprev : prevU < mv0 ∧ prevL < 2 * mv0)
    (hrest : ∀ p ∈ rest, p.1 < mv0 ∧ p.2 < 2 * mv0)
    (hα_mv : ∀ v < mv0, α v = α0 v)
    (hpy : match prevY? with
      | none => eqPrev = true
      | some py => py < auxVar ∧ α py = eqPrev)
    (hlex : eqPrev = true → PairsLexLe α0 ((prevU, prevL) :: rest)) :
    ClausesSat (extendTailAux α0 auxVar eqPrev prevU prevL rest α)
      (sbpTailClauses auxVar prevU prevL prevY? rest) := by
  induction rest generalizing auxVar prevU prevL prevY? eqPrev α with
  | nil => exact clausesSat_nil _
  | cons p more ih =>
    rcases p with ⟨u, l⟩
    let eqNow := eqPrev && (α0 prevU == litEval α0 prevL)
    let α' : Nat → Bool := fun w => if w = auxVar then eqNow else α w
    let αEnd := extendTailAux α0 (auxVar + 1) eqNow u l more α'
    have hp := hrest (u, l) List.mem_cons_self
    have hmore : ∀ q ∈ more, q.1 < mv0 ∧ q.2 < 2 * mv0 :=
      fun q hq => hrest q (List.mem_cons_of_mem _ hq)
    have hα'_mv : ∀ v < mv0, α' v = α0 v := by
      intro v hv
      have hne : v ≠ auxVar := by omega
      dsimp only [α']; simp [hne, hα_mv v hv]
    have hlexNow : eqNow = true → PairsLexLe α0 ((u, l) :: more) := by
      intro heq
      dsimp only [eqNow] at heq
      rw [Bool.and_eq_true, beq_iff_eq] at heq
      exact (hlex heq.1).2 heq.2
    have hTailSat : ClausesSat αEnd (sbpTailClauses (auxVar + 1) u l (some auxVar) more) :=
      ih (by omega) hp hmore hα'_mv ⟨by omega, by dsimp only [α']; simp⟩ hlexNow
    have hEnd_lt : ∀ w < auxVar + 1, αEnd w = α' w :=
      fun w hw => extendTailAux_lt more α' hw
    have hEnd_mv : ∀ v < mv0, αEnd v = α0 v :=
      fun v hv => (hEnd_lt v (by omega)).trans (hα'_mv v hv)
    have hEnd_aux : αEnd auxVar = eqNow := by
      rw [hEnd_lt auxVar (by omega)]; dsimp only [α']; simp
    have hprevL_ev : litEval αEnd prevL = litEval α0 prevL :=
      litEval_congr_lt hprev.2 hEnd_mv
    have hl_ev : litEval αEnd l = litEval α0 l :=
      litEval_congr_lt hp.2 hEnd_mv
    dsimp only [sbpTailClauses, extendTailAux]
    change ClausesSat αEnd ([_, _, [2 * auxVar + 1, 2 * u + 1, l]] ++
      sbpTailClauses (auxVar + 1) u l (some auxVar) more)
    rw [clausesSat_append]
    refine ⟨?_, hTailSat⟩
    rw [clausesSat_cons, clausesSat_cons, clausesSat_cons]
    refine ⟨?_, ?_, ?_, clausesSat_nil _⟩
    · -- Clause c1: `[prevL, 2*auxVar]` or `[2*py + 1, prevL, 2*auxVar]`
      cases hpy_eq : prevY? with
      | none =>
        have heqP : eqPrev = true := by simpa [hpy_eq] using hpy
        have h12 := (hlex heqP).1
        by_cases hb : litEval α0 prevL = true
        · exact ⟨prevL, by simp, by rw [hprevL_ev, hb]⟩
        · have hbF : litEval α0 prevL = false := Bool.eq_false_iff.mpr hb
          have haF : α0 prevU = false :=
            Bool.eq_false_iff.mpr (fun haT => by rw [h12 haT] at hbF; cases hbF)
          refine ⟨2 * auxVar, by simp, ?_⟩
          rw [litEval_pos, hEnd_aux]
          dsimp only [eqNow]; simp [heqP, haF, hbF]
      | some py =>
        have ⟨hpy_lt, hpy_val⟩ : py < auxVar ∧ α py = eqPrev := by simpa [hpy_eq] using hpy
        have hEnd_py : αEnd py = eqPrev := by
          rw [hEnd_lt py (by omega)]; dsimp only [α']
          have hne : py ≠ auxVar := by omega
          simp [hne, hpy_val]
        cases heqP : eqPrev with
        | false =>
          refine ⟨2 * py + 1, by simp, ?_⟩
          rw [litEval_neg, hEnd_py, heqP]; rfl
        | true =>
          have h12 := (hlex heqP).1
          by_cases hb : litEval α0 prevL = true
          · exact ⟨prevL, by simp, by rw [hprevL_ev, hb]⟩
          · have hbF : litEval α0 prevL = false := Bool.eq_false_iff.mpr hb
            have haF : α0 prevU = false :=
              Bool.eq_false_iff.mpr (fun haT => by rw [h12 haT] at hbF; cases hbF)
            refine ⟨2 * auxVar, by simp, ?_⟩
            rw [litEval_pos, hEnd_aux]
            dsimp only [eqNow]; simp [heqP, haF, hbF]
    · -- Clause c2: `[2*prevU + 1, 2*auxVar]` or `[2*py + 1, 2*prevU + 1, 2*auxVar]`
      cases hpy_eq : prevY? with
      | none =>
        have heqP : eqPrev = true := by simpa [hpy_eq] using hpy
        have h12 := (hlex heqP).1
        by_cases ha : α0 prevU = true
        · have hbT : litEval α0 prevL = true := h12 ha
          refine ⟨2 * auxVar, by simp, ?_⟩
          rw [litEval_pos, hEnd_aux]
          dsimp only [eqNow]; simp [heqP, ha, hbT]
        · have haF : α0 prevU = false := Bool.eq_false_iff.mpr ha
          refine ⟨2 * prevU + 1, by simp, ?_⟩
          rw [litEval_neg, hEnd_mv prevU hprev.1, haF]; rfl
      | some py =>
        have ⟨hpy_lt, hpy_val⟩ : py < auxVar ∧ α py = eqPrev := by simpa [hpy_eq] using hpy
        have hEnd_py : αEnd py = eqPrev := by
          rw [hEnd_lt py (by omega)]; dsimp only [α']
          have hne : py ≠ auxVar := by omega
          simp [hne, hpy_val]
        cases heqP : eqPrev with
        | false =>
          refine ⟨2 * py + 1, by simp, ?_⟩
          rw [litEval_neg, hEnd_py, heqP]; rfl
        | true =>
          have h12 := (hlex heqP).1
          by_cases ha : α0 prevU = true
          · have hbT : litEval α0 prevL = true := h12 ha
            refine ⟨2 * auxVar, by simp, ?_⟩
            rw [litEval_pos, hEnd_aux]
            dsimp only [eqNow]; simp [heqP, ha, hbT]
          · have haF : α0 prevU = false := Bool.eq_false_iff.mpr ha
            refine ⟨2 * prevU + 1, by simp, ?_⟩
            rw [litEval_neg, hEnd_mv prevU hprev.1, haF]; rfl
    · -- Clause c3: `[2*auxVar + 1, 2*u + 1, l]`
      by_cases heqN : eqNow = true
      · have hu_le := (hlexNow heqN).1
        by_cases hu : α0 u = true
        · exact ⟨l, by simp, by rw [hl_ev, hu_le hu]⟩
        · have huF : α0 u = false := Bool.eq_false_iff.mpr hu
          refine ⟨2 * u + 1, by simp, ?_⟩
          rw [litEval_neg, hEnd_mv u hp.1, huF]; rfl
      · have heqNF : eqNow = false := Bool.eq_false_iff.mpr heqN
        refine ⟨2 * auxVar + 1, by simp, ?_⟩
        rw [litEval_neg, hEnd_aux, heqNF]; rfl

/-! ## 4. Multi-Generator Streaming Equisatisfiability & `ExtUnsatSound` -/

public theorem vsb1StreamInv_init {mv0 : Nat} (ord : List Nat) {F0 : List (List Nat)}
    (hb : VarsBounded mv0 F0) :
    Vsb1StreamInv mv0 ord F0 mv0 F0 :=
  { mv_le := Nat.le_refl _
    vars_bounded := hb
    sat_to_base := fun _ h => h
    min_extends := fun α0 hmin => ⟨α0, fun _ _ => rfl, hmin.1⟩ }

/-- **Trick B Inductive Step**: Appending BreakID's lex-leader SBP clauses for any verified
generator `permVar` of `F0` along shared order `ord` preserves `Vsb1StreamInv`. -/
public theorem vsb1StreamInv_step {mv0 : Nat} {ord : List Nat} {F0 : List (List Nat)}
    {curMv : Nat} {Facc : List (List Nat)} {permVar : Nat → Nat} {pairs : List (Nat × Nat)}
    (hinv : Vsb1StreamInv mv0 ord F0 curMv Facc)
    (hpres : PermPreservesClauses permVar F0)
    (hord : OrdPrefixPairs permVar ord pairs)
    (hpairs : ∀ p ∈ pairs, p.1 < mv0 ∧ p.2 < 2 * mv0) :
    Vsb1StreamInv mv0 ord F0 (curMv + sbpAuxCount pairs)
      (Facc ++ sbpGenClauses curMv pairs) := by
  refine
    { mv_le := Nat.le_trans hinv.mv_le (Nat.le_add_right _ _)
      vars_bounded := varsBounded_append
        (varsBounded_mono (Nat.le_add_right _ _) hinv.vars_bounded)
        (sbpGenClauses_varsBounded hinv.mv_le hpairs)
      sat_to_base := fun α hα => hinv.sat_to_base α ((clausesSat_append α _ _).mp hα).1
      min_extends := ?_ }
  intro α0 hmin
  obtain ⟨αCur, hαCur_mv, hαCur_sat⟩ := hinv.min_extends α0 hmin
  have hpb_sat : ClausesSat (pullback permVar α0) F0 :=
    clausesSat_pullback_of_preserves hpres hmin.1
  have hrank_le : lexRank ord α0 ≤ lexRank ord (pullback permVar α0) :=
    hmin.2 (pullback permVar α0) hpb_sat
  have hpairs_lex : PairsLexLe α0 pairs := ordPrefixPairs_lexLe hord hrank_le
  cases pairs with
  | nil =>
    exact ⟨αCur, hαCur_mv, by simpa [sbpGenClauses] using hαCur_sat⟩
  | cons p0 rest =>
    rcases p0 with ⟨u0, l0⟩
    have hp0 := hpairs (u0, l0) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < mv0 ∧ p.2 < 2 * mv0 :=
      fun p hp => hpairs p (List.mem_cons_of_mem _ hp)
    let αExt := extendTailAux α0 curMv true u0 l0 rest αCur
    have hExt_cur : ∀ w < curMv, αExt w = αCur w :=
      fun w hw => extendTailAux_lt rest αCur hw
    have hExt_mv0 : ∀ v < mv0, αExt v = α0 v :=
      fun v hv => (hExt_cur v (Nat.lt_of_lt_of_le hv hinv.mv_le)).trans (hαCur_mv v hv)
    have hFacc_sat : ClausesSat αExt Facc :=
      (clausesSat_congr_vars hinv.vars_bounded (fun v hv => (hExt_cur v hv).symm)).mp hαCur_sat
    have hHead_sat : ClauseSat αExt [2 * u0 + 1, l0] := by
      by_cases hu0 : α0 u0 = true
      · have hl0 := hpairs_lex.1 hu0
        refine ⟨l0, by simp, ?_⟩
        rw [litEval_congr_lt hp0.2 hExt_mv0, hl0]
      · have hu0F : α0 u0 = false := Bool.eq_false_iff.mpr hu0
        refine ⟨2 * u0 + 1, by simp, ?_⟩
        rw [litEval_neg, hExt_mv0 u0 hp0.1, hu0F]; rfl
    have hTail_sat : ClausesSat αExt (sbpTailClauses curMv u0 l0 none rest) :=
      sbpTailClauses_sat hinv.mv_le hp0 hrest hαCur_mv rfl (fun _ => hpairs_lex)
    refine ⟨αExt, hExt_mv0, ?_⟩
    rw [clausesSat_append]
    exact ⟨hFacc_sat, (clausesSat_cons αExt _ _).mpr ⟨hHead_sat, hTail_sat⟩⟩

/-- Exact bidirectional equisatisfiability of `VSB1` symmetry breaking
(`SatExists Facc ↔ SatExists F0`). -/
public theorem vsb1StreamInv_equisat {mv0 : Nat} {ord : List Nat} {F0 : List (List Nat)}
    {curMv : Nat} {Facc : List (List Nat)}
    (hinv : Vsb1StreamInv mv0 ord F0 curMv Facc) :
    SatExists Facc ↔ SatExists F0 := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, hinv.sat_to_base α hα⟩
  · intro hsat
    obtain ⟨α0, hmin⟩ := exists_min_lexRank_model ord hsat
    obtain ⟨αExt, _, hExt_sat⟩ := hinv.min_extends α0 hmin
    exact ⟨αExt, hExt_sat⟩

public theorem vsb1StreamInv_unsat_iff {mv0 : Nat} {ord : List Nat} {F0 : List (List Nat)}
    {curMv : Nat} {Facc : List (List Nat)}
    (hinv : Vsb1StreamInv mv0 ord F0 curMv Facc) :
    (cnfOfClauses Facc).Unsat ↔ (cnfOfClauses F0).Unsat := by
  rw [unsat_cnfOfClauses_iff, unsat_cnfOfClauses_iff, vsb1StreamInv_equisat hinv]

/-- Direct `Kissat.Ref.ExtUnsatSound` bridge for `VSB1` symmetry breaking. -/
public theorem sbp_stream_extUnsatSound {F_orig : CNF Nat} {mv0 : Nat} {ord : List Nat}
    {F0 : List (List Nat)} {curMv : Nat} {Facc : List (List Nat)}
    (hOrig : ExtUnsatSound F_orig mv0 F0)
    (hinv : Vsb1StreamInv mv0 ord F0 curMv Facc) :
    ExtUnsatSound F_orig curMv Facc :=
  ⟨hinv.vars_bounded, fun hu => hOrig.2 ((vsb1StreamInv_unsat_iff hinv).mp hu)⟩

end LeanQbe.T.Examples.Vibesat.Sym
