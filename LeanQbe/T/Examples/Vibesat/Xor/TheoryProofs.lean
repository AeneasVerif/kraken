/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Theory
public import LeanQbe.T.Examples.Vibesat.Xor.Cnf1Proofs
public import LeanQbe.T.Examples.Vibesat.Proofs.Lib.XorF2

/-!
# `VXG2` Subsumption-Tolerant $\mathbb{F}_2$ / Watched-Gauss Soundness Proofs
(`Vibesat.Xor.TheoryProofs`)

Formally proves (`<= std3`, `0` sorry):
1. `u64` parity-mask (`k ∈ [1..6]`) and SWAR popcount identities.
2. **Subsumption-tolerant** XOR extraction soundness (`xorRowEntailed_of_subsumed_parityMask64`):
   any subclause `c' ⊆ xorMaskClause vs m` (modulo certified `vals` units) suffices for `k ≤ 6`.
3. BCP unit/conflict soundness and sparse `mrk`-toggle $\mathbb{F}_2$ Gauss-Jordan soundness.
4. **Stage 2 trail-relative parity-reason & conflict clause soundness** (`gaussReasonClause_sound`):
   unconditional entailment `F0 ⊨ gaussReasonClause` for watched-Gauss CDCL clauses.
5. Exact model-preserving equisatisfiability (`vxg2StreamInv_equisat`) & `ExtUnsatSound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. `u64` Parity Masks (`k ∈ [1..6]`) & SWAR Popcount -/

private theorem popcnt32_fin64 :
    ∀ k : Fin 7, ∀ m : Fin 64, m.val < 2 ^ k.val →
      ((vxg2Popcnt32 (BitVec.ofNat 32 m.val) &&& 1#32) == 1#32) = maskParity k.val m.val := by
  decide

public theorem vxg2Popcnt32_and1_eq_maskParity {k m : Nat} (hk : k ≤ 6) (hm : m < 2 ^ k) :
    ((vxg2Popcnt32 (BitVec.ofNat 32 m) &&& 1#32) == 1#32) = maskParity k m := by
  have hm64 : m < 64 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk)
  exact popcnt32_fin64 ⟨k, by omega⟩ ⟨m, hm64⟩ hm

private theorem parityMask64_fin64 :
    ∀ k : Fin 7, 1 ≤ k.val → ∀ rhs : Bool, ∀ m : Fin 64, m.val < 2 ^ k.val →
      ((parityMask64 k.val rhs).getLsbD m.val = true ↔ maskParity k.val m.val = !rhs) := by
  decide

public theorem parityMask64_getLsbD_iff {k : Nat} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (rhs : Bool) {m : Nat} (hm : m < 2 ^ k) :
    (parityMask64 k rhs).getLsbD m = true ↔ maskParity k m = !rhs := by
  have hm64 : m < 64 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk6)
  exact parityMask64_fin64 ⟨k, by omega⟩ hk1 rhs ⟨m, hm64⟩ hm

/-! ## 2. Subsumption-Tolerant Clause-Subset XOR Extraction (`k ∈ [1..6]`) -/

public theorem xor1_lt_even {twoNv l : Nat} (hl : l < twoNv) (heven : twoNv % 2 = 0) :
    l ^^^ 1 < twoNv := by
  have hd := nat_xor1_div2 l
  have hm := nat_xor1_mod2 l
  have h1 : l = 2 * (l / 2) + l % 2 := by omega
  have h2 : l ^^^ 1 = 2 * ((l ^^^ 1) / 2) + (l ^^^ 1) % 2 := by omega
  omega

/-- Subsumption-tolerant parity-slot soundness: if `c ∈ F0` has every literal either falsified by
a certified unit in `vals` or present in `xorMaskClause vs m`, then `F0` entails
`xorMaskClause vs m`. -/
public theorem clauseSat_xorMask_of_subsumes {F0 : List (List Nat)} {nv m : Nat}
    {vals : List (BitVec 32)} {vs c : List Nat}
    (hv : ValsSound F0 (2 * nv) vals)
    (hc_mem : c ∈ F0)
    (hc_bnd : ∀ l ∈ c, l < 2 * nv)
    (hsub : ClauseSubsumesXorMask vals vs m c) :
    ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α (xorMaskClause vs m) := by
  intro α hα
  obtain ⟨l, hl_in, hl_ev⟩ := hα c hc_mem
  rcases hsub l hl_in with hfalse | hmask
  · have hlt_neg : l ^^^ 1 < 2 * nv := xor1_lt_even (hc_bnd l hl_in) (by omega)
    have hneg_true : litEval α (l ^^^ 1) = true := hv (l ^^^ 1) hlt_neg hfalse α hα
    rw [litEval_xor_one, hl_ev] at hneg_true
    cases hneg_true
  · exact ⟨l, hmask, hl_ev⟩

/-- A `u64` seen-bitmask covering `parityMask64 vs.length rhs` (`1 ≤ vs.length ≤ 6`) via
subsumption-tolerant clause evidence certifies `XorRowEntailed F0 ⟨vs, rhs⟩`. -/
public theorem xorRowEntailed_of_subsumed_parityMask64 {F0 : List (List Nat)} {vs : List Nat}
    {seen : BitVec 64} {rhs : Bool}
    (hk1 : 1 ≤ vs.length) (hk6 : vs.length ≤ 6)
    (hpm : (seen &&& parityMask64 vs.length rhs) = parityMask64 vs.length rhs)
    (hent : ∀ m < 2 ^ vs.length, seen.getLsbD m = true →
      ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α (xorMaskClause vs m)) :
    XorRowEntailed F0 ⟨vs, rhs⟩ := by
  intro α hα
  obtain ⟨m, hm, hmatch⟩ := eval_alpha_mask_match (α := α) (vs := vs)
  rw [xorEvalVars_eq_maskParity_of_match hmatch]
  refine Classical.byContradiction fun hne => ?_
  have hmp : maskParity vs.length m = !rhs := by
    cases rhs <;> cases h : maskParity vs.length m <;> simp_all
  have hbit_pm : (parityMask64 vs.length rhs).getLsbD m = true :=
    (parityMask64_getLsbD_iff hk1 hk6 rhs hm).mpr hmp
  have hbit_seen : seen.getLsbD m = true := by
    have h0 := congrArg (fun bv : BitVec 64 => bv.getLsbD m) hpm
    simp only [BitVec.getLsbD_and, hbit_pm, Bool.and_true] at h0
    exact h0
  have hsat := (clauseSat_iff_cnfClause α (xorMaskClause vs m)).mp (hent m hm hbit_seen α hα)
  rw [clause_sat_cnfClause_iff] at hsat
  rcases hsat with ⟨l, hl, hsl⟩
  simp only [xorMaskClause, List.mem_map, List.mem_range] at hl
  rcases hl with ⟨i, hi, rfl⟩
  rw [List.getElem?_eq_getElem hi, Option.getD_some, litVar_mkLit, litSign_mkLit,
    hmatch i hi] at hsl
  cases ((m >>> i) % 2 == 1) <;> simp_all

/-! ## 3. BCP Unit / Conflict Soundness -/

public theorem valsSound_zero (F0 : List (List Nat)) (twoNv : Nat) (vals : List (BitVec 32))
    (hz : ∀ l < twoNv, vals.getD l 0#32 = 0#32) :
    ValsSound F0 twoNv vals := by
  intro l hl hne
  exact absurd (hz l hl) hne

public theorem valsSound_set {F0 : List (List Nat)} {twoNv u : Nat} {vals : List (BitVec 32)}
    {w : BitVec 32}
    (hv : ValsSound F0 twoNv vals)
    (hu_ent : ∀ α : Nat → Bool, ClausesSat α F0 → litEval α u = true) :
    ValsSound F0 twoNv (vals.set u w) := by
  intro l hl hne α hα
  by_cases hlu : l = u
  · subst hlu; exact hu_ent α hα
  · have hget : (vals.set u w).getD l 0#32 = vals.getD l 0#32 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hlu)]
    exact hv l hl (hget ▸ hne) α hα

public theorem unsat_of_conflicting_vals {F0 : List (List Nat)} {nv u : Nat}
    {vals : List (BitVec 32)}
    (hv : ValsSound F0 (2 * nv) vals)
    (hu_lt : u < 2 * nv)
    (hu_ent : ∀ α : Nat → Bool, ClausesSat α F0 → litEval α u = true)
    (hneg : vals.getD (u ^^^ 1) 0#32 ≠ 0#32) :
    ¬SatExists F0 := by
  rintro ⟨α, hα⟩
  have h1 := hu_ent α hα
  have h2 := hv (u ^^^ 1) (xor1_lt_even hu_lt (by omega)) hneg α hα
  rw [litEval_xor_one, h1] at h2
  cases h2

public theorem unsat_of_bcp_conflict {F0 : List (List Nat)} {nv : Nat}
    {vals : List (BitVec 32)} {c : List Nat}
    (hv : ValsSound F0 (2 * nv) vals)
    (hc_mem : c ∈ F0)
    (hc_bnd : ∀ l ∈ c, l < 2 * nv)
    (hfalse : ∀ l ∈ c, vals.getD (l ^^^ 1) 0#32 ≠ 0#32) :
    ¬SatExists F0 := by
  rintro ⟨α, hα⟩
  obtain ⟨l, hl_in, hl_ev⟩ := hα c hc_mem
  have hneg := hv (l ^^^ 1) (xor1_lt_even (hc_bnd l hl_in) (by omega)) (hfalse l hl_in) α hα
  rw [litEval_xor_one, hl_ev] at hneg
  cases hneg

public theorem bcp_unit_entailed {F0 : List (List Nat)} {nv u : Nat}
    {vals : List (BitVec 32)} {c : List Nat}
    (hv : ValsSound F0 (2 * nv) vals)
    (hc_mem : c ∈ F0)
    (hc_bnd : ∀ l ∈ c, l < 2 * nv)
    (hother : ∀ l ∈ c, l = u ∨ vals.getD (l ^^^ 1) 0#32 ≠ 0#32) :
    ∀ α : Nat → Bool, ClausesSat α F0 → litEval α u = true := by
  intro α hα
  obtain ⟨l, hl_in, hl_ev⟩ := hα c hc_mem
  rcases hother l hl_in with rfl | hneg_nz
  · exact hl_ev
  · have hneg := hv (l ^^^ 1) (xor1_lt_even (hc_bnd l hl_in) (by omega)) hneg_nz α hα
    rw [litEval_xor_one, hl_ev] at hneg
    cases hneg

/-! ## 4. Sparse `mrk`-Toggle $\mathbb{F}_2$ Linear Combination Soundness -/

public theorem xorMrk32Sum_zero {mrk : List (BitVec 32)} (α : Nat → Bool) {nv : Nat}
    (hz : ∀ v < nv, mrk.getD v 0#32 = 0#32) :
    xorMrk32Sum mrk α nv = false := by
  unfold xorMrk32Sum
  suffices ∀ k ≤ nv, (List.range k).foldl
      (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false = false from
    this nv (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_lt hk), hz k hk]
    rfl

private theorem foldl_xor_shift_mrk (mrk : List (BitVec 32)) (α : Nat → Bool)
    (xs : List Nat) (b : Bool) :
    xs.foldl (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) b =
      (b != xs.foldl (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false) := by
  induction xs generalizing b with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, Bool.false_bne]
    cases hm : (mrk.getD v 0#32 != 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih b
    · simp only [↓reduceIte]
      rw [ih (b != α v), ih (α v), Bool.bne_assoc]

public theorem xorMrk32Sum_toggle {mrk : List (BitVec 32)} (α : Nat → Bool) {nv bv : Nat}
    (hbv : bv < nv) (hmlen : nv ≤ mrk.length)
    (h01 : mrk.getD bv 0#32 = 0#32 ∨ mrk.getD bv 0#32 = 1#32) :
    xorMrk32Sum (mrk.set bv (mrk.getD bv 0#32 ^^^ 1#32)) α nv =
      (xorMrk32Sum mrk α nv != α bv) := by
  let mrk' := mrk.set bv (mrk.getD bv 0#32 ^^^ 1#32)
  have hget_self : mrk'.getD bv 0#32 = mrk.getD bv 0#32 ^^^ 1#32 := by
    dsimp only [mrk']
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : bv < mrk.length)]
  have hget_ne : ∀ u, u ≠ bv → mrk'.getD u 0#32 = mrk.getD u 0#32 := by
    intro u hne
    dsimp only [mrk']
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]
  change xorMrk32Sum mrk' α nv = (xorMrk32Sum mrk α nv != α bv)
  unfold xorMrk32Sum
  suffices ∀ k ≤ nv,
      (List.range k).foldl
        (fun acc v => if mrk'.getD v 0#32 != 0#32 then acc != α v else acc) false =
      if bv < k then
        ((List.range k).foldl
          (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false != α bv)
      else
        (List.range k).foldl
          (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false by
    simpa [hbv] using this nv (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hk)]
    by_cases hbk : bv = k
    · subst hbk
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, hget_self]
      let L := (List.range bv).foldl
        (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false
      change (if (mrk.getD bv 0#32 ^^^ 1#32) != 0#32 then L != α bv else L) =
        ((if mrk.getD bv 0#32 != 0#32 then L != α bv else L) != α bv)
      rcases h01 with h0 | h1
      · rw [h0]
        simp only [show (0#32 ^^^ 1#32) = 1#32 by decide, show (1#32 != 0#32) = true by decide,
          show (0#32 != 0#32) = false by decide, ↓reduceIte, Bool.false_eq_true]
      · rw [h1]
        simp only [show (1#32 ^^^ 1#32) = 0#32 by decide, show (1#32 != 0#32) = true by decide,
          show (0#32 != 0#32) = false by decide, ↓reduceIte, Bool.false_eq_true]
        cases L <;> cases α bv <;> rfl
    · rw [hget_ne k (Ne.symm hbk)]
      by_cases hlt : bv < k
      · have hlt' : bv < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        let L := (List.range k).foldl
          (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false
        change (if mrk.getD k 0#32 != 0#32 then (L != α bv) != α k else L != α bv) =
          ((if mrk.getD k 0#32 != 0#32 then L != α k else L) != α bv)
        cases (mrk.getD k 0#32 != 0#32) <;> cases L <;> cases α bv <;> cases α k <;> rfl
      · have hnlt : ¬bv < k + 1 := by omega
        simp only [hlt, hnlt, ↓reduceIte]

public theorem xorMrk32Sum_clear_one {mrk : List (BitVec 32)} (α : Nat → Bool) {nv ov : Nat}
    (hov : ov < nv) (hmlen : nv ≤ mrk.length)
    (h1 : mrk.getD ov 0#32 = 1#32) :
    xorMrk32Sum (mrk.set ov 0#32) α nv = (xorMrk32Sum mrk α nv != α ov) := by
  have hstep := xorMrk32Sum_toggle α hov hmlen (Or.inr h1)
  have hxor : mrk.getD ov 0#32 ^^^ 1#32 = 0#32 := by rw [h1]; decide
  rwa [hxor] at hstep

/-! ## 5. Entailed Clauses from `XorRowEntailed` & Trail-Relative Watched-Gauss Reasons -/

public theorem unsat_of_xorRow_nil {F0 : List (List Nat)}
    (h : XorRowEntailed F0 ⟨[], true⟩) : ¬SatExists F0 := by
  rintro ⟨α, hα⟩
  have h1 := h α hα
  simp at h1

public theorem unit_entailed_of_xorRow {F0 : List (List Nat)} {v0 : Nat} {rhs : Bool}
    (h : XorRowEntailed F0 ⟨[v0], rhs⟩) :
    ∀ α : Nat → Bool, ClausesSat α F0 → litEval α (mkLit v0 rhs) = true := by
  intro α hα
  have h1 := h α hα
  simp only [xorEvalVars_cons, xorEvalVars_nil, Bool.bne_false] at h1
  rw [litEval_mkLit, h1, beq_self_eq_true]

public theorem maskClause_entailed_of_xorRow {F0 : List (List Nat)} {vs : List Nat} {rhs : Bool}
    (h : XorRowEntailed F0 ⟨vs, rhs⟩) {m : Nat} (hp : maskParity vs.length m = !rhs) :
    ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α (xorMaskClause vs m) := by
  have hx : XorVarsSound (cnfOfClauses F0) vs rhs :=
    fun α hα => h α ((clausesSat_iff_cnfOfClauses α F0).mpr hα)
  have hent := entails_xorMaskClause_of_xorVarsSound hx hp
  intro α hα
  exact (clauseSat_iff_cnfClause α _).mpr
    (CNF.entails_clause_def.mp hent α ((clausesSat_iff_cnfOfClauses α F0).mp hα))

public theorem bins_entailed_of_xorRow {F0 : List (List Nat)} {v0 v1 : Nat} {rhs : Bool}
    (h : XorRowEntailed F0 ⟨[v0, v1], rhs⟩) :
    (∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α [mkLit v0 (!rhs), mkLit v1 false]) ∧
    (∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α [mkLit v0 rhs, mkLit v1 true]) := by
  have hx : XorVarsSound (cnfOfClauses F0) [v0, v1] rhs :=
    fun α hα => h α ((clausesSat_iff_cnfOfClauses α F0).mpr hα)
  obtain ⟨h1, h2⟩ := entails_bins_of_xorVarsSound hx
  exact ⟨fun α hα => (clauseSat_iff_cnfClause α _).mpr
      (CNF.entails_clause_def.mp h1 α ((clausesSat_iff_cnfOfClauses α F0).mp hα)),
    fun α hα => (clauseSat_iff_cnfClause α _).mpr
      (CNF.entails_clause_def.mp h2 α ((clausesSat_iff_cnfOfClauses α F0).mp hα))⟩

private theorem litEval_negTrailLit_false {α : Nat → Bool} {tvals : List (BitVec 32)} {rv : Nat}
    (hf : litEval α (negTrailLit tvals rv) = false) :
    α rv = trailPol tvals rv := by
  unfold negTrailLit at hf
  unfold trailPol
  cases ht : (tvals.getD (2 * rv) 0#32 != 0#32)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, litEval_pos] at hf
    exact hf
  · simp only [ht, ↓reduceIte, litEval_neg] at hf
    cases hα : α rv <;> simp_all

/-- **Stage 2 Trail-Relative Parity-Reason Soundness**:
Suppose `mrk` and `rhs` satisfy `∀ α, ClausesSat α F0 → xorMrk32Sum mrk α nv = rhs`, and after
canceling each `rv ∈ reasonVars` with `trailPol tvals rv` we reach `(mrkFinal, rhsFinal)`:
- **Conflict (`imp? = none`)**: if `mrkFinal` is all-zero on `< nv` and `rhsFinal = true`, then
  `gaussReasonClause tvals reasonVars none` is unconditionally entailed by `F0`!
- **Unit Reason (`imp? = some imp`)**: if `mrkFinal` is `1` ONLY at `imp / 2 < nv` and
  `rhsFinal = (imp % 2 == 0)`, then `gaussReasonClause tvals reasonVars (some imp)` is
  unconditionally entailed by `F0`! -/
public theorem gaussReasonClause_sound {F0 : List (List Nat)}
    {tvals : List (BitVec 32)} {reasonVars : List Nat} {imp? : Option Nat}
    {rhsAfter : Bool}
    (hAfter : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ rv ∈ reasonVars, α rv = trailPol tvals rv) →
      match imp? with
      | none => false = rhsAfter
      | some imp => α (imp / 2) = rhsAfter)
    (hCheck : match imp? with
      | none => rhsAfter = true
      | some imp => rhsAfter = (imp % 2 == 0)) :
    ∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α (gaussReasonClause tvals reasonVars imp?) := by
  intro α hα
  refine Classical.byContradiction fun hns => ?_
  have hall_false : ∀ l ∈ gaussReasonClause tvals reasonVars imp?, litEval α l = false := by
    intro l hl
    cases h : litEval α l with
    | false => rfl
    | true => exact absurd ⟨l, hl, h⟩ hns
  cases imp? with
  | none =>
    have hrv : ∀ rv ∈ reasonVars, α rv = trailPol tvals rv := by
      intro rv hrv_in
      exact litEval_negTrailLit_false (hall_false _ (List.mem_map_of_mem hrv_in))
    have h0 := hAfter α hα hrv
    dsimp only at hCheck
    rw [hCheck] at h0
    cases h0
  | some imp =>
    have himp_f : litEval α imp = false :=
      hall_false imp (by simp [gaussReasonClause])
    have hrv : ∀ rv ∈ reasonVars, α rv = trailPol tvals rv := by
      intro rv hrv_in
      exact litEval_negTrailLit_false
        (hall_false _ (by simp [gaussReasonClause]; exact Or.inr ⟨rv, hrv_in, rfl⟩))
    have h0 := hAfter α hα hrv
    dsimp only at hCheck
    rw [hCheck] at h0
    unfold litEval at himp_f
    have h01 : imp % 2 = 0 ∨ imp % 2 = 1 := by omega
    rcases h01 with hev | hodd
    · simp only [hev, beq_self_eq_true] at h0 himp_f
      rw [h0] at himp_f; cases himp_f
    · simp only [hodd] at h0 himp_f
      have hb : (1 == 0) = false := rfl
      rw [hb] at h0 himp_f
      simp only [Bool.false_eq_true, ↓reduceIte] at himp_f
      rw [h0] at himp_f; cases himp_f

/-! ## 6. Streaming `Vxg2StreamInv` Preservation & Equisatisfiability -/

public theorem vxg2StreamInv_init {nv : Nat} {F0 : List (List Nat)}
    (hb : VarsBounded nv F0) :
    Vxg2StreamInv nv F0 F0 :=
  { vars_bounded := hb
    models_iff := fun _ => Iff.rfl }

public theorem vxg2StreamInv_snoc {nv : Nat} {F0 Facc : List (List Nat)} {c : List Nat}
    (hinv : Vxg2StreamInv nv F0 Facc)
    (hbnd : ∀ l ∈ c, l < 2 * nv)
    (hent : ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α c) :
    Vxg2StreamInv nv F0 (Facc ++ [c]) := by
  refine
    { vars_bounded := varsBounded_append hinv.vars_bounded (fun d hd l hl => by
        rcases List.mem_singleton.mp hd with rfl
        have := hbnd l hl; unfold litVar; omega)
      models_iff := fun α => ?_ }
  rw [clausesSat_append, clausesSat_cons]
  constructor
  · rintro ⟨hacc, _⟩
    exact (hinv.models_iff α).mp hacc
  · intro h0
    exact ⟨(hinv.models_iff α).mpr h0, hent α h0, clausesSat_nil α⟩

public theorem vxg2StreamInv_equisat {nv : Nat} {F0 Facc : List (List Nat)}
    (hinv : Vxg2StreamInv nv F0 Facc) :
    SatExists Facc ↔ SatExists F0 :=
  ⟨fun ⟨α, hα⟩ => ⟨α, (hinv.models_iff α).mp hα⟩,
   fun ⟨α, hα⟩ => ⟨α, (hinv.models_iff α).mpr hα⟩⟩

public theorem vxg2StreamInv_unsat_iff {nv : Nat} {F0 Facc : List (List Nat)}
    (hinv : Vxg2StreamInv nv F0 Facc) :
    (cnfOfClauses Facc).Unsat ↔ (cnfOfClauses F0).Unsat := by
  rw [unsat_cnfOfClauses_iff, unsat_cnfOfClauses_iff, vxg2StreamInv_equisat hinv]

public theorem vxg2_stream_extUnsatSound {F_orig : CNF Nat} {nv : Nat}
    {F0 Facc : List (List Nat)}
    (hOrig : ExtUnsatSound F_orig nv F0)
    (hinv : Vxg2StreamInv nv F0 Facc) :
    ExtUnsatSound F_orig nv Facc :=
  ⟨hinv.vars_bounded, fun hu => hOrig.2 ((vxg2StreamInv_unsat_iff hinv).mp hu)⟩

end LeanQbe.T.Examples.Vibesat.Xor
