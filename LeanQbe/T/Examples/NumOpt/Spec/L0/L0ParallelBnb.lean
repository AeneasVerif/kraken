/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0El0psTricks
public import LeanQbe.T.Native.ByteSemCommon
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0ParallelBnb`: Concurrent Verified Branch-and-Bound Soundness & Zero-Axiom `Wp`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, arch-free, ZERO concurrency axioms) formal
soundness and parallel `Wp` composition theory for concurrent verified `ℓ₀` Branch-and-Bound:
1. Frontier-Union Top-`M` Rashomon soundness (`L0TopMFrontierInv`, `L0TopMSubtreeClosed`,
   `l0_topm_frontier_union_sound{,_R}`) and recursive straggler re-split forest/DAG closure
   (`l0_topm_resplit_forest_sound{,_R}`, `l0_topm_resplit_dag_sound`) over `UnifiedProb` with
   arbitrary `Option Rat` bounds (incl. `[0, +∞)^p`, zero `hlo`/`hhi`/`hcurv`), `.atMost K`,
   `.exact K`, `COMP_DISTINCT`, and `MinEffect δ_min`.
2. Monotone cutoff transfer (`l0_par_{cutoff,dual_prune,kelley_dual_prune,fix0,fix1,must_pick,
   mp_dom0}_monotone`), root-OBBT compatibility (`BoxSublevelRefines`, `l0_par_root_obbt_compat`),
   and monotonic multi-worker pool merge (`mergeWorkerPools`, `PoolDominates`,
   `l0_par_pool_merge_sound`).
3. Zero-concurrency-axiom parallel total-`Wp` composition (`l0_par_{frontier,fallback}_wp_sound`,
   `l0_par_{frontier,fallback}_wp_of_specs`) with full ABI invariants over `[ArchimedeanField R]`.
4. Negative non-vacuity (`l0_par_missing_shard_not_closed`,
   `l0_par_empty_frontier_iff_root_closed`, `l0_par_cut_increase_unsound`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField
open LeanQbe.T LeanQbe.T.Native

/-! ## 0. Minimal `[ArchimedeanField R]` Helpers & Unified `Option Rat` `L0` Model -/

section ArchHelpers
variable {R : Type u} [ArchimedeanField R]
private theorem arch_lt_of_le_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans h1 (lt_iff_le_not_le.mp h2).1,
    fun hca => (lt_iff_le_not_le.mp h2).2 (le_trans hca h1)⟩
private theorem arch_add_lt_right {a b : R} (h : a < b) (c : R) : a + c < b + c :=
  lt_iff_le_not_le.mpr ⟨add_le_add_right (lt_iff_le_not_le.mp h).1 c,
    fun hba => (lt_iff_le_not_le.mp h).2 (le_of_add_le_add_right hba)⟩
private theorem arch_sub_cancel_add (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem arch_add_sub_add_right (a b c : R) : (a + c) - (b + c) = a - b := by
  have h1 : (a + c) - (b + c) + (b + c) = (a - b) + (b + c) := by
    rw [arch_sub_cancel_add, ← add_assoc, arch_sub_cancel_add]
  have h2 := congrArg (fun x => x + -(b + c)) h1
  rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2
private theorem arch_sub_le_swap {p b t : R} (h : p - t ≤ b) : p - b ≤ t := by
  have h1 := add_le_add_right h t; rw [arch_sub_cancel_add] at h1
  have h2 := add_le_add_right h1 (-b)
  rwa [← sub_eq_add_neg, add_comm b t, add_assoc, add_neg_cancel, add_zero] at h2
private theorem arch_sub_le_of_le {a p b t : R} (hap : a ≤ p) (h : p - b ≤ t) : a - b ≤ t :=
  le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hap (-b)) h
private theorem arch_lt_add_of_abs_lt {b a c ε : R} (hba : b ≤ a) (hnear : absR (a - c) < ε) :
    b < c + ε := by
  have h1 := arch_add_lt_right (arch_lt_of_le_lt (le_absR (a - c)) hnear) c
  rw [arch_sub_cancel_add, add_comm ε c] at h1; exact arch_lt_of_le_lt hba h1
end ArchHelpers

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_add_le_right {a b : Rat} (h : a ≤ b) (c : Rat) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem r_add_le_left {a b : Rat} (h : a ≤ b) (c : Rat) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_add_le_right h1 c) (r_add_le_left h2 b)

private theorem r_add_lt_right {a b : Rat} (h : a < b) (c : Rat) : a + c < b + c :=
  Rat.add_lt_add_right.mpr h

private theorem r_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have := r_add_le_right h (-a)
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem r_sub_nonpos_of_le {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have := r_add_le_right h (-b)
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have := r_add_le_right h a
  rwa [Rat.zero_add, r_sub_add_cancel] at this

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have := r_add_le_right h b; rwa [r_sub_add_cancel] at this

private theorem r_sub_le_swap {a b c : Rat} (h : a - b ≤ c) : a - c ≤ b := by
  have h1 := r_add_le_right (r_le_add_of_sub_le h) (-c)
  rwa [Rat.add_comm c b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    ← Rat.sub_eq_add_neg] at h1

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h

private theorem r_lt_of_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_half_two : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (by decide)]

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
  rw [← Rat.natCast_add]

private theorem r_sq_sub_expand (a b : Rat) :
    (a - b) * (a - b) = a * a + ((-2) * (a * b) + b * b) := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a, r_two_eq, Rat.neg_add,
    Rat.add_mul, Rat.neg_mul, Rat.one_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl

/-- Unified parallel `ℓ₀` specification on `P : UnifiedProb` (arbitrary `Option Rat` bounds incl.
`[0, +∞)^p`, `.atMost K` / `.exact K`, optional `COMP_DISTINCT`, optional `MinEffect δ_min`). -/
public structure ParL0Spec (P : UnifiedProb) where
  lam0 : RVec P.p
  mode : CardMode
  useCompDist : Bool := false
  compId : Fin P.p → Nat := fun j => j.val
  useMinEff : Bool := false
  deltaMin : Rat := 0

@[expose] public def ParL0ValidProb (P : UnifiedProb) (lam0 : RVec P.p) : Prop :=
  P.ng = 0 ∧ (∀ g : Fin P.effNg, P.gKind g = .bwen) ∧
  ∀ j : Fin P.p, loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ 0 ≤ lam0 j
@[expose] public def parL0Obj (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) : Rat :=
  (1 / 2) * normSq (P.res β) +
    finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j))
@[expose] public noncomputable def parL0ObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (β : Fin P.p → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) +
    finSumR (fun j : Fin P.p =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) + P.penCoordR j (β j))
@[expose] public def ParCompDistFeas {p : Nat} (compId : Fin p → Nat) (β : RVec p) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0
@[expose] public def ParCompDistFeasR {R : Type u} [ArchimedeanField R] {p : Nat}
    (compId : Fin p → Nat) (β : Fin p → R) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0
@[expose] public def ParL0Feas (P : UnifiedProb) (cfg : ParL0Spec P) (β : RVec P.p) : Prop :=
  P.BoxFeas β ∧ CardFeas cfg.mode β ∧
  (cfg.useMinEff = true → MinEffectFeas cfg.deltaMin β) ∧
  (cfg.useCompDist = true → ParCompDistFeas cfg.compId β)
@[expose] public def ParL0FeasR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (cfg : ParL0Spec P) (β : Fin P.p → R) : Prop :=
  P.BoxFeasR β ∧ CardFeasR cfg.mode β ∧
  (cfg.useMinEff = true → MinEffectFeasR cfg.deltaMin β) ∧
  (cfg.useCompDist = true → ParCompDistFeasR cfg.compId β)
/-- Frontier subproblem: partial assignment, optional `MUST_PICK` groups, optional sub-box. -/
public structure ParFrontierNode (p : Nat) where
  assign : Fin p → NodeState
  mustPick : List (Fin p → Bool) := []
  subLo : Fin p → Option Rat := fun _ => none
  subHi : Fin p → Option Rat := fun _ => none
@[expose] public def ParFrontierNode.ofAssign {p : Nat} (ν : Fin p → NodeState) :
    ParFrontierNode p := ⟨ν, [], fun _ => none, fun _ => none⟩
@[expose] public def ParFrontierNode.root (p : Nat) : ParFrontierNode p :=
  ParFrontierNode.ofAssign (fun _ => .undec)
@[expose] public def ParFrontierNode.Sat {p : Nat} (F : ParFrontierNode p) (β : RVec p) : Prop :=
  Consistent F.assign β ∧ (∀ grp ∈ F.mustPick, ∃ j : Fin p, grp j = true ∧ β j ≠ 0) ∧
  (∀ j : Fin p, loSat (F.subLo j) (β j) ∧ hiSat (F.subHi j) (β j))
@[expose] public def ParFrontierNode.SatR {R : Type u} [ArchimedeanField R] {p : Nat}
    (F : ParFrontierNode p) (β : Fin p → R) : Prop :=
  ConsistentR F.assign β ∧ (∀ grp ∈ F.mustPick, ∃ j : Fin p, grp j = true ∧ β j ≠ 0) ∧
  (∀ j : Fin p, loSatR (F.subLo j) (β j) ∧ hiSatR (F.subHi j) (β j))
@[expose] public def ParTopMPoolValid (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (pool : TopMPool P.p) : Prop :=
  pool.len ≤ M ∧
  (∀ a : Nat, a < pool.len →
    ParL0Feas P cfg (pool.beta a) ∧ parL0Obj P cfg.lam0 (pool.beta a) ≤ pool.pHi a) ∧
  (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)) ∧
  (∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b)
@[expose] public def ParTopMCovered (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (pool : TopMPool P.p) (tol : Rat) (β : RVec P.p) : Prop :=
  (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
    pool.pHi a - parL0Obj P cfg.lam0 β ≤ tol) ∨
  (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - parL0Obj P cfg.lam0 β ≤ tol)

@[expose] public def ParTopMRashomonOpt (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (pool : TopMPool P.p) (tol : Rat) : Prop :=
  ParTopMPoolValid P cfg M pool ∧
  (∀ β : RVec P.p, ParL0Feas P cfg β →
    (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
    pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - parL0Obj P cfg.lam0 β ≤ tol ∧
      parL0Obj P cfg.lam0 (pool.beta (M - 1)) - parL0Obj P cfg.lam0 β ≤ tol) ∧
  (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, ParL0Feas P cfg β →
    suppEq β (pool.beta a) → pool.pHi a - parL0Obj P cfg.lam0 β ≤ tol ∧
      parL0Obj P cfg.lam0 (pool.beta a) - parL0Obj P cfg.lam0 β ≤ tol) ∧
  (∀ f : Fin M → RVec P.p, (∀ i : Fin M, ParL0Feas P cfg (f i)) →
    (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) → pool.len = M)

@[expose] public def ParTopMRashomonOptR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (cfg : ParL0Spec P) (M : Nat) (pool : TopMPool P.p) (tol : Rat) : Prop :=
  ParTopMPoolValid P cfg M pool ∧
  (∀ a : Nat, a < pool.len →
    ParL0FeasR (R := R) P cfg (fun j => ofRat (pool.beta a j)) ∧
    parL0ObjR (R := R) P cfg.lam0 (fun j => ofRat (pool.beta a j)) ≤ ofRat (pool.pHi a)) ∧
  (∀ β' : Fin P.p → R, ParL0FeasR P cfg β' →
    (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
    pool.len = M ∧ 0 < M ∧
      ofRat (R := R) (pool.pHi (M - 1)) - parL0ObjR P cfg.lam0 β' ≤ ofRat tol ∧
      parL0ObjR P cfg.lam0 (fun j => ofRat (pool.beta (M - 1) j)) -
        parL0ObjR P cfg.lam0 β' ≤ ofRat tol) ∧
  (∀ a : Nat, a < pool.len → ∀ β' : Fin P.p → R, ParL0FeasR P cfg β' →
    suppEqR β' (fun j => ofRat (pool.beta a j)) →
    ofRat (R := R) (pool.pHi a) - parL0ObjR P cfg.lam0 β' ≤ ofRat tol ∧
      parL0ObjR P cfg.lam0 (fun j => ofRat (pool.beta a j)) -
        parL0ObjR P cfg.lam0 β' ≤ ofRat tol)

/-! ### Private `Option Rat` Rational-Approximation & Archimedean Lift Helpers -/

private theorem parL0ObjR_ofRat {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) :
    parL0ObjR (R := R) P lam0 (fun j => ofRat (β j)) = ofRat (parL0Obj P lam0 β) := by
  unfold parL0ObjR parL0Obj; rw [ofRat_add, ofRat_mul, ofRat_normSq, ofRat_finSum]; congr 1
  · congr 1; unfold normSqR; exact finSumR_congr fun i => by rw [P.resR_ofRat]
  · refine finSumR_congr fun j => ?_; rw [ofRat_add, P.penCoordR_ofRat]; congr 1
    by_cases h0 : β j = 0
    · simp [h0, ofRat_zero]
    · have h0R : ofRat (R := R) (β j) ≠ 0 := fun h => h0 (ofRat_eq_zero_iff.mp h)
      simp [h0, h0R]
private theorem parL0ObjR_eq_unified_add_l0 {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (hval : ParL0ValidProb P lam0) (β : Fin P.p → R) :
    parL0ObjR P lam0 β =
      P.objR β (fun _ => (0 : R)) +
        finSumR (fun j : Fin P.p => open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j))
    := by
  unfold parL0ObjR UnifiedProb.objR; rw [finSumR_add]
  have hblk : finSumR (fun g : Fin P.effNg => P.blockPenR g β 0) =
      finSumR (fun j : Fin P.p => P.penCoordR j (β j)) := by
    rw [finSumR_congr (g := fun g => rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (β j)))
      (fun g => by unfold UnifiedProb.blockPenR; rw [hval.2.1 g])]
    exact finSumR_rangeSumR_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  rw [hblk, add_comm (finSumR (fun j => open Classical in if β j = 0 then (0 : R) else _)),
    add_assoc]
private theorem parL0FeasR_ofRat_iff {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (cfg : ParL0Spec P) (β : RVec P.p) :
    ParL0FeasR (R := R) P cfg (fun j => ofRat (β j)) ↔ ParL0Feas P cfg β := by
  unfold ParL0FeasR ParL0Feas
  rw [P.boxFeasR_ofRat_iff, L0BwenProb.cardFeasR_ofRat_iff]
  have hme := L0BwenProb.minEffectFeasR_ofRat_iff (R := R) cfg.deltaMin β
  constructor <;> (rintro ⟨hb, hc, hm, hcd⟩
                   refine ⟨hb, hc, fun h => ?_, fun h j₁ j₂ hne hcid => ?_⟩)
  · exact hme.mp (hm h)
  · exact (hcd h j₁ j₂ hne hcid).imp ofRat_eq_zero_iff.mp ofRat_eq_zero_iff.mp
  · exact hme.mpr (hm h)
  · exact (hcd h j₁ j₂ hne hcid).imp ofRat_eq_zero_iff.mpr ofRat_eq_zero_iff.mpr
private theorem par_exists_rat_approx_in_box_opt_min_effect {R : Type u} [ArchimedeanField R]
    (lo hi : Option Rat) (δ : Rat) (hδ : 0 ≤ δ) (x : R)
    (hlo : loSatR lo x) (hhi : hiSatR hi x) (hme : x = 0 ∨ ofRat (R := R) δ ≤ absR x)
    {ε : R} (hε : 0 < ε) :
    ∃ q : Rat, loSat lo q ∧ hiSat hi q ∧ (q = 0 ↔ x = 0) ∧ (q = 0 ∨ δ ≤ q.abs) ∧
      absR (ofRat (R := R) q - x) < ε := by
  rcases archimedean x with ⟨M1, hM1⟩; rcases archimedean (-x) with ⟨M2, hM2⟩
  let lo' : Rat := match lo with | some l => l | none => -((M2 : Rat) + 1)
  let hi' : Rat := match hi with | some h => h | none => (M1 : Rat) + 1
  have hstep : ∀ n : Nat, ofRat (R := R) (n : Rat) ≤ ofRat (n : Rat) + ofRat 1 := fun n => by
    have := add_le_add_right (le_of_lt (zero_lt_one (R := R))) (ofRat (R := R) (n : Rat))
    rwa [zero_add, add_comm] at this
  have hlo' : ofRat (R := R) lo' ≤ x := by
    cases lo with
    | some _ => exact hlo
    | none =>
      dsimp only [lo']; rw [ofRat_neg, ofRat_add]
      have h2 := add_le_add_right (add_le_add_right (le_trans (le_of_lt hM2) (hstep M2)) x)
        (-(ofRat (M2 : Rat) + ofRat 1))
      rwa [neg_add_cancel, zero_add, add_comm _ x, add_assoc, add_neg_cancel, add_zero] at h2
  have hhi' : x ≤ ofRat (R := R) hi' := by
    cases hi with
    | some _ => exact hhi
    | none => dsimp only [hi']; rw [ofRat_add]; exact le_trans (le_of_lt hM1) (hstep M1)
  rcases exists_rat_approx_in_box_min_effect lo' hi' δ hδ x hlo' hhi' hme hε with
    ⟨q, hql, hqh, hsupp, hqme, hdist⟩
  exact ⟨q, by cases lo with | none => trivial | some _ => exact hql,
    by cases hi with | none => trivial | some _ => exact hqh, hsupp, hqme, hdist⟩

private theorem parL0_exists_rat_approx_same_supp {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (cfg : ParL0Spec P) (hval : ParL0ValidProb P cfg.lam0)
    (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    (β' : Fin P.p → R) (hfeas : ParL0FeasR P cfg β') {ε : R} (hε : 0 < ε) :
    ∃ q : RVec P.p, ParL0Feas P cfg q ∧ (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      absR (parL0ObjR P cfg.lam0 (fun j => ofRat (R := R) (q j)) - parL0ObjR P cfg.lam0 β') < ε
    := by
  rcases P.objR_continuous β' (fun _ => (0 : R)) hε with ⟨δ, hδ_pos, hcont⟩
  let effδ : Rat := if cfg.useMinEff then cfg.deltaMin else 0
  have heffδ_nn : 0 ≤ effδ := by
    dsimp only [effδ]; cases hme : cfg.useMinEff
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    · simp only [↓reduceIte]; exact hδ hme
  have hme_eff : MinEffectFeasR (R := R) effδ β' := by
    dsimp only [effδ]; cases hme : cfg.useMinEff
    · intro j; refine Or.inr ?_
      simp only [Bool.false_eq_true, ↓reduceIte, ofRat_zero]; exact absR_nonneg _
    · simp only [↓reduceIte]; exact hfeas.2.2.1 hme
  have hex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧ (qj = 0 ↔ β' j = 0) ∧
        (qj = 0 ∨ effδ ≤ qj.abs) ∧ absR (ofRat (R := R) qj - β' j) < δ :=
    fun j => par_exists_rat_approx_in_box_opt_min_effect (P.lo j) (P.hi j) effδ heffδ_nn (β' j)
      (hfeas.1 j).1 (hfeas.1 j).2 (hme_eff j) hδ_pos
  let q : RVec P.p := fun j => Classical.choose (hex j)
  have hq := fun j => Classical.choose_spec (hex j)
  have hsupp : ∀ j : Fin P.p, q j = 0 ↔ β' j = 0 := fun j => (hq j).2.2.1
  have hsuppR : suppEqR (fun j => ofRat (R := R) (q j)) β' := fun j => by
    rw [ofRat_eq_zero_iff]; exact hsupp j
  have hcard_eq : supportCount q = supportSizeR β' := by
    rw [← L0BwenProb.supportSizeR_ofRat (R := R) q]
    exact L0BwenProb.supportSizeR_eq_of_suppEq _ _ hsuppR
  have hcard : CardFeas cfg.mode q := by
    have hc := hfeas.2.1
    cases hmode : cfg.mode with
    | atMost K => rw [hmode] at hc; dsimp only [CardFeas, CardFeasR] at hc ⊢; rwa [hcard_eq]
    | exact K => rw [hmode] at hc; dsimp only [CardFeas, CardFeasR] at hc ⊢; rwa [hcard_eq]
  have hl0_eq :
      finSumR (fun j : Fin P.p =>
        open Classical in if ofRat (R := R) (q j) = 0 then (0 : R) else ofRat (cfg.lam0 j)) =
      finSumR (fun j : Fin P.p =>
        open Classical in if β' j = 0 then (0 : R) else ofRat (cfg.lam0 j)) :=
    finSumR_congr fun j => by
      by_cases h0 : β' j = 0
      · simp [h0, (hsuppR j).mpr h0]
      · have h0q : ofRat (R := R) (q j) ≠ 0 := fun hz => h0 ((hsuppR j).mp hz)
        simp [h0, h0q]
  have hdiff : parL0ObjR P cfg.lam0 (fun j => ofRat (R := R) (q j)) - parL0ObjR P cfg.lam0 β' =
      P.objR (fun j => ofRat (q j)) (fun _ => 0) - P.objR β' (fun _ => 0) := by
    rw [parL0ObjR_eq_unified_add_l0 P cfg.lam0 hval,
      parL0ObjR_eq_unified_add_l0 P cfg.lam0 hval, hl0_eq, arch_add_sub_add_right]
  refine ⟨q, ⟨fun j => ⟨(hq j).1, (hq j).2.1⟩, hcard,
    fun hme j => by have heq : effδ = cfg.deltaMin := by dsimp only [effδ]; simp [hme]
                    rw [← heq]; exact (hq j).2.2.2.1,
    fun hcd j₁ j₂ hne hcid =>
      (hfeas.2.2.2 hcd j₁ j₂ hne hcid).imp (hsupp j₁).mpr (hsupp j₂).mpr⟩, hsupp, ?_⟩
  rw [hdiff]
  exact hcont (fun j => ofRat (q j)) (fun _ => 0) (fun j => (hq j).2.2.2.2)
    (fun _ => by rw [sub_eq_add_neg, add_neg_cancel, absR_zero]; exact hδ_pos)

private theorem fin_pigeonhole_par {m n : Nat} (hlt : n < m) (f : Fin m → Fin n) :
    ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  induction m generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero n hlt)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_succ m⟩).isLt)
    | succ n =>
      by_cases hex : ∃ i : Fin m, f i.castSucc = f ⟨m, Nat.lt_succ_self m⟩
      · rcases hex with ⟨i, hi⟩
        exact ⟨i.castSucc, ⟨m, Nat.lt_succ_self m⟩,
          fun heq => Nat.ne_of_lt i.isLt (by simpa using congrArg Fin.val heq), hi⟩
      · let last := f ⟨m, Nat.lt_succ_self m⟩
        have hgt_of_nlt : ∀ i : Fin m, ¬((f i.castSucc).val < last.val) →
            last.val < (f i.castSucc).val := fun i h =>
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun hv => hex ⟨i, Fin.ext hv.symm⟩)
        let g : Fin m → Fin n := fun i =>
          if hlt' : (f i.castSucc).val < last.val then
            ⟨(f i.castSucc).val, Nat.lt_of_lt_of_le hlt' (Nat.le_of_lt_succ last.isLt)⟩
          else
            ⟨(f i.castSucc).val - 1, by
              have hpos : 1 ≤ (f i.castSucc).val :=
                Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt_of_nlt i hlt'))
              exact Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel hpos).symm ▸ (f i.castSucc).isLt)⟩
        rcases ih (Nat.lt_of_succ_lt_succ hlt) g with ⟨i, j, hij, hgeq⟩
        refine ⟨i.castSucc, j.castSucc,
          fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq)), Fin.ext ?_⟩
        have hgv := congrArg Fin.val hgeq; dsimp only [g] at hgv
        by_cases hi' : (f i.castSucc).val < last.val
        · by_cases hj' : (f j.castSucc).val < last.val
          · simp only [hi', hj', ↓reduceDIte] at hgv; exact hgv
          · simp only [hi', hj', ↓reduceDIte] at hgv
            have hle : last.val ≤ (f j.castSucc).val - 1 :=
              Nat.le_sub_one_of_lt (hgt_of_nlt j hj')
            exact absurd (hgv ▸ hi') (Nat.not_lt.mpr hle)
        · by_cases hj' : (f j.castSucc).val < last.val
          · simp only [hi', hj', ↓reduceDIte] at hgv
            have hle : last.val ≤ (f i.castSucc).val - 1 :=
              Nat.le_sub_one_of_lt (hgt_of_nlt i hi')
            exact absurd (hgv.symm ▸ hj') (Nat.not_lt.mpr hle)
          · simp only [hi', hj', ↓reduceDIte] at hgv
            have hpi : 1 ≤ (f i.castSucc).val :=
              Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt_of_nlt i hi'))
            have hpj : 1 ≤ (f j.castSucc).val :=
              Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt_of_nlt j hj'))
            rw [← Nat.sub_add_cancel hpi, ← Nat.sub_add_cancel hpj, hgv]

private theorem parL0_rashomon_of_all_covered {P : UnifiedProb} {cfg : ParL0Spec P}
    {M : Nat} {pool : TopMPool P.p} {tol : Rat} (hvalid : ParTopMPoolValid P cfg M pool)
    (hcov : ∀ β : RVec P.p, ParL0Feas P cfg β → ParTopMCovered P cfg M pool tol β) :
    ParTopMRashomonOpt P cfg M pool tol := by
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · intro β hβ hnot
    rcases hcov β hβ with ⟨a, ha, hs, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · have hle := (hvalid.2.1 (M - 1) (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2
      exact ⟨hfull, hMpos, hcut, Rat.le_trans (r_sub_le hle Rat.le_refl) hcut⟩
  · intro a ha β hβ hsupp
    have hle := (hvalid.2.1 a ha).2
    rcases hcov β hβ with ⟨b, hb, hsb, hgap⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · exact False.elim (hvalid.2.2.1 a b ha hb heq (suppEq_trans (suppEq_symm hsupp) hsb))
      subst hab; exact ⟨hgap, Rat.le_trans (r_sub_le hle Rat.le_refl) hgap⟩
    · have hmono := hvalid.2.2.2 a (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ ha))
        (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)
      have hgap := Rat.le_trans (r_sub_le hmono Rat.le_refl) hcut
      exact ⟨hgap, Rat.le_trans (r_sub_le hle Rat.le_refl) hgap⟩
  · intro f hf hdistinct
    have hle := hvalid.1
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := fun i =>
        match hcov (f i) (hf i) with
        | Or.inl ⟨a, ha, hs, _⟩ => ⟨⟨a, ha⟩, hs⟩
        | Or.inr ⟨hfull, _, _⟩ => absurd hfull heq
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases fin_pigeonhole_par (Nat.lt_of_le_of_ne hle heq) g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i; rw [hgeq] at hfi
      exact hdistinct i j hij (suppEq_trans hfi (suppEq_symm (hg j)))

private theorem parL0_lift_lb_R {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {cfg : ParL0Spec P} (hval : ParL0ValidProb P cfg.lam0)
    (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin) {β' : Fin P.p → R} (hβ' : ParL0FeasR P cfg β')
    {bound : Rat} (hrat : ∀ q : RVec P.p, ParL0Feas P cfg q → (∀ j, q j = 0 ↔ β' j = 0) →
      bound ≤ parL0Obj P cfg.lam0 q) :
    ofRat (R := R) bound ≤ parL0ObjR P cfg.lam0 β' := by
  apply le_of_forall_pos_lt; intro ε hε
  rcases parL0_exists_rat_approx_same_supp P cfg hval hδ β' hβ' hε with ⟨q, hqf, hqs, hnear⟩
  exact arch_lt_add_of_abs_lt
    (by rw [parL0ObjR_ofRat]; exact ofRat_le (hrat q hqf hqs)) hnear

private theorem parL0_lift_rashomon_R {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {cfg : ParL0Spec P} (hval : ParL0ValidProb P cfg.lam0)
    (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    {M : Nat} {pool : TopMPool P.p} {tol : Rat} (hopt : ParTopMRashomonOpt P cfg M pool tol) :
    ParTopMRashomonOptR (R := R) P cfg M pool tol := by
  refine ⟨hopt.1, fun a ha => ?_, fun β' hβ' hnot => ?_, fun a ha β' hβ' hsupp => ?_⟩
  · exact ⟨(parL0FeasR_ofRat_iff P cfg (pool.beta a)).mpr (hopt.1.2.1 a ha).1,
      by rw [parL0ObjR_ofRat]; exact ofRat_le (hopt.1.2.1 a ha).2⟩
  · rcases parL0_exists_rat_approx_same_supp P cfg hval hδ β' hβ' (zero_lt_one (R := R)) with
      ⟨q0, hq0_feas, hq0_supp, _⟩
    have ⟨hfull, hMpos, _, _⟩ := hopt.2.1 q0 hq0_feas fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0_supp j).symm.trans (hsq j)
    have hbound := parL0_lift_lb_R (R := R) hval hδ hβ' (bound := pool.pHi (M - 1) - tol)
      fun q hqf hqs => r_sub_le_swap (hopt.2.1 q hqf fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqs j).symm.trans (hsq j)).2.2.1
    rw [ofRat_sub] at hbound; have hg := arch_sub_le_swap hbound
    exact ⟨hfull, hMpos, hg, arch_sub_le_of_le
      (by rw [parL0ObjR_ofRat]
          exact ofRat_le (hopt.1.2.1 (M - 1)
            (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2) hg⟩
  · have hbound := parL0_lift_lb_R (R := R) hval hδ hβ' (bound := pool.pHi a - tol)
      fun q hqf hqs => r_sub_le_swap (hopt.2.2.1 a ha q hqf fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hqs j).trans hs).1
    rw [ofRat_sub] at hbound; have hg := arch_sub_le_swap hbound
    exact ⟨hg, arch_sub_le_of_le
      (by rw [parL0ObjR_ofRat]; exact ofRat_le (hopt.1.2.1 a ha).2) hg⟩

/-! ## 1. Frontier-Union Top-`M` Rashomon Soundness & Recursive Straggler Re-Split Closure -/

@[expose] public def L0TopMFrontierInv (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (P_final : TopMPool P.p) (tol : Rat)
    (frontier : List (ParFrontierNode P.p)) : Prop :=
  ParTopMPoolValid P cfg M P_final ∧
  ∀ β : RVec P.p, ParL0Feas P cfg β →
    ParTopMCovered P cfg M P_final tol β ∨ ∃ s : Fin frontier.length, frontier[s.val].Sat β
@[expose] public def L0TopMSubtreeClosed (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (P_final : TopMPool P.p) (tol : Rat) (F : ParFrontierNode P.p) : Prop :=
  ∀ β : RVec P.p, ParL0Feas P cfg β → F.Sat β → ParTopMCovered P cfg M P_final tol β
public inductive ParResplitTree (p : Nat) where
  | leaf (node : ParFrontierNode p)
  | split (node : ParFrontierNode p) (children : List (ParResplitTree p))
@[expose] public def ParResplitTree.rootNode {p : Nat} : ParResplitTree p → ParFrontierNode p
  | .leaf F => F | .split F _ => F
public inductive ParResplitClosed (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (P_final : TopMPool P.p) (tol : Rat) : ParResplitTree P.p → Prop where
  | leaf {F : ParFrontierNode P.p} (hclosed : L0TopMSubtreeClosed P cfg M P_final tol F) :
      ParResplitClosed P cfg M P_final tol (.leaf F)
  | split {F : ParFrontierNode P.p} {cs : List (ParResplitTree P.p)}
      (hcov : ∀ β : RVec P.p, ParL0Feas P cfg β → F.Sat β →
        ParTopMCovered P cfg M P_final tol β ∨ ∃ c ∈ cs, c.rootNode.Sat β)
      (hchildren : ∀ c ∈ cs, ParResplitClosed P cfg M P_final tol c) :
      ParResplitClosed P cfg M P_final tol (.split F cs)

public section
section FrontierUnion
variable {P : UnifiedProb} {cfg : ParL0Spec P} {M : Nat} {P_final : TopMPool P.p} {tol : Rat}

/-- **Theorem 1a — Frontier-Union Top-`M` Rashomon Soundness over `ℚ^p` (`<= std3`):** -/
public theorem l0_topm_frontier_union_sound {frontier : List (ParFrontierNode P.p)}
    (hfront : L0TopMFrontierInv P cfg M P_final tol frontier)
    (hworkers : ∀ (s : Nat) (hs : s < frontier.length),
      L0TopMSubtreeClosed P cfg M P_final tol frontier[s]) :
    ParTopMRashomonOpt P cfg M P_final tol :=
  parL0_rashomon_of_all_covered hfront.1 fun β hβ =>
    (hfront.2 β hβ).elim id fun ⟨s, hsat⟩ => hworkers s.val s.isLt β hβ hsat

/-- **Theorem 1b — Universal `[ArchimedeanField R]` Frontier-Union Soundness (`<= std3`):** -/
public theorem l0_topm_frontier_union_sound_R {R : Type u} [ArchimedeanField R]
    (hval : ParL0ValidProb P cfg.lam0) (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    {frontier : List (ParFrontierNode P.p)}
    (hfront : L0TopMFrontierInv P cfg M P_final tol frontier)
    (hworkers : ∀ (s : Nat) (hs : s < frontier.length),
      L0TopMSubtreeClosed P cfg M P_final tol frontier[s]) :
    ParTopMRashomonOptR (R := R) P cfg M P_final tol :=
  parL0_lift_rashomon_R hval hδ (l0_topm_frontier_union_sound hfront hworkers)

public theorem l0_topm_resplit_tree_sound {t : ParResplitTree P.p}
    (ht : ParResplitClosed P cfg M P_final tol t) :
    L0TopMSubtreeClosed P cfg M P_final tol t.rootNode := by
  induction ht with
  | leaf hclosed => exact hclosed
  | split hcov _ ih =>
    intro β hβ hsat; exact (hcov β hβ hsat).elim id fun ⟨c, hc, hcsat⟩ => ih c hc β hβ hcsat

/-- **Theorem 1c — Recursive Straggler Re-Split Forest Closure (`ℚ^p`, `<= std3`):** -/
public theorem l0_topm_resplit_forest_sound {forest : List (ParResplitTree P.p)}
    (hfront : L0TopMFrontierInv P cfg M P_final tol (forest.map ParResplitTree.rootNode))
    (hclosed : ∀ t ∈ forest, ParResplitClosed P cfg M P_final tol t) :
    ParTopMRashomonOpt P cfg M P_final tol := by
  refine l0_topm_frontier_union_sound hfront fun s hs => ?_
  have hs' : s < forest.length := by simpa [List.length_map] using hs
  have heq : (forest.map ParResplitTree.rootNode)[s]'hs = (forest[s]'hs').rootNode := by simp
  rw [heq]; exact l0_topm_resplit_tree_sound (hclosed (forest[s]'hs') (List.getElem_mem hs'))

/-- **Theorem 1d — Recursive Straggler Re-Split Forest Closure (`[ArchimedeanField R]`):** -/
public theorem l0_topm_resplit_forest_sound_R {R : Type u} [ArchimedeanField R]
    (hval : ParL0ValidProb P cfg.lam0) (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    {forest : List (ParResplitTree P.p)}
    (hfront : L0TopMFrontierInv P cfg M P_final tol (forest.map ParResplitTree.rootNode))
    (hclosed : ∀ t ∈ forest, ParResplitClosed P cfg M P_final tol t) :
    ParTopMRashomonOptR (R := R) P cfg M P_final tol :=
  parL0_lift_rashomon_R hval hδ (l0_topm_resplit_forest_sound hfront hclosed)

/-- **Theorem 1e — Rank-Indexed Straggler Re-Split DAG Closure (`<= std3`):** -/
public theorem l0_topm_resplit_dag_sound {N : Nat}
    (dagNode : Fin N → ParFrontierNode P.p) (rank : Fin N → Nat)
    (hdag : ∀ i : Fin N, ∀ β : RVec P.p, ParL0Feas P cfg β → (dagNode i).Sat β →
      ParTopMCovered P cfg M P_final tol β ∨ ∃ j : Fin N, rank j < rank i ∧ (dagNode j).Sat β)
    {roots : List (Fin N)} (hfront : L0TopMFrontierInv P cfg M P_final tol (roots.map dagNode)) :
    ParTopMRashomonOpt P cfg M P_final tol := by
  have hclose : ∀ r : Nat, ∀ i : Fin N, rank i ≤ r →
      L0TopMSubtreeClosed P cfg M P_final tol (dagNode i) := by
    intro r; induction r with
    | zero =>
      intro i hi β hβ hsat
      exact (hdag i β hβ hsat).elim id fun ⟨_, hlt, _⟩ =>
        absurd (Nat.lt_of_lt_of_le hlt hi) (Nat.not_lt_zero _)
    | succ r ih =>
      intro i hi β hβ hsat
      exact (hdag i β hβ hsat).elim id fun ⟨j, hlt, hjsat⟩ =>
        ih j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hi)) β hβ hjsat
  refine l0_topm_frontier_union_sound hfront fun s hs => ?_
  have hs' : s < roots.length := by simpa [List.length_map] using hs
  have heq : (roots.map dagNode)[s]'hs = dagNode (roots[s]'hs') := by simp
  rw [heq]; exact hclose (rank (roots[s]'hs')) (roots[s]'hs') (Nat.le_refl _)

end FrontierUnion
end

/-! ## 2. Monotone Cutoff Transfer Suite, Root-OBBT Compatibility, & Monotonic Pool Merge -/

@[expose] public def UnifiedCachedDualCert (P : UnifiedProb) (lam0 : RVec P.p)
    (ν : Fin P.p → NodeState) (K : Nat) (θ : RVec P.n) (μ D_lo : Rat) (C : Fin P.p → Rat) :
    Prop :=
  (∀ j : Fin P.p, ν j ≠ .fixed0 →
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j) ∧
  0 ≤ μ ∧ nodeFixed1Count ν ≤ K ∧
  D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - ((K - nodeFixed1Count ν : Nat) : Rat) * μ +
    finSum (fun j : Fin P.p => if ν j = .fixed1 then lam0 j else 0) -
    finSum (fun j : Fin P.p =>
      match ν j with | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ))
@[expose] public def UnifiedMpDom0Cert (P : UnifiedProb) (lam0 : RVec P.p)
    (compId : Fin P.p → Nat) (ν : Fin P.p → NodeState) (grp : Fin P.p → Bool)
    (D_lo mpMax : Rat) (C : Fin P.p → Rat) : Prop :=
  (∀ j₁ j₂ : Fin P.p, grp j₁ = true → grp j₂ = true → compId j₁ = compId j₂) ∧
  (∀ j : Fin P.p, grp j = true → C j - lam0 j ≤ mpMax) ∧
  (∀ β : RVec P.p, P.BoxFeas β → Consistent ν β → ParCompDistFeas compId β →
    ∀ j₀ : Fin P.p, grp j₀ = true → β j₀ ≠ 0 →
      D_lo + (mpMax - (C j₀ - lam0 j₀)) ≤ parL0Obj P lam0 β)
@[expose] public def BoxSublevelRefines (P : UnifiedProb) (cfg : ParL0Spec P)
    (U : Rat) (lo' hi' : Fin P.p → Option Rat) : Prop :=
  ∀ β : RVec P.p, ParL0Feas P cfg β → parL0Obj P cfg.lam0 β ≤ U →
    ∀ j : Fin P.p, loSat (lo' j) (β j) ∧ hiSat (hi' j) (β j)
@[expose] public def optLoMax : Option Rat → Option Rat → Option Rat
  | none, b => b | a, none => a | some a, some b => some (max a b)
@[expose] public def optHiMin : Option Rat → Option Rat → Option Rat
  | none, b => b | a, none => a | some a, some b => some (min a b)
@[expose] public def ParFrontierNode.intersectBox {p : Nat} (F : ParFrontierNode p)
    (lo' hi' : Fin p → Option Rat) : ParFrontierNode p :=
  ⟨F.assign, F.mustPick, fun j => optLoMax (F.subLo j) (lo' j),
    fun j => optHiMin (F.subHi j) (hi' j)⟩
@[expose] public def suppEqBool {p : Nat} (β₁ β₂ : RVec p) : Bool :=
  (List.finRange p).all fun j => suppMask β₁ j == suppMask β₂ j
@[expose] public def poolMergeEntry {p : Nat} (M : Nat) (pool : TopMPool p)
    (e : TopMEntry p) : TopMPool p :=
  if pool.entries.any (fun x => suppEqBool e.beta x.beta && decide (x.pHi ≤ e.pHi)) then pool
  else ⟨(insertSorted e (pool.entries.filter fun x => !suppEqBool e.beta x.beta)).take M⟩
@[expose] public def poolMergeTwo {p : Nat} (M : Nat) (p₁ p₂ : TopMPool p) : TopMPool p :=
  p₂.entries.foldl (poolMergeEntry M) p₁
@[expose] public def mergeWorkerPools {p : Nat} (M : Nat) (pools : List (TopMPool p)) :
    TopMPool p := pools.foldl (poolMergeTwo M) TopMPool.empty
@[expose] public def PoolDominates {p : Nat} (M : Nat) (P_final P_worker : TopMPool p) : Prop :=
  P_worker.len ≤ P_final.len ∧
  (P_worker.len = M → 0 < M → P_final.len = M ∧ P_final.pHi (M - 1) ≤ P_worker.pHi (M - 1)) ∧
  (∀ a : Nat, a < P_worker.len →
    (∃ b : Nat, b < P_final.len ∧ suppEq (P_worker.beta a) (P_final.beta b) ∧
      P_final.pHi b ≤ P_worker.pHi a) ∨
    (P_final.len = M ∧ 0 < M ∧ P_final.pHi (M - 1) ≤ P_worker.pHi a))

/-! ### Private `UnifiedProb` Duality & Pool-Merge Helpers -/

private def unifiedCoordGap (P : UnifiedProb) (lam0 : RVec P.p) (ν : Fin P.p → NodeState)
    (θ : RVec P.n) (μ : Rat) (C : Fin P.p → Rat) (β : RVec P.p) (j : Fin P.p) : Rat :=
  (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) +
  (match ν j with
   | .fixed0 => 0 | .fixed1 => C j - lam0 j
   | .undec => max 0 (C j - lam0 j - μ) + (if β j ≠ 0 then μ else 0)) - β j * P.xtVec θ j

private theorem unified_dot_matVec (P : UnifiedProb) (β : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec β) θ = finSum (fun j => β j * P.xtVec θ j) := by
  unfold dot UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col
  have h1 : finSum (fun i => finSum (fun j => P.X i j * β j) * θ i) =
      finSum (fun i => finSum (fun j => P.X i j * β j * θ i)) :=
    finSum_congr fun i => by
      rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]; exact finSum_congr fun j => by ac_rfl
  rw [h1, finSum_swap]
  refine finSum_congr fun j => ?_
  unfold dot; rw [← finSum_mul_left]; exact finSum_congr fun i => by ac_rfl

private theorem unified_penCoord_zero (P : UnifiedProb) (j : Fin P.p) : P.penCoord j 0 = 0 := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
  simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
private theorem unified_coord_gap_nonneg {P : UnifiedProb} {lam0 : RVec P.p}
    {ν : Fin P.p → NodeState} {θ : RVec P.n} {μ : Rat} {C : Fin P.p → Rat}
    (hC : ∀ j : Fin P.p, ν j ≠ .fixed0 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent ν β) (j : Fin P.p) :
    0 ≤ unifiedCoordGap P lam0 ν θ μ C β j := by
  unfold unifiedCoordGap; cases hs : ν j with
  | fixed0 =>
    rw [(hcons j).1 hs, unified_penCoord_zero]
    simp only [↓reduceIte, Rat.add_zero, Rat.zero_mul, r_sub_zero]; exact Rat.le_refl
  | fixed1 =>
    have hnz := (hcons j).2 hs
    have hc := hC j (by rw [hs]; decide) (β j) (hβ j).1 (hβ j).2
    simp only [hnz, ↓reduceIte]
    have heq : lam0 j + P.penCoord j (β j) + (C j - lam0 j) = P.penCoord j (β j) + C j := by
      rw [Rat.sub_eq_add_neg,
        show lam0 j + P.penCoord j (β j) + (C j + -lam0 j) =
          (lam0 j + -lam0 j) + (P.penCoord j (β j) + C j) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    rw [heq, Rat.mul_comm (β j)]; exact r_sub_nonneg_of_le hc
  | undec =>
    by_cases hz : β j = 0
    · rw [hz, unified_penCoord_zero]
      simp only [↓reduceIte, ne_eq, not_true_eq_false, Rat.add_zero, Rat.zero_add, Rat.zero_mul,
        r_sub_zero]
      exact L0BwenProb.rat_max_ge_left 0 (C j - lam0 j - μ)
    · have hc := hC j (by rw [hs]; decide) (β j) (hβ j).1 (hβ j).2
      have hmax := L0BwenProb.rat_max_ge_right 0 (C j - lam0 j - μ)
      simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true]
      have h1 : P.penCoord j (β j) + C j ≤
          lam0 j + P.penCoord j (β j) + (max 0 (C j - lam0 j - μ) + μ) := by
        have hm := r_add_le_left (r_add_le_right hmax μ) (lam0 j + P.penCoord j (β j))
        rwa [show lam0 j + P.penCoord j (β j) + (C j - lam0 j - μ + μ) =
            P.penCoord j (β j) + C j by
          rw [r_sub_add_cancel, Rat.sub_eq_add_neg,
            show lam0 j + P.penCoord j (β j) + (C j + -lam0 j) =
              (lam0 j + -lam0 j) + (P.penCoord j (β j) + C j) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at hm
      rw [Rat.mul_comm (β j)]; exact r_sub_nonneg_of_le (Rat.le_trans hc h1)
private theorem unified_card_dual_sum_le {P : UnifiedProb} {lam0 : RVec P.p}
    {ν : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P lam0 ν K θ μ D_lo C)
    {β : RVec P.p} (hcons : Consistent ν β) (hcard : supportCount β ≤ K) :
    finSum (unifiedCoordGap P lam0 ν θ μ C β) ≤ parL0Obj P lam0 β - D_lo := by
  rcases hcert with ⟨_, hμ, _, hDlo⟩
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot UnifiedProb.res vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      rw [finSum_congr (g := fun i => P.res β i * P.res β i +
            ((-2) * (P.res β i * θ i) + θ i * θ i)) (fun i => r_sq_sub_expand _ _),
        finSum_add, finSum_add, finSum_mul_left, Rat.neg_mul, ← Rat.add_assoc,
        ← Rat.sub_eq_add_neg]
    rw [hns, hdot, Rat.mul_add, r_mul_sub, r_mul_sub 2, r_mul_sub (1 / 2),
      ← Rat.mul_assoc (1 / 2) 2, ← Rat.mul_assoc (1 / 2) 2,
      Rat.mul_comm (1 / 2) 2, r_half_two, Rat.one_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + (-dot P.y θ + dot (P.matVec β) θ) +
          (1 / 2) * normSq θ + -dot (P.matVec β) θ =
        (1 / 2) * normSq (P.res β) + (-dot P.y θ + (1 / 2) * normSq θ) +
          (dot (P.matVec β) θ + -dot (P.matVec β) θ) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [unified_dot_matVec P β θ] at hsq
  have hcomb :
      finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) +
      finSum (fun j : Fin P.p =>
        match ν j with | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ)) -
      finSum (fun j : Fin P.p => if ν j = .fixed1 then lam0 j else 0) +
      finSum (fun j : Fin P.p => if ν j = .undec ∧ β j ≠ 0 then μ else 0) -
      finSum (fun j : Fin P.p => β j * P.xtVec θ j) =
      finSum (unifiedCoordGap P lam0 ν θ μ C β) := by
    rw [← finSum_add, ← finSum_sub, ← finSum_add, ← finSum_sub]
    exact finSum_congr fun j => by
      unfold unifiedCoordGap; cases ν j
      · by_cases hz : β j = 0
        · simp only [hz, ↓reduceIte, ne_eq, not_true_eq_false, and_false, reduceCtorEq,
            r_sub_zero, Rat.add_zero]
        · simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, and_true, reduceCtorEq,
            r_sub_zero, Rat.add_assoc]
      · simp only [reduceCtorEq, false_and, ↓reduceIte, r_sub_zero, Rat.add_zero]
      · simp only [reduceCtorEq, false_and, ↓reduceIte, Rat.add_zero]
        simp only [Rat.sub_eq_add_neg]; ac_rfl
  have hns_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hcnt : finCount (fun j : Fin P.p => (ν j == .undec) && (if β j = 0 then false else true)) ≤
      K - nodeFixed1Count ν := by
    have hadd := finCount_add_disjoint (fun j : Fin P.p => ν j == .fixed1)
      (fun j : Fin P.p => (ν j == .undec) && (if β j = 0 then false else true))
      (fun j h1 => by simp only [beq_iff_eq] at h1; simp [h1])
    have hle : finCount (fun j : Fin P.p =>
        (ν j == .fixed1) || ((ν j == .undec) && (if β j = 0 then false else true))) ≤
        supportCount β := by
      unfold supportCount; refine finCount_le fun j hj => ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
      rcases hj with h1 | ⟨_, hnz⟩
      · simp [(hcons j).2 h1]
      · exact hnz
    unfold nodeFixed1Count
    exact Nat.le_sub_of_add_le' (hadd ▸ Nat.le_trans hle hcard)
  have hμsum : finSum (fun j : Fin P.p => if ν j = .undec ∧ β j ≠ 0 then μ else 0) =
      (finCount (fun j : Fin P.p => (ν j == .undec) && (if β j = 0 then false else true)) : Rat) *
        μ := by
    rw [← finSum_ite_bool_const]; exact finSum_congr fun j => by
      cases ν j <;> (by_cases hz : β j = 0 <;> simp [hz])
  have hμdiff : 0 ≤ ((K - nodeFixed1Count ν : Nat) : Rat) * μ -
      finSum (fun j : Fin P.p => if ν j = .undec ∧ β j ≠ 0 then μ else 0) := by
    rw [hμsum]
    exact r_sub_nonneg_of_le (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcnt) hμ)
  unfold parL0Obj
  have h1 : (1 / 2 : Rat) * normSq (P.res β) +
      finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) -
      (dot P.y θ - (1 / 2 : Rat) * normSq θ - ((K - nodeFixed1Count ν : Nat) : Rat) * μ +
        finSum (fun j : Fin P.p => if ν j = .fixed1 then lam0 j else 0) -
        finSum (fun j : Fin P.p =>
          match ν j with | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ))) ≤
      (1 / 2 : Rat) * normSq (P.res β) +
      finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) - D_lo :=
    r_sub_le Rat.le_refl hDlo
  have hdecomp : (1 / 2 : Rat) * normSq (P.res β) +
      finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) -
      (dot P.y θ - (1 / 2 : Rat) * normSq θ - ((K - nodeFixed1Count ν : Nat) : Rat) * μ +
        finSum (fun j : Fin P.p => if ν j = .fixed1 then lam0 j else 0) -
        finSum (fun j : Fin P.p =>
          match ν j with | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ))) =
      finSum (unifiedCoordGap P lam0 ν θ μ C β) +
      ((1 / 2 : Rat) * normSq (vecSub (P.res β) θ) +
        (((K - nodeFixed1Count ν : Nat) : Rat) * μ -
          finSum (fun j : Fin P.p => if ν j = .undec ∧ β j ≠ 0 then μ else 0))) := by
    rw [← hcomb]
    have hstep : (1 / 2 : Rat) * normSq (P.res β) +
        finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) -
        (dot P.y θ - (1 / 2 : Rat) * normSq θ - ((K - nodeFixed1Count ν : Nat) : Rat) * μ +
          finSum (fun j : Fin P.p => if ν j = .fixed1 then lam0 j else 0) -
          finSum (fun j : Fin P.p =>
            match ν j with | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ))) =
        ((1 / 2 : Rat) * normSq (P.res β) - (dot P.y θ - (1 / 2 : Rat) * normSq θ)) +
        (finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) +
          finSum (fun j : Fin P.p =>
            match ν j with | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ)) -
          finSum (fun j : Fin P.p => if ν j = .fixed1 then lam0 j else 0) +
          ((K - nodeFixed1Count ν : Nat) : Rat) * μ) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [hstep, hsq]
    simp only [Rat.sub_eq_add_neg]
    rw [show (1 / 2 : Rat) * normSq (vecSub (P.res β) θ) + -finSum (fun j => β j * P.xtVec θ j) +
          (finSum (fun j => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) +
            finSum (fun j => match ν j with
              | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j + -lam0 j + -μ)) +
            -finSum (fun j => if ν j = .fixed1 then lam0 j else 0) +
            ((K - nodeFixed1Count ν : Nat) : Rat) * μ) =
        finSum (fun j => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) +
          finSum (fun j => match ν j with
            | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j + -lam0 j + -μ)) +
          -finSum (fun j => if ν j = .fixed1 then lam0 j else 0) +
          (finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then μ else 0) +
            -finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then μ else 0)) +
          -finSum (fun j => β j * P.xtVec θ j) +
          ((1 / 2 : Rat) * normSq (vecSub (P.res β) θ) + ((K - nodeFixed1Count ν : Nat) : Rat) * μ)
        by rw [Rat.add_neg_cancel, Rat.add_zero]; ac_rfl]
    ac_rfl
  rw [hdecomp] at h1
  have hle_sum : finSum (unifiedCoordGap P lam0 ν θ μ C β) ≤
      finSum (unifiedCoordGap P lam0 ν θ μ C β) +
      ((1 / 2) * normSq (vecSub (P.res β) θ) +
        (((K - nodeFixed1Count ν : Nat) : Rat) * μ -
          finSum (fun j : Fin P.p => if ν j = .undec ∧ β j ≠ 0 then μ else 0))) := by
    have := r_add_le_left (Rat.add_nonneg hns_nn hμdiff) (finSum (unifiedCoordGap P lam0 ν θ μ C β))
    rwa [Rat.add_zero] at this
  exact Rat.le_trans hle_sum h1

private theorem unified_card_dual_weak_duality {P : UnifiedProb} {lam0 : RVec P.p}
    {ν : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P lam0 ν K θ μ D_lo C)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K) :
    D_lo ≤ parL0Obj P lam0 β := by
  have hle := unified_card_dual_sum_le hcert hcons hcard
  have hnn := finSum_nonneg (f := unifiedCoordGap P lam0 ν θ μ C β)
    fun j => unified_coord_gap_nonneg hcert.1 hβ hcons j
  exact r_le_of_sub_nonneg (Rat.le_trans hnn hle)
private theorem unified_screen_fix0_sound {P : UnifiedProb} {lam0 : RVec P.p}
    {ν : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo U G : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P lam0 ν K θ μ D_lo C)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hU : parL0Obj P lam0 β ≤ U) (hG : U - D_lo ≤ G)
    (j : Fin P.p) (hu : ν j = .undec) (hscr : C j - lam0 j + G < μ) : β j = 0 := by
  by_cases hz : β j = 0
  · exact hz
  · exfalso
    have hsum := unified_card_dual_sum_le hcert hcons hcard
    have hsing := L0BwenProb.finSum_single_le (unifiedCoordGap P lam0 ν θ μ C β)
      (fun i => unified_coord_gap_nonneg hcert.1 hβ hcons i) j
    have hgapj : unifiedCoordGap P lam0 ν θ μ C β j ≤ G :=
      Rat.le_trans hsing (Rat.le_trans hsum (Rat.le_trans (r_sub_le hU Rat.le_refl) hG))
    unfold unifiedCoordGap at hgapj; rw [hu] at hgapj
    simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true] at hgapj
    have hc := hcert.1 j (by rw [hu]; decide) (β j) (hβ j).1 (hβ j).2
    have hmax := L0BwenProb.rat_max_ge_left 0 (C j - lam0 j - μ)
    have hnn1 : 0 ≤ P.penCoord j (β j) + C j - β j * P.xtVec θ j := by
      rw [Rat.mul_comm (β j)]; exact r_sub_nonneg_of_le hc
    have hnn := Rat.add_nonneg hnn1 hmax
    have hlt := r_lt_of_le_lt (r_add_le_left hgapj (C j - lam0 j)) hscr
    have hlt' : (P.penCoord j (β j) + C j - β j * P.xtVec θ j) +
        max 0 (C j - lam0 j - μ) + μ < 0 + μ := by
      rw [Rat.zero_add]
      rwa [show C j - lam0 j +
            (lam0 j + P.penCoord j (β j) + (max 0 (C j - lam0 j - μ) + μ) - β j * P.xtVec θ j) =
          (P.penCoord j (β j) + C j - β j * P.xtVec θ j) +
            max 0 (C j - lam0 j - μ) + μ by
        simp only [Rat.sub_eq_add_neg]
        rw [show C j + -lam0 j +
              (lam0 j + P.penCoord j (β j) + (max 0 (C j + -lam0 j + -μ) + μ) +
                -(β j * P.xtVec θ j)) =
            (-lam0 j + lam0 j) + ((P.penCoord j (β j) + C j + -(β j * P.xtVec θ j)) +
              max 0 (C j + -lam0 j + -μ) + μ) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]] at hlt
    exact r_not_le_of_lt (r_add_lt_right hlt' (-μ))
      (by rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero])
private theorem unified_screen_fix1_sound {P : UnifiedProb} {lam0 : RVec P.p}
    {ν : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo U G : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P lam0 ν K θ μ D_lo C)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hU : parL0Obj P lam0 β ≤ U) (hG : U - D_lo ≤ G)
    (j : Fin P.p) (hu : ν j = .undec) (hscr : μ + G < C j - lam0 j) : β j ≠ 0 := by
  intro hz
  have hsum := unified_card_dual_sum_le hcert hcons hcard
  have hsing := L0BwenProb.finSum_single_le (unifiedCoordGap P lam0 ν θ μ C β)
    (fun i => unified_coord_gap_nonneg hcert.1 hβ hcons i) j
  have hgapj : unifiedCoordGap P lam0 ν θ μ C β j ≤ G :=
    Rat.le_trans hsing (Rat.le_trans hsum (Rat.le_trans (r_sub_le hU Rat.le_refl) hG))
  unfold unifiedCoordGap at hgapj; rw [hu, hz, unified_penCoord_zero] at hgapj
  simp only [↓reduceIte, ne_eq, not_true_eq_false, Rat.add_zero, Rat.zero_add, Rat.zero_mul,
    r_sub_zero] at hgapj
  have hmax := L0BwenProb.rat_max_ge_right 0 (C j - lam0 j - μ)
  have hle := r_le_add_of_sub_le (Rat.le_trans hmax hgapj)
  rw [Rat.add_comm] at hle
  exact r_not_le_of_lt hscr hle
private theorem suppEqBool_iff {p : Nat} (β₁ β₂ : RVec p) :
    suppEqBool β₁ β₂ = true ↔ suppEq β₁ β₂ := by
  unfold suppEqBool; rw [List.all_eq_true, suppEq_iff_suppMask]
  exact ⟨fun h => funext fun j => beq_iff_eq.mp (h j (List.mem_finRange j)),
    fun h j _ => beq_iff_eq.mpr (congrFun h j)⟩
private theorem getD_mem_par {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private theorem exists_getD_par {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i : Nat, i < l.length ∧ l.getD i d = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩
private theorem insertSorted_mem_par {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (y : TopMEntry p) : y ∈ insertSorted e l ↔ y = e ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons _ _ ih => unfold insertSorted; split <;> simp [ih, or_left_comm]
private theorem insertSorted_sorted_par {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun a b => a.pHi ≤ b.pHi)) :
    (insertSorted e l).Pairwise (fun a b => a.pHi ≤ b.pHi) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons x xs ih =>
    unfold insertSorted; rcases List.pairwise_cons.mp hs with ⟨hx, hxs⟩
    split
    · rename_i hle
      exact List.pairwise_cons.mpr ⟨fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ hle) (fun hm => Rat.le_trans hle (hx y hm)),
        List.pairwise_cons.mpr ⟨hx, hxs⟩⟩
    · rename_i hgt
      exact List.pairwise_cons.mpr ⟨fun y hy =>
        ((insertSorted_mem_par e xs y).mp hy).elim
          (fun h => by rw [h]; exact Rat.le_of_lt (Rat.not_le.mp hgt)) (hx y), ih hxs⟩
private theorem insertSorted_distinct_par {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hd : l.Pairwise (fun a b => ¬ suppEq a.beta b.beta))
    (hne : ∀ x ∈ l, ¬ suppEq e.beta x.beta) :
    (insertSorted e l).Pairwise (fun a b => ¬ suppEq a.beta b.beta) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons x xs ih =>
    unfold insertSorted; rcases List.pairwise_cons.mp hd with ⟨hx, hxs⟩
    split
    · exact List.pairwise_cons.mpr ⟨hne, List.pairwise_cons.mpr ⟨hx, hxs⟩⟩
    · exact List.pairwise_cons.mpr ⟨fun y hy =>
        ((insertSorted_mem_par e xs y).mp hy).elim
          (fun h hs => hne x List.mem_cons_self (suppEq_symm (h ▸ hs))) (hx y),
        ih hxs (fun y hy => hne y (List.mem_cons_of_mem x hy))⟩
private theorem pairwise_iff_getD_par {α : Type} (R : α → α → Prop) (l : List α) (d : α) :
    l.Pairwise R ↔ ∀ i j : Nat, i < j → j < l.length → R (l.getD i d) (l.getD j d) := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    rw [List.pairwise_cons, ih]; constructor
    · rintro ⟨hx, hxs⟩ i j hij hj
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        cases i with
        | zero => exact hx _ (getD_mem_par xs d (Nat.lt_of_succ_lt_succ (by simpa using hj)))
        | succ i' =>
          exact hxs i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ (by simpa using hj))
    · intro h; refine ⟨fun y hy => ?_, fun i j hij hj => ?_⟩
      · rcases exists_getD_par xs d hy with ⟨k, hk, rfl⟩
        simpa using h 0 (k + 1) (Nat.zero_lt_succ k) (by simpa using Nat.succ_lt_succ hk)
      · simpa using h (i + 1) (j + 1) (Nat.succ_lt_succ hij) (by simpa using Nat.succ_lt_succ hj)
private theorem parTopMPoolValid_iff_pw (P : UnifiedProb) (cfg : ParL0Spec P)
    (M : Nat) (pool : TopMPool P.p) :
    ParTopMPoolValid P cfg M pool ↔
      pool.len ≤ M ∧
      (∀ x ∈ pool.entries, ParL0Feas P cfg x.beta ∧ parL0Obj P cfg.lam0 x.beta ≤ x.pHi) ∧
      pool.entries.Pairwise (fun a b => ¬ suppEq a.beta b.beta) ∧
      pool.entries.Pairwise (fun a b => a.pHi ≤ b.pHi) := by
  unfold ParTopMPoolValid TopMPool.len TopMPool.beta TopMPool.pHi
  rw [pairwise_iff_getD_par _ pool.entries (defaultTopMEntry P.p),
      pairwise_iff_getD_par _ pool.entries (defaultTopMEntry P.p)]
  constructor
  · rintro ⟨hle, hfeas, hdist, hsort⟩
    refine ⟨hle, fun x hx => ?_,
      fun i j hij hj => hdist i j (Nat.lt_trans hij hj) hj (Nat.ne_of_lt hij),
      fun i j hij hj => hsort i j (Nat.le_of_lt hij) hj⟩
    rcases exists_getD_par pool.entries (defaultTopMEntry P.p) hx with ⟨a, ha, rfl⟩
    exact hfeas a ha
  · rintro ⟨hle, hfeas, hdist, hsort⟩
    refine ⟨hle, fun a ha => hfeas _ (getD_mem_par pool.entries _ ha),
      fun a b ha hb hab => by
        by_cases hlt : a < b
        · exact hdist a b hlt hb
        · exact fun h => hdist b a (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hab))
            ha (suppEq_symm h),
      fun a b hab hb => by
        by_cases heq : a = b
        · subst heq; exact Rat.le_refl
        · exact hsort a b (Nat.lt_of_le_of_ne hab heq) hb⟩
private theorem sorted_take_dom {p M : Nat} (hM : 0 < M) {l : List (TopMEntry p)}
    (hs : l.Pairwise (fun a b => a.pHi ≤ b.pHi)) {x : TopMEntry p} (hx : x ∈ l) :
    let pool' : TopMPool p := ⟨l.take M⟩
    (∃ b : Nat, b < pool'.len ∧ suppEq x.beta (pool'.beta b) ∧ pool'.pHi b ≤ x.pHi) ∨
    (pool'.len = M ∧ 0 < M ∧ pool'.pHi (M - 1) ≤ x.pHi) := by
  intro pool'; rcases exists_getD_par l (defaultTopMEntry p) hx with ⟨i, hi, hgi⟩
  have hget : ∀ k, k < M → (l.take M).getD k (defaultTopMEntry p) = l.getD k (defaultTopMEntry p) :=
    fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
      ← List.getD_eq_getElem?_getD]
  by_cases hlt : i < M
  · exact Or.inl ⟨i, by
        unfold pool' TopMPool.len; rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt, hi⟩,
      by unfold pool' TopMPool.beta; rw [hget i hlt, hgi]; exact suppEq_refl _,
      by unfold pool' TopMPool.pHi; rw [hget i hlt, hgi]; exact Rat.le_refl⟩
  · refine Or.inr ⟨by
        unfold pool' TopMPool.len; rw [List.length_take]
        exact Nat.min_eq_left (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_of_lt hi)), hM, ?_⟩
    unfold pool' TopMPool.pHi; rw [hget (M - 1) (Nat.sub_lt hM Nat.zero_lt_one), ← hgi]
    exact (pairwise_iff_getD_par _ l (defaultTopMEntry p)).mp hs (M - 1) i
      (Nat.lt_of_lt_of_le (Nat.sub_lt hM Nat.zero_lt_one) (Nat.le_of_not_lt hlt)) hi
private theorem poolDominates_refl {p : Nat} (M : Nat) (pool : TopMPool p) :
    PoolDominates M pool pool :=
  ⟨Nat.le_refl _, fun hf _ => ⟨hf, Rat.le_refl⟩,
   fun a ha => Or.inl ⟨a, ha, suppEq_refl _, Rat.le_refl⟩⟩
private theorem poolDominates_trans {p : Nat} {M : Nat} {p₃ p₂ p₁ : TopMPool p}
    (h32 : PoolDominates M p₃ p₂) (h21 : PoolDominates M p₂ p₁) : PoolDominates M p₃ p₁ := by
  refine ⟨Nat.le_trans h21.1 h32.1, fun hf hM => ?_, fun a ha => ?_⟩
  · have ⟨hf2, h2⟩ := h21.2.1 hf hM; have ⟨hf3, h3⟩ := h32.2.1 hf2 hM
    exact ⟨hf3, Rat.le_trans h3 h2⟩
  · rcases h21.2.2 a ha with ⟨b, hb, hsb, h2⟩ | ⟨hf2, hM, h2⟩
    · rcases h32.2.2 b hb with ⟨c, hc, hsc, h3⟩ | ⟨hf3, hM, h3⟩
      · exact Or.inl ⟨c, hc, suppEq_trans hsb hsc, Rat.le_trans h3 h2⟩
      · exact Or.inr ⟨hf3, hM, Rat.le_trans h3 h2⟩
    · have ⟨hf3, h3⟩ := h32.2.1 hf2 hM; exact Or.inr ⟨hf3, hM, Rat.le_trans h3 h2⟩
private theorem distinct_pool_no_inj_lt {p k n : Nat} {pw res : TopMPool p}
    (hdist : ∀ a b : Nat, a < pw.len → b < pw.len → a ≠ b → ¬ suppEq (pw.beta a) (pw.beta b))
    (hkle : k ≤ pw.len) (hlt : n < k)
    (hmap : ∀ i : Fin k, ∃ b : Fin n, suppEq (pw.beta i.val) (res.beta b.val)) : False := by
  let g : Fin k → Fin n := fun i => Classical.choose (hmap i)
  have hg : ∀ i : Fin k, suppEq (pw.beta i.val) (res.beta (g i).val) :=
    fun i => Classical.choose_spec (hmap i)
  rcases fin_pigeonhole_par hlt g with ⟨i, j, hij, hgeq⟩
  have hi := hg i; rw [hgeq] at hi
  exact hdist i.val j.val (Nat.lt_of_lt_of_le i.isLt hkle) (Nat.lt_of_lt_of_le j.isLt hkle)
    (fun hv => hij (Fin.ext hv)) (suppEq_trans hi (suppEq_symm (hg j)))
private theorem poolDominates_of_entry_cov {P : UnifiedProb} {cfg : ParL0Spec P} {M : Nat}
    {res pw : TopMPool P.p} (hres : ParTopMPoolValid P cfg M res)
    (hpw : ParTopMPoolValid P cfg M pw)
    (hcov : ∀ a : Nat, a < pw.len →
      (∃ b : Nat, b < res.len ∧ suppEq (pw.beta a) (res.beta b) ∧ res.pHi b ≤ pw.pHi a) ∨
      (res.len = M ∧ 0 < M ∧ res.pHi (M - 1) ≤ pw.pHi a)) :
    PoolDominates M res pw := by
  have hlen_ge : pw.len ≤ res.len := by
    by_cases hlt : res.len < pw.len
    · exact False.elim (distinct_pool_no_inj_lt hpw.2.2.1 (Nat.le_refl _) hlt fun i =>
        match hcov i.val i.isLt with
        | Or.inl ⟨b, hb, hsb, _⟩ => ⟨⟨b, hb⟩, hsb⟩
        | Or.inr ⟨hfM, _, _⟩ => absurd (hfM ▸ hlt) (Nat.not_lt.mpr hpw.1))
    · exact Nat.le_of_not_lt hlt
  refine ⟨hlen_ge, fun hfull hMpos => ?_, hcov⟩
  have hfM : res.len = M := Nat.le_antisymm hres.1 (hfull ▸ hlen_ge)
  refine ⟨hfM, ?_⟩
  by_cases hgt : pw.pHi (M - 1) < res.pHi (M - 1)
  · have hMsub : M - 1 < M := Nat.sub_lt hMpos Nat.zero_lt_one
    exact False.elim (distinct_pool_no_inj_lt hpw.2.2.1 (hfull ▸ Nat.le_refl M) hMsub
      fun i => by
        have hi_le := hpw.2.2.2 i.val (M - 1) (Nat.le_sub_one_of_lt i.isLt) (hfull ▸ hMsub)
        rcases hcov i.val (hfull ▸ i.isLt) with ⟨b, hb, hsb, hleb⟩ | ⟨_, _, hleb⟩
        · by_cases hbl : b = M - 1
          · subst hbl; exact absurd (Rat.le_trans hleb hi_le) (r_not_le_of_lt hgt)
          · exact ⟨⟨b, Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (hfM ▸ hb)) hbl⟩, hsb⟩
        · exact absurd (Rat.le_trans hleb hi_le) (r_not_le_of_lt hgt))
  · exact Rat.not_lt.mp hgt

private theorem poolMergeEntry_sound {P : UnifiedProb} {cfg : ParL0Spec P}
    {M : Nat} (hM : 0 < M) {pool : TopMPool P.p} (hv : ParTopMPoolValid P cfg M pool)
    (e : TopMEntry P.p) (he : ParL0Feas P cfg e.beta ∧ parL0Obj P cfg.lam0 e.beta ≤ e.pHi) :
    let pool' := poolMergeEntry M pool e
    ParTopMPoolValid P cfg M pool' ∧ PoolDominates M pool' pool ∧
    ((∃ b : Nat, b < pool'.len ∧ suppEq e.beta (pool'.beta b) ∧ pool'.pHi b ≤ e.pHi) ∨
     (pool'.len = M ∧ 0 < M ∧ pool'.pHi (M - 1) ≤ e.pHi)) := by
  intro pool'
  have ⟨_, hfeas_all, hpw_dist, hpw_sort⟩ := (parTopMPoolValid_iff_pw P cfg M pool).mp hv
  dsimp only [pool']; unfold poolMergeEntry
  by_cases hany : pool.entries.any (fun x => suppEqBool e.beta x.beta && decide (x.pHi ≤ e.pHi)) =
      true
  · simp only [hany, ↓reduceIte]
    rcases List.any_eq_true.mp hany with ⟨x, hx, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases exists_getD_par pool.entries (defaultTopMEntry P.p) hx with ⟨b, hb, hgb⟩
    exact ⟨hv, poolDominates_refl M pool, Or.inl ⟨b, hb,
      by unfold TopMPool.beta; rw [hgb]; exact (suppEqBool_iff _ _).mp hcond.1,
      by unfold TopMPool.pHi; rw [hgb]; exact hcond.2⟩⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    let filt := pool.entries.filter fun x => !suppEqBool e.beta x.beta
    have hne_filt : ∀ x ∈ filt, ¬ suppEq e.beta x.beta := fun x hx hsq => by
      have hb := (List.mem_filter.mp hx).2
      rw [(suppEqBool_iff e.beta x.beta).mpr hsq] at hb; cases hb
    have hsort_ins := insertSorted_sorted_par e filt (hpw_sort.filter _)
    have hv' : ParTopMPoolValid P cfg M ⟨(insertSorted e filt).take M⟩ := by
      rw [parTopMPoolValid_iff_pw]
      refine ⟨List.length_take_le M _, fun x hx =>
        ((insertSorted_mem_par e filt x).mp (List.mem_of_mem_take hx)).elim
          (fun h => h ▸ he) (fun hm => hfeas_all x (List.mem_filter.mp hm).1),
        (insertSorted_distinct_par e filt (hpw_dist.filter _) hne_filt).take, hsort_ins.take⟩
    have he_cov := sorted_take_dom hM hsort_ins
      ((insertSorted_mem_par e filt e).mpr (Or.inl rfl))
    refine ⟨hv', poolDominates_of_entry_cov hv' hv fun a ha => ?_, he_cov⟩
    let x := pool.entries.getD a (defaultTopMEntry P.p)
    have hx : x ∈ pool.entries := getD_mem_par pool.entries _ ha
    by_cases hseq : suppEq e.beta x.beta
    · have hlt : e.pHi < x.pHi := by
        by_cases hle : x.pHi ≤ e.pHi
        · exact False.elim (hany (List.any_eq_true.mpr
            ⟨x, hx, by simp [(suppEqBool_iff e.beta x.beta).mpr hseq, hle]⟩))
        · exact Rat.not_le.mp hle
      rcases he_cov with ⟨b, hb, hsb, hleb⟩ | ⟨hf, hMp, hleb⟩
      · exact Or.inl ⟨b, hb, suppEq_trans (suppEq_symm hseq) hsb,
          Rat.le_trans hleb (Rat.le_of_lt hlt)⟩
      · exact Or.inr ⟨hf, hMp, Rat.le_trans hleb (Rat.le_of_lt hlt)⟩
    · have hxf : x ∈ filt := List.mem_filter.mpr ⟨hx, by
        cases hsb : suppEqBool e.beta x.beta
        · rfl
        · exact False.elim (hseq ((suppEqBool_iff _ _).mp hsb))⟩
      exact sorted_take_dom hM hsort_ins ((insertSorted_mem_par e filt x).mpr (Or.inr hxf))

private theorem optLoMax_sat (a b : Option Rat) (z : Rat) (ha : loSat a z) (hb : loSat b z) :
    loSat (optLoMax a b) z := by
  cases a with
  | none => cases b <;> exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      unfold optLoMax; unfold loSat at ha hb ⊢
      change (if a ≤ b then b else a) ≤ z; split <;> assumption
private theorem optHiMin_sat (a b : Option Rat) (z : Rat) (ha : hiSat a z) (hb : hiSat b z) :
    hiSat (optHiMin a b) z := by
  cases a with
  | none => cases b <;> exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      unfold optHiMin; unfold hiSat at ha hb ⊢
      change z ≤ (if a ≤ b then a else b); split <;> assumption

public section

/-- **Theorem 2a — Core Monotone Cutoff Transfer (`<= std3`):** -/
public theorem l0_par_cutoff_monotone {P : UnifiedProb} {cfg : ParL0Spec P}
    {U_early U_final D_lo tol G : Rat} (hle : U_final ≤ U_early) :
    (U_early - D_lo ≤ tol → U_final - D_lo ≤ tol) ∧ (U_early < D_lo → U_final < D_lo) ∧
    (U_early - D_lo ≤ G → U_final - D_lo ≤ G) ∧
    (∀ β : RVec P.p, parL0Obj P cfg.lam0 β ≤ U_final → parL0Obj P cfg.lam0 β ≤ U_early) ∧
    (∀ {M : Nat} {P_early P_final : TopMPool P.p}, PoolDominates M P_final P_early →
      ∀ β : RVec P.p, ParTopMCovered P cfg M P_early tol β →
        ParTopMCovered P cfg M P_final tol β) := by
  refine ⟨fun h => Rat.le_trans (r_sub_le hle Rat.le_refl) h,
    fun h => r_lt_of_le_lt hle h,
    fun h => Rat.le_trans (r_sub_le hle Rat.le_refl) h,
    fun _ h => Rat.le_trans h hle, ?_⟩
  intro M P_early P_final hdom β hcov
  rcases hcov with ⟨a, ha, hs, hgap⟩ | ⟨hfull, hMpos, hcut⟩
  · rcases hdom.2.2 a ha with ⟨b, hb, hsb, hleb⟩ | ⟨hf, hMpos, hleb⟩
    · exact Or.inl ⟨b, hb, suppEq_trans hs hsb, Rat.le_trans (r_sub_le hleb Rat.le_refl) hgap⟩
    · exact Or.inr ⟨hf, hMpos, Rat.le_trans (r_sub_le hleb Rat.le_refl) hgap⟩
  · have ⟨hf, hleb⟩ := hdom.2.1 hfull hMpos
    exact Or.inr ⟨hf, hMpos, Rat.le_trans (r_sub_le hleb Rat.le_refl) hcut⟩

/-- **Theorem 2b — Monotone `DUAL_PRUNE` Transfer (`<= std3`, zero re-solving!):** -/
public theorem l0_par_dual_prune_monotone {P : UnifiedProb} {cfg : ParL0Spec P}
    {M : Nat} {P_final : TopMPool P.p} {F : ParFrontierNode P.p}
    {θ : RVec P.n} {μ D_lo U_early tol : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P cfg.lam0 F.assign cfg.mode.cap θ μ D_lo C)
    (hprune_early : U_early - D_lo ≤ tol)
    (hfull : P_final.len = M) (hMpos : 0 < M) (hle : P_final.pHi (M - 1) ≤ U_early) :
    P_final.pHi (M - 1) - D_lo ≤ tol ∧ L0TopMSubtreeClosed P cfg M P_final tol F := by
  refine ⟨Rat.le_trans (r_sub_le hle Rat.le_refl) hprune_early, fun β hβ hsat => ?_⟩
  have hwd := unified_card_dual_weak_duality hcert hβ.1 hsat.1 (cardFeas_le_cap hβ.2.1)
  exact Or.inr ⟨hfull, hMpos, Rat.le_trans (r_sub_le hle hwd) hprune_early⟩

section KelleyMonotone
variable {m p T : Nat} (P : L0BwenProb m p) {w : Fin T → Rat} {θ : Fin T → RVec m}
  {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat} {ν : Fin p → NodeState} {K : Nat}
  {μ U_early U_final : Rat}

/-- **Theorem 2b' — Monotone Kelley Multi-Cut `DUAL_PRUNE` Transfer (`<= std3`):** -/
public theorem l0_par_kelley_dual_prune_monotone (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1)
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i) {tol : Rat} (hμ : 0 ≤ μ)
    (hprune_early : U_early - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ tol)
    (hle : U_final ≤ U_early) :
    U_final - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ tol ∧
    (∀ {R : Type u} [ArchimedeanField R] (β : Fin p → R),
      P.toBwenProblem.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      ofRat (R := R) U_final - P.objR β ≤ ofRat tol) := by
  have hprune_fin : U_final - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ tol :=
    Rat.le_trans (r_sub_le hle Rat.le_refl) hprune_early
  refine ⟨hprune_fin, fun {R} _ β hβ hcons hcard => ?_⟩
  have hwd := l0_el0ps_kelley_multicut_weak_duality_R P hw hw1 θ hc hg hμ hβ hcons hcard
  have hq : U_final - tol ≤ kelleyMuDualObj c_agg_lo g_agg_hi ν K μ := r_sub_le_swap hprune_fin
  have hsubR := ofRat_le (R := R) hq; rw [ofRat_sub] at hsubR
  exact arch_sub_le_swap (le_trans hsubR (le_trans hwd.1 hwd.2))

/-- **Theorem 2c' — Monotone Kelley Multi-Cut `FIX0` Transfer (`[ArchimedeanField R]`):** -/
public theorem l0_par_kelley_fix0_monotone_R {R : Type u} [ArchimedeanField R]
    (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i) {G : Rat} (hμ : 0 ≤ μ)
    (hG_early : U_early - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ G) (hle : U_final ≤ U_early)
    (j : Fin p) (hu : ν j = .undec) (hscr : g_agg_hi j + G < μ) :
    ∀ β : Fin p → R, P.toBwenProblem.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      P.objR β ≤ ofRat U_final → β j = 0 := fun _ hβ hcons hcard hU =>
  l0_el0ps_kelley_multicut_screen_fix0_sound_R P hw hw1 θ hc hg hμ hG_early hβ hcons hcard
    (le_trans hU (ofRat_le hle)) j hu hscr

/-- **Theorem 2d' — Monotone Kelley Multi-Cut `FIX1` Transfer (`[ArchimedeanField R]`):** -/
public theorem l0_par_kelley_fix1_monotone_R {R : Type u} [ArchimedeanField R]
    (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i) {G : Rat} (hμ : 0 ≤ μ)
    (hG_early : U_early - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ G) (hle : U_final ≤ U_early)
    (j : Fin p) (hu : ν j = .undec) (hscr : μ + G < g_agg_hi j) :
    ∀ β : Fin p → R, P.toBwenProblem.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      P.objR β ≤ ofRat U_final → β j ≠ 0 := fun _ hβ hcons hcard hU =>
  l0_el0ps_kelley_multicut_screen_fix1_sound_R P hw hw1 θ hc hg hμ hG_early hβ hcons hcard
    (le_trans hU (ofRat_le hle)) j hu hscr
end KelleyMonotone

/-- **Theorem 2c — Monotone `FIX0` Variable-Fixing Transfer (`<= std3`, zero re-solving!):** -/
public theorem l0_par_fix0_monotone {P : UnifiedProb} {cfg : ParL0Spec P}
    {ν : Fin P.p → NodeState} {θ : RVec P.n} {μ D_lo U_early U_final G : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P cfg.lam0 ν cfg.mode.cap θ μ D_lo C)
    (hG_early : U_early - D_lo ≤ G) (hle : U_final ≤ U_early)
    (j : Fin P.p) (hu : ν j = .undec) (hscr : C j - cfg.lam0 j + G < μ) :
    U_final - D_lo ≤ G ∧
    (∀ β : RVec P.p, ParL0Feas P cfg β → Consistent ν β →
      parL0Obj P cfg.lam0 β ≤ U_final → β j = 0) :=
  ⟨Rat.le_trans (r_sub_le hle Rat.le_refl) hG_early, fun _ hβ hcons hU =>
    unified_screen_fix0_sound hcert hβ.1 hcons (cardFeas_le_cap hβ.2.1)
      (Rat.le_trans hU hle) hG_early j hu hscr⟩

/-- **Theorem 2d — Monotone `FIX1` Variable-Fixing Transfer (`<= std3`, zero re-solving!):** -/
public theorem l0_par_fix1_monotone {P : UnifiedProb} {cfg : ParL0Spec P}
    {ν : Fin P.p → NodeState} {θ : RVec P.n} {μ D_lo U_early U_final G : Rat} {C : Fin P.p → Rat}
    (hcert : UnifiedCachedDualCert P cfg.lam0 ν cfg.mode.cap θ μ D_lo C)
    (hG_early : U_early - D_lo ≤ G) (hle : U_final ≤ U_early)
    (j : Fin P.p) (hu : ν j = .undec) (hscr : μ + G < C j - cfg.lam0 j) :
    U_final - D_lo ≤ G ∧
    (∀ β : RVec P.p, ParL0Feas P cfg β → Consistent ν β →
      parL0Obj P cfg.lam0 β ≤ U_final → β j ≠ 0) :=
  ⟨Rat.le_trans (r_sub_le hle Rat.le_refl) hG_early, fun _ hβ hcons hU =>
    unified_screen_fix1_sound hcert hβ.1 hcons (cardFeas_le_cap hβ.2.1)
      (Rat.le_trans hU hle) hG_early j hu hscr⟩

/-- **Theorem 2d'' — Monotone `COMP_DISTINCT` `MUST_PICK` Transfer (`[ArchimedeanField R]`):** -/
public theorem l0_par_must_pick_monotone {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {θ : RVec m} {μ U_early U_final : Rat} (hμ : 0 ≤ μ)
    (hle : U_final ≤ U_early) (c : Fin nComp)
    (hmp_early : U_early < cardClusterDualWithout P compId ν K θ μ c) :
    U_final < cardClusterDualWithout P compId ν K θ μ c ∧
    (∀ β : Fin p → R, P.toBwenProblem.BoxFeasR β → ConsistentR ν β →
      CompDistinctFeasR compId β → supportSizeR β ≤ K → P.objR β ≤ ofRat U_final →
      ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0) :=
  ⟨r_lt_of_le_lt hle hmp_early, fun _ hβ hcons hcomp hcard hU =>
    l0_el0ps_cluster_must_pick_sound_R P compId hβ hcons hcomp hcard hμ
      (le_trans hU (ofRat_le hle)) c hmp_early⟩

/-- **Theorem 2e — Monotone `MP_DOM0` Transfer (`<= std3`, zero re-solving!):** -/
public theorem l0_par_mp_dom0_monotone {P : UnifiedProb} {cfg : ParL0Spec P}
    {ν : Fin P.p → NodeState} {grp : Fin P.p → Bool}
    {D_lo mpMax U_early U_final G : Rat} {C : Fin P.p → Rat}
    (hcd : cfg.useCompDist = true)
    (hcert : UnifiedMpDom0Cert P cfg.lam0 cfg.compId ν grp D_lo mpMax C)
    (hG_early : U_early - D_lo ≤ G) (hle : U_final ≤ U_early)
    (j₀ : Fin P.p) (hgrp0 : grp j₀ = true) (hscr : G < mpMax - (C j₀ - cfg.lam0 j₀)) :
    U_final - D_lo ≤ G ∧
    (∀ β : RVec P.p, ParL0Feas P cfg β → Consistent ν β →
      parL0Obj P cfg.lam0 β ≤ U_final → β j₀ = 0) := by
  refine ⟨Rat.le_trans (r_sub_le hle Rat.le_refl) hG_early, fun β hβ hcons hU => ?_⟩
  by_cases hz : β j₀ = 0
  · exact hz
  · exfalso
    have hlb := hcert.2.2 β hβ.1 hcons (hβ.2.2.2 hcd) j₀ hgrp0 hz
    have hlt := r_add_lt_right hscr D_lo
    rw [Rat.add_comm (mpMax - _) D_lo] at hlt
    have hub := Rat.le_trans hlb (Rat.le_trans hU (Rat.le_trans hle (r_le_add_of_sub_le hG_early)))
    exact r_not_le_of_lt hlt hub

/-- **Theorem 2f — Exact Root-OBBT Compatibility (`<= std3`):** -/
public theorem l0_par_root_obbt_compat {P : UnifiedProb} {cfg : ParL0Spec P}
    {M : Nat} {P_final : TopMPool P.p} {U_root tol : Rat} {lo' hi' : Fin P.p → Option Rat}
    (hobbt : BoxSublevelRefines P cfg U_root lo' hi')
    (hfull : P_final.len = M) (hMpos : 0 < M)
    (hle : P_final.pHi (M - 1) ≤ U_root) (htol : 0 ≤ tol) :
    BoxSublevelRefines P cfg (P_final.pHi (M - 1)) lo' hi' ∧
    (∀ F : ParFrontierNode P.p,
      L0TopMSubtreeClosed P cfg M P_final tol (F.intersectBox lo' hi') →
      L0TopMSubtreeClosed P cfg M P_final tol F) := by
  refine ⟨fun β hβ hU => hobbt β hβ (Rat.le_trans hU hle), fun F hclosed β hβ hsat => ?_⟩
  by_cases hU : parL0Obj P cfg.lam0 β ≤ P_final.pHi (M - 1)
  · have hb := hobbt β hβ (Rat.le_trans hU hle)
    exact hclosed β hβ ⟨hsat.1, hsat.2.1, fun j =>
      ⟨optLoMax_sat _ _ _ (hsat.2.2 j).1 (hb j).1, optHiMin_sat _ _ _ (hsat.2.2 j).2 (hb j).2⟩⟩
  · exact Or.inr ⟨hfull, hMpos,
      Rat.le_trans (r_sub_nonpos_of_le (Rat.le_of_lt (Rat.not_le.mp hU))) htol⟩
/-- **Theorem 2g — Monotonic Multi-Worker Pool Merge Soundness (`<= std3`):** -/
public theorem l0_par_pool_merge_sound {P : UnifiedProb} {cfg : ParL0Spec P}
    {M : Nat} (hM : 0 < M) {pools : List (TopMPool P.p)}
    (hvalid : ∀ pw ∈ pools, ParTopMPoolValid P cfg M pw) :
    let P_final := mergeWorkerPools M pools
    ParTopMPoolValid P cfg M P_final ∧
    (∀ pw ∈ pools, PoolDominates M P_final pw) ∧
    (∀ pw ∈ pools, pw.len = M → P_final.len = M ∧ P_final.pHi (M - 1) ≤ pw.pHi (M - 1)) ∧
    (∀ pw ∈ pools, ∀ (tol : Rat) (F : ParFrontierNode P.p),
      L0TopMSubtreeClosed P cfg M pw tol F → L0TopMSubtreeClosed P cfg M P_final tol F) := by
  have hfold_entry : ∀ (es : List (TopMEntry P.p)) (acc : TopMPool P.p),
      ParTopMPoolValid P cfg M acc →
      (∀ e ∈ es, ParL0Feas P cfg e.beta ∧ parL0Obj P cfg.lam0 e.beta ≤ e.pHi) →
      let res := es.foldl (poolMergeEntry M) acc
      ParTopMPoolValid P cfg M res ∧ PoolDominates M res acc ∧
      (∀ e ∈ es, (∃ b : Nat, b < res.len ∧ suppEq e.beta (res.beta b) ∧ res.pHi b ≤ e.pHi) ∨
        (res.len = M ∧ 0 < M ∧ res.pHi (M - 1) ≤ e.pHi)) := by
    intro es; induction es with
    | nil => intro acc hacc _; exact ⟨hacc, poolDominates_refl M acc, fun _ h => by cases h⟩
    | cons e rest ih =>
      intro acc hacc hes
      have hstep := poolMergeEntry_sound hM hacc e (hes e List.mem_cons_self)
      have hrest := ih (poolMergeEntry M acc e) hstep.1
        (fun x hx => hes x (List.mem_cons_of_mem e hx))
      refine ⟨hrest.1, poolDominates_trans hrest.2.1 hstep.2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · rcases hstep.2.2 with ⟨b, hb, hsb, hleb⟩ | ⟨hf, hMpos, hleb⟩
        · rcases hrest.2.1.2.2 b hb with ⟨c, hc, hsc, hlec⟩ | ⟨hf, hMpos, hlec⟩
          · exact Or.inl ⟨c, hc, suppEq_trans hsb hsc, Rat.le_trans hlec hleb⟩
          · exact Or.inr ⟨hf, hMpos, Rat.le_trans hlec hleb⟩
        · have ⟨hf', hle'⟩ := hrest.2.1.2.1 hf hMpos
          exact Or.inr ⟨hf', hMpos, Rat.le_trans hle' hleb⟩
      · exact hrest.2.2 x hmem
  have hmerge2 : ∀ (acc pw : TopMPool P.p),
      ParTopMPoolValid P cfg M acc → ParTopMPoolValid P cfg M pw →
      ParTopMPoolValid P cfg M (poolMergeTwo M acc pw) ∧
      PoolDominates M (poolMergeTwo M acc pw) acc ∧
      PoolDominates M (poolMergeTwo M acc pw) pw := fun acc pw hacc hpw => by
    have hf := hfold_entry pw.entries acc hacc ((parTopMPoolValid_iff_pw P cfg M pw).mp hpw).2.1
    exact ⟨hf.1, hf.2.1, poolDominates_of_entry_cov hf.1 hpw
      fun a ha => hf.2.2 (pw.entries.getD a (defaultTopMEntry P.p)) (getD_mem_par _ _ ha)⟩
  have hfold_pools : ∀ (ps : List (TopMPool P.p)) (acc : TopMPool P.p),
      ParTopMPoolValid P cfg M acc → (∀ pw ∈ ps, ParTopMPoolValid P cfg M pw) →
      let res := ps.foldl (poolMergeTwo M) acc
      ParTopMPoolValid P cfg M res ∧ PoolDominates M res acc ∧
      (∀ pw ∈ ps, PoolDominates M res pw) := by
    intro ps; induction ps with
    | nil => intro acc hacc _; exact ⟨hacc, poolDominates_refl M acc, fun _ h => by cases h⟩
    | cons pw rest ih =>
      intro acc hacc hps
      have hm2 := hmerge2 acc pw hacc (hps pw List.mem_cons_self)
      have hrest := ih (poolMergeTwo M acc pw) hm2.1
        (fun x hx => hps x (List.mem_cons_of_mem pw hx))
      refine ⟨hrest.1, poolDominates_trans hrest.2.1 hm2.2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact poolDominates_trans hrest.2.1 hm2.2.2
      · exact hrest.2.2 x hmem
  have hempty : ParTopMPoolValid P cfg M TopMPool.empty := by
    rw [parTopMPoolValid_iff_pw]
    exact ⟨Nat.zero_le M, by simp [TopMPool.empty], List.Pairwise.nil, List.Pairwise.nil⟩
  have hall := hfold_pools pools TopMPool.empty hempty hvalid
  refine ⟨hall.1, hall.2.2, fun pw hpw hfull => (hall.2.2 pw hpw).2.1 hfull hM,
    fun pw hpw tol F hcl β hβ hsat =>
      (l0_par_cutoff_monotone (P := P) (cfg := cfg) (U_early := 0) (U_final := 0)
        (D_lo := 0) (tol := tol) (G := 0) Rat.le_refl).2.2.2.2 (hall.2.2 pw hpw) β (hcl β hβ hsat)⟩

end

/-! ## 3. Zero-Concurrency-Axiom Parallel Total-`Wp` Composition Theorems -/

@[expose] public def ShardReturnAbiOk (mach : NativeMachine) (s : mach.abi.T.mach.MData)
    (ra : Int64) (scrBufs : List (BitVec 64 × List UInt8)) (abi : NativeAbi)
    (Q : NativeObs → Prop) (st : mach.abi.T.mach.State) : Prop :=
  mach.abi.T.mach.pc st = mach.toAddr ra ∧
  mach.abi.calleeSavedOk s (mach.abi.T.mach.data st) ∧
  mach.abi.spRestored s (mach.abi.T.mach.data st) ∧
  mach.abi.retGpr (mach.abi.T.mach.data st) = 1#64 ∧
  ∃ outs : NativeOutputs,
    ArenaReadsOuts (mach.abi.T.mach.mem (mach.abi.T.mach.data st)) scrBufs abi.outs outs ∧
    Q ⟨mach.abi.retGpr (mach.abi.T.mach.data st), outs⟩

public structure ParShardCall (mach : NativeMachine) where
  img : CodeImage
  entry : String
  abi : NativeAbi
  ins : NativeInputs
  baseAddr : Int64
  off : Nat
  inBufs : List (BitVec 64 × List UInt8)
  scrBufs : List (BitVec 64 × List UInt8)
  s : mach.abi.T.mach.MData
  ra : Int64
  Rframe : Mem 64 → Prop
  hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  hent : img.entry? entry = some off
  hoff : off < img.text.size
  hconf : ConformingCall mach img baseAddr abi ins inBufs scrBufs s ra maxNativeStack Rframe

@[expose] public def ParShardCall.initState {mach : NativeMachine} (c : ParShardCall mach) :
    mach.abi.T.mach.State :=
  mach.abi.T.mach.mkState c.s (mach.toAddr (c.baseAddr + Int64.ofNat c.off))

@[expose] public def ParShardCall.abiOk {mach : NativeMachine} (c : ParShardCall mach)
    (Q : NativeObs → Prop) (st : mach.abi.T.mach.State) : Prop :=
  ShardReturnAbiOk mach c.s c.ra c.scrBufs c.abi Q st
@[expose] public def ParFrontierWpResult {mach : NativeMachine}
    (stepRel : CodeImage → Int64 → mach.abi.T.mach.State → mach.abi.T.mach.State → Prop)
    (P : UnifiedProb) (cfg : ParL0Spec P) (M : Nat) (P_final : TopMPool P.p) (tol : Rat)
    (frontier : List (ParFrontierNode P.p))
    (rootCall : ParShardCall mach) (workerCall : Fin frontier.length → ParShardCall mach) :
    Prop :=
  (∃ rootSt',
    Steps (fun (_ : Unit) => stepRel rootCall.img rootCall.baseAddr) () rootCall.initState rootSt' ∧
    rootCall.abiOk (fun _ => L0TopMFrontierInv P cfg M P_final tol frontier) rootSt') ∧
  (∀ s : Fin frontier.length, ∃ wSt',
    Steps (fun (_ : Unit) => stepRel (workerCall s).img (workerCall s).baseAddr) ()
      (workerCall s).initState wSt' ∧
    (workerCall s).abiOk (fun _ => L0TopMSubtreeClosed P cfg M P_final tol frontier[s.val]) wSt') ∧
  ParTopMRashomonOpt P cfg M P_final tol ∧
  (∀ {R : Type u} [ArchimedeanField R], ParTopMRashomonOptR (R := R) P cfg M P_final tol)
@[expose] public def ParFallbackWpResult {mach : NativeMachine}
    (stepRel : CodeImage → Int64 → mach.abi.T.mach.State → mach.abi.T.mach.State → Prop)
    (P : UnifiedProb) (cfg : ParL0Spec P) (M : Nat) (tol : Rat)
    (frontier : List (ParFrontierNode P.p))
    (decodePool : Fin frontier.length → NativeOutputs → TopMPool P.p)
    (workerCall : Fin frontier.length → ParShardCall mach) : Prop :=
  ∃ (wSt : Fin frontier.length → mach.abi.T.mach.State)
    (wOuts : Fin frontier.length → NativeOutputs),
    let P_final := mergeWorkerPools M
      ((List.finRange frontier.length).map fun s => decodePool s (wOuts s))
    (∀ s : Fin frontier.length,
      Steps (fun (_ : Unit) => stepRel (workerCall s).img (workerCall s).baseAddr) ()
        (workerCall s).initState (wSt s) ∧
      mach.abi.T.mach.pc (wSt s) = mach.toAddr (workerCall s).ra ∧
      mach.abi.calleeSavedOk (workerCall s).s (mach.abi.T.mach.data (wSt s)) ∧
      mach.abi.spRestored (workerCall s).s (mach.abi.T.mach.data (wSt s)) ∧
      mach.abi.retGpr (mach.abi.T.mach.data (wSt s)) = 1#64 ∧
      ArenaReadsOuts (mach.abi.T.mach.mem (mach.abi.T.mach.data (wSt s)))
        (workerCall s).scrBufs (workerCall s).abi.outs (wOuts s)) ∧
    (∀ s : Fin frontier.length, PoolDominates M P_final (decodePool s (wOuts s))) ∧
    ParTopMRashomonOpt P cfg M P_final tol ∧
    (∀ {R : Type u} [ArchimedeanField R], ParTopMRashomonOptR (R := R) P cfg M P_final tol)

public section
section ParWp
variable {mach : NativeMachine}
  {step1 : CodeImage → Int64 → mach.abi.T.mach.State → (mach.abi.T.mach.State → Prop) → Prop}
  {stepRel : CodeImage → Int64 → mach.abi.T.mach.State → mach.abi.T.mach.State → Prop}
  {P : UnifiedProb} {cfg : ParL0Spec P} {M : Nat} {tol : Rat}
  {frontier : List (ParFrontierNode P.p)}

/-- **Arch-Free `ByteSemWpCore` → `Eventually (step1 img baseAddr)` Extraction (`<= std3`):** -/
public theorem wp_eventually_of_byteSemCore {dom : NativeDom} {post : NativePost}
    (c : ParShardCall mach)
    (hwp : ByteSemWpCore mach step1 c.img c.entry c.abi dom post) (hdom : dom c.ins = true)
    (hrc1 : ∀ obs, post c.ins obs → obs.rc = 1#64) :
    Eventually (step1 c.img c.baseAddr) (c.abiOk (post c.ins)) c.initState := by
  rcases hwp with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := c.hconf.shrink_bound hle hM
  exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcal, hsp, ⟨outs, hro, hpost⟩, _⟩ =>
    ⟨hpc, hcal, hsp, hrc1 _ hpost, outs, hro, hpost⟩)
    (hcall c.baseAddr c.hfit c.off c.hent c.hoff c.ins hdom c.inBufs c.scrBufs c.s c.ra R' hconfB)

/-- **Theorem 3a — Zero-Concurrency-Axiom Parallel Frontier Total-`Wp` Composition (`<= std3`):** -/
public theorem l0_par_frontier_wp_sound
    (hexists : ∀ {img baseAddr st Q},
      step1 img baseAddr st Q → ∃ st', stepRel img baseAddr st st' ∧ Q st')
    (hval : ParL0ValidProb P cfg.lam0) (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    {P_final : TopMPool P.p} (rootCall : ParShardCall mach)
    (hrootEv : Eventually (step1 rootCall.img rootCall.baseAddr)
      (rootCall.abiOk fun _ => L0TopMFrontierInv P cfg M P_final tol frontier) rootCall.initState)
    (workerCall : Fin frontier.length → ParShardCall mach)
    (hworkerEv : ∀ s : Fin frontier.length,
      Eventually (step1 (workerCall s).img (workerCall s).baseAddr)
        ((workerCall s).abiOk fun _ => L0TopMSubtreeClosed P cfg M P_final tol frontier[s.val])
        (workerCall s).initState) :
    ParFrontierWpResult.{u} stepRel P cfg M P_final tol frontier rootCall workerCall := by
  have hrootRun := eventually_exists_steps (e := ())
    (step1 := fun _ => step1 rootCall.img rootCall.baseAddr)
    (stepRel := fun _ => stepRel rootCall.img rootCall.baseAddr) (fun hs => hexists hs) hrootEv
  have hwRun : ∀ s : Fin frontier.length, ∃ wSt',
      Steps (fun (_ : Unit) => stepRel (workerCall s).img (workerCall s).baseAddr) ()
        (workerCall s).initState wSt' ∧
      (workerCall s).abiOk
        (fun _ => L0TopMSubtreeClosed P cfg M P_final tol frontier[s.val]) wSt' :=
    fun s => eventually_exists_steps (e := ())
      (step1 := fun _ => step1 (workerCall s).img (workerCall s).baseAddr)
      (stepRel := fun _ => stepRel (workerCall s).img (workerCall s).baseAddr)
      (fun hs => hexists hs) (hworkerEv s)
  rcases hrootRun with ⟨rootSt', hrootSteps, hrootAbi⟩
  have hoptQ := l0_topm_frontier_union_sound hrootAbi.2.2.2.2.choose_spec.2
    fun s hs => (hwRun ⟨s, hs⟩).choose_spec.2.2.2.2.2.choose_spec.2
  exact ⟨⟨rootSt', hrootSteps, hrootAbi⟩, hwRun, hoptQ,
    fun {_} _ => parL0_lift_rashomon_R hval hδ hoptQ⟩

/-- **Theorem 3a' — `ByteSemWpCore`-Driven Parallel Frontier `Wp` Composition (`<= std3`):** -/
public theorem l0_par_frontier_wp_of_specs
    (hexists : ∀ {img baseAddr st Q},
      step1 img baseAddr st Q → ∃ st', stepRel img baseAddr st st' ∧ Q st')
    (hval : ParL0ValidProb P cfg.lam0) (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    {P_final : TopMPool P.p} {rootDom : NativeDom} {rootPost : NativePost}
    (rootCall : ParShardCall mach)
    (hrootWp : ByteSemWpCore mach step1 rootCall.img rootCall.entry rootCall.abi rootDom rootPost)
    (hrootDom : rootDom rootCall.ins = true)
    (hrootSound : ∀ obs, rootPost rootCall.ins obs →
      obs.rc = 1#64 ∧ L0TopMFrontierInv P cfg M P_final tol frontier)
    (workerDom : Fin frontier.length → NativeDom) (workerPost : Fin frontier.length → NativePost)
    (workerCall : Fin frontier.length → ParShardCall mach)
    (hwWp : ∀ s : Fin frontier.length,
      ByteSemWpCore mach step1 (workerCall s).img (workerCall s).entry (workerCall s).abi
        (workerDom s) (workerPost s))
    (hwDom : ∀ s : Fin frontier.length, workerDom s (workerCall s).ins = true)
    (hwSound : ∀ s : Fin frontier.length, ∀ obs, workerPost s (workerCall s).ins obs →
      obs.rc = 1#64 ∧ L0TopMSubtreeClosed P cfg M P_final tol frontier[s.val]) :
    ParFrontierWpResult.{u} stepRel P cfg M P_final tol frontier rootCall workerCall :=
  l0_par_frontier_wp_sound.{u} (step1 := step1) (stepRel := stepRel) (@hexists) hval hδ rootCall
    (eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcal, hsp, hrc, outs, hro, hp⟩ =>
      ⟨hpc, hcal, hsp, hrc, outs, hro, (hrootSound _ hp).2⟩)
      (wp_eventually_of_byteSemCore rootCall hrootWp hrootDom (fun o h => (hrootSound o h).1)))
    workerCall fun s =>
      eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcal, hsp, hrc, outs, hro, hp⟩ =>
        ⟨hpc, hcal, hsp, hrc, outs, hro, (hwSound s _ hp).2⟩)
        (wp_eventually_of_byteSemCore (workerCall s) (hwWp s) (hwDom s)
          (fun o h => (hwSound s o h).1))

/-- **Theorem 3b — Zero-Concurrency-Axiom Parallel Fallback Solver Total-`Wp` Composition:** -/
public theorem l0_par_fallback_wp_sound
    (hexists : ∀ {img baseAddr st Q},
      step1 img baseAddr st Q → ∃ st', stepRel img baseAddr st st' ∧ Q st')
    (hval : ParL0ValidProb P cfg.lam0) (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    (hM : 0 < M)
    (hcover : ∀ β : RVec P.p, ParL0Feas P cfg β → ∃ s : Fin frontier.length, frontier[s.val].Sat β)
    (decodePool : Fin frontier.length → NativeOutputs → TopMPool P.p)
    (workerCall : Fin frontier.length → ParShardCall mach)
    (hworkerEv : ∀ s : Fin frontier.length,
      Eventually (step1 (workerCall s).img (workerCall s).baseAddr)
        ((workerCall s).abiOk fun obs =>
          ParTopMPoolValid P cfg M (decodePool s obs.outs) ∧
          L0TopMSubtreeClosed P cfg M (decodePool s obs.outs) tol frontier[s.val])
        (workerCall s).initState) :
    ParFallbackWpResult.{u} stepRel P cfg M tol frontier decodePool workerCall := by
  have hwRun : ∀ s : Fin frontier.length, ∃ wSt',
      Steps (fun (_ : Unit) => stepRel (workerCall s).img (workerCall s).baseAddr) ()
        (workerCall s).initState wSt' ∧
      (workerCall s).abiOk (fun obs =>
        ParTopMPoolValid P cfg M (decodePool s obs.outs) ∧
        L0TopMSubtreeClosed P cfg M (decodePool s obs.outs) tol frontier[s.val]) wSt' :=
    fun s => eventually_exists_steps (e := ())
      (step1 := fun _ => step1 (workerCall s).img (workerCall s).baseAddr)
      (stepRel := fun _ => stepRel (workerCall s).img (workerCall s).baseAddr)
      (fun hs => hexists hs) (hworkerEv s)
  let wSt : Fin frontier.length → mach.abi.T.mach.State := fun s => (hwRun s).choose
  let wOuts : Fin frontier.length → NativeOutputs :=
    fun s => (hwRun s).choose_spec.2.2.2.2.2.choose
  have habi := fun s => (hwRun s).choose_spec
  have hro := fun s => (hwRun s).choose_spec.2.2.2.2.2.choose_spec
  let pools := (List.finRange frontier.length).map fun s => decodePool s (wOuts s)
  have hmerge := l0_par_pool_merge_sound hM (pools := pools) fun pw hmem => by
    rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩; exact (hro s).2.1
  have hmem_s : ∀ s : Fin frontier.length, decodePool s (wOuts s) ∈ pools := fun s =>
    List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
  have hoptQ := l0_topm_frontier_union_sound
    ⟨hmerge.1, fun β hβ => Or.inr (hcover β hβ)⟩ fun s hs =>
      hmerge.2.2.2 (decodePool ⟨s, hs⟩ (wOuts ⟨s, hs⟩)) (hmem_s ⟨s, hs⟩) tol frontier[s]
        (hro ⟨s, hs⟩).2.2
  exact ⟨wSt, wOuts, fun s => ⟨(habi s).1, (habi s).2.1, (habi s).2.2.1, (habi s).2.2.2.1,
    (habi s).2.2.2.2.1, (hro s).1⟩, fun s => hmerge.2.1 _ (hmem_s s), hoptQ,
    fun {_} _ => parL0_lift_rashomon_R hval hδ hoptQ⟩

/-- **Theorem 3b' — `ByteSemWpCore`-Driven Parallel Fallback Solver Composition (`<= std3`):** -/
public theorem l0_par_fallback_wp_of_specs
    (hexists : ∀ {img baseAddr st Q},
      step1 img baseAddr st Q → ∃ st', stepRel img baseAddr st st' ∧ Q st')
    (hval : ParL0ValidProb P cfg.lam0) (hδ : cfg.useMinEff = true → 0 ≤ cfg.deltaMin)
    (hM : 0 < M)
    (hcover : ∀ β : RVec P.p, ParL0Feas P cfg β → ∃ s : Fin frontier.length, frontier[s.val].Sat β)
    (decodePool : Fin frontier.length → NativeOutputs → TopMPool P.p)
    (workerDom : Fin frontier.length → NativeDom) (workerPost : Fin frontier.length → NativePost)
    (workerCall : Fin frontier.length → ParShardCall mach)
    (hwWp : ∀ s : Fin frontier.length,
      ByteSemWpCore mach step1 (workerCall s).img (workerCall s).entry (workerCall s).abi
        (workerDom s) (workerPost s))
    (hwDom : ∀ s : Fin frontier.length, workerDom s (workerCall s).ins = true)
    (hwSound : ∀ s : Fin frontier.length, ∀ obs, workerPost s (workerCall s).ins obs →
      obs.rc = 1#64 ∧ ParTopMPoolValid P cfg M (decodePool s obs.outs) ∧
      L0TopMSubtreeClosed P cfg M (decodePool s obs.outs) tol frontier[s.val]) :
    ParFallbackWpResult.{u} stepRel P cfg M tol frontier decodePool workerCall :=
  l0_par_fallback_wp_sound.{u} (step1 := step1) (stepRel := stepRel) (@hexists) hval hδ hM
    hcover decodePool workerCall fun s =>
      eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcal, hsp, hrc, outs, hro, hp⟩ =>
        ⟨hpc, hcal, hsp, hrc, outs, hro, (hwSound s _ hp).2⟩)
        (wp_eventually_of_byteSemCore (workerCall s) (hwWp s) (hwDom s)
          (fun o h => (hwSound s o h).1))

end ParWp
end
/-! ## 4. Negative Non-Vacuity Theorems (Proof Architecture Checklist §5) -/
private def parCexProb : UnifiedProb := {
  n := 1, p := 1, ng := 0,
  hn := ⟨Nat.le_refl 1, by unfold bwenMaxDim; decide⟩,
  hp := ⟨Nat.le_refl 1, by unfold bwenMaxDim; decide⟩,
  hng := Nat.zero_le 1, X := fun _ _ => 1, y := fun _ => 2,
  lamPos := fun _ => 0, lamNeg := fun _ => 0, rho := fun _ => 0,
  lo := fun _ => some 0, hi := fun _ => none,
  hlamPos := fun _ => Rat.le_refl, hlamNeg := fun _ => Rat.le_refl, hrho := fun _ => Rat.le_refl,
  hbox := fun _ => rfl, gPtr := fun i => if i.val = 0 then 0 else 1,
  gKind := fun _ => .bwen, gWeight := fun _ => 0, hgPtr0 := rfl, hgPtrLast := rfl,
  hgPtrMono := fun g => by have := g.isLt; simp [Fin.castSucc, Fin.succ],
  hgWeight := fun _ => Rat.le_refl }
private def parCexCfg : ParL0Spec parCexProb := { lam0 := fun _ => 0, mode := .atMost 1 }
private def parCexIdx0 : Fin parCexProb.p := ⟨0, by decide⟩
private def parCexZeroPool : TopMPool parCexProb.p := ⟨[⟨fun _ => 0, 2⟩]⟩
private theorem finSum_fin1_par (f : Fin 1 → Rat) : finSum f = f 0 := by
  unfold finSum; exact Rat.zero_add _
private theorem parCex_idx_eq (j : Fin parCexProb.p) : j = parCexIdx0 := by
  apply Fin.ext; have hj := j.isLt; change j.val < 1 at hj; change j.val = 0
  exact Nat.le_zero.mp (Nat.le_of_lt_succ hj)
private theorem parCex_obj_eq (β : RVec parCexProb.p) :
    parL0Obj parCexProb parCexCfg.lam0 β = (1 / 2) * ratSq (2 - β parCexIdx0) := by
  unfold parL0Obj normSq UnifiedProb.res vecSub UnifiedProb.matVec UnifiedProb.penCoord
    ratPosPart ratNegPart parCexProb parCexCfg parCexIdx0
  rw [finSum_fin1_par, finSum_fin1_par, finSum_fin1_par]
  dsimp only
  rw [Rat.one_mul, r_zero_div]
  simp only [Rat.zero_mul, Rat.add_zero, ite_self]; rfl
private theorem parCex_validProb : ParL0ValidProb parCexProb parCexCfg.lam0 :=
  ⟨rfl, fun _ => rfl, fun _ => ⟨Rat.le_refl, trivial, Rat.le_refl⟩⟩
private theorem parCex_zero_feas : ParL0Feas parCexProb parCexCfg (fun _ => 0) :=
  ⟨fun _ => ⟨Rat.le_refl, trivial⟩,
   by unfold CardFeas supportCount finCount parCexCfg parCexProb; decide,
   fun h => by simp [parCexCfg] at h, fun h => by simp [parCexCfg] at h⟩
private theorem parCex_two_feas : ParL0Feas parCexProb parCexCfg (fun _ => 2) :=
  ⟨fun _ => ⟨by change (0 : Rat) ≤ 2; decide, trivial⟩,
   by unfold CardFeas supportCount finCount parCexCfg parCexProb; decide,
   fun h => by simp [parCexCfg] at h, fun h => by simp [parCexCfg] at h⟩
private theorem parCex_two_not_in_pool :
    ∀ a : Nat, a < parCexZeroPool.len → ¬ suppEq (fun _ => (2 : Rat)) (parCexZeroPool.beta a) := by
  intro a ha hsq
  have ha0 : a = 0 := by
    unfold TopMPool.len parCexZeroPool at ha; simp at ha; exact ha
  subst ha0
  exact (by decide : (2 : Rat) ≠ 0)
    ((hsq parCexIdx0).mpr (by unfold TopMPool.beta parCexZeroPool; rfl))
private theorem parCex_pool_valid : ParTopMPoolValid parCexProb parCexCfg 1 parCexZeroPool := by
  refine (parTopMPoolValid_iff_pw parCexProb parCexCfg 1 parCexZeroPool).mpr
    ⟨Nat.le_refl 1, fun x hx => ?_, List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩
  have hxeq : x = ⟨fun _ => 0, 2⟩ := by simpa [parCexZeroPool] using hx
  rw [hxeq]; refine ⟨parCex_zero_feas, ?_⟩
  rw [parCex_obj_eq]; unfold ratSq
  rw [r_sub_zero, ← Rat.mul_assoc, Rat.mul_comm (1 / 2) 2, r_half_two, Rat.one_mul]
  exact Rat.le_refl

public section

/-- **Theorem 4a — Missing-Shard Non-Vacuity Counterexample (`<= std3`):** -/
public theorem l0_par_missing_shard_not_closed :
    ∃ (P : UnifiedProb) (cfg : ParL0Spec P) (pool : TopMPool P.p) (F0 F1 : ParFrontierNode P.p),
      ParL0ValidProb P cfg.lam0 ∧ L0TopMFrontierInv P cfg 1 pool 0 [F0, F1] ∧
      L0TopMSubtreeClosed P cfg 1 pool 0 F0 ∧ ¬ ParTopMRashomonOpt P cfg 1 pool 0 := by
  let F0 : ParFrontierNode parCexProb.p := ParFrontierNode.ofAssign (fun _ => .fixed0)
  let F1 : ParFrontierNode parCexProb.p := ParFrontierNode.ofAssign (fun _ => .fixed1)
  refine ⟨parCexProb, parCexCfg, parCexZeroPool, F0, F1, parCex_validProb,
    ⟨parCex_pool_valid, fun β _ => ?_⟩, ?_, ?_⟩
  · by_cases hz : β parCexIdx0 = 0
    · refine Or.inr ⟨⟨0, by decide⟩, ⟨?_, (fun _ h => by cases h), fun _ => ⟨trivial, trivial⟩⟩⟩
      intro j; rw [parCex_idx_eq j]; exact ⟨fun _ => hz, fun h => by cases h⟩
    · refine Or.inr ⟨⟨1, by decide⟩, ⟨?_, (fun _ h => by cases h), fun _ => ⟨trivial, trivial⟩⟩⟩
      intro j; rw [parCex_idx_eq j]; exact ⟨(fun h => by cases h), fun _ => hz⟩
  · intro β _ hsat
    have hz : β parCexIdx0 = 0 := (hsat.1 parCexIdx0).1 rfl
    refine Or.inl ⟨0, by decide, fun j => ?_, ?_⟩
    · rw [parCex_idx_eq j]; unfold TopMPool.beta parCexZeroPool; simp [hz]
    · rw [parCex_obj_eq, hz]; unfold TopMPool.pHi parCexZeroPool ratSq
      change (2 : Rat) - 1 / 2 * ((2 - 0) * (2 - 0)) ≤ 0
      rw [r_sub_zero, ← Rat.mul_assoc, Rat.mul_comm (1 / 2) 2, r_half_two, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.add_neg_cancel]
      exact Rat.le_refl
  · intro hopt
    have hcut := (hopt.2.1 (fun _ => 2) parCex_two_feas parCex_two_not_in_pool).2.2.1
    rw [parCex_obj_eq] at hcut
    unfold TopMPool.pHi parCexZeroPool ratSq at hcut
    change (2 : Rat) - 1 / 2 * ((2 - 2) * (2 - 2)) ≤ 0 at hcut
    rw [Rat.sub_eq_add_neg 2 2, Rat.add_neg_cancel, Rat.zero_mul, Rat.mul_zero, r_sub_zero] at hcut
    exact absurd hcut (by decide)

/-- **Theorem 4b — Empty-Frontier Equivalence (`<= std3`):** -/
public theorem l0_par_empty_frontier_iff_root_closed {P : UnifiedProb} {cfg : ParL0Spec P}
    {M : Nat} {P_final : TopMPool P.p} {tol : Rat} :
    L0TopMFrontierInv P cfg M P_final tol [] ↔ ParTopMRashomonOpt P cfg M P_final tol := by
  constructor
  · intro hfront; exact l0_topm_frontier_union_sound hfront (fun _ hs => by simp at hs)
  · intro hopt
    refine ⟨hopt.1, fun β hβ => Or.inl ?_⟩
    by_cases hex : ∃ a : Nat, a < P_final.len ∧ suppEq β (P_final.beta a)
    · rcases hex with ⟨a, ha, hsupp⟩; exact Or.inl ⟨a, ha, hsupp, (hopt.2.2.1 a ha β hβ hsupp).1⟩
    · have ⟨hf, hMp, hcut, _⟩ := hopt.2.1 β hβ (fun a ha hsupp => hex ⟨a, ha, hsupp⟩)
      exact Or.inr ⟨hf, hMp, hcut⟩

/-- **Theorem 4c — Cutoff Increase Unsoundness Counterexample (`<= std3`):** -/
public theorem l0_par_cut_increase_unsound :
    ∃ (P : UnifiedProb) (cfg : ParL0Spec P) (pool : TopMPool P.p) (F1 : ParFrontierNode P.p)
      (θ : RVec P.n) (C : Fin P.p → Rat) (U_early D_lo tol : Rat),
      U_early < pool.pHi 0 ∧ UnifiedCachedDualCert P cfg.lam0 F1.assign cfg.mode.cap θ 0 D_lo C ∧
      U_early - D_lo ≤ tol ∧ ¬ (pool.pHi 0 - D_lo ≤ tol) ∧
      ¬ L0TopMSubtreeClosed P cfg 1 pool tol F1 := by
  let F1 : ParFrontierNode parCexProb.p := ParFrontierNode.ofAssign (fun _ => .fixed1)
  have hp0 : parCexZeroPool.pHi 0 = 2 := by unfold TopMPool.pHi parCexZeroPool; rfl
  refine ⟨parCexProb, parCexCfg, parCexZeroPool, F1, fun _ => 0, fun _ => 0, 0, 0, 0,
    by rw [hp0]; decide, ?_, by rw [r_sub_zero]; exact Rat.le_refl,
    by rw [hp0, r_sub_zero]; decide, ?_⟩
  · refine ⟨fun j _ z _ _ => ?_, Rat.le_refl, ?_, ?_⟩
    · unfold UnifiedProb.xtVec UnifiedProb.col dot UnifiedProb.penCoord ratPosPart ratNegPart
        ratSq parCexProb
      rw [finSum_fin1_par]; dsimp only
      rw [Rat.mul_zero, Rat.zero_mul, r_zero_div]
      simp only [Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
    · unfold nodeFixed1Count finCount F1 ParFrontierNode.ofAssign parCexCfg CardMode.cap parCexProb
      decide
    · unfold dot normSq ratSq parCexProb parCexCfg F1 ParFrontierNode.ofAssign
      rw [finSum_fin1_par, finSum_fin1_par, finSum_fin1_par, finSum_fin1_par]; dsimp only
      simp only [Rat.mul_zero, r_sub_zero, Rat.add_zero, ↓reduceIte]
      exact Rat.le_refl
  · intro hcl
    have hsat : F1.Sat (fun _ => 2) :=
      ⟨fun _ => ⟨(fun h => by cases h), fun _ => (by decide : (2 : Rat) ≠ 0)⟩,
       (fun _ h => by cases h), fun _ => ⟨trivial, trivial⟩⟩
    rcases hcl (fun _ => 2) parCex_two_feas hsat with ⟨a, ha, hsq, _⟩ | ⟨_, _, hcut⟩
    · exact parCex_two_not_in_pool a ha hsq
    · rw [parCex_obj_eq] at hcut; have hp0' : parCexZeroPool.pHi (1 - 1) = 2 := hp0
      rw [hp0'] at hcut; unfold ratSq at hcut
      rw [Rat.sub_eq_add_neg 2 2, Rat.add_neg_cancel, Rat.zero_mul, Rat.mul_zero,
        r_sub_zero] at hcut
      exact absurd hcut (by decide)

end
/-! ## 5. `<= std3` Compile-Time Axiom Guards -/
#assert_std3 l0_topm_frontier_union_sound
#assert_std3 l0_topm_frontier_union_sound_R
#assert_std3 l0_topm_resplit_tree_sound
#assert_std3 l0_topm_resplit_forest_sound
#assert_std3 l0_topm_resplit_forest_sound_R
#assert_std3 l0_topm_resplit_dag_sound
#assert_std3 l0_par_cutoff_monotone
#assert_std3 l0_par_dual_prune_monotone
#assert_std3 l0_par_kelley_dual_prune_monotone
#assert_std3 l0_par_fix0_monotone
#assert_std3 l0_par_kelley_fix0_monotone_R
#assert_std3 l0_par_fix1_monotone
#assert_std3 l0_par_kelley_fix1_monotone_R
#assert_std3 l0_par_must_pick_monotone
#assert_std3 l0_par_mp_dom0_monotone
#assert_std3 l0_par_root_obbt_compat
#assert_std3 l0_par_pool_merge_sound
#assert_std3 wp_eventually_of_byteSemCore
#assert_std3 l0_par_frontier_wp_sound
#assert_std3 l0_par_frontier_wp_of_specs
#assert_std3 l0_par_fallback_wp_sound
#assert_std3 l0_par_fallback_wp_of_specs
#assert_std3 l0_par_missing_shard_not_closed
#assert_std3 l0_par_empty_frontier_iff_root_closed
#assert_std3 l0_par_cut_increase_unsound

end LeanQbe.T.Examples.NumOpt.Spec
