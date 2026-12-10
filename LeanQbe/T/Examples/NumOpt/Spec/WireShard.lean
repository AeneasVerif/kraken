/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Wire
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.WireShard`: Verified Multi-Core Sharded & Batched Stage-2 Composition

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) composition theorems for parallel sharded
Stage-2 certification:
1. `ShardPartition m T`: contiguous partition of `[0, m)` into `T` non-empty shard intervals
   `[sPtr t, sPtr (t + 1))`, with constructive shard lookup `ShardPartition.locate` and partition
   sum identity `ShardPartition.sum_eq` (via `finSum_rangeSum_partition` from `Wire.lean`).
2. `BwenProbOptCertified`: unified Tier-1 + Tier-2 optimality gap and `1`-strong-concavity
   dual-sphere certificate predicate.
3. `unified_weak_duality_of_shards` (`#assert_std3`): composes a certified primal upper bound
   `P_hi ≥ P(β)`, a certified dual fit lower bound `dual_fit_lo ≤ ⟨y, θ⟩ - ½‖θ‖₂²`, and `T`
   independently certified per-shard conjugate upper bounds `C_t_hi ≥ ∑_{g ∈ shard t} Ω_g^*(X_gᵀ θ)`
   into the exact `BwenProbOptCertified` guarantee (plus Tier-1 `BwenProblem` specialization).
4. `unified_batch_duality_of_shards` (`#assert_std3`): lifts sharded certification to a `K`-point
   regularization path (`SharedXPath K`) sharing the same design matrix `X`, verified in a single
   streaming pass over `X` across `T` CPU cores.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T

/-! ## 1. Contiguous Shard Partition & Constructive Shard Lookup -/

/-- A contiguous partition of `[0, m)` into `T` non-empty shard intervals
`[sPtr t, sPtr (t + 1))`. -/
public structure ShardPartition (m T : Nat) where
  sPtr : Fin (T + 1) → Nat
  hsPtr0 : sPtr ⟨0, Nat.zero_lt_succ T⟩ = 0
  hsPtrLast : sPtr ⟨T, Nat.lt_succ_self T⟩ = m
  hsPtrMono : ∀ t : Fin T, sPtr t.castSucc < sPtr t.succ

namespace ShardPartition

/-- Inclusive start index of shard `t`. -/
@[expose] public def start {m T : Nat} (sp : ShardPartition m T) (t : Fin T) : Nat :=
  sp.sPtr t.castSucc

/-- Exclusive end index of shard `t`. -/
@[expose] public def stop {m T : Nat} (sp : ShardPartition m T) (t : Fin T) : Nat :=
  sp.sPtr t.succ

/-- Partition sum identity: summing `rangeSum` across all `T` shards recovers `finSum`. -/
public theorem sum_eq {m T : Nat} (sp : ShardPartition m T) (f : Fin m → Rat) :
    finSum (fun t : Fin T => rangeSum (sp.start t) (sp.stop t) f) = finSum f :=
  finSum_rangeSum_partition sp.sPtr sp.hsPtr0 sp.hsPtrLast sp.hsPtrMono f

/-- Monotonicity of `sPtr` across arbitrary indices `a ≤ b`. -/
public theorem sPtr_mono_le {m T : Nat} (sp : ShardPartition m T) {a b : Fin (T + 1)}
    (hab : a.val ≤ b.val) : sp.sPtr a ≤ sp.sPtr b := by
  have aux : ∀ d : Nat, ∀ i : Nat, (hi : i + d < T + 1) →
      sp.sPtr ⟨i, by omega⟩ ≤ sp.sPtr ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have hstep := sp.hsPtrMono ⟨i + d, by omega⟩
      exact Nat.le_trans (ih i (by omega)) (Nat.le_of_lt hstep)
  have h := aux (b.val - a.val) a.val (by omega)
  have hba : a.val + (b.val - a.val) = b.val := by omega
  simpa [hba] using h

@[expose] public def locateAux :
    ∀ (T : Nat) (ptr : Fin (T + 1) → Nat)
      (_hmono : ∀ t : Fin T, ptr t.castSucc < ptr t.succ)
      (x : Nat) (_h0 : ptr ⟨0, Nat.zero_lt_succ T⟩ ≤ x)
      (_h1 : x < ptr ⟨T, Nat.lt_succ_self T⟩),
      { t : Fin T // ptr t.castSucc ≤ x ∧ x < ptr t.succ }
  | 0, _, _, _, h0, h1 => False.elim (by omega)
  | T + 1, ptr, hmono, x, h0, h1 =>
    if hlast : ptr ⟨T, by omega⟩ ≤ x then
      ⟨⟨T, Nat.lt_succ_self T⟩, hlast, h1⟩
    else
      let res := locateAux T (fun i => ptr i.castSucc) (fun t => hmono t.castSucc)
        x h0 (by change x < ptr ⟨T, by omega⟩; omega)
      ⟨res.val.castSucc, res.property⟩

/-- Constructively locate the unique shard `t : Fin T` containing index `g : Fin m`. -/
@[expose] public def locate {m T : Nat} (sp : ShardPartition m T) (g : Fin m) : Fin T :=
  (locateAux T sp.sPtr sp.hsPtrMono g.val
    (by rw [sp.hsPtr0]; exact Nat.zero_le _)
    (by rw [sp.hsPtrLast]; exact g.isLt)).val

/-- `sp.locate g` contains `g`. -/
public theorem locate_mem {m T : Nat} (sp : ShardPartition m T) (g : Fin m) :
    sp.start (sp.locate g) ≤ g.val ∧ g.val < sp.stop (sp.locate g) :=
  (locateAux T sp.sPtr sp.hsPtrMono g.val
    (by rw [sp.hsPtr0]; exact Nat.zero_le _)
    (by rw [sp.hsPtrLast]; exact g.isLt)).property

/-- Any shard containing `g` equals `sp.locate g`. -/
public theorem locate_unique {m T : Nat} (sp : ShardPartition m T) (g : Fin m) (t : Fin T)
    (hlo : sp.start t ≤ g.val) (hhi : g.val < sp.stop t) : t = sp.locate g := by
  have ⟨hlo', hhi'⟩ := sp.locate_mem g
  apply Fin.ext
  by_cases hne : t.val = (sp.locate g).val
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : sp.sPtr t.succ ≤ sp.sPtr (sp.locate g).castSucc :=
        sp.sPtr_mono_le (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
      dsimp only [start, stop] at hhi hlo'
      omega
    · have hle : sp.sPtr (sp.locate g).succ ≤ sp.sPtr t.castSucc :=
        sp.sPtr_mono_le (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
      dsimp only [start, stop] at hlo hhi'
      omega

/-- Trivial 1-shard partition covering `[0, m)` when `0 < m`. -/
@[expose] public def single (m : Nat) (hm : 0 < m) : ShardPartition m 1 where
  sPtr := fun k => if k.val == 0 then 0 else m
  hsPtr0 := by rfl
  hsPtrLast := by rfl
  hsPtrMono := fun t => by
    have : t.val = 0 := by omega
    simp [Fin.castSucc, Fin.succ, hm]

end ShardPartition

/-! ## 2. Certified Optimality Predicate & Shard Conjugate Predicate -/

/-- Master unified Tier-1 + Tier-2 optimality certificate for `(P, β, sβ, θ, P_hi, D_lo, gap_hi)`:
1. Primal feasibility `P.BoxFeas β`, valid group-norm bounds `P.NormBounds β sβ`,
   and certified primal upper bound `P.unifiedObj β sβ ≤ P_hi`.
2. Certified duality gap bound `P_hi - D_lo ≤ gap_hi`.
3. For EVERY box-feasible `β'` with valid `s'`:
   - Weak-duality optimality gap: `P.unifiedObj β sβ - P.unifiedObj β' s' ≤ gap_hi`, and
   - `1`-strong-concavity dual sphere:
     `(1 / 2) * normSq (vecSub (P.res β') θ) ≤ P.unifiedObj β' s' - D_lo`.
4. For every global minimizer `β*` (with `P.unifiedObj β* s* ≤ P.unifiedObj β sβ`):
   `normSq (vecSub (P.res β*) θ) ≤ 2 * gap_hi`. -/
@[expose] public def BwenProbOptCertified (P : UnifiedProb) (β : RVec P.p)
    (sβ : Fin P.effNg → Rat) (θ : RVec P.n) (P_hi D_lo gap_hi : Rat) : Prop :=
  P.BoxFeas β ∧
  P.NormBounds β sβ ∧
  P.unifiedObj β sβ ≤ P_hi ∧
  P_hi - D_lo ≤ gap_hi ∧
  (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
    P.unifiedObj β sβ - P.unifiedObj β' s' ≤ gap_hi ∧
    (1 / 2) * normSq (vecSub (P.res β') θ) ≤ P.unifiedObj β' s' - D_lo) ∧
  (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat), P.BoxFeas βstar → P.NormBounds βstar sStar →
    P.unifiedObj βstar sStar ≤ P.unifiedObj β sβ →
    normSq (vecSub (P.res βstar) θ) ≤ 2 * gap_hi)

/-- Independently certified per-shard conjugate upper bound on block interval `[g0, g1)`:
`C_hi ≥ ∑_{g ∈ [g0, g1)} C_g` where each `C_g` certifies `Ω_g^*(X_gᵀ θ) ≤ C_g`. -/
@[expose] public def ShardConjBound (P : UnifiedProb) (θ : RVec P.n)
    (g0 g1 : Nat) (C_hi : Rat) : Prop :=
  ∃ C : Fin P.effNg → Rat,
    (∀ g : Fin P.effNg, g0 ≤ g.val → g.val < g1 → P.BlockConjBound g (P.xtVec θ) (C g)) ∧
    rangeSum g0 g1 C ≤ C_hi

/-- Construct a `ShardConjBound` directly from a global per-block bound family `C`. -/
public theorem ShardConjBound.of_blockBounds {P : UnifiedProb} {θ : RVec P.n}
    {C : Fin P.effNg → Rat} {g0 g1 : Nat} {C_hi : Rat}
    (hC : ∀ g : Fin P.effNg, g0 ≤ g.val → g.val < g1 → P.BlockConjBound g (P.xtVec θ) (C g))
    (hsum : rangeSum g0 g1 C ≤ C_hi) :
    ShardConjBound P θ g0 g1 C_hi :=
  ⟨C, hC, hsum⟩

/-! ## 3. Master Multi-Core Sharded Weak Duality Composition (`<= std3`) -/

/-- **Master Multi-Core Sharded Weak Duality Composition (`<= std3`):**
Given a contiguous partition `sp` of `[0, P.effNg)` into `T` shards, a certified primal upper
bound `P_hi ≥ P(β; sβ)`, a certified dual fit lower bound `dual_fit_lo ≤ ⟨y, θ⟩ - ½‖θ‖₂²`,
and `T` independently certified per-shard conjugate upper bounds `shardC t`, the combined
`D_lo ≤ dual_fit_lo - ∑_t shardC t` and `gap_hi ≥ P_hi - D_lo` yield the exact same
`BwenProbOptCertified` theorem as monolithic single-core Stage-2 verification! -/
public theorem unified_weak_duality_of_shards (P : UnifiedProb) {T : Nat}
    (sp : ShardPartition P.effNg T)
    {β : RVec P.p} {sβ : Fin P.effNg → Rat} {θ : RVec P.n}
    {P_hi dual_fit_lo D_lo gap_hi : Rat} {shardC : Fin T → Rat}
    (hβ : P.BoxFeas β) (hsβ : P.NormBounds β sβ)
    (hPhi : P.unifiedObj β sβ ≤ P_hi)
    (hDualFit : dual_fit_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hShards : ∀ t : Fin T, ShardConjBound P θ (sp.start t) (sp.stop t) (shardC t))
    (hDlo : D_lo ≤ dual_fit_lo - finSum shardC)
    (hGap : P_hi - D_lo ≤ gap_hi) :
    BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi := by
  -- Assemble the global per-block conjugate bound `C_all` from the `T` independent shards.
  let C_shard : Fin T → Fin P.effNg → Rat := fun t => Classical.choose (hShards t)
  have hShard_spec : ∀ t : Fin T,
      (∀ g : Fin P.effNg, sp.start t ≤ g.val → g.val < sp.stop t →
        P.BlockConjBound g (P.xtVec θ) (C_shard t g)) ∧
      rangeSum (sp.start t) (sp.stop t) (C_shard t) ≤ shardC t :=
    fun t => Classical.choose_spec (hShards t)
  let C_all : Fin P.effNg → Rat := fun g => C_shard (sp.locate g) g
  have hC_all : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C_all g) := fun g => by
    have ⟨hlo, hhi⟩ := sp.locate_mem g
    exact (hShard_spec (sp.locate g)).1 g hlo hhi
  have hSum_le : finSum C_all ≤ finSum shardC := by
    rw [← sp.sum_eq C_all]
    refine finSum_le fun t => ?_
    have heq : rangeSum (sp.start t) (sp.stop t) C_all =
        rangeSum (sp.start t) (sp.stop t) (C_shard t) := by
      refine rangeSum_congr fun g hlo hhi => ?_
      dsimp only [C_all]
      rw [← sp.locate_unique g t hlo hhi]
    rw [heq]
    exact (hShard_spec t).2
  have hDlo_exact : D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C_all := by grind
  refine ⟨hβ, hsβ, hPhi, hGap, ?_, ?_⟩
  · intro β' s' hβ' hs'
    have hwd := P.weak_duality hβ' hs' hC_all
    have hsph := P.dual_gap_sphere hβ' hs' hC_all
    exact ⟨by grind, by grind⟩
  · intro βstar sStar hstar hsStar hmin
    have hsph := P.dual_gap_sphere hstar hsStar hC_all
    grind

/-- Tolerance-checked corollary of `unified_weak_duality_of_shards`. -/
public theorem unified_weak_duality_of_shards_tol (P : UnifiedProb) {T : Nat}
    (sp : ShardPartition P.effNg T)
    {β : RVec P.p} {sβ : Fin P.effNg → Rat} {θ : RVec P.n}
    {P_hi dual_fit_lo D_lo gap_hi tol : Rat} {shardC : Fin T → Rat}
    (hβ : P.BoxFeas β) (hsβ : P.NormBounds β sβ)
    (hPhi : P.unifiedObj β sβ ≤ P_hi)
    (hDualFit : dual_fit_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hShards : ∀ t : Fin T, ShardConjBound P θ (sp.start t) (sp.stop t) (shardC t))
    (hDlo : D_lo ≤ dual_fit_lo - finSum shardC)
    (hGap : P_hi - D_lo ≤ gap_hi) (hTol : gap_hi ≤ tol) :
    BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi ∧
    (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
      P.unifiedObj β sβ - P.unifiedObj β' s' ≤ tol) := by
  have hcert := unified_weak_duality_of_shards P sp hβ hsβ hPhi hDualFit hShards hDlo hGap
  refine ⟨hcert, fun β' s' hβ' hs' => ?_⟩
  have h1 := (hcert.2.2.2.2.1 β' s' hβ' hs').1
  grind

/-- Tier-1 `BwenProblem` optimality gap & universal dual-sphere specialization of
`BwenProbOptCertified`. -/
public theorem BwenProbOptCertified.to_tier1_gap_and_sphere {P : UnifiedProb}
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    {β : RVec P.p} {sβ : Fin P.effNg → Rat} {θ : RVec P.n} {P_hi D_lo gap_hi : Rat}
    (hcert : BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ gap_hi) ∧
    (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
      normSq (vecSub (B.res βstar) θ) ≤ 2 * gap_hi) := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  have hbox_iff : ∀ γ, B.BoxFeas γ ↔ P.BoxFeas γ :=
    P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv
  have hmk_s : ∀ γ : RVec P.p, ∃ s : Fin P.effNg → Rat, P.NormBounds γ s := fun γ => by
    refine ⟨fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ j)) + 1, fun g => ?_⟩
    have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j => ratSq (γ j)) (fun j _ _ => ratSq_nonneg (γ j))
    refine ⟨by grind, ?_⟩
    let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ j))
    have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
    change a ≤ ratSq (a + 1)
    unfold ratSq; grind
  have hobjβ := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ
  constructor
  · intro β' hβ'
    obtain ⟨s', hs'⟩ := hmk_s β'
    have hobj' := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β' s'
    have hgap := (hcert.2.2.2.2.1 β' s' ((hbox_iff β').mp hβ') hs').1
    rw [hobjβ, hobj']; exact hgap
  · intro βstar hstar hmin
    obtain ⟨sStar, hsStar⟩ := hmk_s βstar
    have hobjStar := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen βstar sStar
    have hmin_β := hmin β ((hbox_iff β).mpr hcert.1)
    rw [hobjβ, hobjStar] at hmin_β
    change normSq (vecSub (P.res βstar) θ) ≤ 2 * gap_hi
    exact hcert.2.2.2.2.2 βstar sStar ((hbox_iff βstar).mp hstar) hsStar hmin_β

/-! ## 4. Batched `K`-Point Regularization Path Sharing `X` (`<= std3`) -/

/-- A `K`-point regularization path sharing a single `(n, p)` design matrix `X`
(e.g., a λ-path `λ₁ > λ₂ > ⋯ > λ_K` verified in one streaming pass over `X`). -/
public structure SharedXPath (K : Nat) where
  n : Nat
  p : Nat
  X : Fin n → Fin p → Rat
  probs : Fin K → UnifiedProb
  hn : ∀ k : Fin K, (probs k).n = n
  hp : ∀ k : Fin K, (probs k).p = p
  hX : ∀ (k : Fin K) (i : Fin (probs k).n) (j : Fin (probs k).p),
    (probs k).X i j = X ⟨i.val, hn k ▸ i.isLt⟩ ⟨j.val, hp k ▸ j.isLt⟩

private theorem finSum_cast_eq {a b : Nat} (h : a = b) (f : Fin b → Rat) :
    finSum (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = finSum f := by
  subst h; rfl

/-- **Shared-`X` Column Dot-Product Invariance:**
For any path point `k` and dual vector `θ : RVec path.n`, `(path.probs k).xtVec` agrees with
the shared matrix-transpose product `∑_i X_{i,j} θ_i`, so one streaming pass over `X` computes
`Xᵀ θ_k` for all `K` path points simultaneously without re-reading `X`! -/
public theorem SharedXPath.xtVec_eq_shared {K : Nat} (path : SharedXPath K) (k : Fin K)
    (θ : RVec path.n) (j : Fin (path.probs k).p) :
    (path.probs k).xtVec (fun i => θ ⟨i.val, path.hn k ▸ i.isLt⟩) j =
      dot (fun i : Fin path.n => path.X i ⟨j.val, path.hp k ▸ j.isLt⟩) θ := by
  unfold UnifiedProb.xtVec UnifiedProb.col dot
  have hnk : (path.probs k).n = path.n := path.hn k
  have h1 : finSum (fun i : Fin (path.probs k).n =>
        (path.probs k).X i j * θ ⟨i.val, hnk ▸ i.isLt⟩) =
      finSum (fun i : Fin (path.probs k).n =>
        path.X ⟨i.val, hnk ▸ i.isLt⟩ ⟨j.val, path.hp k ▸ j.isLt⟩ *
          θ ⟨i.val, hnk ▸ i.isLt⟩) :=
    finSum_congr fun i => by rw [path.hX k i j]
  rw [h1]
  exact finSum_cast_eq hnk (fun i => path.X i ⟨j.val, path.hp k ▸ j.isLt⟩ * θ i)

/-- **Master Batched Multi-Core Sharded Duality for a `K`-Point Regularization Path (`<= std3`):**
Certifies all `K` path points sharing `X` simultaneously, each with its own `T k`-shard
partition (or a common `T`-shard partition), producing `BwenProbOptCertified` and `gap_hi k ≤ tol k`
for every `k : Fin K`! -/
public theorem unified_batch_duality_of_shards {K : Nat} (path : SharedXPath K)
    (T : Fin K → Nat)
    (sp : ∀ k : Fin K, ShardPartition (path.probs k).effNg (T k))
    (β : ∀ k : Fin K, RVec (path.probs k).p)
    (sβ : ∀ k : Fin K, Fin (path.probs k).effNg → Rat)
    (θ : ∀ k : Fin K, RVec (path.probs k).n)
    (P_hi dual_fit_lo D_lo gap_hi tol : Fin K → Rat)
    (shardC : ∀ k : Fin K, Fin (T k) → Rat)
    (hβ : ∀ k : Fin K, (path.probs k).BoxFeas (β k))
    (hsβ : ∀ k : Fin K, (path.probs k).NormBounds (β k) (sβ k))
    (hPhi : ∀ k : Fin K, (path.probs k).unifiedObj (β k) (sβ k) ≤ P_hi k)
    (hDualFit : ∀ k : Fin K,
      dual_fit_lo k ≤ dot (path.probs k).y (θ k) - (1 / 2) * normSq (θ k))
    (hShards : ∀ (k : Fin K) (t : Fin (T k)),
      ShardConjBound (path.probs k) (θ k) ((sp k).start t) ((sp k).stop t) (shardC k t))
    (hDlo : ∀ k : Fin K, D_lo k ≤ dual_fit_lo k - finSum (shardC k))
    (hGap : ∀ k : Fin K, P_hi k - D_lo k ≤ gap_hi k)
    (hTol : ∀ k : Fin K, gap_hi k ≤ tol k) :
    ∀ k : Fin K,
      BwenProbOptCertified (path.probs k) (β k) (sβ k) (θ k) (P_hi k) (D_lo k) (gap_hi k) ∧
      gap_hi k ≤ tol k := fun k =>
  ⟨unified_weak_duality_of_shards (path.probs k) (sp k) (hβ k) (hsβ k) (hPhi k)
    (hDualFit k) (hShards k) (hDlo k) (hGap k), hTol k⟩

/-! ## 5. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 ShardPartition.sum_eq
#assert_std3 ShardPartition.sPtr_mono_le
#assert_std3 ShardPartition.locate_mem
#assert_std3 ShardPartition.locate_unique
#assert_std3 ShardConjBound.of_blockBounds
#assert_std3 unified_weak_duality_of_shards
#assert_std3 unified_weak_duality_of_shards_tol
#assert_std3 BwenProbOptCertified.to_tier1_gap_and_sphere
#assert_std3 SharedXPath.xtVec_eq_shared
#assert_std3 unified_batch_duality_of_shards

end LeanQbe.T.Examples.NumOpt.Spec
