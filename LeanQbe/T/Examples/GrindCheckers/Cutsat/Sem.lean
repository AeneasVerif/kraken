/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Wire

/-!
# Abstract LIA Semantics & Soundness of All 6 `LIA1` Step Rules (`GrindCheckers.Cutsat.Sem`)

Pure `Int` semantics (`<= std3`, zero QBE/C0 imports) for the dense `Fact` table and iterative
depth-first branch-and-bound / Cooper split stack (`BStack`):
- `Fact`, `dotEval`, `Fact.eval`, `Fact.holds`
- `BranchFrame`, `BStackWf`, `StackInv`
- Soundness of all 6 tape operations:
  1. `farkas_sound` (`OP_FARKAS` batched `≤`/`=` linear combination)
  2. `ceilDiv_sound` (`OP_CEIL_DIV` Chvátal-Gomory ceiling division / `le_coeff` / `eq_div` /
     `dvd_div`)
  3. `dvdComb_sound` (`OP_DVD_COMB` batched divisibility combination + optional `emod` reduction)
  4. `dvdTight_sound` (`OP_DVD_TIGHT` `dvd_le_tight_mod` constant tightening)
  5. `branch_sound` (`OP_BRANCH` `p ≤ 0 ∨ -p + 1 ≤ 0` stack push)
  6. `unsat_fact_false`, `unsat_root_false`, `unsat_pop_sound` (`OP_UNSAT` branch close / pop)
- `accumTerms_eval`, `hypToFact_holds`: bridge from sparse `LiaHyp` (`Wire.lean`) to dense `Fact`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Int.Internal.Linear (Context)

/-! ## 1. Dense Linear Facts & Dot Product -/

/-- A dense linear constraint over `nVars` integer variables (`coeffs.length = nVars`).
`kind = 0`: `eval ≤ 0`; `kind = 1`: `eval = 0`; `kind = 2`: `0 < div ∧ div ∣ eval`. -/
public structure Fact where
  kind : Nat
  div : Int
  const : Int
  coeffs : List Int
  deriving Repr, DecidableEq

/-- Inner product `∑_{i < cs.length} cs[i] * ctx.get (base + i)`. -/
@[expose] public def dotEvalAux (ctx : Context) : Nat → List Int → Int
  | _, [] => 0
  | base, a :: rest => a * ctx.get base + dotEvalAux ctx (base + 1) rest

/-- Inner product `∑_{v < cs.length} cs[v] * ctx.get v`. -/
@[expose] public def dotEval (ctx : Context) (cs : List Int) : Int :=
  dotEvalAux ctx 0 cs

/-- Full linear form `const + ∑_v coeffs[v] * ctx.get v`. -/
@[expose] public def Fact.eval (ctx : Context) (f : Fact) : Int :=
  f.const + dotEval ctx f.coeffs

/-- Semantic truth of a `Fact` under `ctx`. -/
@[expose] public def Fact.holds (ctx : Context) (f : Fact) : Prop :=
  if f.kind = 0 then f.eval ctx ≤ 0
  else if f.kind = 1 then f.eval ctx = 0
  else if f.kind = 2 then 0 < f.div ∧ f.div ∣ f.eval ctx
  else False

/-! ## 2. Algebraic Properties of `dotEval` -/

public theorem dotEvalAux_replicate_zero (ctx : Context) :
    ∀ (base n : Nat), dotEvalAux ctx base (List.replicate n (0 : Int)) = 0
  | _, 0 => rfl
  | base, n + 1 => by
    simp only [List.replicate_succ, dotEvalAux, Int.zero_mul, Int.zero_add]
    exact dotEvalAux_replicate_zero ctx (base + 1) n

public theorem dotEval_replicate_zero (ctx : Context) (n : Nat) :
    dotEval ctx (List.replicate n (0 : Int)) = 0 :=
  dotEvalAux_replicate_zero ctx 0 n

public theorem dotEvalAux_set (ctx : Context) :
    ∀ (base : Nat) (cs : List Int) (i : Nat) (x : Int),
      i < cs.length →
      dotEvalAux ctx base (cs.set i x) =
        dotEvalAux ctx base cs + (x - cs.getD i 0) * ctx.get (base + i)
  | _, [], _, _, hi => by simp at hi
  | base, a :: rest, 0, x, _ => by
    simp only [List.set_cons_zero, dotEvalAux, List.getD_cons_zero, Nat.add_zero]
    rw [Int.sub_mul]
    omega
  | base, a :: rest, i + 1, x, hi => by
    simp only [List.set_cons_succ, dotEvalAux, List.getD_cons_succ]
    have hi' : i < rest.length := by simp at hi; omega
    rw [dotEvalAux_set ctx (base + 1) rest i x hi']
    have hidx : base + 1 + i = base + (i + 1) := by omega
    rw [hidx]
    omega

public theorem dotEval_set_add (ctx : Context) (cs : List Int) (v : Nat) (δ : Int)
    (hv : v < cs.length) :
    dotEval ctx (cs.set v (cs.getD v 0 + δ)) = dotEval ctx cs + δ * ctx.get v := by
  unfold dotEval
  rw [dotEvalAux_set ctx 0 cs v (cs.getD v 0 + δ) hv]
  simp only [Nat.zero_add, show cs.getD v 0 + δ - cs.getD v 0 = δ by omega]

public theorem dotEvalAux_zero_of_forall (ctx : Context) :
    ∀ (base : Nat) (cs : List Int),
      (∀ i (hi : i < cs.length), cs[i]'hi = 0) →
      dotEvalAux ctx base cs = 0
  | _, [], _ => rfl
  | base, a :: rest, hall => by
    have h0 : a = 0 := hall 0 (by simp)
    have hrest : ∀ i (hi : i < rest.length), rest[i]'hi = 0 := fun i hi =>
      hall (i + 1) (by simp; omega)
    simp only [dotEvalAux, h0, Int.zero_mul, Int.zero_add]
    exact dotEvalAux_zero_of_forall ctx (base + 1) rest hrest

public theorem dotEval_zero_of_forall (ctx : Context) (cs : List Int)
    (hall : ∀ i (hi : i < cs.length), cs[i]'hi = 0) :
    dotEval ctx cs = 0 :=
  dotEvalAux_zero_of_forall ctx 0 cs hall

public theorem dotEvalAux_ext (ctx : Context) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), cs₁[i]'hi = cs₂[i]'(by omega)) →
      dotEvalAux ctx base cs₁ = dotEvalAux ctx base cs₂
  | _, [], [], _, _ => rfl
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | base, a :: r₁, b :: r₂, hlen, heq => by
    have hab : a = b := heq 0 (by simp)
    have hlen' : r₁.length = r₂.length := by simp at hlen; omega
    have hrest : ∀ i (hi : i < r₁.length), r₁[i]'hi = r₂[i]'(by omega) := fun i hi =>
      heq (i + 1) (by simp; omega)
    simp only [dotEvalAux, hab]
    rw [dotEvalAux_ext ctx (base + 1) r₁ r₂ hlen' hrest]

public theorem dotEval_ext (ctx : Context) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (heq : ∀ i (hi : i < cs₁.length), cs₁[i]'hi = cs₂[i]'(by omega)) :
    dotEval ctx cs₁ = dotEval ctx cs₂ :=
  dotEvalAux_ext ctx 0 cs₁ cs₂ hlen heq

public theorem dotEvalAux_neg (ctx : Context) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), cs₂[i]'(by omega) = -cs₁[i]'hi) →
      dotEvalAux ctx base cs₂ = -dotEvalAux ctx base cs₁
  | _, [], [], _, _ => by simp [dotEvalAux]
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | base, a :: r₁, b :: r₂, hlen, hneg => by
    have hab : b = -a := hneg 0 (by simp)
    have hlen' : r₁.length = r₂.length := by simp at hlen; omega
    have hrest : ∀ i (hi : i < r₁.length), r₂[i]'(by omega) = -r₁[i]'hi := fun i hi =>
      hneg (i + 1) (by simp; omega)
    simp only [dotEvalAux, hab, Int.neg_mul]
    rw [dotEvalAux_neg ctx (base + 1) r₁ r₂ hlen' hrest]
    omega

public theorem dotEval_neg (ctx : Context) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (hneg : ∀ i (hi : i < cs₁.length), cs₂[i]'(by omega) = -cs₁[i]'hi) :
    dotEval ctx cs₂ = -dotEval ctx cs₁ :=
  dotEvalAux_neg ctx 0 cs₁ cs₂ hlen hneg

public theorem dotEvalAux_scale (ctx : Context) (d : Int) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), cs₁[i]'hi = d * cs₂[i]'(by omega)) →
      dotEvalAux ctx base cs₁ = d * dotEvalAux ctx base cs₂
  | _, [], [], _, _ => by simp [dotEvalAux]
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | base, a :: r₁, b :: r₂, hlen, hsc => by
    have hab : a = d * b := hsc 0 (by simp)
    have hlen' : r₁.length = r₂.length := by simp at hlen; omega
    have hrest : ∀ i (hi : i < r₁.length), r₁[i]'hi = d * r₂[i]'(by omega) := fun i hi =>
      hsc (i + 1) (by simp; omega)
    simp only [dotEvalAux, hab, Int.mul_add, Int.mul_assoc]
    rw [dotEvalAux_scale ctx d (base + 1) r₁ r₂ hlen' hrest]

public theorem dotEval_scale (ctx : Context) (d : Int) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (hsc : ∀ i (hi : i < cs₁.length), cs₁[i]'hi = d * cs₂[i]'(by omega)) :
    dotEval ctx cs₁ = d * dotEval ctx cs₂ :=
  dotEvalAux_scale ctx d 0 cs₁ cs₂ hlen hsc

public theorem dotEvalAux_add_mul (ctx : Context) (w : Int) :
    ∀ (base : Nat) (acc a out : List Int) (h1 : acc.length = a.length) (h2 : out.length = a.length),
      (∀ i (hi : i < a.length), out[i]'(by omega) = acc[i]'(by omega) + w * a[i]'hi) →
      dotEvalAux ctx base out = dotEvalAux ctx base acc + w * dotEvalAux ctx base a
  | _, [], [], [], _, _, _ => by simp [dotEvalAux]
  | _, _ :: _, [], _, h1, _, _ => by simp at h1
  | _, [], _ :: _, _, h1, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | base, x :: ra, y :: ry, z :: rz, h1, h2, hadd => by
    have h0 : z = x + w * y := hadd 0 (by simp)
    have h1' : ra.length = ry.length := by simp at h1; omega
    have h2' : rz.length = ry.length := by simp at h2; omega
    have hrest : ∀ i (hi : i < ry.length),
        rz[i]'(by omega) = ra[i]'(by omega) + w * ry[i]'hi := fun i hi =>
      hadd (i + 1) (by simp; omega)
    simp only [dotEvalAux, h0, Int.add_mul, Int.mul_add, Int.mul_assoc]
    rw [dotEvalAux_add_mul ctx w (base + 1) ra ry rz h1' h2' hrest]
    omega

public theorem dotEval_add_mul (ctx : Context) (w : Int) (acc a out : List Int)
    (h1 : acc.length = a.length) (h2 : out.length = a.length)
    (hadd : ∀ i (hi : i < a.length), out[i]'(by omega) = acc[i]'(by omega) + w * a[i]'hi) :
    dotEval ctx out = dotEval ctx acc + w * dotEval ctx a :=
  dotEvalAux_add_mul ctx w 0 acc a out h1 h2 hadd

/-- Linear combination over a list of `(weight, Fact)` pairs. -/
@[expose] public def linCombCoeff (pairs : List (Int × Fact)) (v : Nat) : Int :=
  pairs.foldl (fun acc p => acc + p.1 * p.2.coeffs.getD v 0) 0

/-- Constant linear combination over `(weight, Fact)` pairs. -/
@[expose] public def linCombConst (pairs : List (Int × Fact)) : Int :=
  pairs.foldl (fun acc p => acc + p.1 * p.2.const) 0

/-- Weighted sum of evaluated facts. -/
@[expose] public def linCombEval (ctx : Context) (pairs : List (Int × Fact)) : Int :=
  pairs.foldl (fun acc p => acc + p.1 * p.2.eval ctx) 0

private theorem foldl_add_shift {α : Type} (f : α → Int) :
    ∀ (xs : List α) (init : Int),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: rest, init => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift f rest (init + f x), foldl_add_shift f rest (f x)]
    omega

/-- Any coefficient vector agreeing with `linCombCoeff pairs` evaluates to `linCombEval`. -/
public theorem dotEval_linComb (ctx : Context) (nVars : Nat) :
    ∀ (pairs : List (Int × Fact)),
      (∀ p ∈ pairs, p.2.coeffs.length = nVars) →
      ∀ (cs : List Int) (hlen : cs.length = nVars),
      (∀ v (hv : v < nVars), cs[v]'(by omega) = linCombCoeff pairs v) →
      linCombConst pairs + dotEval ctx cs = linCombEval ctx pairs
  | [], _, cs, hlen, hcs => by
    have hz : ∀ v (hv : v < cs.length), cs[v]'hv = 0 := fun v hv => by
      have := hcs v (by omega)
      simpa [linCombCoeff] using this
    simp [linCombConst, linCombEval, dotEval_zero_of_forall ctx cs hz]
  | (w, f) :: rest, hlenP, cs, hlen, hcs => by
    have hfLen : f.coeffs.length = nVars := hlenP (w, f) List.mem_cons_self
    have hrestLen : ∀ p ∈ rest, p.2.coeffs.length = nVars :=
      fun p hp => hlenP p (List.mem_cons_of_mem _ hp)
    let csRest := List.ofFn (fun i : Fin nVars => linCombCoeff rest i.1)
    have hcsRestLen : csRest.length = nVars := by simp [csRest]
    have hih := dotEval_linComb ctx nVars rest hrestLen csRest hcsRestLen (fun v hv => by
      simp [csRest])
    have hadd : dotEval ctx cs = dotEval ctx csRest + w * dotEval ctx f.coeffs := by
      refine dotEval_add_mul ctx w csRest f.coeffs cs (by omega) (by omega) (fun v hv => ?_)
      have hvN : v < nVars := by omega
      have h1 := hcs v hvN
      have h2 : csRest[v]'(by omega) = linCombCoeff rest v := by simp [csRest]
      have h3 : f.coeffs.getD v 0 = f.coeffs[v]'hv := by simp [List.getD_eq_getElem?_getD, hv]
      rw [h1, h2, ← h3]
      unfold linCombCoeff
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift (fun p : Int × Fact => p.1 * p.2.coeffs.getD v 0) rest (w *
        f.coeffs.getD v 0)]
      omega
    have hcEq : linCombConst ((w, f) :: rest) = w * f.const + linCombConst rest := by
      unfold linCombConst
      simp only [List.foldl_cons, Int.zero_add]
      exact foldl_add_shift (fun p : Int × Fact => p.1 * p.2.const) rest (w * f.const)
    have heEq : linCombEval ctx ((w, f) :: rest) = w * f.eval ctx + linCombEval ctx rest := by
      unfold linCombEval
      simp only [List.foldl_cons, Int.zero_add]
      exact foldl_add_shift (fun p : Int × Fact => p.1 * p.2.eval ctx) rest (w * f.eval ctx)
    rw [hcEq, hadd, heEq, ← hih, Fact.eval, Int.mul_add]
    omega

public theorem dotEvalAux_dvd_sub (ctx : Context) (g : Int) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), g ∣ (cs₁[i]'hi - cs₂[i]'(by omega))) →
      g ∣ (dotEvalAux ctx base cs₁ - dotEvalAux ctx base cs₂)
  | _, [], [], _, _ => by simp [dotEvalAux]
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | base, a :: r₁, b :: r₂, hlen, hdvd => by
    have h0 : g ∣ (a - b) := hdvd 0 (by simp)
    have hlen' : r₁.length = r₂.length := by simp at hlen; omega
    have hrest : g ∣ (dotEvalAux ctx (base + 1) r₁ - dotEvalAux ctx (base + 1) r₂) :=
      dotEvalAux_dvd_sub ctx g (base + 1) r₁ r₂ hlen' (fun i hi => hdvd (i + 1) (by simp; omega))
    have hterm : g ∣ ((a - b) * ctx.get base) := Int.dvd_mul_of_dvd_left h0
    have hsum := Int.dvd_add hterm hrest
    have heq : (a - b) * ctx.get base +
        (dotEvalAux ctx (base + 1) r₁ - dotEvalAux ctx (base + 1) r₂) =
        dotEvalAux ctx base (a :: r₁) - dotEvalAux ctx base (b :: r₂) := by
      simp only [dotEvalAux, Int.sub_mul]
      omega
    rwa [heq] at hsum

public theorem dotEval_dvd_sub (ctx : Context) (g : Int) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (hdvd : ∀ i (hi : i < cs₁.length), g ∣ (cs₁[i]'hi - cs₂[i]'(by omega))) :
    g ∣ (dotEval ctx cs₁ - dotEval ctx cs₂) :=
  dotEvalAux_dvd_sub ctx g 0 cs₁ cs₂ hlen hdvd

/-! ## 3. Soundness of All 6 `LIA1` Derivation Rules -/

/-- Rule 1 (`OP_FARKAS`): Batched weighted linear combination of `≤` / `=` facts. -/
public theorem farkas_sound (ctx : Context) (nVars : Nat)
    (pairs : List (Int × Fact)) (out : Fact)
    (houtKind : out.kind = 0 ∨ out.kind = 1)
    (hLenP : ∀ p ∈ pairs, p.2.coeffs.length = nVars)
    (hOutLen : out.coeffs.length = nVars)
    (hHolds : ∀ p ∈ pairs, p.2.holds ctx)
    (hWeights : ∀ p ∈ pairs,
      (out.kind = 0 ∧ ((p.2.kind = 0 ∧ 0 ≤ p.1) ∨ p.2.kind = 1)) ∨
      (out.kind = 1 ∧ p.2.kind = 1))
    (hConst : out.const = linCombConst pairs)
    (hCoeffs : ∀ v (hv : v < nVars), out.coeffs[v]'(by omega) = linCombCoeff pairs v) :
    out.holds ctx := by
  have heval : out.eval ctx = linCombEval ctx pairs := by
    unfold Fact.eval
    rw [hConst]
    exact dotEval_linComb ctx nVars pairs hLenP out.coeffs hOutLen hCoeffs
  have hcomb : ∀ (ps : List (Int × Fact)),
      (∀ p ∈ ps, p.2.holds ctx) →
      (∀ p ∈ ps,
        (out.kind = 0 ∧ ((p.2.kind = 0 ∧ 0 ≤ p.1) ∨ p.2.kind = 1)) ∨
        (out.kind = 1 ∧ p.2.kind = 1)) →
      (out.kind = 0 → linCombEval ctx ps ≤ 0) ∧
      (out.kind = 1 → linCombEval ctx ps = 0) := by
    intro ps
    induction ps with
    | nil =>
      intro _ _
      simp [linCombEval]
    | cons p rest ih =>
      intro hH hW
      have hpH := hH p List.mem_cons_self
      have hpW := hW p List.mem_cons_self
      have hrest := ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))
        (fun q hq => hW q (List.mem_cons_of_mem _ hq))
      have hstep : linCombEval ctx (p :: rest) = p.1 * p.2.eval ctx + linCombEval ctx rest := by
        unfold linCombEval
        simp only [List.foldl_cons, Int.zero_add]
        exact foldl_add_shift (fun q : Int × Fact => q.1 * q.2.eval ctx) rest (p.1 * p.2.eval ctx)
      rw [hstep]
      constructor
      · intro hk0
        have hr := hrest.1 hk0
        rcases hpW with ⟨_, ⟨hkL, hw0⟩ | hkE⟩ | ⟨hk1, _⟩
        · have hle : p.2.eval ctx ≤ 0 := by simpa [Fact.holds, hkL] using hpH
          have hmul : p.1 * p.2.eval ctx ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hw0 hle
          omega
        · have heq : p.2.eval ctx = 0 := by simpa [Fact.holds, hkE] using hpH
          rw [heq, Int.mul_zero]; omega
        · omega
      · intro hk1
        have hr := hrest.2 hk1
        rcases hpW with ⟨hk0, _⟩ | ⟨_, hkE⟩
        · omega
        · have heq : p.2.eval ctx = 0 := by simpa [Fact.holds, hkE] using hpH
          rw [heq, Int.mul_zero, hr]; rfl
  have ⟨hle, heq⟩ := hcomb pairs hHolds hWeights
  rcases houtKind with hk0 | hk1
  · simp only [Fact.holds, hk0, ↓reduceIte, heval]
    exact hle hk0
  · simp only [Fact.holds, hk1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, heval]
    exact heq hk1

/-- Ceiling division for `d > 0`: `ceilDiv c d = -((-c) / d)` using Euclidean division. -/
@[expose] public def ceilDivInt (c d : Int) : Int :=
  -((-c).ediv d)

public theorem ceilDivInt_spec {S c d : Int} (hd : 0 < d) (h : d * S + c ≤ 0) :
    S + ceilDivInt c d ≤ 0 := by
  unfold ceilDivInt
  have hle : d * S ≤ -c := by omega
  have hdiv : S ≤ (-c).ediv d := by
    have hq := Int.ediv_le_ediv hd hle
    rwa [Int.mul_ediv_cancel_left S (Int.ne_of_gt hd)] at hq
  omega

/-- Unsigned magnitude characterization of `ceilDivInt` matching C0's `u64` division:
- for `c ≥ 0` with `c = q * d + r`, `0 ≤ r < d`: `ceilDivInt c d = if r = 0 then q else q + 1`;
- for `c < 0` with `-c = q * d + r`, `0 ≤ r < d`: `ceilDivInt c d = -q`. -/
public theorem ceilDivInt_of_nonneg {c d q r : Int} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d)
    (heq : c = q * d + r) :
    ceilDivInt c d = if r = 0 then q else q + 1 := by
  unfold ceilDivInt
  split
  · rename_i hr
    subst hr
    have hneg : -c = (-q) * d := by rw [heq, Int.add_zero, Int.neg_mul]
    change -((-c) / d) = q
    rw [hneg, Int.mul_ediv_cancel _ (Int.ne_of_gt hd)]
    omega
  · rename_i hr
    have hneg : -c = (-(q + 1)) * d + (d - r) := by
      rw [heq, Int.neg_mul, Int.add_mul, Int.one_mul]; omega
    have hdiv : (-c) / d = -(q + 1) := by
      rw [hneg, Int.add_ediv_of_dvd_left (Int.dvd_mul_left _ _),
        Int.mul_ediv_cancel _ (Int.ne_of_gt hd),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.add_zero]
    change -((-c) / d) = q + 1
    rw [hdiv]; omega

public theorem ceilDivInt_of_neg {c d q r : Int} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d)
    (heq : -c = q * d + r) :
    ceilDivInt c d = -q := by
  unfold ceilDivInt
  have hdiv : (-c) / d = q := by
    rw [heq, Int.add_ediv_of_dvd_left (Int.dvd_mul_left _ _),
      Int.mul_ediv_cancel _ (Int.ne_of_gt hd),
      Int.ediv_eq_zero_of_lt hr0 hrd, Int.add_zero]
  change -((-c) / d) = -q
  rw [hdiv]

/-- Rule 2 (`OP_CEIL_DIV`): Chvátal-Gomory ceiling division (`LE`), exact division (`EQ`), and
common-factor cancellation (`DVD`). -/
public theorem ceilDiv_sound (ctx : Context) (src out : Fact) (d : Int)
    (hd : 0 < d)
    (hsrc : src.holds ctx)
    (hkind : out.kind = src.kind)
    (hlen : src.coeffs.length = out.coeffs.length)
    (hcoeffs : ∀ v (hv : v < src.coeffs.length), src.coeffs[v]'hv = d * out.coeffs[v]'(by omega))
    (hbody :
      (src.kind = 0 ∧ out.const = ceilDivInt src.const d) ∨
      (src.kind = 1 ∧ src.const = d * out.const) ∨
      (src.kind = 2 ∧ src.const = d * out.const ∧ src.div = d * out.div ∧ 0 < out.div)) :
    out.holds ctx := by
  have hdot : dotEval ctx src.coeffs = d * dotEval ctx out.coeffs :=
    dotEval_scale ctx d src.coeffs out.coeffs hlen hcoeffs
  rcases hbody with ⟨hk0, hc⟩ | ⟨hk1, hc⟩ | ⟨hk2, hc, hdiv, hod⟩
  · have hle : src.eval ctx ≤ 0 := by simpa [Fact.holds, hk0] using hsrc
    simp only [Fact.holds, hkind, hk0, ↓reduceIte, Fact.eval, hc]
    rw [Fact.eval, hdot] at hle
    have hle' : d * dotEval ctx out.coeffs + src.const ≤ 0 := by omega
    have := ceilDivInt_spec hd hle'
    omega
  · have heq : src.eval ctx = 0 := by simpa [Fact.holds, hk1] using hsrc
    simp only [Fact.holds, hkind, hk1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Fact.eval]
    rw [Fact.eval, hdot, hc, ← Int.mul_add] at heq
    rcases Int.mul_eq_zero.mp heq with hd0 | hz
    · omega
    · exact hz
  · have ⟨_, hsd⟩ : 0 < src.div ∧ src.div ∣ src.eval ctx := by
      simpa [Fact.holds, hk2] using hsrc
    simp only [Fact.holds, hkind, hk2, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    refine ⟨hod, ?_⟩
    rw [Fact.eval, hdot, hc, hdiv, ← Int.mul_add] at hsd
    exact Int.dvd_of_mul_dvd hsd hd

/-- Rule 3 (`OP_DVD_COMB`): Batched divisibility combination (`dvd_solve_combine` +
`dvd_solve_elim` + `dvd_from_eq` + optional `emod d_new` coefficient reduction). -/
public theorem dvdComb_sound (ctx : Context) (nVars : Nat)
    (pairs : List (Int × Fact)) (out : Fact)
    (houtKind : out.kind = 2)
    (hdPos : 0 < out.div)
    (hLenP : ∀ p ∈ pairs, p.2.coeffs.length = nVars)
    (hOutLen : out.coeffs.length = nVars)
    (hHolds : ∀ p ∈ pairs, p.2.holds ctx)
    (hDvdW : ∀ p ∈ pairs,
      p.2.kind = 1 ∨ (p.2.kind = 2 ∧ out.div ∣ p.1 * p.2.div))
    (hConst : out.div ∣ (out.const - linCombConst pairs))
    (hCoeffs : ∀ v (hv : v < nVars),
      out.div ∣ (out.coeffs[v]'(by omega) - linCombCoeff pairs v)) :
    out.holds ctx := by
  have hsumDvd : ∀ (ps : List (Int × Fact)),
      (∀ p ∈ ps, p.2.holds ctx) →
      (∀ p ∈ ps, p.2.kind = 1 ∨ (p.2.kind = 2 ∧ out.div ∣ p.1 * p.2.div)) →
      out.div ∣ linCombEval ctx ps := by
    intro ps
    induction ps with
    | nil =>
      intro _ _
      simp [linCombEval]
    | cons p rest ih =>
      intro hH hD
      have hpH := hH p List.mem_cons_self
      have hpD := hD p List.mem_cons_self
      have hrest := ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))
        (fun q hq => hD q (List.mem_cons_of_mem _ hq))
      have hstep : linCombEval ctx (p :: rest) = p.1 * p.2.eval ctx + linCombEval ctx rest := by
        unfold linCombEval
        simp only [List.foldl_cons, Int.zero_add]
        exact foldl_add_shift (fun q : Int × Fact => q.1 * q.2.eval ctx) rest (p.1 * p.2.eval ctx)
      rw [hstep]
      apply Int.dvd_add _ hrest
      rcases hpD with hk1 | ⟨hk2, hdvd⟩
      · have heq : p.2.eval ctx = 0 := by simpa [Fact.holds, hk1] using hpH
        rw [heq, Int.mul_zero]; exact Int.dvd_zero _
      · have ⟨_, hd2⟩ : 0 < p.2.div ∧ p.2.div ∣ p.2.eval ctx := by
          simpa [Fact.holds, hk2] using hpH
        exact Int.dvd_trans hdvd (Int.mul_dvd_mul_left p.1 hd2)
  have hcombDvd : out.div ∣ linCombEval ctx pairs := hsumDvd pairs hHolds hDvdW
  let csLin := List.ofFn (fun i : Fin nVars => linCombCoeff pairs i.1)
  have hlinEval : linCombConst pairs + dotEval ctx csLin = linCombEval ctx pairs :=
    dotEval_linComb ctx nVars pairs hLenP csLin (by simp [csLin]) (fun v hv => by simp [csLin])
  have hdotDiff : out.div ∣ (dotEval ctx out.coeffs - dotEval ctx csLin) :=
    dotEval_dvd_sub ctx out.div out.coeffs csLin (by simp [csLin, hOutLen]) (fun v hv => by
      have hvN : v < nVars := by omega
      have hcs : csLin[v]'(by simp [csLin]; omega) = linCombCoeff pairs v := by simp [csLin]
      rw [hcs]
      exact hCoeffs v hvN)
  have hdiff : out.div ∣ (out.eval ctx - linCombEval ctx pairs) := by
    rw [Fact.eval, ← hlinEval]
    have heq : out.const + dotEval ctx out.coeffs - (linCombConst pairs + dotEval ctx csLin) =
        (out.const - linCombConst pairs) + (dotEval ctx out.coeffs - dotEval ctx csLin) := by
      omega
    rw [heq]
    exact Int.dvd_add hConst hdotDiff
  simp only [Fact.holds, houtKind, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  refine ⟨hdPos, ?_⟩
  have hadd := Int.dvd_add hdiff hcombDvd
  have heq : out.eval ctx - linCombEval ctx pairs + linCombEval ctx pairs = out.eval ctx := by
    omega
  rwa [heq] at hadd

/-- Rule 4 (`OP_DVD_TIGHT`): `dvd_le_tight_mod` constant tightening.
Given `d ∣ E(f₁)`, `E(f₂) ≤ 0`, `g > 0`, `g ∣ d`, `∀ v, g ∣ (a₂[v] - t * a₁[v])`,
and `r = (c₂ - t * c₁) emod g`, we obtain `E(f₂) + (if r = 0 then 0 else g - r) ≤ 0`. -/
public theorem dvdTight_sound (ctx : Context) (fDvd fLe out : Fact) (t g : Int)
    (hg : 0 < g)
    (hDvdKind : fDvd.kind = 2)
    (hLeKind : fLe.kind = 0)
    (hOutKind : out.kind = 0)
    (hDvdHolds : fDvd.holds ctx)
    (hLeHolds : fLe.holds ctx)
    (hgd : g ∣ fDvd.div)
    (hlen : fLe.coeffs.length = fDvd.coeffs.length)
    (hOutCoeffs : out.coeffs = fLe.coeffs)
    (hCoeffDvd : ∀ v (hv : v < fLe.coeffs.length),
      g ∣ (fLe.coeffs[v]'hv - t * fDvd.coeffs[v]'(by omega)))
    (hConst : out.const = fLe.const +
      let r := (fLe.const - t * fDvd.const).emod g
      if r = 0 then 0 else g - r) :
    out.holds ctx := by
  have ⟨_, hd1⟩ : 0 < fDvd.div ∧ fDvd.div ∣ fDvd.eval ctx := by
    simpa [Fact.holds, hDvdKind] using hDvdHolds
  have hle : fLe.eval ctx ≤ 0 := by simpa [Fact.holds, hLeKind] using hLeHolds
  have hg1 : g ∣ t * fDvd.eval ctx := Int.dvd_mul_of_dvd_right (Int.dvd_trans hgd hd1)
  let tCoeffs := fDvd.coeffs.map (fun a => t * a)
  have htDot : dotEval ctx tCoeffs = t * dotEval ctx fDvd.coeffs :=
    dotEval_scale ctx t tCoeffs fDvd.coeffs (by simp [tCoeffs]) (fun v hv => by
      simp [tCoeffs])
  have hdotDvd : g ∣ (dotEval ctx fLe.coeffs - t * dotEval ctx fDvd.coeffs) := by
    rw [← htDot]
    exact dotEval_dvd_sub ctx g fLe.coeffs tCoeffs (by simp [tCoeffs, hlen]) (fun v hv => by
      have hvD : v < fDvd.coeffs.length := by omega
      have hget : tCoeffs[v]'(by simp [tCoeffs]; omega) = t * fDvd.coeffs[v]'hvD := by
        simp [tCoeffs]
      rw [hget]
      exact hCoeffDvd v hv)
  let r := (fLe.const - t * fDvd.const).emod g
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hg)
  have hrg : r < g := Int.emod_lt_of_pos _ hg
  have hrc : g ∣ ((fLe.const - t * fDvd.const) - r) := by
    refine ⟨(fLe.const - t * fDvd.const) / g, ?_⟩
    have hdm : g * ((fLe.const - t * fDvd.const) / g) +
        (fLe.const - t * fDvd.const) % g = fLe.const - t * fDvd.const :=
      Int.mul_ediv_add_emod (fLe.const - t * fDvd.const) g
    have hrDef : r = (fLe.const - t * fDvd.const) % g := rfl
    rw [hrDef]
    omega
  have hgEvalR : g ∣ (fLe.eval ctx - r) := by
    have heq : fLe.eval ctx - r =
        ((fLe.const - t * fDvd.const) - r) +
        (dotEval ctx fLe.coeffs - t * dotEval ctx fDvd.coeffs) +
        t * fDvd.eval ctx := by
      simp only [Fact.eval, Int.mul_add]; omega
    rw [heq]
    exact Int.dvd_add (Int.dvd_add hrc hdotDvd) hg1
  simp only [Fact.holds, hOutKind, ↓reduceIte, Fact.eval, hOutCoeffs, hConst]
  change fLe.const + (if r = 0 then 0 else g - r) + dotEval ctx fLe.coeffs ≤ 0
  split
  · rw [Int.add_zero]
    exact hle
  · rename_i hrne
    rcases hgEvalR with ⟨K, hK⟩
    have hE : fLe.eval ctx = g * K + r := by omega
    have hKneg : g * K < 0 := by omega
    have hKle : K ≤ -1 := by
      by_cases hK0 : 0 ≤ K
      · have : 0 ≤ g * K := Int.mul_nonneg (Int.le_of_lt hg) hK0
        omega
      · omega
    have hgKle : g * K ≤ -g := by
      have := Int.mul_le_mul_of_nonneg_left hKle (Int.le_of_lt hg)
      omega
    rw [Fact.eval] at hE
    omega

/-! ## 4. Iterative Branch-and-Bound / Cooper Split Stack Semantics (`OP_BRANCH` & `OP_UNSAT`) -/

/-- A pending right-branch frame saved on `bstack`. -/
public structure BranchFrame where
  savedN : Nat
  rhs : Fact
  deriving Repr, DecidableEq

/-- Structural well-formedness of the branch stack: saved heights are strictly increasing and
strictly below the current `nFacts`. -/
@[expose] public def BStackWf (nFacts : Nat) (bstack : List BranchFrame) (sp : Nat) : Prop :=
  ∃ hsp : sp ≤ bstack.length,
    (∀ j (hj : j < sp), (bstack[j]'(Nat.lt_of_lt_of_le hj hsp)).savedN < nFacts) ∧
    (∀ j₁ j₂ (hj₁ : j₁ < j₂) (hj₂ : j₂ < sp),
      (bstack[j₁]'(Nat.lt_of_lt_of_le (Nat.lt_trans hj₁ hj₂) hsp)).savedN <
        (bstack[j₂]'(Nat.lt_of_lt_of_le hj₂ hsp)).savedN)

/-- Core loop invariant of the iterative LIA step-replay checker:
either all currently active facts `facts[0 .. nFacts - 1]` hold under `ctx`,
OR some pending branch frame `j < sp` has all facts `facts[0 .. savedN_j - 1]` AND `rhs_j`
holding under `ctx`. -/
@[expose] public def StackInv (ctx : Context) (facts : List Fact) (nFacts : Nat)
    (bstack : List BranchFrame) (sp : Nat) : Prop :=
  (∀ i, i < nFacts → (facts.getD i ⟨99, 0, 0, []⟩).holds ctx) ∨
  (∃ j, j < sp ∧
    let fr := bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩
    (∀ i, i < fr.savedN → (facts.getD i ⟨99, 0, 0, []⟩).holds ctx) ∧
    fr.rhs.holds ctx)

/-- Appending a sound derived fact at index `nFacts` preserves `StackInv` and `BStackWf`. -/
public theorem stackInv_append_derived (ctx : Context) (facts facts' : List Fact) (nFacts : Nat)
    (bstack : List BranchFrame) (sp : Nat) (fNew : Fact)
    (hwf : BStackWf nFacts bstack sp)
    (hinv : StackInv ctx facts nFacts bstack sp)
    (hPrefix : ∀ i, i < nFacts → facts'.getD i ⟨99, 0, 0, []⟩ = facts.getD i ⟨99, 0, 0, []⟩)
    (hNew : facts'.getD nFacts ⟨99, 0, 0, []⟩ = fNew)
    (hSound : (∀ i, i < nFacts → (facts.getD i ⟨99, 0, 0, []⟩).holds ctx) → fNew.holds ctx) :
    BStackWf (nFacts + 1) bstack sp ∧ StackInv ctx facts' (nFacts + 1) bstack sp := by
  refine ⟨⟨hwf.1, fun j hj => Nat.lt_succ_of_lt (hwf.2.1 j hj), hwf.2.2⟩, ?_⟩
  rcases hinv with hAll | ⟨j, hj, hPre, hRhs⟩
  · left
    intro i hi
    by_cases hlt : i < nFacts
    · rw [hPrefix i hlt]; exact hAll i hlt
    · have heq : i = nFacts := by omega
      subst heq; rw [hNew]; exact hSound hAll
  · right
    refine ⟨j, hj, fun i hi => ?_, hRhs⟩
    have hlt : (bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩).savedN < nFacts := by
      have hjB : j < bstack.length := by have := hwf.1; omega
      simpa [List.getD_eq_getElem?_getD, hjB] using hwf.2.1 j hj
    rw [hPrefix i (by omega)]
    exact hPre i hi

/-- Rule 5 (`OP_BRANCH`): Pushing `lhs = (LE, 0, c, a)` to `facts[nFacts]` and
`rhs = (LE, 0, -c + 1, -a)` to `bstack[sp]` preserves `BStackWf` and `StackInv`. -/
public theorem branch_sound (ctx : Context) (facts facts' : List Fact) (nFacts : Nat)
    (bstack bstack' : List BranchFrame) (sp : Nat) (lhs rhs : Fact)
    (hwf : BStackWf nFacts bstack sp)
    (hinv : StackInv ctx facts nFacts bstack sp)
    (hspLt : sp < bstack'.length)
    (hLhsKind : lhs.kind = 0)
    (hRhsKind : rhs.kind = 0)
    (hConst : rhs.const = -lhs.const + 1)
    (hLen : lhs.coeffs.length = rhs.coeffs.length)
    (hNeg : ∀ v (hv : v < lhs.coeffs.length), rhs.coeffs[v]'(by omega) = -lhs.coeffs[v]'hv)
    (hFPrefix : ∀ i, i < nFacts → facts'.getD i ⟨99, 0, 0, []⟩ = facts.getD i ⟨99, 0, 0, []⟩)
    (hFNew : facts'.getD nFacts ⟨99, 0, 0, []⟩ = lhs)
    (hBPrefix : ∀ j, j < sp → bstack'.getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩)
    (hBNew : bstack'.getD sp ⟨0, ⟨99, 0, 0, []⟩⟩ = ⟨nFacts, rhs⟩) :
    BStackWf (nFacts + 1) bstack' (sp + 1) ∧ StackInv ctx facts' (nFacts + 1) bstack' (sp + 1) := by
  have hBPrefix' : ∀ j (hj : j < sp),
      bstack'[j]'(by omega) = bstack[j]'(by have := hwf.1; omega) := by
    intro j hj
    have := hBPrefix j hj
    have hj1 : j < bstack'.length := by omega
    have hj2 : j < bstack.length := by have := hwf.1; omega
    simpa [List.getD_eq_getElem?_getD, hj1, hj2] using this
  have hBNew' : bstack'[sp]'hspLt = ⟨nFacts, rhs⟩ := by
    simpa [List.getD_eq_getElem?_getD, hspLt] using hBNew
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · intro j hj
    by_cases hlt : j < sp
    · rw [hBPrefix' j hlt]; exact Nat.lt_succ_of_lt (hwf.2.1 j hlt)
    · have heq : j = sp := by omega
      subst heq; rw [hBNew']; dsimp only; omega
  · intro j₁ j₂ hj₁ hj₂
    by_cases h2 : j₂ < sp
    · rw [hBPrefix' j₁ (by omega), hBPrefix' j₂ h2]
      exact hwf.2.2 j₁ j₂ hj₁ h2
    · have heq : j₂ = sp := by omega
      subst heq
      rw [hBPrefix' j₁ (by omega), hBNew']
      exact hwf.2.1 j₁ (by omega)
  · rcases hinv with hAll | ⟨j, hj, hPre, hRhs⟩
    · by_cases hle : lhs.eval ctx ≤ 0
      · left
        intro i hi
        by_cases hlt : i < nFacts
        · rw [hFPrefix i hlt]; exact hAll i hlt
        · have heq : i = nFacts := by omega
          subst heq; rw [hFNew]
          simpa [Fact.holds, hLhsKind] using hle
      · right
        refine ⟨sp, Nat.lt_succ_self sp, ?_, ?_⟩
        · rw [hBNew]
          intro i hi
          rw [hFPrefix i hi]
          exact hAll i hi
        · rw [hBNew]
          simp only [Fact.holds, hRhsKind, ↓reduceIte, Fact.eval, hConst]
          rw [dotEval_neg ctx lhs.coeffs rhs.coeffs hLen hNeg]
          rw [Fact.eval] at hle
          omega
    · right
      refine ⟨j, Nat.lt_succ_of_lt hj, ?_, ?_⟩
      · rw [hBPrefix j hj]
        intro i hi
        have hlt : (bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩).savedN < nFacts := by
          have hjB : j < bstack.length := by have := hwf.1; omega
          simpa [List.getD_eq_getElem?_getD, hjB] using hwf.2.1 j hj
        rw [hFPrefix i (by omega)]
        exact hPre i hi
      · rw [hBPrefix j hj]; exact hRhs

/-- Rule 6a (`OP_UNSAT`): A zero-variable-coefficient fact with contradictory constant cannot
hold. -/
public theorem unsat_fact_false (ctx : Context) (f : Fact)
    (hZero : ∀ v (hv : v < f.coeffs.length), f.coeffs[v]'hv = 0)
    (hContra :
      (f.kind = 0 ∧ 0 < f.const) ∨
      (f.kind = 1 ∧ f.const ≠ 0) ∨
      (f.kind = 2 ∧ 0 < f.div ∧ ¬ (f.div ∣ f.const))) :
    ¬ f.holds ctx := by
  intro h
  have heval : f.eval ctx = f.const := by
    simp [Fact.eval, dotEval_zero_of_forall ctx f.coeffs hZero]
  rcases hContra with ⟨hk0, hpos⟩ | ⟨hk1, hne⟩ | ⟨hk2, _, hndvd⟩
  · have hle : f.eval ctx ≤ 0 := by simpa [Fact.holds, hk0] using h
    omega
  · have heq : f.eval ctx = 0 := by simpa [Fact.holds, hk1] using h
    rw [heval] at heq; exact hne heq
  · have ⟨_, hdvd⟩ : 0 < f.div ∧ f.div ∣ f.eval ctx := by simpa [Fact.holds, hk2] using h
    rw [heval] at hdvd; exact hndvd hdvd

/-- Rule 6b (`OP_UNSAT` at root `sp = 0`): Closes the entire refutation (`False`). -/
public theorem unsat_root_false (ctx : Context) (facts : List Fact) (nFacts : Nat)
    (bstack : List BranchFrame) (id : Nat)
    (hid : id < nFacts)
    (hinv : StackInv ctx facts nFacts bstack 0)
    (hContra : ¬ (facts.getD id ⟨99, 0, 0, []⟩).holds ctx) :
    False := by
  rcases hinv with hAll | ⟨j, hj, _, _⟩
  · exact hContra (hAll id hid)
  · omega

/-- Rule 6c (`OP_UNSAT` with `sp > 0`): Pops the top branch frame `sp - 1` and installs its
saved `rhs` at `facts'[savedN]`, restoring `BStackWf` and `StackInv`. -/
public theorem unsat_pop_sound (ctx : Context) (facts facts' : List Fact) (nFacts : Nat)
    (bstack : List BranchFrame) (sp id : Nat)
    (hsp : 0 < sp)
    (hid : id < nFacts)
    (hwf : BStackWf nFacts bstack sp)
    (hinv : StackInv ctx facts nFacts bstack sp)
    (hContra : ¬ (facts.getD id ⟨99, 0, 0, []⟩).holds ctx)
    (hPrefix : ∀ i, i < (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN →
      facts'.getD i ⟨99, 0, 0, []⟩ = facts.getD i ⟨99, 0, 0, []⟩)
    (hNew : facts'.getD (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN ⟨99, 0, 0, []⟩ =
      (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).rhs) :
    let topN := (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN
    BStackWf (topN + 1) bstack (sp - 1) ∧ StackInv ctx facts' (topN + 1) bstack (sp - 1) := by
  dsimp only
  have htopLtB : sp - 1 < bstack.length := by have := hwf.1; omega
  have htopEq : (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN =
      (bstack[sp - 1]'htopLtB).savedN := by
    simp [List.getD_eq_getElem?_getD, htopLtB]
  refine ⟨⟨by have := hwf.1; omega, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [htopEq]
    exact Nat.lt_succ_of_lt (hwf.2.2 j (sp - 1) hj (by omega))
  · intro j₁ j₂ hj₁ hj₂
    exact hwf.2.2 j₁ j₂ hj₁ (by omega)
  · rcases hinv with hAll | ⟨j, hj, hPre, hRhs⟩
    · exact absurd (hAll id hid) hContra
    · by_cases htop : j = sp - 1
      · subst htop
        left
        intro i hi
        by_cases hlt : i < (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN
        · rw [hPrefix i hlt]; exact hPre i hlt
        · have heq : i = (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN := by omega
          subst heq; rw [hNew]; exact hRhs
      · right
        have hjLt : j < sp - 1 := by omega
        have hjN : (bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩).savedN <
            (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN := by
          have hjB : j < bstack.length := by have := hwf.1; omega
          rw [htopEq]
          simpa [List.getD_eq_getElem?_getD, hjB] using hwf.2.2 j (sp - 1) hjLt (by omega)
        refine ⟨j, hjLt, fun i hi => ?_, hRhs⟩
        rw [hPrefix i (by omega)]
        exact hPre i hi

/-! ## 5. Sparse `LiaHyp` → Dense `Fact` Accumulation Bridge -/

/-- Accumulate sparse `(var, coeff)` terms into a dense coefficient vector of length `nVars`. -/
@[expose] public def accumTerms (cs : List Int) : List (Nat × Int) → List Int
  | [] => cs
  | (v, k) :: rest => accumTerms (cs.set v (cs.getD v 0 + k)) rest

public theorem accumTerms_length (cs : List Int) (ts : List (Nat × Int)) :
    (accumTerms cs ts).length = cs.length := by
  induction ts generalizing cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, k⟩
    simp [accumTerms, ih]

public theorem accumTerms_eval (ctx : Context) (c : Int) :
    ∀ (cs : List Int) (ts : List (Nat × Int)),
      (∀ p ∈ ts, p.1 < cs.length) →
      c + dotEval ctx (accumTerms cs ts) =
        dotEval ctx cs + evalTermsList ctx c ts
  | cs, [], _ => by
    simp [accumTerms, evalTermsList]; omega
  | cs, (v, k) :: rest, hbound => by
    have hv : v < cs.length := hbound (v, k) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < (cs.set v (cs.getD v 0 + k)).length := fun p hp => by
      simp only [List.length_set]
      exact hbound p (List.mem_cons_of_mem _ hp)
    unfold accumTerms
    rw [accumTerms_eval ctx c (cs.set v (cs.getD v 0 + k)) rest hrest]
    rw [dotEval_set_add ctx cs v k hv]
    simp only [evalTermsList]
    omega

/-- Convert a valid `LiaHyp` to a dense `Fact` of width `nVars`. -/
@[expose] public def hypToFact (nVars : Nat) (h : LiaHyp) : Fact :=
  ⟨h.kind, Int.ofNat h.div, h.const, accumTerms (List.replicate nVars 0) h.terms⟩

public theorem hypToFact_eval (ctx : Context) (nVars : Nat) (h : LiaHyp)
    (hbound : ∀ p ∈ h.terms, p.1 < nVars) :
    (hypToFact nVars h).eval ctx = evalTermsList ctx h.const h.terms := by
  unfold hypToFact Fact.eval
  dsimp only
  rw [accumTerms_eval ctx h.const (List.replicate nVars 0) h.terms (by simpa using hbound)]
  rw [dotEval_replicate_zero, Int.zero_add]

public theorem hypToFact_holds (ctx : Context) (nVars : Nat) (h : LiaHyp)
    (hkind : h.kind ≤ 2)
    (hdiv : h.kind = 2 → 0 < h.div)
    (hbound : ∀ p ∈ h.terms, p.1 < nVars) :
    h.holds ctx → (hypToFact nVars h).holds ctx := by
  intro hh
  have heval := hypToFact_eval ctx nVars h hbound
  unfold LiaHyp.holds at hh
  unfold Fact.holds
  rw [heval]
  change (if h.kind = 0 then _ else if h.kind = 1 then _ else if h.kind = 2 then _ else False)
  by_cases h0 : h.kind = 0
  · simpa [h0] using hh
  · by_cases h1 : h.kind = 1
    · simpa [h0, h1] using hh
    · have h2 : h.kind = 2 := by omega
      have hpos : (0 : Int) < Int.ofNat h.div := by
        have := hdiv h2
        change (0 : Int) < (h.div : Int)
        omega
      simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte] at hh ⊢
      exact ⟨hpos, hh⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
