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

private theorem int_add_swap4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, Int.add_left_comm b c d, ← Int.add_assoc]

private theorem int_sub_add_distrib (a b c d : Int) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_add_swap4]

private theorem ite_T {α : Type _} {p : Prop} [inst : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases inst with | isTrue _ => rfl | isFalse hc => exact absurd h hc

private theorem ite_F {α : Type _} {p : Prop} [inst : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases inst with | isTrue hc => exact absurd hc h | isFalse _ => rfl

private theorem getD_eq_getElem_l {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem dotEvalAux_replicate_zero (ctx : Context) :
    ∀ (base n : Nat), dotEvalAux ctx base (List.replicate n (0 : Int)) = 0
  | _, 0 => rfl
  | base, n + 1 => by
    dsimp only [List.replicate_succ, dotEvalAux]
    rw [Int.zero_mul, Int.zero_add]; exact dotEvalAux_replicate_zero ctx (base + 1) n

private theorem dotEval_replicate_zero (ctx : Context) (n : Nat) :
    dotEval ctx (List.replicate n (0 : Int)) = 0 :=
  dotEvalAux_replicate_zero ctx 0 n

private theorem dotEvalAux_set (ctx : Context) :
    ∀ (base : Nat) (cs : List Int) (i : Nat) (x : Int),
      i < cs.length →
      dotEvalAux ctx base (cs.set i x) =
        dotEvalAux ctx base cs + (x - cs.getD i 0) * ctx.get (base + i)
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, a :: rest, 0, x, _ => by
    dsimp only [List.set_cons_zero, dotEvalAux, Nat.add_zero]
    rw [List.getD_cons_zero, Int.sub_mul, Int.add_right_comm, Int.add_comm (a * _),
      Int.sub_add_cancel, Int.add_comm]
  | base, a :: rest, i + 1, x, hi => by
    dsimp only [List.set_cons_succ, dotEvalAux]
    rw [List.getD_cons_succ, dotEvalAux_set ctx (base + 1) rest i x (Nat.lt_of_succ_lt_succ hi),
      show base + 1 + i = base + (i + 1) from by rw [Nat.add_assoc, Nat.add_comm 1 i],
      Int.add_assoc]

public theorem dotEval_set_add (ctx : Context) (cs : List Int) (v : Nat) (δ : Int)
    (hv : v < cs.length) :
    dotEval ctx (cs.set v (cs.getD v 0 + δ)) = dotEval ctx cs + δ * ctx.get v := by
  dsimp only [dotEval]
  rw [dotEvalAux_set ctx 0 cs v (cs.getD v 0 + δ) hv, Nat.zero_add,
    Int.add_comm (cs.getD v 0) δ, Int.add_sub_cancel]

private theorem dotEvalAux_zero_of_forall (ctx : Context) :
    ∀ (base : Nat) (cs : List Int),
      (∀ i (hi : i < cs.length), cs[i]'hi = 0) →
      dotEvalAux ctx base cs = 0
  | _, [], _ => rfl
  | base, a :: rest, hall => by
    dsimp only [dotEvalAux]
    rw [show a = 0 from hall 0 (Nat.zero_lt_succ _), Int.zero_mul, Int.zero_add]
    exact dotEvalAux_zero_of_forall ctx (base + 1) rest fun i hi =>
      hall (i + 1) (Nat.succ_lt_succ hi)

public theorem dotEval_zero_of_forall (ctx : Context) (cs : List Int)
    (hall : ∀ i (hi : i < cs.length), cs[i]'hi = 0) :
    dotEval ctx cs = 0 :=
  dotEvalAux_zero_of_forall ctx 0 cs hall

private theorem dotEvalAux_ext (ctx : Context) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), cs₁[i]'hi = cs₂[i]'(hlen ▸ hi)) →
      dotEvalAux ctx base cs₁ = dotEvalAux ctx base cs₂
  | _, [], [], _, _ => rfl
  | _, _ :: _, [], hlen, _ => nomatch hlen
  | _, [], _ :: _, hlen, _ => nomatch hlen
  | base, a :: r₁, b :: r₂, hlen, heq => by
    dsimp only [dotEvalAux]
    rw [show a = b from heq 0 (Nat.zero_lt_succ _),
      dotEvalAux_ext ctx (base + 1) r₁ r₂ (Nat.succ.inj hlen) fun i hi =>
        heq (i + 1) (Nat.succ_lt_succ hi)]

public theorem dotEval_ext (ctx : Context) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (heq : ∀ i (hi : i < cs₁.length), cs₁[i]'hi = cs₂[i]'(by exact hlen ▸ hi)) :
    dotEval ctx cs₁ = dotEval ctx cs₂ :=
  dotEvalAux_ext ctx 0 cs₁ cs₂ hlen heq

private theorem dotEvalAux_neg (ctx : Context) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), cs₂[i]'(hlen ▸ hi) = -cs₁[i]'hi) →
      dotEvalAux ctx base cs₂ = -dotEvalAux ctx base cs₁
  | _, [], [], _, _ => rfl
  | _, _ :: _, [], hlen, _ => nomatch hlen
  | _, [], _ :: _, hlen, _ => nomatch hlen
  | base, a :: r₁, b :: r₂, hlen, hneg => by
    dsimp only [dotEvalAux]
    rw [show b = -a from hneg 0 (Nat.zero_lt_succ _), Int.neg_mul,
      dotEvalAux_neg ctx (base + 1) r₁ r₂ (Nat.succ.inj hlen) fun i hi =>
        hneg (i + 1) (Nat.succ_lt_succ hi), Int.neg_add]

private theorem dotEval_neg (ctx : Context) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (hneg : ∀ i (hi : i < cs₁.length), cs₂[i]'(hlen ▸ hi) = -cs₁[i]'hi) :
    dotEval ctx cs₂ = -dotEval ctx cs₁ :=
  dotEvalAux_neg ctx 0 cs₁ cs₂ hlen hneg

private theorem dotEvalAux_scale (ctx : Context) (d : Int) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), cs₁[i]'hi = d * cs₂[i]'(hlen ▸ hi)) →
      dotEvalAux ctx base cs₁ = d * dotEvalAux ctx base cs₂
  | _, [], [], _, _ => (Int.mul_zero d).symm
  | _, _ :: _, [], hlen, _ => nomatch hlen
  | _, [], _ :: _, hlen, _ => nomatch hlen
  | base, a :: r₁, b :: r₂, hlen, hsc => by
    dsimp only [dotEvalAux]
    rw [show a = d * b from hsc 0 (Nat.zero_lt_succ _), Int.mul_add, Int.mul_assoc,
      dotEvalAux_scale ctx d (base + 1) r₁ r₂ (Nat.succ.inj hlen) fun i hi =>
        hsc (i + 1) (Nat.succ_lt_succ hi)]

private theorem dotEval_scale (ctx : Context) (d : Int) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (hsc : ∀ i (hi : i < cs₁.length), cs₁[i]'hi = d * cs₂[i]'(hlen ▸ hi)) :
    dotEval ctx cs₁ = d * dotEval ctx cs₂ :=
  dotEvalAux_scale ctx d 0 cs₁ cs₂ hlen hsc

private theorem dotEvalAux_add_mul (ctx : Context) (w : Int) :
    ∀ (base : Nat) (acc a out : List Int) (h1 : acc.length = a.length) (h2 : out.length = a.length),
      (∀ i (hi : i < a.length), out[i]'(h2.symm ▸ hi) = acc[i]'(h1.symm ▸ hi) + w * a[i]'hi) →
      dotEvalAux ctx base out = dotEvalAux ctx base acc + w * dotEvalAux ctx base a
  | _, [], [], [], _, _, _ => by dsimp only [dotEvalAux]; rw [Int.mul_zero, Int.add_zero]
  | _, _ :: _, [], _, h1, _, _ => nomatch h1
  | _, [], _ :: _, _, h1, _, _ => nomatch h1
  | _, _ :: _, _ :: _, [], _, h2, _ => nomatch h2
  | base, x :: ra, y :: ry, z :: rz, h1, h2, hadd => by
    dsimp only [dotEvalAux]
    rw [show z = x + w * y from hadd 0 (Nat.zero_lt_succ _), Int.add_mul, Int.mul_add,
      Int.mul_assoc, dotEvalAux_add_mul ctx w (base + 1) ra ry rz (Nat.succ.inj h1)
        (Nat.succ.inj h2) fun i hi => hadd (i + 1) (Nat.succ_lt_succ hi),
      int_add_swap4]

public theorem dotEval_add_mul (ctx : Context) (w : Int) (acc a out : List Int)
    (h1 : acc.length = a.length) (h2 : out.length = a.length)
    (hadd : ∀ i (hi : i < a.length),
      out[i]'(by exact h2.symm ▸ hi) = acc[i]'(by exact h1.symm ▸ hi) + w * a[i]'hi) :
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
  | [], init => (Int.add_zero init).symm
  | x :: rest, init => by
    dsimp only [List.foldl_cons]; rw [Int.zero_add,
      foldl_add_shift f rest (init + f x), foldl_add_shift f rest (f x), Int.add_assoc]

/-- Any coefficient vector agreeing with `linCombCoeff pairs` evaluates to `linCombEval`. -/
private theorem dotEval_linComb (ctx : Context) (nVars : Nat) :
    ∀ (pairs : List (Int × Fact)),
      (∀ p ∈ pairs, p.2.coeffs.length = nVars) →
      ∀ (cs : List Int) (hlen : cs.length = nVars),
      (∀ v (hv : v < nVars), cs[v]'(hlen.symm ▸ hv) = linCombCoeff pairs v) →
      linCombConst pairs + dotEval ctx cs = linCombEval ctx pairs
  | [], _, cs, hlen, hcs => by
    have hz : ∀ v (hv : v < cs.length), cs[v]'hv = 0 := fun v hv => hcs v (hlen ▸ hv)
    dsimp only [linCombConst, linCombEval, List.foldl_nil]
    rw [dotEval_zero_of_forall ctx cs hz, Int.add_zero]
  | (w, f) :: rest, hlenP, cs, hlen, hcs => by
    have hfLen : f.coeffs.length = nVars := hlenP (w, f) List.mem_cons_self
    have hrestLen : ∀ p ∈ rest, p.2.coeffs.length = nVars :=
      fun p hp => hlenP p (List.mem_cons_of_mem _ hp)
    let csRest := List.ofFn (fun i : Fin nVars => linCombCoeff rest i.1)
    have hcsRestLen : csRest.length = nVars := List.length_ofFn
    have hih := dotEval_linComb ctx nVars rest hrestLen csRest hcsRestLen fun v hv =>
      List.getElem_ofFn ..
    have hadd : dotEval ctx cs = dotEval ctx csRest + w * dotEval ctx f.coeffs := by
      refine dotEval_add_mul ctx w csRest f.coeffs cs (hcsRestLen.trans hfLen.symm)
        (hlen.trans hfLen.symm) fun v hv => ?_
      rw [hcs v (hfLen ▸ hv), show csRest[v]'(hcsRestLen.symm ▸ hfLen ▸ hv) = linCombCoeff rest v
        from List.getElem_ofFn .., ← getD_eq_getElem_l f.coeffs 0 hv]
      dsimp only [linCombCoeff, List.foldl_cons]; rw [Int.zero_add,
        foldl_add_shift (fun p : Int × Fact => p.1 * p.2.coeffs.getD v 0) rest
          (w * f.coeffs.getD v 0), Int.add_comm]
    have hcEq : linCombConst ((w, f) :: rest) = w * f.const + linCombConst rest := by
      dsimp only [linCombConst, List.foldl_cons]; rw [Int.zero_add]
      exact foldl_add_shift (fun p : Int × Fact => p.1 * p.2.const) rest (w * f.const)
    have heEq : linCombEval ctx ((w, f) :: rest) = w * f.eval ctx + linCombEval ctx rest := by
      dsimp only [linCombEval, List.foldl_cons]; rw [Int.zero_add]
      exact foldl_add_shift (fun p : Int × Fact => p.1 * p.2.eval ctx) rest (w * f.eval ctx)
    rw [hcEq, hadd, heEq, ← hih, Fact.eval, Int.mul_add, Int.add_comm (dotEval ctx csRest),
      int_add_swap4]

private theorem dotEvalAux_dvd_sub (ctx : Context) (g : Int) :
    ∀ (base : Nat) (cs₁ cs₂ : List Int) (hlen : cs₁.length = cs₂.length),
      (∀ i (hi : i < cs₁.length), g ∣ (cs₁[i]'hi - cs₂[i]'(hlen ▸ hi))) →
      g ∣ (dotEvalAux ctx base cs₁ - dotEvalAux ctx base cs₂)
  | _, [], [], _, _ => by dsimp only [dotEvalAux]; rw [Int.sub_self]; exact Int.dvd_zero g
  | _, _ :: _, [], hlen, _ => nomatch hlen
  | _, [], _ :: _, hlen, _ => nomatch hlen
  | base, a :: r₁, b :: r₂, hlen, hdvd => by
    have hrest := dotEvalAux_dvd_sub ctx g (base + 1) r₁ r₂ (Nat.succ.inj hlen) fun i hi =>
      hdvd (i + 1) (Nat.succ_lt_succ hi)
    have hsum := Int.dvd_add (Int.dvd_mul_of_dvd_left (c := ctx.get base)
      (show g ∣ a - b from hdvd 0 (Nat.zero_lt_succ _))) hrest
    dsimp only [dotEvalAux]; rw [int_sub_add_distrib, ← Int.sub_mul]; exact hsum

public theorem dotEval_dvd_sub (ctx : Context) (g : Int) (cs₁ cs₂ : List Int)
    (hlen : cs₁.length = cs₂.length)
    (hdvd : ∀ i (hi : i < cs₁.length), g ∣ (cs₁[i]'hi - cs₂[i]'(by exact hlen ▸ hi))) :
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
    (hCoeffs : ∀ v (hv : v < nVars),
      out.coeffs[v]'(by exact hOutLen.symm ▸ hv) = linCombCoeff pairs v) :
    out.holds ctx := by
  have heval : out.eval ctx = linCombEval ctx pairs := by
    dsimp only [Fact.eval]; rw [hConst]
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
    | nil => intro _ _; exact ⟨fun _ => Int.le_refl 0, fun _ => rfl⟩
    | cons p rest ih =>
      intro hH hW
      have hpH := hH p List.mem_cons_self; have hpW := hW p List.mem_cons_self
      have hrest := ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))
        (fun q hq => hW q (List.mem_cons_of_mem _ hq))
      have hstep : linCombEval ctx (p :: rest) = p.1 * p.2.eval ctx + linCombEval ctx rest := by
        dsimp only [linCombEval, List.foldl_cons]; rw [Int.zero_add]
        exact foldl_add_shift (fun q : Int × Fact => q.1 * q.2.eval ctx) rest (p.1 * p.2.eval ctx)
      rw [hstep]
      refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
      · have hr := hrest.1 hk0
        rcases hpW with ⟨_, ⟨hkL, hw0⟩ | hkE⟩ | ⟨hk1, _⟩
        · dsimp only [Fact.holds] at hpH; rw [hkL] at hpH
          exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos hw0 hpH) hr
        · dsimp only [Fact.holds] at hpH; rw [hkE] at hpH
          rw [hpH, Int.mul_zero, Int.zero_add]; exact hr
        · exact absurd (hk0.symm.trans hk1) (by decide)
      · have hr := hrest.2 hk1
        rcases hpW with ⟨hk0, _⟩ | ⟨_, hkE⟩
        · exact absurd (hk0.symm.trans hk1) (by decide)
        · dsimp only [Fact.holds] at hpH; rw [hkE] at hpH
          rw [hpH, Int.mul_zero, hr]; rfl
  have ⟨hle, heq⟩ := hcomb pairs hHolds hWeights
  dsimp only [Fact.holds]
  rcases houtKind with hk0 | hk1
  · rw [hk0, heval]; exact hle hk0
  · rw [hk1, heval]; exact heq hk1

/-- Ceiling division for `d > 0`: `ceilDiv c d = -((-c) / d)` using Euclidean division. -/
@[expose] public def ceilDivInt (c d : Int) : Int :=
  -((-c).ediv d)

private theorem ceilDivInt_spec {S c d : Int} (hd : 0 < d) (h : d * S + c ≤ 0) :
    S + ceilDivInt c d ≤ 0 := by
  dsimp only [ceilDivInt]
  have hle : d * S ≤ -c := by
    have h1 := Int.add_le_add_right h (-c)
    rwa [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h1
  have hdiv : S ≤ (-c).ediv d := by
    have hq := Int.ediv_le_ediv hd hle
    rwa [Int.mul_ediv_cancel_left S (Int.ne_of_gt hd)] at hq
  have h2 := Int.add_le_add_right hdiv (-((-c).ediv d))
  rwa [Int.add_right_neg] at h2

/-- Unsigned magnitude characterization of `ceilDivInt` matching C0's `u64` division:
- for `c ≥ 0` with `c = q * d + r`, `0 ≤ r < d`: `ceilDivInt c d = if r = 0 then q else q + 1`;
- for `c < 0` with `-c = q * d + r`, `0 ≤ r < d`: `ceilDivInt c d = -q`. -/
public theorem ceilDivInt_of_nonneg {c d q r : Int} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d)
    (heq : c = q * d + r) :
    ceilDivInt c d = if r = 0 then q else q + 1 := by
  dsimp only [ceilDivInt]
  by_cases hr : r = 0
  · rw [ite_T hr]; subst hr
    have hneg : -c = (-q) * d := by rw [heq, Int.add_zero, Int.neg_mul]
    change -((-c) / d) = q
    rw [hneg, Int.mul_ediv_cancel _ (Int.ne_of_gt hd), Int.neg_neg]
  · rw [ite_F hr]
    have hneg : -c = (-(q + 1)) * d + (d - r) := by
      rw [heq, Int.neg_mul, Int.add_mul, Int.one_mul, Int.neg_add, Int.neg_add,
        Int.sub_eq_add_neg, Int.add_assoc, Int.neg_add_cancel_left]
    have hposR : 0 < r := Int.lt_iff_le_and_ne.mpr ⟨hr0, Ne.symm hr⟩
    have hltD : d - r < d := by
      have h1 := Int.add_lt_add_left (Int.neg_neg_of_pos hposR) d
      rwa [Int.add_zero, ← Int.sub_eq_add_neg] at h1
    have hdiv : (-c) / d = -(q + 1) := by
      rw [hneg, Int.add_ediv_of_dvd_left (Int.dvd_mul_left _ _),
        Int.mul_ediv_cancel _ (Int.ne_of_gt hd),
        Int.ediv_eq_zero_of_lt (Int.sub_nonneg.mpr (Int.le_of_lt hrd)) hltD, Int.add_zero]
    change -((-c) / d) = q + 1
    rw [hdiv, Int.neg_neg]

public theorem ceilDivInt_of_neg {c d q r : Int} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d)
    (heq : -c = q * d + r) :
    ceilDivInt c d = -q := by
  dsimp only [ceilDivInt]
  have hdiv : (-c) / d = q := by
    rw [heq, Int.add_ediv_of_dvd_left (Int.dvd_mul_left _ _),
      Int.mul_ediv_cancel _ (Int.ne_of_gt hd), Int.ediv_eq_zero_of_lt hr0 hrd, Int.add_zero]
  change -((-c) / d) = -q; rw [hdiv]

/-- Rule 2 (`OP_CEIL_DIV`): Chvátal-Gomory ceiling division (`LE`), exact division (`EQ`), and
common-factor cancellation (`DVD`). -/
public theorem ceilDiv_sound (ctx : Context) (src out : Fact) (d : Int)
    (hd : 0 < d) (hsrc : src.holds ctx) (hkind : out.kind = src.kind)
    (hlen : src.coeffs.length = out.coeffs.length)
    (hcoeffs : ∀ v (hv : v < src.coeffs.length),
      src.coeffs[v]'hv = d * out.coeffs[v]'(by exact hlen ▸ hv))
    (hbody :
      (src.kind = 0 ∧ out.const = ceilDivInt src.const d) ∨
      (src.kind = 1 ∧ src.const = d * out.const) ∨
      (src.kind = 2 ∧ src.const = d * out.const ∧ src.div = d * out.div ∧ 0 < out.div)) :
    out.holds ctx := by
  have hdot : dotEval ctx src.coeffs = d * dotEval ctx out.coeffs :=
    dotEval_scale ctx d src.coeffs out.coeffs hlen hcoeffs
  dsimp only [Fact.holds] at hsrc ⊢
  rcases hbody with ⟨hk0, hc⟩ | ⟨hk1, hc⟩ | ⟨hk2, hc, hdiv, hod⟩
  · rw [hk0] at hsrc; rw [hkind, hk0]; dsimp only [Fact.eval]; rw [hc]
    rw [Fact.eval, hdot, Int.add_comm] at hsrc
    exact Int.add_comm _ _ ▸ ceilDivInt_spec hd hsrc
  · rw [hk1] at hsrc; rw [hkind, hk1]; dsimp only [Fact.eval]
    rw [Fact.eval, hdot, hc, ← Int.mul_add] at hsrc
    exact (Int.mul_eq_zero.mp hsrc).resolve_left (Int.ne_of_gt hd)
  · rw [hk2] at hsrc; rw [hkind, hk2]; refine ⟨hod, ?_⟩
    have hsd := hsrc.2; rw [Fact.eval, hdot, hc, hdiv, ← Int.mul_add] at hsd
    exact Int.dvd_of_mul_dvd hsd hd

/-- Rule 3 (`OP_DVD_COMB`): Batched divisibility combination (`dvd_solve_combine` +
`dvd_solve_elim` + `dvd_from_eq` + optional `emod d_new` coefficient reduction). -/
public theorem dvdComb_sound (ctx : Context) (nVars : Nat)
    (pairs : List (Int × Fact)) (out : Fact)
    (houtKind : out.kind = 2) (hdPos : 0 < out.div)
    (hLenP : ∀ p ∈ pairs, p.2.coeffs.length = nVars)
    (hOutLen : out.coeffs.length = nVars)
    (hHolds : ∀ p ∈ pairs, p.2.holds ctx)
    (hDvdW : ∀ p ∈ pairs,
      p.2.kind = 1 ∨ (p.2.kind = 2 ∧ out.div ∣ p.1 * p.2.div))
    (hConst : out.div ∣ (out.const - linCombConst pairs))
    (hCoeffs : ∀ v (hv : v < nVars),
      out.div ∣ (out.coeffs[v]'(by exact hOutLen.symm ▸ hv) - linCombCoeff pairs v)) :
    out.holds ctx := by
  have hsumDvd : ∀ (ps : List (Int × Fact)),
      (∀ p ∈ ps, p.2.holds ctx) →
      (∀ p ∈ ps, p.2.kind = 1 ∨ (p.2.kind = 2 ∧ out.div ∣ p.1 * p.2.div)) →
      out.div ∣ linCombEval ctx ps := by
    intro ps
    induction ps with
    | nil => intro _ _; exact Int.dvd_zero _
    | cons p rest ih =>
      intro hH hD
      have hpH := hH p List.mem_cons_self; have hpD := hD p List.mem_cons_self
      have hrest := ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))
        (fun q hq => hD q (List.mem_cons_of_mem _ hq))
      have hstep : linCombEval ctx (p :: rest) = p.1 * p.2.eval ctx + linCombEval ctx rest := by
        dsimp only [linCombEval, List.foldl_cons]; rw [Int.zero_add]
        exact foldl_add_shift (fun q : Int × Fact => q.1 * q.2.eval ctx) rest (p.1 * p.2.eval ctx)
      rw [hstep]; apply Int.dvd_add _ hrest
      dsimp only [Fact.holds] at hpH
      rcases hpD with hk1 | ⟨hk2, hdvd⟩
      · rw [hk1] at hpH; rw [hpH, Int.mul_zero]; exact Int.dvd_zero _
      · rw [hk2] at hpH; exact Int.dvd_trans hdvd (Int.mul_dvd_mul_left p.1 hpH.2)
  have hcombDvd : out.div ∣ linCombEval ctx pairs := hsumDvd pairs hHolds hDvdW
  let csLin := List.ofFn (fun i : Fin nVars => linCombCoeff pairs i.1)
  have hcsLen : csLin.length = nVars := List.length_ofFn
  have hlinEval : linCombConst pairs + dotEval ctx csLin = linCombEval ctx pairs :=
    dotEval_linComb ctx nVars pairs hLenP csLin hcsLen fun v hv => List.getElem_ofFn ..
  have hdotDiff : out.div ∣ (dotEval ctx out.coeffs - dotEval ctx csLin) :=
    dotEval_dvd_sub ctx out.div out.coeffs csLin (hOutLen.trans hcsLen.symm) fun v hv => by
      rw [show csLin[v]'(hcsLen.symm ▸ hOutLen ▸ hv) = linCombCoeff pairs v from
        List.getElem_ofFn ..]
      exact hCoeffs v (hOutLen ▸ hv)
  have hdiff : out.div ∣ (out.eval ctx - linCombEval ctx pairs) := by
    rw [Fact.eval, ← hlinEval, int_sub_add_distrib]; exact Int.dvd_add hConst hdotDiff
  dsimp only [Fact.holds]; rw [houtKind]
  refine ⟨hdPos, Int.sub_add_cancel (out.eval ctx) (linCombEval ctx pairs) ▸
    Int.dvd_add hdiff hcombDvd⟩

/-- Rule 4 (`OP_DVD_TIGHT`): `dvd_le_tight_mod` constant tightening.
Given `d ∣ E(f₁)`, `E(f₂) ≤ 0`, `g > 0`, `g ∣ d`, `∀ v, g ∣ (a₂[v] - t * a₁[v])`,
and `r = (c₂ - t * c₁) emod g`, we obtain `E(f₂) + (if r = 0 then 0 else g - r) ≤ 0`. -/
public theorem dvdTight_sound (ctx : Context) (fDvd fLe out : Fact) (t g : Int)
    (hg : 0 < g) (hDvdKind : fDvd.kind = 2) (hLeKind : fLe.kind = 0) (hOutKind : out.kind = 0)
    (hDvdHolds : fDvd.holds ctx) (hLeHolds : fLe.holds ctx) (hgd : g ∣ fDvd.div)
    (hlen : fLe.coeffs.length = fDvd.coeffs.length) (hOutCoeffs : out.coeffs = fLe.coeffs)
    (hCoeffDvd : ∀ v (hv : v < fLe.coeffs.length),
      g ∣ (fLe.coeffs[v]'hv - t * fDvd.coeffs[v]'(by exact hlen ▸ hv)))
    (hConst : out.const = fLe.const +
      let r := (fLe.const - t * fDvd.const).emod g
      if r = 0 then 0 else g - r) :
    out.holds ctx := by
  dsimp only [Fact.holds] at hDvdHolds hLeHolds ⊢
  rw [hDvdKind] at hDvdHolds; rw [hLeKind] at hLeHolds
  have hg1 : g ∣ t * fDvd.eval ctx := Int.dvd_mul_of_dvd_right (Int.dvd_trans hgd hDvdHolds.2)
  let tCoeffs := fDvd.coeffs.map (fun a => t * a)
  have htLen : tCoeffs.length = fDvd.coeffs.length := List.length_map ..
  have htDot : dotEval ctx tCoeffs = t * dotEval ctx fDvd.coeffs :=
    dotEval_scale ctx t tCoeffs fDvd.coeffs htLen fun v hv => List.getElem_map ..
  have hdotDvd : g ∣ (dotEval ctx fLe.coeffs - t * dotEval ctx fDvd.coeffs) := by
    rw [← htDot]
    exact dotEval_dvd_sub ctx g fLe.coeffs tCoeffs (hlen.trans htLen.symm) fun v hv => by
      rw [show tCoeffs[v]'(htLen.symm ▸ hlen ▸ hv) = t * fDvd.coeffs[v]'(hlen ▸ hv) from
        List.getElem_map ..]
      exact hCoeffDvd v hv
  let r := (fLe.const - t * fDvd.const).emod g
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hg)
  have hrc : g ∣ ((fLe.const - t * fDvd.const) - r) :=
    ⟨(fLe.const - t * fDvd.const) / g,
      Int.sub_eq_iff_eq_add.mpr (Int.mul_ediv_add_emod (fLe.const - t * fDvd.const) g).symm⟩
  have hgEvalR : g ∣ (fLe.eval ctx - r) := by
    have heq : fLe.eval ctx - r =
        ((fLe.const - t * fDvd.const) - r) +
        (dotEval ctx fLe.coeffs - t * dotEval ctx fDvd.coeffs) + t * fDvd.eval ctx := by
      dsimp only [Fact.eval]
      rw [Int.mul_add, int_add_swap4, Int.sub_add_cancel (dotEval ctx fLe.coeffs),
        Int.sub_eq_add_neg (a := fLe.const - _), Int.add_right_comm _ (-r), Int.sub_add_cancel,
        Int.add_right_comm, ← Int.sub_eq_add_neg]
    rw [heq]; exact Int.dvd_add (Int.dvd_add hrc hdotDvd) hg1
  rw [hOutKind]; dsimp only [Fact.eval]; rw [hOutCoeffs, hConst]
  change fLe.const + (if r = 0 then 0 else g - r) + dotEval ctx fLe.coeffs ≤ 0
  by_cases hr : r = 0
  · rw [ite_T hr, Int.add_zero]; exact hLeHolds
  · rw [ite_F hr]
    rcases hgEvalR with ⟨K, hK⟩
    have hE : fLe.eval ctx = g * K + r := Int.sub_eq_iff_eq_add.mp hK
    have hKneg : g * K < 0 :=
      Int.lt_of_lt_of_le
        (Int.lt_add_of_pos_right _ (Int.lt_iff_le_and_ne.mpr ⟨hr0, Ne.symm hr⟩))
        (hE ▸ hLeHolds)
    have hKlt0 : K < 0 := Int.lt_of_not_ge fun hK0 =>
      Int.not_le_of_gt hKneg (Int.mul_nonneg (Int.le_of_lt hg) hK0)
    have hKle : K ≤ -1 := Int.le_sub_one_of_lt hKlt0
    have hgKle : g * K ≤ -g := by
      have h1 := Int.mul_le_mul_of_nonneg_left hKle (Int.le_of_lt hg)
      rwa [Int.mul_neg, Int.mul_one] at h1
    have hsum : fLe.const + (g - r) + dotEval ctx fLe.coeffs = g * K + g := by
      rw [Int.add_right_comm, show fLe.const + dotEval ctx fLe.coeffs = g * K + r from hE,
        Int.add_assoc, Int.add_comm r (g - r), Int.sub_add_cancel]
    rw [hsum]
    have h1 := Int.add_le_add_right hgKle g
    rwa [Int.add_left_neg] at h1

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
    (hwf : BStackWf nFacts bstack sp) (hinv : StackInv ctx facts nFacts bstack sp)
    (hPrefix : ∀ i, i < nFacts → facts'.getD i ⟨99, 0, 0, []⟩ = facts.getD i ⟨99, 0, 0, []⟩)
    (hNew : facts'.getD nFacts ⟨99, 0, 0, []⟩ = fNew)
    (hSound : (∀ i, i < nFacts → (facts.getD i ⟨99, 0, 0, []⟩).holds ctx) → fNew.holds ctx) :
    BStackWf (nFacts + 1) bstack sp ∧ StackInv ctx facts' (nFacts + 1) bstack sp := by
  refine ⟨⟨hwf.1, fun j hj => Nat.lt_succ_of_lt (hwf.2.1 j hj), hwf.2.2⟩, ?_⟩
  rcases hinv with hAll | ⟨j, hj, hPre, hRhs⟩
  · left; intro i hi
    by_cases hlt : i < nFacts
    · rw [hPrefix i hlt]; exact hAll i hlt
    · rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt), hNew]; exact hSound hAll
  · right; refine ⟨j, hj, fun i hi => ?_, hRhs⟩
    have hlt : (bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩).savedN < nFacts := by
      rw [getD_eq_getElem_l bstack _ (Nat.lt_of_lt_of_le hj hwf.1)]; exact hwf.2.1 j hj
    rw [hPrefix i (Nat.lt_trans hi hlt)]; exact hPre i hi

/-- Rule 5 (`OP_BRANCH`): Pushing `lhs = (LE, 0, c, a)` to `facts[nFacts]` and
`rhs = (LE, 0, -c + 1, -a)` to `bstack[sp]` preserves `BStackWf` and `StackInv`. -/
public theorem branch_sound (ctx : Context) (facts facts' : List Fact) (nFacts : Nat)
    (bstack bstack' : List BranchFrame) (sp : Nat) (lhs rhs : Fact)
    (hwf : BStackWf nFacts bstack sp) (hinv : StackInv ctx facts nFacts bstack sp)
    (hspLt : sp < bstack'.length) (hLhsKind : lhs.kind = 0) (hRhsKind : rhs.kind = 0)
    (hConst : rhs.const = -lhs.const + 1) (hLen : lhs.coeffs.length = rhs.coeffs.length)
    (hNeg : ∀ v (hv : v < lhs.coeffs.length),
      rhs.coeffs[v]'(by exact hLen ▸ hv) = -lhs.coeffs[v]'hv)
    (hFPrefix : ∀ i, i < nFacts → facts'.getD i ⟨99, 0, 0, []⟩ = facts.getD i ⟨99, 0, 0, []⟩)
    (hFNew : facts'.getD nFacts ⟨99, 0, 0, []⟩ = lhs)
    (hBPrefix : ∀ j, j < sp → bstack'.getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩)
    (hBNew : bstack'.getD sp ⟨0, ⟨99, 0, 0, []⟩⟩ = ⟨nFacts, rhs⟩) :
    BStackWf (nFacts + 1) bstack' (sp + 1) ∧ StackInv ctx facts' (nFacts + 1) bstack' (sp + 1) := by
  have hBPrefix' : ∀ j (hj : j < sp),
      bstack'[j]'(Nat.lt_trans hj hspLt) = bstack[j]'(Nat.lt_of_lt_of_le hj hwf.1) := fun j hj => by
    have h := hBPrefix j hj
    rwa [getD_eq_getElem_l bstack' _ (Nat.lt_trans hj hspLt),
      getD_eq_getElem_l bstack _ (Nat.lt_of_lt_of_le hj hwf.1)] at h
  have hBNew' : bstack'[sp]'hspLt = ⟨nFacts, rhs⟩ := by
    rwa [getD_eq_getElem_l bstack' _ hspLt] at hBNew
  refine ⟨⟨hspLt, ?_, ?_⟩, ?_⟩
  · intro j hj
    by_cases hlt : j < sp
    · rw [hBPrefix' j hlt]; exact Nat.lt_succ_of_lt (hwf.2.1 j hlt)
    · have heq : j = sp := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt)
      subst heq; rw [hBNew']; exact Nat.lt_succ_self _
  · intro j₁ j₂ hj₁ hj₂
    by_cases h2 : j₂ < sp
    · rw [hBPrefix' j₁ (Nat.lt_trans hj₁ h2), hBPrefix' j₂ h2]; exact hwf.2.2 j₁ j₂ hj₁ h2
    · have heq : j₂ = sp := Nat.le_antisymm (Nat.le_of_lt_succ hj₂) (Nat.le_of_not_lt h2)
      subst heq; rw [hBPrefix' j₁ hj₁, hBNew']; exact hwf.2.1 j₁ hj₁
  · rcases hinv with hAll | ⟨j, hj, hPre, hRhs⟩
    · by_cases hle : lhs.eval ctx ≤ 0
      · left; intro i hi
        by_cases hlt : i < nFacts
        · rw [hFPrefix i hlt]; exact hAll i hlt
        · rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt), hFNew]
          dsimp only [Fact.holds]; rw [hLhsKind]; exact hle
      · right; refine ⟨sp, Nat.lt_succ_self sp, ?_, ?_⟩
        · rw [hBNew]; intro i hi; rw [hFPrefix i hi]; exact hAll i hi
        · rw [hBNew]; dsimp only [Fact.holds]; rw [hRhsKind]; dsimp only [Fact.eval]
          rw [hConst, dotEval_neg ctx lhs.coeffs rhs.coeffs hLen hNeg]
          have h1 : 1 ≤ lhs.const + dotEval ctx lhs.coeffs := Int.lt_of_not_ge hle
          have h2 := Int.add_le_add_right h1 (-(lhs.const + dotEval ctx lhs.coeffs))
          rw [Int.add_right_neg, Int.neg_add, Int.add_comm 1,
            Int.add_right_comm (-lhs.const) (-dotEval ctx lhs.coeffs) 1] at h2
          exact h2
    · right; refine ⟨j, Nat.lt_succ_of_lt hj, ?_, ?_⟩
      · rw [hBPrefix j hj]; intro i hi
        have hlt : (bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩).savedN < nFacts := by
          rw [getD_eq_getElem_l bstack _ (Nat.lt_of_lt_of_le hj hwf.1)]; exact hwf.2.1 j hj
        rw [hFPrefix i (Nat.lt_trans hi hlt)]; exact hPre i hi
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
    dsimp only [Fact.eval]; rw [dotEval_zero_of_forall ctx f.coeffs hZero, Int.add_zero]
  dsimp only [Fact.holds] at h
  rcases hContra with ⟨hk0, hpos⟩ | ⟨hk1, hne⟩ | ⟨hk2, _, hndvd⟩
  · rw [hk0, heval] at h; exact Int.not_le_of_gt hpos h
  · rw [hk1, heval] at h; exact hne h
  · rw [hk2, heval] at h; exact hndvd h.2

/-- Rule 6b (`OP_UNSAT` at root `sp = 0`): Closes the entire refutation (`False`). -/
public theorem unsat_root_false (ctx : Context) (facts : List Fact) (nFacts : Nat)
    (bstack : List BranchFrame) (id : Nat) (hid : id < nFacts)
    (hinv : StackInv ctx facts nFacts bstack 0)
    (hContra : ¬ (facts.getD id ⟨99, 0, 0, []⟩).holds ctx) :
    False := by
  rcases hinv with hAll | ⟨j, hj, _, _⟩
  · exact hContra (hAll id hid)
  · exact absurd hj (Nat.not_lt_zero _)

/-- Rule 6c (`OP_UNSAT` with `sp > 0`): Pops the top branch frame `sp - 1` and installs its
saved `rhs` at `facts'[savedN]`, restoring `BStackWf` and `StackInv`. -/
public theorem unsat_pop_sound (ctx : Context) (facts facts' : List Fact) (nFacts : Nat)
    (bstack : List BranchFrame) (sp id : Nat)
    (hsp : 0 < sp) (hid : id < nFacts)
    (hwf : BStackWf nFacts bstack sp) (hinv : StackInv ctx facts nFacts bstack sp)
    (hContra : ¬ (facts.getD id ⟨99, 0, 0, []⟩).holds ctx)
    (hPrefix : ∀ i, i < (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN →
      facts'.getD i ⟨99, 0, 0, []⟩ = facts.getD i ⟨99, 0, 0, []⟩)
    (hNew : facts'.getD (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN ⟨99, 0, 0, []⟩ =
      (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).rhs) :
    let topN := (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN
    BStackWf (topN + 1) bstack (sp - 1) ∧ StackInv ctx facts' (topN + 1) bstack (sp - 1) := by
  dsimp only
  have hsp1 : sp - 1 < sp := Nat.sub_lt hsp (by decide)
  have htopLtB : sp - 1 < bstack.length := Nat.lt_of_lt_of_le hsp1 hwf.1
  have htopEq : (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN =
      (bstack[sp - 1]'htopLtB).savedN :=
    congrArg BranchFrame.savedN (getD_eq_getElem_l bstack _ htopLtB)
  refine ⟨⟨Nat.le_of_lt htopLtB, fun j hj => ?_, fun j₁ j₂ hj₁ hj₂ =>
      hwf.2.2 j₁ j₂ hj₁ (Nat.lt_trans hj₂ hsp1)⟩, ?_⟩
  · rw [htopEq]; exact Nat.lt_succ_of_lt (hwf.2.2 j (sp - 1) hj hsp1)
  · rcases hinv with hAll | ⟨j, hj, hPre, hRhs⟩
    · exact absurd (hAll id hid) hContra
    · by_cases htop : j = sp - 1
      · subst htop; left; intro i hi
        by_cases hlt : i < (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN
        · rw [hPrefix i hlt]; exact hPre i hlt
        · rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt), hNew]; exact hRhs
      · right
        have hjLt : j < sp - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hj) htop
        have hjN : (bstack.getD j ⟨0, ⟨99, 0, 0, []⟩⟩).savedN <
            (bstack.getD (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩).savedN := by
          rw [htopEq, getD_eq_getElem_l bstack _ (Nat.lt_of_lt_of_le hj hwf.1)]
          exact hwf.2.2 j (sp - 1) hjLt hsp1
        refine ⟨j, hjLt, fun i hi => ?_, hRhs⟩
        rw [hPrefix i (Nat.lt_trans hi hjN)]; exact hPre i hi

/-! ## 5. Sparse `LiaHyp` → Dense `Fact` Accumulation Bridge -/

/-- Accumulate sparse `(var, coeff)` terms into a dense coefficient vector of length `nVars`. -/
@[expose] public def accumTerms (cs : List Int) : List (Nat × Int) → List Int
  | [] => cs
  | (v, k) :: rest => accumTerms (cs.set v (cs.getD v 0 + k)) rest

private theorem accumTerms_eval (ctx : Context) (c : Int) :
    ∀ (cs : List Int) (ts : List (Nat × Int)),
      (∀ p ∈ ts, p.1 < cs.length) →
      c + dotEval ctx (accumTerms cs ts) = dotEval ctx cs + evalTermsList ctx c ts
  | cs, [], _ => Int.add_comm c (dotEval ctx cs)
  | cs, (v, k) :: rest, hbound => by
    have hv : v < cs.length := hbound (v, k) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < (cs.set v (cs.getD v 0 + k)).length := fun p hp =>
      (List.length_set ..).symm ▸ hbound p (List.mem_cons_of_mem _ hp)
    dsimp only [accumTerms, evalTermsList]
    rw [accumTerms_eval ctx c (cs.set v (cs.getD v 0 + k)) rest hrest,
      dotEval_set_add ctx cs v k hv, Int.add_assoc]

/-- Convert a valid `LiaHyp` to a dense `Fact` of width `nVars`. -/
@[expose] public def hypToFact (nVars : Nat) (h : LiaHyp) : Fact :=
  ⟨h.kind, Int.ofNat h.div, h.const, accumTerms (List.replicate nVars 0) h.terms⟩

private theorem hypToFact_eval (ctx : Context) (nVars : Nat) (h : LiaHyp)
    (hbound : ∀ p ∈ h.terms, p.1 < nVars) :
    (hypToFact nVars h).eval ctx = evalTermsList ctx h.const h.terms := by
  dsimp only [hypToFact, Fact.eval]
  rw [accumTerms_eval ctx h.const (List.replicate nVars 0) h.terms
    (fun p hp => (List.length_replicate ..).symm ▸ hbound p hp),
    dotEval_replicate_zero, Int.zero_add]

private theorem hypToFact_holds (ctx : Context) (nVars : Nat) (h : LiaHyp)
    (hkind : h.kind ≤ 2) (hdiv : h.kind = 2 → 0 < h.div)
    (hbound : ∀ p ∈ h.terms, p.1 < nVars) :
    h.holds ctx → (hypToFact nVars h).holds ctx := fun hh => by
  have heval := hypToFact_eval ctx nVars h hbound
  dsimp only [LiaHyp.holds] at hh; dsimp only [Fact.holds]; rw [heval]
  change if h.kind = 0 then _ else if h.kind = 1 then _ else if h.kind = 2 then _ else False
  match hk : h.kind with
  | 0 => rw [hk] at hh; exact hh
  | 1 => rw [hk] at hh; exact hh
  | 2 => rw [hk] at hh; exact ⟨Int.ofNat_lt.mpr (hdiv hk), hh⟩
  | n + 3 => exact absurd (Nat.le_trans (Nat.le_add_left 3 n) (hk ▸ hkind)) (by decide)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
