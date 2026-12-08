module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerKSpec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Functional Correctness & `ModuleOk` for Curve25519 5×51 (`FiatCrypto.Curve25519.Fe51Spec`)

Proves end-to-end `Func.spec` correctness (across all 4 aliasing layouts via `Spec.or`),
parametric `Fn.Wf`, and `fe51_moduleOk : ModuleOk fe51Env fe51Module` for all five
Positional-generated Curve25519 5×51 kernels (`fe51_mul`, `fe51_sqr`, `fe51_add`,
`fe51_sub`, `fe51_carry`), plus arbitrary-schedule `fe51_mulSched_correct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open LeanQbe.T Std.ExtHashMap
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Positional Evaluation, Limb Bounds & Specifications -/

/-- Radix-`2^51` value of a list of 64-bit limbs. -/
@[expose] public def fe51Eval : List (BitVec 64) → Nat
  | [] => 0
  | x :: rest => x.toNat + 2 ^ 51 * fe51Eval rest

/-- Tight per-limb bound (`∀ x ∈ xs, x ≤ 2^51`, matching `fiat_25519_tight_field_element`). -/
@[expose] public def Fe51Tight (xs : List (BitVec 64)) : Prop :=
  ∀ x ∈ xs, x.toNat ≤ fe51TightHi

/-- Loose per-limb bound (`∀ x ∈ xs, x ≤ 3 * 2^51`, matching `fiat_25519_loose_field_element`). -/
@[expose] public def Fe51Loose (xs : List (BitVec 64)) : Prop :=
  ∀ x ∈ xs, x.toNat ≤ fe51LooseHi

/-- Four-layout spec for `fe51_mul` (`loose × loose → tight`, mod `2^255 - 19`). -/
@[expose] public def fe51MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 5
    (fun as bs => Fe51Loose as ∧ Fe51Loose bs)
    (fun as bs rs => fe51Eval rs % fe51P = (fe51Eval as * fe51Eval bs) % fe51P ∧ Fe51Tight rs)

/-- Two-layout spec for `fe51_sqr` (`loose → tight`, mod `2^255 - 19`). -/
@[expose] public def fe51SqrSpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 5
    Fe51Loose
    (fun as rs => fe51Eval rs % fe51P = (fe51Eval as * fe51Eval as) % fe51P ∧ Fe51Tight rs)

/-- Four-layout spec for `fe51_add` (`tight × tight → loose`, exact & mod `2^255 - 19`). -/
@[expose] public def fe51AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 5
    (fun as bs => Fe51Tight as ∧ Fe51Tight bs)
    (fun as bs rs =>
      fe51Eval rs = fe51Eval as + fe51Eval bs ∧
      fe51Eval rs % fe51P = (fe51Eval as + fe51Eval bs) % fe51P ∧ Fe51Loose rs)

/-- Four-layout spec for `fe51_sub` (`tight × tight → loose`, mod `2^255 - 19`). -/
@[expose] public def fe51SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 5
    (fun as bs => Fe51Tight as ∧ Fe51Tight bs)
    (fun as bs rs =>
      (fe51Eval rs : Int) % (fe51P : Int) =
        ((fe51Eval as : Int) - (fe51Eval bs : Int)) % (fe51P : Int) ∧
      Fe51Loose rs)

/-- Two-layout spec for `fe51_carry` (`loose → tight`, mod `2^255 - 19`). -/
@[expose] public def fe51CarrySpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 5
    Fe51Loose
    (fun as rs => fe51Eval rs % fe51P = fe51Eval as % fe51P ∧ Fe51Tight rs)

/-- Module contract environment for `fe51Module`. -/
@[expose] public def fe51Env : Env
  | "fe51_mul",   [.bits 64, .bits 64, .bits 64], [] => fe51MulSpec
  | "fe51_sqr",   [.bits 64, .bits 64],           [] => fe51SqrSpec
  | "fe51_add",   [.bits 64, .bits 64, .bits 64], [] => fe51AddSpec
  | "fe51_sub",   [.bits 64, .bits 64, .bits 64], [] => fe51SubSpec
  | "fe51_carry", [.bits 64, .bits 64],           [] => fe51CarrySpec
  | _, _, _ => fun _ _ _ _ => False

/-! ## 2. Weight Properties & Computable Output-Bound Checks -/

public theorem fe51WtProps : Positional.WeightProps fe51Wt where
  weight_0 := rfl
  weight_pos _ := Nat.pow_pos (by decide)
  weight_multiples i := by
    simp only [fe51Wt]
    rw [show 51 * (i + 1) = 51 * i + 51 by omega, Nat.pow_add]
    exact Nat.mul_mod_right _ _
  weight_divides i := by
    simp only [fe51Wt]
    rw [show 51 * (i + 1) = 51 * i + 51 by omega, Nat.pow_add,
      Nat.mul_div_right _ (Nat.pow_pos (by decide))]
    exact Nat.pow_pos (by decide)

private theorem fe51Mod_eq : ((fe51S : Int) - (Assoc.evalC fe51C : Int)) = (fe51P : Int) := by
  decide

private theorem fe51Balance_mod (ρ : Nat → Nat) :
    Positional.eval ρ fe51Wt 5 fe51Balance % ((fe51S : Int) - (Assoc.evalC fe51C : Int)) = 0 := by
  have h : Positional.eval ρ fe51Wt 5 fe51Balance = 2 * (fe51P : Int) := by
    change (fe51Wt 0 : Int) * (0xfffffffffffda : Nat) +
      ((fe51Wt 1 : Int) * (0xffffffffffffe : Nat) +
      ((fe51Wt 2 : Int) * (0xffffffffffffe : Nat) +
      ((fe51Wt 3 : Int) * (0xffffffffffffe : Nat) +
      ((fe51Wt 4 : Int) * (0xffffffffffffe : Nat) + 0)))) = 2 * (fe51P : Int)
    decide
  rw [h, fe51Mod_eq, Int.mul_emod_left]

/-- Computable gate checking that every expression in `es` has interval upper bound `≤ hiMax`. -/
@[expose] public def checkExprsBound (B : Nat → Nat × Nat) (es : List E) (hiMax : Nat) : Bool :=
  es.all fun e =>
    match e.rng B with
    | some (_, hi) => decide (hi ≤ hiMax)
    | none => false

private theorem checkExprsBound_ok {B : Nat → Nat × Nat} {es : List E} {hiMax : Nat}
    (h : checkExprsBound B es hiMax = true) (h64 : hiMax < W64) :
    ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi ≤ hiMax ∧ hi < W64 := by
  intro e he
  unfold checkExprsBound at h
  rw [List.all_eq_true] at h
  have he' := h e he
  cases hr : e.rng B with
  | none => rw [hr] at he'; cases he'
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [hr] at he'
    have hle : hi ≤ hiMax := of_decide_eq_true he'
    exact ⟨lo, hi, rfl, hle, Nat.lt_of_le_of_lt hle h64⟩

public theorem fe51MulExprs_bounds :
    checkExprsBound fe51BinLooseB fe51MulExprs fe51TightHi = true := by t_kernel_rfl
public theorem fe51SqrExprs_bounds :
    checkExprsBound fe51UnaryLooseB fe51SqrExprs fe51TightHi = true := by t_kernel_rfl
public theorem fe51AddExprs_bounds :
    checkExprsBound fe51BinTightB fe51AddExprs fe51LooseHi = true := by t_kernel_rfl
public theorem fe51SubExprs_bounds :
    checkExprsBound fe51BinTightB fe51SubExprs fe51LooseHi = true := by t_kernel_rfl
public theorem fe51CarryExprs_bounds :
    checkExprsBound fe51UnaryLooseB fe51CarryExprs fe51TightHi = true := by t_kernel_rfl

private theorem fe51MulExprs_len : fe51MulExprs.length = 5 := by t_kernel_rfl
private theorem fe51SqrExprs_len : fe51SqrExprs.length = 5 := by t_kernel_rfl
private theorem fe51AddExprs_len : fe51AddExprs.length = 5 := by t_kernel_rfl
private theorem fe51SubExprs_len : fe51SubExprs.length = 5 := by t_kernel_rfl
private theorem fe51CarryExprs_len : fe51CarryExprs.length = 5 := by t_kernel_rfl

/-! ## 3. Valuation Bridges (`fe51Eval` ↔ `Positional.eval`) -/

private theorem fe51Eval_eq_5 (x0 x1 x2 x3 x4 : BitVec 64) :
    fe51Eval [x0, x1, x2, x3, x4] =
      x0.toNat + 2 ^ 51 * x1.toNat + 2 ^ 102 * x2.toNat +
      2 ^ 153 * x3.toNat + 2 ^ 204 * x4.toNat := by
  simp only [fe51Eval]
  have h1 : 2 ^ 51 * 2 ^ 51 = 2 ^ 102 := by decide
  have h2 : 2 ^ 51 * (2 ^ 51 * 2 ^ 51) = 2 ^ 153 := by decide
  have h3 : 2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51)) = 2 ^ 204 := by decide
  grind

private theorem list5_eq {α : Type} {xs : List α} (h : xs.length = 5) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, rfl⟩

private theorem fe51Eval_eq_posEval (ρ : Nat → Nat) (rs : List (BitVec 64)) (es : List E)
    (hrs : rs.length = 5) (hes : es.length = 5)
    (hmatch : ∀ (i : Nat) (hi : i < 5), (rs[i]'(hrs ▸ hi)).toNat = es[i].eval ρ) :
    (fe51Eval rs : Int) = Positional.eval ρ fe51Wt 5 es := by
  obtain ⟨r0, r1, r2, r3, r4, rfl⟩ := list5_eq hrs
  obtain ⟨e0, e1, e2, e3, e4, rfl⟩ := list5_eq hes
  have h0 : (r0.toNat : Int) = e0.eval ρ := hmatch 0 (by decide)
  have h1 : (r1.toNat : Int) = e1.eval ρ := hmatch 1 (by decide)
  have h2 : (r2.toNat : Int) = e2.eval ρ := hmatch 2 (by decide)
  have h3 : (r3.toNat : Int) = e3.eval ρ := hmatch 3 (by decide)
  have h4 : (r4.toNat : Int) = e4.eval ρ := hmatch 4 (by decide)
  rw [fe51Eval_eq_5]
  have hpos : Positional.eval ρ fe51Wt 5 [e0, e1, e2, e3, e4] =
      (fe51Wt 0 : Int) * e0.eval ρ + ((fe51Wt 1 : Int) * e1.eval ρ +
      ((fe51Wt 2 : Int) * e2.eval ρ + ((fe51Wt 3 : Int) * e3.eval ρ +
      ((fe51Wt 4 : Int) * e4.eval ρ + 0)))) := rfl
  have hw0 : fe51Wt 0 = 1 := rfl
  have hw1 : fe51Wt 1 = 2 ^ 51 := rfl
  have hw2 : fe51Wt 2 = 2 ^ 102 := rfl
  have hw3 : fe51Wt 3 = 2 ^ 153 := rfl
  have hw4 : fe51Wt 4 = 2 ^ 204 := rfl
  rw [hpos, hw0, hw1, hw2, hw3, hw4, ← h0, ← h1, ← h2, ← h3, ← h4]
  simp only [Int.natCast_add, Int.natCast_mul]
  grind

private def mkBinEnv (as bs : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 5 then (as[i]?.getD 0#64).toNat
  else if i < 10 then (bs[i - 5]?.getD 0#64).toNat
  else 0

private def mkUnaryEnv (as : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 5 then (as[i]?.getD 0#64).toNat else 0

private theorem fe51Eval_varsA_bin (as bs : List (BitVec 64)) (has : as.length = 5) :
    (fe51Eval as : Int) = Positional.eval (mkBinEnv as bs) fe51Wt 5 fe51VarsA := by
  refine fe51Eval_eq_posEval (mkBinEnv as bs) as fe51VarsA has rfl fun i hi => ?_
  have hlt : i < as.length := has ▸ hi
  have hge : as[i]? = some (as[i]'hlt) := List.getElem?_eq_getElem hlt
  have hvar : fe51VarsA[i]'(by simp [fe51VarsA]; omega) = E.var i := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hvar]
  simp [E.eval, mkBinEnv, hi, hge]

private theorem fe51Eval_varsB_bin (as bs : List (BitVec 64)) (hbs : bs.length = 5) :
    (fe51Eval bs : Int) = Positional.eval (mkBinEnv as bs) fe51Wt 5 fe51VarsB := by
  refine fe51Eval_eq_posEval (mkBinEnv as bs) bs fe51VarsB hbs rfl fun i hi => ?_
  have hlt : i < bs.length := hbs ▸ hi
  have hge : bs[i]? = some (bs[i]'hlt) := List.getElem?_eq_getElem hlt
  have hvar : fe51VarsB[i]'(by simp [fe51VarsB]; omega) = E.var (5 + i) := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hvar]
  have hnot5 : ¬ (5 + i < 5) := by omega
  have hlt10 : 5 + i < 10 := by omega
  have hsub : 5 + i - 5 = i := by omega
  simp [E.eval, mkBinEnv, hnot5, hlt10, hsub, hge]

private theorem fe51Eval_varsA_unary (as : List (BitVec 64)) (has : as.length = 5) :
    (fe51Eval as : Int) = Positional.eval (mkUnaryEnv as) fe51Wt 5 fe51VarsA := by
  refine fe51Eval_eq_posEval (mkUnaryEnv as) as fe51VarsA has rfl fun i hi => ?_
  have hlt : i < as.length := has ▸ hi
  have hge : as[i]? = some (as[i]'hlt) := List.getElem?_eq_getElem hlt
  have hvar : fe51VarsA[i]'(by simp [fe51VarsA]; omega) = E.var i := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hvar]
  simp [E.eval, mkUnaryEnv, hi, hge]

/-! ## 4. Generic Lowering-to-Spec Bridges for Binary & Unary 5×51 Kernels -/

private theorem binInputsAt {inHi : Nat} (_hin64 : inHi < W64)
    {pa pb : BitVec 64} {as bs : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 5) (hbs : bs.length = 5)
    (hpa : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi)))
    (hpb : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pb + BitVec.ofNat 64 (8 * i)) = some (bs[i]'(hbs ▸ hi))) :
    InputsAt (fun i => if i < 10 then (0, inHi) else (0, W64))
      (fe51BinIns (V := Val) pa pb) (mkBinEnv as bs) m := by
  intro i _ hlt
  have hi10 : i < 10 := by
    by_cases h : i < 10
    · exact h
    · simp only [h, ↓reduceIte] at hlt; omega
  by_cases hi5 : i < 5
  · have hget : (fe51BinIns (V := Val) pa pb)[i]? = some (pa, i) := by
      match i, hi5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    refine ⟨pa, i, hget, ?_⟩
    have hge : as[i]? = some (as[i]'(has ▸ hi5)) := List.getElem?_eq_getElem (has ▸ hi5)
    have hbv : BitVec.ofNat 64 (mkBinEnv as bs i) = as[i]'(has ▸ hi5) := by
      simp only [mkBinEnv, hi5, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]
    exact hpa i hi5
  · have hj5 : i - 5 < 5 := by omega
    have hget : (fe51BinIns (V := Val) pa pb)[i]? = some (pb, i - 5) := by
      match i, hi5, hi10 with | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => rfl
    refine ⟨pb, i - 5, hget, ?_⟩
    have hge : bs[i - 5]? = some (bs[i - 5]'(hbs ▸ hj5)) := List.getElem?_eq_getElem (hbs ▸ hj5)
    have hbv : BitVec.ofNat 64 (mkBinEnv as bs i) = bs[i - 5]'(hbs ▸ hj5) := by
      simp only [mkBinEnv, hi5, hi10, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]
    exact hpb (i - 5) hj5

private theorem unaryInputsAt {inHi : Nat} (_hin64 : inHi < W64)
    {pa : BitVec 64} {as : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 5)
    (hpa : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi))) :
    InputsAt (fun i => if i < 5 then (0, inHi) else (0, W64))
      (fe51UnaryIns (V := Val) pa) (mkUnaryEnv as) m := by
  intro i _ hlt
  have hi5 : i < 5 := by
    by_cases h : i < 5
    · exact h
    · simp only [h, ↓reduceIte] at hlt; omega
  have hget : (fe51UnaryIns (V := Val) pa)[i]? = some (pa, i) := by
    match i, hi5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  refine ⟨pa, i, hget, ?_⟩
  have hge : as[i]? = some (as[i]'(has ▸ hi5)) := List.getElem?_eq_getElem (has ▸ hi5)
  have hbv : BitVec.ofNat 64 (mkUnaryEnv as i) = as[i]'(has ▸ hi5) := by
    simp only [mkUnaryEnv, hi5, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [hbv]
  exact hpa i hi5

private theorem binBoundsOk {inHi : Nat} {as bs : List (BitVec 64)}
    (has : as.length = 5) (hbs : bs.length = 5)
    (ha : ∀ x ∈ as, x.toNat ≤ inHi) (hb : ∀ x ∈ bs, x.toNat ≤ inHi) :
    ∀ i, ((if i < 10 then (0, inHi) else (0, W64)).1 ≤ mkBinEnv as bs i) ∧
         (mkBinEnv as bs i ≤ (if i < 10 then (0, inHi) else (0, W64)).2) := by
  intro i
  by_cases hi5 : i < 5
  · have hi10 : i < 10 := by omega
    have hlt : i < as.length := has ▸ hi5
    have hge : as[i]? = some (as[i]'hlt) := List.getElem?_eq_getElem hlt
    simp only [hi10, hi5, ↓reduceIte, mkBinEnv, hge, Option.getD_some]
    exact ⟨Nat.zero_le _, ha _ (List.getElem_mem hlt)⟩
  · by_cases hi10 : i < 10
    · have hj5 : i - 5 < bs.length := by omega
      have hge : bs[i - 5]? = some (bs[i - 5]'hj5) := List.getElem?_eq_getElem hj5
      simp only [hi10, hi5, ↓reduceIte, mkBinEnv, hge, Option.getD_some]
      exact ⟨Nat.zero_le _, hb _ (List.getElem_mem hj5)⟩
    · simp only [hi10, hi5, ↓reduceIte, mkBinEnv]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem unaryBoundsOk {inHi : Nat} {as : List (BitVec 64)}
    (has : as.length = 5) (ha : ∀ x ∈ as, x.toNat ≤ inHi) :
    ∀ i, ((if i < 5 then (0, inHi) else (0, W64)).1 ≤ mkUnaryEnv as i) ∧
         (mkUnaryEnv as i ≤ (if i < 5 then (0, inHi) else (0, W64)).2) := by
  intro i
  by_cases hi5 : i < 5
  · have hlt : i < as.length := has ▸ hi5
    have hge : as[i]? = some (as[i]'hlt) := List.getElem?_eq_getElem hlt
    simp only [hi5, ↓reduceIte, mkUnaryEnv, hge, Option.getD_some]
    exact ⟨Nat.zero_le _, ha _ (List.getElem_mem hlt)⟩
  · simp only [hi5, ↓reduceIte, mkUnaryEnv]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem eval_lowerBinCore {Γ : Env} {B : Nat → Nat × Nat} {inHi outHi : Nat}
    {es : List E} {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hBdef : B = fun i => if i < 10 then (0, inHi) else (0, W64))
    (hin64 : inHi < W64) (hout64 : outHi < W64)
    (hesLen : es.length = 5)
    (hchk : checkExprsBound B es outHi = true)
    (hrel : ∀ (as bs rs : List (BitVec 64)), as.length = 5 → bs.length = 5 → rs.length = 5 →
      (fe51Eval rs : Int) = Positional.eval (mkBinEnv as bs) fe51Wt 5 es →
      (∀ x ∈ rs, x.toNat ≤ outHi) → Rel as bs rs) :
    ∀ args m Q X,
      binAllLayoutsSpec 5
        (fun as bs => (∀ x ∈ as, x.toNat ≤ inHi) ∧ (∀ x ∈ bs, x.toNat ≤ inHi)) Rel args m Q X →
      Func.wp Γ (mkBinLowerFn B es) args m Q X := by
  subst hBdef
  let B := fun i => if i < 10 then (0, inHi) else (0, W64)
  have hcs_full := checkExprsBound_ok (B := B) hchk hout64
  have hcs : ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64 :=
    fun e he => let ⟨lo, hi, hr, _, h64⟩ := hcs_full e he; ⟨lo, hi, hr, h64⟩
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB := binBoundsOk has hbs ha hb
  have hin := binInputsAt hin64 has hbs hpa hpb
  dsimp only [Func.wp, mkBinLowerFn]
  refine lowerListK_spec (B := B) hB hcs hin (CacheOk.nil B _) fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, hesLen]
  have hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrsLen ▸ hi)).toNat = es[i].eval (mkBinEnv as bs) := by
    intro i hi
    have hsi := hslots i (hesLen.symm ▸ hi)
    simpa [rs] using hsi.2.2
  have heval : (fe51Eval rs : Int) = Positional.eval (mkBinEnv as bs) fe51Wt 5 es :=
    fe51Eval_eq_posEval (mkBinEnv as bs) rs es hrsLen hesLen hmatch
  have hbounds : ∀ x ∈ rs, x.toNat ≤ outHi := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi5 : i < 5 := by omega
    have hmi := hmatch i hi5
    obtain ⟨lo, hi', hr, hle, _⟩ := hcs_full (es[i]'(hesLen.symm ▸ hi5)) (List.getElem_mem _)
    have hsnd := E.rng_sound hB hr
    omega
  exact hQ rs m' hrsLen (hrel as bs rs has hbs hrsLen heval hbounds) hm'

private theorem eval_lowerUnaryCore {Γ : Env} {B : Nat → Nat × Nat} {inHi outHi : Nat}
    {es : List E} {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hBdef : B = fun i => if i < 5 then (0, inHi) else (0, W64))
    (hin64 : inHi < W64) (hout64 : outHi < W64)
    (hesLen : es.length = 5)
    (hchk : checkExprsBound B es outHi = true)
    (hrel : ∀ (as rs : List (BitVec 64)), as.length = 5 → rs.length = 5 →
      (fe51Eval rs : Int) = Positional.eval (mkUnaryEnv as) fe51Wt 5 es →
      (∀ x ∈ rs, x.toNat ≤ outHi) → Rel as rs) :
    ∀ args m Q X,
      unaryAllLayoutsSpec 5 (fun as => ∀ x ∈ as, x.toNat ≤ inHi) Rel args m Q X →
      Func.wp Γ (mkUnaryLowerFn B es) args m Q X := by
  subst hBdef
  let B := fun i => if i < 5 then (0, inHi) else (0, W64)
  have hcs_full := checkExprsBound_ok (B := B) hchk hout64
  have hcs : ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64 :=
    fun e he => let ⟨lo, hi, hr, _, h64⟩ := hcs_full e he; ⟨lo, hi, hr, h64⟩
  refine unaryAllLayouts_prove fun out pa as out0 Rout m Q X has hout0 ha hpa hm hQ => ?_
  have hB := unaryBoundsOk has ha
  have hin := unaryInputsAt hin64 has hpa
  dsimp only [Func.wp, mkUnaryLowerFn]
  refine lowerListK_spec (B := B) hB hcs hin (CacheOk.nil B _) fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, hesLen]
  have hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrsLen ▸ hi)).toNat = es[i].eval (mkUnaryEnv as) := by
    intro i hi
    have hsi := hslots i (hesLen.symm ▸ hi)
    simpa [rs] using hsi.2.2
  have heval : (fe51Eval rs : Int) = Positional.eval (mkUnaryEnv as) fe51Wt 5 es :=
    fe51Eval_eq_posEval (mkUnaryEnv as) rs es hrsLen hesLen hmatch
  have hbounds : ∀ x ∈ rs, x.toNat ≤ outHi := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi5 : i < 5 := by omega
    have hmi := hmatch i hi5
    obtain ⟨lo, hi', hr, hle, _⟩ := hcs_full (es[i]'(hesLen.symm ▸ hi5)) (List.getElem_mem _)
    have hsnd := E.rng_sound hB hr
    omega
  exact hQ rs m' hrsLen (hrel as rs has hrsLen heval hbounds) hm'

/-! ## 5. Normative Correctness Theorems (`fe51_*_correct`) -/

private theorem nat_mod_eq_of_int_mod_eq {a b p : Nat}
    (h : (a : Int) % (p : Int) = (b : Int) % (p : Int)) : a % p = b % p := by
  have h' : ((a % p : Nat) : Int) = ((b % p : Nat) : Int) := by
    simpa [Int.natCast_emod] using h
  exact Int.ofNat.inj h'

/-- Normative functional correctness of `fe51Mul` across all four aliasing layouts. -/
public theorem fe51_mul_correct (Γ : Env) :
    ∀ args m Q X, fe51MulSpec args m Q X → Func.spec Γ fe51Mul args m Q X := by
  unfold Func.spec fe51Mul
  refine eval_lowerBinCore rfl (by decide) (by decide) fe51MulExprs_len fe51MulExprs_bounds ?_
  intro as bs rs has hbs _ heval hbounds
  refine ⟨nat_mod_eq_of_int_mod_eq ?_, hbounds⟩
  rw [heval, ← fe51Mod_eq]
  dsimp only [fe51MulExprs, fe51N]
  rw [Positional.eval_chained_carries _ fe51Wt fe51WtProps 5 fe51S fe51C _ fe51Chain
    (by decide) (by decide)]
  rw [Positional.eval_mulmod _ fe51Wt fe51WtProps fe51S fe51C 5 fe51VarsA fe51VarsB (by decide)]
  rw [← fe51Eval_varsA_bin as bs has, ← fe51Eval_varsB_bin as bs hbs, fe51Mod_eq]
  push_cast
  rfl

/-- Arbitrary-schedule correctness of `fe51MulSched` (holds for any `order`, `swap`, `reload`). -/
public theorem fe51_mulSched_correct (Γ : Env) (order swap : List Nat) (reload : Bool) :
    ∀ args m Q X, fe51MulSpec args m Q X →
      Func.spec Γ (fe51MulSched order swap reload) args m Q X := by
  have hcs_full := checkExprsBound_ok fe51MulExprs_bounds (by decide)
  have hcs : ∀ e ∈ fe51MulExprs, ∃ lo hi, e.rng fe51BinLooseB = some (lo, hi) ∧ hi < W64 :=
    fun e he => let ⟨lo, hi, hr, _, h64⟩ := hcs_full e he; ⟨lo, hi, hr, h64⟩
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB := binBoundsOk has hbs ha hb
  have hin := binInputsAt (inHi := fe51LooseHi) (by decide) has hbs hpa hpb
  dsimp only [Func.spec, Func.wp, fe51MulSched]
  refine lowerListSchedK_spec order swap reload hB hcs hin (CacheOk.nil _ _)
    fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, fe51MulExprs_len]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, fe51MulExprs_len]
  have hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrsLen ▸ hi)).toNat = fe51MulExprs[i].eval (mkBinEnv as bs) := by
    intro i hi
    have hsi := hslots i (fe51MulExprs_len.symm ▸ hi)
    simp only [rs, List.getElem_map]
    exact hsi.2.2
  have heval : (fe51Eval rs : Int) = Positional.eval (mkBinEnv as bs) fe51Wt 5 fe51MulExprs :=
    fe51Eval_eq_posEval (mkBinEnv as bs) rs fe51MulExprs hrsLen fe51MulExprs_len hmatch
  have hbounds : Fe51Tight rs := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi5 : i < 5 := by omega
    have hmi := hmatch i hi5
    obtain ⟨lo, hi', hr, hle, _⟩ := hcs_full (fe51MulExprs[i]'(fe51MulExprs_len.symm ▸ hi5))
      (List.getElem_mem _)
    have hsnd := E.rng_sound hB hr
    omega
  refine hQ rs m' hrsLen ⟨nat_mod_eq_of_int_mod_eq ?_, hbounds⟩ hm'
  rw [heval, ← fe51Mod_eq]
  dsimp only [fe51MulExprs, fe51N]
  rw [Positional.eval_chained_carries _ fe51Wt fe51WtProps 5 fe51S fe51C _ fe51Chain
    (by decide) (by decide)]
  rw [Positional.eval_mulmod _ fe51Wt fe51WtProps fe51S fe51C 5 fe51VarsA fe51VarsB (by decide)]
  rw [← fe51Eval_varsA_bin as bs has, ← fe51Eval_varsB_bin as bs hbs, fe51Mod_eq]
  push_cast
  rfl

/-- Normative functional correctness of `fe51Sqr` across both aliasing layouts. -/
public theorem fe51_sqr_correct (Γ : Env) :
    ∀ args m Q X, fe51SqrSpec args m Q X → Func.spec Γ fe51Sqr args m Q X := by
  unfold Func.spec fe51Sqr
  refine eval_lowerUnaryCore rfl (by decide) (by decide) fe51SqrExprs_len fe51SqrExprs_bounds ?_
  intro as rs has _ heval hbounds
  refine ⟨nat_mod_eq_of_int_mod_eq ?_, hbounds⟩
  rw [heval, ← fe51Mod_eq]
  dsimp only [fe51SqrExprs, fe51N]
  rw [Positional.eval_chained_carries _ fe51Wt fe51WtProps 5 fe51S fe51C _ fe51Chain
    (by decide) (by decide)]
  rw [Positional.eval_squaremod _ fe51Wt fe51WtProps fe51S fe51C 5 fe51VarsA (by decide)]
  rw [← fe51Eval_varsA_unary as has, fe51Mod_eq]
  push_cast
  rfl

/-- Normative functional correctness of `fe51Add` across all four aliasing layouts. -/
public theorem fe51_add_correct (Γ : Env) :
    ∀ args m Q X, fe51AddSpec args m Q X → Func.spec Γ fe51Add args m Q X := by
  unfold Func.spec fe51Add
  refine eval_lowerBinCore rfl (by decide) (by decide) fe51AddExprs_len fe51AddExprs_bounds ?_
  intro as bs rs has hbs _ heval hbounds
  have hexact : fe51Eval rs = fe51Eval as + fe51Eval bs := by
    have h := heval
    dsimp only [fe51AddExprs, fe51N] at h
    rw [Positional.eval_add _ fe51Wt fe51WtProps 5 fe51VarsA fe51VarsB,
      ← fe51Eval_varsA_bin as bs has, ← fe51Eval_varsB_bin as bs hbs] at h
    exact Int.ofNat.inj (by simpa using h)
  exact ⟨hexact, by rw [hexact], hbounds⟩

/-- Normative functional correctness of `fe51Sub` across all four aliasing layouts. -/
public theorem fe51_sub_correct (Γ : Env) :
    ∀ args m Q X, fe51SubSpec args m Q X → Func.spec Γ fe51Sub args m Q X := by
  unfold Func.spec fe51Sub
  refine eval_lowerBinCore rfl (by decide) (by decide) fe51SubExprs_len fe51SubExprs_bounds ?_
  intro as bs rs has hbs _ heval hbounds
  refine ⟨?_, hbounds⟩
  rw [heval, ← fe51Mod_eq]
  dsimp only [fe51SubExprs, fe51N]
  rw [Positional.eval_sub _ fe51Wt fe51WtProps 5 fe51S fe51C fe51Balance fe51VarsA fe51VarsB
    rfl (fe51Balance_mod _)]
  rw [← fe51Eval_varsA_bin as bs has, ← fe51Eval_varsB_bin as bs hbs, fe51Mod_eq]

/-- Normative functional correctness of `fe51Carry` across both aliasing layouts. -/
public theorem fe51_carry_correct (Γ : Env) :
    ∀ args m Q X, fe51CarrySpec args m Q X → Func.spec Γ fe51Carry args m Q X := by
  unfold Func.spec fe51Carry
  refine eval_lowerUnaryCore rfl (by decide) (by decide) fe51CarryExprs_len fe51CarryExprs_bounds ?_
  intro as rs has _ heval hbounds
  refine ⟨nat_mod_eq_of_int_mod_eq ?_, hbounds⟩
  rw [heval, ← fe51Mod_eq]
  dsimp only [fe51CarryExprs, fe51N]
  rw [Positional.eval_chained_carries _ fe51Wt fe51WtProps 5 fe51S fe51C _ fe51Chain
    (by decide) (by decide)]
  rw [← fe51Eval_varsA_unary as has, fe51Mod_eq]

/-! ## 6. Parametric `Fn.Wf` & `fe51_moduleOk` -/

private theorem binInsRel {V₁ V₂ : Ty → Type} {out₁ pa₁ pb₁ : V₁ i64} {out₂ pa₂ pb₂ : V₂ i64} :
    InsRel (Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()))
      (fe51BinIns pa₁ pb₁) (fe51BinIns pa₂ pb₂) := by
  refine ⟨rfl, fun i => ?_⟩
  have hpa : ⟨i64, pa₁, pa₂⟩ ∈
      Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()) :=
    List.Mem.tail _ (List.Mem.head _)
  have hpb : ⟨i64, pb₁, pb₂⟩ ∈
      Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()) :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  match i with
  | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, hpa⟩
  | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl, hpb⟩
  | _ + 10 => trivial

private theorem unaryInsRel {V₁ V₂ : Ty → Type} {out₁ pa₁ : V₁ i64} {out₂ pa₂ : V₂ i64} :
    InsRel (Tup.zip (as := [i64, i64]) (out₁, pa₁, ()) (out₂, pa₂, ()))
      (fe51UnaryIns pa₁) (fe51UnaryIns pa₂) := by
  refine ⟨rfl, fun i => ?_⟩
  have hpa : ⟨i64, pa₁, pa₂⟩ ∈
      Tup.zip (as := [i64, i64]) (out₁, pa₁, ()) (out₂, pa₂, ()) :=
    List.Mem.tail _ (List.Mem.head _)
  match i with
  | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, hpa⟩
  | _ + 5 => trivial

private theorem binLowerFn_wf (B : Nat → Nat × Nat) (es : List E) :
    Func.Wf (mkBinLowerFn B es) := by
  intro V₁ V₂ L₁ L₂ ⟨out₁, pa₁, pb₁, ⟨⟩⟩ ⟨out₂, pa₂, pb₂, ⟨⟩⟩
  refine lowerListK_wf es binInsRel .nil fun G' ss₁ ss₂ _ _ hsub hss _ => ?_
  refine storeArgsK_wf (hsub _ (List.Mem.head _)) ?_ (fun _ _ => .ret .nil)
  exact slotListRel_loArg hss .nil (fun ha hr => .cons ha hr)

private theorem unaryLowerFn_wf (B : Nat → Nat × Nat) (es : List E) :
    Func.Wf (mkUnaryLowerFn B es) := by
  intro V₁ V₂ L₁ L₂ ⟨out₁, pa₁, ⟨⟩⟩ ⟨out₂, pa₂, ⟨⟩⟩
  refine lowerListK_wf es unaryInsRel .nil fun G' ss₁ ss₂ _ _ hsub hss _ => ?_
  refine storeArgsK_wf (hsub _ (List.Mem.head _)) ?_ (fun _ _ => .ret .nil)
  exact slotListRel_loArg hss .nil (fun ha hr => .cons ha hr)

public theorem fe51Mul_wf : Fn.Wf fe51MulFn := by
  unfold Fn.Wf fe51MulFn fe51Mul; exact binLowerFn_wf fe51BinLooseB fe51MulExprs
public theorem fe51Sqr_wf : Fn.Wf fe51SqrFn := by
  unfold Fn.Wf fe51SqrFn fe51Sqr; exact unaryLowerFn_wf fe51UnaryLooseB fe51SqrExprs
public theorem fe51Add_wf : Fn.Wf fe51AddFn := by
  unfold Fn.Wf fe51AddFn fe51Add; exact binLowerFn_wf fe51BinTightB fe51AddExprs
public theorem fe51Sub_wf : Fn.Wf fe51SubFn := by
  unfold Fn.Wf fe51SubFn fe51Sub; exact binLowerFn_wf fe51BinTightB fe51SubExprs
public theorem fe51Carry_wf : Fn.Wf fe51CarryFn := by
  unfold Fn.Wf fe51CarryFn fe51Carry; exact unaryLowerFn_wf fe51UnaryLooseB fe51CarryExprs

private theorem fe51Module_acyclic : fe51Module.checkAcyclic = true := by t_kernel_rfl

/-- Normative closed `ModuleOk` certificate for all 5 Curve25519 5×51 kernels (`<= std3`). -/
public theorem fe51_moduleOk : ModuleOk fe51Env fe51Module :=
  Module.moduleOk_of_checkAcyclic fe51Module_acyclic
    (fun _ h => by
      simp only [fe51Module, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe51Mul_wf
      · exact fe51Sqr_wf
      · exact fe51Add_wf
      · exact fe51Sub_wf
      · exact fe51Carry_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe51Module, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe51_mul_correct fe51Env xs m Q X hc
      · exact fe51_sqr_correct fe51Env xs m Q X hc
      · exact fe51_add_correct fe51Env xs m Q X hc
      · exact fe51_sub_correct fe51Env xs m Q X hc
      · exact fe51_carry_correct fe51Env xs m Q X hc)

end LeanQbe.T.Examples.FiatCrypto.Curve25519
