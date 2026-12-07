module

public import LeanQbe.T.Module
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Spec
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerKSpec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Functional Correctness, `ModuleOk`, & DOIT Constant-Time for Poly1305 3×44 (`Fe44Spec`)

Proves end-to-end `<= std3` verification for all five `Core.LowerK`-lowered Poly1305 `3×44`
(`44/43/43`, `p = 2^130 - 5`) kernels (`fe44_mul`, `fe44_sqr`, `fe44_add`, `fe44_sub`,
`fe44_carry`) plus arbitrary schedule `fe44MulSched`:
1. Limb-exact equality with `Poly1305.Fe44Math`, modular correctness mod `p_poly1305`, and exact
   per-limb bounds (`Fe44CarryOut`, `Fe44Tight`, `Fe44Loose`) across all 4 binary / 2 unary
   aliasing layouts (`Spec.or`).
2. Parametric `Fn.Wf` and closed `fe44_moduleOk : ModuleOk fe44Env fe44Module`.
3. `ObsSem.ct` DOIT constant-time contracts (`Func.IsCT`), 2-run trace noninterference
   (`Func.ct_noninterference`), and static `fnIsDoitSafe` checks (`by t_kernel_rfl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Poly1305

open LeanQbe.T LeanQbe.T.SemExt Std.ExtHashMap
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Secp256k1

/-! ## 1. `BitVec 64` Limb View, Per-Limb Bounds, & Specifications -/

@[expose] public section

/-- Convert a 3-limb `List (BitVec 64)` into `Poly1305.Fe44`. -/
def fe44OfBVList (xs : List (BitVec 64)) : Fe44 :=
  ⟨(xs[0]?.getD 0#64).toNat, (xs[1]?.getD 0#64).toNat, (xs[2]?.getD 0#64).toNat⟩

/-- Ceiling-weight `[1, 2^44, 2^87]` value of a 3-limb `List (BitVec 64)`. -/
def fe44Eval (xs : List (BitVec 64)) : Nat :=
  eval44 (fe44OfBVList xs)

/-- Official `fiat-c` tight `3×44` per-limb bound (`[2^44, 2^43, 2^43]`). -/
def Fe44TightBV (xs : List (BitVec 64)) : Prop :=
  Fe44Tight (fe44OfBVList xs)

/-- Official `fiat-c` loose `3×44` per-limb bound (`[3·2^44, 3·2^43, 3·2^43]`). -/
def Fe44LooseBV (xs : List (BitVec 64)) : Prop :=
  Fe44Loose (fe44OfBVList xs)

/-- Post-carry `3×44` bound (`l0 < 2^44, l1 < 2^43, l2 ≤ 2^43`). -/
def Fe44CarryOutBV (xs : List (BitVec 64)) : Prop :=
  Fe44CarryOut (fe44OfBVList xs)

/-- Functional post-relation for `fe44_mul` (limb-exact + mod `p_poly1305` + carryOut/tight). -/
def fe44MulRel (as bs rs : List (BitVec 64)) : Prop :=
  fe44OfBVList rs = fe44_mul (fe44OfBVList as) (fe44OfBVList bs) ∧
  fe44Eval rs % p_poly1305 = (fe44Eval as * fe44Eval bs) % p_poly1305 ∧
  Fe44CarryOutBV rs ∧ Fe44TightBV rs

/-- Functional post-relation for `fe44_sqr` (limb-exact + mod `p_poly1305` + carryOut/tight). -/
def fe44SqrRel (as rs : List (BitVec 64)) : Prop :=
  fe44OfBVList rs = fe44_sqr (fe44OfBVList as) ∧
  fe44Eval rs % p_poly1305 = (fe44Eval as * fe44Eval as) % p_poly1305 ∧
  Fe44CarryOutBV rs ∧ Fe44TightBV rs

/-- Functional post-relation for `fe44_add` (limb-exact + exact sum + mod `p` + loose). -/
def fe44AddRel (as bs rs : List (BitVec 64)) : Prop :=
  fe44OfBVList rs = fe44_add (fe44OfBVList as) (fe44OfBVList bs) ∧
  fe44Eval rs = fe44Eval as + fe44Eval bs ∧
  fe44Eval rs % p_poly1305 = (fe44Eval as + fe44Eval bs) % p_poly1305 ∧
  Fe44LooseBV rs

/-- Functional post-relation for `fe44_sub` (limb-exact + mod `p_poly1305` over `Int` + loose). -/
def fe44SubRel (as bs rs : List (BitVec 64)) : Prop :=
  fe44OfBVList rs = fe44_sub (fe44OfBVList as) (fe44OfBVList bs) ∧
  (fe44Eval rs : Int) % (p_poly1305 : Int) =
    ((fe44Eval as : Int) - (fe44Eval bs : Int)) % (p_poly1305 : Int) ∧
  Fe44LooseBV rs

/-- Functional post-relation for `fe44_carry` (limb-exact + mod `p_poly1305` + carryOut/tight). -/
def fe44CarryRel (as rs : List (BitVec 64)) : Prop :=
  fe44OfBVList rs = fe44_carry (fe44OfBVList as) ∧
  fe44Eval rs % p_poly1305 = fe44Eval as % p_poly1305 ∧
  Fe44CarryOutBV rs ∧ Fe44TightBV rs

/-- Four-layout aliasing spec for `fe44_mul`. -/
def fe44MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 3 (fun as bs => Fe44LooseBV as ∧ Fe44LooseBV bs) fe44MulRel

/-- Two-layout aliasing spec for `fe44_sqr`. -/
def fe44SqrSpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 3 Fe44LooseBV fe44SqrRel

/-- Four-layout aliasing spec for `fe44_add`. -/
def fe44AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 3 (fun as bs => Fe44TightBV as ∧ Fe44TightBV bs) fe44AddRel

/-- Four-layout aliasing spec for `fe44_sub`. -/
def fe44SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 3 (fun as bs => Fe44TightBV as ∧ Fe44TightBV bs) fe44SubRel

/-- Two-layout aliasing spec for `fe44_carry`. -/
def fe44CarrySpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 3 Fe44LooseBV fe44CarryRel

/-- Module contract environment for `fe44Module`. -/
def fe44Env : Env
  | "fe44_mul",   [.bits 64, .bits 64, .bits 64], [] => fe44MulSpec
  | "fe44_sqr",   [.bits 64, .bits 64],           [] => fe44SqrSpec
  | "fe44_add",   [.bits 64, .bits 64, .bits 64], [] => fe44AddSpec
  | "fe44_sub",   [.bits 64, .bits 64, .bits 64], [] => fe44SubSpec
  | "fe44_carry", [.bits 64, .bits 64],           [] => fe44CarrySpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Computable Interval-Fit Gates & Limb-Exact `E.eval` Bridges -/

public section

theorem fe44MulExprs_fit64 : checkExprsFit64 fe44BinLooseB fe44MulExprs = true := by t_kernel_rfl
theorem fe44SqrExprs_fit64 : checkExprsFit64 fe44UnaryLooseB fe44SqrExprs = true := by t_kernel_rfl
theorem fe44AddExprs_fit64 : checkExprsFit64 fe44BinTightB fe44AddExprs = true := by t_kernel_rfl
theorem fe44SubExprs_fit64 : checkExprsFit64 fe44BinTightB fe44SubExprs = true := by t_kernel_rfl
theorem fe44CarryExprs_fit64 : checkExprsFit64 fe44UnaryLooseB fe44CarryExprs = true := by
  t_kernel_rfl

private theorem fe44MulExprs_len : fe44MulExprs.length = 3 := by t_kernel_rfl
private theorem fe44SqrExprs_len : fe44SqrExprs.length = 3 := by t_kernel_rfl
private theorem fe44AddExprs_len : fe44AddExprs.length = 3 := by t_kernel_rfl
private theorem fe44SubExprs_len : fe44SubExprs.length = 3 := by t_kernel_rfl
private theorem fe44CarryExprs_len : fe44CarryExprs.length = 3 := by t_kernel_rfl

private theorem checkExprsFit64_ok' {B : Nat → Nat × Nat} {es : List E}
    (h : checkExprsFit64 B es = true) :
    ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64 := by
  intro e he
  unfold checkExprsFit64 at h
  rw [List.all_eq_true] at h
  have he' := h e he
  cases hr : e.rng B with
  | none => rw [hr] at he'; cases he'
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [hr] at he'
    exact ⟨lo, hi, rfl, of_decide_eq_true he'⟩

private def mkBinEnv3 (as bs : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 3 then (as[i]?.getD 0#64).toNat
  else if i < 6 then (bs[i - 3]?.getD 0#64).toNat
  else 0

private def mkUnaryEnv3 (as : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 3 then (as[i]?.getD 0#64).toNat else 0

private theorem fe44OfBVList_eq_of_match {ρ : Nat → Nat} {rs : List (BitVec 64)} {es : List E}
    {target : Fe44} (hrs : rs.length = 3) (hes : es.length = 3)
    (hmatch : ∀ (i : Nat) (hi : i < 3), (rs[i]'(hrs ▸ hi)).toNat = es[i].eval ρ)
    (heval : es.map (E.eval ρ) = target.toList.map Int.ofNat) :
    fe44OfBVList rs = target := by
  rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩⟩ <;> simp at hrs
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩⟩ <;> simp at hes
  rcases target with ⟨t0, t1, t2⟩
  simp only [Fe44.toList, List.map, List.cons.injEq, and_true] at heval
  have h0 : r0.toNat = t0 := Int.ofNat.inj ((hmatch 0 (by decide)).trans heval.1)
  have h1 : r1.toNat = t1 := Int.ofNat.inj ((hmatch 1 (by decide)).trans heval.2.1)
  have h2 : r2.toNat = t2 := Int.ofNat.inj ((hmatch 2 (by decide)).trans heval.2.2)
  simp [fe44OfBVList, h0, h1, h2]

private theorem eval_fe44CarryReduceCoreE (ρ : Nat → Nat)
    {d0 d1 d2 : E} {n0 n1 n2 : Nat}
    (h0 : d0.eval ρ = n0) (h1 : d1.eval ρ = n1) (h2 : d2.eval ρ = n2) :
    (fe44CarryReduceCoreE d0 d1 d2).map (E.eval ρ) =
      (fe44CarryReduceCore n0 n1 n2).toList.map Int.ofNat := by
  simp only [fe44CarryReduceCoreE, fe44CarryReduceCore, Fe44.toList, List.map, E.eval,
    h0, h1, h2, ← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.natCast_emod]
  rfl

private theorem eval_fe44MulExprs (as bs : List (BitVec 64)) :
    fe44MulExprs.map (E.eval (mkBinEnv3 as bs)) =
      (fe44_mul (fe44OfBVList as) (fe44OfBVList bs)).toList.map Int.ofNat := by
  unfold fe44MulExprs fe44_mul
  refine eval_fe44CarryReduceCoreE (mkBinEnv3 as bs) ?_ ?_ ?_ <;>
    simp [E.eval, mkBinEnv3, fe44OfBVList]

private theorem eval_fe44SqrExprs (as : List (BitVec 64)) :
    fe44SqrExprs.map (E.eval (mkUnaryEnv3 as)) =
      (fe44_sqr (fe44OfBVList as)).toList.map Int.ofNat := by
  unfold fe44SqrExprs fe44_sqr
  refine eval_fe44CarryReduceCoreE (mkUnaryEnv3 as) ?_ ?_ ?_ <;>
    simp [E.eval, mkUnaryEnv3, fe44OfBVList]

private theorem eval_fe44AddExprs (as bs : List (BitVec 64)) :
    fe44AddExprs.map (E.eval (mkBinEnv3 as bs)) =
      (fe44_add (fe44OfBVList as) (fe44OfBVList bs)).toList.map Int.ofNat := by
  simp [fe44AddExprs, fe44_add, Fe44.toList, E.eval, mkBinEnv3, fe44OfBVList]

private theorem eval_fe44SubExprs (as bs : List (BitVec 64)) (hb : Fe44TightBV bs) :
    fe44SubExprs.map (E.eval (mkBinEnv3 as bs)) =
      (fe44_sub (fe44OfBVList as) (fe44OfBVList bs)).toList.map Int.ofNat := by
  have ⟨h0, h1, h2⟩ := fe44_sub_no_underflow (fe44OfBVList bs) hb
  simp only [fe44OfBVList] at h0 h1 h2
  have hev : ∀ (i : Nat), i < 3 →
      (mkBinEnv3 as bs i : Int) = (as[i]?.getD 0#64).toNat ∧
      (mkBinEnv3 as bs (3 + i) : Int) = (bs[i]?.getD 0#64).toNat := by
    intro i hi
    have hnot : ¬ (3 + i < 3) := by omega
    have hlt : 3 + i < 6 := by omega
    have hsub : 3 + i - 3 = i := by omega
    simp [mkBinEnv3, hi, hnot, hlt, hsub]
  have e0 := hev 0 (by decide)
  have e1 := hev 1 (by decide)
  have e2 := hev 2 (by decide)
  simp only [fe44SubExprs, fe44_sub, Fe44.toList, List.map, E.eval, fe44OfBVList,
    List.cons.injEq, and_true, Int.ofNat_eq_natCast]
  rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
  refine ⟨by omega, by omega, by omega⟩

private theorem eval_fe44CarryExprs (as : List (BitVec 64)) :
    fe44CarryExprs.map (E.eval (mkUnaryEnv3 as)) =
      (fe44_carry (fe44OfBVList as)).toList.map Int.ofNat := by
  unfold fe44CarryExprs fe44_carry
  refine eval_fe44CarryReduceCoreE (mkUnaryEnv3 as) ?_ ?_ ?_ <;>
    simp [E.eval, mkUnaryEnv3, fe44OfBVList]

/-! ## 3. Generic Lowering-to-Spec Bridges for Binary & Unary `3×44` Kernels -/

private theorem fe44BinInputsAt {hi0 hi12 : Nat}
    {pa pb : BitVec 64} {as bs : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 3) (hbs : bs.length = 3)
    (hpa : ∀ (i : Nat) (hi : i < 3),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi)))
    (hpb : ∀ (i : Nat) (hi : i < 3),
      loadVal m i64 (pb + BitVec.ofNat 64 (8 * i)) = some (bs[i]'(hbs ▸ hi))) :
    InputsAt
      (fun i => if i = 0 then (0, hi0) else if i < 3 then (0, hi12)
        else if i = 3 then (0, hi0) else if i < 6 then (0, hi12) else (0, W64))
      (fe44BinIns (V := Val) pa pb) (mkBinEnv3 as bs) m := by
  intro i _ hlt
  have hi6 : i < 6 := by
    by_cases h : i < 6
    · exact h
    · have h1 : ¬ i = 0 := by omega
      have h2 : ¬ i < 3 := by omega
      have h3 : ¬ i = 3 := by omega
      simp only [h1, h2, h3, h, ↓reduceIte] at hlt
      omega
  by_cases hi3 : i < 3
  · have hget : (fe44BinIns (V := Val) pa pb)[i]? = some (pa, i) := by
      match i, hi3 with | 0, _ | 1, _ | 2, _ => rfl
    refine ⟨pa, i, hget, ?_⟩
    have hge : as[i]? = some (as[i]'(has ▸ hi3)) := List.getElem?_eq_getElem (has ▸ hi3)
    have hbv : BitVec.ofNat 64 (mkBinEnv3 as bs i) = as[i]'(has ▸ hi3) := by
      simp only [mkBinEnv3, hi3, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpa i hi3
  · have hj3 : i - 3 < 3 := by omega
    have hget : (fe44BinIns (V := Val) pa pb)[i]? = some (pb, i - 3) := by
      match i, hi3, hi6 with | 3, _, _ | 4, _, _ | 5, _, _ => rfl
    refine ⟨pb, i - 3, hget, ?_⟩
    have hge : bs[i - 3]? = some (bs[i - 3]'(hbs ▸ hj3)) := List.getElem?_eq_getElem (hbs ▸ hj3)
    have hbv : BitVec.ofNat 64 (mkBinEnv3 as bs i) = bs[i - 3]'(hbs ▸ hj3) := by
      simp only [mkBinEnv3, hi3, hi6, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpb (i - 3) hj3

private theorem fe44UnaryInputsAt {hi0 hi12 : Nat}
    {pa : BitVec 64} {as : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 3)
    (hpa : ∀ (i : Nat) (hi : i < 3),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi))) :
    InputsAt
      (fun i => if i = 0 then (0, hi0) else if i < 3 then (0, hi12) else (0, W64))
      (fe44UnaryIns (V := Val) pa) (mkUnaryEnv3 as) m := by
  intro i _ hlt
  have hi3 : i < 3 := by
    by_cases h : i < 3
    · exact h
    · have h1 : ¬ i = 0 := by omega
      simp only [h1, h, ↓reduceIte] at hlt
      omega
  have hget : (fe44UnaryIns (V := Val) pa)[i]? = some (pa, i) := by
    match i, hi3 with | 0, _ | 1, _ | 2, _ => rfl
  refine ⟨pa, i, hget, ?_⟩
  have hge : as[i]? = some (as[i]'(has ▸ hi3)) := List.getElem?_eq_getElem (has ▸ hi3)
  have hbv : BitVec.ofNat 64 (mkUnaryEnv3 as i) = as[i]'(has ▸ hi3) := by
    simp only [mkUnaryEnv3, hi3, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [hbv]; exact hpa i hi3

private theorem fe44BinBoundsOk {hi0 hi12 : Nat} {as bs : List (BitVec 64)}
    (ha : (fe44OfBVList as).l0 ≤ hi0 ∧ (fe44OfBVList as).l1 ≤ hi12 ∧
      (fe44OfBVList as).l2 ≤ hi12)
    (hb : (fe44OfBVList bs).l0 ≤ hi0 ∧ (fe44OfBVList bs).l1 ≤ hi12 ∧
      (fe44OfBVList bs).l2 ≤ hi12) :
    ∀ i,
      ((if i = 0 then (0, hi0) else if i < 3 then (0, hi12)
        else if i = 3 then (0, hi0) else if i < 6 then (0, hi12) else (0, W64)).1 ≤
        mkBinEnv3 as bs i) ∧
      (mkBinEnv3 as bs i ≤
        (if i = 0 then (0, hi0) else if i < 3 then (0, hi12)
         else if i = 3 then (0, hi0) else if i < 6 then (0, hi12) else (0, W64)).2) := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  intro i
  match i with
  | 0 => exact ⟨Nat.zero_le _, ha0⟩
  | 1 => exact ⟨Nat.zero_le _, ha1⟩
  | 2 => exact ⟨Nat.zero_le _, ha2⟩
  | 3 => exact ⟨Nat.zero_le _, hb0⟩
  | 4 => exact ⟨Nat.zero_le _, hb1⟩
  | 5 => exact ⟨Nat.zero_le _, hb2⟩
  | n + 6 =>
    have h1 : ¬ (n + 6 = 0) := by omega
    have h2 : ¬ (n + 6 < 3) := by omega
    have h3 : ¬ (n + 6 = 3) := by omega
    have h4 : ¬ (n + 6 < 6) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, mkBinEnv3]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem fe44UnaryBoundsOk {hi0 hi12 : Nat} {as : List (BitVec 64)}
    (ha : (fe44OfBVList as).l0 ≤ hi0 ∧ (fe44OfBVList as).l1 ≤ hi12 ∧
      (fe44OfBVList as).l2 ≤ hi12) :
    ∀ i,
      ((if i = 0 then (0, hi0) else if i < 3 then (0, hi12) else (0, W64)).1 ≤
        mkUnaryEnv3 as i) ∧
      (mkUnaryEnv3 as i ≤
        (if i = 0 then (0, hi0) else if i < 3 then (0, hi12) else (0, W64)).2) := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  intro i
  match i with
  | 0 => exact ⟨Nat.zero_le _, ha0⟩
  | 1 => exact ⟨Nat.zero_le _, ha1⟩
  | 2 => exact ⟨Nat.zero_le _, ha2⟩
  | n + 3 =>
    have h1 : ¬ (n + 3 = 0) := by omega
    have h2 : ¬ (n + 3 < 3) := by omega
    simp only [h1, h2, ↓reduceIte, mkUnaryEnv3]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem eval_fe44BinCore {Γ : Env} {B : Nat → Nat × Nat} {hi0 hi12 : Nat}
    {es : List E} {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hBdef : B = fun i =>
      if i = 0 then (0, hi0) else if i < 3 then (0, hi12)
      else if i = 3 then (0, hi0) else if i < 6 then (0, hi12) else (0, W64))
    (hesLen : es.length = 3)
    (hchk : checkExprsFit64 B es = true)
    (hrel : ∀ (as bs rs : List (BitVec 64)), as.length = 3 → bs.length = 3 →
      (hrs : rs.length = 3) →
      ((fe44OfBVList as).l0 ≤ hi0 ∧ (fe44OfBVList as).l1 ≤ hi12 ∧ (fe44OfBVList as).l2 ≤ hi12) →
      ((fe44OfBVList bs).l0 ≤ hi0 ∧ (fe44OfBVList bs).l1 ≤ hi12 ∧ (fe44OfBVList bs).l2 ≤ hi12) →
      (∀ (i : Nat) (hi : i < 3),
        (rs[i]'(hrs ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkBinEnv3 as bs)) →
      Rel as bs rs) :
    ∀ args m Q X,
      binAllLayoutsSpec 3
        (fun as bs =>
          ((fe44OfBVList as).l0 ≤ hi0 ∧ (fe44OfBVList as).l1 ≤ hi12 ∧
            (fe44OfBVList as).l2 ≤ hi12) ∧
          ((fe44OfBVList bs).l0 ≤ hi0 ∧ (fe44OfBVList bs).l1 ≤ hi12 ∧
            (fe44OfBVList bs).l2 ≤ hi12))
        Rel args m Q X →
      Func.wp Γ (mkFe44BinLowerFn B es) args m Q X := by
  subst hBdef
  let B := fun i =>
    if i = 0 then (0, hi0) else if i < 3 then (0, hi12)
    else if i = 3 then (0, hi0) else if i < 6 then (0, hi12) else (0, W64)
  have hcs := checkExprsFit64_ok' (B := B) hchk
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB := fe44BinBoundsOk ha hb
  have hin := fe44BinInputsAt (hi0 := hi0) (hi12 := hi12) has hbs hpa hpb
  dsimp only [Func.wp, mkFe44BinLowerFn]
  refine lowerListK_spec (B := B) hB hcs hin (CacheOk.nil B _) fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 3 := by simp [rs, hlen, hesLen]
  have hmatch : ∀ (i : Nat) (hi : i < 3),
      (rs[i]'(hrsLen ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkBinEnv3 as bs) := by
    intro i hi
    have hsi := hslots i (hesLen.symm ▸ hi)
    simpa [rs] using hsi.2.2
  exact hQ rs m' hrsLen (hrel as bs rs has hbs hrsLen ha hb hmatch) hm'

private theorem eval_fe44UnaryCore {Γ : Env} {B : Nat → Nat × Nat} {hi0 hi12 : Nat}
    {es : List E} {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hBdef : B = fun i =>
      if i = 0 then (0, hi0) else if i < 3 then (0, hi12) else (0, W64))
    (hesLen : es.length = 3)
    (hchk : checkExprsFit64 B es = true)
    (hrel : ∀ (as rs : List (BitVec 64)), as.length = 3 → (hrs : rs.length = 3) →
      ((fe44OfBVList as).l0 ≤ hi0 ∧ (fe44OfBVList as).l1 ≤ hi12 ∧ (fe44OfBVList as).l2 ≤ hi12) →
      (∀ (i : Nat) (hi : i < 3),
        (rs[i]'(hrs ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkUnaryEnv3 as)) →
      Rel as rs) :
    ∀ args m Q X,
      unaryAllLayoutsSpec 3
        (fun as => (fe44OfBVList as).l0 ≤ hi0 ∧ (fe44OfBVList as).l1 ≤ hi12 ∧
          (fe44OfBVList as).l2 ≤ hi12)
        Rel args m Q X →
      Func.wp Γ (mkFe44UnaryLowerFn B es) args m Q X := by
  subst hBdef
  let B := fun i => if i = 0 then (0, hi0) else if i < 3 then (0, hi12) else (0, W64)
  have hcs := checkExprsFit64_ok' (B := B) hchk
  refine unaryAllLayouts_prove fun out pa as out0 Rout m Q X has hout0 ha hpa hm hQ => ?_
  have hB := fe44UnaryBoundsOk ha
  have hin := fe44UnaryInputsAt (hi0 := hi0) (hi12 := hi12) has hpa
  dsimp only [Func.wp, mkFe44UnaryLowerFn]
  refine lowerListK_spec (B := B) hB hcs hin (CacheOk.nil B _) fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 3 := by simp [rs, hlen, hesLen]
  have hmatch : ∀ (i : Nat) (hi : i < 3),
      (rs[i]'(hrsLen ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkUnaryEnv3 as) := by
    intro i hi
    have hsi := hslots i (hesLen.symm ▸ hi)
    simpa [rs] using hsi.2.2
  exact hQ rs m' hrsLen (hrel as rs has hrsLen ha hmatch) hm'

/-! ## 4. Normative Correctness Theorems (`fe44_*_correct`) -/

/-- Normative functional correctness of `fe44Mul` across all 4 aliasing layouts. -/
theorem fe44_mul_correct (Γ : Env) :
    ∀ args m Q X, fe44MulSpec args m Q X → Func.spec Γ fe44Mul args m Q X := by
  unfold Func.spec fe44Mul fe44MulSpec Fe44LooseBV Fe44Loose
  refine eval_fe44BinCore (hi0 := fe44LooseHi0) (hi12 := fe44LooseHi12)
    rfl fe44MulExprs_len fe44MulExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq : fe44OfBVList rs = fe44_mul (fe44OfBVList as) (fe44OfBVList bs) :=
    fe44OfBVList_eq_of_match hrs fe44MulExprs_len hmatch (eval_fe44MulExprs as bs)
  have hbd := fe44_mul_bounds_of_loose (fe44OfBVList as) (fe44OfBVList bs) ha hb
  refine ⟨heq, ?_, ?_, ?_⟩
  · unfold fe44Eval; rw [heq]; exact fe44_mul_eval_mod _ _
  · unfold Fe44CarryOutBV; rw [heq]; exact hbd.1
  · unfold Fe44TightBV; rw [heq]; exact hbd.2

/-- Arbitrary-schedule correctness of `fe44MulSched` for any `(order, swap, reload)`. -/
theorem fe44_mulSched_correct (Γ : Env) (order swap : List Nat) (reload : Bool) :
    ∀ args m Q X, fe44MulSpec args m Q X →
      Func.spec Γ (fe44MulSched order swap reload) args m Q X := by
  have hcs := checkExprsFit64_ok' fe44MulExprs_fit64
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB : ∀ i, (fe44BinLooseB i).1 ≤ mkBinEnv3 as bs i ∧
      mkBinEnv3 as bs i ≤ (fe44BinLooseB i).2 := fe44BinBoundsOk ha hb
  have hin : InputsAt fe44BinLooseB (fe44BinIns (V := Val) pa pb) (mkBinEnv3 as bs) m :=
    fe44BinInputsAt (hi0 := fe44LooseHi0) (hi12 := fe44LooseHi12) has hbs hpa hpb
  dsimp only [Func.spec, Func.wp, fe44MulSched]
  refine lowerListSchedK_spec order swap reload hB hcs hin (CacheOk.nil _ _)
    fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, fe44MulExprs_len]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 3 := by simp [rs, hlen, fe44MulExprs_len]
  have hmatch : ∀ (i : Nat) (hi : i < 3),
      (rs[i]'(hrsLen ▸ hi)).toNat = fe44MulExprs[i].eval (mkBinEnv3 as bs) := by
    intro i hi
    have hsi := hslots i (fe44MulExprs_len.symm ▸ hi)
    simp only [rs, List.getElem_map]
    exact hsi.2.2
  have heq : fe44OfBVList rs = fe44_mul (fe44OfBVList as) (fe44OfBVList bs) :=
    fe44OfBVList_eq_of_match hrsLen fe44MulExprs_len hmatch (eval_fe44MulExprs as bs)
  have hbd := fe44_mul_bounds_of_loose (fe44OfBVList as) (fe44OfBVList bs) ha hb
  refine hQ rs m' hrsLen ⟨heq, ?_, ?_, ?_⟩ hm'
  · unfold fe44Eval; rw [heq]; exact fe44_mul_eval_mod _ _
  · unfold Fe44CarryOutBV; rw [heq]; exact hbd.1
  · unfold Fe44TightBV; rw [heq]; exact hbd.2

/-- Normative functional correctness of `fe44Sqr` across both aliasing layouts. -/
theorem fe44_sqr_correct (Γ : Env) :
    ∀ args m Q X, fe44SqrSpec args m Q X → Func.spec Γ fe44Sqr args m Q X := by
  unfold Func.spec fe44Sqr fe44SqrSpec Fe44LooseBV Fe44Loose
  refine eval_fe44UnaryCore (hi0 := fe44LooseHi0) (hi12 := fe44LooseHi12)
    rfl fe44SqrExprs_len fe44SqrExprs_fit64 ?_
  intro as rs _ hrs ha hmatch
  have heq : fe44OfBVList rs = fe44_sqr (fe44OfBVList as) :=
    fe44OfBVList_eq_of_match hrs fe44SqrExprs_len hmatch (eval_fe44SqrExprs as)
  have hbd := fe44_sqr_bounds_of_loose (fe44OfBVList as) ha
  refine ⟨heq, ?_, ?_, ?_⟩
  · unfold fe44Eval; rw [heq]; exact fe44_sqr_eval_mod _
  · unfold Fe44CarryOutBV; rw [heq]; exact hbd.1
  · unfold Fe44TightBV; rw [heq]; exact hbd.2

/-- Normative functional correctness of `fe44Add` across all 4 aliasing layouts. -/
theorem fe44_add_correct (Γ : Env) :
    ∀ args m Q X, fe44AddSpec args m Q X → Func.spec Γ fe44Add args m Q X := by
  unfold Func.spec fe44Add fe44AddSpec Fe44TightBV Fe44Tight
  refine eval_fe44BinCore (hi0 := fe44TightHi0) (hi12 := fe44TightHi12)
    rfl fe44AddExprs_len fe44AddExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq : fe44OfBVList rs = fe44_add (fe44OfBVList as) (fe44OfBVList bs) :=
    fe44OfBVList_eq_of_match hrs fe44AddExprs_len hmatch (eval_fe44AddExprs as bs)
  have hbd := fe44_add_bounds_of_tight (fe44OfBVList as) (fe44OfBVList bs) ha hb
  refine ⟨heq, ?_, ?_, ?_⟩
  · unfold fe44Eval; rw [heq]; exact fe44_add_eval _ _
  · unfold fe44Eval; rw [heq]; exact fe44_add_eval_mod _ _
  · unfold Fe44LooseBV; rw [heq]; exact hbd.1

/-- Normative functional correctness of `fe44Sub` across all 4 aliasing layouts. -/
theorem fe44_sub_correct (Γ : Env) :
    ∀ args m Q X, fe44SubSpec args m Q X → Func.spec Γ fe44Sub args m Q X := by
  unfold Func.spec fe44Sub fe44SubSpec Fe44TightBV Fe44Tight
  refine eval_fe44BinCore (hi0 := fe44TightHi0) (hi12 := fe44TightHi12)
    rfl fe44SubExprs_len fe44SubExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq : fe44OfBVList rs = fe44_sub (fe44OfBVList as) (fe44OfBVList bs) :=
    fe44OfBVList_eq_of_match hrs fe44SubExprs_len hmatch (eval_fe44SubExprs as bs hb)
  have hbd := fe44_sub_bounds_of_tight (fe44OfBVList as) (fe44OfBVList bs) ha hb
  refine ⟨heq, ?_, ?_⟩
  · unfold fe44Eval; rw [heq]; exact fe44_sub_eval_mod_int _ _ hb
  · unfold Fe44LooseBV; rw [heq]; exact hbd.1

/-- Normative functional correctness of `fe44Carry` across both aliasing layouts. -/
theorem fe44_carry_correct (Γ : Env) :
    ∀ args m Q X, fe44CarrySpec args m Q X → Func.spec Γ fe44Carry args m Q X := by
  unfold Func.spec fe44Carry fe44CarrySpec Fe44LooseBV Fe44Loose
  refine eval_fe44UnaryCore (hi0 := fe44LooseHi0) (hi12 := fe44LooseHi12)
    rfl fe44CarryExprs_len fe44CarryExprs_fit64 ?_
  intro as rs _ hrs ha hmatch
  have heq : fe44OfBVList rs = fe44_carry (fe44OfBVList as) :=
    fe44OfBVList_eq_of_match hrs fe44CarryExprs_len hmatch (eval_fe44CarryExprs as)
  have hbd := fe44_carry_bounds_of_loose (fe44OfBVList as) ha
  refine ⟨heq, ?_, ?_, ?_⟩
  · unfold fe44Eval; rw [heq]; exact fe44_carry_eval_mod _
  · unfold Fe44CarryOutBV; rw [heq]; exact hbd.1
  · unfold Fe44TightBV; rw [heq]; exact hbd.2

/-! ## 5. Parametric `Fn.Wf` & `fe44_moduleOk` -/

private theorem fe44BinInsRel {V₁ V₂ : Ty → Type}
    {out₁ pa₁ pb₁ : V₁ i64} {out₂ pa₂ pb₂ : V₂ i64} :
    InsRel (Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()))
      (fe44BinIns pa₁ pb₁) (fe44BinIns pa₂ pb₂) := by
  refine ⟨rfl, fun i => ?_⟩
  have hpa : ⟨i64, pa₁, pa₂⟩ ∈
      Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()) :=
    List.Mem.tail _ (List.Mem.head _)
  have hpb : ⟨i64, pb₁, pb₂⟩ ∈
      Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()) :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  match i with
  | 0 | 1 | 2 => exact ⟨rfl, hpa⟩
  | 3 | 4 | 5 => exact ⟨rfl, hpb⟩
  | _ + 6 => trivial

private theorem fe44UnaryInsRel {V₁ V₂ : Ty → Type}
    {out₁ pa₁ : V₁ i64} {out₂ pa₂ : V₂ i64} :
    InsRel (Tup.zip (as := [i64, i64]) (out₁, pa₁, ()) (out₂, pa₂, ()))
      (fe44UnaryIns pa₁) (fe44UnaryIns pa₂) := by
  refine ⟨rfl, fun i => ?_⟩
  have hpa : ⟨i64, pa₁, pa₂⟩ ∈
      Tup.zip (as := [i64, i64]) (out₁, pa₁, ()) (out₂, pa₂, ()) :=
    List.Mem.tail _ (List.Mem.head _)
  match i with
  | 0 | 1 | 2 => exact ⟨rfl, hpa⟩
  | _ + 3 => trivial

private theorem fe44BinLowerFn_wf (B : Nat → Nat × Nat) (es : List E) :
    Func.Wf (mkFe44BinLowerFn B es) := by
  intro V₁ V₂ L₁ L₂ ⟨out₁, pa₁, pb₁, ⟨⟩⟩ ⟨out₂, pa₂, pb₂, ⟨⟩⟩
  refine lowerListK_wf es fe44BinInsRel .nil fun G' ss₁ ss₂ _ _ hsub hss _ => ?_
  refine storeArgsK_wf (hsub _ (List.Mem.head _)) ?_ (fun _ _ => .ret .nil)
  exact slotListRel_loArg hss .nil (fun ha hr => .cons ha hr)

private theorem fe44UnaryLowerFn_wf (B : Nat → Nat × Nat) (es : List E) :
    Func.Wf (mkFe44UnaryLowerFn B es) := by
  intro V₁ V₂ L₁ L₂ ⟨out₁, pa₁, ⟨⟩⟩ ⟨out₂, pa₂, ⟨⟩⟩
  refine lowerListK_wf es fe44UnaryInsRel .nil fun G' ss₁ ss₂ _ _ hsub hss _ => ?_
  refine storeArgsK_wf (hsub _ (List.Mem.head _)) ?_ (fun _ _ => .ret .nil)
  exact slotListRel_loArg hss .nil (fun ha hr => .cons ha hr)

theorem fe44Mul_wf : Fn.Wf fe44MulFn := by
  unfold Fn.Wf fe44MulFn fe44Mul; exact fe44BinLowerFn_wf fe44BinLooseB fe44MulExprs
theorem fe44Sqr_wf : Fn.Wf fe44SqrFn := by
  unfold Fn.Wf fe44SqrFn fe44Sqr; exact fe44UnaryLowerFn_wf fe44UnaryLooseB fe44SqrExprs
theorem fe44Add_wf : Fn.Wf fe44AddFn := by
  unfold Fn.Wf fe44AddFn fe44Add; exact fe44BinLowerFn_wf fe44BinTightB fe44AddExprs
theorem fe44Sub_wf : Fn.Wf fe44SubFn := by
  unfold Fn.Wf fe44SubFn fe44Sub; exact fe44BinLowerFn_wf fe44BinTightB fe44SubExprs
theorem fe44Carry_wf : Fn.Wf fe44CarryFn := by
  unfold Fn.Wf fe44CarryFn fe44Carry; exact fe44UnaryLowerFn_wf fe44UnaryLooseB fe44CarryExprs

private theorem fe44Module_acyclic : fe44Module.checkAcyclic = true := by t_kernel_rfl

/-- Normative closed `ModuleOk` certificate for all 5 Poly1305 3×44 kernels (`<= std3`). -/
theorem fe44_moduleOk : ModuleOk fe44Env fe44Module :=
  Module.moduleOk_of_checkAcyclic fe44Module_acyclic
    (fun _ h => by
      simp only [fe44Module, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe44Mul_wf
      · exact fe44Sqr_wf
      · exact fe44Add_wf
      · exact fe44Sub_wf
      · exact fe44Carry_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe44Module, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe44_mul_correct fe44Env xs m Q X hc
      · exact fe44_sqr_correct fe44Env xs m Q X hc
      · exact fe44_add_correct fe44Env xs m Q X hc
      · exact fe44_sub_correct fe44Env xs m Q X hc
      · exact fe44_carry_correct fe44Env xs m Q X hc)

end

/-! ## 6. DOIT Constant-Time (`ObsSem.ct`, `Func.IsCT`, & `fnIsDoitSafe`) -/

@[expose] public section

/-- Public leakage trace for a binary `3×44` `LowerK` kernel (`(out, pa, pb)`). -/
def fe44BinLeak (es : List E) (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  let (out, pa, pb) := pub
  (lowerListKLeak (fe44BinIns (V := Val) pa pb) (fun _ => false) false es []).1 ++
    storeArgsLeak out 0 es.length

/-- Public leakage trace for a unary `3×44` `LowerK` kernel (`(out, pa)`). -/
def fe44UnaryLeak (es : List E) (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  let (out, pa) := pub
  (lowerListKLeak (fe44UnaryIns (V := Val) pa) (fun _ => false) false es []).1 ++
    storeArgsLeak out 0 es.length

/-- Secret input state for `Func.IsCT` on binary `3×44` kernels. -/
structure Fe44BinSec where
  m : Mem 64

/-- Secret input state for `Func.IsCT` on unary `3×44` kernels. -/
structure Fe44UnarySec where
  m : Mem 64

/-- Validity predicate for `fe44Bin` CT proof (any 4 aliasing layouts, arbitrary limb values). -/
def Fe44BinCtValid (pub : BitVec 64 × BitVec 64 × BitVec 64) (sec : Fe44BinSec) : Prop :=
  let (out, pa, pb) := pub
  (∀ i < 3, ∃ v, loadVal sec.m i64 (pa + BitVec.ofNat 64 (8 * i)) = some v) ∧
  (∀ i < 3, ∃ v, loadVal sec.m i64 (pb + BitVec.ofNat 64 (8 * i)) = some v) ∧
  ∃ old R, old.length = 3 ∧ (array64 out old ⋆ R) sec.m

/-- Validity predicate for `fe44Unary` CT proof. -/
def Fe44UnaryCtValid (pub : BitVec 64 × BitVec 64) (sec : Fe44UnarySec) : Prop :=
  let (out, pa) := pub
  (∀ i < 3, ∃ v, loadVal sec.m i64 (pa + BitVec.ofNat 64 (8 * i)) = some v) ∧
  ∃ old R, old.length = 3 ∧ (array64 out old ⋆ R) sec.m

end

public section

private theorem fe44BinLowerFn_isCT (Γ : WpEnvG LeakTrace) (B : Nat → Nat × Nat) (es : List E)
    (hes : es.length = 3) :
    Func.IsCT Γ (mkFe44BinLowerFn B es)
      (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m)
      Fe44BinCtValid
      (fe44BinLeak es) := by
  intro ⟨out, pa, pb⟩ sec tr₀ ⟨hpa, hpb, old, R, hold, hm⟩
  dsimp only [Func.wpGen, mkFe44BinLowerFn, fe44BinLeak]
  have hins : ∀ (i : Nat) p off, (fe44BinIns (V := Val) pa pb)[i]? = some (p, off) →
      ∃ v, loadVal sec.m i64 (p + BitVec.ofNat 64 (8 * off)) = some v := by
    intro i p off hg
    match i with
    | 0 | 1 | 2 =>
      simp [fe44BinIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
    | 3 | 4 | 5 =>
      simp [fe44BinIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpb _ (by omega)
    | _ + 6 => simp [fe44BinIns] at hg
  refine lowerListK_ct hins es [] tr₀ _ fun slots _ hlen _ => ?_
  have h0 : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  refine storeArgsFromK_ct 0 old (slots.map Slot.loArg) (by simp [hold, hlen, hes])
    (h0.symm ▸ hm) fun m' => ?_
  change tr₀ ++ _ ++ _ = _
  simp only [List.length_map, hlen, List.map_nil, List.append_assoc]

private theorem fe44UnaryLowerFn_isCT (Γ : WpEnvG LeakTrace) (B : Nat → Nat × Nat) (es : List E)
    (hes : es.length = 3) :
    Func.IsCT Γ (mkFe44UnaryLowerFn B es)
      (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m)
      Fe44UnaryCtValid
      (fe44UnaryLeak es) := by
  intro ⟨out, pa⟩ sec tr₀ ⟨hpa, old, R, hold, hm⟩
  dsimp only [Func.wpGen, mkFe44UnaryLowerFn, fe44UnaryLeak]
  have hins : ∀ (i : Nat) p off, (fe44UnaryIns (V := Val) pa)[i]? = some (p, off) →
      ∃ v, loadVal sec.m i64 (p + BitVec.ofNat 64 (8 * off)) = some v := by
    intro i p off hg
    match i with
    | 0 | 1 | 2 =>
      simp [fe44UnaryIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
    | _ + 3 => simp [fe44UnaryIns] at hg
  refine lowerListK_ct hins es [] tr₀ _ fun slots _ hlen _ => ?_
  have h0 : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  refine storeArgsFromK_ct 0 old (slots.map Slot.loArg) (by simp [hold, hlen, hes])
    (h0.symm ▸ hm) fun m' => ?_
  change tr₀ ++ _ ++ _ = _
  simp only [List.length_map, hlen, List.map_nil, List.append_assoc]

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe44_mul`. -/
theorem fe44_mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe44Mul (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe44BinCtValid (fe44BinLeak fe44MulExprs) :=
  fe44BinLowerFn_isCT Γ fe44BinLooseB fe44MulExprs fe44MulExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe44_sqr`. -/
theorem fe44_sqr_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe44Sqr (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe44UnaryCtValid (fe44UnaryLeak fe44SqrExprs) :=
  fe44UnaryLowerFn_isCT Γ fe44UnaryLooseB fe44SqrExprs fe44SqrExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe44_add`. -/
theorem fe44_add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe44Add (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe44BinCtValid (fe44BinLeak fe44AddExprs) :=
  fe44BinLowerFn_isCT Γ fe44BinTightB fe44AddExprs fe44AddExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe44_sub`. -/
theorem fe44_sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe44Sub (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe44BinCtValid (fe44BinLeak fe44SubExprs) :=
  fe44BinLowerFn_isCT Γ fe44BinTightB fe44SubExprs fe44SubExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe44_carry`. -/
theorem fe44_carry_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe44Carry (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe44UnaryCtValid (fe44UnaryLeak fe44CarryExprs) :=
  fe44UnaryLowerFn_isCT Γ fe44UnaryLooseB fe44CarryExprs fe44CarryExprs_len

/-- 2-run trace noninterference for `fe44_mul`. -/
theorem fe44_mul_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64 × BitVec 64} {sec₁ sec₂ : Fe44BinSec}
    (hv₁ : Fe44BinCtValid pub sec₁) (hv₂ : Fe44BinCtValid pub sec₂) :
    ∃ L : LeakTrace,
      fe44Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      fe44Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (fe44_mul_isCT Γ) hv₁ hv₂

/-- 2-run trace noninterference for `fe44_sqr`. -/
theorem fe44_sqr_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64} {sec₁ sec₂ : Fe44UnarySec}
    (hv₁ : Fe44UnaryCtValid pub sec₁) (hv₂ : Fe44UnaryCtValid pub sec₂) :
    ∃ L : LeakTrace,
      fe44Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      fe44Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (fe44_sqr_isCT Γ) hv₁ hv₂

/-- Static IR DOIT opcode safety for all five `fe44_*` kernels (`by t_kernel_rfl`). -/
theorem fe44Mul_fnIsDoitSafe : fnIsDoitSafe fe44MulFn = true := by t_kernel_rfl
theorem fe44Sqr_fnIsDoitSafe : fnIsDoitSafe fe44SqrFn = true := by t_kernel_rfl
theorem fe44Add_fnIsDoitSafe : fnIsDoitSafe fe44AddFn = true := by t_kernel_rfl
theorem fe44Sub_fnIsDoitSafe : fnIsDoitSafe fe44SubFn = true := by t_kernel_rfl
theorem fe44Carry_fnIsDoitSafe : fnIsDoitSafe fe44CarryFn = true := by t_kernel_rfl

end

end LeanQbe.T.Examples.FiatCrypto.Poly1305
