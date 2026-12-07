module

public import LeanQbe.T.Module
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerKSpec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Functional Correctness, `ModuleOk`, & DOIT Constant-Time for Secp256k1 5×52 (`Fe52Spec`)

Proves end-to-end `<= std3` verification for all five `Core.LowerK`-lowered Secp256k1 `5×52`
Dettman kernels (`fe52_mul`, `fe52_sqr`, `fe52_add`, `fe52_sub`, `fe52_carry`) plus arbitrary
schedule `fe52MulSched`:
1. Limb-exact equality with `Secp256k1.Fe52Math`, modular correctness mod `p_secp256k1`, and exact
   per-limb bounds (`Fe52Reduced`, `Fe52FiatOut`, `Fe52Tight`, `Fe52Loose`) across all 4 binary /
   2 unary aliasing layouts (`Spec.or`).
2. Parametric `Fn.Wf` and closed `fe52_moduleOk : ModuleOk fe52Env fe52Module`.
3. `ObsSem.ct` DOIT constant-time contracts (`Func.IsCT`), 2-run trace noninterference
   (`Func.ct_noninterference`), and static `fnIsDoitSafe` checks (`by t_kernel_rfl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Secp256k1

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil Std.ExtHashMap
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Dettman
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. `BitVec 64` Limb View, Per-Limb Bounds, & Specifications -/

@[expose] public section

/-- Convert a 5-limb `List (BitVec 64)` into `Secp256k1.Fe52`. -/
def fe52OfBVList (xs : List (BitVec 64)) : Fe52 :=
  ⟨(xs[0]?.getD 0#64).toNat, (xs[1]?.getD 0#64).toNat, (xs[2]?.getD 0#64).toNat,
   (xs[3]?.getD 0#64).toNat, (xs[4]?.getD 0#64).toNat⟩

/-- Radix-`2^52` value of a 5-limb `List (BitVec 64)`. -/
def fe52Eval (xs : List (BitVec 64)) : Nat :=
  eval52 (fe52OfBVList xs)

/-- Tight `5×52` per-limb bound on `List (BitVec 64)` (`l0..l3 ≤ 0x1ffffffffffffe`,
`l4 ≤ 0x1fffffffffffe`). -/
def Fe52TightBV (xs : List (BitVec 64)) : Prop :=
  Fe52Tight (fe52OfBVList xs)

/-- Loose `5×52` per-limb bound on `List (BitVec 64)` (`l0..l3 ≤ 0xfffffffffffff0`,
`l4 ≤ 0xffffffffffff0`). -/
def Fe52LooseBV (xs : List (BitVec 64)) : Prop :=
  Fe52Loose (fe52OfBVList xs)

/-- Reduced `5×52` post-carry bound (`l0..l3 < 2^52`, `l4 ≤ 0x17fffffffffff`). -/
def Fe52ReducedBV (xs : List (BitVec 64)) : Prop :=
  Fe52Reduced (fe52OfBVList xs)

/-- `fiat-c` output bound (`l0..l3 ≤ 0x1ffffffffffffe`, `l4 ≤ 0x17fffffffffff`). -/
def Fe52FiatOutBV (xs : List (BitVec 64)) : Prop :=
  Fe52FiatOut (fe52OfBVList xs)

/-- Functional post-relation for `fe52_mul` (limb-exact + mod `p_secp256k1` + reduced/tight). -/
def fe52MulRel (as bs rs : List (BitVec 64)) : Prop :=
  fe52OfBVList rs = fe52_mul (fe52OfBVList as) (fe52OfBVList bs) ∧
  fe52Eval rs % p_secp256k1 = (fe52Eval as * fe52Eval bs) % p_secp256k1 ∧
  Fe52ReducedBV rs ∧ Fe52FiatOutBV rs ∧ Fe52TightBV rs

/-- Functional post-relation for `fe52_sqr` (limb-exact + mod `p_secp256k1` + reduced/tight). -/
def fe52SqrRel (as rs : List (BitVec 64)) : Prop :=
  fe52OfBVList rs = fe52_sqr (fe52OfBVList as) ∧
  fe52Eval rs % p_secp256k1 = (fe52Eval as * fe52Eval as) % p_secp256k1 ∧
  Fe52ReducedBV rs ∧ Fe52FiatOutBV rs ∧ Fe52TightBV rs

/-- Functional post-relation for `fe52_add` (limb-exact + exact sum + mod `p` + loose). -/
def fe52AddRel (as bs rs : List (BitVec 64)) : Prop :=
  fe52OfBVList rs = fe52_add (fe52OfBVList as) (fe52OfBVList bs) ∧
  fe52Eval rs = fe52Eval as + fe52Eval bs ∧
  fe52Eval rs % p_secp256k1 = (fe52Eval as + fe52Eval bs) % p_secp256k1 ∧
  Fe52LooseBV rs

/-- Functional post-relation for `fe52_sub` (limb-exact + mod `p_secp256k1` over `Int` + loose). -/
def fe52SubRel (as bs rs : List (BitVec 64)) : Prop :=
  fe52OfBVList rs = fe52_sub (fe52OfBVList as) (fe52OfBVList bs) ∧
  (fe52Eval rs : Int) % (p_secp256k1 : Int) =
    ((fe52Eval as : Int) - (fe52Eval bs : Int)) % (p_secp256k1 : Int) ∧
  Fe52LooseBV rs

/-- Functional post-relation for `fe52_carry` (limb-exact + mod `p_secp256k1` + reduced/tight). -/
def fe52CarryRel (as rs : List (BitVec 64)) : Prop :=
  fe52OfBVList rs = fe52_carry (fe52OfBVList as) ∧
  fe52Eval rs % p_secp256k1 = fe52Eval as % p_secp256k1 ∧
  Fe52ReducedBV rs ∧ Fe52FiatOutBV rs ∧ Fe52TightBV rs

/-- Four-layout aliasing spec for `fe52_mul`. -/
def fe52MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 5 (fun as bs => Fe52LooseBV as ∧ Fe52LooseBV bs) fe52MulRel

/-- Two-layout aliasing spec for `fe52_sqr`. -/
def fe52SqrSpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 5 Fe52LooseBV fe52SqrRel

/-- Four-layout aliasing spec for `fe52_add`. -/
def fe52AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 5 (fun as bs => Fe52TightBV as ∧ Fe52TightBV bs) fe52AddRel

/-- Four-layout aliasing spec for `fe52_sub`. -/
def fe52SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 5 (fun as bs => Fe52TightBV as ∧ Fe52TightBV bs) fe52SubRel

/-- Two-layout aliasing spec for `fe52_carry`. -/
def fe52CarrySpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 5 Fe52LooseBV fe52CarryRel

/-- Module contract environment for `fe52Module`. -/
def fe52Env : Env
  | "fe52_mul",   [.bits 64, .bits 64, .bits 64], [] => fe52MulSpec
  | "fe52_sqr",   [.bits 64, .bits 64],           [] => fe52SqrSpec
  | "fe52_add",   [.bits 64, .bits 64, .bits 64], [] => fe52AddSpec
  | "fe52_sub",   [.bits 64, .bits 64, .bits 64], [] => fe52SubSpec
  | "fe52_carry", [.bits 64, .bits 64],           [] => fe52CarrySpec
  | _, _, _ => fun _ _ _ _ => False

/-- Computable gate checking that every expression in `es` fits in `< 2^64` under `B`. -/
def checkExprsFit64 (B : Nat → Nat × Nat) (es : List E) : Bool :=
  es.all fun e =>
    match e.rng B with
    | some (_, hi) => decide (hi < W64)
    | none => false

end

/-! ## 2. Computable Interval-Fit Gates & Limb-Exact `E.eval` Bridges -/

public section

theorem fe52MulExprs_fit64 : checkExprsFit64 fe52BinLooseB fe52MulExprs = true := by t_kernel_rfl
theorem fe52SqrExprs_fit64 : checkExprsFit64 fe52UnaryLooseB fe52SqrExprs = true := by t_kernel_rfl
theorem fe52AddExprs_fit64 : checkExprsFit64 fe52BinTightB fe52AddExprs = true := by t_kernel_rfl
theorem fe52SubExprs_fit64 : checkExprsFit64 fe52BinTightB fe52SubExprs = true := by t_kernel_rfl
theorem fe52CarryExprs_fit64 : checkExprsFit64 fe52UnaryLooseB fe52CarryExprs = true := by
  t_kernel_rfl

private theorem fe52MulExprs_len : fe52MulExprs.length = 5 := by t_kernel_rfl
private theorem fe52SqrExprs_len : fe52SqrExprs.length = 5 := by t_kernel_rfl
private theorem fe52AddExprs_len : fe52AddExprs.length = 5 := by t_kernel_rfl
private theorem fe52SubExprs_len : fe52SubExprs.length = 5 := by t_kernel_rfl
private theorem fe52CarryExprs_len : fe52CarryExprs.length = 5 := by t_kernel_rfl

private theorem checkExprsFit64_ok {B : Nat → Nat × Nat} {es : List E}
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

private def mkBinEnv5 (as bs : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 5 then (as[i]?.getD 0#64).toNat
  else if i < 10 then (bs[i - 5]?.getD 0#64).toNat
  else 0

private def mkUnaryEnv5 (as : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 5 then (as[i]?.getD 0#64).toNat else 0

private theorem fe52OfBVList_eq_of_match {ρ : Nat → Nat} {rs : List (BitVec 64)} {es : List E}
    {target : Fe52} (hrs : rs.length = 5) (hes : es.length = 5)
    (hmatch : ∀ (i : Nat) (hi : i < 5), (rs[i]'(hrs ▸ hi)).toNat = es[i].eval ρ)
    (heval : es.map (E.eval ρ) = target.toList.map Int.ofNat) :
    fe52OfBVList rs = target := by
  rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩ <;> simp at hrs
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩ <;> simp at hes
  rcases target with ⟨t0, t1, t2, t3, t4⟩
  simp only [Fe52.toList, List.map, List.cons.injEq, and_true] at heval
  have h0 : r0.toNat = t0 := Int.ofNat.inj ((hmatch 0 (by decide)).trans heval.1)
  have h1 : r1.toNat = t1 := Int.ofNat.inj ((hmatch 1 (by decide)).trans heval.2.1)
  have h2 : r2.toNat = t2 := Int.ofNat.inj ((hmatch 2 (by decide)).trans heval.2.2.1)
  have h3 : r3.toNat = t3 := Int.ofNat.inj ((hmatch 3 (by decide)).trans heval.2.2.2.1)
  have h4 : r4.toNat = t4 := Int.ofNat.inj ((hmatch 4 (by decide)).trans heval.2.2.2.2)
  simp [fe52OfBVList, h0, h1, h2, h3, h4]

private theorem eval_fe52ReduceCoreE (ρ : Nat → Nat)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 : E} {n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat}
    (h0 : d0.eval ρ = n0) (h1 : d1.eval ρ = n1) (h2 : d2.eval ρ = n2)
    (h3 : d3.eval ρ = n3) (h4 : d4.eval ρ = n4) (h5 : d5.eval ρ = n5)
    (h6 : d6.eval ρ = n6) (h7 : d7.eval ρ = n7) (h8 : d8.eval ρ = n8) :
    (fe52ReduceCoreE d0 d1 d2 d3 d4 d5 d6 d7 d8).map (E.eval ρ) =
      (fe52ReduceCore n0 n1 n2 n3 n4 n5 n6 n7 n8).toList.map Int.ofNat := by
  simp only [fe52ReduceCoreE, fe52ReduceCore, Fe52.toList, List.map, E.eval,
    h0, h1, h2, h3, h4, h5, h6, h7, h8,
    ← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.natCast_emod]
  rfl

private theorem eval_fe52MulExprs (as bs : List (BitVec 64)) :
    fe52MulExprs.map (E.eval (mkBinEnv5 as bs)) =
      (fe52_mul (fe52OfBVList as) (fe52OfBVList bs)).toList.map Int.ofNat := by
  unfold fe52MulExprs fe52_mul
  refine eval_fe52ReduceCoreE (mkBinEnv5 as bs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [E.eval, mkBinEnv5, fe52OfBVList]

private theorem eval_fe52SqrExprs (as : List (BitVec 64)) :
    fe52SqrExprs.map (E.eval (mkUnaryEnv5 as)) =
      (fe52_sqr (fe52OfBVList as)).toList.map Int.ofNat := by
  unfold fe52SqrExprs fe52_sqr
  refine eval_fe52ReduceCoreE (mkUnaryEnv5 as) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [E.eval, mkUnaryEnv5, fe52OfBVList]

private theorem eval_fe52AddExprs (as bs : List (BitVec 64)) :
    fe52AddExprs.map (E.eval (mkBinEnv5 as bs)) =
      (fe52_add (fe52OfBVList as) (fe52OfBVList bs)).toList.map Int.ofNat := by
  simp [fe52AddExprs, fe52_add, Fe52.toList, E.eval, mkBinEnv5, fe52OfBVList]

private theorem eval_fe52SubExprs (as bs : List (BitVec 64)) (hb : Fe52TightBV bs) :
    fe52SubExprs.map (E.eval (mkBinEnv5 as bs)) =
      (fe52_sub (fe52OfBVList as) (fe52OfBVList bs)).toList.map Int.ofNat := by
  have ⟨h0, h1, h2, h3, h4⟩ := fe52_sub_no_underflow (fe52OfBVList bs) hb
  simp only [fe52OfBVList] at h0 h1 h2 h3 h4
  have hev : ∀ (i : Nat), i < 5 →
      (mkBinEnv5 as bs i : Int) = (as[i]?.getD 0#64).toNat ∧
      (mkBinEnv5 as bs (5 + i) : Int) = (bs[i]?.getD 0#64).toNat := by
    intro i hi
    have hnot : ¬ (5 + i < 5) := by omega
    have hlt : 5 + i < 10 := by omega
    have hsub : 5 + i - 5 = i := by omega
    simp [mkBinEnv5, hi, hnot, hlt, hsub]
  have e0 := hev 0 (by decide)
  have e1 := hev 1 (by decide)
  have e2 := hev 2 (by decide)
  have e3 := hev 3 (by decide)
  have e4 := hev 4 (by decide)
  simp only [fe52SubExprs, fe52_sub, Fe52.toList, List.map, E.eval, fe52OfBVList,
    List.cons.injEq, and_true, Int.ofNat_eq_natCast]
  rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem eval_fe52CarryExprs (as : List (BitVec 64)) :
    fe52CarryExprs.map (E.eval (mkUnaryEnv5 as)) =
      (fe52_carry (fe52OfBVList as)).toList.map Int.ofNat := by
  simp only [fe52CarryExprs, fe52_carry, Fe52.toList, List.map, E.eval, mkUnaryEnv5, fe52OfBVList,
    ← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.natCast_emod]
  rfl

/-! ## 3. Generic Lowering-to-Spec Bridges for Binary & Unary `5×52` Kernels -/

private theorem fe52BinInputsAt {hi03 hi4 : Nat}
    {pa pb : BitVec 64} {as bs : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 5) (hbs : bs.length = 5)
    (hpa : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi)))
    (hpb : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pb + BitVec.ofNat 64 (8 * i)) = some (bs[i]'(hbs ▸ hi))) :
    InputsAt
      (fun i => if i < 4 then (0, hi03) else if i = 4 then (0, hi4)
        else if i < 9 then (0, hi03) else if i = 9 then (0, hi4) else (0, W64))
      (fe52BinIns (V := Val) pa pb) (mkBinEnv5 as bs) m := by
  intro i _ hlt
  have hi10 : i < 10 := by
    by_cases h : i < 10
    · exact h
    · have h1 : ¬ i < 4 := by omega
      have h2 : ¬ i = 4 := by omega
      have h3 : ¬ i < 9 := by omega
      have h4 : ¬ i = 9 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte] at hlt
      omega
  by_cases hi5 : i < 5
  · have hget : (fe52BinIns (V := Val) pa pb)[i]? = some (pa, i) := by
      match i, hi5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    refine ⟨pa, i, hget, ?_⟩
    have hge : as[i]? = some (as[i]'(has ▸ hi5)) := List.getElem?_eq_getElem (has ▸ hi5)
    have hbv : BitVec.ofNat 64 (mkBinEnv5 as bs i) = as[i]'(has ▸ hi5) := by
      simp only [mkBinEnv5, hi5, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpa i hi5
  · have hj5 : i - 5 < 5 := by omega
    have hget : (fe52BinIns (V := Val) pa pb)[i]? = some (pb, i - 5) := by
      match i, hi5, hi10 with | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => rfl
    refine ⟨pb, i - 5, hget, ?_⟩
    have hge : bs[i - 5]? = some (bs[i - 5]'(hbs ▸ hj5)) := List.getElem?_eq_getElem (hbs ▸ hj5)
    have hbv : BitVec.ofNat 64 (mkBinEnv5 as bs i) = bs[i - 5]'(hbs ▸ hj5) := by
      simp only [mkBinEnv5, hi5, hi10, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpb (i - 5) hj5

private theorem fe52UnaryInputsAt {hi03 hi4 : Nat}
    {pa : BitVec 64} {as : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 5)
    (hpa : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi))) :
    InputsAt
      (fun i => if i < 4 then (0, hi03) else if i = 4 then (0, hi4) else (0, W64))
      (fe52UnaryIns (V := Val) pa) (mkUnaryEnv5 as) m := by
  intro i _ hlt
  have hi5 : i < 5 := by
    by_cases h : i < 5
    · exact h
    · have h1 : ¬ i < 4 := by omega
      have h2 : ¬ i = 4 := by omega
      simp only [h1, h2, ↓reduceIte] at hlt
      omega
  have hget : (fe52UnaryIns (V := Val) pa)[i]? = some (pa, i) := by
    match i, hi5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  refine ⟨pa, i, hget, ?_⟩
  have hge : as[i]? = some (as[i]'(has ▸ hi5)) := List.getElem?_eq_getElem (has ▸ hi5)
  have hbv : BitVec.ofNat 64 (mkUnaryEnv5 as i) = as[i]'(has ▸ hi5) := by
    simp only [mkUnaryEnv5, hi5, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [hbv]; exact hpa i hi5

private theorem fe52BinBoundsOk {m : Nat} {as bs : List (BitVec 64)}
    (ha : Fe52Mag m (fe52OfBVList as)) (hb : Fe52Mag m (fe52OfBVList bs)) :
    ∀ i,
      ((if i < 4 then (0, 2 * m * 0xfffffffffffff)
        else if i = 4 then (0, 2 * m * 0xffffffffffff)
        else if i < 9 then (0, 2 * m * 0xfffffffffffff)
        else if i = 9 then (0, 2 * m * 0xffffffffffff)
        else (0, W64)).1 ≤ mkBinEnv5 as bs i) ∧
      (mkBinEnv5 as bs i ≤
        (if i < 4 then (0, 2 * m * 0xfffffffffffff)
         else if i = 4 then (0, 2 * m * 0xffffffffffff)
         else if i < 9 then (0, 2 * m * 0xfffffffffffff)
         else if i = 9 then (0, 2 * m * 0xffffffffffff)
         else (0, W64)).2) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  intro i
  match i with
  | 0 => exact ⟨Nat.zero_le _, ha0⟩
  | 1 => exact ⟨Nat.zero_le _, ha1⟩
  | 2 => exact ⟨Nat.zero_le _, ha2⟩
  | 3 => exact ⟨Nat.zero_le _, ha3⟩
  | 4 => exact ⟨Nat.zero_le _, ha4⟩
  | 5 => exact ⟨Nat.zero_le _, hb0⟩
  | 6 => exact ⟨Nat.zero_le _, hb1⟩
  | 7 => exact ⟨Nat.zero_le _, hb2⟩
  | 8 => exact ⟨Nat.zero_le _, hb3⟩
  | 9 => exact ⟨Nat.zero_le _, hb4⟩
  | n + 10 =>
    have h1 : ¬ (n + 10 < 4) := by omega
    have h2 : ¬ (n + 10 = 4) := by omega
    have h3 : ¬ (n + 10 < 9) := by omega
    have h4 : ¬ (n + 10 = 9) := by omega
    have h5 : ¬ (n + 10 < 5) := by omega
    have h6 : ¬ (n + 10 < 10) := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, mkBinEnv5]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem fe52UnaryBoundsOk {m : Nat} {as : List (BitVec 64)}
    (ha : Fe52Mag m (fe52OfBVList as)) :
    ∀ i,
      ((if i < 4 then (0, 2 * m * 0xfffffffffffff)
        else if i = 4 then (0, 2 * m * 0xffffffffffff)
        else (0, W64)).1 ≤ mkUnaryEnv5 as i) ∧
      (mkUnaryEnv5 as i ≤
        (if i < 4 then (0, 2 * m * 0xfffffffffffff)
         else if i = 4 then (0, 2 * m * 0xffffffffffff)
         else (0, W64)).2) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  intro i
  match i with
  | 0 => exact ⟨Nat.zero_le _, ha0⟩
  | 1 => exact ⟨Nat.zero_le _, ha1⟩
  | 2 => exact ⟨Nat.zero_le _, ha2⟩
  | 3 => exact ⟨Nat.zero_le _, ha3⟩
  | 4 => exact ⟨Nat.zero_le _, ha4⟩
  | n + 5 =>
    have h1 : ¬ (n + 5 < 4) := by omega
    have h2 : ¬ (n + 5 = 4) := by omega
    have h3 : ¬ (n + 5 < 5) := by omega
    simp only [h1, h2, h3, ↓reduceIte, mkUnaryEnv5]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem eval_fe52BinCore {Γ : Env} {B : Nat → Nat × Nat} {mag : Nat}
    {es : List E} {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hBdef : B = fun i =>
      if i < 4 then (0, 2 * mag * 0xfffffffffffff)
      else if i = 4 then (0, 2 * mag * 0xffffffffffff)
      else if i < 9 then (0, 2 * mag * 0xfffffffffffff)
      else if i = 9 then (0, 2 * mag * 0xffffffffffff)
      else (0, W64))
    (hesLen : es.length = 5)
    (hchk : checkExprsFit64 B es = true)
    (hrel : ∀ (as bs rs : List (BitVec 64)), as.length = 5 → bs.length = 5 →
      (hrs : rs.length = 5) → Fe52Mag mag (fe52OfBVList as) → Fe52Mag mag (fe52OfBVList bs) →
      (∀ (i : Nat) (hi : i < 5),
        (rs[i]'(hrs ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkBinEnv5 as bs)) →
      Rel as bs rs) :
    ∀ args m Q X,
      binAllLayoutsSpec 5
        (fun as bs => Fe52Mag mag (fe52OfBVList as) ∧ Fe52Mag mag (fe52OfBVList bs))
        Rel args m Q X →
      Func.wp Γ (mkFe52BinLowerFn B es) args m Q X := by
  subst hBdef
  let B := fun i =>
    if i < 4 then (0, 2 * mag * 0xfffffffffffff)
    else if i = 4 then (0, 2 * mag * 0xffffffffffff)
    else if i < 9 then (0, 2 * mag * 0xfffffffffffff)
    else if i = 9 then (0, 2 * mag * 0xffffffffffff)
    else (0, W64)
  have hcs := checkExprsFit64_ok (B := B) hchk
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB := fe52BinBoundsOk ha hb
  have hin := fe52BinInputsAt (hi03 := 2 * mag * 0xfffffffffffff)
    (hi4 := 2 * mag * 0xffffffffffff) has hbs hpa hpb
  dsimp only [Func.wp, mkFe52BinLowerFn]
  refine lowerListK_spec (B := B) hB hcs hin (CacheOk.nil B _) fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, hesLen]
  have hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrsLen ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkBinEnv5 as bs) := by
    intro i hi
    have hsi := hslots i (hesLen.symm ▸ hi)
    simpa [rs] using hsi.2.2
  exact hQ rs m' hrsLen (hrel as bs rs has hbs hrsLen ha hb hmatch) hm'

private theorem eval_fe52UnaryCore {Γ : Env} {B : Nat → Nat × Nat} {mag : Nat}
    {es : List E} {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hBdef : B = fun i =>
      if i < 4 then (0, 2 * mag * 0xfffffffffffff)
      else if i = 4 then (0, 2 * mag * 0xffffffffffff)
      else (0, W64))
    (hesLen : es.length = 5)
    (hchk : checkExprsFit64 B es = true)
    (hrel : ∀ (as rs : List (BitVec 64)), as.length = 5 → (hrs : rs.length = 5) →
      Fe52Mag mag (fe52OfBVList as) →
      (∀ (i : Nat) (hi : i < 5),
        (rs[i]'(hrs ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkUnaryEnv5 as)) →
      Rel as rs) :
    ∀ args m Q X,
      unaryAllLayoutsSpec 5 (fun as => Fe52Mag mag (fe52OfBVList as)) Rel args m Q X →
      Func.wp Γ (mkFe52UnaryLowerFn B es) args m Q X := by
  subst hBdef
  let B := fun i =>
    if i < 4 then (0, 2 * mag * 0xfffffffffffff)
    else if i = 4 then (0, 2 * mag * 0xffffffffffff)
    else (0, W64)
  have hcs := checkExprsFit64_ok (B := B) hchk
  refine unaryAllLayouts_prove fun out pa as out0 Rout m Q X has hout0 ha hpa hm hQ => ?_
  have hB := fe52UnaryBoundsOk ha
  have hin := fe52UnaryInputsAt (hi03 := 2 * mag * 0xfffffffffffff)
    (hi4 := 2 * mag * 0xffffffffffff) has hpa
  dsimp only [Func.wp, mkFe52UnaryLowerFn]
  refine lowerListK_spec (B := B) hB hcs hin (CacheOk.nil B _) fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, hesLen]
  have hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrsLen ▸ hi)).toNat = (es[i]'(hesLen ▸ hi)).eval (mkUnaryEnv5 as) := by
    intro i hi
    have hsi := hslots i (hesLen.symm ▸ hi)
    simpa [rs] using hsi.2.2
  exact hQ rs m' hrsLen (hrel as rs has hrsLen ha hmatch) hm'

/-! ## 4. Normative Correctness Theorems (`fe52_*_correct`) -/

private theorem fe52BinLooseB_eq :
    fe52BinLooseB = fun i =>
      if i < 4 then (0, 2 * 8 * 0xfffffffffffff)
      else if i = 4 then (0, 2 * 8 * 0xffffffffffff)
      else if i < 9 then (0, 2 * 8 * 0xfffffffffffff)
      else if i = 9 then (0, 2 * 8 * 0xffffffffffff)
      else (0, W64) := rfl

private theorem fe52BinTightB_eq :
    fe52BinTightB = fun i =>
      if i < 4 then (0, 2 * 1 * 0xfffffffffffff)
      else if i = 4 then (0, 2 * 1 * 0xffffffffffff)
      else if i < 9 then (0, 2 * 1 * 0xfffffffffffff)
      else if i = 9 then (0, 2 * 1 * 0xffffffffffff)
      else (0, W64) := rfl

private theorem fe52UnaryLooseB_eq :
    fe52UnaryLooseB = fun i =>
      if i < 4 then (0, 2 * 8 * 0xfffffffffffff)
      else if i = 4 then (0, 2 * 8 * 0xffffffffffff)
      else (0, W64) := rfl

/-- Normative functional correctness of `fe52Mul` across all 4 aliasing layouts. -/
theorem fe52_mul_correct (Γ : Env) :
    ∀ args m Q X, fe52MulSpec args m Q X → Func.spec Γ fe52Mul args m Q X := by
  unfold Func.spec fe52Mul fe52MulSpec Fe52LooseBV
  refine eval_fe52BinCore (mag := 8) fe52BinLooseB_eq fe52MulExprs_len fe52MulExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq : fe52OfBVList rs = fe52_mul (fe52OfBVList as) (fe52OfBVList bs) :=
    fe52OfBVList_eq_of_match hrs fe52MulExprs_len hmatch (eval_fe52MulExprs as bs)
  have hbd := fe52_mul_bounds_and_dag (fe52OfBVList as) (fe52OfBVList bs) ha hb
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · unfold fe52Eval; rw [heq]; exact fe52_mul_eval_mod _ _
  · unfold Fe52ReducedBV; rw [heq]; exact hbd.1
  · unfold Fe52FiatOutBV; rw [heq]; exact hbd.2.1
  · unfold Fe52TightBV; rw [heq]; exact hbd.2.2.1

/-- Arbitrary-schedule correctness of `fe52MulSched` for any `(order, swap, reload)`. -/
theorem fe52_mulSched_correct (Γ : Env) (order swap : List Nat) (reload : Bool) :
    ∀ args m Q X, fe52MulSpec args m Q X →
      Func.spec Γ (fe52MulSched order swap reload) args m Q X := by
  have hcs := checkExprsFit64_ok fe52MulExprs_fit64
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB : ∀ i, (fe52BinLooseB i).1 ≤ mkBinEnv5 as bs i ∧
      mkBinEnv5 as bs i ≤ (fe52BinLooseB i).2 := by
    rw [fe52BinLooseB_eq]; exact fe52BinBoundsOk ha hb
  have hin : InputsAt fe52BinLooseB (fe52BinIns (V := Val) pa pb) (mkBinEnv5 as bs) m := by
    rw [fe52BinLooseB_eq]; exact fe52BinInputsAt has hbs hpa hpb
  dsimp only [Func.spec, Func.wp, fe52MulSched]
  refine lowerListSchedK_spec order swap reload hB hcs hin (CacheOk.nil _ _)
    fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, fe52MulExprs_len]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, fe52MulExprs_len]
  have hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrsLen ▸ hi)).toNat = fe52MulExprs[i].eval (mkBinEnv5 as bs) := by
    intro i hi
    have hsi := hslots i (fe52MulExprs_len.symm ▸ hi)
    simp only [rs, List.getElem_map]
    exact hsi.2.2
  have heq : fe52OfBVList rs = fe52_mul (fe52OfBVList as) (fe52OfBVList bs) :=
    fe52OfBVList_eq_of_match hrsLen fe52MulExprs_len hmatch (eval_fe52MulExprs as bs)
  have hbd := fe52_mul_bounds_and_dag (fe52OfBVList as) (fe52OfBVList bs) ha hb
  refine hQ rs m' hrsLen ⟨heq, ?_, ?_, ?_, ?_⟩ hm'
  · unfold fe52Eval; rw [heq]; exact fe52_mul_eval_mod _ _
  · unfold Fe52ReducedBV; rw [heq]; exact hbd.1
  · unfold Fe52FiatOutBV; rw [heq]; exact hbd.2.1
  · unfold Fe52TightBV; rw [heq]; exact hbd.2.2.1

/-- Normative functional correctness of `fe52Sqr` across both aliasing layouts. -/
theorem fe52_sqr_correct (Γ : Env) :
    ∀ args m Q X, fe52SqrSpec args m Q X → Func.spec Γ fe52Sqr args m Q X := by
  unfold Func.spec fe52Sqr fe52SqrSpec Fe52LooseBV
  refine eval_fe52UnaryCore (mag := 8) fe52UnaryLooseB_eq fe52SqrExprs_len fe52SqrExprs_fit64 ?_
  intro as rs _ hrs ha hmatch
  have heq : fe52OfBVList rs = fe52_sqr (fe52OfBVList as) :=
    fe52OfBVList_eq_of_match hrs fe52SqrExprs_len hmatch (eval_fe52SqrExprs as)
  have hbd := fe52_sqr_bounds_and_dag (fe52OfBVList as) ha
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · unfold fe52Eval; rw [heq]; exact fe52_sqr_eval_mod _
  · unfold Fe52ReducedBV; rw [heq]; exact hbd.1
  · unfold Fe52FiatOutBV; rw [heq]; exact hbd.2.1
  · unfold Fe52TightBV; rw [heq]; exact hbd.2.2.1

/-- Normative functional correctness of `fe52Add` across all 4 aliasing layouts. -/
theorem fe52_add_correct (Γ : Env) :
    ∀ args m Q X, fe52AddSpec args m Q X → Func.spec Γ fe52Add args m Q X := by
  unfold Func.spec fe52Add fe52AddSpec Fe52TightBV
  refine eval_fe52BinCore (mag := 1) fe52BinTightB_eq fe52AddExprs_len fe52AddExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq : fe52OfBVList rs = fe52_add (fe52OfBVList as) (fe52OfBVList bs) :=
    fe52OfBVList_eq_of_match hrs fe52AddExprs_len hmatch (eval_fe52AddExprs as bs)
  have hbd := fe52_add_bounds_of_tight (fe52OfBVList as) (fe52OfBVList bs) ha hb
  refine ⟨heq, ?_, ?_, ?_⟩
  · unfold fe52Eval; rw [heq]; exact fe52_add_eval _ _
  · unfold fe52Eval; rw [heq]; exact fe52_add_eval_mod _ _
  · unfold Fe52LooseBV; rw [heq]; exact hbd.2.1

/-- Normative functional correctness of `fe52Sub` across all 4 aliasing layouts. -/
theorem fe52_sub_correct (Γ : Env) :
    ∀ args m Q X, fe52SubSpec args m Q X → Func.spec Γ fe52Sub args m Q X := by
  unfold Func.spec fe52Sub fe52SubSpec Fe52TightBV
  refine eval_fe52BinCore (mag := 1) fe52BinTightB_eq fe52SubExprs_len fe52SubExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq : fe52OfBVList rs = fe52_sub (fe52OfBVList as) (fe52OfBVList bs) :=
    fe52OfBVList_eq_of_match hrs fe52SubExprs_len hmatch (eval_fe52SubExprs as bs hb)
  have hbd := fe52_sub_bounds_of_tight (fe52OfBVList as) (fe52OfBVList bs) ha hb
  refine ⟨heq, ?_, ?_⟩
  · unfold fe52Eval; rw [heq]; exact fe52_sub_eval_mod_int _ _ hb
  · unfold Fe52LooseBV; rw [heq]; exact hbd.2.1

/-- Normative functional correctness of `fe52Carry` across both aliasing layouts. -/
theorem fe52_carry_correct (Γ : Env) :
    ∀ args m Q X, fe52CarrySpec args m Q X → Func.spec Γ fe52Carry args m Q X := by
  unfold Func.spec fe52Carry fe52CarrySpec Fe52LooseBV
  refine eval_fe52UnaryCore (mag := 8) fe52UnaryLooseB_eq fe52CarryExprs_len
    fe52CarryExprs_fit64 ?_
  intro as rs _ hrs ha hmatch
  have heq : fe52OfBVList rs = fe52_carry (fe52OfBVList as) :=
    fe52OfBVList_eq_of_match hrs fe52CarryExprs_len hmatch (eval_fe52CarryExprs as)
  have hbd := fe52_carry_bounds_and_dag (fe52OfBVList as) ha
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · unfold fe52Eval; rw [heq]; exact fe52_carry_eval_mod _
  · unfold Fe52ReducedBV; rw [heq]; exact hbd.1
  · unfold Fe52FiatOutBV; rw [heq]; exact hbd.2.1
  · unfold Fe52TightBV; rw [heq]; exact hbd.2.2.1

/-! ## 5. Parametric `Fn.Wf` & `fe52_moduleOk` -/

private theorem fe52BinInsRel {V₁ V₂ : Ty → Type}
    {out₁ pa₁ pb₁ : V₁ i64} {out₂ pa₂ pb₂ : V₂ i64} :
    InsRel (Tup.zip (as := [i64, i64, i64]) (out₁, pa₁, pb₁, ()) (out₂, pa₂, pb₂, ()))
      (fe52BinIns pa₁ pb₁) (fe52BinIns pa₂ pb₂) := by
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

private theorem fe52UnaryInsRel {V₁ V₂ : Ty → Type}
    {out₁ pa₁ : V₁ i64} {out₂ pa₂ : V₂ i64} :
    InsRel (Tup.zip (as := [i64, i64]) (out₁, pa₁, ()) (out₂, pa₂, ()))
      (fe52UnaryIns pa₁) (fe52UnaryIns pa₂) := by
  refine ⟨rfl, fun i => ?_⟩
  have hpa : ⟨i64, pa₁, pa₂⟩ ∈
      Tup.zip (as := [i64, i64]) (out₁, pa₁, ()) (out₂, pa₂, ()) :=
    List.Mem.tail _ (List.Mem.head _)
  match i with
  | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, hpa⟩
  | _ + 5 => trivial

private theorem fe52BinLowerFn_wf (B : Nat → Nat × Nat) (es : List E) :
    Func.Wf (mkFe52BinLowerFn B es) := by
  intro V₁ V₂ L₁ L₂ ⟨out₁, pa₁, pb₁, ⟨⟩⟩ ⟨out₂, pa₂, pb₂, ⟨⟩⟩
  refine lowerListK_wf es fe52BinInsRel .nil fun G' ss₁ ss₂ _ _ hsub hss _ => ?_
  refine storeArgsK_wf (hsub _ (List.Mem.head _)) ?_ (fun _ _ => .ret .nil)
  exact slotListRel_loArg hss .nil (fun ha hr => .cons ha hr)

private theorem fe52UnaryLowerFn_wf (B : Nat → Nat × Nat) (es : List E) :
    Func.Wf (mkFe52UnaryLowerFn B es) := by
  intro V₁ V₂ L₁ L₂ ⟨out₁, pa₁, ⟨⟩⟩ ⟨out₂, pa₂, ⟨⟩⟩
  refine lowerListK_wf es fe52UnaryInsRel .nil fun G' ss₁ ss₂ _ _ hsub hss _ => ?_
  refine storeArgsK_wf (hsub _ (List.Mem.head _)) ?_ (fun _ _ => .ret .nil)
  exact slotListRel_loArg hss .nil (fun ha hr => .cons ha hr)

theorem fe52Mul_wf : Fn.Wf fe52MulFn := by
  unfold Fn.Wf fe52MulFn fe52Mul; exact fe52BinLowerFn_wf fe52BinLooseB fe52MulExprs
theorem fe52Sqr_wf : Fn.Wf fe52SqrFn := by
  unfold Fn.Wf fe52SqrFn fe52Sqr; exact fe52UnaryLowerFn_wf fe52UnaryLooseB fe52SqrExprs
theorem fe52Add_wf : Fn.Wf fe52AddFn := by
  unfold Fn.Wf fe52AddFn fe52Add; exact fe52BinLowerFn_wf fe52BinTightB fe52AddExprs
theorem fe52Sub_wf : Fn.Wf fe52SubFn := by
  unfold Fn.Wf fe52SubFn fe52Sub; exact fe52BinLowerFn_wf fe52BinTightB fe52SubExprs
theorem fe52Carry_wf : Fn.Wf fe52CarryFn := by
  unfold Fn.Wf fe52CarryFn fe52Carry; exact fe52UnaryLowerFn_wf fe52UnaryLooseB fe52CarryExprs

private theorem fe52Module_acyclic : fe52Module.checkAcyclic = true := by t_kernel_rfl

/-- Normative closed `ModuleOk` certificate for all 5 Secp256k1 5×52 kernels (`<= std3`). -/
theorem fe52_moduleOk : ModuleOk fe52Env fe52Module :=
  Module.moduleOk_of_checkAcyclic fe52Module_acyclic
    (fun _ h => by
      simp only [fe52Module, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe52Mul_wf
      · exact fe52Sqr_wf
      · exact fe52Add_wf
      · exact fe52Sub_wf
      · exact fe52Carry_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe52Module, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe52_mul_correct fe52Env xs m Q X hc
      · exact fe52_sqr_correct fe52Env xs m Q X hc
      · exact fe52_add_correct fe52Env xs m Q X hc
      · exact fe52_sub_correct fe52Env xs m Q X hc
      · exact fe52_carry_correct fe52Env xs m Q X hc)

end

/-! ## 6. Generic `LowerK` DOIT Constant-Time (`ObsSem.ct`, `Func.IsCT`, & `fnIsDoitSafe`) -/

@[expose] public section

/-- Static cache-key lookup matching `Cache.lookup` (depends only on `E` keys, never secrets). -/
def keysHas (keys : List E) (e : E) : Bool :=
  match keys with
  | [] => false
  | e' :: rest => if E.beq e' e then true else keysHas rest e

/-- Public leakage trace appended by `lowerRecK` (depends solely on pointers, offsets, and AST). -/
def lowerRecKLeak (ins : List (BitVec 64 × Nat)) (swapPred : E → Bool) (reload : Bool) :
    E → List E → LeakTrace × List E
  | .var i, keys =>
    if !reload then
      if keysHas keys (.var i) then ([], keys)
      else
        match ins[i]? with
        | some (p, off) => ([.load i64 (p + BitVec.ofNat 64 (8 * off))], .var i :: keys)
        | none => ([], keys)
    else
      match ins[i]? with
      | some (p, off) => ([.load i64 (p + BitVec.ofNat 64 (8 * off))], keys)
      | none => ([], keys)
  | .const _, keys => ([], keys)
  | .add a b, keys =>
    let e := E.add a b
    if keysHas keys e then ([], keys)
    else if swapPred e then
      let (t1, k1) := lowerRecKLeak ins swapPred reload b keys
      let (t2, k2) := lowerRecKLeak ins swapPred reload a k1
      (t1 ++ t2, e :: k2)
    else
      let (t1, k1) := lowerRecKLeak ins swapPred reload a keys
      let (t2, k2) := lowerRecKLeak ins swapPred reload b k1
      (t1 ++ t2, e :: k2)
  | .sub a b, keys =>
    let e := E.sub a b
    if keysHas keys e then ([], keys)
    else
      let (t1, k1) := lowerRecKLeak ins swapPred reload a keys
      let (t2, k2) := lowerRecKLeak ins swapPred reload b k1
      (t1 ++ t2, e :: k2)
  | .mul a b, keys =>
    let e := E.mul a b
    if keysHas keys e then ([], keys)
    else if swapPred e then
      let (t1, k1) := lowerRecKLeak ins swapPred reload b keys
      let (t2, k2) := lowerRecKLeak ins swapPred reload a k1
      (t1 ++ t2, e :: k2)
    else
      let (t1, k1) := lowerRecKLeak ins swapPred reload a keys
      let (t2, k2) := lowerRecKLeak ins swapPred reload b k1
      (t1 ++ t2, e :: k2)
  | .shr a sh, keys =>
    let e := E.shr a sh
    if keysHas keys e then ([], keys)
    else
      let (t1, k1) := lowerRecKLeak ins swapPred reload a keys
      (t1, e :: k1)
  | .low a sh, keys =>
    let e := E.low a sh
    if keysHas keys e then ([], keys)
    else
      let (t1, k1) := lowerRecKLeak ins swapPred reload a keys
      (t1, e :: k1)

/-- Public leakage trace appended by `lowerListK`. -/
def lowerListKLeak (ins : List (BitVec 64 × Nat)) (swapPred : E → Bool) (reload : Bool) :
    List E → List E → LeakTrace × List E
  | [], keys => ([], keys)
  | e :: rest, keys =>
    let (t1, k1) := lowerRecKLeak ins swapPred reload e keys
    let (t2, k2) := lowerListKLeak ins swapPred reload rest k1
    (t1 ++ t2, k2)

/-- Public store leakage trace appended by `storeArgsFromK p off` for `n` 64-bit limbs. -/
def storeArgsLeak (p : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => []
  | off, n + 1 => .store i64 (p + BitVec.ofNat 64 (8 * off)) :: storeArgsLeak p (off + 1) n

/-- Public leakage trace for a binary `5×52` `LowerK` kernel (`(out, pa, pb)`). -/
def fe52BinLeak (es : List E) (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  let (out, pa, pb) := pub
  (lowerListKLeak (fe52BinIns (V := Val) pa pb) (fun _ => false) false es []).1 ++
    storeArgsLeak out 0 es.length

/-- Public leakage trace for a unary `5×52` `LowerK` kernel (`(out, pa)`). -/
def fe52UnaryLeak (es : List E) (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  let (out, pa) := pub
  (lowerListKLeak (fe52UnaryIns (V := Val) pa) (fun _ => false) false es []).1 ++
    storeArgsLeak out 0 es.length

/-- Secret input state for `Func.IsCT` on binary `5×52` kernels: arbitrary memory `m` containing
mapped 5-limb buffers at `(out, pa, pb)` (any aliasing layout) with arbitrary secret limb values. -/
structure Fe52BinSec where
  m : Mem 64

/-- Secret input state for `Func.IsCT` on unary `5×52` kernels. -/
structure Fe52UnarySec where
  m : Mem 64

/-- Validity predicate for `fe52Bin` CT proof: all 5 limbs at `pa` and `pb` are readable and the
5 output slots at `out` are writable (holds for all 4 aliasing layouts, regardless of values). -/
def Fe52BinCtValid (pub : BitVec 64 × BitVec 64 × BitVec 64) (sec : Fe52BinSec) : Prop :=
  let (out, pa, pb) := pub
  (∀ i < 5, ∃ v, loadVal sec.m i64 (pa + BitVec.ofNat 64 (8 * i)) = some v) ∧
  (∀ i < 5, ∃ v, loadVal sec.m i64 (pb + BitVec.ofNat 64 (8 * i)) = some v) ∧
  ∃ old R, old.length = 5 ∧ (array64 out old ⋆ R) sec.m

/-- Validity predicate for `fe52Unary` CT proof. -/
def Fe52UnaryCtValid (pub : BitVec 64 × BitVec 64) (sec : Fe52UnarySec) : Prop :=
  let (out, pa) := pub
  (∀ i < 5, ∃ v, loadVal sec.m i64 (pa + BitVec.ofNat 64 (8 * i)) = some v) ∧
  ∃ old R, old.length = 5 ∧ (array64 out old ⋆ R) sec.m

end

public section

private theorem cacheLookup_isSome_eq_keysHas {V : Ty → Type} (cache : Cache V) (e : E) :
    (Cache.lookup cache e).isSome = keysHas (cache.map Prod.fst) e := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e', r', s'⟩
    simp only [Cache.lookup, List.map_cons, keysHas]
    cases E.beq e' e <;> simp [ih]

private theorem emitLoadLimb_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {off : Nat} {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hload : ∃ v, loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some v)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m
      (tr ++ [.load i64 (p + BitVec.ofNat 64 (8 * off))])) :
    wpGen ObsSem.ct Γ Q X (emitLoadLimb p off k) m tr := by
  rcases hload with ⟨v, hv⟩
  unfold emitLoadLimb
  by_cases hoff : off = 0
  · subst hoff
    simp only [beq_self_eq_true, ↓reduceIte]
    have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
    rw [h0] at hv
    refine ⟨v, hv, ?_⟩
    change wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load i64 p])
    simpa [h0] using hk v
  · simp only [beq_iff_eq, hoff, ↓reduceIte]
    refine ⟨rfl, v, hv, ?_⟩
    exact hk v

private theorem emitAddW_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitAddW sa sb k) m tr := by
  cases sa <;> cases sb <;> unfold emitAddW
  all_goals first | exact hk _ | exact ⟨rfl, hk _⟩

private theorem emitAddD_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitAddD sa sb k) m tr := by
  cases sa <;> cases sb <;> unfold emitAddD
  all_goals exact ⟨rfl, rfl, hk _⟩

private theorem emitSubW_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitSubW sa sb k) m tr := by
  cases sa <;> cases sb <;> unfold emitSubW
  all_goals first | exact hk _ | exact ⟨rfl, hk _⟩

private theorem emitMulW_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitMulW sa sb k) m tr := by
  cases sa <;> cases sb <;> unfold emitMulW
  all_goals first | exact hk _ | exact ⟨rfl, hk _⟩

private theorem emitMulD_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitMulD sa sb k) m tr := by
  unfold emitMulD
  exact ⟨rfl, hk _⟩

private theorem emitShr_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa : Slot Val) (sh : Nat) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitShr sa sh k) m tr := by
  cases sa with
  | k _ => dsimp only [emitShr]; split <;> exact hk _
  | w _ =>
    dsimp only [emitShr]
    split
    · exact hk _
    · split
      · exact ⟨rfl, hk _⟩
      · exact hk _
  | d _ _ =>
    dsimp only [emitShr]
    split
    · exact hk _
    · split
      · exact ⟨rfl, hk _⟩
      · split
        · exact hk _
        · split
          · exact ⟨rfl, hk _⟩
          · exact hk _

private theorem emitLow_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (sa : Slot Val) (sh : Nat) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitLow sa sh k) m tr := by
  unfold emitLow
  split
  · exact hk _
  · split
    · cases sa <;> exact hk _
    · cases sa with
      | k _ => exact hk _
      | w _ | d _ _ => exact ⟨rfl, hk _⟩

/-- Structural `ObsSem.ct` induction for `lowerRecK`: leakage depends solely on `(ins, swapPred,
reload, e, cache.map Prod.fst)` and never on secret limb values. -/
theorem lowerRecK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)}
    {swapPred : E → Bool} {reload : Bool}
    (hins : ∀ (i : Nat) p off, ins[i]? = some (p, off) →
      ∃ v, loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some v) :
    ∀ (e : E) (cache : Cache Val) (tr : LeakTrace)
      (k : (Nat × Nat) → Slot Val → Cache Val → Expr Val (ContG LeakTrace) rs),
      (∀ r s cache', cache'.map Prod.fst =
          (lowerRecKLeak ins swapPred reload e (cache.map Prod.fst)).2 →
        wpGen ObsSem.ct Γ Q X (k r s cache') m
          (tr ++ (lowerRecKLeak ins swapPred reload e (cache.map Prod.fst)).1)) →
      wpGen ObsSem.ct Γ Q X (lowerRecK B ins swapPred reload e cache k) m tr
  | .var i, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases reload with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hk ⊢
      have hlu := cacheLookup_isSome_eq_keysHas cache (.var i)
      cases h : Cache.lookup cache (.var i) with
      | some prs =>
        rw [h] at hlu
        simp only [Option.isSome_some] at hlu
        simp only [← hlu, ↓reduceIte] at hk
        dsimp only
        simpa using hk prs.1 prs.2 cache rfl
      | none =>
        rw [h] at hlu
        simp only [Option.isSome_none] at hlu
        simp only [← hlu, Bool.false_eq_true, ↓reduceIte] at hk
        cases hg : ins[i]? with
        | none =>
          simp only [hg] at hk
          dsimp only
          simpa using hk (B i) (.k 0#64) cache rfl
        | some po =>
          rcases po with ⟨p, off⟩
          simp only [hg] at hk
          refine emitLoadLimb_ct (hins i p off hg) fun x => ?_
          exact hk (B i) (.w x) ((.var i, B i, .w x) :: cache) rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      cases hg : ins[i]? with
      | none =>
        simp only [hg] at hk
        dsimp only
        simpa using hk (B i) (.k 0#64) cache rfl
      | some po =>
        rcases po with ⟨p, off⟩
        simp only [hg] at hk
        refine emitLoadLimb_ct (hins i p off hg) fun x => ?_
        exact hk (B i) (.w x) cache rfl
  | .const c, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    simpa using hk (c, c) (.k (BitVec.ofNat 64 c)) cache rfl
  | .add a b, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    have hlu := cacheLookup_isSome_eq_keysHas cache (.add a b)
    cases h : Cache.lookup cache (.add a b) with
    | some prs =>
      rw [h] at hlu
      simp only [Option.isSome_some] at hlu
      simp only [← hlu, ↓reduceIte] at hk
      dsimp only
      simpa using hk prs.1 prs.2 cache rfl
    | none =>
      rw [h] at hlu
      simp only [Option.isSome_none] at hlu
      simp only [← hlu, Bool.false_eq_true, ↓reduceIte] at hk
      cases hsw : swapPred (.add a b) with
      | true =>
        simp only [hsw, ↓reduceIte] at hk ⊢
        refine lowerRecK_ct hins b cache tr _ fun r1 s1 c1 hc1 => ?_
        refine lowerRecK_ct hins a c1 _ _ fun r2 s2 c2 hc2 => ?_
        have hstep : ∀ s, wpGen ObsSem.ct Γ Q X
            (k (r2.1 + r1.1, r2.2 + r1.2) s ((.add a b, (r2.1 + r1.1, r2.2 + r1.2), s) :: c2))
            m (tr ++ (lowerRecKLeak ins swapPred reload b (cache.map Prod.fst)).1 ++
              (lowerRecKLeak ins swapPred reload a (c1.map Prod.fst)).1) := by
          intro s
          rw [hc1, List.append_assoc]
          exact hk _ s _ (by simp [hc2, hc1])
        split
        · exact emitAddD_ct s1 s2 _ hstep
        · exact emitAddW_ct s1 s2 _ hstep
      | false =>
        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        refine lowerRecK_ct hins a cache tr _ fun r1 s1 c1 hc1 => ?_
        refine lowerRecK_ct hins b c1 _ _ fun r2 s2 c2 hc2 => ?_
        have hstep : ∀ s, wpGen ObsSem.ct Γ Q X
            (k (r1.1 + r2.1, r1.2 + r2.2) s ((.add a b, (r1.1 + r2.1, r1.2 + r2.2), s) :: c2))
            m (tr ++ (lowerRecKLeak ins swapPred reload a (cache.map Prod.fst)).1 ++
              (lowerRecKLeak ins swapPred reload b (c1.map Prod.fst)).1) := by
          intro s
          rw [hc1, List.append_assoc]
          exact hk _ s _ (by simp [hc2, hc1])
        split
        · exact emitAddD_ct s1 s2 _ hstep
        · exact emitAddW_ct s1 s2 _ hstep
  | .sub a b, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    have hlu := cacheLookup_isSome_eq_keysHas cache (.sub a b)
    cases h : Cache.lookup cache (.sub a b) with
    | some prs =>
      rw [h] at hlu
      simp only [Option.isSome_some] at hlu
      simp only [← hlu, ↓reduceIte] at hk
      dsimp only
      simpa using hk prs.1 prs.2 cache rfl
    | none =>
      rw [h] at hlu
      simp only [Option.isSome_none] at hlu
      simp only [← hlu, Bool.false_eq_true, ↓reduceIte] at hk
      refine lowerRecK_ct hins a cache tr _ fun r1 s1 c1 hc1 => ?_
      refine lowerRecK_ct hins b c1 _ _ fun r2 s2 c2 hc2 => ?_
      refine emitSubW_ct s1 s2 _ fun s => ?_
      rw [hc1, List.append_assoc]
      exact hk _ s _ (by simp [hc2, hc1])
  | .mul a b, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    have hlu := cacheLookup_isSome_eq_keysHas cache (.mul a b)
    cases h : Cache.lookup cache (.mul a b) with
    | some prs =>
      rw [h] at hlu
      simp only [Option.isSome_some] at hlu
      simp only [← hlu, ↓reduceIte] at hk
      dsimp only
      simpa using hk prs.1 prs.2 cache rfl
    | none =>
      rw [h] at hlu
      simp only [Option.isSome_none] at hlu
      simp only [← hlu, Bool.false_eq_true, ↓reduceIte] at hk
      cases hsw : swapPred (.mul a b) with
      | true =>
        simp only [hsw, ↓reduceIte] at hk ⊢
        refine lowerRecK_ct hins b cache tr _ fun r1 s1 c1 hc1 => ?_
        refine lowerRecK_ct hins a c1 _ _ fun r2 s2 c2 hc2 => ?_
        have hstep : ∀ s, wpGen ObsSem.ct Γ Q X
            (k (r2.1 * r1.1, r2.2 * r1.2) s ((.mul a b, (r2.1 * r1.1, r2.2 * r1.2), s) :: c2))
            m (tr ++ (lowerRecKLeak ins swapPred reload b (cache.map Prod.fst)).1 ++
              (lowerRecKLeak ins swapPred reload a (c1.map Prod.fst)).1) := by
          intro s
          rw [hc1, List.append_assoc]
          exact hk _ s _ (by simp [hc2, hc1])
        split
        · exact emitMulD_ct s1 s2 _ hstep
        · exact emitMulW_ct s1 s2 _ hstep
      | false =>
        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        refine lowerRecK_ct hins a cache tr _ fun r1 s1 c1 hc1 => ?_
        refine lowerRecK_ct hins b c1 _ _ fun r2 s2 c2 hc2 => ?_
        have hstep : ∀ s, wpGen ObsSem.ct Γ Q X
            (k (r1.1 * r2.1, r1.2 * r2.2) s ((.mul a b, (r1.1 * r2.1, r1.2 * r2.2), s) :: c2))
            m (tr ++ (lowerRecKLeak ins swapPred reload a (cache.map Prod.fst)).1 ++
              (lowerRecKLeak ins swapPred reload b (c1.map Prod.fst)).1) := by
          intro s
          rw [hc1, List.append_assoc]
          exact hk _ s _ (by simp [hc2, hc1])
        split
        · exact emitMulD_ct s1 s2 _ hstep
        · exact emitMulW_ct s1 s2 _ hstep
  | .shr a sh, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    have hlu := cacheLookup_isSome_eq_keysHas cache (.shr a sh)
    cases h : Cache.lookup cache (.shr a sh) with
    | some prs =>
      rw [h] at hlu
      simp only [Option.isSome_some] at hlu
      simp only [← hlu, ↓reduceIte] at hk
      dsimp only
      simpa using hk prs.1 prs.2 cache rfl
    | none =>
      rw [h] at hlu
      simp only [Option.isSome_none] at hlu
      simp only [← hlu, Bool.false_eq_true, ↓reduceIte] at hk
      refine lowerRecK_ct hins a cache tr _ fun r1 s1 c1 hc1 => ?_
      refine emitShr_ct s1 sh _ fun s => ?_
      exact hk _ s _ (by simp [hc1])
  | .low a sh, cache, tr, k, hk => by
    simp only [lowerRecK, lowerRecKLeak] at hk ⊢
    have hlu := cacheLookup_isSome_eq_keysHas cache (.low a sh)
    cases h : Cache.lookup cache (.low a sh) with
    | some prs =>
      rw [h] at hlu
      simp only [Option.isSome_some] at hlu
      simp only [← hlu, ↓reduceIte] at hk
      dsimp only
      simpa using hk prs.1 prs.2 cache rfl
    | none =>
      rw [h] at hlu
      simp only [Option.isSome_none] at hlu
      simp only [← hlu, Bool.false_eq_true, ↓reduceIte] at hk
      refine lowerRecK_ct hins a cache tr _ fun r1 s1 c1 hc1 => ?_
      refine emitLow_ct s1 sh _ fun s => ?_
      exact hk _ s _ (by simp [hc1])

/-- Structural `ObsSem.ct` induction for `lowerListK`. -/
theorem lowerListK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64}
    {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)}
    {swapPred : E → Bool} {reload : Bool}
    (hins : ∀ (i : Nat) p off, ins[i]? = some (p, off) →
      ∃ v, loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some v) :
    ∀ (es : List E) (cache : Cache Val) (tr : LeakTrace)
      (k : List (Slot Val) → Cache Val → Expr Val (ContG LeakTrace) rs),
      (∀ ss cache', ss.length = es.length →
        cache'.map Prod.fst =
          (lowerListKLeak ins swapPred reload es (cache.map Prod.fst)).2 →
        wpGen ObsSem.ct Γ Q X (k ss cache') m
          (tr ++ (lowerListKLeak ins swapPred reload es (cache.map Prod.fst)).1)) →
      wpGen ObsSem.ct Γ Q X (lowerListK B ins swapPred reload es cache k) m tr
  | [], cache, tr, k, hk => by
    simp only [lowerListK, lowerListKLeak] at hk ⊢
    simpa using hk [] cache rfl rfl
  | e :: rest, cache, tr, k, hk => by
    simp only [lowerListK, lowerCoreK, lowerListKLeak] at hk ⊢
    refine lowerRecK_ct hins e cache tr _ fun _ s c1 hc1 => ?_
    refine lowerListK_ct hins rest c1 _ _ fun ss c2 hlen hc2 => ?_
    rw [hc1, List.append_assoc]
    exact hk (s :: ss) c2 (by simp [hlen]) (by simpa [hc1] using hc2)

private theorem bv64_add_8mul_succ' (p : BitVec 64) (off : Nat) :
    p + BitVec.ofNat 64 (8 * off) + 8 = p + BitVec.ofNat 64 (8 * (off + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  grind

/-- Structural `ObsSem.ct` induction for `storeArgsFromK`. -/
theorem storeArgsFromK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {p : BitVec 64} :
    ∀ (off : Nat) (old : List (BitVec 64)) (args : List (Arg Val i64))
      {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {k : Expr Val (ContG LeakTrace) rs},
      old.length = args.length →
      (array64 (p + BitVec.ofNat 64 (8 * off)) old ⋆ R) m →
      (∀ m', wpGen ObsSem.ct Γ Q X k m' (tr ++ storeArgsLeak p off args.length)) →
      wpGen ObsSem.ct Γ Q X (storeArgsFromK p off args k) m tr
  | _, [], [], _, _, _, _, _, _, hk => by simpa [storeArgsFromK, storeArgsLeak] using hk _
  | _, [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | off, x :: oldRest, a :: argRest, R, m, tr, k, hlen, hm, hk => by
    have hlen' : oldRest.length = argRest.length := by simp at hlen; omega
    rw [array64_cons, sep_assoc] at hm
    have hst := store_cell64 (v := a.val) hm
    have hok : storeOk m i64 (p + BitVec.ofNat 64 (8 * off)) := hst.1
    have hm1 : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) oldRest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) a.val ⋆ R))
        (storeMem m i64 (p + BitVec.ofNat 64 (8 * off)) a.val) := by
      rw [← bv64_add_8mul_succ']; exact sep_ac hst.2
    unfold storeArgsFromK
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hok hm1
      refine ⟨hok, ?_⟩
      change wpGen ObsSem.ct Γ Q X (storeArgsFromK p 1 argRest k) _ (tr ++ [.store i64 p])
      refine storeArgsFromK_ct 1 oldRest argRest hlen' hm1 fun m' => ?_
      have := hk m'
      simpa [storeArgsLeak, h0, List.append_assoc] using this
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      refine ⟨rfl, hok, ?_⟩
      change wpGen ObsSem.ct Γ Q X (storeArgsFromK p (off + 1) argRest k) _
        (tr ++ [.store i64 (p + BitVec.ofNat 64 (8 * off))])
      refine storeArgsFromK_ct (off + 1) oldRest argRest hlen' hm1 fun m' => ?_
      have := hk m'
      simpa [storeArgsLeak, List.append_assoc] using this

private theorem fe52BinLowerFn_isCT (Γ : WpEnvG LeakTrace) (B : Nat → Nat × Nat) (es : List E)
    (hes : es.length = 5) :
    Func.IsCT Γ (mkFe52BinLowerFn B es)
      (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m)
      Fe52BinCtValid
      (fe52BinLeak es) := by
  intro ⟨out, pa, pb⟩ sec tr₀ ⟨hpa, hpb, old, R, hold, hm⟩
  dsimp only [Func.wpGen, mkFe52BinLowerFn, fe52BinLeak]
  have hins : ∀ (i : Nat) p off, (fe52BinIns (V := Val) pa pb)[i]? = some (p, off) →
      ∃ v, loadVal sec.m i64 (p + BitVec.ofNat 64 (8 * off)) = some v := by
    intro i p off hg
    match i with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [fe52BinIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
    | 5 | 6 | 7 | 8 | 9 =>
      simp [fe52BinIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpb _ (by omega)
    | _ + 10 => simp [fe52BinIns] at hg
  refine lowerListK_ct hins es [] tr₀ _ fun slots _ hlen _ => ?_
  have h0 : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  refine storeArgsFromK_ct 0 old (slots.map Slot.loArg) (by simp [hold, hlen, hes])
    (h0.symm ▸ hm) fun m' => ?_
  change tr₀ ++ _ ++ _ = _
  simp only [List.length_map, hlen, List.map_nil, List.append_assoc]

private theorem fe52UnaryLowerFn_isCT (Γ : WpEnvG LeakTrace) (B : Nat → Nat × Nat) (es : List E)
    (hes : es.length = 5) :
    Func.IsCT Γ (mkFe52UnaryLowerFn B es)
      (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m)
      Fe52UnaryCtValid
      (fe52UnaryLeak es) := by
  intro ⟨out, pa⟩ sec tr₀ ⟨hpa, old, R, hold, hm⟩
  dsimp only [Func.wpGen, mkFe52UnaryLowerFn, fe52UnaryLeak]
  have hins : ∀ (i : Nat) p off, (fe52UnaryIns (V := Val) pa)[i]? = some (p, off) →
      ∃ v, loadVal sec.m i64 (p + BitVec.ofNat 64 (8 * off)) = some v := by
    intro i p off hg
    match i with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [fe52UnaryIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
    | _ + 5 => simp [fe52UnaryIns] at hg
  refine lowerListK_ct hins es [] tr₀ _ fun slots _ hlen _ => ?_
  have h0 : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  refine storeArgsFromK_ct 0 old (slots.map Slot.loArg) (by simp [hold, hlen, hes])
    (h0.symm ▸ hm) fun m' => ?_
  change tr₀ ++ _ ++ _ = _
  simp only [List.length_map, hlen, List.map_nil, List.append_assoc]

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_mul`. -/
theorem fe52_mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Mul (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak fe52MulExprs) :=
  fe52BinLowerFn_isCT Γ fe52BinLooseB fe52MulExprs fe52MulExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_sqr`. -/
theorem fe52_sqr_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Sqr (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe52UnaryCtValid (fe52UnaryLeak fe52SqrExprs) :=
  fe52UnaryLowerFn_isCT Γ fe52UnaryLooseB fe52SqrExprs fe52SqrExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_add`. -/
theorem fe52_add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Add (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak fe52AddExprs) :=
  fe52BinLowerFn_isCT Γ fe52BinTightB fe52AddExprs fe52AddExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_sub`. -/
theorem fe52_sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Sub (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak fe52SubExprs) :=
  fe52BinLowerFn_isCT Γ fe52BinTightB fe52SubExprs fe52SubExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_carry`. -/
theorem fe52_carry_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Carry (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe52UnaryCtValid (fe52UnaryLeak fe52CarryExprs) :=
  fe52UnaryLowerFn_isCT Γ fe52UnaryLooseB fe52CarryExprs fe52CarryExprs_len

/-- 2-run trace noninterference for `fe52_mul`. -/
theorem fe52_mul_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64 × BitVec 64} {sec₁ sec₂ : Fe52BinSec}
    (hv₁ : Fe52BinCtValid pub sec₁) (hv₂ : Fe52BinCtValid pub sec₂) :
    ∃ L : LeakTrace,
      fe52Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      fe52Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (fe52_mul_isCT Γ) hv₁ hv₂

/-- 2-run trace noninterference for `fe52_sqr`. -/
theorem fe52_sqr_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64} {sec₁ sec₂ : Fe52UnarySec}
    (hv₁ : Fe52UnaryCtValid pub sec₁) (hv₂ : Fe52UnaryCtValid pub sec₂) :
    ∃ L : LeakTrace,
      fe52Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      fe52Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (fe52_sqr_isCT Γ) hv₁ hv₂

/-- Static IR DOIT opcode safety for all five `fe52_*` kernels (`by t_kernel_rfl`). -/
theorem fe52Mul_fnIsDoitSafe : fnIsDoitSafe fe52MulFn = true := by t_kernel_rfl
theorem fe52Sqr_fnIsDoitSafe : fnIsDoitSafe fe52SqrFn = true := by t_kernel_rfl
theorem fe52Add_fnIsDoitSafe : fnIsDoitSafe fe52AddFn = true := by t_kernel_rfl
theorem fe52Sub_fnIsDoitSafe : fnIsDoitSafe fe52SubFn = true := by t_kernel_rfl
theorem fe52Carry_fnIsDoitSafe : fnIsDoitSafe fe52CarryFn = true := by t_kernel_rfl

end

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
