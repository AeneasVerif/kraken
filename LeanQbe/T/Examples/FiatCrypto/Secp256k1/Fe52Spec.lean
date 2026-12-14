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
  | sym, [.bits 64, .bits 64, .bits 64], [] =>
    if sym == "fe52_mul" then fe52MulSpec
    else if sym == "fe52_add" then fe52AddSpec
    else if sym == "fe52_sub" then fe52SubSpec
    else fun _ _ _ _ => False
  | sym, [.bits 64, .bits 64], [] =>
    if sym == "fe52_sqr" then fe52SqrSpec
    else if sym == "fe52_carry" then fe52CarrySpec
    else fun _ _ _ _ => False
  | _, _, _ => fun _ _ _ _ => False

export LeanQbe.T.Examples.FiatCrypto.Core (checkExprsFit64)

end

/-! ## 2. Computable Interval-Fit Gates & Limb-Exact `E.eval` Bridges -/

public theorem fe52MulExprs_fit64 :
    checkExprsFit64 fe52BinLooseB fe52MulExprs = true := by t_kernel_rfl
public theorem fe52SqrExprs_fit64 :
    checkExprsFit64 fe52UnaryLooseB fe52SqrExprs = true := by t_kernel_rfl
public theorem fe52AddExprs_fit64 :
    checkExprsFit64 fe52BinTightB fe52AddExprs = true := by t_kernel_rfl
public theorem fe52SubExprs_fit64 :
    checkExprsFit64 fe52BinTightB fe52SubExprs = true := by t_kernel_rfl
public theorem fe52CarryExprs_fit64 :
    checkExprsFit64 fe52UnaryLooseB fe52CarryExprs = true := by t_kernel_rfl

private theorem fe52MulExprs_len : fe52MulExprs.length = 5 := by t_kernel_rfl
private theorem fe52SqrExprs_len : fe52SqrExprs.length = 5 := by t_kernel_rfl
private theorem fe52AddExprs_len : fe52AddExprs.length = 5 := by t_kernel_rfl
private theorem fe52SubExprs_len : fe52SubExprs.length = 5 := by t_kernel_rfl
private theorem fe52CarryExprs_len : fe52CarryExprs.length = 5 := by t_kernel_rfl

private abbrev mkBinEnv5 := Core.mkBinEnvN 5
private abbrev mkUnaryEnv5 := Core.mkUnaryEnvN 5

private theorem fe52OfBVList_eq_of_match {ρ : Nat → Nat} {rs : List (BitVec 64)} {es : List E}
    {target : Fe52} (hrs : rs.length = 5) (hes : es.length = 5)
    (hmatch : ∀ (i : Nat) (hi : i < 5), (rs[i]'(hrs ▸ hi)).toNat = es[i].eval ρ)
    (heval : es.map (E.eval ρ) = target.toList.map Int.ofNat) :
    fe52OfBVList rs = target := by
  rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩ <;> simp at hrs
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩ <;> simp at hes
  rcases target with ⟨t0, t1, t2, t3, t4⟩
  dsimp only [Fe52.toList, List.map] at heval
  simp only [List.cons.injEq, and_true] at heval
  have h0 : r0.toNat = t0 := Int.ofNat.inj ((hmatch 0 (by decide)).trans heval.1)
  have h1 : r1.toNat = t1 := Int.ofNat.inj ((hmatch 1 (by decide)).trans heval.2.1)
  have h2 : r2.toNat = t2 := Int.ofNat.inj ((hmatch 2 (by decide)).trans heval.2.2.1)
  have h3 : r3.toNat = t3 := Int.ofNat.inj ((hmatch 3 (by decide)).trans heval.2.2.2.1)
  have h4 : r4.toNat = t4 := Int.ofNat.inj ((hmatch 4 (by decide)).trans heval.2.2.2.2)
  dsimp only [fe52OfBVList]
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h0, h1, h2, h3, h4]

private theorem eval_fe52ReduceCoreE (ρ : Nat → Nat)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 : E} {n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat}
    (h0 : d0.eval ρ = n0) (h1 : d1.eval ρ = n1) (h2 : d2.eval ρ = n2)
    (h3 : d3.eval ρ = n3) (h4 : d4.eval ρ = n4) (h5 : d5.eval ρ = n5)
    (h6 : d6.eval ρ = n6) (h7 : d7.eval ρ = n7) (h8 : d8.eval ρ = n8) :
    (fe52ReduceCoreE d0 d1 d2 d3 d4 d5 d6 d7 d8).map (E.eval ρ) =
      (fe52ReduceCore n0 n1 n2 n3 n4 n5 n6 n7 n8).toList.map Int.ofNat := by
  dsimp only [fe52ReduceCoreE, fe52ReduceCore, Fe52.toList, List.map, E.eval]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8,
    ← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.natCast_emod]
  rfl

private theorem eval_fe52MulExprs (as bs : List (BitVec 64)) :
    fe52MulExprs.map (E.eval (mkBinEnv5 as bs)) =
      (fe52_mul (fe52OfBVList as) (fe52OfBVList bs)).toList.map Int.ofNat := by
  dsimp only [fe52MulExprs, fe52_mul]
  refine eval_fe52ReduceCoreE (mkBinEnv5 as bs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [E.eval, mkBinEnv5, mkBinEnvN, fe52OfBVList]; simp)

private theorem eval_fe52SqrExprs (as : List (BitVec 64)) :
    fe52SqrExprs.map (E.eval (mkUnaryEnv5 as)) =
      (fe52_sqr (fe52OfBVList as)).toList.map Int.ofNat := by
  dsimp only [fe52SqrExprs, fe52_sqr]
  refine eval_fe52ReduceCoreE (mkUnaryEnv5 as) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [E.eval, mkUnaryEnv5, mkUnaryEnvN, fe52OfBVList]; simp)

private theorem eval_fe52AddExprs (as bs : List (BitVec 64)) :
    fe52AddExprs.map (E.eval (mkBinEnv5 as bs)) =
      (fe52_add (fe52OfBVList as) (fe52OfBVList bs)).toList.map Int.ofNat := by
  dsimp only [fe52AddExprs, fe52_add, Fe52.toList, List.map, E.eval, mkBinEnv5, mkBinEnvN,
    fe52OfBVList]
  simp

private theorem eval_fe52SubExprs (as bs : List (BitVec 64)) (hb : Fe52TightBV bs) :
    fe52SubExprs.map (E.eval (mkBinEnv5 as bs)) =
      (fe52_sub (fe52OfBVList as) (fe52OfBVList bs)).toList.map Int.ofNat := by
  have ⟨h0, h1, h2, h3, h4⟩ := fe52_sub_no_underflow (fe52OfBVList bs) hb
  dsimp only [fe52OfBVList] at h0 h1 h2 h3 h4
  have hev : ∀ (i : Nat), i < 5 →
      (mkBinEnv5 as bs i : Int) = (as[i]?.getD 0#64).toNat ∧
      (mkBinEnv5 as bs (5 + i) : Int) = (bs[i]?.getD 0#64).toNat := by
    intro i hi
    have hnot : ¬ (5 + i < 5) := by omega
    have hlt : 5 + i < 10 := by omega
    have hsub : 5 + i - 5 = i := by omega
    dsimp only [mkBinEnv5, mkBinEnvN]
    simp [hi, hnot, hlt, hsub]
  have e0 := hev 0 (by decide)
  have e1 := hev 1 (by decide)
  have e2 := hev 2 (by decide)
  have e3 := hev 3 (by decide)
  have e4 := hev 4 (by decide)
  dsimp only [fe52SubExprs, fe52_sub, Fe52.toList, List.map, E.eval, fe52OfBVList]
  simp only [List.cons.injEq, and_true, Int.ofNat_eq_natCast]
  rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem eval_fe52CarryExprs (as : List (BitVec 64)) :
    fe52CarryExprs.map (E.eval (mkUnaryEnv5 as)) =
      (fe52_carry (fe52OfBVList as)).toList.map Int.ofNat := by
  dsimp only [fe52CarryExprs, fe52_carry, Fe52.toList, List.map, E.eval, mkUnaryEnv5, mkUnaryEnvN,
    fe52OfBVList]
  simp only [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.natCast_emod]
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
    · have hn : ¬ i < 4 ∧ ¬ i = 4 ∧ ¬ i < 9 ∧ ¬ i = 9 := by omega
      simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, ↓reduceIte] at hlt; omega
  by_cases hi5 : i < 5
  · refine ⟨pa, i, by match i, hi5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl, ?_⟩
    have hge : as[i]? = some (as[i]'(has ▸ hi5)) := List.getElem?_eq_getElem (has ▸ hi5)
    have hbv : BitVec.ofNat 64 (mkBinEnv5 as bs i) = as[i]'(has ▸ hi5) := by
      dsimp only [mkBinEnv5, mkBinEnvN]
      simp only [hi5, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hbv]; exact hpa i hi5
  · have hj5 : i - 5 < 5 := by omega
    refine ⟨pb, i - 5,
      by match i, hi5, hi10 with | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => rfl, ?_⟩
    have hge : bs[i - 5]? = some (bs[i - 5]'(hbs ▸ hj5)) := List.getElem?_eq_getElem (hbs ▸ hj5)
    have hbv : BitVec.ofNat 64 (mkBinEnv5 as bs i) = bs[i - 5]'(hbs ▸ hj5) := by
      dsimp only [mkBinEnv5, mkBinEnvN]
      simp only [hi5, hi10, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpb (i - 5) hj5

private theorem fe52UnaryInputsAt {hi03 hi4 : Nat}
    {pa : BitVec 64} {as : List (BitVec 64)} {m : Mem 64} (has : as.length = 5)
    (hpa : ∀ (i : Nat) (hi : i < 5),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi))) :
    InputsAt
      (fun i => if i < 4 then (0, hi03) else if i = 4 then (0, hi4) else (0, W64))
      (fe52UnaryIns (V := Val) pa) (mkUnaryEnv5 as) m := by
  intro i _ hlt
  have hi5 : i < 5 := by
    by_cases h : i < 5
    · exact h
    · have hn : ¬ i < 4 ∧ ¬ i = 4 := by omega
      simp only [hn.1, hn.2, ↓reduceIte] at hlt; omega
  refine ⟨pa, i, by match i, hi5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl, ?_⟩
  have hge : as[i]? = some (as[i]'(has ▸ hi5)) := List.getElem?_eq_getElem (has ▸ hi5)
  have hbv : BitVec.ofNat 64 (mkUnaryEnv5 as i) = as[i]'(has ▸ hi5) := by
    dsimp only [mkUnaryEnv5, mkUnaryEnvN]
    simp only [hi5, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hbv]; exact hpa i hi5

private theorem fe52BinBoundsOk {m : Nat} {as bs : List (BitVec 64)}
    (ha : Fe52Mag m (fe52OfBVList as)) (hb : Fe52Mag m (fe52OfBVList bs)) :
    ∀ i,
      ((if i < 4 then (0, 2 * m * 0xfffffffffffff)
        else if i = 4 then (0, 2 * m * 0xffffffffffff)
        else if i < 9 then (0, 2 * m * 0xfffffffffffff)
        else if i = 9 then (0, 2 * m * 0xffffffffffff) else (0, W64)).1 ≤ mkBinEnv5 as bs i) ∧
      (mkBinEnv5 as bs i ≤
        (if i < 4 then (0, 2 * m * 0xfffffffffffff)
         else if i = 4 then (0, 2 * m * 0xffffffffffff)
         else if i < 9 then (0, 2 * m * 0xfffffffffffff)
         else if i = 9 then (0, 2 * m * 0xffffffffffff) else (0, W64)).2) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  intro
  | 0 => exact ⟨Nat.zero_le _, ha0⟩ | 1 => exact ⟨Nat.zero_le _, ha1⟩
  | 2 => exact ⟨Nat.zero_le _, ha2⟩ | 3 => exact ⟨Nat.zero_le _, ha3⟩
  | 4 => exact ⟨Nat.zero_le _, ha4⟩ | 5 => exact ⟨Nat.zero_le _, hb0⟩
  | 6 => exact ⟨Nat.zero_le _, hb1⟩ | 7 => exact ⟨Nat.zero_le _, hb2⟩
  | 8 => exact ⟨Nat.zero_le _, hb3⟩ | 9 => exact ⟨Nat.zero_le _, hb4⟩
  | n + 10 =>
    have h : ¬ (n + 10 < 4) ∧ ¬ (n + 10 = 4) ∧ ¬ (n + 10 < 9) ∧ ¬ (n + 10 = 9) ∧
      ¬ (n + 10 < 5) ∧ ¬ (n + 10 < 10) := by omega
    dsimp only [mkBinEnv5, mkBinEnvN]
    simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ↓reduceIte]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem fe52UnaryBoundsOk {m : Nat} {as : List (BitVec 64)}
    (ha : Fe52Mag m (fe52OfBVList as)) :
    ∀ i,
      ((if i < 4 then (0, 2 * m * 0xfffffffffffff)
        else if i = 4 then (0, 2 * m * 0xffffffffffff) else (0, W64)).1 ≤ mkUnaryEnv5 as i) ∧
      (mkUnaryEnv5 as i ≤
        (if i < 4 then (0, 2 * m * 0xfffffffffffff)
         else if i = 4 then (0, 2 * m * 0xffffffffffff) else (0, W64)).2) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  intro
  | 0 => exact ⟨Nat.zero_le _, ha0⟩ | 1 => exact ⟨Nat.zero_le _, ha1⟩
  | 2 => exact ⟨Nat.zero_le _, ha2⟩ | 3 => exact ⟨Nat.zero_le _, ha3⟩
  | 4 => exact ⟨Nat.zero_le _, ha4⟩
  | n + 5 =>
    have h : ¬ (n + 5 < 4) ∧ ¬ (n + 5 = 4) ∧ ¬ (n + 5 < 5) := by omega
    dsimp only [mkUnaryEnv5, mkUnaryEnvN]
    simp only [h.1, h.2.1, h.2.2, ↓reduceIte]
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
  dsimp only [wp, vals]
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
  dsimp only [wp, vals]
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

private theorem fe52MulRel_of_match {as bs rs : List (BitVec 64)} (hrs : rs.length = 5)
    (ha : Fe52Mag 8 (fe52OfBVList as)) (hb : Fe52Mag 8 (fe52OfBVList bs))
    (hmatch : ∀ (i : Nat) (hi : i < 5),
      (rs[i]'(hrs ▸ hi)).toNat = fe52MulExprs[i].eval (mkBinEnv5 as bs)) :
    fe52MulRel as bs rs := by
  have heq := fe52OfBVList_eq_of_match hrs fe52MulExprs_len hmatch (eval_fe52MulExprs as bs)
  have hbd := fe52_mul_bounds_and_dag (fe52OfBVList as) (fe52OfBVList bs) ha hb
  exact ⟨heq, by dsimp only [fe52Eval]; rw [heq]; exact fe52_mul_eval_mod _ _,
    (heq.symm ▸ hbd.1 : Fe52Reduced (fe52OfBVList rs)),
    (heq.symm ▸ hbd.2.1 : Fe52FiatOut (fe52OfBVList rs)),
    (heq.symm ▸ hbd.2.2.1 : Fe52Tight (fe52OfBVList rs))⟩

/-- Normative functional correctness of `fe52Mul` across all 4 aliasing layouts. -/
public theorem fe52_mul_correct (Γ : Env) :
    ∀ args m Q X, fe52MulSpec args m Q X → Func.spec Γ fe52Mul args m Q X := by
  dsimp only [Func.spec, fe52Mul, fe52MulSpec, Fe52LooseBV]
  exact eval_fe52BinCore (mag := 8) fe52BinLooseB_eq fe52MulExprs_len fe52MulExprs_fit64
    fun _ _ _ _ _ hrs ha hb hmatch => fe52MulRel_of_match hrs ha hb hmatch

/-- Arbitrary-schedule correctness of `fe52MulSched` for any `(order, swap, reload)`. -/
public theorem fe52_mulSched_correct (Γ : Env) (order swap : List Nat) (reload : Bool) :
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
  dsimp only [wp, vals]
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 5 := by simp [rs, hlen, fe52MulExprs_len]
  refine hQ rs m' hrsLen (fe52MulRel_of_match hrsLen ha hb fun i hi => ?_) hm'
  simp only [rs, List.getElem_map]; exact (hslots i (fe52MulExprs_len.symm ▸ hi)).2.2

/-- Normative functional correctness of `fe52Sqr` across both aliasing layouts. -/
public theorem fe52_sqr_correct (Γ : Env) :
    ∀ args m Q X, fe52SqrSpec args m Q X → Func.spec Γ fe52Sqr args m Q X := by
  dsimp only [Func.spec, fe52Sqr, fe52SqrSpec, Fe52LooseBV]
  refine eval_fe52UnaryCore (mag := 8) fe52UnaryLooseB_eq fe52SqrExprs_len fe52SqrExprs_fit64 ?_
  intro as rs _ hrs ha hmatch
  have heq := fe52OfBVList_eq_of_match hrs fe52SqrExprs_len hmatch (eval_fe52SqrExprs as)
  have hbd := fe52_sqr_bounds_and_dag (fe52OfBVList as) ha
  exact ⟨heq, by dsimp only [fe52Eval]; rw [heq]; exact fe52_sqr_eval_mod _,
    (heq.symm ▸ hbd.1 : Fe52Reduced (fe52OfBVList rs)),
    (heq.symm ▸ hbd.2.1 : Fe52FiatOut (fe52OfBVList rs)),
    (heq.symm ▸ hbd.2.2.1 : Fe52Tight (fe52OfBVList rs))⟩

/-- Normative functional correctness of `fe52Add` across all 4 aliasing layouts. -/
public theorem fe52_add_correct (Γ : Env) :
    ∀ args m Q X, fe52AddSpec args m Q X → Func.spec Γ fe52Add args m Q X := by
  dsimp only [Func.spec, fe52Add, fe52AddSpec, Fe52TightBV]
  refine eval_fe52BinCore (mag := 1) fe52BinTightB_eq fe52AddExprs_len fe52AddExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq := fe52OfBVList_eq_of_match hrs fe52AddExprs_len hmatch (eval_fe52AddExprs as bs)
  have hbd := fe52_add_bounds_of_tight (fe52OfBVList as) (fe52OfBVList bs) ha hb
  exact ⟨heq, by dsimp only [fe52Eval]; rw [heq]; exact fe52_add_eval _ _,
    by dsimp only [fe52Eval]; rw [heq]; exact fe52_add_eval_mod _ _,
    (heq.symm ▸ hbd.2.1 : Fe52Loose (fe52OfBVList rs))⟩

/-- Normative functional correctness of `fe52Sub` across all 4 aliasing layouts. -/
public theorem fe52_sub_correct (Γ : Env) :
    ∀ args m Q X, fe52SubSpec args m Q X → Func.spec Γ fe52Sub args m Q X := by
  dsimp only [Func.spec, fe52Sub, fe52SubSpec, Fe52TightBV]
  refine eval_fe52BinCore (mag := 1) fe52BinTightB_eq fe52SubExprs_len fe52SubExprs_fit64 ?_
  intro as bs rs _ _ hrs ha hb hmatch
  have heq := fe52OfBVList_eq_of_match hrs fe52SubExprs_len hmatch (eval_fe52SubExprs as bs hb)
  have hbd := fe52_sub_bounds_of_tight (fe52OfBVList as) (fe52OfBVList bs) ha hb
  exact ⟨heq, by dsimp only [fe52Eval]; rw [heq]; exact fe52_sub_eval_mod_int _ _ hb,
    (heq.symm ▸ hbd.2.1 : Fe52Loose (fe52OfBVList rs))⟩

/-- Normative functional correctness of `fe52Carry` across both aliasing layouts. -/
public theorem fe52_carry_correct (Γ : Env) :
    ∀ args m Q X, fe52CarrySpec args m Q X → Func.spec Γ fe52Carry args m Q X := by
  dsimp only [Func.spec, fe52Carry, fe52CarrySpec, Fe52LooseBV]
  refine eval_fe52UnaryCore (mag := 8) fe52UnaryLooseB_eq fe52CarryExprs_len
    fe52CarryExprs_fit64 ?_
  intro as rs _ hrs ha hmatch
  have heq := fe52OfBVList_eq_of_match hrs fe52CarryExprs_len hmatch (eval_fe52CarryExprs as)
  have hbd := fe52_carry_bounds_and_dag (fe52OfBVList as) ha
  exact ⟨heq, by dsimp only [fe52Eval]; rw [heq]; exact fe52_carry_eval_mod _,
    (heq.symm ▸ hbd.1 : Fe52Reduced (fe52OfBVList rs)),
    (heq.symm ▸ hbd.2.1 : Fe52FiatOut (fe52OfBVList rs)),
    (heq.symm ▸ hbd.2.2.1 : Fe52Tight (fe52OfBVList rs))⟩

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

public theorem fe52Mul_wf : Fn.Wf fe52MulFn := by
  dsimp only [Fn.Wf, fe52MulFn, fe52Mul]; exact fe52BinLowerFn_wf fe52BinLooseB fe52MulExprs
public theorem fe52Sqr_wf : Fn.Wf fe52SqrFn := by
  dsimp only [Fn.Wf, fe52SqrFn, fe52Sqr]; exact fe52UnaryLowerFn_wf fe52UnaryLooseB fe52SqrExprs
public theorem fe52Add_wf : Fn.Wf fe52AddFn := by
  dsimp only [Fn.Wf, fe52AddFn, fe52Add]; exact fe52BinLowerFn_wf fe52BinTightB fe52AddExprs
public theorem fe52Sub_wf : Fn.Wf fe52SubFn := by
  dsimp only [Fn.Wf, fe52SubFn, fe52Sub]; exact fe52BinLowerFn_wf fe52BinTightB fe52SubExprs
public theorem fe52Carry_wf : Fn.Wf fe52CarryFn := by
  dsimp only [Fn.Wf, fe52CarryFn, fe52Carry]
  exact fe52UnaryLowerFn_wf fe52UnaryLooseB fe52CarryExprs

private theorem fe52Module_acyclic : fe52Module.checkAcyclic = true := by t_kernel_rfl

/-- Normative closed `ModuleOk` certificate for all 5 Secp256k1 5×52 kernels (`<= std3`). -/
public theorem fe52_moduleOk : ModuleOk fe52Env fe52Module :=
  Module.moduleOk_of_checkAcyclic fe52Module_acyclic
    (fun _ h => by
      dsimp only [fe52Module] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe52Mul_wf
      · exact fe52Sqr_wf
      · exact fe52Add_wf
      · exact fe52Sub_wf
      · exact fe52Carry_wf)
    (fun _ h xs m Q X hc => by
      dsimp only [fe52Module] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact fe52_mul_correct fe52Env xs m Q X hc
      · exact fe52_sqr_correct fe52Env xs m Q X hc
      · exact fe52_add_correct fe52Env xs m Q X hc
      · exact fe52_sub_correct fe52Env xs m Q X hc
      · exact fe52_carry_correct fe52Env xs m Q X hc)

/-! ## 6. Generic `LowerK` DOIT Constant-Time (`ObsSem.ct`, `Func.IsCT`, & `fnIsDoitSafe`) -/

/-- Static cache-key lookup matching `Cache.lookup` (depends only on `E` keys, never secrets). -/
public def keysHas (keys : List E) (e : E) : Bool :=
  match keys with
  | [] => false
  | e' :: rest => if E.beq e' e then true else keysHas rest e

/-- Public leakage trace appended by `lowerRecK` (depends solely on pointers, offsets, and AST). -/
public def lowerRecKLeak (ins : List (BitVec 64 × Nat)) (swapPred : E → Bool) (reload : Bool) :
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
public def lowerListKLeak (ins : List (BitVec 64 × Nat)) (swapPred : E → Bool) (reload : Bool) :
    List E → List E → LeakTrace × List E
  | [], keys => ([], keys)
  | e :: rest, keys =>
    let (t1, k1) := lowerRecKLeak ins swapPred reload e keys
    let (t2, k2) := lowerListKLeak ins swapPred reload rest k1
    (t1 ++ t2, k2)

/-- Public leakage trace for a binary `5×52` `LowerK` kernel (`(out, pa, pb)`). -/
public def fe52BinLeak (es : List E) (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  let (out, pa, pb) := pub
  (lowerListKLeak (fe52BinIns (V := Val) pa pb) (fun _ => false) false es []).1 ++
    storeArgsLeak out 0 es.length

/-- Public leakage trace for a unary `5×52` `LowerK` kernel (`(out, pa)`). -/
public def fe52UnaryLeak (es : List E) (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  let (out, pa) := pub
  (lowerListKLeak (fe52UnaryIns (V := Val) pa) (fun _ => false) false es []).1 ++
    storeArgsLeak out 0 es.length

@[expose] public section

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

private theorem cacheLookup_isSome_eq_keysHas {V : Ty → Type} (cache : Cache V) (e : E) :
    (Cache.lookup cache e).isSome = keysHas (cache.map Prod.fst) e := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e', r', s'⟩
    dsimp only [Cache.lookup, List.map, keysHas]
    cases E.beq e' e with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    | true => rfl

private theorem emitLoadLimb_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {off : Nat} {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hload : ∃ v, loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some v)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m
      (tr ++ [.load i64 (p + BitVec.ofNat 64 (8 * off))])) :
    wpGen ObsSem.ct Γ Q X (emitLoadLimb p off k) m tr := by
  rcases hload with ⟨v, hv⟩
  dsimp only [emitLoadLimb]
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

section
variable {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
  {m : Mem 64} {tr : LeakTrace}

private theorem emitAddW_ct (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) : wpGen ObsSem.ct Γ Q X (emitAddW sa sb k) m tr :=
  by cases sa <;> cases sb <;> dsimp only [emitAddW] <;> first | exact hk _ | exact ⟨rfl, hk _⟩

private theorem emitAddD_ct (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) : wpGen ObsSem.ct Γ Q X (emitAddD sa sb k) m tr :=
  by cases sa <;> cases sb <;> dsimp only [emitAddD] <;> exact ⟨rfl, rfl, hk _⟩

private theorem emitSubW_ct (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) : wpGen ObsSem.ct Γ Q X (emitSubW sa sb k) m tr :=
  by cases sa <;> cases sb <;> dsimp only [emitSubW] <;> first | exact hk _ | exact ⟨rfl, hk _⟩

private theorem emitMulW_ct (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) : wpGen ObsSem.ct Γ Q X (emitMulW sa sb k) m tr :=
  by cases sa <;> cases sb <;> dsimp only [emitMulW] <;> first | exact hk _ | exact ⟨rfl, hk _⟩

private theorem emitMulD_ct (sa sb : Slot Val) (k : Slot Val → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) : wpGen ObsSem.ct Γ Q X (emitMulD sa sb k) m tr :=
  ⟨rfl, hk _⟩

private theorem emitShr_ct (sa : Slot Val) (sh : Nat)
    (k : Slot Val → Expr Val (ContG LeakTrace) rs) (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitShr sa sh k) m tr := by
  cases sa with
  | k _ =>
    dsimp only [emitShr]; by_cases h64 : sh < 64 <;> simp only [h64, ↓reduceIte] <;> exact hk _
  | w _ =>
    dsimp only [emitShr]
    cases sh == 0 with
    | true => simp only [↓reduceIte]; exact hk _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h64 : sh < 64 <;> simp only [h64, ↓reduceIte]
      · exact ⟨rfl, hk _⟩
      · exact hk _
  | d _ _ =>
    dsimp only [emitShr]
    cases sh == 0 with
    | true => simp only [↓reduceIte]; exact hk _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h64 : sh < 64 <;> simp only [h64, ↓reduceIte]
      · exact ⟨rfl, hk _⟩
      · cases sh == 64 with
        | true => simp only [↓reduceIte]; exact hk _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h128 : sh < 128 <;> simp only [h128, ↓reduceIte]
          · exact ⟨rfl, hk _⟩
          · exact hk _

private theorem emitLow_ct (sa : Slot Val) (sh : Nat)
    (k : Slot Val → Expr Val (ContG LeakTrace) rs) (hk : ∀ s, wpGen ObsSem.ct Γ Q X (k s) m tr) :
    wpGen ObsSem.ct Γ Q X (emitLow sa sh k) m tr := by
  dsimp only [emitLow]
  cases sh == 0 with
  | true => simp only [↓reduceIte]; exact hk _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases sh == 64 with
    | true => simp only [↓reduceIte]; cases sa <;> exact hk _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases sa with | k _ => exact hk _ | w _ | d _ _ => exact ⟨rfl, hk _⟩

private theorem cacheGuard_hit {e : E} {cache : Cache Val} {miss : LeakTrace × List E}
    {prs : (Nat × Nat) × Slot Val}
    {k : (Nat × Nat) → Slot Val → Cache Val → Expr Val (ContG LeakTrace) rs}
    (h : Cache.lookup cache e = some prs)
    (hk : ∀ r s c', c'.map Prod.fst =
        (if keysHas (cache.map Prod.fst) e then ([], cache.map Prod.fst) else miss).2 →
      wpGen ObsSem.ct Γ Q X (k r s c') m
        (tr ++ (if keysHas (cache.map Prod.fst) e then ([], cache.map Prod.fst) else miss).1)) :
    wpGen ObsSem.ct Γ Q X (k prs.1 prs.2 cache) m tr := by
  have hlu := cacheLookup_isSome_eq_keysHas cache e
  rw [h] at hlu; simp only [Option.isSome_some] at hlu
  simp only [← hlu, ↓reduceIte] at hk; simpa using hk prs.1 prs.2 cache rfl

private theorem cacheGuard_miss {e : E} {cache : Cache Val} {miss : LeakTrace × List E}
    {k : (Nat × Nat) → Slot Val → Cache Val → Expr Val (ContG LeakTrace) rs}
    (h : Cache.lookup cache e = none)
    (hk : ∀ r s c', c'.map Prod.fst =
        (if keysHas (cache.map Prod.fst) e then ([], cache.map Prod.fst) else miss).2 →
      wpGen ObsSem.ct Γ Q X (k r s c') m
        (tr ++ (if keysHas (cache.map Prod.fst) e then ([], cache.map Prod.fst) else miss).1)) :
    ∀ r s c', c'.map Prod.fst = miss.2 →
      wpGen ObsSem.ct Γ Q X (k r s c') m (tr ++ miss.1) := by
  have hlu := cacheLookup_isSome_eq_keysHas cache e
  rw [h] at hlu; simp only [Option.isSome_none] at hlu
  simpa only [← hlu, Bool.false_eq_true, ↓reduceIte] using hk

private theorem lowerBinMiss_ct {B : Nat → Nat × Nat} {ins : List (BitVec 64 × Nat)}
    {swapPred : E → Bool} {reload : Bool} {e e1 e2 : E} {cache : Cache Val}
    {emit : (Nat × Nat) → (Nat × Nat) → Slot Val → Slot Val → Cache Val →
      Expr Val (ContG LeakTrace) rs}
    {k : (Nat × Nat) → Slot Val → Cache Val → Expr Val (ContG LeakTrace) rs}
    (ih1 : ∀ (c : Cache Val) (t : LeakTrace)
      (k1 : (Nat × Nat) → Slot Val → Cache Val → Expr Val (ContG LeakTrace) rs),
      (∀ r s c', c'.map Prod.fst = (lowerRecKLeak ins swapPred reload e1 (c.map Prod.fst)).2 →
        wpGen ObsSem.ct Γ Q X (k1 r s c') m
          (t ++ (lowerRecKLeak ins swapPred reload e1 (c.map Prod.fst)).1)) →
      wpGen ObsSem.ct Γ Q X (lowerRecK B ins swapPred reload e1 c k1) m t)
    (ih2 : ∀ (c : Cache Val) (t : LeakTrace)
      (k2 : (Nat × Nat) → Slot Val → Cache Val → Expr Val (ContG LeakTrace) rs),
      (∀ r s c', c'.map Prod.fst = (lowerRecKLeak ins swapPred reload e2 (c.map Prod.fst)).2 →
        wpGen ObsSem.ct Γ Q X (k2 r s c') m
          (t ++ (lowerRecKLeak ins swapPred reload e2 (c.map Prod.fst)).1)) →
      wpGen ObsSem.ct Γ Q X (lowerRecK B ins swapPred reload e2 c k2) m t)
    (hemit : ∀ r1 r2 s1 s2 c2 (t : LeakTrace),
      (∀ r s, wpGen ObsSem.ct Γ Q X (k r s ((e, r, s) :: c2)) m t) →
      wpGen ObsSem.ct Γ Q X (emit r1 r2 s1 s2 c2) m t)
    (hk : ∀ r s c', c'.map Prod.fst =
        (let p1 := lowerRecKLeak ins swapPred reload e1 (cache.map Prod.fst)
         let p2 := lowerRecKLeak ins swapPred reload e2 p1.2
         (p1.1 ++ p2.1, e :: p2.2)).2 →
      wpGen ObsSem.ct Γ Q X (k r s c') m
        (tr ++ (let p1 := lowerRecKLeak ins swapPred reload e1 (cache.map Prod.fst)
          let p2 := lowerRecKLeak ins swapPred reload e2 p1.2
          (p1.1 ++ p2.1, e :: p2.2)).1)) :
    wpGen ObsSem.ct Γ Q X
      (lowerRecK B ins swapPred reload e1 cache fun r1 s1 c1 =>
        lowerRecK B ins swapPred reload e2 c1 fun r2 s2 c2 => emit r1 r2 s1 s2 c2) m tr := by
  refine ih1 cache tr _ fun r1 s1 c1 hc1 => ih2 c1 _ _ fun r2 s2 c2 hc2 => ?_
  refine hemit r1 r2 s1 s2 c2 _ fun r s => ?_
  rw [hc1, List.append_assoc]; exact hk r s _ (by simp [hc2, hc1])

end

/-- Structural `ObsSem.ct` induction for `lowerRecK`: leakage depends solely on `(ins, swapPred,
reload, e, cache.map Prod.fst)` and never on secret limb values. -/
public theorem lowerRecK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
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
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases reload with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hk ⊢
      cases h : Cache.lookup cache (.var i) with
      | some prs => exact cacheGuard_hit h hk
      | none =>
        have hk := cacheGuard_miss h hk
        cases hg : ins[i]? with
        | none => simp only [hg] at hk; simpa using hk (B i) (.k 0#64) cache rfl
        | some po =>
          rcases po with ⟨p, off⟩; simp only [hg] at hk
          exact emitLoadLimb_ct (hins i p off hg) fun x =>
            hk (B i) (.w x) ((.var i, B i, .w x) :: cache) rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      cases hg : ins[i]? with
      | none => simp only [hg] at hk; simpa using hk (B i) (.k 0#64) cache rfl
      | some po =>
        rcases po with ⟨p, off⟩; simp only [hg] at hk
        exact emitLoadLimb_ct (hins i p off hg) fun x => hk (B i) (.w x) cache rfl
  | .const c, cache, tr, k, hk => by
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    simpa using hk (c, c) (.k (BitVec.ofNat 64 c)) cache rfl
  | .add a b, cache, tr, k, hk => by
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases h : Cache.lookup cache (.add a b) with
    | some prs => exact cacheGuard_hit h hk
    | none =>
      have hk := cacheGuard_miss h hk
      have hadd (r : Nat × Nat) (s1 s2 : Slot Val) (c2 : Cache Val) (t : LeakTrace)
          (hs : ∀ r' s, wpGen ObsSem.ct Γ Q X (k r' s ((.add a b, r', s) :: c2)) m t) :
          wpGen ObsSem.ct Γ Q X
            (if W64 ≤ r.2 then emitAddD s1 s2 fun s => k r s ((.add a b, r, s) :: c2)
             else emitAddW s1 s2 fun s => k r s ((.add a b, r, s) :: c2)) m t := by
        by_cases hw : W64 ≤ r.2 <;> simp only [hw, ↓reduceIte]
        · exact emitAddD_ct s1 s2 _ (hs r)
        · exact emitAddW_ct s1 s2 _ (hs r)
      cases hsw : swapPred (.add a b) with
      | false =>
        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        exact lowerBinMiss_ct (lowerRecK_ct hins a) (lowerRecK_ct hins b)
          (fun r1 r2 s1 s2 c2 t => hadd (r1.1 + r2.1, r1.2 + r2.2) s1 s2 c2 t) hk
      | true =>
        simp only [hsw, ↓reduceIte] at hk ⊢
        exact lowerBinMiss_ct (lowerRecK_ct hins b) (lowerRecK_ct hins a)
          (fun r1 r2 s1 s2 c2 t => hadd (r2.1 + r1.1, r2.2 + r1.2) s1 s2 c2 t) hk
  | .sub a b, cache, tr, k, hk => by
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases h : Cache.lookup cache (.sub a b) with
    | some prs => exact cacheGuard_hit h hk
    | none =>
      exact lowerBinMiss_ct (lowerRecK_ct hins a) (lowerRecK_ct hins b)
        (fun _ _ s1 s2 _ _ hs => emitSubW_ct s1 s2 _ (hs _)) (cacheGuard_miss h hk)
  | .mul a b, cache, tr, k, hk => by
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases h : Cache.lookup cache (.mul a b) with
    | some prs => exact cacheGuard_hit h hk
    | none =>
      have hk := cacheGuard_miss h hk
      have hmul (r : Nat × Nat) (s1 s2 : Slot Val) (c2 : Cache Val) (t : LeakTrace)
          (hs : ∀ r' s, wpGen ObsSem.ct Γ Q X (k r' s ((.mul a b, r', s) :: c2)) m t) :
          wpGen ObsSem.ct Γ Q X
            (if W64 ≤ r.2 then emitMulD s1 s2 fun s => k r s ((.mul a b, r, s) :: c2)
             else emitMulW s1 s2 fun s => k r s ((.mul a b, r, s) :: c2)) m t := by
        by_cases hw : W64 ≤ r.2 <;> simp only [hw, ↓reduceIte]
        · exact emitMulD_ct s1 s2 _ (hs r)
        · exact emitMulW_ct s1 s2 _ (hs r)
      cases hsw : swapPred (.mul a b) with
      | false =>
        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        exact lowerBinMiss_ct (lowerRecK_ct hins a) (lowerRecK_ct hins b)
          (fun r1 r2 s1 s2 c2 t => hmul (r1.1 * r2.1, r1.2 * r2.2) s1 s2 c2 t) hk
      | true =>
        simp only [hsw, ↓reduceIte] at hk ⊢
        exact lowerBinMiss_ct (lowerRecK_ct hins b) (lowerRecK_ct hins a)
          (fun r1 r2 s1 s2 c2 t => hmul (r2.1 * r1.1, r2.2 * r1.2) s1 s2 c2 t) hk
  | .shr a sh, cache, tr, k, hk => by
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases h : Cache.lookup cache (.shr a sh) with
    | some prs => exact cacheGuard_hit h hk
    | none =>
      have hk := cacheGuard_miss h hk
      refine lowerRecK_ct hins a cache tr _ fun _ s1 _ hc1 => ?_
      exact emitShr_ct s1 sh _ fun s => hk _ s _ (by simp [hc1])
  | .low a sh, cache, tr, k, hk => by
    dsimp only [lowerRecK, lowerRecKLeak] at hk ⊢
    cases h : Cache.lookup cache (.low a sh) with
    | some prs => exact cacheGuard_hit h hk
    | none =>
      have hk := cacheGuard_miss h hk
      refine lowerRecK_ct hins a cache tr _ fun _ s1 _ hc1 => ?_
      exact emitLow_ct s1 sh _ fun s => hk _ s _ (by simp [hc1])

/-- Structural `ObsSem.ct` induction for `lowerListK`. -/
public theorem lowerListK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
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
    dsimp only [lowerListK, lowerListKLeak] at hk ⊢
    simpa using hk [] cache rfl rfl
  | e :: rest, cache, tr, k, hk => by
    dsimp only [lowerListK, lowerCoreK, lowerListKLeak] at hk ⊢
    refine lowerRecK_ct hins e cache tr _ fun _ s c1 hc1 => ?_
    refine lowerListK_ct hins rest c1 _ _ fun ss c2 hlen hc2 => ?_
    rw [hc1, List.append_assoc]
    exact hk (s :: ss) c2 (by simp [hlen]) (by simpa [hc1] using hc2)

private theorem fe52LowerBody_ct {Γ : WpEnvG LeakTrace} {B : Nat → Nat × Nat}
    {ins : List (BitVec 64 × Nat)} {es : List E} {out : BitVec 64} {m : Mem 64} {tr₀ : LeakTrace}
    (hes : es.length = 5)
    (hins : ∀ (i : Nat) p off, ins[i]? = some (p, off) →
      ∃ v, loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some v)
    (hout : ∃ old R, old.length = 5 ∧ (array64 out old ⋆ R) m) :
    wpGen ObsSem.ct Γ
      (fun _ _ tr => tr = tr₀ ++ ((lowerListKLeak ins (fun _ => false) false es []).1 ++
        storeArgsLeak out 0 es.length))
      (fun _ _ _ _ _ => False)
      (lowerListK B ins (fun _ => false) false es [] fun slots _ =>
        storeArgsK out (slots.map Slot.loArg) (Expr.ret (rs := []) ())) m tr₀ := by
  rcases hout with ⟨old, R, hold, hm⟩
  refine lowerListK_ct hins es [] tr₀ _ fun slots _ hlen _ => ?_
  have h0 : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  refine storeArgsFromK_ct 0 old (slots.map Slot.loArg) (by simp [hold, hlen, hes])
    (h0.symm ▸ hm) fun _ => ?_
  change tr₀ ++ _ ++ _ = _
  simp only [List.length_map, hlen, List.map_nil, List.append_assoc]

private theorem fe52BinLowerFn_isCT (Γ : WpEnvG LeakTrace) (B : Nat → Nat × Nat) (es : List E)
    (hes : es.length = 5) :
    Func.IsCT Γ (mkFe52BinLowerFn B es) (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak es) := by
  intro ⟨out, pa, pb⟩ sec tr₀ ⟨hpa, hpb, hout⟩
  refine fe52LowerBody_ct hes (fun i p off hg => ?_) hout
  dsimp only [fe52BinIns] at hg
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
  | 5 | 6 | 7 | 8 | 9 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl⟩; exact hpb _ (by omega)
  | _ + 10 => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hg

private theorem fe52UnaryLowerFn_isCT (Γ : WpEnvG LeakTrace) (B : Nat → Nat × Nat) (es : List E)
    (hes : es.length = 5) :
    Func.IsCT Γ (mkFe52UnaryLowerFn B es) (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe52UnaryCtValid (fe52UnaryLeak es) := by
  intro ⟨out, pa⟩ sec tr₀ ⟨hpa, hout⟩
  refine fe52LowerBody_ct hes (fun i p off hg => ?_) hout
  dsimp only [fe52UnaryIns] at hg
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
  | _ + 5 => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hg

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_mul`. -/
public theorem fe52_mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Mul (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak fe52MulExprs) :=
  fe52BinLowerFn_isCT Γ fe52BinLooseB fe52MulExprs fe52MulExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_sqr`. -/
public theorem fe52_sqr_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Sqr (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe52UnaryCtValid (fe52UnaryLeak fe52SqrExprs) :=
  fe52UnaryLowerFn_isCT Γ fe52UnaryLooseB fe52SqrExprs fe52SqrExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_add`. -/
public theorem fe52_add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Add (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak fe52AddExprs) :=
  fe52BinLowerFn_isCT Γ fe52BinTightB fe52AddExprs fe52AddExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_sub`. -/
public theorem fe52_sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Sub (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) Fe52BinCtValid (fe52BinLeak fe52SubExprs) :=
  fe52BinLowerFn_isCT Γ fe52BinTightB fe52SubExprs fe52SubExprs_len

/-- SmoothCT `ObsSem.ct` DOIT contract for `fe52_carry`. -/
public theorem fe52_carry_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ fe52Carry (fun (out, pa) _ => (out, pa, ()))
      (fun _ sec => sec.m) Fe52UnaryCtValid (fe52UnaryLeak fe52CarryExprs) :=
  fe52UnaryLowerFn_isCT Γ fe52UnaryLooseB fe52CarryExprs fe52CarryExprs_len

/-- 2-run trace noninterference for `fe52_mul`. -/
public theorem fe52_mul_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64 × BitVec 64} {sec₁ sec₂ : Fe52BinSec}
    (hv₁ : Fe52BinCtValid pub sec₁) (hv₂ : Fe52BinCtValid pub sec₂) :
    ∃ L : LeakTrace,
      fe52Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      fe52Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (fe52_mul_isCT Γ) hv₁ hv₂

/-- 2-run trace noninterference for `fe52_sqr`. -/
public theorem fe52_sqr_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64} {sec₁ sec₂ : Fe52UnarySec}
    (hv₁ : Fe52UnaryCtValid pub sec₁) (hv₂ : Fe52UnaryCtValid pub sec₂) :
    ∃ L : LeakTrace,
      fe52Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      fe52Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (fe52_sqr_isCT Γ) hv₁ hv₂

/-- Static IR DOIT opcode safety for all five `fe52_*` kernels (`by t_kernel_rfl`). -/
public theorem fe52Mul_fnIsDoitSafe : fnIsDoitSafe fe52MulFn = true := by t_kernel_rfl
public theorem fe52Sqr_fnIsDoitSafe : fnIsDoitSafe fe52SqrFn = true := by t_kernel_rfl
public theorem fe52Add_fnIsDoitSafe : fnIsDoitSafe fe52AddFn = true := by t_kernel_rfl
public theorem fe52Sub_fnIsDoitSafe : fnIsDoitSafe fe52SubFn = true := by t_kernel_rfl
public theorem fe52Carry_fnIsDoitSafe : fnIsDoitSafe fe52CarryFn = true := by t_kernel_rfl

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
