/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Hardware-to-`Kraken.RISCV` Correctness Bridge for `qFastMulDiv4` & `qFastMulDiv2`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivBridge`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
closed-loop bridge proving that our synthesizable Quartz `QFns` hardware modules
(**`qFastMulDiv4`** and **`qFastMulDiv2`**) compute exact **`Kraken.RISCV`** `RV32M`
(`MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`, `REMU`) across ALL
`opA, opB : BitVec 32` (including `INT_MIN / -1` and divide-by-zero) in strictly constant-time
cycle counts:
- **`qFastMulDiv4_exact_kraken`:** `4` cycles for `MUL*`, `32` cycles for `DIV*`/`REM*`.
- **`qFastMulDiv2_exact_kraken`:** `2` cycles for `MUL*`, `32` cycles for `DIV*`/`REM*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivBridge

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs

@[expose] public section

/-! ## 1. Low-Level BitVec Reduction Helpers (`<= std3`) -/

private theorem bv32_bit31_eq_ofBool_msb (x : BitVec 32) :
    x.extractLsb' 31 1 = BitVec.ofBool x.msb := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  rw [BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last]
  cases x.getLsbD 31 <;> rfl

private theorem bv1_one_and (b : Bool) : (1#1 &&& BitVec.ofBool b) = BitVec.ofBool b := by
  cases b <;> rfl

private theorem bv1_zero_and (b : Bool) : (0#1 &&& BitVec.ofBool b) = 0#1 := by
  cases b <;> rfl

private theorem bv1_ofBool_xor (a b : Bool) :
    (BitVec.ofBool a ^^^ BitVec.ofBool b) = BitVec.ofBool (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_bne0 (a : Bool) :
    (BitVec.ofBool a != 0#1) = a := by
  cases a <;> rfl

private theorem bv1_ofBool_eq0 (a : Bool) :
    (BitVec.ofBool a == 0#1) = !a := by
  cases a <;> rfl

private theorem bv1_ofBool_false_eq : BitVec.ofBool false = 0#1 := rfl
private theorem bv1_ofBool_true_eq  : BitVec.ofBool true  = 1#1 := rfl

private theorem bv32_if_neg_eq (b : Bool) (x : BitVec 32) :
    (if (BitVec.ofBool b == 0#1) then x else -x) = (if b then 0#32 - x else x) := by
  cases b <;> simp [BitVec.zero_sub]

private theorem bv64_lo32_mul (a b : BitVec 32) (p : BitVec 64)
    (hp : p.toNat = a.toNat * b.toNat) : p.extractLsb' 0 32 = a * b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hp, BitVec.toNat_mul]

private theorem bv3_cases (f : BitVec 3) :
    f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨ f = 6#3 ∨ f = 7#3 := by
  revert f; decide

private theorem bv33_bit32_eq_zero_iff (x : BitVec 33) :
    (BitVec.ofBool (x.extractLsb' 32 1 == 0#1)) = BitVec.ofBool (!x.getLsbD 32) := by
  have hb : x.extractLsb' 32 1 = BitVec.ofBool (x.getLsbD 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [BitVec.getLsbD_extractLsb']
    cases x.getLsbD 32 <;> rfl
  rw [hb]
  cases x.getLsbD 32 <;> rfl

private theorem bv_ofNat_mul_eq {w : Nat} (a b : BitVec w) :
    BitVec.ofNat w (a.toNat * b.toNat) = a * b :=
  BitVec.eq_of_toNat_eq (by simp)

/-! ## 2. Step Reductions for Active Multiply & Divide Cycles (`<= std3`) -/

private theorem mulDiv4Step_active_mul (cnt : BitVec 6) (f3 : BitVec 3)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv4Step ⟨1#1, cnt, f3, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3, neg, rn, dz, 0#1, 0#1, aMag,
        (mul4StepPair aMag (accHi, accLo)).1, (mul4StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv4Step, qFastMulDiv4, mulDivIdleIn, mul4StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivState.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv_ofNat_mul_eq]

private theorem mulDiv2Step_active_mul (cnt : BitVec 6) (f3 : BitVec 3)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv2Step ⟨1#1, cnt, f3, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3, neg, rn, dz, 0#1, 0#1, aMag,
        (mul2StepPair aMag (accHi, accLo)).1, (mul2StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv2Step, qFastMulDiv2, mulDivIdleIn, mul2StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivState.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv_ofNat_mul_eq]

private theorem bv4_extract_bit (n : BitVec 4) (k : Nat) (_hk : k < 4) :
    (n.extractLsb' k 1 != 0#1) = n.getLsbD k := by
  have h : n.extractLsb' k 1 = BitVec.ofBool (n.getLsbD k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [BitVec.getLsbD_extractLsb']
    cases n.getLsbD k <;> simp
  rw [h]; exact bv1_ofBool_bne0 _

private theorem mulDiv4Step_active_clmul (cnt : BitVec 6) (f3 : BitVec 3)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv4Step ⟨1#1, cnt, f3, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepPair aMag (accHi, accLo)).1, (clmul4StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv4Step, qFastMulDiv4, mulDivIdleIn, clmul4StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivState.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv4_extract_bit _ 0 (by decide), bv4_extract_bit _ 1 (by decide),
    bv4_extract_bit _ 2 (by decide), bv4_extract_bit _ 3 (by decide)]

private theorem mulDiv2Step_active_clmul (cnt : BitVec 6) (f3 : BitVec 3)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv2Step ⟨1#1, cnt, f3, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepPair aMag (accHi, accLo)).1, (clmul4StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv2Step, qFastMulDiv2, mulDivIdleIn, clmul4StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivState.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv4_extract_bit _ 0 (by decide), bv4_extract_bit _ 1 (by decide),
    bv4_extract_bit _ 2 (by decide), bv4_extract_bit _ 3 (by decide)]

private theorem mulDiv4Step_active_div (cnt : BitVec 6) (f3 : BitVec 3)
    (neg rn : BitVec 1) (divZ : Bool) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv4Step ⟨1#1, cnt, f3, neg, rn, BitVec.ofBool divZ, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      if divZ then
        ⟨1#1, cnt - 1#6, f3, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      else
        ⟨1#1, cnt - 1#6, f3, neg, rn, 0#1, 1#1, 0#1, aMag,
          (divStepPair aMag (accHi, accLo)).1, (divStepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv4Step, qFastMulDiv4, mulDivIdleIn, divStepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivState.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  cases divZ
  · simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      bv33_bit32_eq_zero_iff, bv1_ofBool_bne0, BitVec.cast_eq]
  · simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, bv1_ofBool_true_eq,
      Bool.false_eq_true, ↓reduceIte]

private theorem mulDiv2Step_active_div (cnt : BitVec 6) (f3 : BitVec 3)
    (neg rn : BitVec 1) (divZ : Bool) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv2Step ⟨1#1, cnt, f3, neg, rn, BitVec.ofBool divZ, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      if divZ then
        ⟨1#1, cnt - 1#6, f3, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      else
        ⟨1#1, cnt - 1#6, f3, neg, rn, 0#1, 1#1, 0#1, aMag,
          (divStepPair aMag (accHi, accLo)).1, (divStepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv2Step, qFastMulDiv2, mulDivIdleIn, divStepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivState.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  cases divZ
  · simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      bv33_bit32_eq_zero_iff, bv1_ofBool_bne0, BitVec.cast_eq]
  · simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, bv1_ofBool_true_eq,
      Bool.false_eq_true, ↓reduceIte]

/-- Generic `n`-cycle active division runner equivalence to `divStepIter` (or freeze if `divZ`). -/
private theorem mulDivRun_div_iter
    (step : MulDivState → MulDivIn → MulDivState × MulDivOut)
    (hActive : ∀ cnt f3 neg rn divZ aMag accHi accLo, cnt ≠ 0#6 →
      (step ⟨1#1, cnt, f3, neg, rn, BitVec.ofBool divZ, 1#1, 0#1, aMag, accHi, accLo⟩
        mulDivIdleIn).1 =
        if divZ then
          ⟨1#1, cnt - 1#6, f3, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
        else
          ⟨1#1, cnt - 1#6, f3, neg, rn, 0#1, 1#1, 0#1, aMag,
            (divStepPair aMag (accHi, accLo)).1, (divStepPair aMag (accHi, accLo)).2⟩)
    (n : Nat) (hn : n ≤ 32) (f3 : BitVec 3) (neg rn : BitVec 1) (divZ : Bool)
    (aMag accHi accLo : BitVec 32) :
    mulDivRun step n
      ⟨1#1, BitVec.ofNat 6 n, f3, neg, rn, BitVec.ofBool divZ, 1#1, 0#1, aMag, accHi, accLo⟩ =
      if divZ then
        ⟨1#1, 0#6, f3, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      else
        ⟨1#1, 0#6, f3, neg, rn, 0#1, 1#1, 0#1, aMag,
          (divStepIter aMag n (accHi, accLo)).1, (divStepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero =>
    cases divZ <;> rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    dsimp only [mulDivRun]
    rw [hActive (BitVec.ofNat 6 (k + 1)) f3 neg rn divZ aMag accHi accLo hne, hsub]
    cases divZ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [divStepIter]
      have hrec := ih (by omega)
        (divStepPair aMag (accHi, accLo)).1 (divStepPair aMag (accHi, accLo)).2
      simpa only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte] using hrec
    · simp only [↓reduceIte]
      have hrec := ih (by omega) accHi accLo
      simpa only [bv1_ofBool_true_eq, ↓reduceIte] using hrec

private theorem mulDivRun_clmul_iter
    (step : MulDivState → MulDivIn → MulDivState × MulDivOut)
    (hActive : ∀ cnt f3 neg rn dz aMag accHi accLo, cnt ≠ 0#6 →
      (step ⟨1#1, cnt, f3, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
        ⟨1#1, cnt - 1#6, f3, neg, rn, dz, 0#1, 1#1, aMag,
          (clmul4StepPair aMag (accHi, accLo)).1, (clmul4StepPair aMag (accHi, accLo)).2⟩)
    (n : Nat) (hn : n ≤ 8) (f3 : BitVec 3) (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDivRun step n ⟨1#1, BitVec.ofNat 6 n, f3, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepIter aMag n (accHi, accLo)).1, (clmul4StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDivRun, clmul4StepIter]
    rw [hActive (BitVec.ofNat 6 (k + 1)) f3 neg rn dz aMag accHi accLo hne, hsub]
    exact ih (by omega) _ _

/-! ## 3. Shared Done-Cycle Output Decoding Lemmas (`<= std3`) -/

private theorem mulDiv4Step_done_mul (f3 : BitVec 3) (neg : Bool) (rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv4Step
        ⟨1#1, 0#6, f3, BitVec.ofBool neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let prod64 : BitVec 64 := accHi ++ accLo
    let signedP : BitVec 64 := if neg then 0#64 - prod64 else prod64
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result =
      (if f3.extractLsb' 0 2 == 0#2 then signedP.extractLsb' 0 32
       else signedP.extractLsb' 32 32) := by
  dsimp only [mulDiv4Step, qFastMulDiv4, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    bv1_ofBool_bne0, Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, and_self]

private theorem mulDiv2Step_done_mul (f3 : BitVec 3) (neg : Bool) (rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv2Step
        ⟨1#1, 0#6, f3, BitVec.ofBool neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let prod64 : BitVec 64 := accHi ++ accLo
    let signedP : BitVec 64 := if neg then 0#64 - prod64 else prod64
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result =
      (if f3.extractLsb' 0 2 == 0#2 then signedP.extractLsb' 0 32
       else signedP.extractLsb' 32 32) := by
  dsimp only [mulDiv2Step, qFastMulDiv2, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    bv1_ofBool_bne0, Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, and_self]

private theorem mulDiv4Step_done_clmul (f3 : BitVec 3) (neg rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv4Step ⟨1#1, 0#6, f3, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3.getLsbD 1 then accHi else accLo) := by
  have hb1 : (f3.extractLsb' 1 1 != 0#1) = f3.getLsbD 1 := by revert f3; decide
  dsimp only [mulDiv4Step, qFastMulDiv4, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    hb1, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv2Step_done_clmul (f3 : BitVec 3) (neg rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv2Step ⟨1#1, 0#6, f3, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3.getLsbD 1 then accHi else accLo) := by
  have hb1 : (f3.extractLsb' 1 1 != 0#1) = f3.getLsbD 1 := by revert f3; decide
  dsimp only [mulDiv2Step, qFastMulDiv2, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    hb1, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv4Step_done_div (f3 : BitVec 3) (neg rn divZ : Bool)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv4Step ⟨1#1, 0#6, f3, BitVec.ofBool neg, BitVec.ofBool rn, BitVec.ofBool divZ,
        1#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let qFinal := if divZ then 0xFFFFFFFF#32 else if neg then 0#32 - accLo else accLo
    let rFinal := if divZ then accHi else if rn then 0#32 - accHi else accHi
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3.extractLsb' 1 1 != 0#1 then rFinal else qFinal) := by
  dsimp only [mulDiv4Step, qFastMulDiv4, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    bv1_ofBool_bne0, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv2Step_done_div (f3 : BitVec 3) (neg rn divZ : Bool)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv2Step ⟨1#1, 0#6, f3, BitVec.ofBool neg, BitVec.ofBool rn, BitVec.ofBool divZ,
        1#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let qFinal := if divZ then 0xFFFFFFFF#32 else if neg then 0#32 - accLo else accLo
    let rFinal := if divZ then accHi else if rn then 0#32 - accHi else accHi
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3.extractLsb' 1 1 != 0#1 then rFinal else qFinal) := by
  dsimp only [mulDiv2Step, qFastMulDiv2, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    bv1_ofBool_bne0, Bool.false_eq_true, ↓reduceIte, and_self]

/-! ## 4. Shared Start-Cycle Lemmas for `qFastMulDiv4` & `qFastMulDiv2` (`<= std3`) -/

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

private theorem mulDiv4_start_raw (c0 : BitVec 6) (f0 : BitVec 3)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) &&
      opA.msb
    let bNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) &&
      opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsClm then 8#6 else if stIsDiv then 32#6 else 4#6
    ((qFastMulDiv4 (var := QType.interp) (fn := QType.interpFn)).interp
      (MulDivState.toQ ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩,
       MulDivIn.toQ ⟨1#1, 1#1, isClm, f3, opA, opB⟩)).1 =
      MulDivState.toQ
        ⟨1#1, stCnt, f3, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg, BitVec.ofBool divZ,
          BitVec.ofBool stIsDiv, isClm, if stIsDiv then bAbs else aAbs,
          if divZ then opA else 0#32,
          if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs⟩ := by
  have ha : opA.extractLsb' 31 1 = BitVec.ofBool opA.msb := bv32_bit31_eq_ofBool_msb opA
  have hb : opB.extractLsb' 31 1 = BitVec.ofBool opB.msb := bv32_bit31_eq_ofBool_msb opB
  dsimp only [qFastMulDiv4, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivIn.toQ, MulDivState.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rw [ha, hb]
  clear ha hb
  simp only [show (1#1 == 0#1) = false from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte]
  generalize opA.msb = ma
  generalize opB.msb = mb
  generalize (opB == 0#32) = bz
  rcases bv1_cases isClm with rfl | rfl <;>
    rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ma <;> cases mb <;> cases bz <;> rfl

private theorem mulDiv4_start_eq (c0 : BitVec 6) (f0 : BitVec 3)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) &&
      opA.msb
    let bNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) &&
      opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsClm then 8#6 else if stIsDiv then 32#6 else 4#6
    (mulDiv4Step ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
      ⟨1#1, 1#1, isClm, f3, opA, opB⟩).1 =
      ⟨1#1, stCnt, f3, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg, BitVec.ofBool divZ,
        BitVec.ofBool stIsDiv, isClm, if stIsDiv then bAbs else aAbs,
        if divZ then opA else 0#32,
        if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs⟩ :=
  congrArg MulDivState.ofQ (mulDiv4_start_raw c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClm f3 opA opB)

private theorem mulDiv2_start_raw (c0 : BitVec 6) (f0 : BitVec 3)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) &&
      opA.msb
    let bNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) &&
      opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsClm then 8#6 else if stIsDiv then 32#6 else 2#6
    ((qFastMulDiv2 (var := QType.interp) (fn := QType.interpFn)).interp
      (MulDivState.toQ ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩,
       MulDivIn.toQ ⟨1#1, 1#1, isClm, f3, opA, opB⟩)).1 =
      MulDivState.toQ
        ⟨1#1, stCnt, f3, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg, BitVec.ofBool divZ,
          BitVec.ofBool stIsDiv, isClm, if stIsDiv then bAbs else aAbs,
          if divZ then opA else 0#32,
          if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs⟩ := by
  have ha : opA.extractLsb' 31 1 = BitVec.ofBool opA.msb := bv32_bit31_eq_ofBool_msb opA
  have hb : opB.extractLsb' 31 1 = BitVec.ofBool opB.msb := bv32_bit31_eq_ofBool_msb opB
  dsimp only [qFastMulDiv2, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDivState.toQ, MulDivIn.toQ, MulDivState.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rw [ha, hb]
  clear ha hb
  simp only [show (1#1 == 0#1) = false from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte]
  generalize opA.msb = ma
  generalize opB.msb = mb
  generalize (opB == 0#32) = bz
  rcases bv1_cases isClm with rfl | rfl <;>
    rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ma <;> cases mb <;> cases bz <;> rfl

private theorem mulDiv2_start_eq (c0 : BitVec 6) (f0 : BitVec 3)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) &&
      opA.msb
    let bNeg :=
      (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) &&
      opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsClm then 8#6 else if stIsDiv then 32#6 else 2#6
    (mulDiv2Step ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
      ⟨1#1, 1#1, isClm, f3, opA, opB⟩).1 =
      ⟨1#1, stCnt, f3, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg, BitVec.ofBool divZ,
        BitVec.ofBool stIsDiv, isClm, if stIsDiv then bAbs else aAbs,
        if divZ then opA else 0#32,
        if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs⟩ :=
  congrArg MulDivState.ofQ (mulDiv2_start_raw c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClm f3 opA opB)

/-! ## 5. Unified End-to-End Theorems (`qFastMulDiv4_exact_kraken`, `qFastMulDiv2_exact_kraken`) -/

private theorem finish_mul_case (f3 : BitVec 3) (opA opB hi lo : BitVec 32)
    (hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3)
    (hProd : (hi ++ lo : BitVec 64).toNat =
      (if (f3 == 1#3 || f3 == 2#3) && opA.msb then 0#32 - opA else opA).toNat *
      (if (f3 == 1#3) && opB.msb then 0#32 - opB else opB).toNat) :
    let neg : Bool := ((f3 == 1#3 || f3 == 2#3) && opA.msb) ^^ ((f3 == 1#3) && opB.msb)
    let signedP : BitVec 64 := if neg then 0#64 - (hi ++ lo) else (hi ++ lo)
    (if f3.extractLsb' 0 2 == 0#2 then signedP.extractLsb' 0 32 else signedP.extractLsb' 32 32) =
      rvMulDivEval f3 opA opB := by
  dsimp only
  rcases hf with rfl | rfl | rfl | rfl
  · simp only [show (0#3 == 1#3) = false from rfl, show (0#3 == 2#3) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
      show ((0#3 : BitVec 3).extractLsb' 0 2 == 0#2) = true from rfl, rvMulDivEval,
      show (0#3 == 0#3) = true from rfl] at hProd ⊢
    exact bv64_lo32_mul opA opB (hi ++ lo) hProd
  · simp only [show (1#3 == 1#3) = true from rfl, show (1#3 == 2#3) = false from rfl,
      Bool.true_or, Bool.true_and,
      show ((1#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, rvMulDivEval, show (1#3 == 0#3) = false from rfl] at hProd ⊢
    rw [bv64_sign_restore_eq _ _ _ (hi ++ lo) hProd, bv32_abs_toNat opA, bv32_abs_toNat opB,
      signed_prod_sign_mag opA opB, rvMulh_eq_ofInt]
  · simp only [show (2#3 == 1#3) = false from rfl, show (2#3 == 2#3) = true from rfl,
      Bool.false_or, Bool.true_and, Bool.false_and, Bool.xor_false,
      show ((2#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, rvMulDivEval, show (2#3 == 0#3) = false from rfl] at hProd ⊢
    rw [bv64_sign_restore_eq _ _ _ (hi ++ lo) hProd, bv32_abs_toNat opA,
      signed_unsigned_prod_sign_mag opA opB, rvMulhsu_eq_ofInt]
  · simp only [show (3#3 == 1#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.xor_self,
      show ((3#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, rvMulDivEval, show (3#3 == 0#3) = false from rfl,
      show (3#3 == 3#3) = true from rfl] at hProd ⊢
    have hU := bv64_sign_restore_eq opA opB false (hi ++ lo) hProd
    simp only [Bool.false_eq_true, ↓reduceIte] at hU
    rw [hU, rvMulhu_eq_ofInt]

private theorem finish_div_case (f3 : BitVec 3) (opA opB : BitVec 32)
    (hf : f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let isSgn := !f3.getLsbD 0
    let aNeg := isSgn && opA.msb
    let bNeg := isSgn && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := opB == 0#32
    let (hi, lo) := if divZ then (opA, 0xFFFFFFFF#32) else divStepIter bAbs 32 (0#32, aAbs)
    let qFinal := if divZ then 0xFFFFFFFF#32 else if aNeg ^^ bNeg then 0#32 - lo else lo
    let rFinal := if divZ then hi else if aNeg then 0#32 - hi else hi
    (if f3.extractLsb' 1 1 != 0#1 then rFinal else qFinal) = rvMulDivEval f3 opA opB := by
  dsimp only
  cases hdz : (opB == 0#32)
  · have hbnz : opB ≠ 0#32 := by intro h; simp [h] at hdz
    rcases hf with rfl | rfl | rfl | rfl
    · -- DIV
      have hbPos : 0 < (if opB.msb then 0#32 - opB else opB).toNat := by
        rw [bv32_abs_toNat]
        refine Int.natAbs_pos.mpr fun h0 => hbnz (BitVec.eq_of_toInt_eq (by simpa using h0))
      have hDiv : (divStepIter (if opB.msb then 0#32 - opB else opB) 32
            (0#32, if opA.msb then 0#32 - opA else opA)).2 =
          (if opA.msb then 0#32 - opA else opA) / (if opB.msb then 0#32 - opB else opB) :=
        (divStepIter_32_exact _ _ hbPos).2
      simp only [show (4#3 : BitVec 3).getLsbD 0 = false from rfl, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte,
        show ((4#3 : BitVec 3).extractLsb' 1 1 != 0#1) = false from rfl,
        rvMulDivEval, show (4#3 == 0#3) = false from rfl, show (4#3 == 1#3) = false from rfl,
        show (4#3 == 2#3) = false from rfl, show (4#3 == 3#3) = false from rfl,
        show (4#3 == 4#3) = true from rfl]
      rw [hDiv]
      exact (signed_div_rem_of_sign_mag opA opB hbnz).1
    · -- DIVU
      have hbPos : 0 < opB.toNat := by
        cases h0 : opB.toNat
        · exact absurd (BitVec.eq_of_toNat_eq h0) hbnz
        · omega
      have hDiv := (divStepIter_32_exact opA opB hbPos).2
      simp only [Bool.false_eq_true, ↓reduceIte,
        show ((5#3 : BitVec 3).extractLsb' 1 1 != 0#1) = false from rfl,
        rvMulDivEval, rvDivu, hdz, show (5#3 == 0#3) = false from rfl,
        show (5#3 == 1#3) = false from rfl, show (5#3 == 2#3) = false from rfl,
        show (5#3 == 3#3) = false from rfl, show (5#3 == 4#3) = false from rfl,
        show (5#3 == 5#3) = true from rfl]
      exact hDiv
    · -- REM
      have hbPos : 0 < (if opB.msb then 0#32 - opB else opB).toNat := by
        rw [bv32_abs_toNat]
        refine Int.natAbs_pos.mpr fun h0 => hbnz (BitVec.eq_of_toInt_eq (by simpa using h0))
      have hDiv : (divStepIter (if opB.msb then 0#32 - opB else opB) 32
            (0#32, if opA.msb then 0#32 - opA else opA)).1 =
          (if opA.msb then 0#32 - opA else opA) % (if opB.msb then 0#32 - opB else opB) :=
        (divStepIter_32_exact _ _ hbPos).1
      simp only [show (6#3 : BitVec 3).getLsbD 0 = false from rfl, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte,
        show ((6#3 : BitVec 3).extractLsb' 1 1 != 0#1) = true from rfl,
        rvMulDivEval, show (6#3 == 0#3) = false from rfl, show (6#3 == 1#3) = false from rfl,
        show (6#3 == 2#3) = false from rfl, show (6#3 == 3#3) = false from rfl,
        show (6#3 == 4#3) = false from rfl, show (6#3 == 5#3) = false from rfl,
        show (6#3 == 6#3) = true from rfl]
      rw [hDiv]
      exact (signed_div_rem_of_sign_mag opA opB hbnz).2
    · -- REMU
      have hbPos : 0 < opB.toNat := by
        cases h0 : opB.toNat
        · exact absurd (BitVec.eq_of_toNat_eq h0) hbnz
        · omega
      have hDiv := (divStepIter_32_exact opA opB hbPos).1
      simp only [Bool.false_eq_true, ↓reduceIte,
        show ((7#3 : BitVec 3).extractLsb' 1 1 != 0#1) = true from rfl,
        rvMulDivEval, rvRemu, hdz, show (7#3 == 0#3) = false from rfl,
        show (7#3 == 1#3) = false from rfl, show (7#3 == 2#3) = false from rfl,
        show (7#3 == 3#3) = false from rfl, show (7#3 == 4#3) = false from rfl,
        show (7#3 == 5#3) = false from rfl, show (7#3 == 6#3) = false from rfl]
      exact hDiv
  · have hbz : opB = 0#32 := beq_iff_eq.mp hdz
    subst hbz
    rcases hf with rfl | rfl | rfl | rfl <;> simp [rvMulDivEval, rvDiv, rvDivu, rvRem, rvRemu]

/-- **Master Theorem 1 (`qFastMulDiv4_exact_kraken`, `<= std3`):**
For ALL idle states `st₀`, ALL 10 `RV32M + Zbkc` operations `(isClmul, f3)`, and ALL
`opA, opB : BitVec 32`, launching `qFastMulDiv4` and stepping `cycles = if isClmul == 1#1 then 8
else if f3.getLsbD 2 then 32 else 4` idle cycles produces `out.done = 1#1`,
`out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB` (EXACT `Kraken.RISCV`), and clears
`st'.busy = 0#1`! -/
theorem qFastMulDiv4_exact_kraken (st₀ : MulDivState) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 4
    let st1 := (mulDiv4Step st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    let stN := mulDivRun mulDiv4Step cycles st1
    let (stDone, out) := mulDiv4Step stN mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧
    out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB ∧ stDone.busy = 0#1 := by
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  rw [mulDiv4_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB]
  rcases bv1_cases isClmul with rfl | rfl
  · simp only [show (0#1 == 1#1) = false from rfl, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rvMulDivClmulEval]
    have hfSplit : (f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3) ∨
        (f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by
      rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hfSplit with hfMul | hfDiv
    · have hbit2 : f3.getLsbD 2 = false := by rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq1 : (f3.extractLsb' 0 2 == 1#2) = (f3 == 1#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq2 : (f3.extractLsb' 0 2 == 2#2) = (f3 == 2#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, hEq1, hEq2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bv1_ofBool_false_eq]
      dsimp only [mulDivRun]
      rw [mulDiv4Step_active_mul 4#6 f3 _ _ 0#1 _ 0#32 _ (by decide),
          show (4#6 - 1#6 : BitVec 6) = 3#6 from rfl]
      rw [mulDiv4Step_active_mul 3#6 f3 _ _ 0#1 _ _ _ (by decide),
          show (3#6 - 1#6 : BitVec 6) = 2#6 from rfl]
      rw [mulDiv4Step_active_mul 2#6 f3 _ _ 0#1 _ _ _ (by decide),
          show (2#6 - 1#6 : BitVec 6) = 1#6 from rfl]
      rw [mulDiv4Step_active_mul 1#6 f3 _ _ 0#1 _ _ _ (by decide),
          show (1#6 - 1#6 : BitVec 6) = 0#6 from rfl]
      obtain ⟨hb, hd, hst, hres⟩ := mulDiv4Step_done_mul f3 _ _ 0#1 _ _ _
      refine ⟨hb, hd, ?_, hst⟩
      exact hres.trans (finish_mul_case f3 opA opB _ _ hfMul (mul4_4steps_exact _ _))
    · have hbit2 : f3.getLsbD 2 = true := by rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, Bool.true_and, ↓reduceIte, bv1_ofBool_true_eq]
      rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
      rw [mulDivRun_div_iter mulDiv4Step mulDiv4Step_active_div 32 (Nat.le_refl 32)]
      cases hdz : (opB == 0#32)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let aAbs := if aNeg then 0#32 - opA else opA
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv4Step_done_div f3 (aNeg ^^ bNeg) aNeg false bAbs
          (divStepIter bAbs 32 (0#32, aAbs)).1 (divStepIter bAbs 32 (0#32, aAbs)).2
        simp only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case f3 opA opB hfDiv
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at hFin
        exact hres.trans hFin
      · simp only [↓reduceIte]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv4Step_done_div f3 (aNeg ^^ bNeg) aNeg true bAbs
          opA 0xFFFFFFFF#32
        simp only [bv1_ofBool_true_eq, ↓reduceIte] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case f3 opA opB hfDiv
        simp only [hdz, ↓reduceIte] at hFin
        exact hres.trans hFin
  · simp only [show (1#1 == 1#1) = true from rfl, Bool.not_true, Bool.false_and,
      Bool.xor_self, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq, rvMulDivClmulEval]
    rw [show (8#6 : BitVec 6) = BitVec.ofNat 6 8 from rfl]
    rw [mulDivRun_clmul_iter mulDiv4Step mulDiv4Step_active_clmul 8 (Nat.le_refl 8),
      clmul4_8steps_exact opA opB]
    obtain ⟨hb, hd, hst, hres⟩ :=
      mulDiv4Step_done_clmul f3 0#1 0#1 0#1 opA (rvClmulh opA opB) (rvClmul opA opB)
    exact ⟨hb, hd, hres, hst⟩

/-- **Master Theorem 2 (`qFastMulDiv2_exact_kraken`, `<= std3`):**
For ALL idle states `st₀`, ALL 10 `RV32M + Zbkc` operations `(isClmul, f3)`, and ALL
`opA, opB : BitVec 32`, launching `qFastMulDiv2` and stepping `cycles = if isClmul == 1#1 then 8
else if f3.getLsbD 2 then 32 else 2` idle cycles produces `out.done = 1#1`,
`out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB` (EXACT `Kraken.RISCV`), and clears
`st'.busy = 0#1`! -/
theorem qFastMulDiv2_exact_kraken (st₀ : MulDivState) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 2
    let st1 := (mulDiv2Step st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    let stN := mulDivRun mulDiv2Step cycles st1
    let (stDone, out) := mulDiv2Step stN mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧
    out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB ∧ stDone.busy = 0#1 := by
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  rw [mulDiv2_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB]
  rcases bv1_cases isClmul with rfl | rfl
  · simp only [show (0#1 == 1#1) = false from rfl, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rvMulDivClmulEval]
    have hfSplit : (f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3) ∨
        (f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by
      rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hfSplit with hfMul | hfDiv
    · have hbit2 : f3.getLsbD 2 = false := by rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq1 : (f3.extractLsb' 0 2 == 1#2) = (f3 == 1#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq2 : (f3.extractLsb' 0 2 == 2#2) = (f3 == 2#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, hEq1, hEq2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bv1_ofBool_false_eq]
      dsimp only [mulDivRun]
      rw [mulDiv2Step_active_mul 2#6 f3 _ _ 0#1 _ 0#32 _ (by decide),
          show (2#6 - 1#6 : BitVec 6) = 1#6 from rfl]
      rw [mulDiv2Step_active_mul 1#6 f3 _ _ 0#1 _ _ _ (by decide),
          show (1#6 - 1#6 : BitVec 6) = 0#6 from rfl]
      obtain ⟨hb, hd, hst, hres⟩ := mulDiv2Step_done_mul f3 _ _ 0#1 _ _ _
      refine ⟨hb, hd, ?_, hst⟩
      exact hres.trans (finish_mul_case f3 opA opB _ _ hfMul (mul2_2steps_exact _ _))
    · have hbit2 : f3.getLsbD 2 = true := by rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, Bool.true_and, ↓reduceIte, bv1_ofBool_true_eq]
      rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
      rw [mulDivRun_div_iter mulDiv2Step mulDiv2Step_active_div 32 (Nat.le_refl 32)]
      cases hdz : (opB == 0#32)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let aAbs := if aNeg then 0#32 - opA else opA
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv2Step_done_div f3 (aNeg ^^ bNeg) aNeg false bAbs
          (divStepIter bAbs 32 (0#32, aAbs)).1 (divStepIter bAbs 32 (0#32, aAbs)).2
        simp only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case f3 opA opB hfDiv
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at hFin
        exact hres.trans hFin
      · simp only [↓reduceIte]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv2Step_done_div f3 (aNeg ^^ bNeg) aNeg true bAbs
          opA 0xFFFFFFFF#32
        simp only [bv1_ofBool_true_eq, ↓reduceIte] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case f3 opA opB hfDiv
        simp only [hdz, ↓reduceIte] at hFin
        exact hres.trans hFin
  · simp only [show (1#1 == 1#1) = true from rfl, Bool.not_true, Bool.false_and,
      Bool.xor_self, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq, rvMulDivClmulEval]
    rw [show (8#6 : BitVec 6) = BitVec.ofNat 6 8 from rfl]
    rw [mulDivRun_clmul_iter mulDiv2Step mulDiv2Step_active_clmul 8 (Nat.le_refl 8),
      clmul4_8steps_exact opA opB]
    obtain ⟨hb, hd, hst, hres⟩ :=
      mulDiv2Step_done_clmul f3 0#1 0#1 0#1 opA (rvClmulh opA opB) (rvClmul opA opB)
    exact ⟨hb, hd, hres, hst⟩

/-! ## 6. `qFastMulDiv8` Active, Done, Start, & End-to-End Correctness Bridge (`<= std3`) -/

private theorem bv2_cases (f : BitVec 2) :
    f = 0#2 ∨ f = 1#2 ∨ f = 2#2 ∨ f = 3#2 := by
  revert f; decide

private theorem bv64_extract_hi32 (hi lo : BitVec 32) :
    (hi ++ lo : BitVec 64).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [h, show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega]

private theorem bv64_extract_lo32 (hi lo : BitVec 32) :
    (hi ++ lo : BitVec 64).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [h]

private theorem mulDiv8Step_active_status (st : MulDiv8State)
    (hb : st.busy = 1#1) (hcnt : st.cnt ≠ 0#6) :
    let (st', out) := mulDiv8Step st mulDivIdleIn
    st'.busy = 1#1 ∧ st'.cnt = st.cnt - 1#6 ∧ out.busy = 1#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3Lo, neg, rn, dz, id, cl, aMag, accHi, accLo⟩
  dsimp only at hb hcnt ⊢; subst hb
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
    show (1#1 &&& 0#1) = 0#1 from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    and_self]

private theorem mulDiv8Run_status (n : Nat) (hn : n ≤ 32) :
    ∀ (k : Nat) (st : MulDiv8State), k ≤ n → st.busy = 1#1 → st.cnt = BitVec.ofNat 6 n →
      (mulDiv8Run k st).busy = 1#1 ∧ (mulDiv8Run k st).cnt = BitVec.ofNat 6 (n - k) := by
  induction n with
  | zero =>
    intro k st hk hb hc
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨hb, hc⟩
  | succ m ih =>
    intro k st hk hb hc
    cases k with
    | zero => exact ⟨hb, hc⟩
    | succ j =>
      have hne : st.cnt ≠ 0#6 := by
        rw [hc]; intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      have hsub : st.cnt - 1#6 = BitVec.ofNat 6 m := by
        rw [hc]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      obtain ⟨hb', hc', _, _⟩ := mulDiv8Step_active_status st hb hne
      rw [hsub] at hc'
      dsimp only [mulDiv8Run]
      have hrec := ih (by omega) j (mulDiv8Step st mulDivIdleIn).1 (by omega) hb' hc'
      simpa only [show m + 1 - (j + 1) = m - j by omega] using hrec

private theorem mulDiv8Step_active_mul (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv8Step ⟨1#1, cnt, f3Lo, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, dz, 0#1, 0#1, aMag,
        (mul8StepPair aMag (accHi, accLo)).1, (mul8StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, mul8StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv4_extract_bit _ 0 (by decide), bv4_extract_bit _ 1 (by decide),
    bv4_extract_bit _ 2 (by decide), bv4_extract_bit _ 3 (by decide)]

private theorem mulDiv8Step_active_clmul (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv8Step ⟨1#1, cnt, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepPair aMag (accHi, accLo)).1, (clmul4StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, clmul4StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv4_extract_bit _ 0 (by decide), bv4_extract_bit _ 1 (by decide),
    bv4_extract_bit _ 2 (by decide), bv4_extract_bit _ 3 (by decide)]
  rw [clmul8_dpcsa_sum36_eq]

private theorem mulDiv8Step_active_div (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (divZ : Bool) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv8Step ⟨1#1, cnt, f3Lo, neg, rn, BitVec.ofBool divZ, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      if divZ then
        ⟨1#1, cnt - 1#6, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      else
        ⟨1#1, cnt - 1#6, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag,
          (divStepPair aMag (accHi, accLo)).1, (divStepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, divStepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  cases divZ
  · simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      bv33_bit32_eq_zero_iff, bv1_ofBool_bne0, BitVec.cast_eq]
  · simp only [hcz, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, bv1_ofBool_true_eq,
      Bool.false_eq_true, ↓reduceIte]

private theorem mulDiv8Run_mul_iter (n : Nat) (hn : n ≤ 8) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv8Run n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 0#1, aMag,
        (mul8StepIter aMag n (accHi, accLo)).1, (mul8StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv8Run, mul8StepIter]
    rw [mulDiv8Step_active_mul (BitVec.ofNat 6 (k + 1)) f3Lo neg rn dz aMag accHi accLo hne, hsub]
    exact ih (by omega) _ _

private theorem mulDiv8Run_clmul_iter (n : Nat) (hn : n ≤ 8) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv8Run n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepIter aMag n (accHi, accLo)).1, (clmul4StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv8Run, clmul4StepIter]
    rw [mulDiv8Step_active_clmul (BitVec.ofNat 6 (k + 1)) f3Lo neg rn dz aMag accHi accLo hne,
      hsub]
    exact ih (by omega) _ _

private theorem mulDiv8Run_div_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (divZ : Bool) (aMag accHi accLo : BitVec 32) :
    mulDiv8Run n
        ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, BitVec.ofBool divZ, 1#1, 0#1, aMag, accHi, accLo⟩ =
      if divZ then
        ⟨1#1, 0#6, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      else
        ⟨1#1, 0#6, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag,
          (divStepIter aMag n (accHi, accLo)).1, (divStepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero =>
    cases divZ <;> rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv8Run]
    rw [mulDiv8Step_active_div (BitVec.ofNat 6 (k + 1)) f3Lo neg rn divZ aMag accHi accLo hne,
      hsub]
    cases divZ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [divStepIter]
      have hrec := ih (by omega) (divStepPair aMag (accHi, accLo)).1
        (divStepPair aMag (accHi, accLo)).2
      simpa only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte] using hrec
    · simp only [↓reduceIte]
      have hrec := ih (by omega) accHi accLo
      simpa only [bv1_ofBool_true_eq, ↓reduceIte] using hrec

private theorem mulDiv8Step_done_mul (f3Lo : BitVec 2) (neg : Bool) (rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv8Step ⟨1#1, 0#6, f3Lo, BitVec.ofBool neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩
        mulDivIdleIn
    let prod64 : BitVec 64 := accHi ++ accLo
    let signedP : BitVec 64 := if neg then 0#64 - prod64 else prod64
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result =
      (if f3Lo == 0#2 then signedP.extractLsb' 0 32 else signedP.extractLsb' 32 32) := by
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;> cases neg <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 &&& 0#1) = 0#1 from rfl, h0a, show (0#2 == 0#2) = true from rfl,
      show (1#2 == 0#2) = false from rfl, show (2#2 == 0#2) = false from rfl,
      show (3#2 == 0#2) = false from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
      Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, true_and]
  · exact (bv64_extract_lo32 accHi accLo).symm
  · exact (bv64_neg_lo32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm

private theorem mulDiv8Step_done_clmul (f3Lo : BitVec 2) (neg rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv8Step ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3Lo.getLsbD 1 then accHi else accLo) := by
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((1#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((2#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((3#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).getLsbD 1) = false from rfl,
      show ((1#2 : BitVec 2).getLsbD 1) = false from rfl,
      show ((2#2 : BitVec 2).getLsbD 1) = true from rfl,
      show ((3#2 : BitVec 2).getLsbD 1) = true from rfl,
      bv1_ofBool_true_eq, bv1_ofBool_false_eq, h0a, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv8Step_done_div (f3Lo : BitVec 2) (neg rn divZ : Bool)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv8Step ⟨1#1, 0#6, f3Lo, BitVec.ofBool neg, BitVec.ofBool rn, BitVec.ofBool divZ,
        1#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let qFinal := if divZ then 0xFFFFFFFF#32 else if neg then 0#32 - accLo else accLo
    let rFinal := if divZ then accHi else if rn then 0#32 - accHi else accHi
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3Lo.extractLsb' 1 1 != 0#1 then rFinal else qFinal) := by
  dsimp only [mulDiv8Step, qFastMulDiv8, mulDivIdleIn, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;>
    cases divZ <;> cases neg <;> cases rn <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 &&& 1#1) = 0#1 from rfl,
      show (0#1 &&& 0#1) = 0#1 from rfl,
      show ((0#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((1#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((2#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((3#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      BitVec.cast_eq, bv32_not_add_one_eq_neg, and_self]

private theorem mulDiv8_start_raw (c0 : BitVec 6) (f0 : BitVec 2)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) && opA.msb
    let bNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsDiv then 32#6 else 8#6
    ((qFastMulDiv8 (var := QType.interp) (fn := QType.interpFn)).interp
      (MulDiv8State.toQ ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩,
       MulDivIn.toQ ⟨1#1, 1#1, isClm, f3, opA, opB⟩)).1 =
      MulDiv8State.toQ
        ⟨1#1, stCnt, f3.extractLsb' 0 2, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg,
          BitVec.ofBool divZ, BitVec.ofBool stIsDiv, isClm, if stIsDiv then bAbs else aAbs,
          if divZ then opA else 0#32,
          if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs⟩ := by
  have ha : opA.extractLsb' 31 1 = BitVec.ofBool opA.msb := bv32_bit31_eq_ofBool_msb opA
  have hb : opB.extractLsb' 31 1 = BitVec.ofBool opB.msb := bv32_bit31_eq_ofBool_msb opB
  dsimp only [qFastMulDiv8, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDivIn.toQ, MulDiv8State.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rw [ha, hb]
  clear ha hb
  simp only [show (1#1 == 0#1) = false from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte]
  generalize opA.msb = ma
  generalize opB.msb = mb
  generalize (opB == 0#32) = bz
  rcases bv1_cases isClm with rfl | rfl <;>
    rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ma <;> cases mb <;> cases bz <;> rfl

private theorem mulDiv8_start_eq (c0 : BitVec 6) (f0 : BitVec 2)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) && opA.msb
    let bNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsDiv then 32#6 else 8#6
    (mulDiv8Step ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
      ⟨1#1, 1#1, isClm, f3, opA, opB⟩).1 =
      ⟨1#1, stCnt, f3.extractLsb' 0 2, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg,
        BitVec.ofBool divZ, BitVec.ofBool stIsDiv, isClm, if stIsDiv then bAbs else aAbs,
        if divZ then opA else 0#32,
        if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs⟩ :=
  congrArg MulDiv8State.ofQ
    (mulDiv8_start_raw c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClm f3 opA opB)

/-- **Master Theorem 3 (`qFastMulDiv8_exact_kraken`, `<= std3`):**
For ALL idle states `st₀ : MulDiv8State`, ALL 10 `RV32M + Zbkc` operations `(isClmul, f3)`,
and ALL `opA, opB : BitVec 32`, launching `qFastMulDiv8` and stepping
`cycles = if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8` idle cycles produces
`out.done = 1#1`, `out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB`
(EXACT `Kraken.RISCV`), and clears `st'.busy = 0#1`! -/
theorem qFastMulDiv8_exact_kraken (st₀ : MulDiv8State) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
    let st1 := (mulDiv8Step st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    let stN := mulDiv8Run cycles st1
    let (stDone, out) := mulDiv8Step stN mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧
    out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB ∧ stDone.busy = 0#1 := by
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  rw [mulDiv8_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB]
  rcases bv1_cases isClmul with rfl | rfl
  · simp only [show (0#1 == 1#1) = false from rfl, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rvMulDivClmulEval]
    have hfSplit : (f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3) ∨
        (f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by
      rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hfSplit with hfMul | hfDiv
    · have hbit2 : f3.getLsbD 2 = false := by rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq1 : (f3.extractLsb' 0 2 == 1#2) = (f3 == 1#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq2 : (f3.extractLsb' 0 2 == 2#2) = (f3 == 2#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, hEq1, hEq2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bv1_ofBool_false_eq]
      rw [show (8#6 : BitVec 6) = BitVec.ofNat 6 8 from rfl]
      rw [mulDiv8Run_mul_iter 8 (Nat.le_refl 8)]
      obtain ⟨hb, hd, hst, hres⟩ := mulDiv8Step_done_mul (f3.extractLsb' 0 2) _ _ 0#1 _ _ _
      refine ⟨hb, hd, ?_, hst⟩
      exact hres.trans (finish_mul_case f3 opA opB _ _ hfMul (mul8_8steps_exact _ _))
    · have hbit2 : f3.getLsbD 2 = true := by rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      have hEx1 : (f3.extractLsb' 0 2).extractLsb' 1 1 = f3.extractLsb' 1 1 := by
        rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, Bool.true_and, ↓reduceIte, bv1_ofBool_true_eq]
      rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
      rw [mulDiv8Run_div_iter 32 (Nat.le_refl 32)]
      cases hdz : (opB == 0#32)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let aAbs := if aNeg then 0#32 - opA else opA
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv8Step_done_div (f3.extractLsb' 0 2)
          (aNeg ^^ bNeg) aNeg false bAbs
          (divStepIter bAbs 32 (0#32, aAbs)).1 (divStepIter bAbs 32 (0#32, aAbs)).2
        simp only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, hEx1] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case f3 opA opB hfDiv
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at hFin
        exact hres.trans hFin
      · simp only [↓reduceIte]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv8Step_done_div (f3.extractLsb' 0 2)
          (aNeg ^^ bNeg) aNeg true bAbs opA 0xFFFFFFFF#32
        simp only [bv1_ofBool_true_eq, ↓reduceIte, hEx1] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case f3 opA opB hfDiv
        simp only [hdz, ↓reduceIte] at hFin
        exact hres.trans hFin
  · simp only [show (1#1 == 1#1) = true from rfl, Bool.not_true, Bool.false_and,
      Bool.xor_self, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq, rvMulDivClmulEval]
    have hBit1 : (f3.extractLsb' 0 2).getLsbD 1 = f3.getLsbD 1 := by revert f3; decide
    rw [show (8#6 : BitVec 6) = BitVec.ofNat 6 8 from rfl]
    rw [mulDiv8Run_clmul_iter 8 (Nat.le_refl 8), clmul4_8steps_exact opA opB]
    obtain ⟨hb, hd, hst, hres⟩ := mulDiv8Step_done_clmul (f3.extractLsb' 0 2)
      0#1 0#1 0#1 opA (rvClmulh opA opB) (rvClmul opA opB)
    rw [hBit1] at hres
    exact ⟨hb, hd, hres, hst⟩

/-- **Master Theorem 4 (`qFastMulDiv8_const_time`, `<= std3`):**
Strictly operand-independent constant-time cycle count for `qFastMulDiv8`:
for ALL idle `st₀`, ALL `(isClmul, f3)`, and ALL `opA, opB : BitVec 32`,
`qFastMulDiv8` stays busy with `done = 0#1` for EVERY active cycle `k < cycles`
(`cycles = 8` for `MUL*`/`CLMUL*`, `32` for `DIV*`/`REM*`, never early-exiting on `0` or
`INT_MIN / -1`), and asserts `done = 1#1` on exact cycle `cycles`. -/
theorem qFastMulDiv8_const_time (st₀ : MulDiv8State) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
    let st1 := (mulDiv8Step st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    (∀ k, k < cycles →
      let out := (mulDiv8Step (mulDiv8Run k st1) mulDivIdleIn).2
      out.busy = 1#1 ∧ out.done = 0#1) ∧
    (let (stDone, out) := mulDiv8Step (mulDiv8Run cycles st1) mulDivIdleIn
     out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1) := by
  have hExact := qFastMulDiv8_exact_kraken st₀ isClmul f3 opA opB hIdle
  refine ⟨?_, ⟨hExact.1, hExact.2.1, hExact.2.2.2⟩⟩
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  intro k hk
  let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
  let st1 := (mulDiv8Step ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
  have hSt1 := mulDiv8_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB
  have hCyclesLe : cycles ≤ 32 := by
    dsimp only [cycles]
    cases (isClmul == 1#1) <;> cases f3.getLsbD 2 <;> decide
  have hb1 : st1.busy = 1#1 := by dsimp only [st1]; rw [hSt1]
  have hc1 : st1.cnt = BitVec.ofNat 6 cycles := by
    dsimp only [st1]; rw [hSt1]; dsimp only [cycles]
    cases (isClmul == 1#1) <;> cases f3.getLsbD 2 <;> rfl
  obtain ⟨hbk, hck⟩ := mulDiv8Run_status cycles hCyclesLe k st1 (by omega) hb1 hc1
  have hne : (mulDiv8Run k st1).cnt ≠ 0#6 := by
    rw [hck]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  obtain ⟨_, _, hbo, hdo⟩ := mulDiv8Step_active_status (mulDiv8Run k st1) hbk hne
  exact ⟨hbo, hdo⟩

/-- Exact `runMulDiv8` wrapper theorem for ALL 10 `RV32M + Zbkc` ops and ALL 32-bit operands. -/
theorem runMulDiv8_exact (isClmul : BitVec 1) (f3 : BitVec 3) (a b : BitVec 32) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
    runMulDiv8 cycles isClmul f3 a b =
      (rvMulDivClmulEval (isClmul == 1#1) f3 a b, true) := by
  have h := qFastMulDiv8_exact_kraken mulDiv8StateReset isClmul f3 a b rfl
  dsimp only [runMulDiv8] at h ⊢
  generalize mulDiv8Step
    (mulDiv8Run (if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8)
      (mulDiv8Step mulDiv8StateReset
        { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1)
    mulDivIdleIn = p at h ⊢
  rcases p with ⟨stDone, out⟩
  dsimp only at h ⊢
  rw [h.2.2.1, h.2.1]
  rfl

#assert_std3 qFastMulDiv4_exact_kraken
#assert_std3 qFastMulDiv2_exact_kraken
#assert_std3 qFastMulDiv8_exact_kraken
#assert_std3 qFastMulDiv8_const_time
#assert_std3 runMulDiv8_exact

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivBridge
