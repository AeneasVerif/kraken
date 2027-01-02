/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDivSpec
meta import LeanQbe.T.Native.Std3Guard

/-!
# Formal Sequential Refinement: `110`-FF Iterative `qAgateMulDiv` ⊑ `AgateMulDivSpec`

Proves (`<= std3`, zero `sorry`, across **all `2^64` operand pairs `(opA, opB)`**) that the
synthesizable `110`-FF iterative radix-16 multiplier / GF(2) CLMUL / 1-bit restoring divider
(`AgateMulDiv`) refines the `12`-line pure architectural multi-cycle specification
(`stepMulDivSpec`):

1. **Exact Cycle-Level Fidelity:** identical `busy` and `cnt` on every single cycle (`8` active
   cycles for `MUL*`/`CLMUL*`, `32` active cycles for `DIV*`/`REM*`, plus done cycle).
2. **Exact Architectural Output:** on the done cycle (`cnt = 0`), `out[31:0]` equals
   `rvMulDivSpec isClmul f3 opA opB` for all 10 `RV32M + Zbc` operations (`MUL`, `MULH`, `MULHSU`,
   `MULHU`, `CLMUL`, `CLMULH`, `DIV`, `DIVU`, `REM`, `REMU`), including `÷ 0` and
   signed overflow `0x80000000 ÷ 0xFFFFFFFF`.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Pure Lean Mirror `mulDivStep` & Cycle-Stepping Harness -/

/-- Pure Lean functional mirror of `aMulDiv` on unpacked `AgateMulDivState` / `AgateMulDivIn`. -/
def mulDivStep (st : AgateMulDivState) (inp : AgateMulDivIn) : AgateMulDivState × BitVec 33 :=
  let stIsClm := inp.isClmul == 1#1
  let stIsDiv := (!stIsClm) && (inp.f3.extractLsb' 2 1 == 1#1)
  let f3LoIn  := inp.f3.extractLsb' 0 2
  let sgnA    := (!stIsClm) && (if stIsDiv then !(inp.f3.extractLsb' 0 1 == 1#1)
                                else (f3LoIn == 1#2) || (f3LoIn == 2#2))
  let sgnB    := (!stIsClm) && (if stIsDiv then !(inp.f3.extractLsb' 0 1 == 1#1)
                                else f3LoIn == 1#2)
  let aNeg    := sgnA && (inp.opA.extractLsb' 31 1 == 1#1)
  let bNeg    := sgnB && (inp.opB.extractLsb' 31 1 == 1#1)
  let aAbs    := if aNeg then BitVec.ofInt 32 (-inp.opA.toInt) else inp.opA
  let bAbs    := if bNeg then BitVec.ofInt 32 (-inp.opB.toInt) else inp.opB
  let divZ    := stIsDiv && (inp.opB == 0#32)
  let n4      := st.accLo.extractLsb' 0 4
  let aMagN   := st.aMag.toNat
  let mulSum36Plain := BitVec.ofNat 36 (st.accHi.toNat
    + (if n4.extractLsb' 0 1 == 1#1 then aMagN else 0)
    + (if n4.extractLsb' 1 1 == 1#1 then 2 * aMagN else 0)
    + (if n4.extractLsb' 2 1 == 1#1 then 4 * aMagN else 0)
    + (if n4.extractLsb' 3 1 == 1#1 then 8 * aMagN else 0))
  let clmSum36 := st.accHi.setWidth 36
    ^^^ (if n4.extractLsb' 0 1 == 1#1 then st.aMag.setWidth 36 else 0#36)
    ^^^ (if n4.extractLsb' 1 1 == 1#1 then st.aMag.setWidth 36 <<< 1 else 0#36)
    ^^^ (if n4.extractLsb' 2 1 == 1#1 then st.aMag.setWidth 36 <<< 2 else 0#36)
    ^^^ (if n4.extractLsb' 3 1 == 1#1 then st.aMag.setWidth 36 <<< 3 else 0#36)
  let mulSum36 := if st.isClmul == 1#1 then clmSum36 else mulSum36Plain
  let mulHi'   := mulSum36.extractLsb' 4 32
  let mulLo'   := ((mulSum36.extractLsb' 0 4 ++
    st.accLo.extractLsb' 4 28).cast (by omega) : BitVec 32)
  let trialN   := 2 * st.accHi.toNat + (st.accLo.extractLsb' 31 1).toNat
  let sub33    := BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))
  let geDiv    := !(sub33.extractLsb' 32 1 == 1#1)
  let divHi'   := if geDiv then sub33.extractLsb' 0 32 else BitVec.ofNat 32 trialN
  let divLo'   := ((st.accLo.extractLsb' 0 31 ++ BitVec.ofBool geDiv).cast (by omega) : BitVec 32)
  let cntN     := st.cnt.toNat
  let cntZero  := cntN == 0
  let wantHi   := if (st.isClmul == 1#1) || (st.isDiv == 1#1)
                  then st.f3Lo.extractLsb' 1 1 == 1#1 else st.f3Lo != 0#2
  let rawWord  := if wantHi then st.accHi else st.accLo
  let doNeg    := (!(st.isClmul == 1#1)) &&
                  (if (st.isDiv == 1#1) && (st.f3Lo.extractLsb' 1 1 == 1#1)
                   then st.remNeg == 1#1 else st.negOut == 1#1)
  let negCin   := if (!(st.isDiv == 1#1)) && wantHi then st.accLo == 0#32 else true
  let isDivZ   := (st.isDiv == 1#1) && (st.divByZero == 1#1)
  let done33   := if isDivZ && (!(st.f3Lo.extractLsb' 1 1 == 1#1)) then 0x0FFFFFFFF#33
                  else if (!isDivZ) && doNeg
                    then BitVec.ofNat 33 ((~~~rawWord).toNat + (BitVec.ofBool negCin).toNat)
                  else rawWord.setWidth 33
  let stNext : AgateMulDivState :=
    if !(inp.rstN == 1#1) then AgateMulDivState.ofQ (QType.default _)
    else if st.busy == 1#1 then
      { st with
        busy  := BitVec.ofBool (!cntZero)
      , cnt   := if cntN == 0 then st.cnt else BitVec.ofNat 6 (cntN - 1)
      , accHi := if cntZero || isDivZ then st.accHi else if st.isDiv == 1#1 then divHi' else mulHi'
      , accLo := if cntZero then st.accLo else if st.isDiv == 1#1 then divLo' else mulLo' }
    else if inp.start == 1#1 then
      { busy := 1#1, cnt := if stIsDiv then 32#6 else 8#6, f3Lo := f3LoIn
      , negOut := BitVec.ofBool (aNeg ^^ bNeg), remNeg := BitVec.ofBool aNeg
      , divByZero := BitVec.ofBool divZ, isDiv := BitVec.ofBool stIsDiv
      , isClmul := BitVec.ofBool stIsClm, aMag := bAbs
      , accHi := if divZ then inp.opA else 0#32, accLo := aAbs }
    else st
  let out33 := if cntZero then done33 else if st.isDiv == 1#1 then sub33
    else mulSum36.extractLsb' 0 33
  (stNext, out33)

/-- Run `n` active cycles (`rstN = 1, start = 0`) of `mulDivStep`. -/
def runMulDivActive (st : AgateMulDivState) : Nat → AgateMulDivState
  | 0     => st
  | k + 1 => (mulDivStep (runMulDivActive st k)
               { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }).1

/-- Run `n` active cycles (`rstN = true, start = false`) of `stepMulDivSpec`. -/
def runSpecActive (st : MulDivSpecState) : Nat → MulDivSpecState
  | 0     => st
  | k + 1 => (stepMulDivSpec (runSpecActive st k) true false false 0#3 0#32 0#32).1

end

public section
/-! ## 2. Exact Bit-Level Helper Lemmas -/

private theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h := b.isLt
  cases hn : b.toNat with
  | zero => left; exact BitVec.eq_of_toNat_eq (by simpa using hn)
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    right; exact BitVec.eq_of_toNat_eq (by simpa using hn)

private theorem bv1_eq1_iff_getLsbD0 (b : BitVec 1) : (b == 1#1) = b.getLsbD 0 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

private theorem extract1_eq1_iff {w : Nat} (x : BitVec w) (k : Nat) :
    (x.extractLsb' k 1 == 1#1) = x.getLsbD k := by
  rw [bv1_eq1_iff_getLsbD0]; simp

private theorem extract1_toNat_eq_ite {w : Nat} (x : BitVec w) (k : Nat) :
    (if x.extractLsb' k 1 == 1#1 then 1 else 0) = (x.toNat / 2 ^ k) % 2 := by
  have hd : (x.extractLsb' k 1).toNat = (x.toNat / 2 ^ k) % 2 := by
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rcases bv1_cases (x.extractLsb' k 1) with h | h <;> simp [h] at hd ⊢ <;> omega

private theorem extract1_toNat_div {w : Nat} (x : BitVec w) (k : Nat) :
    (x.extractLsb' k 1).toNat = (x.toNat / 2 ^ k) % 2 := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem msb_eq_decide {w : Nat} (x : BitVec (w + 1)) :
    (x.extractLsb' w 1 == 1#1) = decide (2 ^ w ≤ x.toNat) := by
  have hx : x.toNat < 2 ^ w * 2 := by
    have := x.isLt; rwa [Nat.pow_succ] at this
  have h1 := extract1_toNat_eq_ite x w
  have hdiv : x.toNat / 2 ^ w < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; omega
  have hmod : (x.toNat / 2 ^ w) % 2 = x.toNat / 2 ^ w := Nat.mod_eq_of_lt hdiv
  rw [hmod] at h1
  cases hb : (x.extractLsb' w 1 == 1#1)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
    have hlt : x.toNat < 2 ^ w := by
      have hdiv0 : x.toNat / 2 ^ w = 0 := by omega
      have hdm := Nat.div_add_mod x.toNat (2 ^ w)
      have hml := Nat.mod_lt x.toNat (Nat.pow_pos (a := 2) (n := w) (by omega))
      rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    simp [show ¬(2 ^ w ≤ x.toNat) by omega]
  · simp only [hb, ↓reduceIte] at h1
    have hge : 2 ^ w ≤ x.toNat := by
      have hdiv1 : 1 ≤ x.toNat / 2 ^ w := by omega
      have : 1 * 2 ^ w ≤ x.toNat := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mp hdiv1
      omega
    simp [hge]

private theorem bv4_sum_eq_mul (n4 : BitVec 4) (m : Nat) :
    (if n4.extractLsb' 0 1 == 1#1 then m else 0) +
    (if n4.extractLsb' 1 1 == 1#1 then 2 * m else 0) +
    (if n4.extractLsb' 2 1 == 1#1 then 4 * m else 0) +
    (if n4.extractLsb' 3 1 == 1#1 then 8 * m else 0) =
    n4.toNat * m := by
  have hlt := n4.isLt
  have h0 := extract1_toNat_eq_ite n4 0
  have h1 := extract1_toNat_eq_ite n4 1
  have h2 := extract1_toNat_eq_ite n4 2
  have h3 := extract1_toNat_eq_ite n4 3
  simp only [Nat.pow_zero, Nat.div_one, show 2 ^ 1 = 2 by decide,
    show 2 ^ 2 = 4 by decide, show 2 ^ 3 = 8 by decide] at h0 h1 h2 h3
  have hdec : n4.toNat =
      n4.toNat % 2 + 2 * (n4.toNat / 2 % 2) + 4 * (n4.toNat / 4 % 2) + 8 * (n4.toNat / 8 % 2) := by
    omega
  cases hb0 : (n4.extractLsb' 0 1 == 1#1) <;>
  cases hb1 : (n4.extractLsb' 1 1 == 1#1) <;>
  cases hb2 : (n4.extractLsb' 2 1 == 1#1) <;>
  cases hb3 : (n4.extractLsb' 3 1 == 1#1) <;>
  simp only [hb0, hb1, hb2, hb3, ↓reduceIte, Bool.false_eq_true] at h0 h1 h2 h3 ⊢ <;>
  (rw [hdec, ← h0, ← h1, ← h2, ← h3]; omega)

private theorem bv32_abs_toNat (x : BitVec 32) (sgn : Bool) :
    let neg := sgn && (x.extractLsb' 31 1 == 1#1)
    let xAbs := if neg then BitVec.ofInt 32 (-x.toInt) else x
    (if neg then -(xAbs.toNat : Int) else (xAbs.toNat : Int)) =
      if sgn then x.toInt else (x.toNat : Int) := by
  intro neg xAbs
  have hx := x.isLt
  have hmsb : (x.extractLsb' 31 1 == 1#1) = decide (2 ^ 31 ≤ x.toNat) := msb_eq_decide x
  cases sgn
  · simp [neg, xAbs]
  · simp only [↓reduceIte] at neg xAbs ⊢
    by_cases hge : 2 ^ 31 ≤ x.toNat
    · have hneg : neg = true := by simp [neg, hmsb, hge]
      have htoInt : x.toInt = (x.toNat : Int) - 2 ^ 32 := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [show ¬(2 * x.toNat < 2 ^ 32) by omega]
      have habs : xAbs.toNat = 2 ^ 32 - x.toNat := by
        simp only [xAbs, hneg, ↓reduceIte, BitVec.toNat_ofInt, htoInt]
        have hpos : -(↑x.toNat - (2 : Int) ^ 32) = ((2 ^ 32 - x.toNat : Nat) : Int) := by omega
        rw [hpos, ← Int.natCast_emod, Int.toNat_natCast]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hneg, ↓reduceIte, habs, htoInt]; omega
    · have hneg : neg = false := by simp [neg, hmsb, hge]
      have htoInt : x.toInt = (x.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * x.toNat < 2 ^ 32 by omega]
      simp [hneg, xAbs, htoInt]

private theorem mul_lt_2p64 (a b : BitVec 32) : a.toNat * b.toNat < 2 ^ 64 := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have h1 : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  simpa [show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by decide] using h1

private theorem nat_mul_pow2_or_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    a * 2 ^ k ||| b = a * 2 ^ k + b := by
  have h := Nat.shiftLeft_add_eq_or_of_lt hb a
  simpa [Nat.shiftLeft_eq] using h.symm

private theorem nat_mod_mul (a p q : Nat) :
    a % (p * q) = a % p + (a / p % q) * p := by
  have h1 := (Nat.div_add_mod (a % (p * q)) p).symm
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd a (Nat.dvd_mul_right p q),
      Nat.mul_comm p (a / p % q), Nat.add_comm] at h1
  exact h1

private theorem bv1_0_eq_1 : (0#1 == 1#1) = false := rfl
private theorem bv1_1_eq_1 : (1#1 == 1#1) = true := rfl
private theorem bv1_ofBool_true : BitVec.ofBool true = 1#1 := rfl
private theorem bv1_ofBool_false : BitVec.ofBool false = 0#1 := rfl

private theorem setWidth33_extract32 (w : BitVec 32) : (w.setWidth 33).extractLsb' 0 32 = w := by
  apply BitVec.eq_of_toNat_eq
  have hlt := w.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (show w.toNat < 2 ^ 33 by omega), Nat.mod_eq_of_lt hlt]

/-! ## 3. Part A: `8`-Cycle Radix-16 `MUL` / `MULH` / `MULHSU` / `MULHU` Invariant & Proof -/

private theorem mul_active_step (st : AgateMulDivState)
    (hbusy : st.busy = 1#1) (hcnt : st.cnt.toNat ≠ 0)
    (hdiv : st.isDiv = 0#1) (hclm : st.isClmul = 0#1) :
    let inp : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let s' := (mulDivStep st inp).1
    let n4 := st.accLo.toNat % 16
    let sum := st.accHi.toNat + n4 * st.aMag.toNat
    s'.busy = 1#1 ∧
    s'.cnt = BitVec.ofNat 6 (st.cnt.toNat - 1) ∧
    s'.f3Lo = st.f3Lo ∧ s'.negOut = st.negOut ∧ s'.remNeg = st.remNeg ∧
    s'.divByZero = st.divByZero ∧ s'.isDiv = 0#1 ∧ s'.isClmul = 0#1 ∧
    s'.aMag = st.aMag ∧
    s'.accHi.toNat = sum / 16 ∧
    s'.accLo.toNat = (sum % 16) * 2 ^ 28 + st.accLo.toNat / 16 := by
  intro inp s' n4 sum
  have hsum_lt : sum < 2 ^ 36 := by
    have h1 := st.accHi.isLt; have h2 := st.aMag.isLt
    have hn4 : n4 < 16 := Nat.mod_lt _ (by omega)
    have hmul : n4 * st.aMag.toNat ≤ 15 * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmulSum :
      (BitVec.ofNat 36 (st.accHi.toNat
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 0 1 == 1#1 then st.aMag.toNat else 0)
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 1 1 == 1#1 then 2 * st.aMag.toNat else 0)
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 2 1 == 1#1 then 4 * st.aMag.toNat else 0)
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 3 1 == 1#1 then 8 * st.aMag.toNat
          else 0))).toNat = sum := by
    have hb4 := bv4_sum_eq_mul (st.accLo.extractLsb' 0 4) st.aMag.toNat
    have hn4 : (st.accLo.extractLsb' 0 4).toNat = n4 := by
      simp [n4, BitVec.extractLsb'_toNat]
    rw [hn4] at hb4
    rw [BitVec.toNat_ofNat]
    have heq : st.accHi.toNat
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 0 1 == 1#1 then st.aMag.toNat else 0)
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 1 1 == 1#1 then 2 * st.aMag.toNat else 0)
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 2 1 == 1#1 then 4 * st.aMag.toNat else 0)
        + (if (st.accLo.extractLsb' 0 4).extractLsb' 3 1 == 1#1 then 8 * st.aMag.toNat else 0) =
          sum := by
      omega
    rw [heq, Nat.mod_eq_of_lt hsum_lt]
  have hcz : (st.cnt.toNat == 0) = false := beq_false_of_ne hcnt
  simp only [s', mulDivStep, inp, hbusy, hdiv, hclm, hcz, bv1_0_eq_1, bv1_1_eq_1, bv1_ofBool_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.or_self, true_and]
  refine ⟨?_, ?_⟩
  · simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hmulSum]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hmulSum]
    have hlo_lt : st.accLo.toNat / 16 < 2 ^ 28 := by have := st.accLo.isLt; omega
    have h16 : 2 ^ 4 = 16 := rfl
    have h1 : sum / 2 ^ 0 = sum := Nat.div_one sum
    rw [h1, h16, Nat.mod_eq_of_lt hlo_lt]
    exact nat_mul_pow2_or_eq_add hlo_lt

/-- Radix-16 `MUL*` loop invariant over `k ≤ 8` active cycles (`p_k = (aAbs % 2^(4k)) * bAbs`). -/
theorem mul_loop_inv (st0 : AgateMulDivState) (aAbs bAbs : BitVec 32)
    (hbusy : st0.busy = 1#1) (hcnt : st0.cnt = 8#6)
    (hdiv : st0.isDiv = 0#1) (hclm : st0.isClmul = 0#1)
    (ham : st0.aMag = bAbs) (hhi : st0.accHi = 0#32) (hlo : st0.accLo = aAbs) :
    ∀ k ≤ 8,
      let sk := runMulDivActive st0 k
      let pk := (aAbs.toNat % 2 ^ (4 * k)) * bAbs.toNat
      sk.busy = 1#1 ∧
      sk.cnt = BitVec.ofNat 6 (8 - k) ∧
      sk.f3Lo = st0.f3Lo ∧ sk.negOut = st0.negOut ∧ sk.remNeg = st0.remNeg ∧
      sk.divByZero = st0.divByZero ∧ sk.isDiv = 0#1 ∧ sk.isClmul = 0#1 ∧
      sk.aMag = bAbs ∧
      sk.accHi.toNat = pk / 2 ^ (4 * k) ∧
      sk.accLo.toNat = (pk % 2 ^ (4 * k)) * 2 ^ (32 - 4 * k) + aAbs.toNat / 2 ^ (4 * k) := by
  intro k hk
  induction k with
  | zero =>
    simp [runMulDivActive, hbusy, hcnt, hdiv, hclm, ham, hhi, hlo, Nat.mod_one, Nat.div_one]
  | succ k ih =>
    obtain ⟨hb, hc, hf3, hneg, hrem, hdz, hd, hcl, ha, haccH, haccL⟩ := ih (by omega)
    have hcntNe : (runMulDivActive st0 k).cnt.toNat ≠ 0 := by
      rw [hc, BitVec.toNat_ofNat]; omega
    obtain ⟨hb', hc', hf3', hneg', hrem', hdz', hd', hcl', ha', hhi', hlo'⟩ :=
      mul_active_step (runMulDivActive st0 k) hb hcntNe hd hcl
    have hpow_step : 2 ^ (4 * (k + 1)) = 2 ^ (4 * k) * 16 := by
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, Nat.pow_add]
    have hpow_rem : 2 ^ (32 - 4 * k) = 16 * 2 ^ (32 - 4 * (k + 1)) := by
      rw [show 32 - 4 * k = 4 + (32 - 4 * (k + 1)) by omega, Nat.pow_add]
    have hn4_eq : (runMulDivActive st0 k).accLo.toNat % 16 = (aAbs.toNat / 2 ^ (4 * k)) % 16 := by
      rw [haccL, hpow_rem]
      have hmul : (aAbs.toNat % 2 ^ (4 * k) * bAbs.toNat % 2 ^ (4 * k)) *
                  (16 * 2 ^ (32 - 4 * (k + 1))) =
                  16 * ((aAbs.toNat % 2 ^ (4 * k) * bAbs.toNat % 2 ^ (4 * k)) *
                  2 ^ (32 - 4 * (k + 1))) := by
        rw [Nat.mul_left_comm]
      rw [hmul, Nat.mul_add_mod]
    have ha_split : aAbs.toNat % 2 ^ (4 * (k + 1)) =
        aAbs.toNat % 2 ^ (4 * k) + ((aAbs.toNat / 2 ^ (4 * k)) % 16) * 2 ^ (4 * k) := by
      rw [hpow_step, nat_mod_mul]
    have hpk1 : (aAbs.toNat % 2 ^ (4 * (k + 1))) * bAbs.toNat =
        (aAbs.toNat % 2 ^ (4 * k)) * bAbs.toNat +
        ((aAbs.toNat / 2 ^ (4 * k)) % 16) * bAbs.toNat * 2 ^ (4 * k) := by
      rw [ha_split, Nat.add_mul, Nat.mul_right_comm ((aAbs.toNat / 2 ^ (4 * k)) % 16)]
    have hsum_eq : (runMulDivActive st0 k).accHi.toNat +
        ((runMulDivActive st0 k).accLo.toNat % 16) * (runMulDivActive st0 k).aMag.toNat =
        ((aAbs.toNat % 2 ^ (4 * (k + 1))) * bAbs.toNat) / 2 ^ (4 * k) := by
      rw [haccH, hn4_eq, ha, hpk1, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
    dsimp only [runMulDivActive]
    refine ⟨hb', ?_, hf3'.trans hf3, hneg'.trans hneg, hrem'.trans hrem, hdz'.trans hdz,
            hd', hcl', ha'.trans ha, ?_, ?_⟩
    · rw [hc', hc, BitVec.toNat_ofNat]; congr 1; omega
    · rw [hhi', hsum_eq, Nat.div_div_eq_div_mul, ← hpow_step]
    · have hmod_pk1 : ((aAbs.toNat % 2 ^ (4 * (k + 1))) * bAbs.toNat) % 2 ^ (4 * (k + 1)) =
          ((aAbs.toNat % 2 ^ (4 * k)) * bAbs.toNat) % 2 ^ (4 * k) +
          ((((aAbs.toNat % 2 ^ (4 * (k + 1))) * bAbs.toNat) / 2 ^ (4 * k)) % 16) * 2 ^ (4 * k) := by
        have hstep := nat_mod_mul ((aAbs.toNat % 2 ^ (4 * (k + 1))) * bAbs.toNat) (2 ^ (4 * k)) 16
        rw [← hpow_step] at hstep
        rw [hstep]
        congr 1
        rw [hpk1, Nat.add_mul_mod_self_right]
      have hlo_div : (runMulDivActive st0 k).accLo.toNat / 16 =
          ((aAbs.toNat % 2 ^ (4 * k)) * bAbs.toNat % 2 ^ (4 * k)) * 2 ^ (32 - 4 * (k + 1)) +
          aAbs.toNat / 2 ^ (4 * (k + 1)) := by
        rw [haccL, hpow_rem]
        have hmul : (aAbs.toNat % 2 ^ (4 * k) * bAbs.toNat % 2 ^ (4 * k)) *
                    (16 * 2 ^ (32 - 4 * (k + 1))) =
                    16 * ((aAbs.toNat % 2 ^ (4 * k) * bAbs.toNat % 2 ^ (4 * k)) *
                    2 ^ (32 - 4 * (k + 1))) := by
          rw [Nat.mul_left_comm]
        rw [hmul, Nat.mul_add_div (by omega), Nat.div_div_eq_div_mul, ← hpow_step]
      have h28 : 2 ^ 28 = 2 ^ (4 * k) * 2 ^ (32 - 4 * (k + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hlo', hsum_eq, hlo_div, hmod_pk1, Nat.add_mul, h28, ← Nat.mul_assoc]
      omega

/-! ## 4. Part B: `8`-Cycle Radix-16 `CLMUL` / `CLMULH` Invariant & Proof -/

private theorem clmulAux_step4 (a b : BitVec 32) (m : Nat) :
    clmulAux a b (m + 4) =
    clmulAux a b m
      ^^^ (if a.getLsbD m       then b.setWidth 64 <<< m       else 0#64)
      ^^^ (if a.getLsbD (m + 1) then b.setWidth 64 <<< (m + 1) else 0#64)
      ^^^ (if a.getLsbD (m + 2) then b.setWidth 64 <<< (m + 2) else 0#64)
      ^^^ (if a.getLsbD (m + 3) then b.setWidth 64 <<< (m + 3) else 0#64) := by
  simp only [clmulAux]

private theorem clmul_active_step (st : AgateMulDivState)
    (hbusy : st.busy = 1#1) (hcnt : st.cnt.toNat ≠ 0)
    (hdiv : st.isDiv = 0#1) (hclm : st.isClmul = 1#1) :
    let inp : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let s' := (mulDivStep st inp).1
    let clmSum36 := st.accHi.setWidth 36
      ^^^ (if st.accLo.getLsbD 0 then st.aMag.setWidth 36 else 0#36)
      ^^^ (if st.accLo.getLsbD 1 then st.aMag.setWidth 36 <<< 1 else 0#36)
      ^^^ (if st.accLo.getLsbD 2 then st.aMag.setWidth 36 <<< 2 else 0#36)
      ^^^ (if st.accLo.getLsbD 3 then st.aMag.setWidth 36 <<< 3 else 0#36)
    s'.busy = 1#1 ∧
    s'.cnt = BitVec.ofNat 6 (st.cnt.toNat - 1) ∧
    s'.f3Lo = st.f3Lo ∧ s'.isDiv = 0#1 ∧ s'.isClmul = 1#1 ∧ s'.aMag = st.aMag ∧
    (∀ i < 32, s'.accHi.getLsbD i = clmSum36.getLsbD (i + 4)) ∧
    (∀ i < 32, s'.accLo.getLsbD i =
      if i < 28 then st.accLo.getLsbD (i + 4) else clmSum36.getLsbD (i - 28)) := by
  intro inp s' clmSum36
  have hcz : (st.cnt.toNat == 0) = false := beq_false_of_ne hcnt
  have hb0 : ((st.accLo.extractLsb' 0 4).extractLsb' 0 1 == 1#1) = st.accLo.getLsbD 0 := by
    rw [extract1_eq1_iff]; simp
  have hb1 : ((st.accLo.extractLsb' 0 4).extractLsb' 1 1 == 1#1) = st.accLo.getLsbD 1 := by
    rw [extract1_eq1_iff]; simp
  have hb2 : ((st.accLo.extractLsb' 0 4).extractLsb' 2 1 == 1#1) = st.accLo.getLsbD 2 := by
    rw [extract1_eq1_iff]; simp
  have hb3 : ((st.accLo.extractLsb' 0 4).extractLsb' 3 1 == 1#1) = st.accLo.getLsbD 3 := by
    rw [extract1_eq1_iff]; simp
  simp only [s', mulDivStep, inp, hbusy, hdiv, hclm, hcz, hb0, hb1, hb2, hb3,
    bv1_0_eq_1, bv1_1_eq_1, bv1_ofBool_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.false_and, Bool.or_self, true_and]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [clmSum36, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.add_comm 4 i]
  · intro i hi
    simp only [clmSum36, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hlt : i < 28
    · simp [hlt, show 4 + i = i + 4 by omega]
    · simp [hlt, show i - 28 < 4 by omega]

private theorem clmulAux_getLsbD_lt (a b : BitVec 32) (m i : Nat) (hi : i < m) :
    (clmulAux a b (m + 1)).getLsbD i = (clmulAux a b m).getLsbD i := by
  simp only [clmulAux, BitVec.getLsbD_xor]
  cases a.getLsbD m
  · simp
  · simp [BitVec.getLsbD_shiftLeft, hi]

private theorem clmulAux_getLsbD_ge (a b : BitVec 32) (m i : Nat) (hi : m + 32 ≤ i) :
    (clmulAux a b m).getLsbD i = false := by
  induction m with
  | zero => simp [clmulAux]
  | succ m ih =>
    simp only [clmulAux, BitVec.getLsbD_xor]
    rw [ih (by omega)]
    cases a.getLsbD m
    · simp
    · by_cases h1 : i < 64
      · simp [h1, show ¬(i < m) by omega, BitVec.getLsbD_of_ge b (i - m) (by omega)]
      · simp [h1]

/-- Radix-16 `CLMUL*` loop invariant over `k ≤ 8` active cycles (`c_k = clmulAux opA opB (4k)`). -/
theorem clmul_loop_inv (st0 : AgateMulDivState) (opA opB : BitVec 32)
    (hbusy : st0.busy = 1#1) (hcnt : st0.cnt = 8#6)
    (hdiv : st0.isDiv = 0#1) (hclm : st0.isClmul = 1#1)
    (ham : st0.aMag = opB) (hhi : st0.accHi = 0#32) (hlo : st0.accLo = opA) :
    ∀ k ≤ 8,
      let sk := runMulDivActive st0 k
      let ck := clmulAux opA opB (4 * k)
      sk.busy = 1#1 ∧
      sk.cnt = BitVec.ofNat 6 (8 - k) ∧
      sk.f3Lo = st0.f3Lo ∧ sk.isDiv = 0#1 ∧ sk.isClmul = 1#1 ∧ sk.aMag = opB ∧
      (∀ i < 32, sk.accHi.getLsbD i = ck.getLsbD (i + 4 * k)) ∧
      (∀ i < 32, sk.accLo.getLsbD i =
        if i < 32 - 4 * k then opA.getLsbD (i + 4 * k) else ck.getLsbD (i - (32 - 4 * k))) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨hbusy, hcnt, rfl, hdiv, hclm, ham, ?_, ?_⟩
    · intro i _; simp [runMulDivActive, hhi, clmulAux]
    · intro i hi; simp [runMulDivActive, hlo, hi]
  | succ k ih =>
    obtain ⟨hb, hc, hf3, hd, hcl, ha, haccH, haccL⟩ := ih (by omega)
    have hcntNe : (runMulDivActive st0 k).cnt.toNat ≠ 0 := by
      rw [hc, BitVec.toNat_ofNat]; omega
    obtain ⟨hb', hc', hf3', hd', hcl', ha', hhi', hlo'⟩ :=
      clmul_active_step (runMulDivActive st0 k) hb hcntNe hd hcl
    have hbit : ∀ j < 4, (runMulDivActive st0 k).accLo.getLsbD j = opA.getLsbD (4 * k + j) := by
      intro j hj
      rw [haccL j (by omega)]
      simp [show j < 32 - 4 * k by omega, Nat.add_comm]
    have hsum_bit : ∀ t < 36,
        ((runMulDivActive st0 k).accHi.setWidth 36
          ^^^ (if (runMulDivActive st0 k).accLo.getLsbD 0
            then (runMulDivActive st0 k).aMag.setWidth 36 else 0#36)
          ^^^ (if (runMulDivActive st0 k).accLo.getLsbD 1
            then (runMulDivActive st0 k).aMag.setWidth 36 <<< 1 else 0#36)
          ^^^ (if (runMulDivActive st0 k).accLo.getLsbD 2
            then (runMulDivActive st0 k).aMag.setWidth 36 <<< 2 else 0#36)
          ^^^ (if (runMulDivActive st0 k).accLo.getLsbD 3
            then (runMulDivActive st0 k).aMag.setWidth 36 <<< 3 else 0#36)).getLsbD t =
        (clmulAux opA opB (4 * (k + 1))).getLsbD (4 * k + t) := by
      intro t ht
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, clmulAux_step4]
      rw [hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega), ha]
      simp only [BitVec.getLsbD_xor]
      have hhiT : ((runMulDivActive st0 k).accHi.setWidth 36).getLsbD t =
          (clmulAux opA opB (4 * k)).getLsbD (4 * k + t) := by
        simp only [BitVec.getLsbD_setWidth, ht, decide_true, Bool.true_and]
        by_cases ht32 : t < 32
        · rw [haccH t ht32, Nat.add_comm]
        · have hf1 : (runMulDivActive st0 k).accHi.getLsbD t = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          have hf2 : (clmulAux opA opB (4 * k)).getLsbD (4 * k + t) = false :=
            clmulAux_getLsbD_ge opA opB (4 * k) (4 * k + t) (by omega)
          rw [hf1, hf2]
      have hsh : ∀ j < 4, ∀ (c : Bool),
          (if c then opB.setWidth 36 <<< j else 0#36).getLsbD t =
          (if c then opB.setWidth 64 <<< (4 * k + j) else 0#64).getLsbD (4 * k + t) := by
        intro j hj c
        cases c
        · simp
        · by_cases hlt : t < j
          · simp [hlt, show 4 * k + t < 4 * k + j by omega]
          · have hsub : 4 * k + t - (4 * k + j) = t - j := by omega
            simp [ht, show 4 * k + t < 64 by omega, hlt, show ¬(4 * k + t < 4 * k + j) by omega,
              hsub]
      have h0 : (if opA.getLsbD (4 * k + 0) = true then opB.setWidth 36 else 0#36).getLsbD t =
          (if opA.getLsbD (4 * k) = true then opB.setWidth 64 <<< (4 * k)
            else 0#64).getLsbD (4 * k + t) := by
        simpa [Nat.add_zero] using hsh 0 (by omega) (opA.getLsbD (4 * k))
      rw [hhiT, h0, hsh 1 (by omega), hsh 2 (by omega), hsh 3 (by omega)]
    dsimp only [runMulDivActive]
    refine ⟨hb', ?_, hf3'.trans hf3, hd', hcl', ha'.trans ha, ?_, ?_⟩
    · rw [hc', hc, BitVec.toNat_ofNat]; congr 1; omega
    · intro i hi
      rw [hhi' i hi, hsum_bit (i + 4) (by omega)]
      congr 1; omega
    · intro i hi
      rw [hlo' i hi]
      by_cases hlt : i < 28
      · simp only [hlt, ↓reduceIte]
        rw [haccL (i + 4) (by omega)]
        by_cases hlt2 : i < 32 - 4 * (k + 1)
        · simp [hlt2, show i + 4 < 32 - 4 * k by omega, show i + 4 + 4 * k = i + 4 * (k + 1) by
          omega]
        · simp only [hlt2, show ¬(i + 4 < 32 - 4 * k) by omega, ↓reduceIte]
          let idx := i - (32 - 4 * (k + 1))
          have idx_lt : idx < 4 * k := by omega
          have heq_idx : i + 4 - (32 - 4 * k) = idx := by omega
          change (clmulAux opA opB (4 * k)).getLsbD (i + 4 - (32 - 4 * k)) =
                 (clmulAux opA opB (4 * (k + 1))).getLsbD idx
          rw [heq_idx, show 4 * (k + 1) = 4 * k + 4 by omega,
              clmulAux_getLsbD_lt opA opB (4 * k + 3) idx (by omega),
              clmulAux_getLsbD_lt opA opB (4 * k + 2) idx (by omega),
              clmulAux_getLsbD_lt opA opB (4 * k + 1) idx (by omega),
              clmulAux_getLsbD_lt opA opB (4 * k) idx idx_lt]
      · simp only [hlt, show ¬(i < 32 - 4 * (k + 1)) by omega, ↓reduceIte]
        rw [hsum_bit (i - 28) (by omega)]
        congr 1; omega

/-! ## 5. Part C: `32`-Cycle 1-Bit Restoring `DIV` / `DIVU` / `REM` / `REMU` Invariant & Proof -/

private theorem div_active_step (st : AgateMulDivState)
    (hbusy : st.busy = 1#1) (hcnt : st.cnt.toNat ≠ 0)
    (hdiv : st.isDiv = 1#1) (hclm : st.isClmul = 0#1) (hdz : st.divByZero = 0#1)
    (hacc_lt : st.accHi.toNat < st.aMag.toNat) :
    let inp : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let s' := (mulDivStep st inp).1
    let bit := st.accLo.toNat / 2 ^ 31
    let trial := 2 * st.accHi.toNat + bit
    let ge := decide (st.aMag.toNat ≤ trial)
    s'.busy = 1#1 ∧
    s'.cnt = BitVec.ofNat 6 (st.cnt.toNat - 1) ∧
    s'.f3Lo = st.f3Lo ∧ s'.negOut = st.negOut ∧ s'.remNeg = st.remNeg ∧
    s'.divByZero = 0#1 ∧ s'.isDiv = 1#1 ∧ s'.isClmul = 0#1 ∧ s'.aMag = st.aMag ∧
    s'.accHi.toNat = (if ge then trial - st.aMag.toNat else trial) ∧
    s'.accLo.toNat = (st.accLo.toNat % 2 ^ 31) * 2 + (if ge then 1 else 0) := by
  intro inp s' bit trial ge
  have hm_lt := st.aMag.isLt
  have hlo_lt := st.accLo.isLt
  have hbit_eq : (st.accLo.extractLsb' 31 1).toNat = bit := by
    rw [extract1_toNat_div]; exact Nat.mod_eq_of_lt (by omega)
  have htrial_lt : trial < 2 ^ 33 := by omega
  have hge_eq : (!((BitVec.ofInt 33 ((trial : Int) - (st.aMag.toNat : Int))).extractLsb' 32 1 ==
    1#1)) = ge := by
    rw [msb_eq_decide]
    by_cases hle : st.aMag.toNat ≤ trial
    · have hsub_toNat : (BitVec.ofInt 33 ((trial : Int) - (st.aMag.toNat : Int))).toNat =
      trial - st.aMag.toNat := by
        rw [BitVec.toNat_ofInt]
        have hpos : (trial : Int) - (st.aMag.toNat : Int) = ((trial - st.aMag.toNat : Nat) : Int) :=
          by omega
        rw [hpos, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
      simp [ge, hle, hsub_toNat, show ¬(2 ^ 32 ≤ trial - st.aMag.toNat) by omega]
    · have hsub_toNat : (BitVec.ofInt 33 ((trial : Int) - (st.aMag.toNat : Int))).toNat =
          2 ^ 33 - (st.aMag.toNat - trial) := by
        rw [BitVec.toNat_ofInt]
        have hneg : ((trial : Int) - (st.aMag.toNat : Int)) % ((2 ^ 33 : Nat) : Int) =
            ((2 ^ 33 - (st.aMag.toNat - trial) : Nat) : Int) := by
          have : (trial : Int) - (st.aMag.toNat : Int) =
              ((2 ^ 33 - (st.aMag.toNat - trial) : Nat) : Int) + (-1) * ((2 ^ 33 : Nat) : Int) := by
                omega
          rw [this, Int.add_mul_emod_self_right, ← Int.natCast_emod]
          congr 1; exact Nat.mod_eq_of_lt (by omega)
        rw [hneg, Int.toNat_natCast]
      simp [ge, hle, hsub_toNat, show 2 ^ 32 ≤ 2 ^ 33 - (st.aMag.toNat - trial) by omega]
  have hcz : (st.cnt.toNat == 0) = false := beq_false_of_ne hcnt
  simp only [s', mulDivStep, inp, hbusy, hdiv, hclm, hdz, hcz, hbit_eq,
    bv1_0_eq_1, bv1_1_eq_1, bv1_ofBool_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and, Bool.or_self, true_and]
  rw [hge_eq]
  refine ⟨?_, ?_⟩
  · by_cases hle : st.aMag.toNat ≤ trial
    · simp only [ge, hle, decide_true, ↓reduceIte, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      rw [BitVec.toNat_ofInt]
      have hpos : (trial : Int) - (st.aMag.toNat : Int) = ((trial - st.aMag.toNat : Nat) : Int) :=
        by omega
      rw [hpos, ← Int.natCast_emod, Int.toNat_natCast,
          Nat.mod_eq_of_lt (show trial - st.aMag.toNat < 2 ^ 33 by omega),
          Nat.mod_eq_of_lt (show trial - st.aMag.toNat < 2 ^ 32 by omega)]
    · simp only [ge, hle, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
  · simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
      Nat.shiftLeft_eq, Nat.shiftRight_zero, BitVec.toNat_ofBool]
    cases ge <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte]
    · exact nat_mul_pow2_or_eq_add (k := 1) (by decide)
    · exact nat_mul_pow2_or_eq_add (k := 1) (by decide)

/-- Restoring-division loop invariant over `k ≤ 32` active cycles (`b > 0`). -/
theorem div_loop_inv (st0 : AgateMulDivState) (aAbs bAbs : BitVec 32) (hbpos : 0 < bAbs.toNat)
    (hbusy : st0.busy = 1#1) (hcnt : st0.cnt = 32#6)
    (hdiv : st0.isDiv = 1#1) (hclm : st0.isClmul = 0#1) (hdz : st0.divByZero = 0#1)
    (ham : st0.aMag = bAbs) (hhi : st0.accHi = 0#32) (hlo : st0.accLo = aAbs) :
    ∀ k ≤ 32,
      let sk := runMulDivActive st0 k
      let pref := aAbs.toNat / 2 ^ (32 - k)
      sk.busy = 1#1 ∧
      sk.cnt = BitVec.ofNat 6 (32 - k) ∧
      sk.f3Lo = st0.f3Lo ∧ sk.negOut = st0.negOut ∧ sk.remNeg = st0.remNeg ∧
      sk.divByZero = 0#1 ∧ sk.isDiv = 1#1 ∧ sk.isClmul = 0#1 ∧ sk.aMag = bAbs ∧
      sk.accHi.toNat = pref % bAbs.toNat ∧
      sk.accLo.toNat = (aAbs.toNat % 2 ^ (32 - k)) * 2 ^ k + pref / bAbs.toNat := by
  intro k hk
  induction k with
  | zero =>
    have ha_lt := aAbs.isLt
    simp [runMulDivActive, hbusy, hcnt, hdiv, hclm, hdz, ham, hhi, hlo,
      Nat.div_eq_of_lt ha_lt, Nat.mod_eq_of_lt ha_lt]
  | succ k ih =>
    obtain ⟨hb, hc, hf3, hneg, hrem, hdzk, hd, hcl, ha, haccH, haccL⟩ := ih (by omega)
    have hcntNe : (runMulDivActive st0 k).cnt.toNat ≠ 0 := by
      rw [hc, BitVec.toNat_ofNat]; omega
    have hacc_lt : (runMulDivActive st0 k).accHi.toNat < (runMulDivActive st0 k).aMag.toNat := by
      rw [haccH, ha]; exact Nat.mod_lt _ hbpos
    obtain ⟨hb', hc', hf3', hneg', hrem', hdz', hd', hcl', ha', hhi', hlo'⟩ :=
      div_active_step (runMulDivActive st0 k) hb hcntNe hd hcl hdzk hacc_lt
    have ha_lt := aAbs.isLt
    have hq_lt : (aAbs.toNat / 2 ^ (32 - k)) / bAbs.toNat < 2 ^ k := by
      have h1 : aAbs.toNat / 2 ^ (32 - k) < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add]
        simpa [show k + (32 - k) = 32 by omega] using ha_lt
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1
    have hpow_split : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
      rw [show 32 - k = 1 + (32 - (k + 1)) by omega, Nat.pow_add]
    have hpow31 : 2 ^ 31 = 2 ^ (32 - (k + 1)) * 2 ^ k := by
      rw [← Nat.pow_add]; congr 1; omega
    have hrem_lt : aAbs.toNat % 2 ^ (32 - (k + 1)) * 2 ^ k +
        aAbs.toNat / 2 ^ (32 - k) / bAbs.toNat < 2 ^ (32 - (k + 1)) * 2 ^ k := by
      have hlt1 : aAbs.toNat % 2 ^ (32 - (k + 1)) < 2 ^ (32 - (k + 1)) :=
        Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hle1 : (aAbs.toNat % 2 ^ (32 - (k + 1)) + 1) * 2 ^ k ≤ 2 ^ (32 - (k + 1)) * 2 ^ k :=
        Nat.mul_le_mul_right _ hlt1
      rw [Nat.add_mul, Nat.one_mul] at hle1
      omega
    have hmod_split : aAbs.toNat % 2 ^ (32 - k) =
        aAbs.toNat % 2 ^ (32 - (k + 1)) +
        ((aAbs.toNat / 2 ^ (32 - (k + 1))) % 2) * 2 ^ (32 - (k + 1)) := by
      rw [hpow_split, Nat.mul_comm 2, nat_mod_mul]
    have hbit_eq : (runMulDivActive st0 k).accLo.toNat / 2 ^ 31 =
        (aAbs.toNat / 2 ^ (32 - (k + 1))) % 2 := by
      rw [haccL, hpow31, hmod_split, Nat.add_mul, Nat.mul_assoc]
      have hcomm : aAbs.toNat % 2 ^ (32 - (k + 1)) * 2 ^ k +
          aAbs.toNat / 2 ^ (32 - (k + 1)) % 2 * (2 ^ (32 - (k + 1)) * 2 ^ k) +
          aAbs.toNat / 2 ^ (32 - k) / bAbs.toNat =
          (2 ^ (32 - (k + 1)) * 2 ^ k) * (aAbs.toNat / 2 ^ (32 - (k + 1)) % 2) +
          (aAbs.toNat % 2 ^ (32 - (k + 1)) * 2 ^ k + aAbs.toNat / 2 ^ (32 - k) / bAbs.toNat) := by
        rw [Nat.mul_comm (aAbs.toNat / 2 ^ (32 - (k + 1)) % 2)]; omega
      rw [hcomm, Nat.mul_add_div (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))),
          Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hlo_mod : (runMulDivActive st0 k).accLo.toNat % 2 ^ 31 =
        (aAbs.toNat % 2 ^ (32 - (k + 1))) * 2 ^ k + (aAbs.toNat / 2 ^ (32 - k)) / bAbs.toNat := by
      rw [haccL, hpow31, hmod_split, Nat.add_mul, Nat.mul_assoc]
      have hcomm : aAbs.toNat % 2 ^ (32 - (k + 1)) * 2 ^ k +
          aAbs.toNat / 2 ^ (32 - (k + 1)) % 2 * (2 ^ (32 - (k + 1)) * 2 ^ k) +
          aAbs.toNat / 2 ^ (32 - k) / bAbs.toNat =
          (2 ^ (32 - (k + 1)) * 2 ^ k) * (aAbs.toNat / 2 ^ (32 - (k + 1)) % 2) +
          (aAbs.toNat % 2 ^ (32 - (k + 1)) * 2 ^ k + aAbs.toNat / 2 ^ (32 - k) / bAbs.toNat) := by
        rw [Nat.mul_comm (aAbs.toNat / 2 ^ (32 - (k + 1)) % 2)]; omega
      rw [hcomm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hpref_eq : aAbs.toNat / 2 ^ (32 - (k + 1)) =
        2 * (aAbs.toNat / 2 ^ (32 - k)) + (aAbs.toNat / 2 ^ (32 - (k + 1))) % 2 := by
      have hdiv2 : (aAbs.toNat / 2 ^ (32 - (k + 1))) / 2 = aAbs.toNat / 2 ^ (32 - k) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm _ 2, ← hpow_split]
      omega
    let qk := (aAbs.toNat / 2 ^ (32 - k)) / bAbs.toNat
    let rk := (aAbs.toNat / 2 ^ (32 - k)) % bAbs.toNat
    let bt := (aAbs.toNat / 2 ^ (32 - (k + 1))) % 2
    have hdivmod : aAbs.toNat / 2 ^ (32 - k) = bAbs.toNat * qk + rk := (Nat.div_add_mod _ _).symm
    have htrial_eq : 2 * (runMulDivActive st0 k).accHi.toNat +
        (runMulDivActive st0 k).accLo.toNat / 2 ^ 31 = 2 * rk + bt := by
      rw [haccH, hbit_eq]
    have htrial_lt2b : 2 * rk + bt < 2 * bAbs.toNat := by
      have hr : rk < bAbs.toNat := Nat.mod_lt _ hbpos
      have hbt : bt < 2 := Nat.mod_lt _ (by omega)
      omega
    have hpref_decomp : aAbs.toNat / 2 ^ (32 - (k + 1)) = bAbs.toNat * (2 * qk) + (2 * rk + bt) :=
      by
      have hmul2 : 2 * (bAbs.toNat * qk) = bAbs.toNat * (2 * qk) :=
        Nat.mul_left_comm 2 bAbs.toNat qk
      have h1 : aAbs.toNat / 2 ^ (32 - (k + 1)) = 2 * (bAbs.toNat * qk + rk) + bt := by
        rw [hpref_eq, hdivmod]
      rw [h1, Nat.mul_add, hmul2]; omega
    dsimp only [runMulDivActive]
    refine ⟨hb', ?_, hf3'.trans hf3, hneg'.trans hneg, hrem'.trans hrem, hdz', hd', hcl',
            ha'.trans ha, ?_, ?_⟩
    · rw [hc', hc, BitVec.toNat_ofNat]; congr 1; omega
    · rw [hhi', ha, htrial_eq, hpref_decomp, Nat.mul_add_mod]
      by_cases hle : bAbs.toNat ≤ 2 * rk + bt
      · simp only [hle, decide_true, ↓reduceIte]
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
    · rw [hlo', ha, htrial_eq, hlo_mod, hpref_decomp, Nat.mul_add_div hbpos]
      have hpow_k1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hpow_k1]
      by_cases hle : bAbs.toNat ≤ 2 * rk + bt
      · simp only [hle, decide_true, ↓reduceIte]
        have hq1 : (2 * rk + bt) / bAbs.toNat = 1 := by
          rw [Nat.div_eq_sub_div hbpos hle, Nat.div_eq_of_lt (by omega)]
        rw [hq1, Nat.add_mul, ← Nat.mul_assoc]; omega
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hq0 : (2 * rk + bt) / bAbs.toNat = 0 := Nat.div_eq_of_lt (by omega)
        rw [hq0, Nat.add_mul, ← Nat.mul_assoc]; omega

/-- `divByZero = 1` invariance over `k ≤ 32` active cycles (keeps `accHi = opA`). -/
theorem divZero_loop_inv (st0 : AgateMulDivState) (opA : BitVec 32)
    (hbusy : st0.busy = 1#1) (hcnt : st0.cnt = 32#6)
    (hdiv : st0.isDiv = 1#1) (hclm : st0.isClmul = 0#1) (hdz : st0.divByZero = 1#1)
    (hhi : st0.accHi = opA) :
    ∀ k ≤ 32,
      let sk := runMulDivActive st0 k
      sk.busy = 1#1 ∧
      sk.cnt = BitVec.ofNat 6 (32 - k) ∧
      sk.f3Lo = st0.f3Lo ∧ sk.divByZero = 1#1 ∧ sk.isDiv = 1#1 ∧ sk.isClmul = 0#1 ∧
      sk.accHi = opA := by
  intro k hk
  induction k with
  | zero => simp [runMulDivActive, hbusy, hcnt, hdiv, hclm, hdz, hhi]
  | succ k ih =>
    obtain ⟨hb, hc, hf3, hdzk, hd, hcl, hh⟩ := ih (by omega)
    have hcz : ((runMulDivActive st0 k).cnt.toNat == 0) = false := by
      rw [hc, BitVec.toNat_ofNat]; exact beq_false_of_ne (by omega)
    simp only [runMulDivActive, mulDivStep, hb, hd, hcl, hdzk, hcz,
      bv1_1_eq_1, bv1_ofBool_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, Bool.or_true, true_and]
    refine ⟨?_, hf3, hh⟩
    rw [hc, BitVec.toNat_ofNat]; congr 1; omega

/-! ## 6. Sign Restoration & Done-Cycle Exactness (`MUL*`, `CLMUL*`, `DIV*`, `REM*`) -/

private theorem neg64_ofInt_toNat (prod : Nat) (hlt : prod < 2 ^ 64) :
    (BitVec.ofInt 64 (-(prod : Int))).toNat = if prod = 0 then 0 else 2 ^ 64 - prod := by
  rw [BitVec.toNat_ofInt]
  by_cases hp : prod = 0
  · simp [hp]
  · have hmod : (-(prod : Int)) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - prod : Nat) : Int) := by
      have h1 : -(prod : Int) = ((2 ^ 64 - prod : Nat) : Int) + (-1) * ((2 ^ 64 : Nat) : Int) := by
        omega
      rw [h1, Int.add_mul_emod_self_right, ← Int.natCast_emod]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    simp only [hp, ↓reduceIte, hmod, Int.toNat_natCast]

private theorem neg_lo_arith (M hi lo : Nat) (hhi : hi < M) (hlo : lo < M) :
    let prod := hi * M + lo
    (M - 1 - lo + 1) % M = (if prod = 0 then 0 else M * M - prod) % M := by
  intro prod
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  have hge1 : hi * M + M ≤ M * M := by
    have h1 : (hi + 1) * M ≤ M * M := Nat.mul_le_mul_right M hhi
    rwa [Nat.add_mul, Nat.one_mul] at h1
  by_cases hp : prod = 0
  · have hlz : lo = 0 := by omega
    simp only [hp, ↓reduceIte, hlz, Nat.sub_zero, Nat.sub_add_cancel hMpos, Nat.mod_self,
      Nat.zero_mod]
  · simp only [hp, ↓reduceIte]
    by_cases hlz : lo = 0
    · have heq : M * M - prod = (M - hi) * M := by
        rw [Nat.sub_mul]; simp only [prod, hlz, Nat.add_zero]
      rw [heq, Nat.mul_mod_left, hlz, Nat.sub_zero, Nat.sub_add_cancel hMpos, Nat.mod_self]
    · have hsub_hi : (M - hi) * M = M * M - hi * M := Nat.sub_mul M hi M
      have hsub_step : (M - 1 - hi) * M + M = (M - hi) * M := by
        have : M - hi = (M - 1 - hi) + 1 := by omega
        conv => rhs; rw [this, Nat.add_mul, Nat.one_mul]
      have heq : M * M - prod = (M - 1 - hi) * M + (M - lo) := by omega
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega),
          show M - 1 - lo + 1 = M - lo by omega, Nat.mod_eq_of_lt (by omega)]

private theorem neg_hi_arith (M hi lo : Nat) (hhi : hi < M) (hlo : lo < M) :
    let prod := hi * M + lo
    (M - 1 - hi + (if lo = 0 then 1 else 0)) % M = ((if prod = 0 then 0
      else M * M - prod) / M) % M := by
  intro prod
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  have hge1 : hi * M + M ≤ M * M := by
    have h1 : (hi + 1) * M ≤ M * M := Nat.mul_le_mul_right M hhi
    rwa [Nat.add_mul, Nat.one_mul] at h1
  have hsub_hi : (M - hi) * M = M * M - hi * M := Nat.sub_mul M hi M
  by_cases hlz : lo = 0
  · simp only [hlz, ↓reduceIte]
    by_cases hhz : hi = 0
    · have hp0 : prod = 0 := by simp [prod, hhz, hlz]
      simp only [hp0, ↓reduceIte, hhz, Nat.sub_zero, Nat.sub_add_cancel hMpos, Nat.mod_self,
        Nat.zero_div, Nat.zero_mod]
    · have hpne : prod ≠ 0 := by
        intro h
        have h0 : hi * M = 0 := Nat.eq_zero_of_add_eq_zero_right h
        rcases Nat.mul_eq_zero.mp h0 with h1 | h2
        · exact hhz h1
        · exact Nat.ne_of_gt hMpos h2
      simp only [hpne, ↓reduceIte]
      have heq : M * M - prod = (M - hi) * M := by
        rw [Nat.sub_mul]; simp only [prod, hlz, Nat.add_zero]
      rw [heq, Nat.mul_div_cancel _ hMpos, show M - 1 - hi + 1 = M - hi by omega]
  · have hpne : prod ≠ 0 := by omega
    simp only [hlz, ↓reduceIte, hpne, Nat.add_zero]
    have hsub_step : (M - 1 - hi) * M + M = (M - hi) * M := by
      have : M - hi = (M - 1 - hi) + 1 := by omega
      conv => rhs; rw [this, Nat.add_mul, Nat.one_mul]
    have heq : M * M - prod = M * (M - 1 - hi) + (M - lo) := by
      rw [Nat.mul_comm M (M - 1 - hi)]; omega
    rw [heq, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem neg64_hi_lo (hi lo : BitVec 32) :
    let prod : Nat := hi.toNat * 2 ^ 32 + lo.toNat
    BitVec.ofNat 32 ((~~~lo).toNat + 1) = (BitVec.ofInt 64 (-(prod : Int))).extractLsb' 0 32 ∧
    BitVec.ofNat 32 ((~~~hi).toNat + (if lo == 0#32 then 1 else 0)) =
      (BitVec.ofInt 64 (-(prod : Int))).extractLsb' 32 32 := by
  intro prod
  have hlo := lo.isLt; have hhi := hi.isLt
  have hnotLo : (~~~lo).toNat = 2 ^ 32 - 1 - lo.toNat := BitVec.toNat_not
  have hnotHi : (~~~hi).toNat = 2 ^ 32 - 1 - hi.toNat := BitVec.toNat_not
  have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
  have hprod_lt : prod < 2 ^ 64 := by
    have h1 : (hi.toNat + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hhi
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [h64]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo (hi.toNat * 2 ^ 32)) h1
  have hneg64 := neg64_ofInt_toNat prod hprod_lt
  rw [h64] at hneg64
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hneg64, hnotLo]
    exact neg_lo_arith (2 ^ 32) hi.toNat lo.toNat hhi hlo
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hneg64, hnotHi]
    have hcond : (if (lo == 0#32) = true then 1 else 0) = (if lo.toNat = 0 then 1 else 0) := by
      by_cases hlz : lo = 0#32
      · simp [hlz]
      · have hne : lo.toNat ≠ 0 := fun h => hlz (BitVec.eq_of_toNat_eq h)
        simp [beq_false_of_ne hlz, hne]
    rw [hcond]
    exact neg_hi_arith (2 ^ 32) hi.toNat lo.toNat hhi hlo

private theorem bv32_neg_toNat (x : BitVec 32) :
    BitVec.ofNat 32 ((~~~x).toNat + 1) = BitVec.ofInt 32 (-(x.toNat : Int)) := by
  have hx := x.isLt
  have hnot : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := BitVec.toNat_not
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hnot]
  by_cases hxz : x.toNat = 0
  · simp [hxz]
  · have h32 : (-(x.toNat : Int)) % ((2 ^ 32 : Nat) : Int) = ((2 ^ 32 - x.toNat : Nat) : Int) := by
      have h1 : -(x.toNat : Int) = ((2 ^ 32 - x.toNat : Nat) : Int) +
        (-1) * ((2 ^ 32 : Nat) : Int) := by omega
      rw [h1, Int.add_mul_emod_self_right, ← Int.natCast_emod]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h32, Int.toNat_natCast, show 2 ^ 32 - 1 - x.toNat + 1 = 2 ^ 32 - x.toNat by omega]
    exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_mul_int_eq_nat (opA opB : BitVec 32) :
    BitVec.ofInt 32 (opA.toInt * opB.toInt) = BitVec.ofNat 32 (opA.toNat * opB.toNat) := by
  have haI : opA.toInt % ((2 ^ 32 : Nat) : Int) = (opA.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; have := opA.isLt
    split
    · rw [← Int.natCast_emod]; congr 1; exact Nat.mod_eq_of_lt this
    · rw [show (opA.toNat : Int) - ((2 ^ 32 : Nat) : Int) =
            (opA.toNat : Int) + (-1) * ((2 ^ 32 : Nat) : Int) by omega,
          Int.add_mul_emod_self_right, ← Int.natCast_emod]; congr 1; exact Nat.mod_eq_of_lt this
  have hbI : opB.toInt % ((2 ^ 32 : Nat) : Int) = (opB.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; have := opB.isLt
    split
    · rw [← Int.natCast_emod]; congr 1; exact Nat.mod_eq_of_lt this
    · rw [show (opB.toNat : Int) - ((2 ^ 32 : Nat) : Int) =
            (opB.toNat : Int) + (-1) * ((2 ^ 32 : Nat) : Int) by omega,
          Int.add_mul_emod_self_right, ← Int.natCast_emod]; congr 1; exact Nat.mod_eq_of_lt this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.mul_emod, haI, hbI,
      ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]

set_option maxHeartbeats 400000 in
/-- Exact done-cycle theorem for `MUL`/`MULH`/`MULHSU`/`MULHU` (all `2^64` inputs). -/
theorem mulDiv_mul_refines_spec (st0 : AgateMulDivState) (hIdle : st0.busy = 0#1)
    (f3 : BitVec 3) (hMul : f3.getLsbD 2 = false) (opA opB : BitVec 32) :
    let startIn : AgateMulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := 0#1, f3 := f3, opA := opA, opB := opB }
    let idleIn : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let stStart := (mulDivStep st0 startIn).1
    let stSpec0 := (stepMulDivSpec {} true true false f3 opA opB).1
    (∀ k ≤ 8,
      (runMulDivActive stStart k).busy = BitVec.ofBool (runSpecActive stSpec0 k).busy ∧
      (runMulDivActive stStart k).cnt  = (runSpecActive stSpec0 k).cnt) ∧
    let (stDone, outDone) := mulDivStep (runMulDivActive stStart 8) idleIn
    let (spDone, spOut)   := stepMulDivSpec (runSpecActive stSpec0 8) true false false 0#3 0#32 0#32
    stDone.busy = BitVec.ofBool spDone.busy ∧
    outDone.extractLsb' 0 32 = spOut := by
  intro startIn idleIn stStart stSpec0
  have hf3b2 : (f3.extractLsb' 2 1 == 1#1) = false := by rw [extract1_eq1_iff, hMul]
  have hf3lo : f3.toNat = (f3.extractLsb' 0 2).toNat := by
    have hlt := f3.isLt
    have h1 := extract1_toNat_eq_ite f3 2
    simp only [hf3b2, Bool.false_eq_true, ↓reduceIte, show 2 ^ 2 = 4 by decide] at h1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show 2 ^ 2 = 4 by decide]
    omega
  let sgnA := (f3.extractLsb' 0 2 == 1#2) || (f3.extractLsb' 0 2 == 2#2)
  let sgnB := (f3.extractLsb' 0 2 == 1#2)
  let aNeg := sgnA && (opA.extractLsb' 31 1 == 1#1)
  let bNeg := sgnB && (opB.extractLsb' 31 1 == 1#1)
  let aAbs := if aNeg then BitVec.ofInt 32 (-opA.toInt) else opA
  let bAbs := if bNeg then BitVec.ofInt 32 (-opB.toInt) else opB
  have hStart : stStart =
      { busy := 1#1, cnt := 8#6, f3Lo := f3.extractLsb' 0 2
      , negOut := BitVec.ofBool (aNeg ^^ bNeg), remNeg := BitVec.ofBool aNeg
      , divByZero := 0#1, isDiv := 0#1, isClmul := 0#1
      , aMag := bAbs, accHi := 0#32, accLo := aAbs } := by
    simp [stStart, mulDivStep, startIn, hIdle, hf3b2, bv1_0_eq_1, sgnA, sgnB, aNeg, bNeg, aAbs,
      bAbs]
  have hSpec0 : stSpec0 = { busy := true, cnt := 8#6, res := rvMulDivSpec false f3 opA opB } := by
    simp only [stSpec0, stepMulDivSpec, rvMulDivLatency, hMul, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hSpecLoop : ∀ k ≤ 8,
      runSpecActive stSpec0 k =
        { busy := true, cnt := BitVec.ofNat 6 (8 - k), res := rvMulDivSpec false f3 opA opB } := by
    intro k hk; induction k with
    | zero => simp [runSpecActive, hSpec0]
    | succ k ih =>
      rw [runSpecActive, ih (by omega)]
      have hne : BitVec.ofNat 6 (8 - k) ≠ 0#6 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp [stepMulDivSpec, hne, show BitVec.ofNat 6 (8 - k) - 1#6 = BitVec.ofNat 6 (8 - (k + 1)) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega]
  have hRtlLoop := mul_loop_inv stStart aAbs bAbs
    (by simp [hStart]) (by simp [hStart]) (by simp [hStart]) (by simp [hStart])
    (by simp [hStart]) (by simp [hStart]) (by simp [hStart])
  constructor
  · intro k hk
    obtain ⟨hb, hc, _⟩ := hRtlLoop k hk
    rw [hSpecLoop k hk]; exact ⟨hb, hc⟩
  · obtain ⟨hb8, hc8, hf38, hneg8, _, _, hd8, hcl8, _, hhi8, hlo8⟩ := hRtlLoop 8 (by omega)
    rw [hSpecLoop 8 (by omega)]
    have hha : aAbs.toNat % 2 ^ 32 = aAbs.toNat := Nat.mod_eq_of_lt aAbs.isLt
    have hha0 : aAbs.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt aAbs.isLt
    simp only [show 4 * 8 = 32 by decide, show 32 - 32 = 0 by decide, Nat.pow_zero,
      Nat.mul_one, hha, hha0, Nat.add_zero] at hhi8 hlo8
    have hprod_eq : (runMulDivActive stStart 8).accHi.toNat * 2 ^ 32 +
        (runMulDivActive stStart 8).accLo.toNat = aAbs.toNat * bAbs.toNat := by
      rw [hhi8, hlo8]; exact Nat.div_add_mod' (aAbs.toNat * bAbs.toNat) (2 ^ 32)
    have hDoneStep :
        (mulDivStep (runMulDivActive stStart 8) idleIn).1.busy = 0#1 ∧
        let wantHi := stStart.f3Lo != 0#2
        let raw := if wantHi then (runMulDivActive stStart 8).accHi
                   else (runMulDivActive stStart 8).accLo
        let negCin := if wantHi then (runMulDivActive stStart 8).accLo == 0#32 else true
        (mulDivStep (runMulDivActive stStart 8) idleIn).2.extractLsb' 0 32 =
          if (aNeg ^^ bNeg) then BitVec.ofNat 32 ((~~~raw).toNat + (if negCin then 1 else 0))
          else raw := by
      have hc0 : (runMulDivActive stStart 8).cnt.toNat = 0 := by rw [hc8]; rfl
      have hneg' : ((runMulDivActive stStart 8).negOut == 1#1) = (aNeg ^^ bNeg) := by
        rw [hneg8, hStart]; cases (aNeg ^^ bNeg) <;> rfl
      simp only [mulDivStep, idleIn, hb8, hd8, hcl8, hf38, hc0, hneg',
        bv1_0_eq_1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.true_and, Bool.or_self, Bool.not_false]
      refine ⟨rfl, ?_⟩
      by_cases hnegC : aNeg ^^ bNeg
      · simp only [hnegC, ↓reduceIte, BitVec.toNat_ofBool]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
        have hraw := (~~~(if (stStart.f3Lo != 0#2) = true then (runMulDivActive stStart 8).accHi
            else (runMulDivActive stStart 8).accLo)).isLt
        have hcin : (if (stStart.f3Lo != 0#2) = true then (runMulDivActive stStart 8).accLo == 0#32
            else true).toNat ≤ 1 := by
          cases (if (stStart.f3Lo != 0#2) = true then (runMulDivActive stStart 8).accLo == 0#32
            else true) <;> decide
        have hlt : (~~~(if (stStart.f3Lo != 0#2) = true then (runMulDivActive stStart 8).accHi
            else (runMulDivActive stStart 8).accLo)).toNat +
            (if (stStart.f3Lo != 0#2) = true then (runMulDivActive stStart 8).accLo == 0#32
              else true).toNat < 2 ^ 33 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        cases (if (stStart.f3Lo != 0#2) = true then (runMulDivActive stStart 8).accLo == 0#32
          else true) <;> rfl
      · simp only [hnegC, Bool.false_eq_true, ↓reduceIte]
        exact setWidth33_extract32 _
    simp only [stepMulDivSpec, beq_self_eq_true, Bool.not_true, ↓reduceIte]
    refine ⟨hDoneStep.1, ?_⟩
    rw [hDoneStep.2]
    have hA : (if aNeg then -(aAbs.toNat : Int) else (aAbs.toNat : Int)) =
              (if sgnA then opA.toInt else (opA.toNat : Int)) := bv32_abs_toNat opA sgnA
    have hB : (if bNeg then -(bAbs.toNat : Int) else (bAbs.toNat : Int)) =
              (if sgnB then opB.toInt else (opB.toNat : Int)) := bv32_abs_toNat opB sgnB
    have hSignedProd :
        (if aNeg ^^ bNeg then -((aAbs.toNat * bAbs.toNat : Nat) : Int)
         else ((aAbs.toNat * bAbs.toNat : Nat) : Int)) =
        (if sgnA then opA.toInt else (opA.toNat : Int)) *
        (if sgnB then opB.toInt else (opB.toNat : Int)) := by
      rw [← hA, ← hB]
      cases aNeg <;> cases bNeg <;> simp [Int.neg_mul, Int.mul_neg]
    have hNeg64 := neg64_hi_lo (runMulDivActive stStart 8).accHi (runMulDivActive stStart 8).accLo
    rw [hprod_eq] at hNeg64
    have hlt64 : aAbs.toNat * bAbs.toNat < 2 ^ 64 := mul_lt_2p64 aAbs bAbs
    have hPos64Lo : (runMulDivActive stStart 8).accLo =
        (BitVec.ofNat 64 (aAbs.toNat * bAbs.toNat)).extractLsb' 0 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [hlo8, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hlt64]
    have hPos64Hi : (runMulDivActive stStart 8).accHi =
        (BitVec.ofNat 64 (aAbs.toNat * bAbs.toNat)).extractLsb' 32 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [hhi8, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt64,
        Nat.mod_eq_of_lt (show aAbs.toNat * bAbs.toNat / 2 ^ 32 < 2 ^ 32 by
          rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by
            decide] using hlt64)]
    have hf3lt : (f3.extractLsb' 0 2).toNat < 4 := (f3.extractLsb' 0 2).isLt
    have hstf3 : stStart.f3Lo = f3.extractLsb' 0 2 := by simp [hStart]
    rw [hstf3]
    unfold rvMulDivSpec
    simp only [Bool.false_eq_true, ↓reduceIte, hf3lo]
    match hcase : (f3.extractLsb' 0 2).toNat with
    | 0 =>
      have h0 : f3.extractLsb' 0 2 = 0#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
      have hsA : sgnA = false := by simp [sgnA, h0]
      have hsB : sgnB = false := by simp [sgnB, h0]
      have haN : aNeg = false := by simp [aNeg, hsA]
      have hbN : bNeg = false := by simp [bNeg, hsB]
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, haN, hbN]
      rw [hPos64Lo, bv32_mul_int_eq_nat]
      apply BitVec.eq_of_toNat_eq
      have hltOp : opA.toNat * opB.toNat < 2 ^ 64 := mul_lt_2p64 opA opB
      simp [aAbs, bAbs, haN, hbN, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hltOp]
    | 1 =>
      have h1 : f3.extractLsb' 0 2 = 1#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
      have hsA : sgnA = true := by simp [sgnA, h1]
      have hsB : sgnB = true := by simp [sgnB, h1]
      simp only [h1, show (1#2 != 0#2) = true by rfl, ↓reduceIte]
      simp only [hsA, hsB, ↓reduceIte] at hSignedProd
      by_cases hxor : aNeg ^^ bNeg
      · simp only [hxor, ↓reduceIte] at hSignedProd ⊢
        rw [hNeg64.2, hSignedProd]
      · simp only [hxor, Bool.false_eq_true, ↓reduceIte] at hSignedProd ⊢
        rw [hPos64Hi, ← hSignedProd, BitVec.ofInt_natCast]
    | 2 =>
      have h2 : f3.extractLsb' 0 2 = 2#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
      have hsA : sgnA = true := by simp [sgnA, h2]
      have hsB : sgnB = false := by simp [sgnB, h2]
      simp only [h2, show (2#2 != 0#2) = true by rfl, ↓reduceIte]
      simp only [hsA, hsB, Bool.false_eq_true, ↓reduceIte] at hSignedProd
      by_cases hxor : aNeg ^^ bNeg
      · simp only [hxor, ↓reduceIte] at hSignedProd ⊢
        rw [hNeg64.2, hSignedProd]
      · simp only [hxor, Bool.false_eq_true, ↓reduceIte] at hSignedProd ⊢
        rw [hPos64Hi, ← hSignedProd, BitVec.ofInt_natCast]
    | 3 =>
      have h3 : f3.extractLsb' 0 2 = 3#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
      have hsA : sgnA = false := by simp [sgnA, h3]
      have hsB : sgnB = false := by simp [sgnB, h3]
      have haN : aNeg = false := by simp [aNeg, hsA]
      have hbN : bNeg = false := by simp [bNeg, hsB]
      simp only [h3, show (3#2 != 0#2) = true by rfl, haN, hbN, Bool.xor_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [hPos64Hi]; simp [aAbs, bAbs, haN, hbN]
    | n + 4 => omega

/-- Exact done-cycle theorem for `CLMUL` (`f3 = 1`) & `CLMULH` (`f3 = 3`) (all `2^64` inputs). -/
theorem mulDiv_clmul_refines_spec (st0 : AgateMulDivState) (hIdle : st0.busy = 0#1)
    (f3 : BitVec 3) (opA opB : BitVec 32) :
    let startIn : AgateMulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := 1#1, f3 := f3, opA := opA, opB := opB }
    let idleIn : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let stStart := (mulDivStep st0 startIn).1
    let stSpec0 := (stepMulDivSpec {} true true true f3 opA opB).1
    (∀ k ≤ 8,
      (runMulDivActive stStart k).busy = BitVec.ofBool (runSpecActive stSpec0 k).busy ∧
      (runMulDivActive stStart k).cnt  = (runSpecActive stSpec0 k).cnt) ∧
    let (stDone, outDone) := mulDivStep (runMulDivActive stStart 8) idleIn
    let (spDone, spOut)   := stepMulDivSpec (runSpecActive stSpec0 8) true false false 0#3 0#32 0#32
    stDone.busy = BitVec.ofBool spDone.busy ∧
    outDone.extractLsb' 0 32 = spOut := by
  intro startIn idleIn stStart stSpec0
  have hStart : stStart =
      { busy := 1#1, cnt := 8#6, f3Lo := f3.extractLsb' 0 2
      , negOut := 0#1, remNeg := 0#1, divByZero := 0#1, isDiv := 0#1, isClmul := 1#1
      , aMag := opB, accHi := 0#32, accLo := opA } := by
    simp [stStart, mulDivStep, startIn, hIdle]
  have hSpec0 : stSpec0 = { busy := true, cnt := 8#6, res := rvMulDivSpec true f3 opA opB } := by
    simp [stSpec0, stepMulDivSpec, rvMulDivLatency]
  have hSpecLoop : ∀ k ≤ 8,
      runSpecActive stSpec0 k =
        { busy := true, cnt := BitVec.ofNat 6 (8 - k), res := rvMulDivSpec true f3 opA opB } := by
    intro k hk; induction k with
    | zero => simp [runSpecActive, hSpec0]
    | succ k ih =>
      rw [runSpecActive, ih (by omega)]
      have hne : BitVec.ofNat 6 (8 - k) ≠ 0#6 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp [stepMulDivSpec, hne, show BitVec.ofNat 6 (8 - k) - 1#6 = BitVec.ofNat 6 (8 - (k + 1)) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega]
  have hRtlLoop := clmul_loop_inv stStart opA opB
    (by simp [hStart]) (by simp [hStart]) (by simp [hStart]) (by simp [hStart])
    (by simp [hStart]) (by simp [hStart]) (by simp [hStart])
  constructor
  · intro k hk
    obtain ⟨hb, hc, _⟩ := hRtlLoop k hk
    rw [hSpecLoop k hk]; exact ⟨hb, hc⟩
  · obtain ⟨hb8, hc8, hf38, hd8, hcl8, _, hhi8, hlo8⟩ := hRtlLoop 8 (by omega)
    rw [hSpecLoop 8 (by omega)]
    have hc0 : (runMulDivActive stStart 8).cnt.toNat = 0 := by rw [hc8]; rfl
    have hhiEq : (runMulDivActive stStart 8).accHi = (clmul64 opA opB).extractLsb' 32 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hhi8 i hi]; simp [clmul64, hi, Nat.add_comm]
    have hloEq : (runMulDivActive stStart 8).accLo = (clmul64 opA opB).extractLsb' 0 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hlo8 i hi]; simp [clmul64, hi]
    have hf3b1 : ((f3.extractLsb' 0 2).extractLsb' 1 1 == 1#1) = f3.getLsbD 1 := by
      rw [extract1_eq1_iff]; simp
    have hstf3 : stStart.f3Lo = f3.extractLsb' 0 2 := by simp [hStart]
    simp only [mulDivStep, idleIn, stepMulDivSpec, rvMulDivSpec, hb8, hd8, hcl8, hf38, hc0,
      hstf3, hf3b1, bv1_0_eq_1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.false_and, Bool.true_or]
    refine ⟨rfl, ?_⟩
    rw [hhiEq, hloEq]
    exact setWidth33_extract32 _

/-- Exact done-cycle theorem for `DIV`/`DIVU`/`REM`/`REMU` (all `2^64` inputs,
  incl. `÷0` & overflow). -/
theorem mulDiv_div_refines_spec (st0 : AgateMulDivState) (hIdle : st0.busy = 0#1)
    (f3 : BitVec 3) (hDiv : f3.getLsbD 2 = true) (opA opB : BitVec 32) :
    let startIn : AgateMulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := 0#1, f3 := f3, opA := opA, opB := opB }
    let idleIn : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let stStart := (mulDivStep st0 startIn).1
    let stSpec0 := (stepMulDivSpec {} true true false f3 opA opB).1
    (∀ k ≤ 32,
      (runMulDivActive stStart k).busy = BitVec.ofBool (runSpecActive stSpec0 k).busy ∧
      (runMulDivActive stStart k).cnt  = (runSpecActive stSpec0 k).cnt) ∧
    let (stDone, outDone) := mulDivStep (runMulDivActive stStart 32) idleIn
    let (spDone, spOut)   :=
      stepMulDivSpec (runSpecActive stSpec0 32) true false false 0#3 0#32 0#32
    stDone.busy = BitVec.ofBool spDone.busy ∧
    outDone.extractLsb' 0 32 = spOut := by
  intro startIn idleIn stStart stSpec0
  have hf3b2 : (f3.extractLsb' 2 1 == 1#1) = true := by rw [extract1_eq1_iff, hDiv]
  have hf3n : f3.toNat = 4 + (f3.extractLsb' 0 2).toNat := by
    have hlt := f3.isLt
    have h1 := extract1_toNat_eq_ite f3 2
    simp only [hf3b2, ↓reduceIte] at h1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  let sgn := !(f3.extractLsb' 0 1 == 1#1)
  let aNeg := sgn && (opA.extractLsb' 31 1 == 1#1)
  let bNeg := sgn && (opB.extractLsb' 31 1 == 1#1)
  let aAbs := if aNeg then BitVec.ofInt 32 (-opA.toInt) else opA
  let bAbs := if bNeg then BitVec.ofInt 32 (-opB.toInt) else opB
  let divZ := (opB == 0#32)
  have hStart : stStart =
      { busy := 1#1, cnt := 32#6, f3Lo := f3.extractLsb' 0 2
      , negOut := BitVec.ofBool (aNeg ^^ bNeg), remNeg := BitVec.ofBool aNeg
      , divByZero := BitVec.ofBool divZ, isDiv := 1#1, isClmul := 0#1
      , aMag := bAbs, accHi := if divZ then opA else 0#32, accLo := aAbs } := by
    simp [stStart, mulDivStep, startIn, hIdle, hf3b2, sgn, aNeg, bNeg, aAbs, bAbs, divZ]
  have hSpec0 : stSpec0 = { busy := true, cnt := 32#6, res := rvMulDivSpec false f3 opA opB } := by
    simp [stSpec0, stepMulDivSpec, rvMulDivLatency, hDiv]
  have hSpecLoop : ∀ k ≤ 32,
      runSpecActive stSpec0 k =
        { busy := true, cnt := BitVec.ofNat 6 (32 - k), res := rvMulDivSpec false f3 opA opB } := by
    intro k hk; induction k with
    | zero => simp [runSpecActive, hSpec0]
    | succ k ih =>
      rw [runSpecActive, ih (by omega)]
      have hne : BitVec.ofNat 6 (32 - k) ≠ 0#6 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp [stepMulDivSpec, hne, show BitVec.ofNat 6 (32 - k) - 1#6 = BitVec.ofNat 6 (32 - (k +
        1)) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega]
  by_cases hbz : opB = 0#32
  · have hdz1 : divZ = true := by simp [divZ, hbz]
    have hRtlLoop := divZero_loop_inv stStart opA
      (by simp [hStart]) (by simp [hStart]) (by simp [hStart]) (by simp [hStart])
      (by simp [hStart, hdz1]) (by simp [hStart, hdz1])
    constructor
    · intro k hk
      obtain ⟨hb, hc, _⟩ := hRtlLoop k hk
      rw [hSpecLoop k hk]; exact ⟨hb, hc⟩
    · obtain ⟨hb32, hc32, hf332, hdz32, hd32, hcl32, hhi32⟩ := hRtlLoop 32 (by omega)
      rw [hSpecLoop 32 (by omega)]
      have hc0 : (runMulDivActive stStart 32).cnt.toNat = 0 := by rw [hc32]; rfl
      simp only [mulDivStep, idleIn, stepMulDivSpec, hb32, hd32, hcl32, hdz32, hf332, hc0, hhi32,
        bv1_0_eq_1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.or_true]
      refine ⟨rfl, ?_⟩
      have hstf3 : stStart.f3Lo = f3.extractLsb' 0 2 := by simp [hStart]
      rw [hstf3]
      unfold rvMulDivSpec
      simp only [Bool.false_eq_true, ↓reduceIte, hf3n, hbz, beq_self_eq_true]
      have hf3lt : (f3.extractLsb' 0 2).toNat < 4 := (f3.extractLsb' 0 2).isLt
      match hcase : (f3.extractLsb' 0 2).toNat with
      | 0 | 1 =>
        have hb1 : ((f3.extractLsb' 0 2).extractLsb' 1 1 == 1#1) = false := by
          rw [msb_eq_decide]; exact decide_eq_false (by omega)
        simp only [hb1, Bool.not_false, ↓reduceIte]; decide
      | 2 | 3 =>
        have hb1 : ((f3.extractLsb' 0 2).extractLsb' 1 1 == 1#1) = true := by
          rw [msb_eq_decide]; exact decide_eq_true (by omega)
        simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact setWidth33_extract32 opA
      | n + 4 => omega
  · have hdz0 : divZ = false := beq_false_of_ne hbz
    have hbpos : 0 < bAbs.toNat := by
      have hB := bv32_abs_toNat opB sgn
      have hbn0 : opB.toNat ≠ 0 := fun h => hbz (BitVec.eq_of_toNat_eq h)
      have hbI0 : opB.toInt ≠ 0 := by
        rw [BitVec.toInt_eq_toNat_cond]; have := opB.isLt; split <;> omega
      change (if bNeg then -(bAbs.toNat : Int) else (bAbs.toNat : Int)) =
             (if sgn then opB.toInt else (opB.toNat : Int)) at hB
      cases hs : sgn <;> cases hbn : bNeg <;>
        simp only [hs, hbn, ↓reduceIte, Bool.false_eq_true] at hB <;> omega
    have hRtlLoop := div_loop_inv stStart aAbs bAbs hbpos
      (by simp [hStart]) (by simp [hStart]) (by simp [hStart]) (by simp [hStart])
      (by simp [hStart, hdz0]) (by simp [hStart]) (by simp [hStart, hdz0]) (by simp [hStart])
    constructor
    · intro k hk
      obtain ⟨hb, hc, _⟩ := hRtlLoop k hk
      rw [hSpecLoop k hk]; exact ⟨hb, hc⟩
    · obtain ⟨hb32, hc32, hf332, hneg32, hrem32, hdz32, hd32, hcl32, _, hhi32, hlo32⟩ :=
        hRtlLoop 32 (by omega)
      rw [hSpecLoop 32 (by omega)]
      simp only [show 32 - 32 = 0 by decide, Nat.pow_zero, Nat.div_one, Nat.mod_one,
        Nat.zero_mul, Nat.zero_add] at hhi32 hlo32
      have hc0 : (runMulDivActive stStart 32).cnt.toNat = 0 := by rw [hc32]; rfl
      have hneg' : ((runMulDivActive stStart 32).negOut == 1#1) = (aNeg ^^ bNeg) := by
        rw [hneg32, hStart]; cases (aNeg ^^ bNeg) <;> rfl
      have hrem' : ((runMulDivActive stStart 32).remNeg == 1#1) = aNeg := by
        rw [hrem32, hStart]; cases aNeg <;> rfl
      have hstf3 : stStart.f3Lo = f3.extractLsb' 0 2 := by simp [hStart]
      simp only [mulDivStep, idleIn, stepMulDivSpec, hb32, hd32, hcl32, hdz32, hf332, hc0,
        hneg', hrem', hstf3, bv1_0_eq_1, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_or, Bool.not_false]
      refine ⟨rfl, ?_⟩
      have hExtNeg : ∀ (w : BitVec 32),
          (BitVec.ofNat 33 ((~~~w).toNat + 1)).extractLsb' 0 32 =
            BitVec.ofInt 32 (-(w.toNat : Int)) := by
        intro w
        rw [← bv32_neg_toNat]
        apply BitVec.eq_of_toNat_eq
        have hlt : (~~~w).toNat + 1 < 2 ^ 33 := by have := (~~~w).isLt; omega
        simp [BitVec.extractLsb'_toNat]
      have hExtPos : ∀ (w : BitVec 32), (w.setWidth 33).extractLsb' 0 32 = w := setWidth33_extract32
      have hA : (if aNeg then -(aAbs.toNat : Int) else (aAbs.toNat : Int)) =
                (if sgn then opA.toInt else (opA.toNat : Int)) := bv32_abs_toNat opA sgn
      have hB : (if bNeg then -(bAbs.toNat : Int) else (bAbs.toNat : Int)) =
                (if sgn then opB.toInt else (opB.toNat : Int)) := bv32_abs_toNat opB sgn
      unfold rvMulDivSpec
      simp only [Bool.false_eq_true, ↓reduceIte, hf3n, beq_false_of_ne hbz]
      have hf3lt : (f3.extractLsb' 0 2).toNat < 4 := (f3.extractLsb' 0 2).isLt
      match hcase : (f3.extractLsb' 0 2).toNat with
      | 0 =>
        have h0 : f3.extractLsb' 0 2 = 0#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
        have hs : sgn = true := by
          have : f3.extractLsb' 0 1 = 0#1 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat] at hcase ⊢; omega
          simp [sgn, this]
        simp only [h0, show ((0#2 : BitVec 2).extractLsb' 1 1 == 1#1) = false by rfl,
          Bool.false_eq_true, ↓reduceIte]
        simp only [hs, ↓reduceIte] at hA hB
        by_cases hovf : opA = 0x80000000#32 ∧ opB = 0xFFFFFFFF#32
        · rcases hovf with ⟨rfl, rfl⟩
          have haN : aNeg = true := by simp only [aNeg, hs, Bool.true_and]; decide
          have hbN : bNeg = true := by simp only [bNeg, hs, Bool.true_and]; decide
          have hloV : (runMulDivActive stStart 32).accLo = 0x80000000#32 := by
            apply BitVec.eq_of_toNat_eq
            have haA : aAbs.toNat = 2 ^ 31 := by simp only [aAbs, haN, ↓reduceIte]; decide
            have hbA : bAbs.toNat = 1 := by simp only [bAbs, hbN, ↓reduceIte]; decide
            rw [hlo32, haA, hbA]; decide
          simp [haN, hbN, hloV]
        · have hnotOvf : ((opA == 0x80000000#32) && (opB == 0xFFFFFFFF#32)) = false := by
            cases h1 : (opA == 0x80000000#32) <;> cases h2 : (opB == 0xFFFFFFFF#32) <;> simp
            exact hovf ⟨eq_of_beq h1, eq_of_beq h2⟩
          simp only [hnotOvf, Bool.false_eq_true, ↓reduceIte]
          have htdiv : opA.toInt.tdiv opB.toInt =
              if aNeg ^^ bNeg then -((aAbs.toNat / bAbs.toNat : Nat) : Int)
              else ((aAbs.toNat / bAbs.toNat : Nat) : Int) := by
            rw [← hA, ← hB]
            cases aNeg <;> cases bNeg <;>
              simp [Int.neg_tdiv, Int.tdiv_neg]
          rw [htdiv]
          by_cases hxor : aNeg ^^ bNeg
          · simp only [hxor, ↓reduceIte, BitVec.toNat_ofBool, Bool.toNat_true, hExtNeg, hlo32]
          · simp only [hxor, Bool.false_eq_true, ↓reduceIte, hExtPos]
            apply BitVec.eq_of_toNat_eq; rw [hlo32, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
            exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) aAbs.isLt)).symm
      | 1 =>
        have h1 : f3.extractLsb' 0 2 = 1#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
        have hs : sgn = false := by
          have : f3.extractLsb' 0 1 = 1#1 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat] at hcase ⊢; omega
          simp [sgn, this]
        have haN : aNeg = false := by simp [aNeg, hs]
        have hbN : bNeg = false := by simp [bNeg, hs]
        simp only [h1, show ((1#2 : BitVec 2).extractLsb' 1 1 == 1#1) = false by rfl,
          haN, hbN, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, hExtPos]
        apply BitVec.eq_of_toNat_eq
        simp only [hlo32, aAbs, bAbs, haN, hbN, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) opA.isLt)).symm
      | 2 =>
        have h2 : f3.extractLsb' 0 2 = 2#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
        have hs : sgn = true := by
          have : f3.extractLsb' 0 1 = 0#1 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat] at hcase ⊢; omega
          simp [sgn, this]
        simp only [h2, show ((2#2 : BitVec 2).extractLsb' 1 1 == 1#1) = true by rfl, ↓reduceIte]
        simp only [hs, ↓reduceIte] at hA hB
        by_cases hovf : opA = 0x80000000#32 ∧ opB = 0xFFFFFFFF#32
        · rcases hovf with ⟨rfl, rfl⟩
          have haN : aNeg = true := by simp only [aNeg, hs, Bool.true_and]; decide
          have hbN : bNeg = true := by simp only [bNeg, hs, Bool.true_and]; decide
          have hhi0 : (runMulDivActive stStart 32).accHi = 0#32 := by
            apply BitVec.eq_of_toNat_eq
            have hbA : bAbs.toNat = 1 := by simp only [bAbs, hbN, ↓reduceIte]; decide
            rw [hhi32, hbA, Nat.mod_one]; rfl
          simp [haN, hhi0]
        · have hnotOvf : ((opA == 0x80000000#32) && (opB == 0xFFFFFFFF#32)) = false := by
            cases h1 : (opA == 0x80000000#32) <;> cases h2 : (opB == 0xFFFFFFFF#32) <;> simp
            exact hovf ⟨eq_of_beq h1, eq_of_beq h2⟩
          simp only [hnotOvf, Bool.false_eq_true, ↓reduceIte]
          have htmod : opA.toInt.tmod opB.toInt =
              if aNeg then -((aAbs.toNat % bAbs.toNat : Nat) : Int)
              else ((aAbs.toNat % bAbs.toNat : Nat) : Int) := by
            rw [← hA, ← hB]
            cases aNeg <;> cases bNeg <;>
              simp [Int.neg_tmod, Int.tmod_neg, ← Int.ofNat_tmod]
          rw [htmod]
          by_cases haN : aNeg
          · simp only [haN, ↓reduceIte, BitVec.toNat_ofBool, Bool.toNat_true, hExtNeg, hhi32]
          · simp only [haN, Bool.false_eq_true, ↓reduceIte, hExtPos]
            apply BitVec.eq_of_toNat_eq; rw [hhi32, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
            exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hbpos) bAbs.isLt)).symm
      | 3 =>
        have h3 : f3.extractLsb' 0 2 = 3#2 := BitVec.eq_of_toNat_eq (by simpa using hcase)
        have hs : sgn = false := by
          have : f3.extractLsb' 0 1 = 1#1 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat] at hcase ⊢; omega
          simp [sgn, this]
        have haN : aNeg = false := by simp [aNeg, hs]
        have hbN : bNeg = false := by simp [bNeg, hs]
        simp only [h3, show ((3#2 : BitVec 2).extractLsb' 1 1 == 1#1) = true by rfl,
          haN, Bool.false_eq_true, ↓reduceIte, hExtPos]
        apply BitVec.eq_of_toNat_eq
        simp only [hhi32, aAbs, bAbs, haN, hbN, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
        have hbpos' : 0 < opB.toNat := by simpa [bAbs, hbN] using hbpos
        exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hbpos') opB.isLt)).symm
      | n + 4 => omega

/-! ## 7. Master Unified Multi-Cycle Refinement Theorem (`<= std3`) -/

/-- **Master Sequential Refinement Theorem:**
For EVERY idle state `st0`, EVERY `RV32M + Zbc` instruction `(isClmul, f3)`, and ALL `2^64`
operand pairs `(opA, opB)`:
- The `110`-FF iterative `mulDivStep` (`AgateMulDiv`) agrees cycle-for-cycle on `(busy, cnt)`
  for the entire `8`- or `32`-cycle latency with the `12`-line `stepMulDivSpec`;
- On the done cycle (`cnt = 0`), `out[31:0] = rvMulDivSpec isClmul f3 opA opB` and `busy`
  returns to `false`. -/
theorem mulDiv_refines_spec (st0 : AgateMulDivState) (hIdle : st0.busy = 0#1)
    (isClmul : Bool) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let lat := (rvMulDivLatency isClmul f3).toNat
    let startIn : AgateMulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := BitVec.ofBool isClmul
      , f3 := f3, opA := opA, opB := opB }
    let idleIn : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let stStart := (mulDivStep st0 startIn).1
    let stSpec0 := (stepMulDivSpec {} true true isClmul f3 opA opB).1
    (∀ k ≤ lat,
      (runMulDivActive stStart k).busy = BitVec.ofBool (runSpecActive stSpec0 k).busy ∧
      (runMulDivActive stStart k).cnt  = (runSpecActive stSpec0 k).cnt) ∧
    let (stDone, outDone) := mulDivStep (runMulDivActive stStart lat) idleIn
    let (spDone, spOut)   :=
      stepMulDivSpec (runSpecActive stSpec0 lat) true false false 0#3 0#32 0#32
    stDone.busy = BitVec.ofBool spDone.busy ∧
    outDone.extractLsb' 0 32 = spOut := by
  cases isClmul
  · cases hdiv : f3.getLsbD 2
    · have hlat : (rvMulDivLatency false f3).toNat = 8 := by
        simp only [rvMulDivLatency, hdiv, Bool.not_false, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte]; rfl
      simpa only [hlat, bv1_ofBool_false] using mulDiv_mul_refines_spec st0 hIdle f3 hdiv opA opB
    · have hlat : (rvMulDivLatency false f3).toNat = 32 := by
        simp only [rvMulDivLatency, hdiv, Bool.not_false, Bool.true_and, ↓reduceIte]; rfl
      simpa only [hlat, bv1_ofBool_false] using mulDiv_div_refines_spec st0 hIdle f3 hdiv opA opB
  · have hlat : (rvMulDivLatency true f3).toNat = 8 := by
      simp only [rvMulDivLatency, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
        rfl
    simpa only [hlat, bv1_ofBool_true] using mulDiv_clmul_refines_spec st0 hIdle f3 opA opB

#assert_std3 mul_loop_inv
#assert_std3 clmul_loop_inv
#assert_std3 div_loop_inv
#assert_std3 divZero_loop_inv
#assert_std3 mulDiv_mul_refines_spec
#assert_std3 mulDiv_clmul_refines_spec
#assert_std3 mulDiv_div_refines_spec
#assert_std3 mulDiv_refines_spec
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
