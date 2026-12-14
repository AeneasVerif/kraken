/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Combinational ALU, Popcount, Reset, Stutter, & Halt Proofs for `qTv0CoreHarvard`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
proofs establishing:
1. **`qTv0CoreHarvard_reset_clears`**, **`qTv0CoreHarvard_stutter_disabled`**, and
   **`qTv0CoreHarvard_halt_absorbing`** (core control invariants).
2. **`qCpop32Body_eq_spec`**: exact bit-level equivalence of the balanced `O(log 32)` tree
   `qCpop32Body` against `SpecHarvard.cpop32` (`= Kraken.RISCV.rvCpop`).
3. **`qHarvardAluBody_eq_spec`**: exact equivalence of the shared-subtractor `qHarvardAluBody`
   against `evalAluHarvard` across ALL 32 5-bit ALU + `Zbb 1.0` opcodes AND exact `(ltU, ltS, eq)`
   flags on `op = 8#5` (`SUB` / `BRANCH`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard

@[expose] public section

/-! ## 1. Reset, Disabled-Stutter, & Sticky-Halt Theorems (`<= std3`) -/

private theorem bv1_if_or_left {α : Type} (c : BitVec 1) (t f : α) :
    (if ((1#1 ||| c) != 0#1) = true then t else f) = t := by
  have h : ((1#1 ||| c) != 0#1) = true := by revert c; decide
  rw [h]; rfl

private theorem bv1_if_or_right {α : Type} (c : BitVec 1) (t f : α) :
    (if ((c ||| 1#1) != 0#1) = true then t else f) = t := by
  have h : ((c ||| 1#1) != 0#1) = true := by revert c; decide
  rw [h]; rfl

private theorem bv1_and_10_and (x y : BitVec 1) : ((1#1 &&& (0#1 &&& x)) &&& y) = 0#1 := by
  revert x y; decide

/-- Active-low reset unconditionally clears `qTv0CoreHarvard` to `coreHarvardStateReset`. -/
theorem qTv0CoreHarvard_reset_clears (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 0#1) :
    (qTv0CoreHarvard.interp (st, inp.toQ)).1 = coreHarvardStateReset := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst ⊢
  subst hRst
  rfl

/-- Disabled cycles (`en = 0`, `rstN = 1`) are an exact no-op stutter on `qTv0CoreHarvard`. -/
theorem qTv0CoreHarvard_stutter_disabled (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 0#1) :
    (qTv0CoreHarvard.interp (st, inp.toQ)).1 = st := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn ⊢
  subst hRst; subst hEn
  exact bv1_if_or_left halted _ _

/-- Sticky `HALT` is absorbing: once `halted = 1` (with `rstN = 1`), state never changes and
no memory load, store, mul/div request, `fenceI`, `isMret`, or `isEbreakTrap` can ever be issued. -/
theorem qTv0CoreHarvard_halt_absorbing (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = st ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
    out.mulDivReq = 0#1 ∧ out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧
    out.isEbreakTrap = 0#1 ∧ out.halted = 1#1 := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  have hZ : ∀ x y z : BitVec 1, (1#1 &&& (0#1 &&& (x &&& y))) &&& z = 0#1 := by decide
  dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  exact ⟨bv1_if_or_right _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, rfl⟩

/-! ## 2. Exact Balanced-Tree Popcount Proof (`qCpop32Body_eq_spec`, `<= std3`) -/

private noncomputable def pop4Nat (n : BitVec 4) : Nat :=
  (if n.getLsbD 0 then 1 else 0) + (if n.getLsbD 1 then 1 else 0) +
  (if n.getLsbD 2 then 1 else 0) + (if n.getLsbD 3 then 1 else 0)

private theorem qPop4_toNat_eq (n : BitVec 4) :
    ((qPop4 (var := QType.interp) (fn := QType.interpFn) (.const n)).interp).toNat = pop4Nat n ∧
    pop4Nat n ≤ 4 := by
  revert n; decide

private theorem rvCpopAux_add4 (x : BitVec 32) (k : Nat) :
    rvCpopAux x (k + 4) = pop4Nat (x.extractLsb' k 4) + rvCpopAux x k := by
  have h4 : rvCpopAux x (k + 4) =
      (if x.getLsbD (k + 3) then 1 else 0) +
      ((if x.getLsbD (k + 2) then 1 else 0) +
       ((if x.getLsbD (k + 1) then 1 else 0) +
        ((if x.getLsbD k then 1 else 0) + rvCpopAux x k))) := rfl
  rw [h4]
  unfold pop4Nat
  simp only [BitVec.getLsbD_extractLsb', show 0 < 4 by decide, show 1 < 4 by decide,
    show 2 < 4 by decide, show 3 < 4 by decide, decide_true, Bool.true_and, Nat.add_zero]
  omega

/-- Exact denotational equivalence of the balanced tree `qCpop32Body` against `cpop32`
(`rvCpop`). -/
theorem qCpop32Body_eq_spec (ex : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qCpop32Body ex).interp = cpop32 ex.interp := by
  dsimp only [qCpop32Body, qPop4, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  generalize ex.interp = x
  have hp : ∀ k,
      (((x.extractLsb' k 4).extractLsb' 0 1).setWidth 3 +
       ((x.extractLsb' k 4).extractLsb' 1 1).setWidth 3 +
       (((x.extractLsb' k 4).extractLsb' 2 1).setWidth 3 +
        ((x.extractLsb' k 4).extractLsb' 3 1).setWidth 3)).toNat = pop4Nat (x.extractLsb' k 4) ∧
      pop4Nat (x.extractLsb' k 4) ≤ 4 :=
    fun k => qPop4_toNat_eq (x.extractLsb' k 4)
  obtain ⟨h0, b0⟩ := hp 0
  obtain ⟨h1, b1⟩ := hp 4
  obtain ⟨h2, b2⟩ := hp 8
  obtain ⟨h3, b3⟩ := hp 12
  obtain ⟨h4, b4⟩ := hp 16
  obtain ⟨h5, b5⟩ := hp 20
  obtain ⟨h6, b6⟩ := hp 24
  obtain ⟨h7, b7⟩ := hp 28
  have hTot : rvCpopAux x 32 =
      pop4Nat (x.extractLsb' 0 4) + pop4Nat (x.extractLsb' 4 4) +
      pop4Nat (x.extractLsb' 8 4) + pop4Nat (x.extractLsb' 12 4) +
      pop4Nat (x.extractLsb' 16 4) + pop4Nat (x.extractLsb' 20 4) +
      pop4Nat (x.extractLsb' 24 4) + pop4Nat (x.extractLsb' 28 4) := by
    have s7 : rvCpopAux x 32 = pop4Nat (x.extractLsb' 28 4) + rvCpopAux x 28 := rvCpopAux_add4 x 28
    have s6 : rvCpopAux x 28 = pop4Nat (x.extractLsb' 24 4) + rvCpopAux x 24 := rvCpopAux_add4 x 24
    have s5 : rvCpopAux x 24 = pop4Nat (x.extractLsb' 20 4) + rvCpopAux x 20 := rvCpopAux_add4 x 20
    have s4 : rvCpopAux x 20 = pop4Nat (x.extractLsb' 16 4) + rvCpopAux x 16 := rvCpopAux_add4 x 16
    have s3 : rvCpopAux x 16 = pop4Nat (x.extractLsb' 12 4) + rvCpopAux x 12 := rvCpopAux_add4 x 12
    have s2 : rvCpopAux x 12 = pop4Nat (x.extractLsb' 8 4) + rvCpopAux x 8 := rvCpopAux_add4 x 8
    have s1 : rvCpopAux x 8  = pop4Nat (x.extractLsb' 4 4) + rvCpopAux x 4 := rvCpopAux_add4 x 4
    have s0 : rvCpopAux x 4  = pop4Nat (x.extractLsb' 0 4) + rvCpopAux x 0 := rvCpopAux_add4 x 0
    have hz : rvCpopAux x 0 = 0 := rfl
    omega
  unfold cpop32 Kraken.RISCV.rvCpop
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hTot]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, h0, h1, h2, h3, h4, h5, h6, h7]
  rw [Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 0 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 4 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 8 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 12 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 16 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 20 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 24 4) < 16),
      Nat.mod_eq_of_lt (by omega : pop4Nat (x.extractLsb' 28 4) < 16)]
  omega

/-! ## 3. Bit-Reversal, Shared Barrel Shifter, & Shared 33-Bit ALU Proofs (`<= std3`) -/

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv1_ofBool_bne0 (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

private theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_xor (a b : Bool) :
    (BitVec.ofBool a ^^^ BitVec.ofBool b) = BitVec.ofBool (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_isZero (b : Bool) :
    BitVec.ofBool (BitVec.ofBool b == 0#1) = BitVec.ofBool (!b) := by
  cases b <;> rfl

private theorem bv1_ite_ofBool (c a b : Bool) :
    (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
      BitVec.ofBool (if c then a else b) := by
  cases c <;> rfl

private theorem bv32_extract31 (x : BitVec 32) :
    x.extractLsb' 31 1 = BitVec.ofBool (x.getLsbD 31) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp

private theorem bv33_extract32 (x : BitVec 33) :
    x.extractLsb' 32 1 = BitVec.ofBool (x.getLsbD 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp

private theorem bv33_add_lo32 (a b : BitVec 32) :
    ((0#1 ++ a) + (0#1 ++ b) + 0#33 : BitVec 33).extractLsb' 0 32 = a + b := by
  apply BitVec.eq_of_toNat_eq
  have h0a : (0#1 ++ a : BitVec 33).toNat = a.toNat := by simp [BitVec.toNat_append]
  have h0b : (0#1 ++ b : BitVec 33).toNat = b.toNat := by simp [BitVec.toNat_append]
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, h0a, h0b,
    show (0#33 : BitVec 33).toNat = 0 from rfl, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 33),
      Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 33)]

private theorem bv32_xor_eq_zero_iff (a b : BitVec 32) : (a ^^^ b == 0#32) = (a == b) := by
  cases heq : (a == b)
  · have hne : a ≠ b := by intro h; rw [h] at heq; simp at heq
    cases hxor : (a ^^^ b == 0#32)
    · rfl
    · exfalso; apply hne
      have h0 : a ^^^ b = 0#32 := beq_iff_eq.mp hxor
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 := congrArg (fun v : BitVec 32 => v.getLsbD i) h0
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi0
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rw [beq_iff_eq.mp heq, BitVec.xor_self]; rfl

private theorem hc36_lo33_eq (lhs : BitVec 32) (rhs33 : BitVec 33) (cin : Bool) :
    (((0#4 ++ lhs : BitVec 36) + (0#3 ++ rhs33) +
        (BitVec.ofBool cin).zeroExtend 36).extractLsb' 0 33) =
      (0#1 ++ lhs) + rhs33 + (if cin then 1#33 else 0#33) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (0#4 ++ lhs : BitVec 36).toNat = lhs.toNat := by simp [BitVec.toNat_append]
  have h3 : (0#3 ++ rhs33 : BitVec 36).toNat = rhs33.toNat := by simp [BitVec.toNat_append]
  have h1 : (0#1 ++ lhs : BitVec 33).toNat = lhs.toNat := by simp [BitVec.toNat_append]
  have hc36 : ((BitVec.ofBool cin).zeroExtend 36).toNat = if cin then 1 else 0 := by
    cases cin <;> decide
  have hc33 : (if cin then (1#33 : BitVec 33) else 0#33).toNat = if cin then 1 else 0 := by
    cases cin <;> decide
  have hlhs := lhs.isLt
  have hrhs := rhs33.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add,
    h4, h3, h1, hc36, hc33]
  have hlt36a : lhs.toNat + rhs33.toNat < 2 ^ 36 := by omega
  have hlt36b : lhs.toNat + rhs33.toNat + (if cin then 1 else 0) < 2 ^ 36 := by
    cases cin <;> omega
  rw [Nat.mod_eq_of_lt hlt36a, Nat.mod_eq_of_lt hlt36b, Nat.mod_add_mod]

private theorem qBitrev8_getLsbD (b : BitVec 8) (j : Nat) (hj : j < 8) :
    ((qBitrev8 (var := QType.interp) (fn := QType.interpFn) (.const b)).interp).getLsbD j =
      b.getLsbD (7 - j) := by
  dsimp only [qBitrev8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hj => omega

private theorem qBitrev32_eq_spec (a : BitVec 32) :
    let b0 := a.extractLsb' 0 8
    let b1 := a.extractLsb' 8 8
    let b2 := a.extractLsb' 16 8
    let b3 := a.extractLsb' 24 8
    let r (b : BitVec 8) :=
      (qBitrev8 (var := QType.interp) (fn := QType.interpFn) (.const b)).interp
    ((((r b0 ++ r b1) ++ r b2) ++ r b3 : BitVec 32)) = bitrev32 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bitrev32_getLsbD a i hi]
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, qBitrev8_getLsbD _ i h8, BitVec.getLsbD_extractLsb']
    have hlt : 7 - i < 8 := by omega
    simp only [hlt, decide_true, Bool.true_and]; congr 1; omega
  · by_cases h16 : i < 16
    · have hlt8 : i - 8 < 8 := by omega
      simp only [h8, hlt8, ↓reduceIte, qBitrev8_getLsbD _ (i - 8) hlt8, BitVec.getLsbD_extractLsb']
      have hlt : 7 - (i - 8) < 8 := by omega
      simp only [hlt, decide_true, Bool.true_and]; congr 1; omega
    · by_cases h24 : i < 24
      · have hlt16 : ¬(i - 8 < 8) := by omega
        have hlt8 : i - 8 - 8 < 8 := by omega
        simp only [h8, hlt16, hlt8, ↓reduceIte, qBitrev8_getLsbD _ (i - 8 - 8) hlt8,
          BitVec.getLsbD_extractLsb']
        have hlt : 7 - (i - 8 - 8) < 8 := by omega
        simp only [hlt, decide_true, Bool.true_and]; congr 1; omega
      · have hlt16 : ¬(i - 8 < 8) := by omega
        have hlt24 : ¬(i - 8 - 8 < 8) := by omega
        have hlt8 : i - 8 - 8 - 8 < 8 := by omega
        simp only [h8, hlt16, hlt24, ↓reduceIte, qBitrev8_getLsbD _ (i - 8 - 8 - 8) hlt8,
          BitVec.getLsbD_extractLsb']
        have hlt : 7 - (i - 8 - 8 - 8) < 8 := by omega
        simp only [hlt, decide_true, Bool.true_and]; congr 1; omega

private theorem qBitrev8_eq_rvBrevByte (b : BitVec 8) :
    (qBitrev8 (var := QType.interp) (fn := QType.interpFn) (.const b)).interp =
      Kraken.RISCV.rvBrevByte b := by
  revert b; decide

private theorem qBitrev8_expr_eq_rvBrevByte
    (eb : QExpr QType.interp QType.interpFn (.bits 8)) :
    (qBitrev8 eb).interp = Kraken.RISCV.rvBrevByte eb.interp := by
  have h := qBitrev8_eq_rvBrevByte eb.interp
  simpa [qBitrev8, QExpr.interp, QUnop.interp, QBinop.interp, bv_cast_eq] using h

private theorem rvBrevByte_append_eq_bitrev32 (a : BitVec 32) :
    (((Kraken.RISCV.rvBrevByte (a.extractLsb' 0 8) ++
       Kraken.RISCV.rvBrevByte (a.extractLsb' 8 8)) ++
      Kraken.RISCV.rvBrevByte (a.extractLsb' 16 8)) ++
     Kraken.RISCV.rvBrevByte (a.extractLsb' 24 8) : BitVec 32) = bitrev32 a := by
  have h := qBitrev32_eq_spec a
  simpa only [qBitrev8_eq_rvBrevByte] using h

private theorem bv32_one_getLsbD_of_ne_zero (d : Nat) (hd : d ≠ 0) :
    (1#32 : BitVec 32).getLsbD d = false := by
  rw [BitVec.getLsbD, show (1#32 : BitVec 32).toNat = 1 from rfl]
  cases d with
  | zero => exact absurd rfl hd
  | succ m => simp [Nat.testBit_succ]

private theorem rvZip32Aux_getLsbD (a : BitVec 32) :
    ∀ (k i : Nat), k ≤ 16 → i < 32 →
      (Kraken.RISCV.rvZip32Aux a k).getLsbD i =
        if i < 2 * k then (if i % 2 = 0 then a.getLsbD (i / 2) else a.getLsbD (16 + i / 2))
        else false
  | 0, i, _, _ => by simp [Kraken.RISCV.rvZip32Aux]
  | k + 1, i, hk, hi => by
    unfold Kraken.RISCV.rvZip32Aux
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, rvZip32Aux_getLsbD a k i (by omega) hi]
    by_cases hlt : i < 2 * k
    · have hne1 : i < 2 * k + 1 := by omega
      have hlt2 : i < 2 * (k + 1) := by omega
      cases a.getLsbD k <;> cases a.getLsbD (16 + k) <;>
        simp [hlt, hlt2, hne1, BitVec.getLsbD_shiftLeft]
    · by_cases heq0 : i = 2 * k
      · subst heq0
        have hmod : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        cases hb : a.getLsbD k <;> cases a.getLsbD (16 + k) <;>
          simp [hlt, hmod, hdiv, hb, show 2 * k < 2 * (k + 1) by omega,
            show 2 * k < 2 * k + 1 by omega, hi]
      · by_cases heq1 : i = 2 * k + 1
        · subst heq1
          have hdiv : (2 * k + 1) / 2 = k := by omega
          have hsub : 2 * k + 1 - 2 * k = 1 := by omega
          cases a.getLsbD k <;> cases hb : a.getLsbD (16 + k) <;>
            simp [hlt, hdiv, hsub, hb, show 2 * k + 1 < 2 * (k + 1) by omega, hi]
        · have hge : ¬(i < 2 * (k + 1)) := by omega
          have h10 := bv32_one_getLsbD_of_ne_zero (i - 2 * k) (by omega)
          have h11 := bv32_one_getLsbD_of_ne_zero (i - (2 * k + 1)) (by omega)
          cases a.getLsbD k <;> cases a.getLsbD (16 + k) <;>
            simp [hlt, hge, h10, h11, BitVec.getLsbD_shiftLeft]

private theorem qZip32_expr_eq_spec (ea : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qZip32 ea).interp = zip32 ea.interp := by
  dsimp only [qZip32, zip32, Kraken.RISCV.rvZip32, QExpr.interp, QUnop.interp, QBinop.interp]
  generalize ea.interp = a
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi32 : i < 32 := hi
  rw [rvZip32Aux_getLsbD a 16 i (Nat.le_refl 16) hi32]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match i, hi32 with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp
  | _ + 32, hi32 => omega

private theorem rvUnzip32Aux_getLsbD (a : BitVec 32) :
    ∀ (k i : Nat), k ≤ 16 → i < 32 →
      (Kraken.RISCV.rvUnzip32Aux a k).getLsbD i =
        if i < k then a.getLsbD (2 * i)
        else if 16 ≤ i ∧ i < 16 + k then a.getLsbD (2 * (i - 16) + 1)
        else false
  | 0, i, _, _ => by simp [Kraken.RISCV.rvUnzip32Aux]; omega
  | k + 1, i, hk, hi => by
    unfold Kraken.RISCV.rvUnzip32Aux
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, rvUnzip32Aux_getLsbD a k i (by omega) hi]
    have hpow0 := bv32_one_getLsbD_of_ne_zero
    by_cases hlt : i < k
    · cases a.getLsbD (2 * k) <;> cases a.getLsbD (2 * k + 1) <;>
        simp [hlt, show i < k + 1 by omega, show i < 16 + k by omega]
    · by_cases heq0 : i = k
      · subst i
        cases a.getLsbD (2 * k) <;> cases a.getLsbD (2 * k + 1) <;>
          simp [hlt, show k < k + 1 by omega, show ¬(16 ≤ k) by omega,
            show k < 16 + k by omega, hi]
      · by_cases hhi : 16 ≤ i ∧ i < 16 + k
        · cases a.getLsbD (2 * k) <;> cases a.getLsbD (2 * k + 1) <;>
            simp [hlt, show ¬(i < k + 1) by omega, hhi.1, hhi.2, show i < 16 + (k + 1) by omega,
              hpow0 (i - k) (by omega)]
        · by_cases heq1 : i = 16 + k
          · subst i
            cases a.getLsbD (2 * k) <;> cases hb : a.getLsbD (2 * k + 1) <;>
              simp [hlt, hb, show ¬(16 + k < k + 1) by omega, show 16 ≤ 16 + k by omega,
                show 16 + k < 16 + (k + 1) by omega,
                show 16 + k - 16 = k by omega, hi]
          · have h1 := hpow0 (i - k) (by omega)
            by_cases hlt16 : i < 16 + k
            · have hnot16 : ¬(16 ≤ i) := by omega
              cases a.getLsbD (2 * k) <;> cases a.getLsbD (2 * k + 1) <;>
                simp [hlt, hlt16, h1, hnot16, show ¬(i < k + 1) by omega]
            · have h2 := hpow0 (i - (16 + k)) (by omega)
              cases a.getLsbD (2 * k) <;> cases a.getLsbD (2 * k + 1) <;>
                simp [hlt, hlt16, h1, h2, show ¬(i < k + 1) by omega,
                  show ¬(16 ≤ i ∧ i < 16 + (k + 1)) by omega]

private theorem qUnzip32_expr_eq_spec (ea : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qUnzip32 ea).interp = unzip32 ea.interp := by
  dsimp only [qUnzip32, unzip32, Kraken.RISCV.rvUnzip32, QExpr.interp, QUnop.interp, QBinop.interp]
  generalize ea.interp = a
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi32 : i < 32 := hi
  rw [rvUnzip32Aux_getLsbD a 16 i (Nat.le_refl 16) hi32]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match i, hi32 with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp
  | _ + 32, hi32 => omega

private theorem bv32_shl1_eq (a : BitVec 32) : a.extractLsb' 0 31 ++ 0#1 = a <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero]
  by_cases h : i < 1 <;> simp [h, hi, show ¬(i < 1) → i - 1 < 31 by omega]

private theorem bv32_shl2_eq (a : BitVec 32) : a.extractLsb' 0 30 ++ 0#2 = a <<< 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero]
  by_cases h : i < 2 <;> simp [h, hi, show ¬(i < 2) → i - 2 < 30 by omega]

private theorem bv32_shl3_eq (a : BitVec 32) : a.extractLsb' 0 29 ++ 0#3 = a <<< 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero]
  by_cases h : i < 3 <;> simp [h, hi, show ¬(i < 3) → i - 3 < 29 by omega]

private theorem bv32_extract0_setWidth_eq_and1 (x : BitVec 32) :
    (x.extractLsb' 0 1).setWidth 32 = x &&& 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show ¬(i < 1) by omega, bv32_one_getLsbD_of_ne_zero i h0]

private theorem bv32_and31_eq_extract5 (b : BitVec 32) :
    (b &&& 31#32).toNat = (b.extractLsb' 0 5).toNat := by
  have h1 : (b &&& 31#32) = (b.extractLsb' 0 5).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases hi5 : i < 5
    · have h31 : (31#32 : BitVec 32).getLsbD i = true := by
        match i, hi5 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
        | _ + 5, hi5 => omega
      simp [hi5, hi, h31]
    · have h31 : (31#32 : BitVec 32).getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi5, h31]
  rw [h1, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (b.extractLsb' 0 5).isLt (by decide))

private theorem bv5_extract5_setWidth32 (s5 : BitVec 5) :
    (s5.setWidth 32).extractLsb' 0 5 = s5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 32 by omega]

private theorem resize_bool_eq (b : Bool) :
    (BitVec.ofBool b).setWidth 32 = if b then 1#32 else 0#32 := by
  cases b <;> decide

private theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv5_toNat_decomp (sh : BitVec 5) :
    sh.toNat =
      (if sh.getLsbD 4 then 16 else 0) + (if sh.getLsbD 3 then 8 else 0) +
      (if sh.getLsbD 2 then 4 else 0) + (if sh.getLsbD 1 then 2 else 0) +
      (if sh.getLsbD 0 then 1 else 0) := by
  revert sh; decide

private theorem bv5_neg_toNat (sh : BitVec 5) :
    (0#5 - sh).toNat = if sh = 0#5 then 0 else 32 - sh.toNat := by
  revert sh; decide

private theorem bv1_extract0_eq_ofBool {n : Nat} (x : BitVec n) (k : Nat) :
    ((x.extractLsb' k 1 != 0#1) = true) ↔ x.getLsbD k = true := by
  cases h : x.getLsbD k
  · have : x.extractLsb' k 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simp [h]
    simp [this]
  · have : x.extractLsb' k 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simp [h]
    simp [this]

private theorem bv32_getLsbD_of_ge (a : BitVec 32) {k : Nat} (hk : 32 ≤ k) :
    a.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hk))

private theorem funnelStage_getLsbD {m w : Nat} (k : Nat) (c : Bool) (v : BitVec m)
    {j : Nat} (hj : j < w) :
    (if c = true then v.extractLsb' k w else v.extractLsb' 0 w).getLsbD j =
      v.getLsbD ((if c = true then k else 0) + j) := by
  cases c <;> simp [hj]

private theorem funnelShr5_spec (hi lo : BitVec 32) (sh : BitVec 5) :
    let s0 : BitVec 63 := BitVec.cast (by decide) (hi.extractLsb' 0 31 ++ lo)
    let s4 :=
      if (sh.extractLsb' 4 1 != 0#1) = true then s0.extractLsb' 16 47 else s0.extractLsb' 0 47
    let s3 :=
      if (sh.extractLsb' 3 1 != 0#1) = true then s4.extractLsb' 8 39  else s4.extractLsb' 0 39
    let s2 :=
      if (sh.extractLsb' 2 1 != 0#1) = true then s3.extractLsb' 4 35  else s3.extractLsb' 0 35
    let s1 :=
      if (sh.extractLsb' 1 1 != 0#1) = true then s2.extractLsb' 2 33  else s2.extractLsb' 0 33
    (if (sh.extractLsb' 0 1 != 0#1) = true then s1.extractLsb' 1 32 else s1.extractLsb' 0 32) =
      ((hi ++ lo) >>> sh.toNat).extractLsb' 0 32 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  have hsh := bv5_toNat_decomp sh
  rw [funnelStage_getLsbD 1 _ _ hi32]
  rw [funnelStage_getLsbD 2 _ _ (by split <;> omega)]
  rw [funnelStage_getLsbD 4 _ _ (by repeat (first | split | omega))]
  rw [funnelStage_getLsbD 8 _ _ (by repeat (first | split | omega))]
  rw [funnelStage_getLsbD 16 _ _ (by repeat (first | split | omega))]
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi32, decide_true, Bool.true_and, Nat.zero_add,
    bv1_extract0_eq_ofBool]
  have hIdx :
      (if sh.getLsbD 4 = true then 16 else 0) +
      ((if sh.getLsbD 3 = true then 8 else 0) +
      ((if sh.getLsbD 2 = true then 4 else 0) +
      ((if sh.getLsbD 1 = true then 2 else 0) +
      ((if sh.getLsbD 0 = true then 1 else 0) + i)))) = sh.toNat + i := by
    omega
  rw [hIdx]
  by_cases hlt : sh.toNat + i < 32
  · simp [hlt]
  · have hlt31 : sh.toNat + i - 32 < 31 := by have := sh.isLt; omega
    simp [hlt, hlt31]

/-- Exact bit-level denotation of the 5-stage 63→32 funnel right-shifter `qFunnelShr5Body`. -/
theorem qFunnelShr5Body_eq_spec
    (eHi eLo : QExpr QType.interp QType.interpFn (.bits 32))
    (eSh : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qFunnelShr5Body eHi eLo eSh).interp =
      ((eHi.interp ++ eLo.interp) >>> eSh.interp.toNat).extractLsb' 0 32 :=
  funnelShr5_spec eHi.interp eLo.interp eSh.interp

/-- Exact bit-for-bit equivalence of the balanced 3-level `mux4_1` funnel shifter
`qFunnelShr5Mux4` against the original 5-stage `qFunnelShr5Body` (`<= std3`). -/
theorem qFunnelShr5Mux4_eq_body
    (eHi eLo : QExpr QType.interp QType.interpFn (.bits 32))
    (eSh : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qFunnelShr5Mux4 eHi eLo eSh).interp = (qFunnelShr5Body eHi eLo eSh).interp :=
  (qFunnelShr5Mux4_eq_spec eHi eLo eSh).trans (qFunnelShr5Body_eq_spec eHi eLo eSh).symm

private theorem bv5_not_toNat (sh : BitVec 5) : (~~~sh).toNat = 31 - sh.toNat := by
  revert sh; decide

private theorem funnel_sll_not_eq (a : BitVec 32) (sh : BitVec 5) :
    (((0#1 ++ a.extractLsb' 1 31 : BitVec 32) ++
      (a.extractLsb' 0 1 ++ 0#31 : BitVec 32)) >>> (~~~sh).toNat).extractLsb' 0 32 =
      a <<< sh.toNat := by
  rw [bv5_not_toNat]
  have hsh := sh.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases hlt : i < sh.toNat
  · have h1 : 31 - sh.toNat + i < 32 := by omega
    have h2 : 31 - sh.toNat + i < 31 := by omega
    simp [h1, h2, show ¬(sh.toNat ≤ i) by omega]
  · by_cases heq : i = sh.toNat
    · subst heq
      have h1 : 31 - sh.toNat + sh.toNat < 32 := by omega
      have h2 : ¬(31 - sh.toNat + sh.toNat < 31) := by omega
      have h3 : 31 - sh.toNat + sh.toNat - 31 = 0 := by omega
      simp [h1, h2, h3]
    · have h1 : ¬(31 - sh.toNat + i < 32) := by omega
      have h2 : 31 - sh.toNat + i - 32 < 31 := by omega
      have h3 : 1 + (31 - sh.toNat + i - 32) = i - sh.toNat := by omega
      simp [h1, h2, h3, show sh.toNat ≤ i by omega]

private theorem funnel_rol_not_eq (a b : BitVec 32) :
    (((0#1 ++ a.extractLsb' 1 31 : BitVec 32) ++
      (a.extractLsb' 0 1 ++ a.extractLsb' 1 31 : BitVec 32)) >>>
        (~~~b.extractLsb' 0 5).toNat).extractLsb' 0 32 = rol32 a b := by
  rw [rol32_eq_or_shifts]
  generalize b.extractLsb' 0 5 = sh
  rw [bv5_not_toNat]
  have hsh := sh.isLt
  have hneg := bv5_neg_toNat sh
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases hz : sh = 0#5
  · subst hz
    have h0 : (0#5 : BitVec 5).toNat = 0 := rfl
    simp only [h0, Nat.sub_zero, BitVec.sub_zero, Nat.zero_add, Nat.not_lt_zero,
      decide_false, Bool.not_false, Bool.true_and, Bool.or_self]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have h1 : ¬(31 + i < 32) := by omega
      have h2 : 31 + i - 32 < 31 := by omega
      have h3 : 1 + (31 + i - 32) = i := by omega
      simp [h1, h2, h3]
  · rw [hneg]; simp only [hz, ↓reduceIte]
    by_cases hlt : i < sh.toNat
    · have h1 : 31 - sh.toNat + i < 32 := by omega
      have h2 : 31 - sh.toNat + i < 31 := by omega
      have h3 : 1 + (31 - sh.toNat + i) = 32 - sh.toNat + i := by omega
      have hge : ¬(sh.toNat ≤ i) := by omega
      simp [h1, h2, h3, hge]
    · by_cases heq : i = sh.toNat
      · subst heq
        have h1 : 31 - sh.toNat + sh.toNat < 32 := by omega
        have h2 : ¬(31 - sh.toNat + sh.toNat < 31) := by omega
        have h3 : 31 - sh.toNat + sh.toNat - 31 = 0 := by omega
        have hge : 32 - sh.toNat + sh.toNat ≥ 32 := by omega
        simp [h1, h2, h3, bv32_getLsbD_of_ge a hge]
      · have h1 : ¬(31 - sh.toNat + i < 32) := by omega
        have h2 : 31 - sh.toNat + i - 32 < 31 := by omega
        have h3 : 1 + (31 - sh.toNat + i - 32) = i - sh.toNat := by omega
        have hge : 32 - sh.toNat + i ≥ 32 := by omega
        simp [h1, h2, h3, show sh.toNat ≤ i by omega, bv32_getLsbD_of_ge a hge]

private theorem funnel_bitmask_not_eq (sh : BitVec 5) :
    ((2147483648#64 : BitVec 64) >>> (~~~sh).toNat).extractLsb' 0 32 = 1#32 <<< sh.toNat := by
  revert sh; decide

private theorem funnel_srl_eq (a : BitVec 32) (sh : BitVec 5) :
    ((0#32 ++ a) >>> sh.toNat).extractLsb' 0 32 = a >>> sh.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : sh.toNat + i < 32
  · simp [h]
  · simp [h, bv32_getLsbD_of_ge a (k := sh.toNat + i) (by omega)]

private theorem funnel_sra_eq (a : BitVec 32) (sh : BitVec 5) :
    (((if a.getLsbD 31 then 0xFFFFFFFF#32 else 0#32) ++ a) >>> sh.toNat).extractLsb' 0 32 =
      a.sshiftRight sh.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.msb_eq_getLsbD_last, show ¬(32 ≤ i) by omega, decide_false, Bool.not_false,
    Bool.true_and]
  by_cases h : sh.toNat + i < 32
  · simp [h]
  · have hlt32 : sh.toNat + i - 32 < 32 := by have := sh.isLt; omega
    cases hmsb : a.getLsbD 31
    · simp [h]
    · have hff : (0xFFFFFFFF#32 : BitVec 32).getLsbD (sh.toNat + i - 32) = true := by
        rw [show (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 from rfl,
          BitVec.getLsbD_allOnes]; exact decide_eq_true hlt32
      simp [h, hff]

private theorem funnel_ror_eq (a b : BitVec 32) :
    ((a ++ a) >>> (b.extractLsb' 0 5).toNat).extractLsb' 0 32 = ror32 a b := by
  rw [ror32_eq_or_shifts]
  generalize b.extractLsb' 0 5 = sh
  have hneg := bv5_neg_toNat sh
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases hz : sh = 0#5
  · subst hz
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, BitVec.sub_zero, Nat.zero_add, hi, ↓reduceIte,
      Nat.not_lt_zero, decide_false, Bool.not_false, Nat.sub_zero, Bool.true_and, Bool.or_self]
  · rw [hneg]; simp only [hz, ↓reduceIte]
    have hlt5 := sh.isLt
    by_cases h : sh.toNat + i < 32
    · have hge : ¬(32 - sh.toNat ≤ i) := by omega
      simp [h, hge]
    · have hge : 32 - sh.toNat ≤ i := by omega
      have hsub : i - (32 - sh.toNat) = sh.toNat + i - 32 := by omega
      simp [h, hge, hsub, bv32_getLsbD_of_ge a (k := sh.toNat + i) (by omega)]

private theorem bv8_ff_bit (k : Nat) (hk : k < 8) : (0xFF#8 : BitVec 8).getLsbD k = true := by
  rw [show (0xFF#8 : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.getLsbD_allOnes]
  exact decide_eq_true hk

private theorem bv16_ffff_bit (k : Nat) (hk : k < 16) :
    (0xFFFF#16 : BitVec 16).getLsbD k = true := by
  rw [show (0xFFFF#16 : BitVec 16) = BitVec.allOnes 16 from rfl, BitVec.getLsbD_allOnes]
  exact decide_eq_true hk

private theorem bv32_extPack_sextB (a : BitVec 32) :
    ((((if a.getLsbD 7 then 0xFFFF#16 else 0x0000#16) ++
       (if a.getLsbD 7 then 0xFF#8 else 0x00#8)) ++ a.extractLsb' 0 8) : BitVec 32) =
      (a.extractLsb' 0 8).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · cases a.getLsbD 7
      · simp [h8, show i - 8 < 8 by omega]
      · simp [h8, show i - 8 < 8 by omega, bv8_ff_bit (i - 8) (by omega)]
    · cases a.getLsbD 7
      · simp [h8, show ¬(i - 8 < 8) by omega]
      · simp [h8, show ¬(i - 8 < 8) by omega, bv16_ffff_bit (i - 8 - 8) (by omega)]

private theorem bv32_extPack_sextH (a : BitVec 32) :
    ((((if a.getLsbD 15 then 0xFFFF#16 else 0x0000#16) ++ a.extractLsb' 8 8) ++
      a.extractLsb' 0 8) : BitVec 32) = (a.extractLsb' 0 16).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · cases a.getLsbD 15
      · simp [h8, h16, show ¬(i - 8 < 8) by omega]
      · simp [h8, h16, show ¬(i - 8 < 8) by omega, bv16_ffff_bit (i - 8 - 8) (by omega)]

private theorem bv32_extPack_pack (a b : BitVec 32) :
    (((b.extractLsb' 0 16 ++ a.extractLsb' 8 8) ++ a.extractLsb' 0 8) : BitVec 32) =
      b.extractLsb' 0 16 ++ a.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, h16, show ¬(i - 8 < 8) by omega, show i - 8 - 8 = i - 16 by omega]

private theorem bv32_extPack_packh (a b : BitVec 32) :
    (((0#16 ++ b.extractLsb' 0 8) ++ a.extractLsb' 0 8) : BitVec 32) =
      0#16 ++ (b.extractLsb' 0 8 ++ a.extractLsb' 0 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega]
    · simp [h8, h16, show ¬(i - 8 < 8) by omega]

private theorem bv32_narrow6_clz (x : BitVec 32) :
    ((0#26 ++ (clz32 x).extractLsb' 0 6) : BitVec 32) = clz32 x := by
  have hle : (clz32 x).toNat ≤ 32 := by
    unfold clz32 clz32Nat
    have hgo : ∀ k, clz32Nat.go x k ≤ 32 := by
      intro k; induction k with
      | zero => exact Nat.le_refl 32
      | succ k ih => unfold clz32Nat.go; split <;> omega
    have h32 := hgo 32
    rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  omega

private theorem bv32_narrow6_cpop (x : BitVec 32) :
    ((0#26 ++ (cpop32 x).extractLsb' 0 6) : BitVec 32) = cpop32 x := by
  have hle : (cpop32 x).toNat ≤ 32 := by
    unfold cpop32 rvCpop
    have haux : ∀ k, rvCpopAux x k ≤ k := by
      intro k; induction k with
      | zero => exact Nat.le_refl 0
      | succ k ih => unfold rvCpopAux; split <;> omega
    have h32 := haux 32
    rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  omega

private theorem bv32_narrow6_bit (b : Bool) :
    ((0#26 ++ (0#5 ++ BitVec.ofBool b)) : BitVec 32) = (BitVec.ofBool b).setWidth 32 := by
  cases b <;> rfl

private theorem bv32_narrow6_bext (x : BitVec 32) :
    ((0#26 ++ (0#5 ++ x.extractLsb' 0 1)) : BitVec 32) = (x.extractLsb' 0 1).setWidth 32 := by
  generalize x.extractLsb' 0 1 = b; revert b; decide

private theorem bv32_and_allOnes (x : BitVec 32) : (x &&& 0xFFFFFFFF#32) = x := by
  rw [show (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 from rfl]; exact BitVec.and_allOnes

private theorem bv32_and_zero (x : BitVec 32) : (x &&& 0#32) = 0#32 := BitVec.and_zero

private theorem bv32_extract_bit (x : BitVec 32) (k : Nat) :
    x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0; simp

private theorem bv32_and_or_xor (x y : BitVec 32) : ((x &&& y) ||| (x ^^^ y)) = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem bv32_sub_eq_zero (a b : BitVec 32) : (a - b == 0#32) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h
  · have h1 := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using h1
  · subst h; simp

private theorem aluHarvard_core_eq (op : BitVec 6) (a b : BitVec 32) :
    let addLhs : BitVec 32 :=
      if op == 32#6 then a.extractLsb' 0 31 ++ 0#1
      else if op == 33#6 then a.extractLsb' 0 30 ++ 0#2
      else if op == 34#6 then a.extractLsb' 0 29 ++ 0#3
      else a
    let doSub : Bool :=
      op == 8#6 || op == 2#6 || op == 3#6 || op == 27#6 || op == 28#6 || op == 29#6 || op == 30#6
    let sum33 : BitVec 33 :=
      (0#1 ++ addLhs) + (if doSub then 1#1 ++ ~~~b else 0#1 ++ b) + (if doSub then 1#33 else 0#33)
    let addSub32 := sum33.extractLsb' 0 32
    let ltU := sum33.getLsbD 32
    let ltS := if !(a.getLsbD 31 ^^ b.getLsbD 31) then ltU else a.getLsbD 31
    let eqFlag := addSub32 == 0#32
    let sh5 := b.extractLsb' 0 5
    let isBitMask := op == 35#6 || op == 36#6 || op == 37#6
    let isLeft := op == 1#6 || op == 19#6 || isBitMask
    let isRot := op == 19#6 || op == 20#6
    let srcVal := if isBitMask then 1#32 else a
    let funHi : BitVec 32 :=
      if isLeft then (0#1 ++ srcVal.extractLsb' 1 31)
      else if isRot then srcVal
      else if op == 13#6 then (if a.getLsbD 31 then 0xFFFFFFFF#32 else 0#32)
      else 0#32
    let funLo : BitVec 32 :=
      if isLeft then
        (srcVal.extractLsb' 0 1 ++ (if op == 19#6 then srcVal.extractLsb' 1 31 else 0#31))
      else srcVal
    let funSh := if isLeft then ~~~sh5 else sh5
    let funR := ((funHi ++ funLo) >>> funSh.toNat).extractLsb' 0 32
    let selAnd := op == 7#6 || op == 16#6 || op == 36#6 || op == 44#6 || op == 45#6
    let selOr := op == 6#6 || op == 17#6 || op == 35#6
    let selXor := op == 4#6 || op == 18#6 || op == 37#6
    let selLogic := selAnd || selOr || selXor
    let bIsZero := b == 0#32
    let logicB := if isBitMask then funR else b
    let invLogicB := op == 16#6 || op == 17#6 || op == 36#6
    let bInv :=
      if op == 44#6 || op == 45#6 then (if (bIsZero ^^ (op == 45#6)) then 0#32 else 0xFFFFFFFF#32)
      else if invLogicB then ~~~logicB
      else logicB
    let abAnd := a &&& bInv
    let abXor := a ^^^ bInv
    let abXorOut := if op == 18#6 then ~~~abXor else abXor
    let logicRes :=
      (if selAnd || selOr then abAnd else 0#32) |||
      (if selOr || selXor then abXorOut else 0#32)
    let minMaxLt := if op == 27#6 || op == 29#6 then ltS else ltU
    let wantMax := op == 29#6 || op == 30#6
    let minMaxR := if minMaxLt ^^ !wantMax then b else a
    let extPackLo8 := a.extractLsb' 0 8
    let extPackB1 :=
      if op == 23#6 then (if a.getLsbD 7 then 0xFF#8 else 0x00#8)
      else if op == 43#6 then b.extractLsb' 0 8
      else a.extractLsb' 8 8
    let extPackHi16 :=
      if op == 23#6 then (if a.getLsbD 7 then 0xFFFF#16 else 0x0000#16)
      else if op == 24#6 then (if a.getLsbD 15 then 0xFFFF#16 else 0x0000#16)
      else if op == 42#6 then b.extractLsb' 0 16
      else 0#16
    let extPackRes : BitVec 32 := (extPackHi16 ++ extPackB1) ++ extPackLo8
    let ob (k : Nat) := if a.extractLsb' k 8 != 0#8 then 0xFF#8 else 0x00#8
    let clzRes := clz32 (if op == 22#6 then bitrev32 a else a)
    let cpopRes := cpop32 a
    let narrowBit : BitVec 1 :=
      (BitVec.ofBool (op == 2#6) &&& BitVec.ofBool ltS) |||
      (BitVec.ofBool (op == 3#6) &&& BitVec.ofBool ltU) |||
      (BitVec.ofBool (op == 38#6) &&& funR.extractLsb' 0 1)
    let narrow6 : BitVec 6 :=
      (if op == 21#6 || op == 22#6 then clzRes.extractLsb' 0 6 else 0#6) |||
      (if op == 26#6 then cpopRes.extractLsb' 0 6 else 0#6) |||
      (0#5 ++ narrowBit)
    let selShift := op == 1#6 || op == 5#6 || op == 13#6 || op == 19#6 || op == 20#6
    let selMinMax := op == 27#6 || op == 28#6 || op == 29#6 || op == 30#6
    let selExtPack := op == 23#6 || op == 24#6 || op == 42#6 || op == 43#6
    let selNarrow := op == 21#6 || op == 22#6 || op == 26#6 || op == 2#6 || op == 3#6 || op == 38#6
    let selPerm := op == 25#6 || op == 31#6 || op == 39#6 || op == 40#6 || op == 41#6
    let selAddSub := !(selLogic || selShift || selMinMax || selExtPack || selNarrow || selPerm)
    let permRes : BitVec 32 :=
      (if op == 25#6 then
        a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8
       else 0#32) |||
      (if op == 31#6 then ob 24 ++ ob 16 ++ ob 8 ++ ob 0 else 0#32) |||
      (if op == 39#6 then brev8_32 a else 0#32) |||
      (if op == 40#6 then zip32 a else 0#32) |||
      (if op == 41#6 then unzip32 a else 0#32)
    let aluLo32 : BitVec 32 :=
      logicRes |||
      (if selShift then funR else 0#32) |||
      (if selExtPack then extPackRes else 0#32) |||
      permRes |||
      (0#26 ++ narrow6)
    let aluOut : BitVec 32 :=
      if selAddSub then addSub32 else if selMinMax then minMaxR else aluLo32
    aluOut = evalAluHarvard op a b ∧
    (op = 8#6 →
      (BitVec.ofBool ltU ++ BitVec.ofBool ltS) ++ BitVec.ofBool eqFlag =
        (BitVec.ofBool (a.ult b) ++ BitVec.ofBool (a.slt b)) ++ BitVec.ofBool (a == b)) := by
  have ⟨hSub32, hUlt, hSlt⟩ := bv33_sub_flags a b
  have hAdd32 := bv33_add_lo32 a b
  have h1a : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h0o : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have ho0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  by_cases hHi : op.toNat ≥ 46
  · have hNe : ∀ c : BitVec 6, c.toNat < 46 → (op == c) = false := by
      intro c hc; cases heq : (op == c)
      · rfl
      · exfalso; have := congrArg BitVec.toNat (beq_iff_eq.mp heq); omega
    have hBit5 : op.getLsbD 5 = true := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hlt64 := op.isLt; have : op.toNat / 2 ^ 5 = 1 := by omega
      simp [this]
    dsimp only [evalAluHarvard]
    simp only [hBit5, ↓reduceIte,
      hNe 1#6 (by decide), hNe 2#6 (by decide), hNe 3#6 (by decide), hNe 4#6 (by decide),
      hNe 5#6 (by decide), hNe 6#6 (by decide), hNe 7#6 (by decide), hNe 8#6 (by decide),
      hNe 13#6 (by decide), hNe 16#6 (by decide), hNe 17#6 (by decide), hNe 18#6 (by decide),
      hNe 19#6 (by decide), hNe 20#6 (by decide), hNe 21#6 (by decide), hNe 22#6 (by decide),
      hNe 23#6 (by decide), hNe 24#6 (by decide), hNe 25#6 (by decide), hNe 26#6 (by decide),
      hNe 27#6 (by decide), hNe 28#6 (by decide), hNe 29#6 (by decide), hNe 30#6 (by decide),
      hNe 31#6 (by decide), hNe 32#6 (by decide), hNe 33#6 (by decide), hNe 34#6 (by decide),
      hNe 35#6 (by decide), hNe 36#6 (by decide), hNe 37#6 (by decide), hNe 38#6 (by decide),
      hNe 39#6 (by decide), hNe 40#6 (by decide), hNe 41#6 (by decide), hNe 42#6 (by decide),
      hNe 43#6 (by decide), hNe 44#6 (by decide), hNe 45#6 (by decide),
      Bool.false_or, Bool.not_false, Bool.false_eq_true]
    exact ⟨hAdd32, fun h8 => absurd (congrArg BitVec.toNat h8) (by simp; omega)⟩
  · have hOpCases :
        op = 0#6 ∨ op = 1#6 ∨ op = 2#6 ∨ op = 3#6 ∨ op = 4#6 ∨ op = 5#6 ∨ op = 6#6 ∨ op = 7#6 ∨
        op = 8#6 ∨ op = 9#6 ∨ op = 10#6 ∨ op = 11#6 ∨ op = 12#6 ∨ op = 13#6 ∨ op = 14#6 ∨
        op = 15#6 ∨ op = 16#6 ∨ op = 17#6 ∨ op = 18#6 ∨ op = 19#6 ∨ op = 20#6 ∨ op = 21#6 ∨
        op = 22#6 ∨ op = 23#6 ∨ op = 24#6 ∨ op = 25#6 ∨ op = 26#6 ∨ op = 27#6 ∨ op = 28#6 ∨
        op = 29#6 ∨ op = 30#6 ∨ op = 31#6 ∨ op = 32#6 ∨ op = 33#6 ∨ op = 34#6 ∨ op = 35#6 ∨
        op = 36#6 ∨ op = 37#6 ∨ op = 38#6 ∨ op = 39#6 ∨
        op = 40#6 ∨ op = 41#6 ∨ op = 42#6 ∨ op = 43#6 ∨ op = 44#6 ∨ op = 45#6 := by
      have hlt : op.toNat < 46 := by omega
      revert op hlt; decide
    rcases hOpCases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [evalAluHarvard, AluOp.ofBv, AluOp.eval, andn32, orn32, xnor32,
        sextB32, sextH32, rev8_32, orcB32, min32, minu32, max32, maxu32,
        sh1add32, sh2add32, sh3add32, bset32, bclr32, binv32, bext32,
        pack32, packh32, czeroEqz32, czeroNez32]
      simp (config := { ground := true }) only [bv32_and31_eq_extract5,
        Bool.true_or, Bool.false_or, Bool.xor_false, ↓reduceIte,
        show BitVec.ofBool false = 0#1 from rfl, show BitVec.ofBool true = 1#1 from rfl,
        h1a, h0a, h0o, ho0, BitVec.zero_or, BitVec.or_zero]
      constructor
      · first
        | exact hAdd32
        | exact hSub32
        | (rw [bv32_shl1_eq]; exact bv33_add_lo32 (a <<< 1) b)
        | (rw [bv32_shl2_eq]; exact bv33_add_lo32 (a <<< 2) b)
        | (rw [bv32_shl3_eq]; exact bv33_add_lo32 (a <<< 3) b)
        | (rw [bv32_narrow6_bit, hSlt]; done)
        | (rw [bv32_narrow6_bit, hUlt]; done)
        | (rw [bv32_narrow6_clz]; done)
        | (rw [bv32_narrow6_clz]; exact (ctz32_eq_clz32_bitrev a).symm)
        | (rw [bv32_narrow6_cpop]; done)
        | (rw [bv32_extPack_sextB]; done)
        | (rw [bv32_extPack_sextH]; done)
        | (rw [bv32_extPack_pack]; done)
        | (rw [bv32_extPack_packh]; done)
        | (rw [funnel_sll_not_eq]; done)
        | (rw [funnel_bitmask_not_eq]; try exact bv32_and_or_xor _ _; done)
        | (exact bv32_and_or_xor _ _)
        | (rw [funnel_srl_eq]; done)
        | (rw [funnel_sra_eq]; done)
        | (rw [funnel_rol_not_eq]; done)
        | (rw [funnel_ror_eq]; done)
        | (rw [bv32_narrow6_bext, funnel_srl_eq, bv32_extract0_setWidth_eq_and1]; done)
        | (rw [hSlt]; try (cases a.slt b <;> rfl); done)
        | (rw [hUlt]; try (cases a.ult b <;> rfl); done)
        | rfl
        | (by_cases hb : b = 0#32 <;> simp [hb, bv32_and_allOnes])
      · intro h8
        first
        | exact absurd h8 (by decide)
        | (rw [hSlt, hUlt, hSub32, bv32_sub_eq_zero])

/-- Exact combinational equivalence of the shared-adder + single-funnel-shifter `qHarvardAluBody`:
1. `.1` equals `evalAluHarvard op a b` across ALL 64 6-bit opcodes (`RV32I + Zbb + Zba + Zbs +
   Zbkb + Zicond`).
2. When `op = 8#6` (`SUB` / `BRANCH`), `.2` equals `(ltU ++ ltS) ++ eq`! -/
private theorem addLhs_onehot_idle_eq (op : BitVec 6) (a : BitVec 32) :
    ((if (BitVec.ofBool (op == 32#6) != 0#1) = true
      then (a.extractLsb' 0 31 ++ 0#1 : BitVec 32) else 0#32) |||
     (if (BitVec.ofBool (op == 33#6) != 0#1) = true
      then (a.extractLsb' 0 30 ++ 0#2 : BitVec 32) else 0#32) |||
     (if (BitVec.ofBool (op == 34#6) != 0#1) = true
      then (a.extractLsb' 0 29 ++ 0#3 : BitVec 32) else 0#32) |||
     (if ((BitVec.ofBool (((BitVec.ofBool (op == 32#6) ||| BitVec.ofBool (op == 33#6)) |||
           BitVec.ofBool (op == 34#6)) == 0#1)) != 0#1) = true
      then a else 0#32)) =
    (if (op == 32#6) = true then (a.extractLsb' 0 31 ++ 0#1)
     else if (op == 33#6) = true then (a.extractLsb' 0 30 ++ 0#2)
     else if (op == 34#6) = true then (a.extractLsb' 0 29 ++ 0#3)
     else a) := by
  by_cases h32 : op = 32#6
  · subst h32; simp [BitVec.or_zero]
  · by_cases h33 : op = 33#6
    · subst h33; simp [BitVec.or_zero, BitVec.zero_or]
    · by_cases h34 : op = 34#6
      · subst h34; simp [BitVec.or_zero, BitVec.zero_or]
      · have h1 : (op == 32#6) = false := beq_false_of_ne h32
        have h2 : (op == 33#6) = false := beq_false_of_ne h33
        have h3 : (op == 34#6) = false := beq_false_of_ne h34
        simp [h1, h2, h3, BitVec.zero_or]

theorem qHarvardAluBody_eq_spec
    (eOp : QExpr QType.interp QType.interpFn (.bits 6))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qHarvardAluBody eOp eA eB).interp.1 = evalAluHarvard eOp.interp eA.interp eB.interp ∧
    (eOp.interp = 8#6 →
      (qHarvardAluBody eOp eA eB).interp.2 =
        (BitVec.ofBool (eA.interp.ult eB.interp) ++ BitVec.ofBool (eA.interp.slt eB.interp)) ++
        BitVec.ofBool (eA.interp == eB.interp)) := by
  dsimp only [qHarvardAluBody, qHarvardAluSharedBody, qHarvardAluTail, QEExpr.interp]
  rw [qHcAdder36Cin_eq_spec, qClz32Fast_eq_spec, qCpop32Wallace_eq_spec,
    qZip32_expr_eq_spec, qUnzip32_expr_eq_spec,
    qBitrev8_expr_eq_rvBrevByte, qBitrev8_expr_eq_rvBrevByte,
    qBitrev8_expr_eq_rvBrevByte, qBitrev8_expr_eq_rvBrevByte,
    qFunnelShr5Body_eq_spec]
  dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QUnop.interp, QBinop.interp]
  have h1a : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have h0o : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  simp only [show (0#1 != 0#1) = false from rfl,
    show (BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) = 1#1 from rfl,
    Bool.false_eq_true, ↓reduceIte, h1a, h0o, BitVec.zero_or,
    show ∀ x : BitVec 1, (x ||| 0#1) = x by decide,
    bv_cast_eq, bv1_ofBool_or, bv1_ofBool_xor, bv1_ofBool_isZero,
    bv1_ite_ofBool, bv1_ofBool_bne0, bv32_extract31, bv33_extract32,
    bv32_extract_bit _ 7, bv32_extract_bit _ 15,
    rvBrevByte_append_eq_bitrev32]
  have hLhs := addLhs_onehot_idle_eq eOp.interp eA.interp
  simp only [bv1_ofBool_or, bv1_ofBool_isZero, bv1_ofBool_bne0, Bool.or_assoc,
    BitVec.or_assoc] at hLhs ⊢
  rw [hLhs, hc36_lo33_eq]
  have hCore := aluHarvard_core_eq eOp.interp eA.interp eB.interp
  dsimp only [brev8_32, bne] at hCore ⊢
  simp only [Bool.or_assoc, BitVec.or_assoc] at hCore ⊢
  exact hCore

/-- When `mReq = 0` and `negA = 0`, `qHarvardAluSharedBody.1` equals `qHarvardAluBody`
identically for ANY `(mA, mB, mCin)` in `O(1)` without unfolding `qHarvardAluTail` (`<= std3`). -/
theorem qHarvardAluSharedBody_idle_eq_body
    (eOp1 eOp2 : QExpr QType.interp QType.interpFn (.bits 6))
    (eA1 eA2 eB1 eB2 : QExpr QType.interp QType.interpFn (.bits 32))
    (eNegA eMReq : QExpr QType.interp QType.interpFn .bool)
    (eMA eMB : QExpr QType.interp QType.interpFn (.bits 36))
    (eMCin : QExpr QType.interp QType.interpFn .bool)
    (hOp : eOp1.interp = eOp2.interp)
    (hA : eA1.interp = eA2.interp) (hB : eB1.interp = eB2.interp)
    (hNeg : eNegA.interp = 0#1) (hReq : eMReq.interp = 0#1) :
    (qHarvardAluSharedBody eOp1 eA1 eB1 eNegA eMReq eMA eMB eMCin).interp.1 =
      (qHarvardAluBody eOp2 eA2 eB2).interp := by
  dsimp only [qHarvardAluBody, qHarvardAluSharedBody, QEExpr.interp]
  rw [qHcAdder36Cin_eq_spec, qHcAdder36Cin_eq_spec]
  have hTail : ∀ (op1 op2 : BitVec 6) (a1 a2 b1 b2 : BitVec 32) (s1 s2 : BitVec 36),
      op1 = op2 → a1 = a2 → b1 = b2 → s1 = s2 →
      (qHarvardAluTail (.var op1) (.var a1) (.var b1) (.var s1)).interp.1 =
        (QExpr.get (.pairL .hole _)
          (.var (qHarvardAluTail (.var op2) (.var a2) (.var b2) (.var s2)).interp) .tt).interp := by
    intro op1 op2 a1 a2 b1 b2 s1 s2 ho ha hb hs
    subst ho; subst ha; subst hb; subst hs; rfl
  apply hTail _ _ _ _ _ _ _ _ hOp hA hB
  dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
  rw [hOp, hA, hB, hNeg, hReq]
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  simp only [show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    hor0]

/-- Shared `qHcAdder36Cin` busy port (`mReq = 1`): `.2` equals exact
`mA + mB + zeroExtend 36 mCin` (`<= std3`). -/
theorem qHarvardAluSharedBody_mulAdd_exact
    (eOp : QExpr QType.interp QType.interpFn (.bits 6))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32))
    (eNegA eMReq : QExpr QType.interp QType.interpFn .bool)
    (eMA eMB : QExpr QType.interp QType.interpFn (.bits 36))
    (eMCin : QExpr QType.interp QType.interpFn .bool)
    (hReq : eMReq.interp = 1#1) :
    (qHarvardAluSharedBody eOp eA eB eNegA eMReq eMA eMB eMCin).interp.2 =
      eMA.interp + eMB.interp + eMCin.interp.zeroExtend 36 := by
  dsimp only [qHarvardAluSharedBody, qHarvardAluTail, QEExpr.interp]
  rw [qHcAdder36Cin_eq_spec]
  dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QUnop.interp, QBinop.interp]
  rw [hReq]
  rfl

/-- Shared `qHcAdder36Cin` start-cycle `aAbs` negator (`mReq = 0`, `negA = 1`): low 32 bits of `.2`
equal exact `0#32 - a` (`<= std3`). -/
theorem qHarvardAluSharedBody_negA_exact
    (eOp : QExpr QType.interp QType.interpFn (.bits 6))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32))
    (eNegA eMReq : QExpr QType.interp QType.interpFn .bool)
    (eMA eMB : QExpr QType.interp QType.interpFn (.bits 36))
    (eMCin : QExpr QType.interp QType.interpFn .bool)
    (hNeg : eNegA.interp = 1#1) (hReq : eMReq.interp = 0#1) :
    (qHarvardAluSharedBody eOp eA eB eNegA eMReq eMA eMB eMCin).interp.2.extractLsb' 0 32 =
      0#32 - eA.interp := by
  dsimp only [qHarvardAluSharedBody, qHarvardAluTail, QEExpr.interp]
  rw [qHcAdder36Cin_eq_spec]
  dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QUnop.interp, QBinop.interp]
  rw [hNeg, hReq]
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h1o : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  simp only [show (0#1 != 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) = 0#1 from rfl,
    Bool.false_eq_true, ↓reduceIte, hor1, h1o, h0a, BitVec.or_zero, bv_cast_eq,
    show (0#3 ++ 0#33 : BitVec 36) = 0#36 from rfl, BitVec.add_zero,
    show (1#1 : BitVec 1).zeroExtend 36 = BitVec.ofNat 36 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  have ha := eA.interp.isLt
  have hnot : (~~~eA.interp).toNat = 2 ^ 32 - 1 - eA.interp.toNat := BitVec.toNat_not
  have hz : (0#4 ++ ~~~eA.interp : BitVec 36).toNat = (~~~eA.interp).toNat := by
    simp [BitVec.toNat_append]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, hz, hnot, Nat.zero_mod]
  omega

private theorem nat_lt32_cases {i : Nat} (hi : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by
  omega

private theorem bv32_ext_shift (r : BitVec 32) (k : Nat) (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24) :
    ((r >>> k).extractLsb' 0 8 = r.extractLsb' k 8) ∧
    ((r >>> k).extractLsb' 0 16 =
      BitVec.cast (by decide)
        ((if k = 24 then 0#8 else r.extractLsb' (k + 8) 8) ++ r.extractLsb' k 8)) := by
  rcases hk with rfl | rfl | rfl | rfl
  all_goals
    constructor <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases nat_lt32_cases (by omega : i < 32) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | omega
        | (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
             BitVec.getLsbD_ushiftRight]
           try (rw [bv32_getLsbD_of_ge r (by decide)])
           try simp))

private theorem bv8_extract7_ne0 (b : BitVec 8) : (b.extractLsb' 7 1 != 0#1) = b.getLsbD 7 := by
  revert b; decide

private theorem bv32_ext8_sext8 (b : BitVec 8) :
    let e : BitVec 8 := if (b.extractLsb' 7 1 != 0#1) = true then 0xFF#8 else 0x00#8
    ((((e ++ e).cast (Nat.add_comm 8 8) ++ e).cast (Nat.add_comm 16 8) ++ b).cast
      (Nat.add_comm 24 8)) = b.signExtend 32 := by
  revert b; decide

private theorem bv32_ext8_zext8 (b : BitVec 8) :
    ((0#24 ++ b).cast (Nat.add_comm 24 8)) = b.setWidth 32 := by
  revert b; decide

private theorem bv32_ext8_sext16_zero (b : BitVec 8) :
    ((0#24 ++ b).cast (Nat.add_comm 24 8)) =
      ((0#8 ++ b).cast (Nat.add_comm 8 8)).signExtend 32 := by
  revert b; decide

private theorem bv32_ext8_zext16_zero (b : BitVec 8) :
    ((0#24 ++ b).cast (Nat.add_comm 24 8)) =
      ((0#8 ++ b).cast (Nat.add_comm 8 8)).setWidth 32 := by
  revert b; decide

private theorem bv32_ext8_sext16 (hi lo : BitVec 8) :
    let e : BitVec 8 := if (hi.extractLsb' 7 1 != 0#1) = true then 0xFF#8 else 0x00#8
    ((((e ++ e).cast (Nat.add_comm 8 8) ++ hi).cast (Nat.add_comm 16 8) ++ lo).cast
      (Nat.add_comm 24 8)) = ((hi ++ lo).cast (Nat.add_comm 8 8)).signExtend 32 := by
  dsimp only; rw [bv8_extract7_ne0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last, hi32, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega]
    · cases hi.getLsbD 7
      · simp [h8, h16, show ¬(i - 8 < 8) by omega]
      · by_cases h24 : i < 24
        · simp [h8, h16, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
            bv8_ff_bit (i - 8 - 8) (by omega)]
        · simp [h8, h16, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            bv8_ff_bit (i - 8 - 8 - 8) (by omega)]

private theorem bv32_ext8_zext16 (hi lo : BitVec 8) :
    (((0#16 ++ hi).cast (Nat.add_comm 16 8) ++ lo).cast
      (Nat.add_comm 24 8)) = ((hi ++ lo).cast (Nat.add_comm 8 8)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi32, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega]
    · simp [h8, show ¬(i - 8 < 8) by omega, BitVec.getLsbD_of_ge hi (i - 8) (by omega)]

private theorem bv32_cat_16_8_8 (r : BitVec 32) :
    (((r.extractLsb' 16 16 ++ r.extractLsb' 8 8).cast (Nat.add_comm 16 8) ++
      r.extractLsb' 0 8).cast (Nat.add_comm 24 8)) = r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 16 by omega,
        show 16 + (i - 8 - 8) = i by omega]

private theorem extractLoadDataFast_spec (r : BitVec 32) (off : BitVec 2) (f3 : BitVec 3) :
    (qExtractLoadDataFast (var := QType.interp) (fn := QType.interpFn)
      (.const r) (.const off) (.const f3)).interp = extractLoadData r off f3 := by
  dsimp only [qExtractLoadDataFast, extractLoadData, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp]
  have h0 := bv32_ext_shift r 0 (Or.inl rfl)
  have h8 := bv32_ext_shift r 8 (Or.inr (Or.inl rfl))
  have h16 := bv32_ext_shift r 16 (Or.inr (Or.inr (Or.inl rfl)))
  have h24 := bv32_ext_shift r 24 (Or.inr (Or.inr (Or.inr rfl)))
  have hOff : off = 0#2 ∨ off = 1#2 ∨ off = 2#2 ∨ off = 3#2 := by revert off; decide
  have hF3 : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨
             (f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by revert f3; decide
  have h1a : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  rcases hF3 with rfl | rfl | rfl | rfl | hOther
  · rcases hOff with rfl | rfl | rfl | rfl
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h0.1]; exact bv32_ext8_sext8 _
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h8.1]; exact bv32_ext8_sext8 _
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h16.1]; exact bv32_ext8_sext8 _
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h24.1]; exact bv32_ext8_sext8 _
  · rcases hOff with rfl | rfl | rfl | rfl
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h0.2]; exact bv32_ext8_sext16 _ _
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h8.2]; exact bv32_ext8_sext16 _ _
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h16.2]; exact bv32_ext8_sext16 _ _
    · simp (config := { ground := true }) only [h1a, ↓reduceIte]
      rw [h24.2]; exact bv32_ext8_sext16_zero _
  · rcases hOff with rfl | rfl | rfl | rfl
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h0.1]; exact bv32_ext8_zext8 _
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h8.1]; exact bv32_ext8_zext8 _
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h16.1]; exact bv32_ext8_zext8 _
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h24.1]; exact bv32_ext8_zext8 _
  · rcases hOff with rfl | rfl | rfl | rfl
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h0.2]; exact bv32_ext8_zext16 _ _
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h8.2]; exact bv32_ext8_zext16 _ _
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h16.2]; exact bv32_ext8_zext16 _ _
    · simp (config := { ground := true }) only [h0a, ↓reduceIte]
      rw [h24.2]; exact bv32_ext8_zext16_zero _
  · rcases hOther with rfl | rfl | rfl | rfl <;>
    · simp (config := { ground := true }) only [↓reduceIte]; exact bv32_cat_16_8_8 r

/-- Exact denotational equivalence of shifter-free 4:1 byte-mux `qExtractLoadDataFast` against
`Spec.extractLoadData` across ALL `(rdata, off, f3)` (`<= std3`). -/
theorem qExtractLoadDataFast_eq_spec
    (eRdata : QExpr QType.interp QType.interpFn (.bits 32))
    (eOff : QExpr QType.interp QType.interpFn (.bits 2))
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qExtractLoadDataFast eRdata eOff eF3).interp =
      extractLoadData eRdata.interp eOff.interp eF3.interp :=
  extractLoadDataFast_spec eRdata.interp eOff.interp eF3.interp

private theorem alignStoreDataFast_spec (w : BitVec 32) (off : BitVec 2) (f3 : BitVec 3) :
    (qAlignStoreDataFast (var := QType.interp) (fn := QType.interpFn)
      (.const w) (.const off) (.const f3)).interp = alignStoreData w off f3 := by
  have hOff : off = 0#2 ∨ off = 1#2 ∨ off = 2#2 ∨ off = 3#2 := by revert off; decide
  have hF3 : f3 = 0#3 ∨ f3 = 1#3 ∨
             (f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by
    revert f3; decide
  rcases hF3 with rfl | rfl | hOther
  · rcases hOff with rfl | rfl | rfl | rfl
    all_goals
      dsimp only [qAlignStoreDataFast, alignStoreData, QEExpr.interp, QExpr.interp,
        QType.interp, QUnop.interp, QBinop.interp]
      simp (config := { ground := true }) only [↓reduceIte]
      apply Prod.ext
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rcases nat_lt32_cases hi with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
          try simp
      · rfl
  · rcases hOff with rfl | rfl | rfl | rfl
    all_goals
      dsimp only [qAlignStoreDataFast, alignStoreData, QEExpr.interp, QExpr.interp,
        QType.interp, QUnop.interp, QBinop.interp]
      simp (config := { ground := true }) only [↓reduceIte]
      apply Prod.ext
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rcases nat_lt32_cases hi with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
          try simp
      · rfl
  · rcases hOther with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hOff with rfl | rfl | rfl | rfl
    all_goals
      dsimp only [qAlignStoreDataFast, alignStoreData, QEExpr.interp, QExpr.interp,
        QType.interp, QUnop.interp, QBinop.interp]
      simp (config := { ground := true }) only [↓reduceIte]
      apply Prod.ext
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rcases nat_lt32_cases hi with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
          try simp
      · rfl

/-- Exact denotational equivalence of shifter-free 4:1 byte-mux `qAlignStoreDataFast` against
`Spec.alignStoreData` across ALL `(wval, off, f3)` (`<= std3`). -/
theorem qAlignStoreDataFast_eq_spec
    (eWval : QExpr QType.interp QType.interpFn (.bits 32))
    (eOff : QExpr QType.interp QType.interpFn (.bits 2))
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qAlignStoreDataFast eWval eOff eF3).interp =
      alignStoreData eWval.interp eOff.interp eF3.interp :=
  alignStoreDataFast_spec eWval.interp eOff.interp eF3.interp

/-! ## 5. Shared-Adder Core Equivalence & `M8Slim` Port Soundness (`<= std3`) -/

/-- Active-low reset unconditionally clears `qTv0CoreHarvardShared` to `coreHarvardStateReset`. -/
theorem qTv0CoreHarvardShared_reset_clears (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn) (hRst : inp.rstN = 0#1) :
    (qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))).1 = coreHarvardStateReset := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hRst ⊢; subst hRst; rfl

/-- Disabled cycles (`en = 0`, `rstN = 1`) are an exact no-op stutter on `qTv0CoreHarvardShared`. -/
theorem qTv0CoreHarvardShared_stutter_disabled (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 0#1) :
    (qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))).1 = st := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hRst hEn ⊢; subst hRst; subst hEn
  exact bv1_if_or_left halted _ _

/-- Sticky `HALT` is absorbing on `qTv0CoreHarvardShared` regardless of `CoreMulAddIn`. -/
theorem qTv0CoreHarvardShared_halt_absorbing (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    let res := qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))
    let out := Tv0CoreHarvardOut.ofQ res.2.1
    res.1 = st ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
    out.mulDivReq = 0#1 ∧ out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧
    out.isEbreakTrap = 0#1 ∧ out.halted = 1#1 := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hRst hHalt ⊢; subst hRst; subst hHalt
  have hZ : ∀ x y z : BitVec 1, (1#1 &&& (0#1 &&& (x &&& y))) &&& z = 0#1 := by decide
  dsimp only [qTv0CoreHarvardShared, QFns.interp, qTv0CoreHarvardSharedBody, qTv0CoreHarvardCore,
    Tv0CoreHarvardIn.toQ, CoreMulAddIn.toQ, Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype,
    QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  exact ⟨bv1_if_or_right _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, hZ _ _ _, rfl⟩

/-- When `ma.mulAddReq = 1#1`, `qTv0CoreHarvardShared`'s `mulAddSum` port returns exact
`ma.mulAddA + ma.mulAddB + ma.mulAddCin.zeroExtend 36` (`<= std3`). -/
theorem qTv0CoreHarvardShared_mulAddSum_busy (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn) (hReq : ma.mulAddReq = 1#1) :
    (qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))).2.2.1 =
      ma.mulAddA + ma.mulAddB + ma.mulAddCin.zeroExtend 36 := by
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hReq ⊢; subst hReq
  dsimp only [qTv0CoreHarvardShared, QFns.interp, qHarvardAluSharedFnBody,
    qTv0CoreHarvardSharedBody, qTv0CoreHarvardCore,
    CoreMulAddIn.toQ, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  exact qHarvardAluSharedBody_mulAdd_exact _ _ _ _ _ _ _ _ rfl

/-- When `ma.mulAddReq = 0#1` and the instruction is `MUL*`/`DIV*`/`REM*`/`CLMUL*`,
`qTv0CoreHarvardShared`'s `mulAddSum[31:0]` returns exact `0#32 - v1` for `M8Slim`'s `aAbs`
(`<= std3`). -/
theorem qTv0CoreHarvardShared_mulAddSum_start (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn)
    (hNoReq : ma.mulAddReq = 0#1)
    (hOpc : inp.instr.extractLsb' 0 7 = 51#7)
    (hMul : inp.instr.extractLsb' 25 7 = 1#7 ∨
      (inp.instr.extractLsb' 25 7 = 5#7 ∧
       (inp.instr.extractLsb' 12 3 = 1#3 ∨ inp.instr.extractLsb' 12 3 = 3#3))) :
    (qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))).2.2.1.extractLsb' 0 32 =
      0#32 - readRegBio24 st inp.bioIn inp.cycleCnt
        (inp.instr.extractLsb' 15 5) := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hNoReq hOpc hMul ⊢; subst hNoReq
  dsimp only [qTv0CoreHarvardShared, QFns.interp, qHarvardAluSharedFnBody,
    qTv0CoreHarvardSharedBody, qTv0CoreHarvardCore,
    Tv0CoreHarvardIn.toQ, CoreMulAddIn.toQ, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  have hNeg : (BitVec.ofBool (instr.extractLsb' 0 7 == 51#7) &&&
      (BitVec.ofBool (instr.extractLsb' 25 7 == 1#7) |||
       (BitVec.ofBool (instr.extractLsb' 25 7 == 5#7) &&&
        (BitVec.ofBool (instr.extractLsb' 12 3 == 1#3) |||
         BitVec.ofBool (instr.extractLsb' 12 3 == 3#3))))) = 1#1 := by
    rw [hOpc]
    rcases hMul with h1 | ⟨h5, h3 | h3⟩
    · simp [h1]
    · simp [h5, h3]
    · simp [h5, h3]
  rw [qHarvardAluSharedBody_negA_exact _ _ _ _ _ _ _ _ (by
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt]; exact hNeg) rfl]
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
  rw [qReadRegBioOneHot24_eq_spec]
  rfl

/-- When the instruction is `MUL*`/`DIV*`/`REM*`/`CLMUL*`, `qTv0CoreHarvardShared`'s shared
`effAddr` port (`res.2.2.2.2.1`) returns exact `0#32 - v2` for `M8Slim`'s `bAbs`, eliminating
`qFastMulDiv8SlimPost`'s standalone 32-bit subtractor (`<= std3`). -/
theorem qTv0CoreHarvardShared_mulNegB_start (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn)
    (hOpc : inp.instr.extractLsb' 0 7 = 51#7)
    (hMul : inp.instr.extractLsb' 25 7 = 1#7 ∨
      (inp.instr.extractLsb' 25 7 = 5#7 ∧
       (inp.instr.extractLsb' 12 3 = 1#3 ∨ inp.instr.extractLsb' 12 3 = 3#3))) :
    (qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))).2.2.2.2.1 =
      0#32 - readRegBio24 st inp.bioIn inp.cycleCnt
        (inp.instr.extractLsb' 20 5) := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hOpc hMul ⊢
  dsimp only [qTv0CoreHarvardShared, QFns.interp, qHarvardAluSharedFnBody,
    qTv0CoreHarvardSharedBody, qTv0CoreHarvardCore,
    Tv0CoreHarvardIn.toQ, CoreMulAddIn.toQ, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  have hNeg : (BitVec.ofBool (instr.extractLsb' 0 7 == 51#7) &&&
      (BitVec.ofBool (instr.extractLsb' 25 7 == 1#7) |||
       (BitVec.ofBool (instr.extractLsb' 25 7 == 5#7) &&&
        (BitVec.ofBool (instr.extractLsb' 12 3 == 1#3) |||
         BitVec.ofBool (instr.extractLsb' 12 3 == 3#3))))) = 1#1 := by
    rw [hOpc]
    rcases hMul with h1 | ⟨h5, h3 | h3⟩
    · simp [h1]
    · simp [h5, h3]
    · simp [h5, h3]
  rw [qHcAdder32_eq_spec]
  dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [hNeg, show (1#1 != 0#1) = true from rfl, ↓reduceIte, qReadRegBioOneHot24_eq_spec]
  have hNotAdd1 : ∀ x : BitVec 32, ~~~x + 1#32 = 0#32 - x := by
    intro x
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := x.isLt; omega
  exact hNotAdd1 _

set_option maxHeartbeats 600000 in
private theorem qTv0CoreHarvardCore_alu_congr
    (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (mA mB : BitVec 36) (mCin : BitVec 1)
    (gS : QType.interpFn
      (.pair (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
             (.pair .bool (.pair .bool (.pair (.bits 36) (.pair (.bits 36) .bool)))))
      (.pair (.pair (.bits 32) (.bits 3)) (.bits 36)))
    (gB : QType.interpFn (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
      (.pair (.bits 32) (.bits 3)))
    (hSame : ∀ op a b, (gS ((op, (a, b)), (0#1, (0#1, (mA, (mB, mCin)))))).1 = gB (op, (a, b))) :
    let rS := (qTv0CoreHarvardSharedBody
      (st, (inp.toQ, (CoreMulAddIn.mk 0#1 mA mB mCin).toQ)) gS).interp
    (rS.1, rS.2.1) = (qTv0CoreHarvardBody (st, inp.toQ) gB).interp := by
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only [qTv0CoreHarvardSharedBody, qTv0CoreHarvardBody, qTv0CoreHarvardCore,
    Tv0CoreHarvardIn.toQ, CoreMulAddIn.toQ, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  by_cases hMul :
      (BitVec.ofBool (instr.extractLsb' 0 7 == 51#7) &&&
       (BitVec.ofBool (instr.extractLsb' 25 7 == 1#7) |||
        (BitVec.ofBool (instr.extractLsb' 25 7 == 5#7) &&&
         (BitVec.ofBool (instr.extractLsb' 12 3 == 1#3) |||
          BitVec.ofBool (instr.extractLsb' 12 3 == 3#3))))) = 1#1
  · have hOpc : instr.extractLsb' 0 7 = 51#7 := by
      cases h51 : (instr.extractLsb' 0 7 == 51#7)
      · rw [h51] at hMul
        have h0 : ∀ x : BitVec 1, (BitVec.ofBool false &&& x) = 0#1 := by decide
        rw [h0] at hMul; cases hMul
      · exact beq_iff_eq.mp h51
    have hF7 : instr.extractLsb' 25 7 = 1#7 ∨
        (instr.extractLsb' 25 7 = 5#7 ∧
         (instr.extractLsb' 12 3 = 1#3 ∨ instr.extractLsb' 12 3 = 3#3)) := by
      rw [hOpc] at hMul
      cases h1 : (instr.extractLsb' 25 7 == 1#7)
      · cases h5 : (instr.extractLsb' 25 7 == 5#7)
        · simp [h1, h5] at hMul
        · cases hf1 : (instr.extractLsb' 12 3 == 1#3)
          · cases hf3 : (instr.extractLsb' 12 3 == 3#3)
            · simp [h1, h5, hf1, hf3] at hMul
            · exact Or.inr ⟨beq_iff_eq.mp h5, Or.inr (beq_iff_eq.mp hf3)⟩
          · exact Or.inr ⟨beq_iff_eq.mp h5, Or.inl (beq_iff_eq.mp hf1)⟩
      · exact Or.inl (beq_iff_eq.mp h1)
    have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
    have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
    have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
    have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
    have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
    have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
    generalize (qReadRegBioOneHot24 _ _ _ _ _ _ _).interp = v1
    generalize (qReadRegBioOneHot24 _ _ _ _ _ _ _).interp = v2
    generalize (qHcAdder32 _ _).interp = effA1
    generalize (qHcAdder32 _ _).interp = effA2
    generalize (qExtractLoadDataFast _ _ _).interp = ldV
    generalize (qAlignStoreDataFast _ _ _).interp = stP
    rw [hOpc]
    rcases hF7 with h1 | ⟨h5, hf3 | hf3⟩
    · rw [h1]
      simp (config := { ground := true }) only [h0and, hand0, h1and, h0or, hor0, ↓reduceIte]
      generalize ((qIsLegalRegFast _).interp &&&
        ((qIsLegalRegFast _).interp &&& (qIsLegalRegFast _).interp)) = okM
      cases hOk1 : (okM != 0#1)
      · have hOkZ : okM = 0#1 := by revert okM hOk1; decide
        subst hOkZ
        simp (config := { ground := true }) only [h0and, hand0, hor0, ↓reduceIte]
      · simp (config := { ground := true }) only [↓reduceIte]
    · rw [h5, hf3]
      simp (config := { ground := true }) only [h0and, hand0, h1and, h0or, hor0, h1or, ↓reduceIte]
      generalize ((qIsLegalRegFast _).interp &&&
        ((qIsLegalRegFast _).interp &&& (qIsLegalRegFast _).interp)) = okM
      cases hOk1 : (okM != 0#1)
      · have hOkZ : okM = 0#1 := by revert okM hOk1; decide
        subst hOkZ
        simp (config := { ground := true }) only [h0and, hand0, hor0, ↓reduceIte]
      · simp (config := { ground := true }) only [↓reduceIte]
    · rw [h5, hf3]
      simp (config := { ground := true }) only [h0and, hand0, h1and, h0or, hor0, ↓reduceIte]
      generalize ((qIsLegalRegFast _).interp &&&
        ((qIsLegalRegFast _).interp &&& (qIsLegalRegFast _).interp)) = okM
      cases hOk1 : (okM != 0#1)
      · have hOkZ : okM = 0#1 := by revert okM hOk1; decide
        subst hOkZ
        simp (config := { ground := true }) only [h0and, hand0, hor0, ↓reduceIte]
      · simp (config := { ground := true }) only [↓reduceIte]
  · have hNeg0 :
        (BitVec.ofBool (instr.extractLsb' 0 7 == 51#7) &&&
         (BitVec.ofBool (instr.extractLsb' 25 7 == 1#7) |||
          (BitVec.ofBool (instr.extractLsb' 25 7 == 5#7) &&&
           (BitVec.ofBool (instr.extractLsb' 12 3 == 1#3) |||
            BitVec.ofBool (instr.extractLsb' 12 3 == 3#3))))) = 0#1 := by
      generalize (BitVec.ofBool (instr.extractLsb' 0 7 == 51#7) &&&
        (BitVec.ofBool (instr.extractLsb' 25 7 == 1#7) |||
         (BitVec.ofBool (instr.extractLsb' 25 7 == 5#7) &&&
          (BitVec.ofBool (instr.extractLsb' 12 3 == 1#3) |||
           BitVec.ofBool (instr.extractLsb' 12 3 == 3#3))))) = b at hMul ⊢
      revert b hMul; decide
    rw [hNeg0]
    simp only [show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    generalize (qReadRegBioOneHot24 _ _ _ _ _ _ _).interp = v1
    generalize (qReadRegBioOneHot24 _ _ _ _ _ _ _).interp = v2
    generalize (qHcAdder32 _ _).interp = effA
    generalize (qExtractLoadDataFast _ _ _).interp = ldV
    generalize (qAlignStoreDataFast _ _ _).interp = stP
    simp only [hSame]
    rfl

/-- Exact bit-for-bit core equivalence (`<= std3`): whenever `ma.mulAddReq = 0#1`,
`qTv0CoreHarvardShared` produces the EXACT same next state and ALL 25 `Tv0CoreHarvardOut` signals
as standalone `qTv0CoreHarvard` across ALL instructions, states, and inputs! -/
theorem qTv0CoreHarvardShared_eq_base (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn) (hNoReq : ma.mulAddReq = 0#1) :
    let res := qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))
    (res.1, res.2.1) = qTv0CoreHarvard.interp (st, inp.toQ) := by
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hNoReq ⊢; subst hNoReq
  dsimp only [qTv0CoreHarvardShared, qTv0CoreHarvard, QFns.interp]
  exact qTv0CoreHarvardCore_alu_congr st inp mA mB mCin
    (fun ai => (qHarvardAluSharedFnBody ai).interp)
    (fun ai => (qHarvardAluFnBody ai).interp)
    (fun op a b => by
      dsimp only [qHarvardAluSharedFnBody, qHarvardAluFnBody]
      exact qHarvardAluSharedBody_idle_eq_body _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)

set_option maxHeartbeats 600000 in
private theorem qTv0CoreHarvardCore_mulDone_congr
    (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (mA mB : BitVec 36) (mCin : BitVec 1)
    (gS : QType.interpFn
      (.pair (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
             (.pair .bool (.pair .bool (.pair (.bits 36) (.pair (.bits 36) .bool)))))
      (.pair (.pair (.bits 32) (.bits 3)) (.bits 36)))
    (gB : QType.interpFn (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
      (.pair (.bits 32) (.bits 3)))
    (hSum : ∀ op a b nA,
      (gS ((op, (a, b)), (nA, (1#1, (mA, (mB, mCin)))))).2 = mA + mB + mCin.zeroExtend 36)
    (hOpc : inp.instr.extractLsb' 0 7 = 51#7)
    (hMul : inp.instr.extractLsb' 25 7 = 1#7 ∨
      (inp.instr.extractLsb' 25 7 = 5#7 ∧
       (inp.instr.extractLsb' 12 3 = 1#3 ∨ inp.instr.extractLsb' 12 3 = 3#3))) :
    let sum32 := (mA + mB + mCin.zeroExtend 36).extractLsb' 0 32
    let rS := (qTv0CoreHarvardSharedBody
      (st, (inp.toQ, (CoreMulAddIn.mk 1#1 mA mB mCin).toQ)) gS).interp
    (rS.1, rS.2.1) =
      (qTv0CoreHarvardBody (st, ({ inp with mulDivResult := sum32 }).toQ) gB).interp := by
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hOpc hMul ⊢
  dsimp only [qTv0CoreHarvardSharedBody, qTv0CoreHarvardBody, qTv0CoreHarvardCore,
    Tv0CoreHarvardIn.toQ, CoreMulAddIn.toQ, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  simp only [hSum, show (1#1 != 0#1) = true from rfl, ↓reduceIte, qReadRegBioOneHot24_eq_spec]
  generalize (qHcAdder32 _ _).interp = effA1
  generalize (qHcAdder32 _ _).interp = effA2
  generalize (qExtractLoadDataFast _ _ _).interp = ldV1
  generalize (qExtractLoadDataFast _ _ _).interp = ldV2
  generalize (qAlignStoreDataFast _ _ _).interp = stP1
  generalize (qAlignStoreDataFast _ _ _).interp = stP2
  rw [hOpc]
  rcases hMul with h1 | ⟨h5, hf3 | hf3⟩
  · rw [h1]
    simp (config := { ground := true }) only [h0and, hand0, h1and, h0or, hor0, ↓reduceIte]
    generalize ((qIsLegalRegFast _).interp &&&
      ((qIsLegalRegFast _).interp &&& (qIsLegalRegFast _).interp)) = okM
    cases hOk1 : (okM != 0#1)
    · have hOkZ : okM = 0#1 := by revert okM hOk1; decide
      subst hOkZ
      simp (config := { ground := true }) only [h0and, hand0, hor0, ↓reduceIte]; rfl
    · have hOkOne : okM = 1#1 := by revert okM hOk1; decide
      subst hOkOne
      simp (config := { ground := true }) only [↓reduceIte]; rfl
  · rw [h5, hf3]
    simp (config := { ground := true }) only [h0and, hand0, h1and, h0or, hor0, h1or, ↓reduceIte]
    generalize ((qIsLegalRegFast _).interp &&&
      ((qIsLegalRegFast _).interp &&& (qIsLegalRegFast _).interp)) = okM
    cases hOk1 : (okM != 0#1)
    · have hOkZ : okM = 0#1 := by revert okM hOk1; decide
      subst hOkZ
      simp (config := { ground := true }) only [h0and, hand0, hor0, ↓reduceIte]; rfl
    · have hOkOne : okM = 1#1 := by revert okM hOk1; decide
      subst hOkOne
      simp (config := { ground := true }) only [↓reduceIte]; rfl
  · rw [h5, hf3]
    simp (config := { ground := true }) only [h0and, hand0, h1and, h0or, hor0, ↓reduceIte]
    generalize ((qIsLegalRegFast _).interp &&&
      ((qIsLegalRegFast _).interp &&& (qIsLegalRegFast _).interp)) = okM
    cases hOk1 : (okM != 0#1)
    · have hOkZ : okM = 0#1 := by revert okM hOk1; decide
      subst hOkZ
      simp (config := { ground := true }) only [h0and, hand0, hor0, ↓reduceIte]; rfl
    · have hOkOne : okM = 1#1 := by revert okM hOk1; decide
      subst hOkOne
      simp (config := { ground := true }) only [↓reduceIte]; rfl

/-- **Pass-5 Folded Done-Cycle Sign-Restoration Commit Theorem (`<= std3`):**
When `ma.mulAddReq = 1#1` and the instruction is `MUL*`/`DIV*`/`REM*`/`CLMUL*`,
`qTv0CoreHarvardShared` routes `mulAddSum[31:0]` directly into `wbVal` so its next state and ALL 25
`Tv0CoreHarvardOut` signals match standalone `qTv0CoreHarvard` receiving
`mulDivResult := (ma.mulAddA + ma.mulAddB + ma.mulAddCin.zeroExtend 36)[31:0]`! -/
theorem qTv0CoreHarvardShared_mulDone_eq (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn) (ma : CoreMulAddIn)
    (hReq : ma.mulAddReq = 1#1)
    (hOpc : inp.instr.extractLsb' 0 7 = 51#7)
    (hMul : inp.instr.extractLsb' 25 7 = 1#7 ∨
      (inp.instr.extractLsb' 25 7 = 5#7 ∧
       (inp.instr.extractLsb' 12 3 = 1#3 ∨ inp.instr.extractLsb' 12 3 = 3#3))) :
    let sum32 := (ma.mulAddA + ma.mulAddB + ma.mulAddCin.zeroExtend 36).extractLsb' 0 32
    let res := qTv0CoreHarvardShared.interp (st, (inp.toQ, ma.toQ))
    (res.1, res.2.1) = qTv0CoreHarvard.interp (st, ({ inp with mulDivResult := sum32 }).toQ) := by
  rcases ma with ⟨mReq, mA, mB, mCin⟩
  dsimp only at hReq ⊢; subst hReq
  dsimp only [qTv0CoreHarvardShared, qTv0CoreHarvard, QFns.interp]
  exact qTv0CoreHarvardCore_mulDone_congr st inp mA mB mCin
    (fun ai => (qHarvardAluSharedFnBody ai).interp)
    (fun ai => (qHarvardAluFnBody ai).interp)
    (fun op a b nA => by
      dsimp only [qHarvardAluSharedFnBody]
      exact qHarvardAluSharedBody_mulAdd_exact _ _ _ _ _ _ _ _ rfl)
    hOpc hMul

#assert_std3 qTv0CoreHarvard_reset_clears
#assert_std3 qTv0CoreHarvard_stutter_disabled
#assert_std3 qTv0CoreHarvard_halt_absorbing
#assert_std3 qCpop32Body_eq_spec
#assert_std3 qFunnelShr5Body_eq_spec
#assert_std3 qFunnelShr5Mux4_eq_body
#assert_std3 qHarvardAluBody_eq_spec
#assert_std3 qHarvardAluSharedBody_idle_eq_body
#assert_std3 qHarvardAluSharedBody_mulAdd_exact
#assert_std3 qHarvardAluSharedBody_negA_exact
#assert_std3 qExtractLoadDataFast_eq_spec
#assert_std3 qAlignStoreDataFast_eq_spec
#assert_std3 qTv0CoreHarvardShared_reset_clears
#assert_std3 qTv0CoreHarvardShared_stutter_disabled
#assert_std3 qTv0CoreHarvardShared_halt_absorbing
#assert_std3 qTv0CoreHarvardShared_mulAddSum_busy
#assert_std3 qTv0CoreHarvardShared_mulAddSum_start
#assert_std3 qTv0CoreHarvardShared_mulNegB_start
#assert_std3 qTv0CoreHarvardShared_eq_base
#assert_std3 qTv0CoreHarvardShared_mulDone_eq

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
