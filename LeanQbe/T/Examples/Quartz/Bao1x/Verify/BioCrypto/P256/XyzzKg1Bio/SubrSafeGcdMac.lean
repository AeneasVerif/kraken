/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrUtil
import Kraken.RISCV.Regs

/-!
# SafeGCD Stack Helpers & 64-Bit Signed MAC Subroutines (`0x9d6..0xa08`)

Shared foundation for `SubrSafeGcdFg` and `SubrSafeGcdDe`:
1. Stack-slot addressing helpers (`stackAddr`, `stackAddr_toNat`, `stackAddr_bounds`) and
   multi-limb signed/unsigned stack evaluation (`evalSignedStack`, `evalWords32_lt_pow`).
2. Exact 64-bit signed MAC arithmetic (`mul_mulhsu_exact`, `mul_mulh_exact`, `sgMacAcc_exact`,
   `sgMac_unsigned_range`, `sgMac_signed_range`).
3. Exact `CtReach` specifications for **`.Lsg_mac_acc` (`0x9ea..0xa08`, 12 steps)** and
   **`.Lsg_mac_step` (`0x9d6..0xa08`, 18 steps)**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Stack Slot Addressing & Multi-Limb Signed Evaluation -/

/-- Byte address of stack word slot `i` (`0x0efc + 4 * i`). -/
noncomputable def sgSlotAddr (i : Nat) : BitVec 32 :=
  0x0efc#32 + BitVec.ofNat 32 (4 * i)

theorem sgSlotAddr_toNat {i : Nat} (hi : i < 65) :
    (sgSlotAddr i).toNat = 0x0efc + 4 * i := by
  unfold sgSlotAddr
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sgSlotAddr_bounds {i : Nat} (hi : i < 65) :
    0x0efc ≤ (sgSlotAddr i).toNat ∧ (sgSlotAddr i).toNat < 0x1000 ∧ (sgSlotAddr i).toNat % 4 = 0 :=
      by
  rw [sgSlotAddr_toNat hi]
  omega

theorem sgSlotAddr_add4 (i : Nat) : sgSlotAddr i + 4#32 = sgSlotAddr (i + 1) :=
  bv32_add4_slot i

theorem sgSlotAddr_fin {i : Nat} (hi : i < 65) (h : ((sgSlotAddr i).toNat - 0x0efc) / 4 < 65) :
    (⟨((sgSlotAddr i).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨i, hi⟩ := by
  apply Fin.ext
  dsimp only
  have := sgSlotAddr_toNat hi
  omega

theorem evalWords32_lt_pow (ws : List (BitVec 32)) :
    evalWords32 ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => decide
  | cons w rest ih =>
    simp only [evalWords32_cons, List.length_cons]
    have hpow : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add]
    have hw := w.isLt
    rw [hpow]
    have hmul : 2 ^ 32 * evalWords32 rest + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * rest.length) := by
      have := Nat.mul_le_mul_left (2 ^ 32) (Nat.succ_le_of_lt ih)
      simpa [Nat.mul_succ] using this
    omega

theorem stackSlice_congr_eq {st₁ st₂ : Fin 65 → BitVec 32} {base n : Nat} (h : base + n ≤ 65)
    (heq : ∀ i : Nat, (hi : i < n) → st₁ ⟨base + i, by omega⟩ = st₂ ⟨base + i, by omega⟩) :
    stackSlice st₁ base n h = stackSlice st₂ base n h := by
  apply List.ext_getElem (by simp [stackSlice_length])
  intro i hi _
  rw [stackSlice_length] at hi
  rw [stackSlice_getElem _ _ _ _ hi, stackSlice_getElem _ _ _ _ hi]
  exact heq i hi

theorem stackSlice_congr_len {st : Fin 65 → BitVec 32} {base n₁ n₂ : Nat}
    (h₁ : base + n₁ ≤ 65) (h₂ : base + n₂ ≤ 65) (heq : n₁ = n₂) :
    stackSlice st base n₁ h₁ = stackSlice st base n₂ h₂ := by
  subst heq
  rfl

theorem stackSlice_congr_base {st : Fin 65 → BitVec 32} {b₁ b₂ n : Nat}
    (h₁ : b₁ + n ≤ 65) (h₂ : b₂ + n ≤ 65) (heq : b₁ = b₂) :
    stackSlice st b₁ n h₁ = stackSlice st b₂ n h₂ := by
  subst heq
  rfl

/-- Signed little-endian radix-`2^32` evaluation of `n + 1` stack words starting at `base`:
low `n` limbs unsigned, top limb `base + n` two's-complement signed. -/
noncomputable def evalSignedStack (st : Fin 65 → BitVec 32) (base n : Nat)
    (h : base + n < 65) : Int :=
  (evalWords32 (stackSlice st base n (by omega)) : Int) +
    (2 ^ (32 * n) : Int) * (st ⟨base + n, h⟩).toInt

theorem evalSignedStack_congr {st₁ st₂ : Fin 65 → BitVec 32} {base n : Nat} (h : base + n < 65)
    (heq : ∀ i : Nat, (hi : i ≤ n) → st₁ ⟨base + i, by omega⟩ = st₂ ⟨base + i, by omega⟩) :
    evalSignedStack st₁ base n h = evalSignedStack st₂ base n h := by
  unfold evalSignedStack
  rw [stackSlice_congr_eq (by omega) (fun i hi => heq i (by omega)), heq n (Nat.le_refl n)]

theorem evalSignedStack_top_sign {st : Fin 65 → BitVec 32} {base n : Nat} (h : base + n < 65) :
    ((st ⟨base + n, h⟩).ushiftRight 31) =
      if evalSignedStack st base n h < 0 then 1#32 else 0#32 := by
  have hlo0 : (0 : Int) ≤ (evalWords32 (stackSlice st base n (by omega)) : Int) :=
    Int.natCast_nonneg _
  have hloLt : (evalWords32 (stackSlice st base n (by omega)) : Int) < (2 ^ (32 * n) : Int) := by
    have hlt := evalWords32_lt_pow (stackSlice st base n (by omega))
    rw [stackSlice_length] at hlt
    exact_mod_cast hlt
  have hpow : (0 : Int) < (2 ^ (32 * n) : Int) := Int.pow_pos (by decide)
  have hneg : evalSignedStack st base n h < 0 ↔ (st ⟨base + n, h⟩).toInt < 0 := by
    unfold evalSignedStack
    constructor
    · intro hl
      exact Classical.byContradiction fun hge => by
        have hge' : 0 ≤ (st ⟨base + n, h⟩).toInt := by omega
        have hmul : 0 ≤ (2 ^ (32 * n) : Int) * (st ⟨base + n, h⟩).toInt :=
          Int.mul_nonneg (by omega) hge'
        omega
    · intro hlt
      have hle : (st ⟨base + n, h⟩).toInt ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ 2 ^ (32 * n))
      omega
  have hbit : ((st ⟨base + n, h⟩).ushiftRight 31) =
      if (st ⟨base + n, h⟩).toInt < 0 then 1#32 else 0#32 := by
    generalize st ⟨base + n, h⟩ = w
    have hlt := w.isLt
    have hti := w.toInt_eq_toNat_cond
    apply BitVec.eq_of_toNat_eq
    have hsh : (w.ushiftRight 31).toNat = w.toNat / 2 ^ 31 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    by_cases hsign : w.toInt < 0
    · simp only [hsign, ↓reduceIte, hsh, BitVec.toNat_ofNat]
      omega
    · simp only [hsign, ↓reduceIte, hsh, BitVec.toNat_ofNat]
      omega
  rw [hbit]
  by_cases h1 : (st ⟨base + n, h⟩).toInt < 0
  · have h2 : evalSignedStack st base n h < 0 := hneg.mpr h1
    simp [h1, h2]
  · have h2 : ¬ evalSignedStack st base n h < 0 := fun hx => h1 (hneg.mp hx)
    simp [h1, h2]

/-! ## 2. Exact 64-Bit Signed MAC Arithmetic (`mul`/`mulh`/`mulhsu` + `.Lsg_mac_acc`) -/

private theorem bv64_split_signed (w : BitVec 64) :
    ((w.extractLsb' 0 32).toNat : Int) + (2 ^ 32 : Int) * (w.extractLsb' 32 32).toInt = w.toInt :=
      by
  have hw := w.isLt
  have hlo : (w.extractLsb' 0 32).toNat = w.toNat % 2 ^ 32 := by
    simp [BitVec.extractLsb']
  have hhiN : (w.extractLsb' 32 32).toNat = w.toNat / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hhiI := (w.extractLsb' 32 32).toInt_eq_toNat_cond
  have hwI := w.toInt_eq_toNat_cond
  omega

private theorem signExtend64_toNat_mod32 (u : BitVec 32) :
    (u.signExtend 64).toNat % 2 ^ 32 = u.toNat := by
  have hse : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have h1 := (u.signExtend 64).toInt_eq_toNat_cond
  have h2 := u.toInt_eq_toNat_cond
  have h3 := (u.signExtend 64).isLt
  have h4 := u.isLt
  omega

/-- Exact 64-bit `mul` + `mulhsu` product identity for signed `u` and unsigned `x`. -/
theorem mul_mulhsu_exact (u x : BitVec 32) :
    ((u * x).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * x.zeroExtend 64)).toInt =
      u.toInt * (x.toNat : Int) := by
  let w : BitVec 64 := u.signExtend 64 * x.zeroExtend 64
  have hsp := bv64_split_signed w
  have hlo : w.extractLsb' 0 32 = u * x := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hze : (x.zeroExtend 64).toNat = x.toNat := by
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
    simp only [w, BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_mul,
      hze]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod, signExtend64_toNat_mod32 u,
      Nat.mod_eq_of_lt hx]
  have hwI : w.toInt = u.toInt * (x.toNat : Int) := by
    have hse : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hze : (x.zeroExtend 64).toInt = (x.toNat : Int) := by
      have hx := x.isLt
      have h1 : (x.zeroExtend 64).toNat = x.toNat := by
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
      rw [BitVec.toInt_eq_toNat_cond, h1]
      omega
    have hloB : -(2 ^ 63 : Int) ≤ u.toInt * (x.toNat : Int) := by
      have hu1 := u.le_toInt
      have hx := x.isLt
      have h1 := Int.mul_le_mul_of_nonneg_right hu1 (Int.natCast_nonneg x.toNat)
      have h2 := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 31 : Int) ≤ 0)
        (by omega : (x.toNat : Int) ≤ 2 ^ 32)
      omega
    have hhiB : u.toInt * (x.toNat : Int) < (2 ^ 63 : Int) := by
      have hu2 := u.toInt_lt
      have hx := x.isLt
      have h1 := Int.mul_le_mul_of_nonneg_right (show u.toInt ≤ 2 ^ 31 - 1 by omega)
        (Int.natCast_nonneg x.toNat)
      have h2 := Int.mul_le_mul_of_nonneg_left (show (x.toNat : Int) ≤ 2 ^ 32 - 1 by omega)
        (by decide : (0 : Int) ≤ 2 ^ 31 - 1)
      omega
    have hmul : w.toInt = ((u.signExtend 64).toInt * (x.zeroExtend 64).toInt).bmod (2 ^ 64) :=
      BitVec.toInt_mul _ _
    rw [hmul, hse, hze]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hlo, hwI] at hsp
  exact hsp

/-- Exact 64-bit `mul` + `mulh` product identity for signed `u` and signed `x`. -/
theorem mul_mulh_exact (u x : BitVec 32) :
    ((u * x).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * x.signExtend 64)).toInt =
      u.toInt * x.toInt := by
  let w : BitVec 64 := u.signExtend 64 * x.signExtend 64
  have hsp := bv64_split_signed w
  have hlo : w.extractLsb' 0 32 = u * x := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod,
      signExtend64_toNat_mod32 u, signExtend64_toNat_mod32 x]
  have hwI : w.toInt = u.toInt * x.toInt := by
    have hseU : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hseX : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hu1 := u.le_toInt
    have hu2 := u.toInt_lt
    have hx1 := x.le_toInt
    have hx2 := x.toInt_lt
    have hab : (u.toInt * x.toInt).natAbs ≤ 2 ^ 62 := by
      rw [Int.natAbs_mul]
      have h1 : u.toInt.natAbs ≤ 2 ^ 31 := by omega
      have h2 : x.toInt.natAbs ≤ 2 ^ 31 := by omega
      exact Nat.le_trans (Nat.mul_le_mul h1 h2) (by decide)
    have hmul : w.toInt = ((u.signExtend 64).toInt * (x.signExtend 64).toInt).bmod (2 ^ 64) :=
      BitVec.toInt_mul _ _
    rw [hmul, hseU, hseX]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hlo, hwI] at hsp
  exact hsp

/-- Exact signed 64-bit MAC accumulation step (`.Lsg_mac_acc`): proves exact low word and
updated signed carry `c' ∈ [-2^30, 2^30 - 1]` whenever total sum lies in `[-2^62, 2^62 - 1]`. -/
theorem sgMacAcc_exact {p0Lo p0Hi p1Lo p1Hi c : BitVec 32} {S : Int}
    (hS : (p0Lo.toNat : Int) + (2 ^ 32 : Int) * p0Hi.toInt +
        ((p1Lo.toNat : Int) + (2 ^ 32 : Int) * p1Hi.toInt) + c.toInt = S)
    (hS_lo : -(2 ^ 62 : Int) ≤ S) (hS_hi : S < (2 ^ 62 : Int)) :
    let lo0 := p0Lo + p1Lo
    let k1 : BitVec 32 := if BitVec.ult lo0 p1Lo then 1#32 else 0#32
    let lo := lo0 + c
    let k2 : BitVec 32 := if BitVec.ult lo c then 1#32 else 0#32
    let c' := c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2
    (lo.toNat : Int) + (2 ^ 32 : Int) * c'.toInt = S ∧
    -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) := by
  dsimp only
  let lo0 := p0Lo + p1Lo
  let k1 : BitVec 32 := if BitVec.ult lo0 p1Lo then 1#32 else 0#32
  let lo := lo0 + c
  let k2 : BitVec 32 := if BitVec.ult lo c then 1#32 else 0#32
  have hcarry : ∀ a b : BitVec 32,
      ((a + b).toNat : Int) +
        (2 ^ 32 : Int) * ((if BitVec.ult (a + b) b then (1#32 : BitVec 32) else 0#32).toNat : Int) =
      (a.toNat : Int) + (b.toNat : Int) := fun a b => by
    have ha := a.isLt
    have hb := b.isLt
    have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
    by_cases hov : a.toNat + b.toNat < 2 ^ 32
    · have hult : BitVec.ult (a + b) b = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hadd, Nat.mod_eq_of_lt hov]
        omega
      simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      rw [hadd, Nat.mod_eq_of_lt hov]
      omega
    · have hult : BitVec.ult (a + b) b = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hadd]
        omega
      simp only [hult, ↓reduceIte, BitVec.toNat_ofNat]
      rw [hadd]
      omega
  have h1 := hcarry p0Lo p1Lo
  have h2 := hcarry lo0 c
  have hc_hi : (c.toNat : Int) + (2 ^ 32 : Int) * (c.sshiftRight 31).toInt = c.toInt := by
    have hci := c.toInt_eq_toNat_cond
    have hclt := c.isLt
    have hsh : (c.sshiftRight 31).toInt = c.toInt / 2 ^ 31 := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      rfl
    have hcr : -(2 ^ 31 : Int) ≤ c.toInt ∧ c.toInt < (2 ^ 31 : Int) := ⟨c.le_toInt, c.toInt_lt⟩
    rw [hsh]
    omega
  let q : Int := (c.sshiftRight 31).toInt + p0Hi.toInt + p1Hi.toInt +
    (k1.toNat : Int) + (k2.toNat : Int)
  have hqS : (lo.toNat : Int) + (2 ^ 32 : Int) * q = S := by
    dsimp only [q, lo, k1, k2, lo0] at h1 h2 ⊢
    omega
  have hloLt : (0 : Int) ≤ (lo.toNat : Int) ∧ (lo.toNat : Int) < (2 ^ 32 : Int) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast lo.isLt⟩
  have hqB : -(2 ^ 30 : Int) ≤ q ∧ q < (2 ^ 30 : Int) := by omega
  have hqEq : (c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2).toInt = q := by
    have h32 : ∀ x : BitVec 32, (x.toInt : Int) % (2 ^ 32 : Int) = (x.toNat : Int) := fun x => by
      have := x.toInt_eq_toNat_cond
      have := x.isLt
      omega
    have hk1 : k1.toInt = (k1.toNat : Int) := by
      by_cases hb : BitVec.ult lo0 p1Lo <;> simp [k1, hb]
    have hk2 : k2.toInt = (k2.toNat : Int) := by
      by_cases hb : BitVec.ult lo c <;> simp [k2, hb]
    have hmod : (c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2).toInt % (2 ^ 32 : Int) =
        q % (2 ^ 32 : Int) := by
      rw [h32]
      simp only [BitVec.toNat_add]
      have h1' := h32 (c.sshiftRight 31)
      have h2' := h32 p0Hi
      have h3' := h32 p1Hi
      have h4' := h32 k1
      have h5' := h32 k2
      dsimp only [q]
      omega
    have hlt1 := (c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2).le_toInt
    have hlt2 := (c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2).toInt_lt
    omega
  rw [hqEq]
  exact ⟨hqS, hqB.1, hqB.2⟩

theorem sgMac_unsigned_range {u v fw gw c : BitVec 32}
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc_lo : -(2 ^ 30 : Int) ≤ c.toInt) (hc_hi : c.toInt < (2 ^ 30 : Int)) :
    -(2 ^ 62 : Int) ≤ u.toInt * (fw.toNat : Int) + v.toInt * (gw.toNat : Int) + c.toInt ∧
    u.toInt * (fw.toNat : Int) + v.toInt * (gw.toNat : Int) + c.toInt < (2 ^ 62 : Int) := by
  have h1 := Nat.mul_le_mul_left u.toInt.natAbs (Nat.le_sub_one_of_lt fw.isLt)
  have h2 := Nat.mul_le_mul_left v.toInt.natAbs (Nat.le_sub_one_of_lt gw.isLt)
  have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
  rw [Nat.add_mul] at h3
  have hsum : u.toInt.natAbs * fw.toNat + v.toInt.natAbs * gw.toNat ≤ 2 ^ 30 * (2 ^ 32 - 1) :=
    Nat.le_trans (Nat.add_le_add h1 h2) h3
  have ha1 : (u.toInt * (fw.toNat : Int)).natAbs = u.toInt.natAbs * fw.toNat := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have ha2 : (v.toInt * (gw.toNat : Int)).natAbs = v.toInt.natAbs * gw.toNat := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  omega

theorem sgMac_signed_range {u v fw gw c : BitVec 32}
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc_lo : -(2 ^ 30 : Int) ≤ c.toInt) (hc_hi : c.toInt < (2 ^ 30 : Int)) :
    -(2 ^ 62 : Int) ≤ u.toInt * fw.toInt + v.toInt * gw.toInt + c.toInt ∧
    u.toInt * fw.toInt + v.toInt * gw.toInt + c.toInt < (2 ^ 62 : Int) := by
  have hfw : fw.toInt.natAbs ≤ 2 ^ 31 := by
    have := fw.le_toInt; have := fw.toInt_lt; omega
  have hgw : gw.toInt.natAbs ≤ 2 ^ 31 := by
    have := gw.le_toInt; have := gw.toInt_lt; omega
  have h1 := Nat.mul_le_mul_left u.toInt.natAbs hfw
  have h2 := Nat.mul_le_mul_left v.toInt.natAbs hgw
  have h3 := Nat.mul_le_mul_right (2 ^ 31) huv
  rw [Nat.add_mul] at h3
  have hsum : u.toInt.natAbs * fw.toInt.natAbs + v.toInt.natAbs * gw.toInt.natAbs ≤
      2 ^ 30 * 2 ^ 31 := Nat.le_trans (Nat.add_le_add h1 h2) h3
  have ha1 : (u.toInt * fw.toInt).natAbs = u.toInt.natAbs * fw.toInt.natAbs := Int.natAbs_mul _ _
  have ha2 : (v.toInt * gw.toInt).natAbs = v.toInt.natAbs * gw.toInt.natAbs := Int.natAbs_mul _ _
  omega

/-! ## 3. Instruction Specs, Static Checks & `CtReach` Specs (`0x9d6..0xa08`) -/

noncomputable def sgMacLoadSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 ⟨.x11, .int64 0⟩⟩), (2, ⟨.LW .x14 ⟨.x12, .int64 0⟩⟩)
  , (4, ⟨.MUL .x15 .x8 .x13⟩), (4, ⟨.MULHSU .x3 .x8 .x13⟩)
  , (4, ⟨.MUL .x13 .x9 .x14⟩), (4, ⟨.MULHSU .x4 .x9 .x14⟩) ]

noncomputable def sgMacAccA : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x15 .x15 .x13⟩), (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (4, ⟨.SLTU .x13 .x15 .x13⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩), (4, ⟨.SLTU .x14 .x15 .x5⟩) ]

noncomputable def sgMacAccB : List (Nat × Instr) :=
  [ (4, ⟨.SRAI .x5 .x5 31⟩), (2, ⟨.ADD .x3 .x3 .x4⟩)
  , (2, ⟨.ADD .x5 .x5 .x3⟩), (2, ⟨.ADD .x5 .x5 .x13⟩), (2, ⟨.ADD .x5 .x5 .x14⟩) ]

private theorem mac_checks :
    checkHalfSpecs 0x9d6 sgMacLoadSpecs = true ∧
    checkHalfSpecs 0x9ea sgMacAccA = true ∧
    checkHalfSpecs 0x9fa sgMacAccB = true ∧
    checkHalfSpecs 0xa06 [(2, ⟨.JALR .x0 .x26 (.int64 0)⟩)] = true := by decide +kernel

private theorem mac_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x9d6 sgMacLoadSpecs) = true ∧
    checkPcsValidPureFast (blockPcs 0x9ea sgMacAccA) = true ∧
    checkPcsValidPureFast (blockPcs 0x9fa sgMacAccB) = true ∧
    checkPcsValidPureFast [0xa06] = true := by decide +kernel

noncomputable def sgMacAccPcs : List (BitVec 32) :=
  (blockPcs 0x9ea sgMacAccA).map (BitVec.ofNat 32) ++
  (blockPcs 0x9fa sgMacAccB).map (BitVec.ofNat 32) ++ [0xa06#32]

noncomputable def sgMacStepPcs : List (BitVec 32) :=
  (blockPcs 0x9d6 sgMacLoadSpecs).map (BitVec.ofNat 32) ++ sgMacAccPcs

theorem sgMacAccPcs_length : sgMacAccPcs.length = 12 := by decide
theorem sgMacStepPcs_length : sgMacStepPcs.length = 18 := by decide

/-- Exact `CtReach` spec for `.Lsg_mac_acc` (`0x9ea..0xa08`, 12 steps, `jr x26`). -/
theorem sgMacAcc_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {sF sG retPc : Nat}
    (hretLt : retPc < 2780) (hretEv : retPc % 2 = 0)
    (h11 : regs.get .x11 = sgSlotAddr sF) (h12 : regs.get .x12 = sgSlotAddr sG)
    (h26 : regs.get .x26 = BitVec.ofNat 32 retPc) :
    let lo0 := regs.get .x15 + regs.get .x13
    let k1 : BitVec 32 := if BitVec.ult lo0 (regs.get .x13) then 1#32 else 0#32
    let lo := lo0 + regs.get .x5
    let k2 : BitVec 32 := if BitVec.ult lo (regs.get .x5) then 1#32 else 0#32
    let c' := (regs.get .x5).sshiftRight 31 + (regs.get .x3 + regs.get .x4) + k1 + k2
    ∃ regs₁ L,
      regs₁.get .x15 = lo ∧ regs₁.get .x5 = c' ∧
      regs₁.get .x11 = sgSlotAddr (sF + 1) ∧ regs₁.get .x12 = sgSlotAddr (sG + 1) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨
        r = .x10 ∨ r = .x27 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = sgMacAccPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x9ea⟩
        ⟨⟨regs₁, mkXyzzKgMem st, {}⟩, Int64.ofNat retPc⟩ L := by
  dsimp only
  have hc := mac_checks
  have hp := mac_pcs_pure
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have haF : sgSlotAddr sF + 4#32 = sgSlotAddr (sF + 1) := sgSlotAddr_add4 sF
  have haG : sgSlotAddr sG + 4#32 = sgSlotAddr (sG + 1) := sgSlotAddr_add4 sG
  obtain ⟨lo0, hlo0⟩ : ∃ v, regs.get .x15 + regs.get .x13 = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : BitVec 32, (if BitVec.ult lo0 (regs.get .x13) then 1#32 else 0#32) = v :=
    ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ v, lo0 + regs.get .x5 = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : BitVec 32, (if BitVec.ult lo (regs.get .x5) then 1#32 else 0#32) = v :=
    ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ v,
      (regs.get .x5).sshiftRight 31 + (regs.get .x3 + regs.get .x4) + k1 + k2 = v := ⟨_, rfl⟩
  have hrunA : ∃ rA LA, execPureBlock regs st 0x9ea sgMacAccA = some (rA, st, LA) ∧
      rA.get .x15 = lo ∧ rA.get .x11 = sgSlotAddr (sF + 1) ∧ rA.get .x12 = sgSlotAddr (sG + 1) ∧
      rA.get .x13 = k1 ∧ rA.get .x14 = k2 ∧
      (∀ r : Reg, r ≠ .x15 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        rA.get r = regs.get r) := by
    simp only [sgMacAccA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h11, h12, h4, haF, haG, hlo0, hk1, hlo, hk2, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h15 h11n h12n h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h12n),
      RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h11n), RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨rA, LA, hexA, hA15, hA11, hA12, hA13, hA14, hpA⟩ := hrunA
  have hA5 : rA.get .x5 = regs.get .x5 :=
    hpA .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA3 : rA.get .x3 = regs.get .x3 :=
    hpA .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA4 : rA.get .x4 = regs.get .x4 :=
    hpA .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunB : ∃ rB LB, execPureBlock rA st 0x9fa sgMacAccB = some (rB, st, LB) ∧
      rB.get .x5 = c' ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x3 → rB.get r = rA.get r) := by
    simp only [sgMacAccB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hA5, hA3, hA4, hA13, hA14, hc', ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT,
      ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same], fun r h5n h3n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h5n), RegFile.get_set_of_ne _ (Ne.symm h5n),
      RegFile.get_set_of_ne _ (Ne.symm h5n), RegFile.get_set_of_ne _ (Ne.symm h3n),
      RegFile.get_set_of_ne _ (Ne.symm h5n)]
  obtain ⟨rB, LB, hexB, hB5, hpB⟩ := hrunB
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.1 hexA)
    rfl (by rw [show 0x9ea + instrsBytes sgMacAccA = 0x9fa by decide]) rfl
  have hctB := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.1 hexB)
    rfl (by rw [show 0x9fa + instrsBytes sgMacAccB = 0xa06 by decide]) rfl
  have hlkA := execPureBlock_leak_spec (by decide) hp.2.1 hexA
  have hlkB := execPureBlock_leak_spec (by decide) hp.2.2.1 hexB
  have hfd := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2).1
  have hB26 : rB.get .x26 = BitVec.ofNat 32 retPc := by
    rw [hpB .x26 (by decide) (by decide),
      hpA .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h26]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨rB, mkXyzzKgMem st, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : retPc < 2 ^ 32)]; exact hretEv)
      hfd hB26)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP : checkLeakValidPure [.fetch 0xa06#32 2, .jalr (BitVec.ofNat 32 retPc)] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  refine ⟨rB, (LA ++ LB) ++ [.fetch 0xa06#32 2, .jalr (BitVec.ofNat 32 retPc)],
    by rw [hpB .x15 (by decide) (by decide), hA15, ← hlo, ← hlo0],
    by rw [hB5, ← hc', ← hk2, ← hk1, ← hlo, ← hlo0],
    by rw [hpB .x11 (by decide) (by decide), hA11],
    by rw [hpB .x12 (by decide) (by decide), hA12],
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [hpB _ (by decide) (by decide),
          hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)],
    ?_, ?_, (hctA.trans hctB).trans hctRet⟩
  · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hRetP]
    rfl
  · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, fetchPcsOfLeak, sgMacAccPcs,
      List.append_assoc]

/-- Exact `CtReach` spec for `.Lsg_mac_step` (`0x9d6..0xa08`, 18 steps, unsigned `mulhsu` MAC,
`jr x26`). -/
theorem sgMacStep_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {sF sG retPc : Nat}
    (hsF : sF < 65) (hsG : sG < 65) (hretLt : retPc < 2780) (hretEv : retPc % 2 = 0)
    (h11 : regs.get .x11 = sgSlotAddr sF) (h12 : regs.get .x12 = sgSlotAddr sG)
    (h26 : regs.get .x26 = BitVec.ofNat 32 retPc)
    (huv : (regs.get .x8).toInt.natAbs + (regs.get .x9).toInt.natAbs ≤ 2 ^ 30)
    (hc_lo : -(2 ^ 30 : Int) ≤ (regs.get .x5).toInt)
    (hc_hi : (regs.get .x5).toInt < (2 ^ 30 : Int)) :
    ∃ regs₁ L,
      ((regs₁.get .x15).toNat : Int) + (2 ^ 32 : Int) * (regs₁.get .x5).toInt =
        (regs.get .x8).toInt * ((st ⟨sF, hsF⟩).toNat : Int) +
        (regs.get .x9).toInt * ((st ⟨sG, hsG⟩).toNat : Int) + (regs.get .x5).toInt ∧
      -(2 ^ 30 : Int) ≤ (regs₁.get .x5).toInt ∧ (regs₁.get .x5).toInt < (2 ^ 30 : Int) ∧
      regs₁.get .x11 = sgSlotAddr (sF + 1) ∧ regs₁.get .x12 = sgSlotAddr (sG + 1) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨
        r = .x10 ∨ r = .x27 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = sgMacStepPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x9d6⟩
        ⟨⟨regs₁, mkXyzzKgMem st, {}⟩, Int64.ofNat retPc⟩ L := by
  have hc := mac_checks
  have hp := mac_pcs_pure
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have haF : sgSlotAddr sF + 0#32 = sgSlotAddr sF := BitVec.add_zero _
  have haG : sgSlotAddr sG + 0#32 = sgSlotAddr sG := BitVec.add_zero _
  have hbF := sgSlotAddr_bounds hsF
  have hbG := sgSlotAddr_bounds hsG
  obtain ⟨fw, hfw⟩ : ∃ w, st ⟨sF, hsF⟩ = w := ⟨_, rfl⟩
  obtain ⟨gw, hgw⟩ : ∃ w, st ⟨sG, hsG⟩ = w := ⟨_, rfl⟩
  have hstF : ∀ h, st ⟨((sgSlotAddr sF).toNat - 0x0efc) / 4, h⟩ = fw := fun h => by
    rw [sgSlotAddr_fin hsF h]; exact hfw
  have hstG : ∀ h, st ⟨((sgSlotAddr sG).toNat - 0x0efc) / 4, h⟩ = gw := fun h => by
    rw [sgSlotAddr_fin hsG h]; exact hgw
  obtain ⟨p0Lo, hp0Lo⟩ : ∃ v, regs.get .x8 * fw = v := ⟨_, rfl⟩
  obtain ⟨p0Hi, hp0Hi⟩ : ∃ v, BitVec.extractLsb' 32 32
      ((regs.get .x8).signExtend 64 * fw.zeroExtend 64) = v := ⟨_, rfl⟩
  obtain ⟨p1Lo, hp1Lo⟩ : ∃ v, regs.get .x9 * gw = v := ⟨_, rfl⟩
  obtain ⟨p1Hi, hp1Hi⟩ : ∃ v, BitVec.extractLsb' 32 32
      ((regs.get .x9).signExtend 64 * gw.zeroExtend 64) = v := ⟨_, rfl⟩
  have hrunL : ∃ rL LL, execPureBlock regs st 0x9d6 sgMacLoadSpecs = some (rL, st, LL) ∧
      rL.get .x15 = p0Lo ∧ rL.get .x3 = p0Hi ∧ rL.get .x13 = p1Lo ∧ rL.get .x4 = p1Hi ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x3 → r ≠ .x4 →
        rL.get r = regs.get r) := by
    simp only [sgMacLoadSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      h11, h12, h0, haF, haG, hbF.1, hbF.2.1, hbF.2.2, hbG.1, hbG.2.1, hbG.2.2, and_self,
      ↓reduceDIte, hstF, hstG, hp0Lo, hp0Hi, hp1Lo, hp1Hi, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h13 h14 h15 h3 h4 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h4), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h3), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rL, LL, hexL, hL15, hL3, hL13, hL4, hpL⟩ := hrunL
  have hctL := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.1 hexL)
    rfl (by rw [show 0x9d6 + instrsBytes sgMacLoadSpecs = 0x9ea by decide]) rfl
  have hlkL := execPureBlock_leak_spec (by decide) hp.1 hexL
  have hL11 : rL.get .x11 = sgSlotAddr sF := by
    rw [hpL .x11 (by decide) (by decide) (by decide) (by decide) (by decide), h11]
  have hL12 : rL.get .x12 = sgSlotAddr sG := by
    rw [hpL .x12 (by decide) (by decide) (by decide) (by decide) (by decide), h12]
  have hL26 : rL.get .x26 = BitVec.ofNat 32 retPc := by
    rw [hpL .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h26]
  have hL5 : rL.get .x5 = regs.get .x5 :=
    hpL .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r1, LA, h1_15, h1_5, h1_11, h1_12, hpA, hLAp, hLApcs, hctA⟩ :=
    sgMacAcc_ct (st := st) hretLt hretEv hL11 hL12 hL26
  have hprod0 := mul_mulhsu_exact (regs.get .x8) fw
  have hprod1 := mul_mulhsu_exact (regs.get .x9) gw
  rw [hp0Lo, hp0Hi] at hprod0
  rw [hp1Lo, hp1Hi] at hprod1
  have hrng := sgMac_unsigned_range (fw := fw) (gw := gw) huv hc_lo hc_hi
  have hacc := sgMacAcc_exact (p0Lo := p0Lo) (p0Hi := p0Hi) (p1Lo := p1Lo) (p1Hi := p1Hi)
    (c := regs.get .x5) (by omega) hrng.1 hrng.2
  dsimp only at hacc
  rw [hL15, hL13, hL5] at h1_15
  rw [hL15, hL13, hL5, hL3, hL4] at h1_5
  refine ⟨r1, LL ++ LA, by rw [h1_15, h1_5, hfw, hgw]; exact hacc.1,
    by rw [h1_5]; exact hacc.2.1, by rw [h1_5]; exact hacc.2.2, h1_11, h1_12,
    fun r hr => by
      rw [hpA r hr]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hpL _ (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_, ?_, hctL.trans hctA⟩
  · rw [checkLeakValidPure_append, hlkL.1, hLAp]
    rfl
  · rw [fetchPcsOfLeak_append, hlkL.2.1, hLApcs]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
