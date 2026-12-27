/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrNtt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CodecMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdNttPolyOp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 BMAC Pure Kernels & Universal Bit-Reader Invariant (`Core2BmacCore`)

Pure `C2Reach` kernels and shared bit-stream algebra for `baoweb_2k1p_768_c2`:
1. Universal `d`-bit LSB bit-reader invariant (`BitReaderInv`, `bitReader_step_have`,
   `bitReader_step_refill`) shared by `.Lrd12_reg` (BMAC 12-bit) and `.Ldec_loop` (codec decode).
2. Exact 32-bit Plantard reduction (`plantardU_qInv32_exact`) for `.Lbmac_red`.
3. Pure `C2Reach` spec for `.Lbmac_core` (`0x4b0 → ra`).
4. Pure `C2Reach` spec for `.Lbmac_after` + `.Lbmac_red` + optional `scale_poly` (`0x400 → 0x070`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Universal `d`-Bit LSB Stream Bit-Reader Invariant -/

/-- Number of 32-bit FIFO words consumed before reading coefficient `c` of width `d`. -/
def bitReaderWords (d c : Nat) : Nat := (d * c + 31) / 32

/-- Number of valid unread bits remaining in the bit-buffer register before coefficient `c`. -/
def bitReaderNbits (d c : Nat) : Nat := 32 * bitReaderWords d c - d * c

/-- Whether reading coefficient `c` of width `d` requires popping one 32-bit FIFO word. -/
def bitReaderNeedsPop (d c : Nat) : Bool := decide (bitReaderNbits d c < d)

theorem bitReaderNbits_lt32 (d c : Nat) : bitReaderNbits d c < 32 := by
  unfold bitReaderNbits bitReaderWords; omega

theorem bitReaderWords_zero (d : Nat) : bitReaderWords d 0 = 0 := by
  unfold bitReaderWords; simp

theorem bitReaderNbits_zero (d : Nat) : bitReaderNbits d 0 = 0 := by
  unfold bitReaderNbits bitReaderWords; simp

theorem bitReaderWords_256 (d : Nat) : bitReaderWords d 256 = 8 * d := by
  unfold bitReaderWords; omega

theorem bitReaderWords_succ (d c : Nat) (hd : 1 ≤ d) (hd12 : d ≤ 12) :
    bitReaderWords d (c + 1) =
      bitReaderWords d c + (if bitReaderNeedsPop d c then 1 else 0) := by
  simp only [bitReaderNeedsPop, bitReaderNbits, bitReaderWords]
  rw [Nat.mul_add, Nat.mul_one]
  have haux : ∀ x : Nat, (x + d + 31) / 32 =
      (x + 31) / 32 + if decide (32 * ((x + 31) / 32) - x < d) = true then 1 else 0 := fun x => by
    by_cases h : 32 * ((x + 31) / 32) - x < d <;> simp [h] <;> omega
  exact haux (d * c)

theorem bitReaderNbits_succ (d c : Nat) (hd : 1 ≤ d) (hd12 : d ≤ 12) :
    bitReaderNbits d (c + 1) =
      if bitReaderNeedsPop d c then bitReaderNbits d c + 32 - d else bitReaderNbits d c - d := by
  simp only [bitReaderNeedsPop, bitReaderNbits, bitReaderWords]
  rw [Nat.mul_add, Nat.mul_one]
  have haux : ∀ x : Nat, 32 * ((x + d + 31) / 32) - (x + d) =
      if decide (32 * ((x + 31) / 32) - x < d) = true then
        32 * ((x + 31) / 32) - x + 32 - d
      else 32 * ((x + 31) / 32) - x - d := fun x => by
    by_cases h : 32 * ((x + 31) / 32) - x < d <;> simp [h] <;> omega
  exact haux (d * c)

/-- Bit-buffer register `rem` holds exactly the `bitReaderNbits d c` unread bits of `ws`
starting at bit position `d * c`, with all upper bits `≥ bitReaderNbits d c` cleared. -/
def BitReaderInv (d : Nat) (ws : List (BitVec 32)) (c : Nat) (rem : BitVec 32) : Prop :=
  (∀ j < bitReaderNbits d c,
    rem.getLsbD j = (ws.getD ((d * c + j) / 32) 0#32).getLsbD ((d * c + j) % 32)) ∧
  (∀ j, bitReaderNbits d c ≤ j → j < 32 → rem.getLsbD j = false)

theorem bitReaderInv_zero (d : Nat) (ws : List (BitVec 32)) : BitReaderInv d ws 0 0#32 := by
  refine ⟨fun j hj => by rw [bitReaderNbits_zero] at hj; omega, fun j _ _ => by simp⟩

private theorem bv_mask_getLsbD (d j : Nat) (hd : d ≤ 12) (hj : j < 32) :
    ((1#32 <<< d) - 1#32).getLsbD j = decide (j < d) := by
  have h : ∀ (d : Fin 13) (j : Fin 32),
      ((1#32 <<< d.val) - 1#32).getLsbD j.val = decide (j.val < d.val) := by
    decide +kernel
  exact h ⟨d, by omega⟩ ⟨j, hj⟩

/-- Step lemma when `nbits ≥ d` (no FIFO pop): `out = rem &&& mask`, `rem' = rem >>> d`. -/
theorem bitReader_step_have {d c : Nat} {ws : List (BitVec 32)} {rem : BitVec 32}
    (hd : 1 ≤ d) (hd12 : d ≤ 12) (hws : ws.length = 8 * d) (hc : c < mlkemN)
    (hinv : BitReaderInv d ws c rem) (hge : d ≤ bitReaderNbits d c) :
    let out := rem &&& ((1#32 <<< d) - 1#32)
    let rem' := rem >>> d
    out.toNat = rawDecodeCoeff d ws c ∧ BitReaderInv d ws (c + 1) rem' := by
  have hnp : bitReaderNeedsPop d c = false := by
    unfold bitReaderNeedsPop; simp [Nat.not_lt.mpr hge]
  have hnb' : bitReaderNbits d (c + 1) = bitReaderNbits d c - d := by
    rw [bitReaderNbits_succ d c hd hd12, hnp]; rfl
  refine ⟨rawDecodeCoeff_eq_of_bits hws hc (fun j hj => ?_) (fun j hj1 hj2 => ?_), ?_, ?_⟩
  · rw [BitVec.getLsbD_and, bv_mask_getLsbD d j hd12 (by omega), decide_eq_true hj, Bool.and_true]
    exact hinv.1 j (by omega)
  · rw [BitVec.getLsbD_and, bv_mask_getLsbD d j hd12 hj2,
      decide_eq_false (by omega), Bool.and_false]
  · intro j hj
    rw [hnb'] at hj
    have hlt32 : bitReaderNbits d c < 32 := bitReaderNbits_lt32 d c
    rw [BitVec.getLsbD_ushiftRight, hinv.1 (d + j) (by omega),
      show d * (c + 1) + j = d * c + (d + j) by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]]
  · intro j hj1 hj2
    rw [hnb'] at hj1
    rw [BitVec.getLsbD_ushiftRight]
    by_cases h32 : d + j < 32
    · exact hinv.2 (d + j) (by omega) h32
    · exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le rem.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Step lemma when `nbits < d` (1 FIFO pop of `w = ws[wIdx]`):
`out = (rem ||| (w <<< nbits)) &&& mask`, `rem' = w >>> (d - nbits)`. -/
theorem bitReader_step_refill {d c : Nat} {ws : List (BitVec 32)} {rem : BitVec 32}
    (hd : 1 ≤ d) (hd12 : d ≤ 12) (hws : ws.length = 8 * d) (hc : c < mlkemN)
    (hinv : BitReaderInv d ws c rem) (hlt : bitReaderNbits d c < d) :
    let w := ws.getD (bitReaderWords d c) 0#32
    let nbits := bitReaderNbits d c
    let out := (rem ||| (w <<< nbits)) &&& ((1#32 <<< d) - 1#32)
    let rem' := w >>> (d - nbits)
    out.toNat = rawDecodeCoeff d ws c ∧ BitReaderInv d ws (c + 1) rem' := by
  intro w nbits out rem'
  have hpop : bitReaderNeedsPop d c = true := by unfold bitReaderNeedsPop; simp [hlt]
  have hnb' : bitReaderNbits d (c + 1) = nbits + 32 - d := by
    rw [bitReaderNbits_succ d c hd hd12, hpop]; rfl
  have hposEq : d * c + nbits = 32 * bitReaderWords d c := by
    dsimp only [nbits]; unfold bitReaderNbits bitReaderWords; omega
  refine ⟨rawDecodeCoeff_eq_of_bits hws hc (fun j hj => ?_) (fun j hj1 hj2 => ?_), ?_, ?_⟩
  · dsimp only [out]
    rw [BitVec.getLsbD_and, bv_mask_getLsbD d j hd12 (by omega), decide_eq_true hj, Bool.and_true,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hjn : j < nbits
    · simp only [hjn, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        show j < 32 by omega, Bool.true_and]
      exact hinv.1 j hjn
    · have hzero : rem.getLsbD j = false := hinv.2 j (by omega) (by omega)
      have h32 : j < 32 := by omega
      simp only [hzero, Bool.false_or, hjn, decide_false, Bool.not_false, Bool.true_and, h32,
        decide_true]
      have hdiv : (d * c + j) / 32 = bitReaderWords d c := by omega
      have hmod : (d * c + j) % 32 = j - nbits := by omega
      rw [hdiv, hmod]
  · dsimp only [out]
    rw [BitVec.getLsbD_and, bv_mask_getLsbD d j hd12 hj2,
      decide_eq_false (by omega), Bool.and_false]
  · intro j hj
    rw [hnb'] at hj
    dsimp only [rem']
    rw [BitVec.getLsbD_ushiftRight]
    have hpos : d * (c + 1) + j = 32 * bitReaderWords d c + (d - nbits + j) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hdiv : (d * (c + 1) + j) / 32 = bitReaderWords d c := by omega
    have hmod : (d * (c + 1) + j) % 32 = d - nbits + j := by omega
    rw [hdiv, hmod]
  · intro j hj1 hj2
    rw [hnb'] at hj1
    dsimp only [rem']
    rw [BitVec.getLsbD_ushiftRight]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ## 2. Exact Plantard Reduction with `mlkemQInv32` (`.Lbmac_red`) -/

/-- Exact Plantard reduction for EVERY 32-bit accumulator `a < 2^32`:
`plantardU 3329 a mlkemQInv32 < 3329` and `≡ 1400 * a (mod 3329)`. -/
theorem plantardU_qInv32_exact (a : Nat) (ha : a < 2 ^ 32) :
    plantardU mlkemQ a mlkemQInv32 < mlkemQ ∧
    plantardU mlkemQ a mlkemQInv32 % mlkemQ = (1400 * a) % mlkemQ := by
  unfold plantardU
  let t := (a * mlkemQInv32) % 2 ^ 32
  have ht : t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hrem : (t * mlkemQ) % 2 ^ 32 = a := by
    rw [Nat.mul_mod, show t % 2 ^ 32 = t from Nat.mod_eq_of_lt ht]
    change (((a * mlkemQInv32) % 2 ^ 32) * (mlkemQ % 2 ^ 32)) % 2 ^ 32 = a
    rw [← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod,
      show (mlkemQInv32 * mlkemQ) % 2 ^ 32 = 1 by decide, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]
  have hdiv : (t * mlkemQ / 2 ^ 32) * 2 ^ 32 + a = t * mlkemQ := by
    have := Nat.div_add_mod (t * mlkemQ) (2 ^ 32); rw [hrem, Nat.mul_comm] at this; exact this
  have hq : mlkemQ = 3329 := rfl
  refine ⟨by change t * mlkemQ / 2 ^ 32 < mlkemQ; rw [hq] at hdiv ⊢; omega, ?_⟩
  have hid : 1400 * 2 ^ 32 + 1 = 1806234369 * 3329 := by decide
  have hmul : 1400 * a + (t * 3329 / 2 ^ 32) * (1806234369 * 3329) =
      (t * 3329 / 2 ^ 32) + (1400 * t) * 3329 := by
    rw [hq] at hdiv; grind
  change t * mlkemQ / 2 ^ 32 % mlkemQ = 1400 * a % mlkemQ
  rw [hq]; omega

/-! ## 3. Pure `.Lbmac_core` (`0x4b0 → ra`) Functional Spec & `C2Reach` Lemma -/

/-- Exact 32-bit pair accumulator update performed by `.Lbmac_core` (`0x4b0..0x4ee`). -/
noncomputable def bmacCorePair (accumMode : Bool) (zu b0 b1 aWord acc0 acc1 : BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let a0 := (aWord.extractLsb' 0 16).zeroExtend 32
  let a1 := (aWord.extractLsb' 16 16).zeroExtend 32
  let c0 := u32Mulhu (a1 * zu) 3329#32 * b1 + b0 * a0
  let c1 := b0 * a1 + b1 * a0
  if accumMode then (c0 + acc0, c1 + acc1) else (c0, c1)

/-- Stack update of `.Lbmac_core` for pair `p < 128`. -/
noncomputable def swarBmacPairStack (accumMode : Bool) (p : Nat) (hp : p < 128)
    (zu b0 b1 : BitVec 32) (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  let aW := st ⟨8 + p, by omega⟩
  let r := bmacCorePair accumMode zu b0 b1 aW (st ⟨136 + 2 * p, by omega⟩)
    (st ⟨136 + 2 * p + 1, by omega⟩)
  c2StackSet (c2StackSet st ⟨136 + 2 * p, by omega⟩ r.1) ⟨136 + 2 * p + 1, by omega⟩ r.2

/-- Secret-independent leakage trace of `.Lbmac_core` (`0x4b0 → ra`). -/
noncomputable def c2BmacCoreLeak (accumMode : Bool) (p : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  let aAddr := 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + p))
  let cAddr := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p))
  [ .fetch 0x4b0#32 4, .load aAddr .W16
  , .fetch 0x4b4#32 4, .load (aAddr + 2#32) .W16
  , .fetch 0x4b8#32 4, .fetch 0x4bc#32 4, .fetch 0x4c0#32 4, .fetch 0x4c4#32 4
  , .fetch 0x4c8#32 4, .fetch 0x4cc#32 4, .fetch 0x4d0#32 4, .fetch 0x4d4#32 2
  , .fetch 0x4d6#32 2, .fetch 0x4d8#32 2, .load (0x09e0#32 + 4#32) .W32
  , .fetch 0x4da#32 2, .branch (!accumMode) ] ++
  (if accumMode then
    [ .fetch 0x4dc#32 2, .load cAddr .W32
    , .fetch 0x4de#32 2, .load (cAddr + 4#32) .W32
    , .fetch 0x4e0#32 2, .fetch 0x4e2#32 2 ]
   else []) ++
  [ .fetch 0x4e4#32 4, .store cAddr .W32
  , .fetch 0x4e8#32 4, .store (cAddr + 4#32) .W32
  , .fetch 0x4ec#32 2, .fetch 0x4ee#32 2, .jalr ra ]

theorem c2BmacCoreLeak_safe (accumMode : Bool) (p : Nat) (hp : p < 128) (ra : BitVec 32) :
    C2LeakSafe (c2BmacCoreLeak accumMode p ra) := by
  have hc0 : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p))).toNat ∧
      (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p))).toNat < 0x1000 := by
    constructor <;> wnf_omega
  have hc1 : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) + 4#32).toNat ∧
      (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) + 4#32).toNat < 0x1000 := by
    constructor <;> wnf_omega
  unfold c2BmacCoreLeak
  refine c2LeakSafe_append (c2LeakSafe_append ?_ ?_) ?_
  · exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial (by cases accumMode <;> exact c2LeakSafe_check_events _
                                         (by decide +kernel)))))
  · cases accumMode
    · exact c2LeakSafe_nil
    · exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
        (c2LeakSafe_cons trivial
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial (c2LeakSafe_check_events _ (by decide +kernel)))))
  · exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
      (c2LeakSafe_cons hc0
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons hc1
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons trivial c2LeakSafe_nil))))))

/-- Pure `C2Reach` spec for `.Lbmac_core` (`0x4b0 → ra`). -/
theorem c2_bmac_core_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {accumMode : Bool} {p : Nat} (hp : p < 128) {ra zu b0 b1 : BitVec 32}
    (hraEven : ra.toNat % 2 = 0)
    (hx1 : regs.get .x1 = ra) (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx10 : regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + p)))
    (hx11 : regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)))
    (hx14 : regs.get .x14 = b1) (hx15 : regs.get .x15 = b0) (hx27 : regs.get .x27 = zu)
    (hst1 : st ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32) :
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x4b0⟩
        ⟨⟨regs', mkCore2Mem (swarBmacPairStack accumMode p hp zu b0 b1 st), csrs⟩,
          Int64.ofBitVec (ra.zeroExtend 64)⟩
        (c2BmacCoreLeak accumMode p ra) ∧
      regs'.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (p + 1))) ∧
      regs'.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (p + 1))) ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
        regs'.get r = regs.get r) := by
  let iA : Fin 392 := ⟨8 + p, by omega⟩
  let hA0 : Fin 784 := ⟨2 * (8 + p), by omega⟩
  let hA1 : Fin 784 := ⟨2 * (8 + p) + 1, by omega⟩
  let i0 : Fin 392 := ⟨136 + 2 * p, by omega⟩
  let i1 : Fin 392 := ⟨136 + 2 * p + 1, by omega⟩
  let a0 := ((st iA).extractLsb' 0 16).zeroExtend 32
  let a1 := ((st iA).extractLsb' 16 16).zeroExtend 32
  have hg0 : c2StackGet16 st hA0 = (st iA).extractLsb' 0 16 := by
    unfold c2StackGet16; simp [hA0, iA]
  have hg1 : c2StackGet16 st hA1 = (st iA).extractLsb' 16 16 := by
    unfold c2StackGet16
    have hdiv : (2 * (8 + p) + 1) / 2 = 8 + p := by omega
    have hmod : (2 * (8 + p) + 1) % 2 = 1 := by omega
    simp [hA1, iA, hdiv, hmod]
  have s0 := c2_step_lhu_stack (regs := regs) (st := st) (csrs := csrs) (h := hA0)
    (by decide) (c2_fd 0x4b0 4 ⟨.LHU .x8 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
    (by rw [hx10]; dsimp only [hA0]; wnf_omega)
  rw [hg0] at s0
  let r1 := regs.set .x8 a0
  have s1 := c2_step_lhu_stack (regs := r1) (st := st) (csrs := csrs) (h := hA1)
    (by decide) (c2_fd 0x4b4 4 ⟨.LHU .x9 { base := .x10, offset := .int64 2 }⟩ (by decide +kernel))
    (by dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), hx10]; dsimp only [hA1]
        wnf_omega)
  rw [hg1] at s1
  let r2 := r1.set .x9 a1
  have s2 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (p + 1)))) (by decide)
    (c2_fd 0x4b8 4 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 4, rfl, by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx10]; wnf_omega⟩)
  let r3 := r2.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (p + 1))))
  have s3 := c2_step_alu3 (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x26) (v := a1 * zu) (by decide)
    (c2_fd 0x4bc 4 ⟨.MUL .x26 .x9 .x27⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x9, .x27, rfl, by
      dsimp only [r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx27]⟩)))))))))
  let r4 := r3.set .x26 (a1 * zu)
  let pv := u32Mulhu (a1 * zu) 3329#32
  have s4 := c2_step_alu3 (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x26) (v := pv) (by decide)
    (c2_fd 0x4c0 4 ⟨.MULHU .x26 .x26 .x3⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x26, .x3, rfl, by
      dsimp only [r4, r3, r2, r1, pv]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx3]⟩)))))))))
  let r5 := r4.set .x26 pv
  have s5 := c2_step_alu3 (d := ⟨r5, mkCore2Mem st, csrs⟩) (rd := .x26) (v := pv * b1) (by decide)
    (c2_fd 0x4c4 4 ⟨.MUL .x26 .x26 .x14⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x26, .x14, rfl, by
      dsimp only [r5, r4, r3, r2, r1]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx14]⟩)))))))))
  let r6 := r5.set .x26 (pv * b1)
  have s6 := c2_step_alu3 (d := ⟨r6, mkCore2Mem st, csrs⟩) (rd := .x9) (v := b0 * a1) (by decide)
    (c2_fd 0x4c8 4 ⟨.MUL .x9 .x15 .x9⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x9, rfl, by
      dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx15, RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩)))))))))
  let r7 := r6.set .x9 (b0 * a1)
  have s7 := c2_step_alu3 (d := ⟨r7, mkCore2Mem st, csrs⟩) (rd := .x15) (v := b0 * a0) (by decide)
    (c2_fd 0x4cc 4 ⟨.MUL .x15 .x15 .x8⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x8, rfl, by
      dsimp only [r7, r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx15,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]⟩)))))))))
  let r8 := r7.set .x15 (b0 * a0)
  have s8 := c2_step_alu3 (d := ⟨r8, mkCore2Mem st, csrs⟩) (rd := .x14) (v := b1 * a0) (by decide)
    (c2_fd 0x4d0 4 ⟨.MUL .x14 .x14 .x8⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x8, rfl, by
      dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx14, RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]⟩)))))))))
  let r9 := r8.set .x14 (b1 * a0)
  let c0 := pv * b1 + b0 * a0
  have s9 := c2_step_alu3 (d := ⟨r9, mkCore2Mem st, csrs⟩) (rd := .x26) (v := c0) (by decide)
    (c2_fd 0x4d4 2 ⟨.ADD .x26 .x26 .x15⟩ (by decide +kernel))
    (Or.inl ⟨.x26, .x15, rfl, by
      dsimp only [r9, r8, r7, r6, c0]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]⟩)
  let r10 := r9.set .x26 c0
  let c1 := b0 * a1 + b1 * a0
  have s10 := c2_step_alu3 (d := ⟨r10, mkCore2Mem st, csrs⟩) (rd := .x9) (v := c1) (by decide)
    (c2_fd 0x4d6 2 ⟨.ADD .x9 .x9 .x14⟩ (by decide +kernel))
    (Or.inl ⟨.x9, .x14, rfl, by
      dsimp only [r10, r9, r8, r7, c1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]⟩)
  let r11 := r10.set .x9 c1
  have hr11Pres : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
      r11.get r = regs.get r := by
    intro r h8 h9 h10 h14 h15 h26
    dsimp only [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h26.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h26.symm,
      RegFile.get_set_of_ne _ h26.symm, RegFile.get_set_of_ne _ h26.symm,
      RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h9.symm,
      RegFile.get_set_of_ne _ h8.symm]
  have s11 := c2_step_lw_stack (regs := r11) (st := st) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by decide) (c2_fd 0x4d8 2 ⟨.LW .x14 { base := .x2, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [hr11Pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hx2]; decide)
  rw [hst1] at s11
  let r12 := r11.set .x14 (if accumMode then 1#32 else 0#32)
  have hbeq : (r12.get .x14 == r12.get .x0) = !accumMode := by
    dsimp only [r12]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
    cases accumMode <;> decide
  have s12 := c2_step_branch (d := ⟨r12, mkCore2Mem st, csrs⟩) (tgt := 0x4e4) (taken := !accumMode)
    (by decide) (by decide) (by decide)
    (c2_fd 0x4da 2 ⟨.BEQ .x14 .x0 (.int64 10)⟩ (by decide +kernel))
    (Or.inl ⟨.x14, .x0, rfl, hbeq⟩) (by decide)
  let rPair := bmacCorePair accumMode zu b0 b1 (st iA) (st i0) (st i1)
  have hMid : ∃ rM,
      C2Reach ⟨⟨r12, mkCore2Mem st, csrs⟩, Int64.ofNat (if !accumMode then 0x4e4 else 0x4da + 2)⟩
        ⟨⟨rM, mkCore2Mem st, csrs⟩, Int64.ofNat 0x4e4⟩
        (if accumMode then
          [ .fetch 0x4dc#32 2, .load (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p))) .W32
          , .fetch 0x4de#32 2, .load (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) + 4#32) .W32
          , .fetch 0x4e0#32 2, .fetch 0x4e2#32 2 ]
         else []) ∧
      rM.get .x26 = rPair.1 ∧ rM.get .x9 = rPair.2 ∧
      rM.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (p + 1))) ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
        rM.get r = regs.get r) := by
    cases accumMode
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      refine ⟨r12, C2Reach.refl _, ?_, ?_, ?_, ?_⟩
      · dsimp only [r12, r11, r10, rPair, bmacCorePair]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]
      · dsimp only [r12, r11, rPair, bmacCorePair]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      · dsimp only [r12, r11, r10, r9, r8, r7, r6, r5, r4, r3]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      · intro r h8 h9 h10 h14 h15 h26
        dsimp only [r12]; rw [RegFile.get_set_of_ne _ h14.symm]
        exact hr11Pres r h8 h9 h10 h14 h15 h26
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hr12_11 : r12.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) := by
        dsimp only [r12]; rw [RegFile.get_set_of_ne _ (by decide),
          hr11Pres .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hx11]
      have m0 := c2_step_lw_stack (regs := r12) (st := st) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x4dc 2 ⟨.LW .x15 { base := .x11, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [hr12_11]; dsimp only [i0]; wnf_omega)
      let rm1 := r12.set .x15 (st i0)
      have m1 := c2_step_lw_stack (regs := rm1) (st := st) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x4de 2 ⟨.LW .x14 { base := .x11, offset := .int64 4 }⟩ (by decide +kernel))
        (by dsimp only [rm1]; rw [RegFile.get_set_of_ne _ (by decide), hr12_11]; dsimp only [i1]
            wnf_omega)
      let rm2 := rm1.set .x14 (st i1)
      have m2 := c2_step_alu3 (d := ⟨rm2, mkCore2Mem st, csrs⟩) (rd := .x26) (v := c0 + st i0)
        (by decide) (c2_fd 0x4e0 2 ⟨.ADD .x26 .x26 .x15⟩ (by decide +kernel))
        (Or.inl ⟨.x26, .x15, rfl, by
          dsimp only [rm2, rm1, r12, r11, r10]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]⟩)
      let rm3 := rm2.set .x26 (c0 + st i0)
      have m3 := c2_step_alu3 (d := ⟨rm3, mkCore2Mem st, csrs⟩) (rd := .x9) (v := c1 + st i1)
        (by decide) (c2_fd 0x4e2 2 ⟨.ADD .x9 .x9 .x14⟩ (by decide +kernel))
        (Or.inl ⟨.x9, .x14, rfl, by
          dsimp only [rm3, rm2, rm1, r12, r11]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]⟩)
      let rm4 := rm3.set .x9 (c1 + st i1)
      have hM : C2Reach ⟨⟨r12, mkCore2Mem st, csrs⟩, Int64.ofNat (0x4da + 2)⟩
          ⟨⟨rm4, mkCore2Mem st, csrs⟩, Int64.ofNat 0x4e4⟩ _ := ((m0.trans m1).trans m2).trans m3
      have hA1 : (0x09e0#32 + BitVec.ofNat 32 (4 * i1.val)) =
          0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) + 4#32 := by dsimp only [i1]; wnf_omega
      refine ⟨rm4, by simpa only [i0, hA1, List.cons_append, List.nil_append] using hM,
        ?_, ?_, ?_, ?_⟩
      · dsimp only [rm4, rm3, rPair, bmacCorePair]; simp only [↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      · dsimp only [rm4, rPair, bmacCorePair]; simp only [↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]
      · dsimp only [rm4, rm3, rm2, rm1, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      · intro r h8 h9 h10 h14 h15 h26
        dsimp only [rm4, rm3, rm2, rm1, r12]
        rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h26.symm,
          RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h15.symm,
          RegFile.get_set_of_ne _ h14.symm]
        exact hr11Pres r h8 h9 h10 h14 h15 h26
  rcases hMid with ⟨rM, hMR, hrM26, hrM9, hrM10, hrMPres⟩
  have hrM11 : rM.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) :=
    (hrMPres .x11 (by decide) (by decide) (by decide) (by decide) (by
                                                                     decide) (by decide)).trans hx11
  have e0 := c2_step_sw_stack (regs := rM) (st := st) (csrs := csrs) (idx := i0) (by decide)
    (c2_fd 0x4e4 4 ⟨.SW .x26 { base := .x11, offset := .int64 0 }⟩ (by decide +kernel))
    (by rw [hrM11]; dsimp only [i0]; wnf_omega)
  rw [hrM26] at e0
  let st1 := c2StackSet st i0 rPair.1
  have e1 := c2_step_sw_stack (regs := rM) (st := st1) (csrs := csrs) (idx := i1) (by decide)
    (c2_fd 0x4e8 4 ⟨.SW .x9 { base := .x11, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [hrM11]; dsimp only [i1]; wnf_omega)
  rw [hrM9] at e1
  let st2 := c2StackSet st1 i1 rPair.2
  have e2 := c2_step_imm (d := ⟨rM, mkCore2Mem st2, csrs⟩) (rd := .x11)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (p + 1)))) (by decide)
    (c2_fd 0x4ec 2 ⟨.ADDI .x11 .x11 (.int64 8)⟩ (by decide +kernel))
    (Or.inl ⟨.x11, 8, rfl, by rw [hrM11]; wnf_omega⟩)
  let rF := rM.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (p + 1))))
  have e3 := c2_step_jr (d := ⟨rF, mkCore2Mem st2, csrs⟩) (ra := ra) (by decide) hraEven
    (c2_fd 0x4ee 2 ⟨.JALR .x0 .x1 (.int64 0)⟩ (by decide +kernel))
    (by dsimp only [rF]; rw [RegFile.get_set_of_ne _ (by decide),
      hrMPres .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx1])
  have hTot := ((((((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
    s7).trans s8).trans s9).trans s10).trans s11).trans s12).trans hMR).trans e0).trans e1).trans
    e2).trans e3
  have hA0 : 0x09e0#32 + BitVec.ofNat 32 (2 * hA0.val) =
      0x09e0#32 + BitVec.ofNat 32 (4 * (8 + p)) := by dsimp only [hA0]; wnf_omega
  have hA2 : 0x09e0#32 + BitVec.ofNat 32 (2 * hA1.val) =
      0x09e0#32 + BitVec.ofNat 32 (4 * (8 + p)) + 2#32 := by dsimp only [hA1]; wnf_omega
  have hA4 : 0x09e0#32 + BitVec.ofNat 32 (4 * (1 : Fin 392).val) = 0x09e0#32 + 4#32 := by decide
  have hA1 : 0x09e0#32 + BitVec.ofNat 32 (4 * i1.val) =
      0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)) + 4#32 := by dsimp only [i1]; wnf_omega
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  refine ⟨rF, hCast hTot (by
    simp only [c2BmacCoreLeak, hA0, hA2, i0, hA1, List.append_assoc, List.cons_append,
      List.nil_append]),
    by dsimp only [rF]; rw [RegFile.get_set_of_ne _ (by decide), hrM10],
    RegFile.get_set_same _ (by decide) _,
    fun r h8 h9 h10 h11 h14 h15 h26 => by
      dsimp only [rF]; rw [RegFile.get_set_of_ne _ h11.symm]
      exact hrMPres r h8 h9 h10 h14 h15 h26⟩

/-! ## 4. Pure `.Lbmac_after` + `.Lbmac_red` + Optional `scale_poly` (`0x400 → 0x070`) -/

/-- Packed 16-bit SWAR reduction of two 32-bit accumulators `(acc0, acc1)` via `mlkemQInv32`. -/
noncomputable def bmacRedWord (acc0 acc1 : BitVec 32) : BitVec 32 :=
  u32Mulhu (acc0 * 0x6ba8f301#32) 3329#32 ||| (u32Mulhu (acc1 * 0x6ba8f301#32) 3329#32 <<< 16)

theorem bmacRedWord_lanes (acc0 acc1 : BitVec 32) :
    let w := bmacRedWord acc0 acc1
    swarLo16 w.toNat = plantardU mlkemQ acc0.toNat mlkemQInv32 ∧
    swarHi16 w.toNat = plantardU mlkemQ acc1.toNat mlkemQInv32 ∧
    swarLo16 w.toNat < mlkemQ ∧ swarHi16 w.toNat < mlkemQ := by
  let p0 := u32Mulhu (acc0 * 0x6ba8f301#32) 3329#32
  let p1 := u32Mulhu (acc1 * 0x6ba8f301#32) 3329#32
  have hp0 : p0.toNat = plantardU mlkemQ acc0.toNat mlkemQInv32 :=
    plantardU_of_u32 acc0 0x6ba8f301#32
  have hp1 : p1.toNat = plantardU mlkemQ acc1.toNat mlkemQInv32 :=
    plantardU_of_u32 acc1 0x6ba8f301#32
  have hlt0 : p0.toNat < mlkemQ := by rw [hp0]
                                      exact (plantardU_qInv32_exact acc0.toNat acc0.isLt).1
  have hlt1 : p1.toNat < mlkemQ := by rw [hp1]
                                      exact (plantardU_qInv32_exact acc1.toNat acc1.isLt).1
  have hq : mlkemQ = 3329 := rfl
  have hp0lt : p0.toNat < 65536 := by omega
  have hp1lt : p1.toNat < 65536 := by omega
  have htoNat : (p0 ||| (p1 <<< 16)).toNat = p0.toNat + 65536 * p1.toNat := by wnf_omega
  dsimp only [bmacRedWord, swarLo16, swarHi16]
  rw [htoNat]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Stack transformation of `.Lbmac_red`: compresses 256-word `ACC` (`st[136..391]`) in-place
into 128-word packed SWAR `polyBuf true` (`st[136..263]`). -/
noncomputable def swarBmacRedStack (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  fun i =>
    if h : 136 ≤ i.val ∧ i.val < 264 then
      bmacRedWord (st ⟨136 + 2 * (i.val - 136), by omega⟩)
        (st ⟨136 + 2 * (i.val - 136) + 1, by omega⟩)
    else st i

/-- Full `.Lbmac_after` stack transform (optional `.Lbmac_red` + optional `scale_1400`). -/
noncomputable def swarBmacAfterStack (reduceMode scaleMode : Bool)
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  if reduceMode then
    let stR := swarBmacRedStack st
    if scaleMode then
      fun i => if 136 ≤ i.val ∧ i.val < 264 then swarPlantardWord (stR i) 0x97f44fac#32 else stR i
    else stR
  else st

/-- Secret-independent leakage trace of one `.Lbmac_red` iteration (`k < 128`). -/
noncomputable def c2BmacRedIterLeak (k : Nat) : LeakTrace 32 :=
  let srcA := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * k))
  let dstA := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))
  [ .fetch 0x414#32 2, .load srcA .W32
  , .fetch 0x416#32 2, .load (srcA + 4#32) .W32
  , .fetch 0x418#32 4, .fetch 0x41c#32 4, .fetch 0x420#32 4, .fetch 0x424#32 4
  , .fetch 0x428#32 4, .fetch 0x42c#32 2, .fetch 0x42e#32 2, .store dstA .W32
  , .fetch 0x430#32 2, .fetch 0x432#32 2
  , .fetch 0x434#32 4, .branch (decide (k + 1 ≠ 128)) ]

/-- Exact secret-independent leakage trace of `.Lbmac_after` (`0x400 → 0x070`). -/
noncomputable def c2BmacAfterLeak (reduceMode scaleMode : Bool) : LeakTrace 32 :=
  [ .fetch 0x400#32 2, .load (0x09e0#32 + BitVec.ofNat 32 (4 * 7)) .W32
  , .fetch 0x402#32 2, .fetch 0x404#32 4, .branch (!reduceMode) ] ++
  (if reduceMode then
    [ .fetch 0x408#32 2, .fetch 0x40a#32 2, .fetch 0x40c#32 4
    , .fetch 0x410#32 2, .load (0x09e0#32 + BitVec.ofNat 32 (4 * 4)) .W32
    , .fetch 0x412#32 2, .load (0x0758#32 + BitVec.ofNat 32 (4 * 0)) .W32 ] ++
    ((List.range 128).map c2BmacRedIterLeak).flatten ++
    [ .fetch 0x438#32 4, .load (0x09e0#32 + BitVec.ofNat 32 (4 * 7)) .W32
    , .fetch 0x43c#32 4, .fetch 0x440#32 4, .branch (!scaleMode) ] ++
    (if scaleMode then
      [ .fetch 0x444#32 4, .load (0x09e0#32 + BitVec.ofNat 32 (4 * 4)) .W32
      , .fetch 0x448#32 2, .fetch 0x44a#32 2, .load (0x0758#32 + BitVec.ofNat 32 (4 * 6)) .W32
      , .fetch 0x44c#32 2, .jump ] ++
      c2ScalePolyLeak false 0x44e#32 ++
      [ .fetch 0x44e#32 2, .jump ]
     else [])
   else [])

theorem c2BmacAfterLeak_safe (reduceMode scaleMode : Bool) :
    C2LeakSafe (c2BmacAfterLeak reduceMode scaleMode) := by
  have hRed : C2LeakSafe (((List.range 128).map c2BmacRedIterLeak).flatten) := by
    refine c2LeakSafe_flatten fun l hl => ?_
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    have hk128 : k < 128 := List.mem_range.mp hk
    have hd : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))).toNat < 0x1000 := by
      constructor <;> wnf_omega
    exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                          (c2LeakSafe_cons hd
                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                                  (c2LeakSafe_cons trivial c2LeakSafe_nil)))))))))))))))
  unfold c2BmacAfterLeak
  cases reduceMode
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact c2LeakSafe_check_events _ (by decide +kernel)
  · cases scaleMode
    · simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.append_nil,
        List.append_assoc]
      exact c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2LeakSafe_append hRed (c2LeakSafe_check_events _ (by decide +kernel))))
    · simp only [Bool.not_true, ↓reduceIte, List.append_assoc]
      refine c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2LeakSafe_append hRed
            (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
              (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
                (c2LeakSafe_append (c2ScalePolyLeak_safe false 0x44e#32)
                  (c2LeakSafe_check_events _ (by decide +kernel)))))))

/-- Pure `C2Reach` spec for `.Lbmac_after` (`0x400 → 0x070`). -/
theorem c2_bmac_after_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {arg : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst7 : st ⟨7, by decide⟩ = arg) :
    let reduceMode := (arg &&& 2#32) != 0#32
    let scaleMode := (arg &&& 32#32) != 0#32
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x400⟩
        ⟨⟨regs', mkCore2Mem (swarBmacAfterStack reduceMode scaleMode st), csrs⟩,
          Int64.ofNat 0x070⟩
        (c2BmacAfterLeak reduceMode scaleMode) ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 := by
  intro reduceMode scaleMode
  have s0 := c2_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨7, by decide⟩)
    (by decide) (c2_fd 0x400 2 ⟨.LW .x13 { base := .x2, offset := .int64 28 }⟩ (by decide +kernel))
    (by rw [hx2]; decide)
  rw [hst7] at s0; let r1 := regs.set .x13 arg
  have s1 := c2_step_imm (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x13) (v := arg &&& 2#32)
    (by decide) (c2_fd 0x402 2 ⟨.ANDI .x13 .x13 (.int64 2)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 2, rfl, by
      dsimp only [r1]; rw [RegFile.get_set_same _ (by decide)]; rfl⟩)))))
  let r2 := r1.set .x13 (arg &&& 2#32)
  have hbeqR : (r2.get .x13 == r2.get .x0) = !reduceMode := by
    dsimp only [r2, reduceMode]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
    simp [bne]
  have s2 := c2_step_branch (d := ⟨r2, mkCore2Mem st, csrs⟩) (tgt := 0x070) (taken := !reduceMode)
    (by decide) (by decide) (by decide)
    (c2_fd 0x404 4 ⟨.BEQ .x13 .x0 (.int64 (-916))⟩ (by decide +kernel))
    (Or.inl ⟨.x13, .x0, rfl, hbeqR⟩) (by decide)
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  by_cases hR : reduceMode = false
  · have hEq : swarBmacAfterStack reduceMode scaleMode st = st := by
      dsimp only [swarBmacAfterStack]; simp [hR]
    rw [hEq]; simp only [hR, Bool.not_false, ↓reduceIte] at s2
    refine ⟨r2, hCast ((s0.trans s1).trans s2) (by
      simp only [c2BmacAfterLeak, hR, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.cons_append, List.nil_append]),
      by dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx2],
      by dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx3]⟩
  · have hRT : reduceMode = true := by cases h : reduceMode <;> simp_all
    simp only [hRT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s2
    have hr2_2 : r2.get .x2 = 0x09e0#32 := by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx2]
    have hr2_3 : r2.get .x3 = 3329#32 := by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx3]
    have s3 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x10)
      (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
      (c2_fd 0x408 2 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide +kernel))
      (Or.inl ⟨.x2, 544, rfl, by rw [hr2_2]; decide⟩)
    let r3 := r2.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
    have s4 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x11)
      (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
      (c2_fd 0x40a 2 ⟨.ADDI .x11 .x2 (.int64 544)⟩ (by decide +kernel))
      (Or.inl ⟨.x2, 544, rfl, by
        dsimp only [r3]; rw [RegFile.get_set_of_ne _ (by decide), hr2_2]; decide⟩)
    let r4 := r3.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
    have s5 := c2_step_imm (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x12)
      (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 264)) (by decide)
      (c2_fd 0x40c 4 ⟨.ADDI .x12 .x11 (.int64 512)⟩ (by decide +kernel))
      (Or.inl ⟨.x11, 512, rfl, by
        dsimp only [r4]; rw [RegFile.get_set_same _ (by decide)]; decide⟩)
    let r5 := r4.set .x12 (0x09e0#32 + BitVec.ofNat 32 (4 * 264))
    have s6 := c2_step_lw_stack (regs := r5) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
      (by decide) (c2_fd 0x410 2 ⟨.LW .x14
        { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
      (by dsimp only [r5, r4, r3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr2_2]; decide)
    rw [hst4] at s6; let r6 := r5.set .x14 0x0758#32
    have s7 := c2_step_lw_rodata (regs := r6) (st := st) (csrs := csrs) (idx := ⟨0, by decide⟩)
      (by decide) (c2_fd 0x412 2 ⟨.LW .x14
        { base := .x14, offset := .int64 0 }⟩ (by decide +kernel))
      (by dsimp only [r6]; rw [RegFile.get_set_same _ (by decide)]; decide)
    rw [core2Rodata_header_ok.1] at s7; let r7 := r6.set .x14 0x6ba8f301#32
    -- 128-iteration `.Lbmac_red` loop (`0x414 → 0x438`)
    let Inv : Nat → MachineState 32 → Prop := fun k ms =>
      ∃ rfK stK, ms = ⟨⟨rfK, mkCore2Mem stK, csrs⟩,
        Int64.ofNat (if k = 128 then 0x438 else 0x414)⟩ ∧
        rfK.get .x2 = 0x09e0#32 ∧ rfK.get .x3 = 3329#32 ∧
        rfK.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * k)) ∧
        rfK.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k)) ∧
        rfK.get .x12 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) ∧
        rfK.get .x14 = 0x6ba8f301#32 ∧
        (∀ i : Fin 392, stK i =
          if h : 136 ≤ i.val ∧ i.val < 136 + k ∧ i.val < 264 then
            bmacRedWord (st ⟨136 + 2 * (i.val - 136), by omega⟩)
              (st ⟨136 + 2 * (i.val - 136) + 1, by omega⟩)
          else st i)
    obtain ⟨msF, hInvF, hLoop⟩ := c2Reach_loop (n := 128) (Inv := Inv) (Δf := c2BmacRedIterLeak)
      (s₀ := ⟨⟨r7, mkCore2Mem st, csrs⟩, Int64.ofNat 0x414⟩)
      ⟨r7, st, rfl,
        by dsimp only [r7, r6, r5, r4, r3]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr2_2],
        by dsimp only [r7, r6, r5, r4, r3]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr2_3],
        by dsimp only [r7, r6, r5, r4, r3]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
        by dsimp only [r7, r6, r5, r4]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)],
        by dsimp only [r7, r6, r5]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
        RegFile.get_set_same _ (by decide) _,
        fun i => by simp only [Nat.add_zero,
                      show ¬ (136 ≤ i.val ∧ i.val < 136 ∧ i.val < 264) by omega, ↓reduceDIte]⟩
      (fun k hk ms hInv => by
        rcases hInv with ⟨rfK, stK, rfl, hk2, hk3, hk10, hk11, hk12, hk14, hStK⟩
        simp only [show k ≠ 128 by omega, ↓reduceIte]
        let j0 : Fin 392 := ⟨136 + 2 * k, by omega⟩
        let j1 : Fin 392 := ⟨136 + 2 * k + 1, by omega⟩
        let jD : Fin 392 := ⟨136 + k, by omega⟩
        have hstJ0 : stK j0 = st j0 := by
          rw [hStK j0]
          simp only [j0, show ¬ (136 ≤ 136 + 2 * k ∧ 136 + 2 * k < 136 + k ∧
            136 + 2 * k < 264) by omega,
            ↓reduceDIte]
        have hstJ1 : stK j1 = st j1 := by
          rw [hStK j1]
          simp only [j1, show ¬ (136 ≤ 136 + 2 * k + 1 ∧ 136 + 2 * k + 1 < 136 + k ∧
            136 + 2 * k + 1 < 264) by omega,
            ↓reduceDIte]
        have b0 := c2_step_lw_stack (regs := rfK) (st := stK) (csrs := csrs) (idx := j0) (by decide)
          (c2_fd 0x414 2 ⟨.LW .x13 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
          (by rw [hk10]; dsimp only [j0]; wnf_omega)
        rw [hstJ0] at b0; let f1 := rfK.set .x13 (st j0)
        have b1 := c2_step_lw_stack (regs := f1) (st := stK) (csrs := csrs) (idx := j1) (by decide)
          (c2_fd 0x416 2 ⟨.LW .x15 { base := .x10, offset := .int64 4 }⟩ (by decide +kernel))
          (by dsimp only [f1]; rw [RegFile.get_set_of_ne _ (by decide), hk10]; dsimp only [j1]
              wnf_omega)
        rw [hstJ1] at b1; let f2 := f1.set .x15 (st j1)
        have b2 := c2_step_alu3 (d := ⟨f2, mkCore2Mem stK, csrs⟩) (rd := .x13)
          (v := st j0 * 0x6ba8f301#32) (by decide)
          (c2_fd 0x418 4 ⟨.MUL .x13 .x13 .x14⟩ (by decide +kernel))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x14, rfl,
            by
            dsimp only [f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), hk14]⟩)))))))))
        let f3 := f2.set .x13 (st j0 * 0x6ba8f301#32)
        have b3 := c2_step_alu3 (d := ⟨f3, mkCore2Mem stK, csrs⟩) (rd := .x15)
          (v := st j1 * 0x6ba8f301#32) (by decide)
          (c2_fd 0x41c 4 ⟨.MUL .x15 .x15 .x14⟩ (by decide +kernel))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x14, rfl,
            by
            dsimp only [f3, f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                                            hk14]⟩)))))))))
        let f4 := f3.set .x15 (st j1 * 0x6ba8f301#32)
        let p0 := u32Mulhu (st j0 * 0x6ba8f301#32) 3329#32
        have b4 := c2_step_alu3 (d := ⟨f4, mkCore2Mem stK, csrs⟩) (rd := .x13) (v := p0) (by decide)
          (c2_fd 0x420 4 ⟨.MULHU .x13 .x13 .x3⟩ (by decide +kernel))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x13, .x3, rfl,
            by
            dsimp only [f4, f3, f2, f1, p0]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), hk3]⟩)))))))))
        let f5 := f4.set .x13 p0
        let p1 := u32Mulhu (st j1 * 0x6ba8f301#32) 3329#32
        have b5 := c2_step_alu3 (d := ⟨f5, mkCore2Mem stK, csrs⟩) (rd := .x15) (v := p1) (by decide)
          (c2_fd 0x424 4 ⟨.MULHU .x15 .x15 .x3⟩ (by decide +kernel))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, .x3, rfl,
            by
            dsimp only [f5, f4, f3, f2, f1, p1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                                            hk3]⟩)))))))))
        let f6 := f5.set .x15 p1
        have b6 := c2_step_imm (d := ⟨f6, mkCore2Mem stK, csrs⟩) (rd := .x15) (v := p1 <<< 16)
          (by decide) (c2_fd 0x428 4 ⟨.SLLI .x15 .x15 16⟩ (by decide +kernel))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, 16, rfl, by decide, by
            dsimp only [f6]; rw [RegFile.get_set_same _ (by decide)]⟩))))))
        let f7 := f6.set .x15 (p1 <<< 16)
        have b7 := c2_step_alu3 (d := ⟨f7, mkCore2Mem stK, csrs⟩) (rd := .x13)
          (v := bmacRedWord (st j0) (st j1)) (by decide)
          (c2_fd 0x42c 2 ⟨.OR .x13 .x13 .x15⟩ (by decide +kernel))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x15, rfl, by
            dsimp only [f7, f6, f5, bmacRedWord, p0, p1]
            rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]⟩)))))
        let f8 := f7.set .x13 (bmacRedWord (st j0) (st j1))
        have hf8Pres : ∀ r, r ≠ .x13 → r ≠ .x15 → f8.get r = rfK.get r := by
          intro r h13 h15; dsimp only [f8, f7, f6, f5, f4, f3, f2, f1]
          rw [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h15.symm,
            RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h13.symm,
            RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h13.symm,
            RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h13.symm]
        have b8 := c2_step_sw_stack (regs := f8) (st := stK) (csrs := csrs) (idx := jD) (by decide)
          (c2_fd 0x42e 2 ⟨.SW .x13 { base := .x11, offset := .int64 0 }⟩ (by decide +kernel))
          (by rw [hf8Pres .x11 (by decide) (by decide), hk11]; dsimp only [jD]; wnf_omega)
        rw [RegFile.get_set_same _ (by decide)] at b8
        let stK' := c2StackSet stK jD (bmacRedWord (st j0) (st j1))
        have b9 := c2_step_imm (d := ⟨f8, mkCore2Mem stK', csrs⟩) (rd := .x10)
          (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (k + 1)))) (by decide)
          (c2_fd 0x430 2 ⟨.ADDI .x10 .x10 (.int64 8)⟩ (by decide +kernel))
          (Or.inl ⟨.x10, 8, rfl, by rw [hf8Pres .x10 (by decide) (by decide), hk10]; wnf_omega⟩)
        let f9 := f8.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (k + 1))))
        have b10 := c2_step_imm (d := ⟨f9, mkCore2Mem stK', csrs⟩) (rd := .x11)
          (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1)))) (by decide)
          (c2_fd 0x432 2 ⟨.ADDI .x11 .x11 (.int64 4)⟩ (by decide +kernel))
          (Or.inl ⟨.x11, 4, rfl, by
            dsimp only [f9]; rw [RegFile.get_set_of_ne _ (by decide),
              hf8Pres .x11 (by decide) (by decide), hk11]; wnf_omega⟩)
        let f10 := f9.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1))))
        have hbne : (f10.get .x11 != f10.get .x12) = decide (k + 1 ≠ 128) := by
          dsimp only [f10, f9]; rw [RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hf8Pres .x12 (by decide) (by decide), hk12]
          by_cases he : k + 1 = 128
          · rw [he]; simp only [ne_eq, not_true_eq_false, decide_false]; decide
          · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1))) ≠
                0x09e0#32 + BitVec.ofNat 32 (4 * 264) := by
              intro h; have h1 := congrArg BitVec.toNat h
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
            simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
        have b11 := c2_step_branch (d := ⟨f10, mkCore2Mem stK', csrs⟩) (tgt := 0x414)
          (taken := decide (k + 1 ≠ 128)) (by decide) (by decide) (by decide)
          (c2_fd 0x434 4 ⟨.BNE .x11 .x12 (.int64 (-32))⟩ (by decide +kernel))
          (Or.inr (Or.inl ⟨.x11, .x12, rfl, hbne⟩)) (by decide)
        have hPcI : (if decide (k + 1 ≠ 128) = true then 0x414 else 0x434 + 4) =
            if k + 1 = 128 then 0x438 else 0x414 := by by_cases h : k + 1 = 128 <;> simp [h]
        rw [hPcI] at b11
        have hA1 : 0x09e0#32 + BitVec.ofNat 32 (4 * j1.val) =
            0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * k)) + 4#32 := by dsimp only [j1]; wnf_omega
        refine ⟨_, ⟨f10, stK', rfl,
          by dsimp only [f10, f9]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hf8Pres .x2 (by decide) (by decide), hk2],
          by dsimp only [f10, f9]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hf8Pres .x3 (by decide) (by decide), hk3],
          by dsimp only [f10]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)],
          RegFile.get_set_same _ (by decide) _,
          by dsimp only [f10, f9]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hf8Pres .x12 (by decide) (by decide), hk12],
          by dsimp only [f10, f9]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hf8Pres .x14 (by decide) (by decide), hk14],
          fun i => by
            dsimp only [stK']
            by_cases hi : i = jD
            · subst hi
              have hjv : jD.val = 136 + k := rfl
              rw [c2StackSet_same, dite_eq_left (by omega)]
              have heq0 : (⟨136 + 2 * (jD.val - 136), by omega⟩ : Fin 392) = j0 :=
                Fin.ext (by change 136 + 2 * (jD.val - 136) = 136 + 2 * k; omega)
              have heq1 : (⟨136 + 2 * (jD.val - 136) + 1, by omega⟩ : Fin 392) = j1 :=
                Fin.ext (by change 136 + 2 * (jD.val - 136) + 1 = 136 + 2 * k + 1; omega)
              rw [heq0, heq1]
            · rw [c2StackSet_ne stK hi, hStK i]
              have hne : i.val ≠ 136 + k := fun h => hi (Fin.ext h)
              by_cases h1 : 136 ≤ i.val ∧ i.val < 136 + k ∧ i.val < 264
              · simp [h1, show i.val < 136 + (k + 1) by omega]
              · simp [h1, show ¬ (136 ≤ i.val ∧ i.val < 136 + (k + 1) ∧ i.val < 264) by omega]⟩,
          hCast (((((((((((b0.trans b1).trans b2).trans b3).trans b4).trans b5).trans b6).trans
            b7).trans b8).trans b9).trans b10).trans b11)
            (by simp only [c2BmacRedIterLeak, j0, jD, hA1, List.cons_append, List.nil_append])⟩)
    rcases hInvF with ⟨rfF, stF, rfl, hrfF2, hrfF3, _, _, _, _, hStF⟩
    simp only [↓reduceIte] at hLoop
    have hStFEq : stF = swarBmacRedStack st := funext fun i => by
      rw [hStF i]; unfold swarBmacRedStack
      by_cases h : 136 ≤ i.val ∧ i.val < 264 <;> simp [h]
    subst hStFEq
    have hstR4 : swarBmacRedStack st ⟨4, by decide⟩ = 0x0758#32 := by
      unfold swarBmacRedStack; exact hst4
    have hstR7 : swarBmacRedStack st ⟨7, by decide⟩ = arg := by
      unfold swarBmacRedStack; exact hst7
    have p0 := c2_step_lw_stack (regs := rfF) (st := swarBmacRedStack st) (csrs := csrs)
      (idx := ⟨7, by decide⟩) (by decide)
      (c2_fd 0x438 4 ⟨.LW .x13 { base := .x2, offset := .int64 28 }⟩ (by decide +kernel))
      (by rw [hrfF2]; decide)
    rw [hstR7] at p0; let rp1 := rfF.set .x13 arg
    have p1 := c2_step_imm (d := ⟨rp1, mkCore2Mem (swarBmacRedStack st), csrs⟩) (rd := .x13)
      (v := arg &&& 32#32) (by decide)
      (c2_fd 0x43c 4 ⟨.ANDI .x13 .x13 (.int64 32)⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 32, rfl, by
        dsimp only [rp1]; rw [RegFile.get_set_same _ (by decide)]; rfl⟩)))))
    let rp2 := rp1.set .x13 (arg &&& 32#32)
    have hbeqS : (rp2.get .x13 == rp2.get .x0) = !scaleMode := by
      dsimp only [rp2, scaleMode]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
      simp [bne]
    have p2 := c2_step_branch (d := ⟨rp2, mkCore2Mem (swarBmacRedStack st), csrs⟩) (tgt := 0x070)
      (taken := !scaleMode) (by decide) (by decide) (by decide)
      (c2_fd 0x440 4 ⟨.BEQ .x13 .x0 (.int64 (-976))⟩ (by decide +kernel))
      (Or.inl ⟨.x13, .x0, rfl, hbeqS⟩) (by decide)
    have hPre := (((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans hLoop
    by_cases hS : scaleMode = false
    · have hEq : swarBmacAfterStack reduceMode scaleMode st = swarBmacRedStack st := by
        dsimp only [swarBmacAfterStack]; simp [hRT, hS]
      rw [hEq]; simp only [hS, Bool.not_false, ↓reduceIte] at p2
      refine ⟨rp2, hCast (((hPre.trans p0).trans p1).trans p2) (by
        simp only [c2BmacAfterLeak, hRT, hS, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]),
        by dsimp only [rp2, rp1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hrfF2],
        by dsimp only [rp2, rp1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hrfF3]⟩
    · have hST : scaleMode = true := by cases h : scaleMode <;> simp_all
      simp only [hST, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at p2
      have hrp2_2 : rp2.get .x2 = 0x09e0#32 := by
        dsimp only [rp2, rp1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hrfF2]
      have hrp2_3 : rp2.get .x3 = 3329#32 := by
        dsimp only [rp2, rp1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hrfF3]
      have q0 := c2_step_lw_stack (regs := rp2) (st := swarBmacRedStack st) (csrs := csrs)
        (idx := ⟨4, by decide⟩) (by decide)
        (c2_fd 0x444 4 ⟨.LW .x12 { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
        (by rw [hrp2_2]; decide)
      rw [hstR4] at q0; let rq1 := rp2.set .x12 0x0758#32
      have q1 := c2_step_imm (d := ⟨rq1, mkCore2Mem (swarBmacRedStack st), csrs⟩) (rd := .x10)
        (v := polyBufAddr false) (by decide)
        (c2_fd 0x448 2 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide +kernel))
        (Or.inl ⟨.x2, 544, rfl, by
          dsimp only [rq1]; rw [RegFile.get_set_of_ne _ (by decide), hrp2_2]; decide⟩)
      let rq2 := rq1.set .x10 (polyBufAddr false)
      have q2 := c2_step_lw_rodata (regs := rq2) (st := swarBmacRedStack st) (csrs := csrs)
        (idx := ⟨6, by decide⟩) (by decide)
        (c2_fd 0x44a 2 ⟨.LW .x11 { base := .x12, offset := .int64 24 }⟩ (by decide +kernel))
        (by dsimp only [rq2, rq1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]; decide)
      rw [core2Rodata_header_ok.2.2.2.2.2.2.1] at q2
      let rq3 := rq2.set .x11 0x97f44fac#32
      have q3 := c2_step_jal (d := ⟨rq3, mkCore2Mem (swarBmacRedStack st), csrs⟩) (tgt := 0x108)
        (by decide) (by decide) (by decide)
        (c2_fd 0x44c 2 ⟨.JAL .x1 (.int64 (-836))⟩ (by decide +kernel)) (by decide)
      let rq4 := rq3.set .x1 0x44e#32
      obtain ⟨rq5, hSc, hScPres⟩ := c2_scale_poly_spec (regs := rq4) (st := swarBmacRedStack st)
        (csrs := csrs) (buf := false) (zu := 0x97f44fac#32) (ra := 0x44e#32)
        (by dsimp only [rq4]; exact RegFile.get_set_same _ (by decide) _)
        (by decide)
        (by dsimp only [rq4, rq3, rq2, rq1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hrp2_3])
        (by dsimp only [rq4, rq3, rq2]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
        (by dsimp only [rq4, rq3]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
      have hStFin : (fun i : Fin 392 =>
          if polyBufWordOff false ≤ i.val ∧ i.val < polyBufWordOff false + 128 then
            swarPlantardWord (swarBmacRedStack st i) 0x97f44fac#32
          else swarBmacRedStack st i) = swarBmacAfterStack reduceMode scaleMode st := by
        funext i; dsimp only [swarBmacAfterStack, polyBufWordOff]
        simp [hRT, hST]
      rw [hStFin] at hSc
      have q4 := c2_step_jal (d := ⟨rq5, mkCore2Mem (swarBmacAfterStack reduceMode scaleMode st),
          csrs⟩) (tgt := 0x070) (by decide) (by decide) (by decide)
        (c2_fd 0x44e 2 ⟨.JAL .x0 (.int64 (-990))⟩ (by decide +kernel)) (by decide)
      rw [RegFile.set_x0] at q4
      refine ⟨rq5, hCast (((((((((hPre.trans p0).trans p1).trans p2).trans q0).trans q1).trans
        q2).trans q3).trans hSc).trans q4) (by
          simp only [c2BmacAfterLeak, hRT, hST, Bool.not_true, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append]),
        by rw [hScPres .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
           dsimp only [rq4, rq3, rq2, rq1]; rw [RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), hrp2_2],
        by rw [hScPres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
           dsimp only [rq4, rq3, rq2, rq1]; rw [RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), hrp2_3]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
