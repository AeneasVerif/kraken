/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarSPhasesA
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Assembly-Level Functional & CT Verification of `ed25519_4core_scalar_s` (`Ed25519_1Bio.ScalarS`)

Full zero-Kraken-TCB verification directly on the **exact linked bytes** of
`ImageDataEd25519.ed25519_4core_scalar_s`:
- For ANY 8-word inputs `(r, h, a)` with `limbs32Val r + limbs32Val h * limbs32Val a < 2^508`
  (covering all Ed25519 signing inputs `r < 2^256, h < edL, a < 2^255`), running
  `ed25519_4core_scalar_s` on `BioIsa.stepCore` executes **1,518 exact steps** along the
  secret-independent fixed PC trace `scalarS_pcs`, pushes exact `(r + h * a) % edL`
  (`Ed25519.edScalarMulAddBytes`) to FIFO2, pushes the 30-bit cycle delta to FIFO3, traps at
  `0xea0`, and preserves `.text`/`.rodata` & shared frame.
- **Top-level ZERO-Kraken headlines:**
  1. `ed25519_4core_scalar_s_bioCoreExec`
  2. `ed25519_4core_scalar_s_uniform_pc_ct`
  3. `ed25519_4core_scalar_s_bioSystemSteps`
  4. `ed25519_4core_scalar_s_qPicoRv32`
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes)

@[expose] public section

private theorem qHi_barrett_finish
    (Q Qlo Qhi Mlo Mmid Mhi rem qOut bLo : Nat) (c7 : BitVec 32)
    (hQlt : Q < 2 ^ 256) (hQsplit : Q = Qlo + 2 ^ 128 * Qhi)
    (hMloLt : Mlo < 2 ^ 128) (hremLt : rem < 2 ^ 128) (hqOutLt : qOut < 2 ^ 256)
    (hc7 : c7 = 0#32 ∨ c7 = 1#32 ∨ c7 = BitVec.ofInt 32 (-1) ∨ c7 = BitVec.ofInt 32 (-2))
    (hMsplit : edMu508Lo * Q = Mlo + 2 ^ 128 * Mmid + 2 ^ 256 * Mhi)
    (hremEq : rem + (Qlo * 2) % 2 ^ 128 = Mmid + bLo * 2 ^ 128)
    (hchInt : (qOut : Int) + 2 ^ 256 * c7.toInt =
      (Q : Int) + (Mhi : Int) - (((Q * 2) / 2 ^ 128 : Nat) : Int) - (bLo : Int)) :
    qOut = (Q * edMu508) / 2 ^ 256 := by
  have hQ2mod : (Q * 2) % 2 ^ 128 = (Qlo * 2) % 2 ^ 128 := by
    rw [hQsplit, Nat.add_mul, show 2 ^ 128 * Qhi * 2 = (Qhi * 2) * 2 ^ 128 by ac_rfl,
      Nat.add_mul_mod_self_right]
  have hdmQ2 : Q * 2 = 2 ^ 128 * ((Q * 2) / 2 ^ 128) + (Q * 2) % 2 ^ 128 := by
    have := Nat.div_add_mod (Q * 2) (2 ^ 128); omega
  have hProdEq : ((Q * edMu508 : Nat) : Int) =
      2 ^ 256 * ((qOut : Int) + 2 ^ 256 * c7.toInt) + ((Mlo + 2 ^ 128 * rem : Nat) : Int) := by
    have hQmul : Q * 2 ^ 129 = 2 ^ 128 * (Q * 2) := by rw [Nat.pow_succ 2 128]; ac_rfl
    have hmulInt : ((Q * edMu508 : Nat) : Int) =
        ((Q * 2 ^ 256 + edMu508Lo * Q : Nat) : Int) - ((Q * 2 ^ 129 : Nat) : Int) := by
      have h129 : 2 ^ 129 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      have hEq1 : edMu508 + 2 ^ 129 = 2 ^ 256 + edMu508Lo := by
        rw [edMu508_algebraic_eq, Nat.add_right_comm, Nat.sub_add_cancel h129]
      have hEq : Q * edMu508 + Q * 2 ^ 129 = Q * 2 ^ 256 + edMu508Lo * Q := by
        have := congrArg (Q * ·) hEq1
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm Q edMu508Lo] at this
        exact this
      omega
    rw [hmulInt, hMsplit, hQmul, hdmQ2, hQ2mod]
    have h1 := congrArg (fun n : Nat => (n : Int)) hremEq
    have h2 := congrArg (fun z : Int => (2 ^ 256 : Int) * z) hchInt
    have hpow1 : (2 ^ 128 : Int) * (2 ^ 128 : Int) = 2 ^ 256 := by rw [← Int.pow_add]
    have hcPow : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by simp
    simp only [Int.natCast_add, Int.natCast_mul, hcPow] at h1 ⊢
    have hsub1 : (2 ^ 128 : Int) * ((2 ^ 128 : Int) * (((Q * 2) / 2 ^ 128 : Nat) : Int) +
        (((Qlo * 2) % 2 ^ 128 : Nat) : Int)) =
        (2 ^ 256 : Int) * (((Q * 2) / 2 ^ 128 : Nat) : Int) +
        (2 ^ 128 : Int) * (((Qlo * 2) % 2 ^ 128 : Nat) : Int) := by
      rw [Int.mul_add, ← Int.mul_assoc, hpow1]
    rw [hsub1]
    have h1' := congrArg (fun z : Int => (2 ^ 128 : Int) * z) h1
    rw [Int.mul_add, Int.mul_add] at h1'
    have hp1 : (2 ^ 128 : Int) * ((bLo : Int) * 2 ^ 128) = (2 ^ 256 : Int) * (bLo : Int) := by
      rw [Int.mul_comm (bLo : Int), ← Int.mul_assoc, hpow1]
    rw [hp1] at h1'
    have hq256 : (Q : Int) * (2 ^ 256 : Int) = (2 ^ 256 : Int) * (Q : Int) := Int.mul_comm _ _
    rw [hq256]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add (2 ^ 256 : Int) (Q : Int)] at h2
    have hlin : ∀ (a b c d e f g h i : Int),
        a = b + c - d - e → f + g = h + e →
        b + (i + h + c) - (d + g) = a + (i + f) := by intros; omega
    exact hlin _ _ _ _ _ _ _ _ _ h2 h1'
  have hrem256 : Mlo + 2 ^ 128 * rem < 2 ^ 256 := by
    have : 2 ^ 128 * rem + 2 ^ 128 ≤ 2 ^ 128 * 2 ^ 128 := by
      have := Nat.mul_le_mul_left (2 ^ 128) (Nat.succ_le_of_lt hremLt)
      rw [Nat.mul_succ] at this; exact this
    have : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by rw [← Nat.pow_add]
    omega
  have hMuLt : edMu508 < 2 ^ 256 := by decide +kernel
  have hQmuLt : Q * edMu508 < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul_of_lt_of_lt hQlt hMuLt
  have hcPow : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by simp
  have hc7Zero : c7.toInt = 0 := by
    have h1 : ((Q * edMu508 : Nat) : Int) < (2 ^ 256 : Int) * (2 ^ 256 : Int) := by
      have := Int.ofNat_lt.mpr hQmuLt
      simpa only [Int.natCast_mul, hcPow] using this
    have h2 : (0 : Int) ≤ ((Q * edMu508 : Nat) : Int) := Int.natCast_nonneg _
    have h3 : (qOut : Int) < (2 ^ 256 : Int) := by
      have := Int.ofNat_lt.mpr hqOutLt; simpa only [hcPow] using this
    have h4 : ((Mlo + 2 ^ 128 * rem : Nat) : Int) < (2 ^ 256 : Int) := by
      have := Int.ofNat_lt.mpr hrem256; simpa only [hcPow] using this
    have h5 : (2 ^ 256 : Int) * ((qOut : Int) + 2 ^ 256 * c7.toInt) =
        (2 ^ 256 : Int) * (qOut : Int) + ((2 ^ 256 : Int) * (2 ^ 256 : Int)) * c7.toInt := by
      rw [Int.mul_add, ← Int.mul_assoc]
    rw [h5] at hProdEq
    have hB : (0 : Int) < (2 ^ 256 : Int) := by
      have := Int.ofNat_lt.mpr (Nat.pow_pos (by decide) : 0 < 2 ^ 256)
      simpa only [hcPow, show ((0 : Nat) : Int) = 0 from rfl] using this
    rcases hc7 with h | h | h | h <;> rw [h] at hProdEq ⊢
    · rfl
    · exfalso; have h1' : (1#32 : BitVec 32).toInt = 1 := rfl; rw [h1', Int.mul_one] at hProdEq
      have hnn : (0 : Int) ≤ (2 ^ 256 : Int) * (qOut : Int) :=
        Int.mul_nonneg (Int.le_of_lt hB) (Int.natCast_nonneg _)
      have hnn2 : (0 : Int) ≤ ((Mlo + 2 ^ 128 * rem : Nat) : Int) := Int.natCast_nonneg _
      omega
    · exfalso; have h1' : (BitVec.ofInt 32 (-1)).toInt = -1 := rfl; rw [h1'] at hProdEq
      have hmul : (2 ^ 256 : Int) * (qOut : Int) + (2 ^ 256 : Int) ≤
        (2 ^ 256 : Int) * (2 ^ 256 : Int) := by
        have :=
          Int.mul_le_mul_of_nonneg_left (show (qOut : Int) + 1 ≤ 2 ^ 256 by omega) (Int.le_of_lt hB)
        rw [Int.mul_add, Int.mul_one] at this; exact this
      have hneg : ((2 ^ 256 : Int) * (2 ^ 256 : Int)) * (-1) =
        -((2 ^ 256 : Int) * (2 ^ 256 : Int)) := by omega
      omega
    · exfalso; have h1' : (BitVec.ofInt 32 (-2)).toInt = -2 := rfl; rw [h1'] at hProdEq
      have hmul : (2 ^ 256 : Int) * (qOut : Int) + (2 ^ 256 : Int) ≤
        (2 ^ 256 : Int) * (2 ^ 256 : Int) := by
        have :=
          Int.mul_le_mul_of_nonneg_left (show (qOut : Int) + 1 ≤ 2 ^ 256 by omega) (Int.le_of_lt hB)
        rw [Int.mul_add, Int.mul_one] at this; exact this
      have hpos : (0 : Int) ≤ (2 ^ 256 : Int) * (2 ^ 256 : Int) :=
        Int.mul_nonneg (Int.le_of_lt hB) (Int.le_of_lt hB)
      omega
  rw [hc7Zero, Int.mul_zero, Int.add_zero] at hProdEq
  have hProdNat : Q * edMu508 = 2 ^ 256 * qOut + (Mlo + 2 ^ 128 * rem) := by
    have : ((Q * edMu508 : Nat) : Int) = ((2 ^ 256 * qOut + (Mlo + 2 ^ 128 * rem) : Nat) : Int) :=
      by
      simpa only [Int.natCast_add, Int.natCast_mul, hcPow] using hProdEq
    exact Int.ofNat.inj this
  rw [hProdNat, Nat.mul_add_div (Nat.pow_pos (by decide) : 0 < 2 ^ 256), Nat.div_eq_of_lt hrem256,
    Nat.add_zero]

/-- Phase 3b-high (`qHiOps`): computes exact Barrett quotient
`q[0..7] = ((q1 << 256) + M - (q1 << 129)) >> 256 = (q1 * edMu508) / 2^256` into `192..223(sp)`. -/
theorem execOpsPure_qHi (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32)
    (hbLo : fs.getR .x5 = 0#32 ∨ fs.getR .x5 = 1#32)
    (ha4 : fs.getR .x14 = fs.mem (BitVec.ofNat 10 999))
    (rem : Nat) (hremLt : rem < 2 ^ 128)
    (hremEq : rem + (limbs32Val [fs.mem (BitVec.ofNat 10 996), fs.mem (BitVec.ofNat 10 997),
      fs.mem (BitVec.ofNat 10 998), fs.mem (BitVec.ofNat 10 999)] * 2) % 2 ^ 128 =
      limbs32Val [fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
        fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979)] + (fs.getR .x5).toNat * 2 ^ 128)
    (hM : limbs32Val ((List.range 12).map fun i => fs.mem (BitVec.ofNat 10 (972 + i))) =
      edMu508Lo * limbs32Val ((List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (996 + i)))) :
    let fs' := execOpsPure qHiOps fs
    opsReady ed25519_4core_scalar_s.imageBytes qHiOps fs ∧
    limbs32Val ((List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (1004 + i))) =
      (limbs32Val ((List.range 8).map fun i =>
        fs.mem (BitVec.ofNat 10 (996 + i))) * edMu508) / 2 ^ 256 ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < 1004 ∨ 1012 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hStep : ∀ (idx : Nat) (s : FastState), idx < 4 → s.getR .x2 = 0x00000ef0#32 →
      (s.getR .x5 = 0#32 ∨ s.getR .x5 = 1#32 ∨ s.getR .x5 = BitVec.ofInt 32 (-1) ∨
        s.getR .x5 = BitVec.ofInt 32 (-2)) →
      let s' := execOpsPure (qHiStepOps idx) s
      let sub := (s.mem (BitVec.ofNat 10 (1000 + idx)) <<< 1) ||| (s.getR .x14 >>> 31)
      opsReady ed25519_4core_scalar_s.imageBytes (qHiStepOps idx) s ∧
      (s'.getR .x5 = 0#32 ∨ s'.getR .x5 = 1#32 ∨ s'.getR .x5 = BitVec.ofInt 32 (-1) ∨
        s'.getR .x5 = BitVec.ofInt 32 (-2)) ∧
      ((s'.mem (BitVec.ofNat 10 (1004 + idx))).toNat : Int) + 2 ^ 32 * (s'.getR .x5).toInt =
        ((s.mem (BitVec.ofNat 10 (996 + idx))).toNat : Int) +
        ((s.mem (BitVec.ofNat 10 (980 + idx))).toNat : Int) -
        (sub.toNat : Int) + (s.getR .x5).toInt ∧
      s'.getR .x14 = s.mem (BitVec.ofNat 10 (1000 + idx)) ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      (∀ a, a ≠ BitVec.ofNat 10 (1004 + idx) → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro idx s hidx hspS hc
    have haA : (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (996 + idx) := by
      simpa only [show 160 + 4 * idx = 4 * (40 + idx) by omega,
        show 956 + (40 + idx) = 996 + idx by omega] using stack_addr_eq (40 + idx) (by omega)
    have haB : (0x00000ef0#32 + BitVec.ofNat 32 (96 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (980 + idx) := by
      simpa only [show 96 + 4 * idx = 4 * (24 + idx) by omega,
        show 956 + (24 + idx) = 980 + idx by omega] using stack_addr_eq (24 + idx) (by omega)
    have haS : (0x00000ef0#32 + BitVec.ofNat 32 (176 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (1000 + idx) := by
      simpa only [show 176 + 4 * idx = 4 * (44 + idx) by omega,
        show 956 + (44 + idx) = 1000 + idx by omega] using stack_addr_eq (44 + idx) (by omega)
    have haD : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (1004 + idx) := by
      simpa only [show 192 + 4 * idx = 4 * (48 + idx) by omega,
        show 956 + (48 + idx) = 1004 + idx by omega] using stack_addr_eq (48 + idx) (by omega)
    have hokA := stack_addr_ok (40 + idx) (by omega)
    have hokB := stack_addr_ok (24 + idx) (by omega)
    have hokS := stack_addr_ok (44 + idx) (by omega)
    have hokD := stack_addr_ok (48 + idx) (by omega)
    rw [show 4 * (40 + idx) = 160 + 4 * idx by omega] at hokA
    rw [show 4 * (24 + idx) = 96 + 4 * idx by omega] at hokB
    rw [show 4 * (44 + idx) = 176 + 4 * idx by omega] at hokS
    rw [show 4 * (48 + idx) = 192 + 4 * idx by omega] at hokD
    dsimp only [qHiStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, BitVec.zero_add,
      hspS, haA, haB, haS, haD, mem_writeMem_ite, mem_setR,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
    have hsc := bv32_signed_carry_step
      (s.mem (BitVec.ofNat 10 (996 + idx))) (s.mem (BitVec.ofNat 10 (980 + idx)))
      ((s.mem (BitVec.ofNat 10 (1000 + idx)) <<< 1) ||| (s.getR .x14 >>> 31)) (s.getR .x5) hc
    refine ⟨⟨⟨hokA.2.1, hokA.2.2⟩, ⟨hokB.2.1, hokB.2.2⟩, ⟨hokS.2.1, hokS.2.2⟩, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hokD, trivial⟩, hsc.1, hsc.2, trivial, trivial, fun a ha => by simp [ha],
      trivial, trivial, trivial, trivial⟩
  have hStep4 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
      (s.getR .x5 = 0#32 ∨ s.getR .x5 = 1#32 ∨ s.getR .x5 = BitVec.ofInt 32 (-1) ∨
        s.getR .x5 = BitVec.ofInt 32 (-2)) →
      let s' := execOpsPure qHi4Ops s
      opsReady ed25519_4core_scalar_s.imageBytes qHi4Ops s ∧
      (s'.getR .x5 = 0#32 ∨ s'.getR .x5 = 1#32 ∨ s'.getR .x5 = BitVec.ofInt 32 (-1) ∨
        s'.getR .x5 = BitVec.ofInt 32 (-2)) ∧
      ((s'.mem (BitVec.ofNat 10 1008)).toNat : Int) + 2 ^ 32 * (s'.getR .x5).toInt =
        ((s.mem (BitVec.ofNat 10 1000)).toNat : Int) + 0 -
        ((s.getR .x14 >>> 31).toNat : Int) + (s.getR .x5).toInt ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      (∀ a, a ≠ BitVec.ofNat 10 1008 → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro s hspS hc
    dsimp only [qHi4Ops, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS,
      show (0x00000ef0#32 + 176#32).extractLsb' 2 10 = BitVec.ofNat 10 1000 from rfl,
      show (0x00000ef0#32 + 208#32).extractLsb' 2 10 = BitVec.ofNat 10 1008 from rfl,
      mem_writeMem_ite, mem_setR,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
    have hsc :=
      bv32_signed_carry_step_0sub (s.mem (BitVec.ofNat 10 1000)) (s.getR .x14 >>> 31)
      (s.getR .x5) hc
    refine ⟨by decide, hsc.1, hsc.2, trivial, fun a ha => by simp [ha],
      trivial, trivial, trivial, trivial⟩
  have hTail : ∀ (idx : Nat) (s : FastState), idx = 5 ∨ idx = 6 ∨ idx = 7 →
      s.getR .x2 = 0x00000ef0#32 →
      (s.getR .x5 = 0#32 ∨ s.getR .x5 = 1#32 ∨ s.getR .x5 = BitVec.ofInt 32 (-1) ∨
        s.getR .x5 = BitVec.ofInt 32 (-2)) →
      let s' := execOpsPure (qHiTailOps idx) s
      opsReady ed25519_4core_scalar_s.imageBytes (qHiTailOps idx) s ∧
      (s'.getR .x5 = 0#32 ∨ s'.getR .x5 = 1#32 ∨ s'.getR .x5 = BitVec.ofInt 32 (-1) ∨
        s'.getR .x5 = BitVec.ofInt 32 (-2)) ∧
      ((s'.mem (BitVec.ofNat 10 (1004 + idx))).toNat : Int) + 2 ^ 32 * (s'.getR .x5).toInt =
        ((s.mem (BitVec.ofNat 10 (996 + idx))).toNat : Int) + 0 - 0 + (s.getR .x5).toInt ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      (∀ a, a ≠ BitVec.ofNat 10 (1004 + idx) → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro idx s hidx hspS hc
    have hi8 : idx < 8 := by rcases hidx with rfl | rfl | rfl <;> decide
    have haA : (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (996 + idx) := by
      simpa only [show 160 + 4 * idx = 4 * (40 + idx) by omega,
        show 956 + (40 + idx) = 996 + idx by omega] using stack_addr_eq (40 + idx) (by omega)
    have haD : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (1004 + idx) := by
      simpa only [show 192 + 4 * idx = 4 * (48 + idx) by omega,
        show 956 + (48 + idx) = 1004 + idx by omega] using stack_addr_eq (48 + idx) (by omega)
    have hokA := stack_addr_ok (40 + idx) (by omega)
    have hokD := stack_addr_ok (48 + idx) (by omega)
    rw [show 4 * (40 + idx) = 160 + 4 * idx by omega] at hokA
    rw [show 4 * (48 + idx) = 192 + 4 * idx by omega] at hokD
    dsimp only [qHiTailOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS, haA, haD,
      mem_writeMem_ite, mem_setR,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
    have hsc := bv32_signed_carry_step_00 (s.mem (BitVec.ofNat 10 (996 + idx))) (s.getR .x5) hc
    refine ⟨⟨⟨hokA.2.1, hokA.2.2⟩, trivial, trivial, trivial, trivial, hokD, trivial⟩,
      hsc.1, hsc.2, trivial, fun a ha => by simp [ha], trivial, trivial, trivial, trivial⟩
  dsimp only [qHiOps]
  repeat rw [opsReady_append]
  repeat rw [execOpsPure_append]
  obtain ⟨n0, hn0⟩ : ∃ s, s = execOpsPure [.sub .x5 .x0 .x5] fs := ⟨_, rfl⟩
  have hn0R : opsReady ed25519_4core_scalar_s.imageBytes [.sub .x5 .x0 .x5] fs := ⟨trivial, trivial⟩
  have hn0c : (n0.getR .x5 = 0#32 ∨ n0.getR .x5 = 1#32 ∨ n0.getR .x5 = BitVec.ofInt 32 (-1) ∨
      n0.getR .x5 = BitVec.ofInt 32 (-2)) ∧ (n0.getR .x5).toInt = -((fs.getR .x5).toNat : Int) := by
    have h5 : n0.getR .x5 = 0#32 - fs.getR .x5 := by
      rw [hn0]; change (fs.setR .x5 (fs.getR .x0 - fs.getR .x5)).getR .x5 = _
      rw [getR_setR_same _ .x5 _ (by decide), getR_x0]
    rw [h5]
    rcases hbLo with h | h <;> rw [h]
    · exact ⟨.inl rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl rfl)), rfl⟩
  have hn0sp : n0.getR .x2 = 0x00000ef0#32 := by
    rw [hn0]; exact (getR_setR_ne _ .x5 .x2 _ (by decide)).trans hsp
  have hn014 : n0.getR .x14 = fs.mem (BitVec.ofNat 10 999) := by
    rw [hn0]; exact (getR_setR_ne _ .x5 .x14 _ (by decide)).trans ha4
  have hn0m : n0.mem = fs.mem := by rw [hn0]; exact mem_setR _ _ _
  have hn0f0 : n0.f0 = fs.f0 := by rw [hn0]; exact f0_setR _ _ _
  have hn0f1 : n0.f1 = fs.f1 := by rw [hn0]; exact f1_setR _ _ _
  have hn0f2 : n0.f2 = fs.f2 := by rw [hn0]; exact f2_setR _ _ _
  have hn0f3 : n0.f3 = fs.f3 := by rw [hn0]; exact f3_setR _ _ _
  rw [← hn0]
  have ⟨hr0, hc0, heq0, h014, h0sp, h0m, h0f0, h0f1, h0f2, h0f3⟩ :=
    hStep 0 n0 (by decide) hn0sp hn0c.1
  obtain ⟨s0, hs0⟩ : ∃ s, s = execOpsPure (qHiStepOps 0) n0 := ⟨_, rfl⟩
  rw [← hs0] at hc0 heq0 h014 h0sp h0m h0f0 h0f1 h0f2 h0f3 ⊢
  have ⟨hr1, hc1, heq1, h114, h1sp, h1m, h1f0, h1f1, h1f2, h1f3⟩ := hStep 1 s0 (by decide) h0sp hc0
  obtain ⟨s1, hs1⟩ : ∃ s, s = execOpsPure (qHiStepOps 1) s0 := ⟨_, rfl⟩
  rw [← hs1] at hc1 heq1 h114 h1sp h1m h1f0 h1f1 h1f2 h1f3 ⊢
  have ⟨hr2, hc2, heq2, h214, h2sp, h2m, h2f0, h2f1, h2f2, h2f3⟩ := hStep 2 s1 (by decide) h1sp hc1
  obtain ⟨s2, hs2⟩ : ∃ s, s = execOpsPure (qHiStepOps 2) s1 := ⟨_, rfl⟩
  rw [← hs2] at hc2 heq2 h214 h2sp h2m h2f0 h2f1 h2f2 h2f3 ⊢
  have ⟨hr3, hc3, heq3, h314, h3sp, h3m, h3f0, h3f1, h3f2, h3f3⟩ := hStep 3 s2 (by decide) h2sp hc2
  obtain ⟨s3, hs3⟩ : ∃ s, s = execOpsPure (qHiStepOps 3) s2 := ⟨_, rfl⟩
  rw [← hs3] at hc3 heq3 h314 h3sp h3m h3f0 h3f1 h3f2 h3f3 ⊢
  have ⟨hr4, hc4, heq4, h4sp, h4m, h4f0, h4f1, h4f2, h4f3⟩ := hStep4 s3 h3sp hc3
  obtain ⟨s4, hs4⟩ : ∃ s, s = execOpsPure qHi4Ops s3 := ⟨_, rfl⟩
  rw [← hs4] at hc4 heq4 h4sp h4m h4f0 h4f1 h4f2 h4f3 ⊢
  have ⟨hr5, hc5, heq5, h5sp, h5m, h5f0, h5f1, h5f2, h5f3⟩ := hTail 5 s4 (.inl rfl) h4sp hc4
  obtain ⟨s5, hs5⟩ : ∃ s, s = execOpsPure (qHiTailOps 5) s4 := ⟨_, rfl⟩
  rw [← hs5] at hc5 heq5 h5sp h5m h5f0 h5f1 h5f2 h5f3 ⊢
  have ⟨hr6, hc6, heq6, h6sp, h6m, h6f0, h6f1, h6f2, h6f3⟩ := hTail 6 s5 (.inr (.inl rfl)) h5sp hc5
  obtain ⟨s6, hs6⟩ : ∃ s, s = execOpsPure (qHiTailOps 6) s5 := ⟨_, rfl⟩
  rw [← hs6] at hc6 heq6 h6sp h6m h6f0 h6f1 h6f2 h6f3 ⊢
  have ⟨hr7, hc7, heq7, h7sp, h7m, h7f0, h7f1, h7f2, h7f3⟩ := hTail 7 s6 (.inr (.inr rfl)) h6sp hc6
  obtain ⟨s7, hs7⟩ : ∃ s, s = execOpsPure (qHiTailOps 7) s6 := ⟨_, rfl⟩
  rw [← hs7] at hc7 heq7 h7sp h7m h7f0 h7f1 h7f2 h7f3 ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0R, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, ?_, h7sp,
    h7f0.trans
      (h6f0.trans
      (h5f0.trans (h4f0.trans (h3f0.trans (h2f0.trans (h1f0.trans (h0f0.trans hn0f0))))))),
    h7f1.trans
      (h6f1.trans
      (h5f1.trans (h4f1.trans (h3f1.trans (h2f1.trans (h1f1.trans (h0f1.trans hn0f1))))))),
    h7f2.trans
      (h6f2.trans
      (h5f2.trans (h4f2.trans (h3f2.trans (h2f2.trans (h1f2.trans (h0f2.trans hn0f2))))))),
    h7f3.trans
      (h6f3.trans
      (h5f3.trans (h4f3.trans (h3f3.trans (h2f3.trans (h1f3.trans (h0f3.trans hn0f3))))))),
    fun a ha => ?_⟩
  ·
  -- Rewrite each step equation back to `fs.mem`, chain via `limbs8_signed_chain`, and apply
  -- `barrett508_q_sparse_eq`!
    have hlt1004 : ∀ k : Nat, k < 1004 →
        s0.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) ∧
        s1.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) ∧
        s2.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) ∧
        s3.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) ∧
        s4.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) ∧
        s5.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) ∧
        s6.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
      intro k hk
      have hne : ∀ m : Nat, 1004 ≤ m → m < 1012 → BitVec.ofNat 10 k ≠ BitVec.ofNat 10 m :=
        fun m h1 h2 he => by
        have := congrArg BitVec.toNat he; simp only [BitVec.toNat_ofNat] at this; omega
      have e0 : s0.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h0m _ (hne 1004 (by decide) (by decide)), hn0m]
      have e1 : s1.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h1m _ (hne 1005 (by decide) (by decide)), e0]
      have e2 : s2.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h2m _ (hne 1006 (by decide) (by decide)), e1]
      have e3 : s3.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h3m _ (hne 1007 (by decide) (by decide)), e2]
      have e4 : s4.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h4m _ (hne 1008 (by decide) (by decide)), e3]
      have e5 : s5.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h5m _ (hne 1009 (by decide) (by decide)), e4]
      have e6 : s6.mem (BitVec.ofNat 10 k) = fs.mem (BitVec.ofNat 10 k) := by
        rw [h6m _ (hne 1010 (by decide) (by decide)), e5]
      exact ⟨e0, e1, e2, e3, e4, e5, e6⟩
    change ((s0.mem (BitVec.ofNat 10 1004)).toNat : Int) + 2 ^ 32 * (s0.getR .x5).toInt = _ at heq0
    change ((s1.mem (BitVec.ofNat 10 1005)).toNat : Int) + 2 ^ 32 * (s1.getR .x5).toInt = _ at heq1
    change ((s2.mem (BitVec.ofNat 10 1006)).toNat : Int) + 2 ^ 32 * (s2.getR .x5).toInt = _ at heq2
    change ((s3.mem (BitVec.ofNat 10 1007)).toNat : Int) + 2 ^ 32 * (s3.getR .x5).toInt = _ at heq3
    change ((s4.mem (BitVec.ofNat 10 1008)).toNat : Int) + 2 ^ 32 * (s4.getR .x5).toInt = _ at heq4
    change ((s5.mem (BitVec.ofNat 10 1009)).toNat : Int) + 2 ^ 32 * (s5.getR .x5).toInt = _ at heq5
    change ((s6.mem (BitVec.ofNat 10 1010)).toNat : Int) + 2 ^ 32 * (s6.getR .x5).toInt = _ at heq6
    change ((s7.mem (BitVec.ofNat 10 1011)).toNat : Int) + 2 ^ 32 * (s7.getR .x5).toInt = _ at heq7
    rw [hn0m, hn014, hn0c.2] at heq0
    rw [h014, hn0m, (hlt1004 997 (by decide)).1, (hlt1004 981 (by decide)).1,
      (hlt1004 1001 (by decide)).1] at heq1
    rw [h114, (hlt1004 1001 (by decide)).1, (hlt1004 998 (by decide)).2.1,
      (hlt1004 982 (by decide)).2.1, (hlt1004 1002 (by decide)).2.1] at heq2
    rw [h214, (hlt1004 1002 (by decide)).2.1, (hlt1004 999 (by decide)).2.2.1,
      (hlt1004 983 (by decide)).2.2.1, (hlt1004 1003 (by decide)).2.2.1] at heq3
    rw [h314, (hlt1004 1003 (by decide)).2.2.1, (hlt1004 1000 (by decide)).2.2.2.1] at heq4
    rw [(hlt1004 1001 (by decide)).2.2.2.2.1] at heq5
    rw [(hlt1004 1002 (by decide)).2.2.2.2.2.1] at heq6
    rw [(hlt1004 1003 (by decide)).2.2.2.2.2.2] at heq7
    have ho0 : s7.mem (BitVec.ofNat 10 1004) = s0.mem (BitVec.ofNat 10 1004) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide),
        h3m _ (by decide), h2m _ (by decide), h1m _ (by decide)]
    have ho1 : s7.mem (BitVec.ofNat 10 1005) = s1.mem (BitVec.ofNat 10 1005) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide),
        h3m _ (by decide), h2m _ (by decide)]
    have ho2 : s7.mem (BitVec.ofNat 10 1006) = s2.mem (BitVec.ofNat 10 1006) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide),
        h3m _ (by decide)]
    have ho3 : s7.mem (BitVec.ofNat 10 1007) = s3.mem (BitVec.ofNat 10 1007) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide)]
    have ho4 : s7.mem (BitVec.ofNat 10 1008) = s4.mem (BitVec.ofNat 10 1008) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide)]
    have ho5 : s7.mem (BitVec.ofNat 10 1009) = s5.mem (BitVec.ofNat 10 1009) := by
      rw [h7m _ (by decide), h6m _ (by decide)]
    have ho6 : s7.mem (BitVec.ofNat 10 1010) = s6.mem (BitVec.ofNat 10 1010) := by
      rw [h7m _ (by decide)]
    have hch := limbs8_signed_chain (B := (2 ^ 32 : Int)) heq0 heq1 heq2 heq3 heq4 heq5 heq6 heq7
    -- Show the 5-limb shifted subtrahend equals `(limbs32Val q1 * 2) / 2^128`
    let q0 := fs.mem (BitVec.ofNat 10 996); let q1 := fs.mem (BitVec.ofNat 10 997)
    let q2 := fs.mem (BitVec.ofNat 10 998); let q3 := fs.mem (BitVec.ofNat 10 999)
    let q4 := fs.mem (BitVec.ofNat 10 1000); let q5 := fs.mem (BitVec.ofNat 10 1001)
    let q6 := fs.mem (BitVec.ofNat 10 1002); let q7 := fs.mem (BitVec.ofNat 10 1003)
    let Q := limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7]
    let Qlo := limbs32Val [q0, q1, q2, q3]
    let Qhi := limbs32Val [q4, q5, q6, q7]
    have hQsplit : Q = Qlo + 2 ^ 128 * Qhi := by
      have := limbs32Val_append [q0, q1, q2, q3] [q4, q5, q6, q7]
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using this
    have hsubHi :
        limbs32Val [(q4 <<< 1) ||| (q3 >>> 31), (q5 <<< 1) ||| (q4 >>> 31),
          (q6 <<< 1) ||| (q5 >>> 31), (q7 <<< 1) ||| (q6 >>> 31), q7 >>> 31] =
        (Q * 2) / 2 ^ 128 := by
      have h1 := bv32_shl1_or_shr31 q3 q4; have h2 := bv32_shl1_or_shr31 q4 q5
      have h3 := bv32_shl1_or_shr31 q5 q6; have h4 := bv32_shl1_or_shr31 q6 q7
      have h5 : (q7 >>> 31).toNat = q7.toNat / 2 ^ 31 := by
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hQlo_div : (Qlo * 2) / 2 ^ 128 = q3.toNat / 2 ^ 31 := by
        have hlo3 := limbs32Val_lt [q0, q1, q2]
        simp only [List.length_cons, List.length_nil] at hlo3
        have hsp3 : Qlo = limbs32Val [q0, q1, q2] + 2 ^ 96 * q3.toNat := by
          have := limbs32Val_append [q0, q1, q2] [q3]
          simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
            limbs32Val, Nat.mul_zero, Nat.add_zero] at this
          exact this
        have hdm3 := Nat.div_add_mod q3.toNat (2 ^ 31)
        have hlt3 : q3.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
        have hEq : Qlo * 2 = 2 ^ 128 * (q3.toNat / 2 ^ 31) +
            (limbs32Val [q0, q1, q2] * 2 + 2 ^ 97 * (q3.toNat % 2 ^ 31)) := by
          rw [hsp3, Nat.add_mul, ← hdm3]
          have : 2 ^ 96 * (2 ^ 31 * (q3.toNat / 2 ^ 31) + q3.toNat % 2 ^ 31) * 2 =
              2 ^ 128 * (q3.toNat / 2 ^ 31) + 2 ^ 97 * (q3.toNat % 2 ^ 31) := by
            rw [Nat.mul_add, Nat.add_mul]
            have p1 : 2 ^ 96 * (2 ^ 31 * (q3.toNat / 2 ^ 31)) * 2 = 2 ^ 128 * (q3.toNat / 2 ^ 31) :=
              by
              have : 2 ^ 96 * 2 ^ 31 * 2 = 2 ^ 128 := by
                rw [← Nat.pow_add, ← Nat.pow_succ]
              rw [← this]; ac_rfl
            have p2 : 2 ^ 96 * (q3.toNat % 2 ^ 31) * 2 = 2 ^ 97 * (q3.toNat % 2 ^ 31) := by
              have : 2 ^ 96 * 2 = 2 ^ 97 := by rw [← Nat.pow_succ]
              rw [← this]; ac_rfl
            rw [p1, p2]
          omega
        have hrem3 : limbs32Val [q0, q1, q2] * 2 + 2 ^ 97 * (q3.toNat % 2 ^ 31) < 2 ^ 128 := by
          have : 2 ^ 97 * (q3.toNat % 2 ^ 31) + 2 ^ 97 ≤ 2 ^ 97 * 2 ^ 31 := by
            have := Nat.mul_le_mul_left (2 ^ 97) (Nat.succ_le_of_lt hlt3)
            rw [Nat.mul_succ] at this; exact this
          have : 2 ^ 97 * 2 ^ 31 = 2 ^ 128 := by rw [← Nat.pow_add]
          omega
        rw [hEq, Nat.mul_add_div (Nat.pow_pos (by decide) : 0 < 2 ^ 128), Nat.div_eq_of_lt hrem3,
          Nat.add_zero]
      have hQhi_eq : limbs32Val [(q4 <<< 1) ||| (q3 >>> 31), (q5 <<< 1) ||| (q4 >>> 31),
          (q6 <<< 1) ||| (q5 >>> 31), (q7 <<< 1) ||| (q6 >>> 31), q7 >>> 31] =
          q3.toNat / 2 ^ 31 + Qhi * 2 := by
        dsimp only [limbs32Val]
        rw [h1, h2, h3, h4, h5]
        have hdm : ∀ x : BitVec 32, x.toNat = x.toNat % 2 ^ 31 + 2 ^ 31 * (x.toNat / 2 ^ 31) :=
          fun x => by
          have := Nat.div_add_mod x.toNat (2 ^ 31); omega
        have d4 := hdm q4; have d5 := hdm q5; have d6 := hdm q6; have d7 := hdm q7
        simp only [Nat.mul_zero, Nat.add_zero]
        have hlin : ∀ (b3 a4 b4 a5 b5 a6 b6 a7 b7 : Nat),
            (b3 + a4 * 2) + 2 ^ 32 * ((b4 + a5 * 2) + 2 ^ 32 * ((b5 + a6 * 2) +
              2 ^ 32 * ((b6 + a7 * 2) + 2 ^ 32 * b7))) =
            b3 + ((a4 + 2 ^ 31 * b4) + 2 ^ 32 * ((a5 + 2 ^ 31 * b5) + 2 ^ 32 *
              ((a6 + 2 ^ 31 * b6) + 2 ^ 32 * (a7 + 2 ^ 31 * b7)))) * 2 :=
                fun b3 a4 b4 a5 b5 a6 b6 a7 b7 => by
          simp only [Nat.add_mul, Nat.mul_add]
          have p1 : 2 ^ 31 * b4 * 2 = 2 ^ 32 * b4 := by omega
          have p2 : 2 ^ 32 * (2 ^ 31 * b5) * 2 = 2 ^ 32 * (2 ^ 32 * b5) := by
            rw [show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by decide]; ac_rfl
          have p3 : 2 ^ 32 * (2 ^ 32 * (2 ^ 31 * b6)) * 2 = 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * b6)) := by
            rw [show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by decide]; ac_rfl
          have p4 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 31 * b7))) * 2 =
              2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * b7))) := by
            rw [show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by decide]; ac_rfl
          have m1 : 2 ^ 32 * a5 * 2 = 2 ^ 32 * (a5 * 2) := by ac_rfl
          have m2 : 2 ^ 32 * (2 ^ 32 * a6) * 2 = 2 ^ 32 * (2 ^ 32 * (a6 * 2)) := by ac_rfl
          have m3 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * a7)) * 2 =
            2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (a7 * 2))) := by ac_rfl
          rw [p1, p2, p3, p4, m1, m2, m3]; ac_rfl
        have hres := hlin (q3.toNat / 2 ^ 31) (q4.toNat % 2 ^ 31) (q4.toNat / 2 ^ 31)
          (q5.toNat % 2 ^ 31) (q5.toNat / 2 ^ 31) (q6.toNat % 2 ^ 31) (q6.toNat / 2 ^ 31)
          (q7.toNat % 2 ^ 31) (q7.toNat / 2 ^ 31)
        rw [← d4, ← d5, ← d6, ← d7] at hres
        exact hres
      rw [hQhi_eq, ← hQlo_div, hQsplit, Nat.add_mul,
        show 2 ^ 128 * Qhi * 2 = 2 ^ 128 * (Qhi * 2) by ac_rfl,
        Nat.add_comm _ (2 ^ 128 * (Qhi * 2)),
          Nat.mul_add_div (Nat.pow_pos (by decide) : 0 < 2 ^ 128), Nat.add_comm]
    -- Split M into M[0..3], M[4..7], M[8..11] and finish with `barrett508_q_sparse_eq`!
    let Mlo := limbs32Val [fs.mem (BitVec.ofNat 10 972), fs.mem (BitVec.ofNat 10 973),
      fs.mem (BitVec.ofNat 10 974), fs.mem (BitVec.ofNat 10 975)]
    let Mmid := limbs32Val [fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
      fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979)]
    let Mhi := limbs32Val [fs.mem (BitVec.ofNat 10 980), fs.mem (BitVec.ofNat 10 981),
      fs.mem (BitVec.ofNat 10 982), fs.mem (BitVec.ofNat 10 983)]
    have hMloLt : Mlo < 2 ^ 128 := by
      have := limbs32Val_lt [fs.mem (BitVec.ofNat 10 972), fs.mem (BitVec.ofNat 10 973),
        fs.mem (BitVec.ofNat 10 974), fs.mem (BitVec.ofNat 10 975)]
      simpa only [List.length_cons, List.length_nil] using this
    have hMsplit : edMu508Lo * Q = Mlo + 2 ^ 128 * Mmid + 2 ^ 256 * Mhi := by
      have h1 := limbs32Val_append
        [fs.mem (BitVec.ofNat 10 972), fs.mem (BitVec.ofNat 10 973),
         fs.mem (BitVec.ofNat 10 974), fs.mem (BitVec.ofNat 10 975)]
        [fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
         fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979),
         fs.mem (BitVec.ofNat 10 980), fs.mem (BitVec.ofNat 10 981),
         fs.mem (BitVec.ofNat 10 982), fs.mem (BitVec.ofNat 10 983)]
      have h2 := limbs32Val_append
        [fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
         fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979)]
        [fs.mem (BitVec.ofNat 10 980), fs.mem (BitVec.ofNat 10 981),
         fs.mem (BitVec.ofNat 10 982), fs.mem (BitVec.ofNat 10 983)]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h1 h2
      have hM' : limbs32Val [fs.mem (BitVec.ofNat 10 972), fs.mem (BitVec.ofNat 10 973),
          fs.mem (BitVec.ofNat 10 974), fs.mem (BitVec.ofNat 10 975),
          fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
          fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979),
          fs.mem (BitVec.ofNat 10 980), fs.mem (BitVec.ofNat 10 981),
          fs.mem (BitVec.ofNat 10 982), fs.mem (BitVec.ofNat 10 983)] = edMu508Lo * Q := hM
      rw [← hM', h1, h2, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add]
    let qOut := limbs32Val [s7.mem (BitVec.ofNat 10 1004), s7.mem (BitVec.ofNat 10 1005),
      s7.mem (BitVec.ofNat 10 1006), s7.mem (BitVec.ofNat 10 1007),
      s7.mem (BitVec.ofNat 10 1008), s7.mem (BitVec.ofNat 10 1009),
      s7.mem (BitVec.ofNat 10 1010), s7.mem (BitVec.ofNat 10 1011)]
    have hqOutLt : qOut < 2 ^ 256 := by
      have := limbs32Val_lt [s7.mem (BitVec.ofNat 10 1004), s7.mem (BitVec.ofNat 10 1005),
        s7.mem (BitVec.ofNat 10 1006), s7.mem (BitVec.ofNat 10 1007),
        s7.mem (BitVec.ofNat 10 1008), s7.mem (BitVec.ofNat 10 1009),
        s7.mem (BitVec.ofNat 10 1010), s7.mem (BitVec.ofNat 10 1011)]
      simpa only [List.length_cons, List.length_nil] using this
    have hchInt : (qOut : Int) + 2 ^ 256 * (s7.getR .x5).toInt =
        (Q : Int) + (Mhi : Int) - (((Q * 2) / 2 ^ 128 : Nat) : Int) - ((fs.getR .x5).toNat : Int) :=
          by
      have hcast : ∀ ws : List (BitVec 32), (limbs32Val ws : Int) =
          ws.foldr (fun w acc => (w.toNat : Int) + (2 ^ 32 : Int) * acc) 0 := by
        intro ws; induction ws with
        | nil => rfl
        | cons w ws ih => simp [limbs32Val, ih]
      have hqOutEq : qOut = limbs32Val [s0.mem (BitVec.ofNat 10 1004),
        s1.mem (BitVec.ofNat 10 1005),
          s2.mem (BitVec.ofNat 10 1006), s3.mem (BitVec.ofNat 10 1007),
          s4.mem (BitVec.ofNat 10 1008), s5.mem (BitVec.ofNat 10 1009),
          s6.mem (BitVec.ofNat 10 1010), s7.mem (BitVec.ofNat 10 1011)] := by
        simp only [qOut, ho0, ho1, ho2, ho3, ho4, ho5, ho6]
      rw [hqOutEq, ← hsubHi, hcast, hcast, hcast, hcast]
      dsimp only [List.foldr]
      have hp : ((2 ^ 32 : Int) ^ 8) = (2 ^ 256 : Int) := by rw [← Int.pow_mul]
      rw [hp] at hch
      simp only [Int.mul_zero, Int.add_zero, Int.add_neg_eq_sub] at hch ⊢
      exact hch
    have hQlt : Q < 2 ^ 256 := by
      have := limbs32Val_lt [q0, q1, q2, q3, q4, q5, q6, q7]
      simpa only [List.length_cons, List.length_nil] using this
    change qOut = (Q * edMu508) / 2 ^ 256
    exact qHi_barrett_finish Q Qlo Qhi Mlo Mmid Mhi rem qOut (fs.getR .x5).toNat (s7.getR .x5)
      hQlt hQsplit hMloLt hremLt hqOutLt hc7 hMsplit hremEq hchInt
  · have hne : ∀ k : Nat, k < 8 → a ≠ BitVec.ofNat 10 (1004 + k) := fun k hk he => by
      subst he; simp only [BitVec.toNat_ofNat] at ha; omega
    rw [h7m a (hne 7 (by decide)), h6m a (hne 6 (by decide)), h5m a (hne 5 (by decide)),
      h4m a (hne 4 (by decide)), h3m a (hne 3 (by decide)), h2m a (hne 2 (by decide)),
      h1m a (hne 1 (by decide)), h0m a (hne 0 (by decide)), hn0m]

private theorem p4QL_top3 : ∀ (ai : SReg) (s : FastState), ai ≠ .x13 → ai ≠ .x26 →
    let s' := execOpsPure [.mul .x13 ai .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] s
    opsReady ed25519_4core_scalar_s.imageBytes [.mul .x13 ai .x27, .add .x26 .x26 .x13,
      .add .x26 .x26 .x1] s ∧
    (s'.getR .x26).toNat % 2 ^ 32 =
      ((s.getR .x26).toNat + (s.getR ai).toNat * (s.getR .x27).toNat +
        (s.getR .x1).toNat) % 2 ^ 32 ∧
    (∀ r, r ≠ .x13 → r ≠ .x26 → s'.getR r = s.getR r) ∧
    s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro ai s hai13 _
  dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨⟨trivial, trivial, trivial, trivial⟩, ?_, fun r h13 h26 => by simp [h13.symm, h26.symm],
    trivial, trivial, trivial, trivial, trivial⟩
  simp only [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_mod]
  simp only [Nat.add_mod, Nat.mod_mod]

private noncomputable def p4QLTail4Ops : List FastOp :=
  [.lw .x27 .x2 208#32] ++ wmac0ROps .x8 .x5 .x1 ++ [.sw .x5 .x2 80#32] ++
  wmacROps .x9 .x6 .x1 .x1 ++ wmacROps .x3 .x7 .x1 .x1 ++
  [.mul .x13 .x4 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1]
private noncomputable def p4QLTail5Ops : List FastOp :=
  [.lw .x27 .x2 212#32] ++ wmac0ROps .x8 .x6 .x1 ++ [.sw .x6 .x2 84#32] ++
  wmacROps .x9 .x7 .x1 .x1 ++
  [.mul .x13 .x3 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1]
private noncomputable def p4QLTail6Ops : List FastOp :=
  [.lw .x27 .x2 216#32] ++ wmac0ROps .x8 .x7 .x1 ++ [.sw .x7 .x2 88#32] ++
  [.mul .x13 .x9 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1]
private noncomputable def p4QLTail7Ops : List FastOp :=
  [.lw .x27 .x2 220#32, .mul .x13 .x8 .x27, .add .x26 .x26 .x13,
   .lw .x14 .x2 192#32, .slli .x14 .x14 28, .add .x26 .x26 .x14]
private theorem p4QL_tail_split : p4QLTailOps = p4QLTail4Ops ++ p4QLTail5Ops ++ p4QLTail6Ops ++
    p4QLTail7Ops := by
  simp [p4QLTailOps, p4QLTail4Ops, p4QLTail5Ops, p4QLTail6Ops, p4QLTail7Ops, List.append_assoc]

private theorem p4QL_tail4 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
    let s' := execOpsPure p4QLTail4Ops s
    let y := s.mem (BitVec.ofNat 10 1008)
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail4Ops s ∧
    ((s'.mem (BitVec.ofNat 10 976)).toNat + 2 ^ 32 * limbs32Val [s'.getR .x6, s'.getR .x7,
      s'.getR .x26]) % 2 ^ 128 =
      (limbs32Val [s.getR .x5, s.getR .x6, s.getR .x7, s.getR .x26] +
       limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3, s.getR .x4] * y.toNat) % 2 ^ 128 ∧
    s'.getR .x2 = 0x00000ef0#32 ∧ s'.getR .x12 = s.getR .x12 ∧
    s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧ s'.getR .x3 = s.getR .x3 ∧
      s'.getR .x4 = s.getR .x4 ∧
    (∀ a, a ≠ BitVec.ofNat 10 976 → s'.mem a = s.mem a) ∧
    s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro s hspS
  dsimp only [p4QLTail4Ops]
  repeat rw [opsReady_append]
  repeat rw [execOpsPure_append]
  let u0 := execOpsPure [.lw .x27 .x2 208#32] s
  let u1 := execOpsPure (wmac0ROps .x8 .x5 .x1) u0
  let u2 := execOpsPure [.sw .x5 .x2 80#32] u1
  let u3 := execOpsPure (wmacROps .x9 .x6 .x1 .x1) u2
  let u4 := execOpsPure (wmacROps .x3 .x7 .x1 .x1) u3
  let u5 := execOpsPure [.mul .x13 .x4 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] u4
  have hu0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x27 .x2 208#32] s := by
    simp only [opsReady, fastOpReady, hspS]; decide
  have hu0_27 : u0.getR .x27 = s.mem (BitVec.ofNat 10 1008) := by
    change (s.setR .x27 _).getR .x27 = _; rw [getR_setR_same _ .x27 _ (by decide), hspS]; rfl
  have hu0_k : ∀ r, r ≠ .x27 → u0.getR r = s.getR r := fun r hr => getR_setR_ne _ .x27 r _ hr.symm
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ :=
    execOpsPure_wmac0R ed25519_4core_scalar_s.imageBytes
    .x8 .x5 .x1 u0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1_x2 : u1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hu0_k .x2 (by decide)).trans hspS)
  have hu2R : opsReady ed25519_4core_scalar_s.imageBytes [.sw .x5 .x2 80#32] u1 := by
    simp only [opsReady, fastOpReady, hu1_x2]; decide
  have hu0_m : u0.mem = s.mem := mem_setR _ _ _
  have hu2_r : ∀ r, u2.getR r = u1.getR r := fun r => getR_writeMem _ _ _ r
  have hu2_ms : u2.mem (BitVec.ofNat 10 976) = u1.getR .x5 := by
    change (u1.writeMem _ _).mem _ = _
    rw [hu1_x2, show (0x00000ef0#32 + 80#32).extractLsb' 2 10 = BitVec.ofNat 10 976 from rfl,
      mem_writeMem_same]
  have hu2_mo : ∀ a, a ≠ BitVec.ofNat 10 976 → u2.mem a = s.mem a := fun a ha => by
    change (u1.writeMem _ _).mem a = _
    rw [hu1_x2, show (0x00000ef0#32 + 80#32).extractLsb' 2 10 = BitVec.ofNat 10 976 from rfl,
      mem_writeMem_ne _ _ _ _ ha, hm1, hu0_m]
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes
    .x9 .x6 .x1 .x1 u2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes
    .x3 .x7 .x1 .x1 u3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr5, heq5, hk5, hm5, hf50, hf51, hf52, hf53⟩ := p4QL_top3 .x4 u4 (by decide) (by decide)
  have hK : ∀ r ∈ [SReg.x2, .x12, .x8, .x9, .x3, .x4], u5.getR r = s.getR r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hk5 _ (by decide)
        (by decide)).trans ((hk4 _ (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans
        ((hk3 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hu2_r _).trans
        ((hk1 _ (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans (hu0_k _ (by decide))))))
  refine ⟨⟨⟨⟨⟨⟨hu0R, hr1⟩, hu2R⟩, hr3⟩, hr4⟩, hr5⟩, ?_,
    (hK .x2 (by simp)).trans hspS, hK .x12 (by simp), hK .x8 (by simp), hK .x9 (by simp),
    hK .x3 (by simp), hK .x4 (by simp),
    fun a ha => by rw [hm5, hm4, hm3]; exact hu2_mo a ha,
    hf50.trans (hf40.trans (hf30.trans ((f0_writeMem _ _ _).trans (hf10.trans (f0_setR _ _ _))))),
    hf51.trans (hf41.trans (hf31.trans ((f1_writeMem _ _ _).trans (hf11.trans (f1_setR _ _ _))))),
    hf52.trans (hf42.trans (hf32.trans ((f2_writeMem _ _ _).trans (hf12.trans (f2_setR _ _ _))))),
    hf53.trans (hf43.trans (hf33.trans ((f3_writeMem _ _ _).trans (hf13.trans (f3_setR _ _ _)))))⟩
  have hmOut : u5.mem (BitVec.ofNat 10 976) = u1.getR .x5 := by rw [hm5, hm4, hm3, hu2_ms]
  have h5x6 : u5.getR .x6 = u3.getR .x6 :=
    (hk5 .x6 (by decide) (by decide)).trans (hk4 .x6 (by decide) (by decide) (by decide) (by decide)
      (by decide))
  have h5x7 : u5.getR .x7 = u4.getR .x7 := hk5 .x7 (by decide) (by decide)
  change (u1.getR .x5).toNat + 2 ^ 32 * (u1.getR .x1).toNat = _ at heq1
  change (u3.getR .x6).toNat + 2 ^ 32 * (u3.getR .x1).toNat = _ at heq3
  change (u4.getR .x7).toNat + 2 ^ 32 * (u4.getR .x1).toNat = _ at heq4
  change (u5.getR .x26).toNat % 2 ^ 32 = _ at heq5
  rw [hu0_k .x5 (by decide), hu0_k .x8 (by decide), hu0_27] at heq1
  rw [(hu2_r .x6).trans ((hk1 .x6 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (hu0_k .x6 (by decide))),
      (hu2_r .x9).trans ((hk1 .x9 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hu0_k .x9 (by decide))),
      (hu2_r .x27).trans ((hk1 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hu0_27),
      hu2_r .x1] at heq3
  rw [(hk3 .x7 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hu2_r .x7).trans ((hk1 .x7 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (hu0_k .x7 (by decide)))),
      (hk3 .x3 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hu2_r .x3).trans ((hk1 .x3 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans (hu0_k .x3 (by decide)))),
      (hk3 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hu2_r .x27).trans ((hk1 .x27 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hu0_27))] at heq4
  rw [(hk4 .x26 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hk3 .x26 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hu2_r .x26).trans ((hk1 .x26 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans (hu0_k .x26 (by decide))))),
      (hk4 .x4 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hk3 .x4 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hu2_r .x4).trans ((hk1 .x4 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans (hu0_k .x4 (by decide))))),
      (hk4 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hk3 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hu2_r .x27).trans ((hk1 .x27 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hu0_27)))] at heq5
  rw [Nat.mod_eq_of_lt (u5.getR .x26).isLt] at heq5
  change ((u5.mem (BitVec.ofNat 10 976)).toNat + 2 ^ 32 * limbs32Val [u5.getR .x6, u5.getR .x7,
    u5.getR .x26]) % 2 ^ 128 = _
  rw [hmOut, h5x6, h5x7]
  dsimp only [limbs32Val]
  have hdm5 :=
    Nat.div_add_mod ((s.getR .x26).toNat +
    (s.getR .x4).toNat * (s.mem (BitVec.ofNat 10 1008)).toNat + (u4.getR .x1).toNat) (2 ^ 32)
  rw [← heq5] at hdm5
  have hRHS : (s.getR .x5).toNat +
    2 ^ 32 * ((s.getR .x6).toNat +
    2 ^ 32 * ((s.getR .x7).toNat + 2 ^ 32 * ((s.getR .x26).toNat + 2 ^ 32 * 0))) +
      ((s.getR .x8).toNat +
        2 ^ 32 * ((s.getR .x9).toNat +
        2 ^ 32 * ((s.getR .x3).toNat + 2 ^ 32 * ((s.getR .x4).toNat + 2 ^ 32 * 0)))) *
      (s.mem (BitVec.ofNat 10 1008)).toNat =
      ((u1.getR .x5).toNat +
        2 ^ 32 * ((u3.getR .x6).toNat +
        2 ^ 32 * ((u4.getR .x7).toNat + 2 ^ 32 * ((u5.getR .x26).toNat + 2 ^ 32 * 0)))) +
      ((s.getR .x26).toNat + (s.getR .x4).toNat * (s.mem (BitVec.ofNat 10 1008)).toNat +
        (u4.getR .x1).toNat) / 2 ^ 32 * 2 ^ 128 := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    generalize (s.getR .x8).toNat * (s.mem (BitVec.ofNat 10 1008)).toNat = p0 at heq1 ⊢
    generalize (s.getR .x9).toNat * (s.mem (BitVec.ofNat 10 1008)).toNat = p1 at heq3 ⊢
    generalize (s.getR .x3).toNat * (s.mem (BitVec.ofNat 10 1008)).toNat = p2 at heq4 ⊢
    generalize (s.getR .x4).toNat * (s.mem (BitVec.ofNat 10 1008)).toNat = p3 at hdm5 ⊢
    omega
  rw [hRHS, Nat.add_mul_mod_self_right]

private theorem p4QL_tail5 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
    let s' := execOpsPure p4QLTail5Ops s
    let y := s.mem (BitVec.ofNat 10 1009)
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail5Ops s ∧
    ((s'.mem (BitVec.ofNat 10 977)).toNat + 2 ^ 32 * limbs32Val [s'.getR .x7,
      s'.getR .x26]) % 2 ^ 96 =
      (limbs32Val [s.getR .x6, s.getR .x7, s.getR .x26] +
       limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3] * y.toNat) % 2 ^ 96 ∧
    s'.getR .x2 = 0x00000ef0#32 ∧ s'.getR .x12 = s.getR .x12 ∧
    s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧ s'.getR .x3 = s.getR .x3 ∧
    (∀ a, a ≠ BitVec.ofNat 10 977 → s'.mem a = s.mem a) ∧
    s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro s hspS
  dsimp only [p4QLTail5Ops]
  repeat rw [opsReady_append]
  repeat rw [execOpsPure_append]
  let u0 := execOpsPure [.lw .x27 .x2 212#32] s
  let u1 := execOpsPure (wmac0ROps .x8 .x6 .x1) u0
  let u2 := execOpsPure [.sw .x6 .x2 84#32] u1
  let u3 := execOpsPure (wmacROps .x9 .x7 .x1 .x1) u2
  let u4 := execOpsPure [.mul .x13 .x3 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] u3
  have hu0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x27 .x2 212#32] s := by
    simp only [opsReady, fastOpReady, hspS]; decide
  have hu0_27 : u0.getR .x27 = s.mem (BitVec.ofNat 10 1009) := by
    change (s.setR .x27 _).getR .x27 = _; rw [getR_setR_same _ .x27 _ (by decide), hspS]; rfl
  have hu0_k : ∀ r, r ≠ .x27 → u0.getR r = s.getR r := fun r hr => getR_setR_ne _ .x27 r _ hr.symm
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ :=
    execOpsPure_wmac0R ed25519_4core_scalar_s.imageBytes
    .x8 .x6 .x1 u0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1_x2 : u1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hu0_k .x2 (by decide)).trans hspS)
  have hu2R : opsReady ed25519_4core_scalar_s.imageBytes [.sw .x6 .x2 84#32] u1 := by
    simp only [opsReady, fastOpReady, hu1_x2]; decide
  have hu0_m : u0.mem = s.mem := mem_setR _ _ _
  have hu2_r : ∀ r, u2.getR r = u1.getR r := fun r => getR_writeMem _ _ _ r
  have hu2_ms : u2.mem (BitVec.ofNat 10 977) = u1.getR .x6 := by
    change (u1.writeMem _ _).mem _ = _
    rw [hu1_x2, show (0x00000ef0#32 + 84#32).extractLsb' 2 10 = BitVec.ofNat 10 977 from rfl,
      mem_writeMem_same]
  have hu2_mo : ∀ a, a ≠ BitVec.ofNat 10 977 → u2.mem a = s.mem a := fun a ha => by
    change (u1.writeMem _ _).mem a = _
    rw [hu1_x2, show (0x00000ef0#32 + 84#32).extractLsb' 2 10 = BitVec.ofNat 10 977 from rfl,
      mem_writeMem_ne _ _ _ _ ha, hm1, hu0_m]
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes
    .x9 .x7 .x1 .x1 u2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ := p4QL_top3 .x3 u3 (by decide) (by decide)
  have hK : ∀ r ∈ [SReg.x2, .x12, .x8, .x9, .x3], u4.getR r = s.getR r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (hk4 _ (by decide)
        (by decide)).trans ((hk3 _ (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans
        ((hu2_r _).trans ((hk1 _ (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans (hu0_k _ (by decide)))))
  refine ⟨⟨⟨⟨⟨hu0R, hr1⟩, hu2R⟩, hr3⟩, hr4⟩, ?_,
    (hK .x2 (by simp)).trans hspS, hK .x12 (by simp), hK .x8 (by simp), hK .x9 (by simp),
      hK .x3 (by simp),
    fun a ha => by rw [hm4, hm3]; exact hu2_mo a ha,
    hf40.trans (hf30.trans ((f0_writeMem _ _ _).trans (hf10.trans (f0_setR _ _ _)))),
    hf41.trans (hf31.trans ((f1_writeMem _ _ _).trans (hf11.trans (f1_setR _ _ _)))),
    hf42.trans (hf32.trans ((f2_writeMem _ _ _).trans (hf12.trans (f2_setR _ _ _)))),
    hf43.trans (hf33.trans ((f3_writeMem _ _ _).trans (hf13.trans (f3_setR _ _ _))))⟩
  have hmOut : u4.mem (BitVec.ofNat 10 977) = u1.getR .x6 := by rw [hm4, hm3, hu2_ms]
  have h4x7 : u4.getR .x7 = u3.getR .x7 := hk4 .x7 (by decide) (by decide)
  change (u1.getR .x6).toNat + 2 ^ 32 * (u1.getR .x1).toNat = _ at heq1
  change (u3.getR .x7).toNat + 2 ^ 32 * (u3.getR .x1).toNat = _ at heq3
  change (u4.getR .x26).toNat % 2 ^ 32 = _ at heq4
  rw [hu0_k .x6 (by decide), hu0_k .x8 (by decide), hu0_27] at heq1
  rw [(hu2_r .x7).trans ((hk1 .x7 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (hu0_k .x7 (by decide))),
      (hu2_r .x9).trans ((hk1 .x9 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hu0_k .x9 (by decide))),
      (hu2_r .x27).trans ((hk1 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hu0_27),
      hu2_r .x1] at heq3
  rw [(hk3 .x26 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hu2_r .x26).trans ((hk1 .x26 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans (hu0_k .x26 (by decide)))),
      (hk3 .x3 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hu2_r .x3).trans ((hk1 .x3 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans (hu0_k .x3 (by decide)))),
      (hk3 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hu2_r .x27).trans ((hk1 .x27 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hu0_27))] at heq4
  rw [Nat.mod_eq_of_lt (u4.getR .x26).isLt] at heq4
  change ((u4.mem (BitVec.ofNat 10 977)).toNat + 2 ^ 32 * limbs32Val [u4.getR .x7,
    u4.getR .x26]) % 2 ^ 96 = _
  rw [hmOut, h4x7]
  dsimp only [limbs32Val]
  have hdm4 :=
    Nat.div_add_mod ((s.getR .x26).toNat +
    (s.getR .x3).toNat * (s.mem (BitVec.ofNat 10 1009)).toNat + (u3.getR .x1).toNat) (2 ^ 32)
  rw [← heq4] at hdm4
  have hRHS : (s.getR .x6).toNat +
    2 ^ 32 * ((s.getR .x7).toNat + 2 ^ 32 * ((s.getR .x26).toNat + 2 ^ 32 * 0)) +
      ((s.getR .x8).toNat +
        2 ^ 32 * ((s.getR .x9).toNat + 2 ^ 32 * ((s.getR .x3).toNat + 2 ^ 32 * 0))) *
      (s.mem (BitVec.ofNat 10 1009)).toNat =
      ((u1.getR .x6).toNat +
        2 ^ 32 * ((u3.getR .x7).toNat + 2 ^ 32 * ((u4.getR .x26).toNat + 2 ^ 32 * 0))) +
      ((s.getR .x26).toNat + (s.getR .x3).toNat * (s.mem (BitVec.ofNat 10 1009)).toNat +
        (u3.getR .x1).toNat) / 2 ^ 32 * 2 ^ 96 := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    generalize (s.getR .x8).toNat * (s.mem (BitVec.ofNat 10 1009)).toNat = p0 at heq1 ⊢
    generalize (s.getR .x9).toNat * (s.mem (BitVec.ofNat 10 1009)).toNat = p1 at heq3 ⊢
    generalize (s.getR .x3).toNat * (s.mem (BitVec.ofNat 10 1009)).toNat = p2 at hdm4 ⊢
    omega
  rw [hRHS, Nat.add_mul_mod_self_right]

private theorem p4QL_tail6 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
    let s' := execOpsPure p4QLTail6Ops s
    let y := s.mem (BitVec.ofNat 10 1010)
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail6Ops s ∧
    ((s'.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (s'.getR .x26).toNat) % 2 ^ 64 =
      (limbs32Val [s.getR .x7, s.getR .x26] + limbs32Val [s.getR .x8,
        s.getR .x9] * y.toNat) % 2 ^ 64 ∧
    s'.getR .x2 = 0x00000ef0#32 ∧ s'.getR .x12 = s.getR .x12 ∧ s'.getR .x8 = s.getR .x8 ∧
    (∀ a, a ≠ BitVec.ofNat 10 978 → s'.mem a = s.mem a) ∧
    s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro s hspS
  dsimp only [p4QLTail6Ops]
  repeat rw [opsReady_append]
  repeat rw [execOpsPure_append]
  let u0 := execOpsPure [.lw .x27 .x2 216#32] s
  let u1 := execOpsPure (wmac0ROps .x8 .x7 .x1) u0
  let u2 := execOpsPure [.sw .x7 .x2 88#32] u1
  let u3 := execOpsPure [.mul .x13 .x9 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] u2
  have hu0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x27 .x2 216#32] s := by
    simp only [opsReady, fastOpReady, hspS]; decide
  have hu0_27 : u0.getR .x27 = s.mem (BitVec.ofNat 10 1010) := by
    change (s.setR .x27 _).getR .x27 = _; rw [getR_setR_same _ .x27 _ (by decide), hspS]; rfl
  have hu0_k : ∀ r, r ≠ .x27 → u0.getR r = s.getR r := fun r hr => getR_setR_ne _ .x27 r _ hr.symm
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ :=
    execOpsPure_wmac0R ed25519_4core_scalar_s.imageBytes
    .x8 .x7 .x1 u0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1_x2 : u1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((hu0_k .x2 (by decide)).trans hspS)
  have hu2R : opsReady ed25519_4core_scalar_s.imageBytes [.sw .x7 .x2 88#32] u1 := by
    simp only [opsReady, fastOpReady, hu1_x2]; decide
  have hu0_m : u0.mem = s.mem := mem_setR _ _ _
  have hu2_r : ∀ r, u2.getR r = u1.getR r := fun r => getR_writeMem _ _ _ r
  have hu2_ms : u2.mem (BitVec.ofNat 10 978) = u1.getR .x7 := by
    change (u1.writeMem _ _).mem _ = _
    rw [hu1_x2, show (0x00000ef0#32 + 88#32).extractLsb' 2 10 = BitVec.ofNat 10 978 from rfl,
      mem_writeMem_same]
  have hu2_mo : ∀ a, a ≠ BitVec.ofNat 10 978 → u2.mem a = s.mem a := fun a ha => by
    change (u1.writeMem _ _).mem a = _
    rw [hu1_x2, show (0x00000ef0#32 + 88#32).extractLsb' 2 10 = BitVec.ofNat 10 978 from rfl,
      mem_writeMem_ne _ _ _ _ ha, hm1, hu0_m]
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ := p4QL_top3 .x9 u2 (by decide) (by decide)
  refine ⟨⟨⟨⟨hu0R, hr1⟩, hu2R⟩, hr3⟩, ?_,
    (hk3 .x2 (by decide) (by decide)).trans ((hu2_r .x2).trans hu1_x2),
    (hk3 .x12 (by decide)
      (by decide)).trans ((hu2_r .x12).trans ((hk1 .x12 (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (hu0_k .x12 (by decide)))),
    (hk3 .x8 (by decide)
      (by decide)).trans ((hu2_r .x8).trans ((hk1 .x8 (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (hu0_k .x8 (by decide)))),
    fun a ha => by rw [hm3]; exact hu2_mo a ha,
    hf30.trans ((f0_writeMem _ _ _).trans (hf10.trans (f0_setR _ _ _))),
    hf31.trans ((f1_writeMem _ _ _).trans (hf11.trans (f1_setR _ _ _))),
    hf32.trans ((f2_writeMem _ _ _).trans (hf12.trans (f2_setR _ _ _))),
    hf33.trans ((f3_writeMem _ _ _).trans (hf13.trans (f3_setR _ _ _)))⟩
  have hmOut : u3.mem (BitVec.ofNat 10 978) = u1.getR .x7 := by rw [hm3, hu2_ms]
  change (u1.getR .x7).toNat + 2 ^ 32 * (u1.getR .x1).toNat = _ at heq1
  change (u3.getR .x26).toNat % 2 ^ 32 = _ at heq3
  rw [hu0_k .x7 (by decide), hu0_k .x8 (by decide), hu0_27] at heq1
  rw [(hu2_r .x26).trans ((hk1 .x26 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (hu0_k .x26 (by decide))),
      (hu2_r .x9).trans ((hk1 .x9 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hu0_k .x9 (by decide))),
      (hu2_r .x27).trans ((hk1 .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hu0_27),
      hu2_r .x1] at heq3
  rw [Nat.mod_eq_of_lt (u3.getR .x26).isLt] at heq3
  change ((u3.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (u3.getR .x26).toNat) % 2 ^ 64 = _
  rw [hmOut]
  dsimp only [limbs32Val]
  have hdm3 :=
    Nat.div_add_mod ((s.getR .x26).toNat +
    (s.getR .x9).toNat * (s.mem (BitVec.ofNat 10 1010)).toNat + (u1.getR .x1).toNat) (2 ^ 32)
  rw [← heq3] at hdm3
  have hRHS : (s.getR .x7).toNat + 2 ^ 32 * ((s.getR .x26).toNat + 2 ^ 32 * 0) +
      ((s.getR .x8).toNat +
        2 ^ 32 * ((s.getR .x9).toNat + 2 ^ 32 * 0)) * (s.mem (BitVec.ofNat 10 1010)).toNat =
      ((u1.getR .x7).toNat + 2 ^ 32 * (u3.getR .x26).toNat) +
      ((s.getR .x26).toNat + (s.getR .x9).toNat * (s.mem (BitVec.ofNat 10 1010)).toNat +
        (u1.getR .x1).toNat) / 2 ^ 32 * 2 ^ 64 := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    generalize (s.getR .x8).toNat * (s.mem (BitVec.ofNat 10 1010)).toNat = p0 at heq1 ⊢
    generalize (s.getR .x9).toNat * (s.mem (BitVec.ofNat 10 1010)).toNat = p1 at hdm3 ⊢
    omega
  rw [hRHS, Nat.add_mul_mod_self_right]

private theorem p4QL_tail7 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
    let s' := execOpsPure p4QLTail7Ops s
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail7Ops s ∧
    (s'.getR .x26).toNat =
      ((s.getR .x26).toNat + (s.getR .x8).toNat * (s.mem (BitVec.ofNat 10 1011)).toNat +
        (s.mem (BitVec.ofNat 10 1004)).toNat * 2 ^ 28) % 2 ^ 32 ∧
    s'.getR .x2 = 0x00000ef0#32 ∧ s'.getR .x12 = s.getR .x12 ∧
    s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro s hspS
  dsimp only [p4QLTail7Ops, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS,
    show (0x00000ef0#32 + 220#32).extractLsb' 2 10 = BitVec.ofNat 10 1011 from rfl,
    show (0x00000ef0#32 + 192#32).extractLsb' 2 10 = BitVec.ofNat 10 1004 from rfl,
    mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨by decide, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [Nat.add_mod, Nat.mod_mod]

/-- Phase 4 (`p4QLOps`): computes `P = (q * edL) % 2^256` into `64..91(sp)` (`972..978`) and `x26`
(`P[7]`),
setting `a2 = 0xea4` (`const_L`). -/
theorem execOpsPure_p4QL (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32)
    (hL : ∀ i : Nat, i < 8 →
      fs.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32) :
    let fs' := execOpsPure p4QLOps fs
    let q := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (1004 + i))
    let pOut := ((List.range 7).map fun i => fs'.mem (BitVec.ofNat 10 (972 + i))) ++ [fs'.getR .x26]
    opsReady ed25519_4core_scalar_s.imageBytes p4QLOps fs ∧
    limbs32Val pOut = (limbs32Val q * edL) % 2 ^ 256 ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧ fs'.getR .x12 = 0x00000ea4#32 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < 972 ∨ 979 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hLlo : limbs32Val [scalarSConstLWords.getD 0 0#32, scalarSConstLWords.getD 1 0#32,
      scalarSConstLWords.getD 2 0#32, scalarSConstLWords.getD 3 0#32] + 2 ^ 252 = edL := by
    decide +kernel
  -- Setup (10 ops)
  have hSet : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
      let s' := execOpsPure p4QLSetOps s
      opsReady ed25519_4core_scalar_s.imageBytes p4QLSetOps s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧ s'.getR .x12 = 0x00000ea4#32 ∧
      s'.getR .x8 = s.mem (BitVec.ofNat 10 937) ∧ s'.getR .x9 = s.mem (BitVec.ofNat 10 938) ∧
      s'.getR .x3 = s.mem (BitVec.ofNat 10 939) ∧ s'.getR .x4 = s.mem (BitVec.ofNat 10 940) ∧
      s'.getR .x5 = 0#32 ∧ s'.getR .x6 = 0#32 ∧ s'.getR .x7 = 0#32 ∧ s'.getR .x26 = 0#32 ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro s hspS
    dsimp only [p4QLSetOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hspS, mem_setR,
      f0_setR, f1_setR, f2_setR, f3_setR]
    refine ⟨by decide, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      trivial, trivial, trivial, trivial, trivial⟩
  -- Compose p4QLSet + qlStep 0..3 + tail4..7!
  have hP4Split : p4QLOps =
      (((((((p4QLSetOps ++ qlStepOps 0 .x5 .x6 .x7 .x26) ++
        qlStepOps 1 .x6 .x7 .x26 .x5) ++ qlStepOps 2 .x7 .x26 .x5 .x6) ++
        qlStepOps 3 .x26 .x5 .x6 .x7) ++ p4QLTail4Ops) ++ p4QLTail5Ops) ++ p4QLTail6Ops) ++
          p4QLTail7Ops := by
    simp only [p4QLOps, p4QL_tail_split, List.append_assoc]
  rw [hP4Split,
    opsReady_append, opsReady_append, opsReady_append, opsReady_append,
    opsReady_append, opsReady_append, opsReady_append, opsReady_append]
  simp only [execOpsPure_append]
  have ⟨hrS, h0sp, h012, h0x8, h0x9, h0x3, h0x4, h0x5, h0x6, h0x7, h0x26, h0m, h0f0, h0f1, h0f2,
    h0f3⟩ := hSet fs hsp
  obtain ⟨a0, ha0⟩ : ∃ s, s = execOpsPure p4QLSetOps fs := ⟨_, rfl⟩
  rw [← ha0] at h0sp h012 h0x8 h0x9 h0x3 h0x4 h0x5 h0x6 h0x7 h0x26 h0m h0f0 h0f1 h0f2 h0f3 ⊢
  have ⟨hr1, heq1, h1sp, h1x8, h1x9, h1x3, h1x4, h112, h1f0, h1f1, h1f2, h1f3, h1m⟩ :=
    execOpsPure_qlStep 0 .x5 .x6 .x7 .x26 a0 (by decide) (.inl rfl) h0sp
  obtain ⟨a1, ha1⟩ : ∃ s, s = execOpsPure (qlStepOps 0 .x5 .x6 .x7 .x26) a0 := ⟨_, rfl⟩
  rw [← ha1] at heq1 h1sp h1x8 h1x9 h1x3 h1x4 h112 h1f0 h1f1 h1f2 h1f3 h1m ⊢
  have ⟨hr2, heq2, h2sp, h2x8, h2x9, h2x3, h2x4, h212, h2f0, h2f1, h2f2, h2f3, h2m⟩ :=
    execOpsPure_qlStep 1 .x6 .x7 .x26 .x5 a1 (by decide) (.inr (.inl rfl)) (h1sp.trans h0sp)
  obtain ⟨a2, ha2⟩ : ∃ s, s = execOpsPure (qlStepOps 1 .x6 .x7 .x26 .x5) a1 := ⟨_, rfl⟩
  rw [← ha2] at heq2 h2sp h2x8 h2x9 h2x3 h2x4 h212 h2f0 h2f1 h2f2 h2f3 h2m ⊢
  have ⟨hr3, heq3, h3sp, h3x8, h3x9, h3x3, h3x4, h312, h3f0, h3f1, h3f2, h3f3, h3m⟩ :=
    execOpsPure_qlStep 2 .x7 .x26 .x5 .x6 a2 (by decide) (.inr (.inr (.inl rfl)))
    (h2sp.trans (h1sp.trans h0sp))
  obtain ⟨a3, ha3⟩ : ∃ s, s = execOpsPure (qlStepOps 2 .x7 .x26 .x5 .x6) a2 := ⟨_, rfl⟩
  rw [← ha3] at heq3 h3sp h3x8 h3x9 h3x3 h3x4 h312 h3f0 h3f1 h3f2 h3f3 h3m ⊢
  have ⟨hr4, heq4, h4sp, h4x8, h4x9, h4x3, h4x4, h412, h4f0, h4f1, h4f2, h4f3, h4m⟩ :=
    execOpsPure_qlStep 3 .x26 .x5 .x6 .x7 a3 (by decide) (.inr (.inr (.inr rfl)))
    (h3sp.trans (h2sp.trans (h1sp.trans h0sp)))
  obtain ⟨a4, ha4⟩ : ∃ s, s = execOpsPure (qlStepOps 3 .x26 .x5 .x6 .x7) a3 := ⟨_, rfl⟩
  rw [← ha4] at heq4 h4sp h4x8 h4x9 h4x3 h4x4 h412 h4f0 h4f1 h4f2 h4f3 h4m ⊢
  have ha4sp : a4.getR .x2 = 0x00000ef0#32 := h4sp.trans (h3sp.trans (h2sp.trans (h1sp.trans h0sp)))
  have ⟨hrt4, heqt4, ht4sp, ht412, ht4x8, ht4x9, ht4x3, ht4x4, ht4m, ht4f0, ht4f1, ht4f2, ht4f3⟩ :=
    p4QL_tail4 a4 ha4sp
  obtain ⟨t4, ht4⟩ : ∃ s, s = execOpsPure p4QLTail4Ops a4 := ⟨_, rfl⟩
  rw [← ht4] at heqt4 ht4sp ht412 ht4x8 ht4x9 ht4x3 ht4x4 ht4m ht4f0 ht4f1 ht4f2 ht4f3 ⊢
  have ⟨hrt5, heqt5, ht5sp, ht512, ht5x8, ht5x9, ht5x3, ht5m, ht5f0, ht5f1, ht5f2, ht5f3⟩ :=
    p4QL_tail5 t4 ht4sp
  obtain ⟨t5, ht5⟩ : ∃ s, s = execOpsPure p4QLTail5Ops t4 := ⟨_, rfl⟩
  rw [← ht5] at heqt5 ht5sp ht512 ht5x8 ht5x9 ht5x3 ht5m ht5f0 ht5f1 ht5f2 ht5f3 ⊢
  have ⟨hrt6, heqt6, ht6sp, ht612, ht6x8, ht6m, ht6f0, ht6f1, ht6f2, ht6f3⟩ := p4QL_tail6 t5 ht5sp
  obtain ⟨t6, ht6⟩ : ∃ s, s = execOpsPure p4QLTail6Ops t5 := ⟨_, rfl⟩
  rw [← ht6] at heqt6 ht6sp ht612 ht6x8 ht6m ht6f0 ht6f1 ht6f2 ht6f3 ⊢
  have ⟨hrt7, heqt7, ht7sp, ht712, ht7m, ht7f0, ht7f1, ht7f2, ht7f3⟩ := p4QL_tail7 t6 ht6sp
  obtain ⟨t7, ht7⟩ : ∃ s, s = execOpsPure p4QLTail7Ops t6 := ⟨_, rfl⟩
  rw [← ht7] at heqt7 ht7sp ht712 ht7m ht7f0 ht7f1 ht7f2 ht7f3 ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrS, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hrt4⟩, hrt5⟩, hrt6⟩, hrt7⟩, ?_,
    ht7sp,
      ht712.trans
      (ht612.trans
      (ht512.trans (ht412.trans (h412.trans (h312.trans (h212.trans (h112.trans h012))))))),
    ht7f0.trans
      (ht6f0.trans
      (ht5f0.trans (ht4f0.trans (h4f0.trans (h3f0.trans (h2f0.trans (h1f0.trans h0f0))))))),
    ht7f1.trans
      (ht6f1.trans
      (ht5f1.trans (ht4f1.trans (h4f1.trans (h3f1.trans (h2f1.trans (h1f1.trans h0f1))))))),
    ht7f2.trans
      (ht6f2.trans
      (ht5f2.trans (ht4f2.trans (h4f2.trans (h3f2.trans (h2f2.trans (h1f2.trans h0f2))))))),
    ht7f3.trans
      (ht6f3.trans
      (ht5f3.trans (ht4f3.trans (h4f3.trans (h3f3.trans (h2f3.trans (h1f3.trans h0f3))))))),
    fun a ha => ?_⟩
  · -- Combine exact 4-limb low product + modular tails mod 2^256!
    let L0 := scalarSConstLWords.getD 0 0#32; let L1 := scalarSConstLWords.getD 1 0#32
    let L2 := scalarSConstLWords.getD 2 0#32; let L3 := scalarSConstLWords.getD 3 0#32
    let Llo := limbs32Val [L0, L1, L2, L3]
    let q0 := fs.mem (BitVec.ofNat 10 1004); let q1 := fs.mem (BitVec.ofNat 10 1005)
    let q2 := fs.mem (BitVec.ofNat 10 1006); let q3 := fs.mem (BitVec.ofNat 10 1007)
    let q4 := fs.mem (BitVec.ofNat 10 1008); let q5 := fs.mem (BitVec.ofNat 10 1009)
    let q6 := fs.mem (BitVec.ofNat 10 1010); let q7 := fs.mem (BitVec.ofNat 10 1011)
    have hqPres : ∀ k : Nat, k < 8 →
        a0.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        a1.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        a2.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        a3.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        a4.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        t4.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        t5.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) ∧
        t6.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) := by
      intro k hk
      have hne : ∀ m : Nat, 972 ≤ m → m < 979 → BitVec.ofNat 10 (1004 + k) ≠ BitVec.ofNat 10 m :=
        fun m h1 h2 he => by
        have := congrArg BitVec.toNat he; simp only [BitVec.toNat_ofNat] at this; omega
      have e0 : a0.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        congrFun h0m _
      have e1 : a1.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (h1m _ (hne 972 (by decide) (by decide))).trans e0
      have e2 : a2.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (h2m _ (hne 973 (by decide) (by decide))).trans e1
      have e3 : a3.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (h3m _ (hne 974 (by decide) (by decide))).trans e2
      have e4 : a4.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (h4m _ (hne 975 (by decide) (by decide))).trans e3
      have e5 : t4.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (ht4m _ (hne 976 (by decide) (by decide))).trans e4
      have e6 : t5.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (ht5m _ (hne 977 (by decide) (by decide))).trans e5
      have e7 : t6.mem (BitVec.ofNat 10 (1004 + k)) = fs.mem (BitVec.ofNat 10 (1004 + k)) :=
        (ht6m _ (hne 978 (by decide) (by decide))).trans e6
      exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    have hR : a0.getR .x8 = L0 ∧ a0.getR .x9 = L1 ∧ a0.getR .x3 = L2 ∧ a0.getR .x4 = L3 :=
      ⟨h0x8.trans (hL 0 (by decide)), h0x9.trans (hL 1 (by decide)),
       h0x3.trans (hL 2 (by decide)), h0x4.trans (hL 3 (by decide))⟩
    change (a1.mem (BitVec.ofNat 10 972)).toNat + 2 ^ 32 * limbs32Val [a1.getR .x6, a1.getR .x7,
      a1.getR .x26, a1.getR .x5] = _ at heq1
    change (a2.mem (BitVec.ofNat 10 973)).toNat + 2 ^ 32 * limbs32Val [a2.getR .x7, a2.getR .x26,
      a2.getR .x5, a2.getR .x6] = _ at heq2
    change (a3.mem (BitVec.ofNat 10 974)).toNat + 2 ^ 32 * limbs32Val [a3.getR .x26, a3.getR .x5,
      a3.getR .x6, a3.getR .x7] = _ at heq3
    change (a4.mem (BitVec.ofNat 10 975)).toNat + 2 ^ 32 * limbs32Val [a4.getR .x5, a4.getR .x6,
      a4.getR .x7, a4.getR .x26] = _ at heq4
    rw [h0x5, h0x6, h0x7, h0x26, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, (hqPres 0 (by decide)).1] at heq1
    rw [h1x8, h1x9, h1x3, h1x4, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      (hqPres 1 (by decide)).2.1] at heq2
    rw [h2x8, h1x8, h2x9, h1x9, h2x3, h1x3, h2x4, h1x4, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      (hqPres 2 (by decide)).2.2.1] at heq3
    rw [h3x8, h2x8, h1x8, h3x9, h2x9, h1x9, h3x3, h2x3, h1x3, h3x4, h2x4, h1x4, hR.1, hR.2.1,
      hR.2.2.1, hR.2.2.2, (hqPres 3 (by decide)).2.2.2.1] at heq4
    have hLow4 := limbs4_p1_chain (B := 2 ^ 32) heq1 heq2 heq3 heq4
    have hz4 : limbs32Val [0#32, 0#32, 0#32, 0#32] = 0 := by decide
    rw [hz4, Nat.zero_add] at hLow4
    -- Rewrite tails to use L0..L3 and q4..q7, q0
    change ((t4.mem (BitVec.ofNat 10 976)).toNat + 2 ^ 32 * limbs32Val [t4.getR .x6, t4.getR .x7,
      t4.getR .x26]) % 2 ^ 128 = _ at heqt4
    change ((t5.mem (BitVec.ofNat 10 977)).toNat + 2 ^ 32 * limbs32Val [t5.getR .x7,
      t5.getR .x26]) % 2 ^ 96 = _ at heqt5
    change ((t6.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (t6.getR .x26).toNat) % 2 ^ 64 =
      _ at heqt6
    change (t7.getR .x26).toNat = _ at heqt7
    rw [h4x8, h3x8, h2x8, h1x8, h4x9, h3x9, h2x9, h1x9, h4x3, h3x3, h2x3, h1x3, h4x4, h3x4, h2x4,
      h1x4,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, (hqPres 4 (by decide)).2.2.2.2.1] at heqt4
    rw [ht4x8, h4x8, h3x8, h2x8, h1x8, ht4x9, h4x9, h3x9, h2x9, h1x9, ht4x3, h4x3, h3x3, h2x3, h1x3,
      hR.1, hR.2.1, hR.2.2.1, (hqPres 5 (by decide)).2.2.2.2.2.1] at heqt5
    rw [ht5x8, ht4x8, h4x8, h3x8, h2x8, h1x8, ht5x9, ht4x9, h4x9, h3x9, h2x9, h1x9,
      hR.1, hR.2.1, (hqPres 6 (by decide)).2.2.2.2.2.2.1] at heqt6
    rw [ht6x8, ht5x8, ht4x8, h4x8, h3x8, h2x8, h1x8, hR.1,
      (hqPres 7 (by decide)).2.2.2.2.2.2.2, (hqPres 0 (by decide)).2.2.2.2.2.2.2] at heqt7
    -- Final outputs read from `t7.mem`
    have hp0 : t7.mem (BitVec.ofNat 10 972) = a1.mem (BitVec.ofNat 10 972) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide), h4m _ (by decide),
        h3m _ (by decide), h2m _ (by decide)]
    have hp1 : t7.mem (BitVec.ofNat 10 973) = a2.mem (BitVec.ofNat 10 973) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide), h4m _ (by decide),
        h3m _ (by decide)]
    have hp2 : t7.mem (BitVec.ofNat 10 974) = a3.mem (BitVec.ofNat 10 974) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide), h4m _ (by decide)]
    have hp3 : t7.mem (BitVec.ofNat 10 975) = a4.mem (BitVec.ofNat 10 975) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide)]
    have hp4 : t7.mem (BitVec.ofNat 10 976) = t4.mem (BitVec.ofNat 10 976) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide)]
    have hp5 : t7.mem (BitVec.ofNat 10 977) = t5.mem (BitVec.ofNat 10 977) := by
      rw [ht7m, ht6m _ (by decide)]
    have hp6 : t7.mem (BitVec.ofNat 10 978) = t6.mem (BitVec.ofNat 10 978) := congrFun ht7m _
    -- Modular cascade: lift mod 2^32 → mod 2^64 → mod 2^96 → mod 2^128 → mod 2^256
    have modLift : ∀ (k : Nat) (x y z a b : Nat), y % 2 ^ k = z % 2 ^ k →
        (x + 2 ^ 32 * y) % 2 ^ (32 + k) = (x + 2 ^ 32 * z) % 2 ^ (32 + k) := fun k x y z _ _ h => by
      rw [Nat.add_mod, Nat.add_mod x, Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
    have hModMul : ∀ (a b c m : Nat), a % m = b → (a * c) % m = (b * c) % m := fun a b c m h => by
      rw [Nat.mul_mod, Nat.mul_mod b c, ← h, Nat.mod_mod]
    have hMod7 : (t7.getR .x26).toNat % 2 ^ 32 =
        ((t6.getR .x26).toNat + Llo * q7.toNat + q0.toNat * 2 ^ 28) % 2 ^ 32 := by
      rw [Nat.mod_eq_of_lt (t7.getR .x26).isLt, heqt7]
      have hLmod : Llo % 2 ^ 32 = L0.toNat := by
        dsimp only [Llo, limbs32Val]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt L0.isLt]
      rw [Nat.add_mod _ (q0.toNat * 2 ^ 28), Nat.add_mod (t6.getR .x26).toNat,
        Nat.add_mod _ (q0.toNat * 2 ^ 28), Nat.add_mod (t6.getR .x26).toNat,
        hModMul Llo L0.toNat q7.toNat (2 ^ 32) hLmod]
    have hMod6 : ((t6.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (t7.getR .x26).toNat) % 2 ^ 64 =
        (limbs32Val [t5.getR .x7,
          t5.getR .x26] + Llo * (q6.toNat + 2 ^ 32 * q7.toNat) + q0.toNat * 2 ^ 60) % 2 ^ 64 := by
      have h1 := modLift 32 (t6.mem (BitVec.ofNat 10 978)).toNat (t7.getR .x26).toNat _ 0 0 hMod7
      rw [show 32 + 32 = 64 from rfl] at h1
      rw [h1]
      have h2 : (t6.mem (BitVec.ofNat 10 978)).toNat +
        2 ^ 32 * ((t6.getR .x26).toNat + Llo * q7.toNat + q0.toNat * 2 ^ 28) =
          ((t6.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (t6.getR .x26).toNat) +
          (2 ^ 32 * (Llo * q7.toNat) + q0.toNat * 2 ^ 60) := by
        rw [Nat.mul_add, Nat.mul_add]
        have : 2 ^ 32 * (q0.toNat * 2 ^ 28) = q0.toNat * 2 ^ 60 := by
          rw [show (2 ^ 60 : Nat) = 2 ^ 32 * 2 ^ 28 by rw [← Nat.pow_add]]; ac_rfl
        omega
      rw [h2, Nat.add_mod, heqt6, ← Nat.add_mod]
      have hLmod64 : Llo % 2 ^ 64 = limbs32Val [L0, L1] := by
        have hsp := limbs32Val_append [L0, L1] [L2, L3]
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
        have hlt := limbs32Val_lt [L0, L1]; simp only [List.length_cons, List.length_nil] at hlt
        change limbs32Val [L0, L1, L2, L3] % 2 ^ 64 = _
        rw [hsp, show 32 * (0 + 1 + 1) = 64 from rfl, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt]
      have h3 : limbs32Val [t5.getR .x7,
        t5.getR .x26] + Llo * (q6.toNat + 2 ^ 32 * q7.toNat) + q0.toNat * 2 ^ 60 =
          (limbs32Val [t5.getR .x7,
            t5.getR .x26] + Llo * q6.toNat) + (2 ^ 32 * (Llo * q7.toNat) + q0.toNat * 2 ^ 60) := by
        rw [Nat.mul_add]
        have : Llo * (2 ^ 32 * q7.toNat) = 2 ^ 32 * (Llo * q7.toNat) := by ac_rfl
        omega
      rw [h3, Nat.add_mod (limbs32Val [t5.getR .x7, t5.getR .x26] + Llo * q6.toNat),
        Nat.add_mod (limbs32Val [t5.getR .x7, t5.getR .x26] + limbs32Val [L0, L1] * q6.toNat),
        Nat.add_mod (limbs32Val [t5.getR .x7, t5.getR .x26]) (Llo * q6.toNat),
        Nat.add_mod (limbs32Val [t5.getR .x7, t5.getR .x26]) (limbs32Val [L0, L1] * q6.toNat),
        hModMul Llo (limbs32Val [L0, L1]) q6.toNat (2 ^ 64) hLmod64]
    have hMod5 : ((t5.mem (BitVec.ofNat 10 977)).toNat +
      2 ^ 32 * ((t6.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (t7.getR .x26).toNat)) % 2 ^ 96 =
        (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26] +
         Llo * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat)) + q0.toNat * 2 ^ 92) % 2 ^ 96 :=
           by
      have h1 := modLift 64 (t5.mem (BitVec.ofNat 10 977)).toNat _ _ 0 0 hMod6
      rw [show 32 + 64 = 96 from rfl] at h1; rw [h1]
      have h2 : (t5.mem (BitVec.ofNat 10 977)).toNat + 2 ^ 32 * (limbs32Val [t5.getR .x7,
        t5.getR .x26] +
          Llo * (q6.toNat + 2 ^ 32 * q7.toNat) + q0.toNat * 2 ^ 60) =
          ((t5.mem (BitVec.ofNat 10 977)).toNat + 2 ^ 32 * limbs32Val [t5.getR .x7, t5.getR .x26]) +
          (2 ^ 32 * (Llo * (q6.toNat + 2 ^ 32 * q7.toNat)) + q0.toNat * 2 ^ 92) := by
        rw [Nat.mul_add, Nat.mul_add]
        have : 2 ^ 32 * (q0.toNat * 2 ^ 60) = q0.toNat * 2 ^ 92 := by
          rw [show (2 ^ 92 : Nat) = 2 ^ 32 * 2 ^ 60 by rw [← Nat.pow_add]]; ac_rfl
        omega
      rw [h2, Nat.add_mod, heqt5, ← Nat.add_mod]
      have hLmod96 : Llo % 2 ^ 96 = limbs32Val [L0, L1, L2] := by
        have hsp := limbs32Val_append [L0, L1, L2] [L3]
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
        have hlt := limbs32Val_lt [L0, L1, L2]; simp only [List.length_cons, List.length_nil] at hlt
        change limbs32Val [L0, L1, L2, L3] % 2 ^ 96 = _
        rw [hsp, show 32 * (0 + 1 + 1 + 1) = 96 from rfl, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt]
      have h3 : limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26] +
          Llo * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat)) + q0.toNat * 2 ^ 92 =
          (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26] + Llo * q5.toNat) +
          (2 ^ 32 * (Llo * (q6.toNat + 2 ^ 32 * q7.toNat)) + q0.toNat * 2 ^ 92) := by
        rw [Nat.mul_add]
        have : Llo * (2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat)) =
          2 ^ 32 * (Llo * (q6.toNat + 2 ^ 32 * q7.toNat)) := by ac_rfl
        omega
      rw [h3, Nat.add_mod (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26] + Llo * q5.toNat),
        Nat.add_mod (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26] + limbs32Val [L0, L1,
          L2] * q5.toNat),
        Nat.add_mod (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26]) (Llo * q5.toNat),
        Nat.add_mod (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26]) (limbs32Val [L0, L1,
          L2] * q5.toNat),
        hModMul Llo (limbs32Val [L0, L1, L2]) q5.toNat (2 ^ 96) hLmod96]
    have hMod4 : ((t4.mem (BitVec.ofNat 10 976)).toNat +
      2 ^ 32 * ((t5.mem (BitVec.ofNat 10 977)).toNat +
        2 ^ 32 * ((t6.mem (BitVec.ofNat 10 978)).toNat +
          2 ^ 32 * (t7.getR .x26).toNat))) % 2 ^ 128 =
        (limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7, a4.getR .x26] +
         Llo * limbs32Val [q4, q5, q6, q7] + q0.toNat * 2 ^ 124) % 2 ^ 128 := by
      have h1 := modLift 96 (t4.mem (BitVec.ofNat 10 976)).toNat _ _ 0 0 hMod5
      rw [show 32 + 96 = 128 from rfl] at h1; rw [h1]
      have h2 : (t4.mem (BitVec.ofNat 10 976)).toNat + 2 ^ 32 * (limbs32Val [t4.getR .x6,
        t4.getR .x7, t4.getR .x26] +
          Llo * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat)) + q0.toNat * 2 ^ 92) =
          ((t4.mem (BitVec.ofNat 10 976)).toNat + 2 ^ 32 * limbs32Val [t4.getR .x6, t4.getR .x7,
            t4.getR .x26]) +
          (2 ^ 32 * (Llo * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat))) +
            q0.toNat * 2 ^ 124) := by
        rw [Nat.mul_add, Nat.mul_add]
        have : 2 ^ 32 * (q0.toNat * 2 ^ 92) = q0.toNat * 2 ^ 124 := by
          rw [show (2 ^ 124 : Nat) = 2 ^ 32 * 2 ^ 92 by rw [← Nat.pow_add]]; ac_rfl
        omega
      rw [h2, Nat.add_mod, heqt4, ← Nat.add_mod]
      have h3 : limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7, a4.getR .x26] +
          Llo * limbs32Val [q4, q5, q6, q7] + q0.toNat * 2 ^ 124 =
          (limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7, a4.getR .x26] + Llo * q4.toNat) +
          (2 ^ 32 * (Llo * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat))) +
            q0.toNat * 2 ^ 124) := by
        have : limbs32Val [q4, q5, q6,
          q7] = q4.toNat + 2 ^ 32 * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat)) := by
          simp [limbs32Val]
        rw [this, Nat.mul_add]
        have : Llo * (2 ^ 32 * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat))) =
            2 ^ 32 * (Llo * (q5.toNat + 2 ^ 32 * (q6.toNat + 2 ^ 32 * q7.toNat))) := by ac_rfl
        omega
      rw [h3]
    -- Lift mod 2^128 → mod 2^256 with `hLow4`!
    let pLo4 := limbs32Val [a1.mem (BitVec.ofNat 10 972), a2.mem (BitVec.ofNat 10 973),
      a3.mem (BitVec.ofNat 10 974), a4.mem (BitVec.ofNat 10 975)]
    let pHi4 := limbs32Val [t4.mem (BitVec.ofNat 10 976), t5.mem (BitVec.ofNat 10 977),
      t6.mem (BitVec.ofNat 10 978), t7.getR .x26]
    have hOutLt : pLo4 + 2 ^ 128 * pHi4 < 2 ^ 256 := by
      have h1 := limbs32Val_lt [a1.mem (BitVec.ofNat 10 972), a2.mem (BitVec.ofNat 10 973),
        a3.mem (BitVec.ofNat 10 974), a4.mem (BitVec.ofNat 10 975)]
      have h2 := limbs32Val_lt [t4.mem (BitVec.ofNat 10 976), t5.mem (BitVec.ofNat 10 977),
        t6.mem (BitVec.ofNat 10 978), t7.getR .x26]
      simp only [List.length_cons, List.length_nil] at h1 h2
      have : 2 ^ 128 * pHi4 + 2 ^ 128 ≤ 2 ^ 128 * 2 ^ 128 := by
        have := Nat.mul_le_mul_left (2 ^ 128) (Nat.succ_le_of_lt h2)
        rw [Nat.mul_succ] at this
        exact this
      have : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by rw [← Nat.pow_add]
      omega
    have hOutSplit : limbs32Val (((List.range 7).map fun i =>
      t7.mem (BitVec.ofNat 10 (972 + i))) ++ [t7.getR .x26]) =
        pLo4 + 2 ^ 128 * pHi4 := by
      have hsp := limbs32Val_append
        [t7.mem (BitVec.ofNat 10 972), t7.mem (BitVec.ofNat 10 973),
         t7.mem (BitVec.ofNat 10 974), t7.mem (BitVec.ofNat 10 975)]
        [t7.mem (BitVec.ofNat 10 976), t7.mem (BitVec.ofNat 10 977),
         t7.mem (BitVec.ofNat 10 978), t7.getR .x26]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
      change limbs32Val [t7.mem (BitVec.ofNat 10 972), t7.mem (BitVec.ofNat 10 973),
        t7.mem (BitVec.ofNat 10 974), t7.mem (BitVec.ofNat 10 975),
        t7.mem (BitVec.ofNat 10 976), t7.mem (BitVec.ofNat 10 977),
        t7.mem (BitVec.ofNat 10 978), t7.getR .x26] = _
      rw [hsp, hp0, hp1, hp2, hp3, hp4, hp5, hp6]
    rw [hOutSplit, ← Nat.mod_eq_of_lt hOutLt]
    have hHiEq : pHi4 =
      (t4.mem (BitVec.ofNat 10 976)).toNat + 2 ^ 32 * ((t5.mem (BitVec.ofNat 10 977)).toNat +
        2 ^ 32 * ((t6.mem (BitVec.ofNat 10 978)).toNat + 2 ^ 32 * (t7.getR .x26).toNat)) := by
      simp [pHi4, limbs32Val]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
    rw [Nat.add_mod, h256, Nat.mul_mod_mul_left, hHiEq, hMod4, ← Nat.mul_mod_mul_left, ← h256,
      ← Nat.add_mod]
    have hLow4' : pLo4 + 2 ^ 128 * limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7,
      a4.getR .x26] =
        Llo * limbs32Val [q0, q1, q2, q3] := by
      dsimp only [pLo4, Llo, limbs32Val] at hLow4 ⊢; exact hLow4
    have hQfull : limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] =
        limbs32Val [q0, q1, q2, q3] + 2 ^ 128 * limbs32Val [q4, q5, q6, q7] := by
      have := limbs32Val_append [q0, q1, q2, q3] [q4, q5, q6, q7]
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using this
    have hEq256 : pLo4 + 2 ^ 128 * (limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7,
      a4.getR .x26] +
        Llo * limbs32Val [q4, q5, q6, q7] + q0.toNat * 2 ^ 124) =
        limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] * Llo + q0.toNat * 2 ^ 252 := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc, hLow4', hQfull, Nat.add_mul]
      have p1 : 2 ^ 128 * (q0.toNat * 2 ^ 124) = q0.toNat * 2 ^ 252 := by
        rw [show (2 ^ 252 : Nat) = 2 ^ 128 * 2 ^ 124 by rw [← Nat.pow_add]]; ac_rfl
      have p2 : 2 ^ 128 * (Llo * limbs32Val [q4, q5, q6, q7]) = 2 ^ 128 * limbs32Val [q4, q5, q6,
        q7] * Llo := by ac_rfl
      have p3 : Llo * limbs32Val [q0, q1, q2, q3] = limbs32Val [q0, q1, q2, q3] * Llo :=
        Nat.mul_comm _ _
      rw [p1, p2, p3]
    rw [hEq256, ← hLlo, Nat.mul_add]
    change (limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] * Llo + q0.toNat * 2 ^ 252) % 2 ^ 256 =
      (limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] * Llo +
       limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] * 2 ^ 252) % 2 ^ 256
    have hq0Mod : (limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] * 2 ^ 252) % 2 ^ 256 =
        (q0.toNat * 2 ^ 252) % 2 ^ 256 := by
      rw [limbs32Val_cons, Nat.add_mul]
      have : 2 ^ 32 * limbs32Val [q1, q2, q3, q4, q5, q6, q7] * 2 ^ 252 =
          (2 ^ 28 * limbs32Val [q1, q2, q3, q4, q5, q6, q7]) * 2 ^ 256 := by
        rw [show (2 ^ 256 : Nat) = 2 ^ 4 * 2 ^ 252 by rw [← Nat.pow_add],
            show (2 ^ 32 : Nat) = 2 ^ 28 * 2 ^ 4 by rw [← Nat.pow_add]]; ac_rfl
      rw [this, Nat.add_mul_mod_self_right]
    rw [Nat.add_mod, Nat.add_mod _ (limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] * 2 ^ 252), hq0Mod]
  · have hne : ∀ k : Nat, k < 7 → a ≠ BitVec.ofNat 10 (972 + k) := fun k hk he => by
      subst he; simp only [BitVec.toNat_ofNat] at ha; omega
    rw [ht7m, ht6m a (hne 6 (by decide)), ht5m a (hne 5 (by decide)), ht4m a (hne 4 (by decide)),
      h4m a (hne 3 (by decide)), h3m a (hne 2 (by decide)), h2m a (hne 1 (by decide)),
      h1m a (hne 0 (by decide)), h0m]

/-- Phase 5 (`p5SubOps`): computes `S = (T[0..7] - P[0..7]) mod 2^256` into `(t0..x26)` and sets
`a1 = 0xfd0`. -/
theorem execOpsPure_p5Sub (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure p5SubOps fs
    let tLo := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (956 + i))
    let pW := ((List.range 7).map fun i => fs.mem (BitVec.ofNat 10 (972 + i))) ++ [fs.getR .x26]
    let sOut := [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x8,
                 fs'.getR .x9, fs'.getR .x3, fs'.getR .x4, fs'.getR .x26]
    opsReady ed25519_4core_scalar_s.imageBytes p5SubOps fs ∧
    (∃ b : Nat, limbs32Val sOut + limbs32Val pW = limbs32Val tLo + b * 2 ^ 256) ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧ fs'.getR .x11 = 0x00000fd0#32 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hStep : ∀ (dst : SReg) (idx : Nat) (s : FastState),
      idx ∈ [1, 2, 3, 4, 5, 6] →
      dst ≠ .x0 → dst ≠ .x2 → dst ≠ .x12 → dst ≠ .x13 → dst ≠ .x14 → dst ≠ .x15 → dst ≠ .x27 →
      s.getR .x2 = 0x00000ef0#32 → (s.getR .x27 = 0#32 ∨ s.getR .x27 = 1#32) →
      let s' := execOpsPure (subTpOps dst (4 * idx)) s
      opsReady ed25519_4core_scalar_s.imageBytes (subTpOps dst (4 * idx)) s ∧
      (s'.getR .x27 = 0#32 ∨ s'.getR .x27 = 1#32) ∧
      (s'.getR dst).toNat + (s.mem (BitVec.ofNat 10 (972 + idx))).toNat + (s.getR .x27).toNat =
        (s.mem (BitVec.ofNat 10 (956 + idx))).toNat + (s'.getR .x27).toNat * 2 ^ 32 ∧
      (∀ r, r ≠ dst → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → s'.getR r = s.getR r) ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro dst idx s hidx hd0 hd2 hd12 hd13 hd14 hd15 hd27 hspS hb
    have hi7 : idx < 7 := by simp at hidx; omega
    have haT := stack_addr_eq idx (by omega)
    have haP : (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (972 + idx) := by
      simpa only [show 64 + 4 * idx = 4 * (16 + idx) by omega,
        show 956 + (16 + idx) = 972 + idx by omega] using stack_addr_eq (16 + idx) (by omega)
    have hokT := stack_addr_ok idx (by omega)
    have hokP := stack_addr_ok (16 + idx) (by omega)
    rw [show 4 * (16 + idx) = 64 + 4 * idx by omega] at hokP
    dsimp only [subTpOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hd0, hd14, hd15, hd27.symm, hspS, haT, haP,
      mem_setR,
      f0_setR, f1_setR, f2_setR, f3_setR]
    have hsub :=
      bv32_sub2_borrow (s.mem (BitVec.ofNat 10 (956 + idx))) (s.mem (BitVec.ofNat 10 (972 +
      idx))) (s.getR .x27) hb
    refine ⟨⟨⟨hokT.2.1, hokT.2.2⟩, ⟨hokP.2.1, hokP.2.2⟩, trivial, trivial, trivial, trivial,
      trivial, trivial⟩,
      hsub.1, hsub.2, fun r hr h13 h14 h15 h27 => by
        simp [hr.symm, h13.symm, h14.symm, h15.symm, h27.symm],
      trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [p5SubOps]
  repeat rw [opsReady_append]
  repeat rw [execOpsPure_append]
  let s0 :=
    execOpsPure [.lw .x13 .x2 0#32, .lw .x14 .x2 64#32, .sltu .x27 .x13 .x14, .sub .x5 .x13 .x14] fs
  let s1 := execOpsPure (subTpOps .x6 4) s0
  let s2 := execOpsPure (subTpOps .x7 8) s1
  let s3 := execOpsPure (subTpOps .x8 12) s2
  let s4 := execOpsPure (subTpOps .x9 16) s3
  let s5 := execOpsPure (subTpOps .x3 20) s4
  let s6 := execOpsPure (subTpOps .x4 24) s5
  let s7 :=
    execOpsPure [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26, .sub .x26 .x13 .x27,
    .addi .x11 .x2 224#32] s6
  have h0P : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x13 .x2 0#32, .lw .x14 .x2 64#32,
    .sltu .x27 .x13 .x14, .sub .x5 .x13 .x14] fs ∧
      (s0.getR .x27 = 0#32 ∨ s0.getR .x27 = 1#32) ∧
      (s0.getR .x5).toNat + (fs.mem (BitVec.ofNat 10 972)).toNat =
        (fs.mem (BitVec.ofNat 10 956)).toNat + (s0.getR .x27).toNat * 2 ^ 32 ∧
      (∀ r, r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → s0.getR r = fs.getR r) ∧
      s0.mem = fs.mem ∧ s0.f0 = fs.f0 ∧ s0.f1 = fs.f1 ∧ s0.f2 = fs.f2 ∧ s0.f3 = fs.f3 := by
    dsimp only [s0, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp,
      show (0x00000ef0#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 956 from rfl,
      show (0x00000ef0#32 + 64#32).extractLsb' 2 10 = BitVec.ofNat 10 972 from rfl,
      mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
    refine ⟨by decide, by split <;> simp, ?_, fun r h5 h13 h14 h27 => by
      simp [h5.symm, h13.symm, h14.symm, h27.symm],
      trivial, trivial, trivial, trivial, trivial⟩
    have h := bv32_sub_borrow (fs.mem (BitVec.ofNat 10 956)) (fs.mem (BitVec.ofNat 10 972))
    by_cases c : fs.mem (BitVec.ofNat 10 956) < fs.mem (BitVec.ofNat 10 972)
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
  have h7P : ∀ s : FastState,
    s.getR .x2 = 0x00000ef0#32 → (s.getR .x27 = 0#32 ∨ s.getR .x27 = 1#32) →
      let s' :=
        execOpsPure [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26, .sub .x26 .x13 .x27,
        .addi .x11 .x2 224#32] s
      opsReady ed25519_4core_scalar_s.imageBytes [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26,
        .sub .x26 .x13 .x27, .addi .x11 .x2 224#32] s ∧
      (∃ b7 : Nat, (s'.getR .x26).toNat + (s.getR .x26).toNat + (s.getR .x27).toNat =
        (s.mem (BitVec.ofNat 10 963)).toNat + b7 * 2 ^ 32) ∧
      s'.getR .x11 = 0x00000fd0#32 ∧
      (∀ r, r ≠ .x11 → r ≠ .x13 → r ≠ .x26 → s'.getR r = s.getR r) ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro s hspS hb
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS,
      show (0x00000ef0#32 + 28#32).extractLsb' 2 10 = BitVec.ofNat 10 963 from rfl,
      mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
    have hsub := bv32_sub2_borrow (s.mem (BitVec.ofNat 10 963)) (s.getR .x26) (s.getR .x27) hb
    refine ⟨by decide, ⟨_, hsub.2⟩, rfl, fun r h11 h13 h26 => by
      simp [h11.symm, h13.symm, h26.symm],
      trivial, trivial, trivial, trivial, trivial⟩
  have ⟨hr0, hb0, heq0, hk0, hm0, hf00, hf01, hf02, hf03⟩ := h0P
  have h0sp : s0.getR .x2 = 0x00000ef0#32 :=
    (hk0 .x2 (by decide) (by decide) (by decide) (by decide)).trans hsp
  have ⟨hr1, hb1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ :=
    hStep .x6 1 s0 (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h0sp hb0
  have h1sp : s1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0sp
  have ⟨hr2, hb2, heq2, hk2, hm2, hf20, hf21, hf22, hf23⟩ :=
    hStep .x7 2 s1 (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h1sp hb1
  have h2sp : s2.getR .x2 = 0x00000ef0#32 :=
    (hk2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1sp
  have ⟨hr3, hb3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ :=
    hStep .x8 3 s2 (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h2sp hb2
  have h3sp : s3.getR .x2 = 0x00000ef0#32 :=
    (hk3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2sp
  have ⟨hr4, hb4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ :=
    hStep .x9 4 s3 (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h3sp hb3
  have h4sp : s4.getR .x2 = 0x00000ef0#32 :=
    (hk4 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3sp
  have ⟨hr5, hb5, heq5, hk5, hm5, hf50, hf51, hf52, hf53⟩ :=
    hStep .x3 5 s4 (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h4sp hb4
  have h5sp : s5.getR .x2 = 0x00000ef0#32 :=
    (hk5 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4sp
  have ⟨hr6, hb6, heq6, hk6, hm6, hf60, hf61, hf62, hf63⟩ :=
    hStep .x4 6 s5 (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h5sp hb5
  have h6sp : s6.getR .x2 = 0x00000ef0#32 :=
    (hk6 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5sp
  have ⟨hr7, ⟨b7, heq7⟩, h711, hk7, hm7, hf70, hf71, hf72, hf73⟩ := h7P s6 h6sp hb6
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, ⟨b7, ?_⟩,
    (hk7 .x2 (by decide) (by decide) (by decide)).trans h6sp, h711,
    (hk7 .x12 (by decide) (by decide)
      (by decide)).trans ((hk6 .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk5 .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk4 .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk3 .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk2 .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk1 .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (hk0 .x12 (by decide) (by decide) (by decide) (by decide)))))))),
    hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))),
    hf70.trans (hf60.trans (hf50.trans (hf40.trans (hf30.trans (hf20.trans (hf10.trans hf00)))))),
    hf71.trans (hf61.trans (hf51.trans (hf41.trans (hf31.trans (hf21.trans (hf11.trans hf01)))))),
    hf72.trans (hf62.trans (hf52.trans (hf42.trans (hf32.trans (hf22.trans (hf12.trans hf02)))))),
    hf73.trans (hf63.trans (hf53.trans (hf43.trans (hf33.trans (hf23.trans (hf13.trans hf03))))))⟩
  have h6x26 : s6.getR .x26 = fs.getR .x26 :=
    (hk6 .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk5 .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk4 .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk3 .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk2 .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk1 .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    (hk0 .x26 (by decide) (by decide) (by decide) (by decide)))))))
  have h7x5 : s7.getR .x5 = s0.getR .x5 :=
    (hk7 .x5 (by decide) (by decide)
      (by decide)).trans ((hk6 .x5 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk5 .x5 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk4 .x5 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk3 .x5 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk2 .x5 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    (hk1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)))))))
  have h7x6 : s7.getR .x6 = s1.getR .x6 :=
    (hk7 .x6 (by decide) (by decide)
      (by decide)).trans ((hk6 .x6 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk5 .x6 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk4 .x6 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk3 .x6 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (hk2 .x6 (by decide) (by decide) (by decide) (by decide) (by decide))))))
  have h7x7 : s7.getR .x7 = s2.getR .x7 :=
    (hk7 .x7 (by decide) (by decide)
      (by decide)).trans ((hk6 .x7 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk5 .x7 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((hk4 .x7 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    (hk3 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)))))
  have h7x8 : s7.getR .x8 = s3.getR .x8 :=
    (hk7 .x8 (by decide) (by decide)
      (by decide)).trans ((hk6 .x8 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    ((hk5 .x8 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (hk4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide))))
  have h7x9 : s7.getR .x9 = s4.getR .x9 :=
    (hk7 .x9 (by decide) (by decide)
      (by decide)).trans ((hk6 .x9 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
    (hk5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have h7x3 : s7.getR .x3 = s5.getR .x3 :=
    (hk7 .x3 (by decide) (by decide) (by decide)).trans (hk6 .x3 (by decide) (by decide) (by decide)
      (by decide) (by decide))
  have h7x4 : s7.getR .x4 = s6.getR .x4 := hk7 .x4 (by decide) (by decide) (by decide)
  change (s1.getR .x6).toNat + _ + (s0.getR .x27).toNat = _ + (s1.getR .x27).toNat * 2 ^ 32 at heq1
  change (s2.getR .x7).toNat + _ + (s1.getR .x27).toNat = _ + (s2.getR .x27).toNat * 2 ^ 32 at heq2
  change (s3.getR .x8).toNat + _ + (s2.getR .x27).toNat = _ + (s3.getR .x27).toNat * 2 ^ 32 at heq3
  change (s4.getR .x9).toNat + _ + (s3.getR .x27).toNat = _ + (s4.getR .x27).toNat * 2 ^ 32 at heq4
  change (s5.getR .x3).toNat + _ + (s4.getR .x27).toNat = _ + (s5.getR .x27).toNat * 2 ^ 32 at heq5
  change (s6.getR .x4).toNat + _ + (s5.getR .x27).toNat = _ + (s6.getR .x27).toNat * 2 ^ 32 at heq6
  change (s7.getR .x26).toNat + _ + (s6.getR .x27).toNat = _ + b7 * 2 ^ 32 at heq7
  rw [hm0] at heq1; rw [hm1, hm0] at heq2; rw [hm2, hm1, hm0] at heq3
  rw [hm3, hm2, hm1, hm0] at heq4; rw [hm4, hm3, hm2, hm1, hm0] at heq5
  rw [hm5, hm4, hm3, hm2, hm1, hm0] at heq6; rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0, h6x26] at heq7
  change limbs32Val [s7.getR .x5, s7.getR .x6, s7.getR .x7, s7.getR .x8,
    s7.getR .x9, s7.getR .x3, s7.getR .x4, s7.getR .x26] + _ = _
  rw [h7x5, h7x6, h7x7, h7x8, h7x9, h7x3, h7x4]
  change limbs32Val [s0.getR .x5, s1.getR .x6, s2.getR .x7, s3.getR .x8,
    s4.getR .x9, s5.getR .x3, s6.getR .x4, s7.getR .x26] +
    limbs32Val [fs.mem (BitVec.ofNat 10 972), fs.mem (BitVec.ofNat 10 973),
      fs.mem (BitVec.ofNat 10 974), fs.mem (BitVec.ofNat 10 975),
      fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
      fs.mem (BitVec.ofNat 10 978), fs.getR .x26] =
    limbs32Val [fs.mem (BitVec.ofNat 10 956), fs.mem (BitVec.ofNat 10 957),
      fs.mem (BitVec.ofNat 10 958), fs.mem (BitVec.ofNat 10 959),
      fs.mem (BitVec.ofNat 10 960), fs.mem (BitVec.ofNat 10 961),
      fs.mem (BitVec.ofNat 10 962), fs.mem (BitVec.ofNat 10 963)] + b7 * 2 ^ 256
  -- Chain 8 limbs via `limbs_sub_step` (reuse the helper from `ScalarSBase` / inline 8 steps!)
  have step : ∀ {d y x bi bo dr yr xr br : Nat},
      d + y + bi = x + bo * 2 ^ 32 → dr + yr + bo = xr + br →
      (d + 2 ^ 32 * dr) + (y + 2 ^ 32 * yr) + bi = (x + 2 ^ 32 * xr) + 2 ^ 32 * br := by
    intro d y x bi bo dr yr xr br ha hb
    have h1 := congrArg (2 ^ 32 * ·) hb
    simp only [Nat.mul_add] at h1; rw [Nat.mul_comm bo (2 ^ 32)] at ha; omega
  dsimp only [limbs32Val]
  have e7 : ((s7.getR .x26).toNat + 2 ^ 32 * 0) + ((fs.getR .x26).toNat + 2 ^ 32 * 0) +
    (s6.getR .x27).toNat =
      ((fs.mem (BitVec.ofNat 10 963)).toNat + 2 ^ 32 * 0) + 2 ^ 32 * b7 := by
    simp only [Nat.mul_zero, Nat.add_zero]; rw [Nat.mul_comm (2 ^ 32) b7]; exact heq7
  have e6 := step heq6 e7; have e5 := step heq5 e6; have e4 := step heq4 e5
  have e3 := step heq3 e4; have e2 := step heq2 e3; have e1 := step heq1 e2
  have h0' : (s0.getR .x5).toNat + (fs.mem (BitVec.ofNat 10 972)).toNat + 0 =
      (fs.mem (BitVec.ofNat 10 956)).toNat + (s0.getR .x27).toNat * 2 ^ 32 := by
        rw [Nat.add_zero]; exact heq0
  have e0 := step h0' e1
  simp only [Nat.add_zero] at e0
  have hp : 2 ^ 32 *
    (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * b7))))))) =
    b7 * 2 ^ 256 := by
    have h256 : (2 ^ 256 : Nat) =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by
      repeat rw [← Nat.pow_add]
    rw [h256]; ac_rfl
  rw [← hp]; exact e0

private theorem execOpsPure_fifoPush2_list (rs : List SReg) (s : FastState)
    (hlt : s.f2.entries.length + rs.length ≤ 9) :
    let ops := rs.map (FastOp.fifoPush 2)
    let s' := execOpsPure ops s
    opsReady ed25519_4core_scalar_s.imageBytes ops s ∧
    s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2.entries = s.f2.entries ++ rs.map s.getR ∧
    s'.f3 = s.f3 ∧ (∀ r', s'.getR r' = s.getR r') ∧ s'.mem = s.mem := by
  induction rs generalizing s with
  | nil =>
    exact ⟨trivial, rfl, rfl, (List.append_nil _).symm, rfl, fun _ => rfl, rfl⟩
  | cons r rest ih =>
    have hw : s.f2.writable = true :=
      decide_eq_true (show s.f2.entries.length < 9 by simp at hlt; omega)
    obtain ⟨s1, hs1⟩ : ∃ x, x = execOpPure (.fifoPush 2 r) s := ⟨_, rfl⟩
    have hs1f0 : s1.f0 = s.f0 := by
      rw [hs1]; dsimp only [execOpPure, FastState.getFifo, FastState.setFifo]; rfl
    have hs1f1 : s1.f1 = s.f1 := by
      rw [hs1]; dsimp only [execOpPure, FastState.getFifo, FastState.setFifo]; rfl
    have hs1f2 : s1.f2.entries = s.f2.entries ++ [s.getR r] := by
      rw [hs1]; dsimp only [execOpPure]
      change (s.f2.push (s.getR r)).entries = _
      dsimp only [BioFifo.push]; simp only [hw, ↓reduceIte]
    have hs1f3 : s1.f3 = s.f3 := by
      rw [hs1]; dsimp only [execOpPure, FastState.getFifo, FastState.setFifo]; rfl
    have hs1R : ∀ r', s1.getR r' = s.getR r' := fun r' => by
      rw [hs1]; dsimp only [execOpPure, FastState.getFifo, FastState.setFifo]
      cases r' <;> rfl
    have hs1m : s1.mem = s.mem := by
      rw [hs1]; dsimp only [execOpPure, FastState.getFifo, FastState.setFifo]; rfl
    have hlt1 : s1.f2.entries.length + rest.length ≤ 9 := by
      rw [hs1f2, List.length_append]; simp at hlt ⊢; omega
    have hrest := ih s1 hlt1
    have hmap : rest.map s1.getR = rest.map s.getR :=
      List.map_congr_left fun x _ => hs1R x
    dsimp only at hrest ⊢
    rw [List.map_cons, execOpsPure, opsReady, fastOpReady, ← hs1]
    refine ⟨⟨hw, hrest.1⟩, hrest.2.1.trans hs1f0, hrest.2.2.1.trans hs1f1, ?_,
      hrest.2.2.2.2.1.trans hs1f3, fun r' => (hrest.2.2.2.2.2.1 r').trans (hs1R r'),
      hrest.2.2.2.2.2.2.trans hs1m⟩
    rw [hrest.2.2.2.1, hs1f2, hmap, List.append_assoc, List.singleton_append, List.map_cons]

/-- Epilogue (`epiPureOps`, 13 ops after `readClk .x13`): computes 30-bit clock delta, pushes
`S[0..7]` to FIFO2, pushes delta to FIFO3. -/
theorem execOpsPure_epiPure (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32)
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries.length ≤ 8) :
    let fs' := execOpsPure epiPureOps fs
    let delta := ((fs.getR .x13 - fs.mem (BitVec.ofNat 10 1020)) <<< 2) >>> 2
    opsReady ed25519_4core_scalar_s.imageBytes epiPureOps fs ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧
    fs'.f2.entries = [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                      fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] ∧
    fs'.f3.entries = fs.f3.entries ++ [delta] ∧
    fs'.mem = fs.mem := by
  let preOps : List FastOp :=
    [.lw .x14 .x2 256#32, .sub .x13 .x13 .x14, .slli .x13 .x13 2, .srli .x13 .x13 2]
  let pushRs : List SReg := [.x5, .x6, .x7, .x8, .x9, .x3, .x4, .x26]
  have hSplit : epiPureOps = preOps ++ pushRs.map (FastOp.fifoPush 2) ++ [.fifoPush 3 .x13] := rfl
  rw [hSplit, opsReady_append, opsReady_append, execOpsPure_append, execOpsPure_append]
  obtain ⟨d0, hd0⟩ : ∃ x, x = execOpsPure preOps fs := ⟨_, rfl⟩
  rw [← hd0]
  have hd0P : opsReady ed25519_4core_scalar_s.imageBytes preOps fs ∧
      d0.getR .x13 = ((fs.getR .x13 - fs.mem (BitVec.ofNat 10 1020)) <<< 2) >>> 2 ∧
      (∀ r, r ≠ .x13 → r ≠ .x14 → d0.getR r = fs.getR r) ∧
      d0.mem = fs.mem ∧ d0.f0 = fs.f0 ∧ d0.f1 = fs.f1 ∧ d0.f2 = fs.f2 ∧ d0.f3 = fs.f3 := by
    rw [hd0]; dsimp only [preOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp,
      show (0x00000ef0#32 + 256#32).extractLsb' 2 10 = BitVec.ofNat 10 1020 from rfl,
      mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
    exact ⟨by decide, trivial, fun r h13 h14 => by simp [h13.symm, h14.symm],
      trivial, trivial, trivial, trivial, trivial⟩
  have ⟨hrd, hd13, hdk, hdm, hdf0, hdf1, hdf2, hdf3⟩ := hd0P
  obtain ⟨p7, hp7⟩ : ∃ x, x = execOpsPure (pushRs.map (FastOp.fifoPush 2)) d0 := ⟨_, rfl⟩
  rw [← hp7]
  have hP2 := execOpsPure_fifoPush2_list pushRs d0 (by rw [hdf2, hf2]; decide)
  dsimp only at hP2
  rw [← hp7] at hP2
  have ⟨hrP2, hp7f0, hp7f1, hp7f2, hp7f3, hp7R, hp7m⟩ := hP2
  have hp7f3' : p7.f3 = fs.f3 := hp7f3.trans hdf3
  have hp713 : p7.getR .x13 = ((fs.getR .x13 - fs.mem (BitVec.ofNat 10 1020)) <<< 2) >>> 2 :=
    (hp7R .x13).trans hd13
  have hw3 : p7.f3.writable = true :=
    decide_eq_true (show p7.f3.entries.length < 9 by rw [hp7f3']; omega)
  have hP3 : opsReady ed25519_4core_scalar_s.imageBytes [.fifoPush 3 .x13] p7 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f0 = p7.f0 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f1 = p7.f1 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f2 = p7.f2 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f3.entries = p7.f3.entries ++ [p7.getR .x13] ∧
      (execOpsPure [.fifoPush 3 .x13] p7).mem = p7.mem := by
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady, FastState.getFifo,
      FastState.setFifo,
      BioFifo.push]
    simp only [hw3, ↓reduceIte]
    exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  have ⟨hr8, h8f0, h8f1, h8f2, h8f3, h8m⟩ := hP3
  refine ⟨⟨⟨hrd, hrP2⟩, hr8⟩, h8f0.trans (hp7f0.trans hdf0), h8f1.trans (hp7f1.trans hdf1), ?_,
    by rw [h8f3, hp7f3', hp713], h8m.trans (hp7m.trans hdm)⟩
  rw [h8f2, hp7f2, hdf2, hf2]
  simp only [List.nil_append, pushRs, List.map_cons, List.map_nil,
    hdk .x5 (by decide) (by decide), hdk .x6 (by decide) (by decide),
    hdk .x7 (by decide) (by decide), hdk .x8 (by decide) (by decide),
    hdk .x9 (by decide) (by decide), hdk .x3 (by decide) (by decide),
    hdk .x4 (by decide) (by decide), hdk .x26 (by decide) (by decide)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
