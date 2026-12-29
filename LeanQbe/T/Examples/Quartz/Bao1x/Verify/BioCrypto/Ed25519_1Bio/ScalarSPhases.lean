/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarSPhasesA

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
  have hdmQ2 : Q * 2 = 2 ^ 128 * ((Q * 2) / 2 ^ 128) + (Qlo * 2) % 2 ^ 128 := by
    rw [← hQ2mod]
    have := Nat.div_add_mod (Q * 2) (2 ^ 128)
    omega
  have hEqMu : Q * edMu508 + Q * 2 ^ 129 = Q * 2 ^ 256 + edMu508Lo * Q := by
    have h1 : edMu508 + 2 ^ 129 = 2 ^ 256 + edMu508Lo := by
      rw [edMu508_algebraic_eq, Nat.add_right_comm, Nat.sub_add_cancel (by decide)]
    have := congrArg (Q * ·) h1
    grind
  have hcPow (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  have hProdEq : ((Q * edMu508 : Nat) : Int) =
      2 ^ 256 * ((qOut : Int) + 2 ^ 256 * c7.toInt) + ((Mlo + 2 ^ 128 * rem : Nat) : Int) := by
    have hEq2 := hEqMu
    rw [show Q * 2 ^ 129 = 2 ^ 128 * (Q * 2) by
        rw [Nat.pow_succ 2 128]
        ac_rfl, hdmQ2, hMsplit] at hEq2
    have h1 := congrArg (Nat.cast (R := Int)) hremEq
    have h2 := congrArg (Nat.cast (R := Int)) hEq2
    simp only [Int.natCast_add, Int.natCast_mul, hcPow] at h1 h2 ⊢
    have halg (B : Int) (hB2 : B * B = 2 ^ 256) (hB1 : B = 2 ^ 128) :
        ((Q * edMu508 : Nat) : Int) =
        (B * B) * ((qOut : Int) + (B * B) * c7.toInt) + ((Mlo : Int) + B * (rem : Int)) := by
      rw [← hB1] at h1
      rw [← hB1, ← hB2] at h2
      rw [← hB2] at hchInt
      grobner
    simpa only [Int.natCast_mul, Int.natCast_add, hcPow,
      show ((2 ^ 128 : Int) * 2 ^ 128) = 2 ^ 256 by rw [← Int.pow_add]] using
      halg (2 ^ 128) (by rw [← Int.pow_add]) rfl
  have hrem256 : Mlo + 2 ^ 128 * rem < 2 ^ 256 := by
    have : 2 ^ 128 * rem + 2 ^ 128 ≤ 2 ^ 256 := by
      rw [show (2 ^ 256 : Nat) = 2 ^ 128 * 2 ^ 128 by rw [← Nat.pow_add], ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hremLt)
    omega
  have hQmuLt : Q * edMu508 < 2 ^ 256 * 2 ^ 256 :=
    Nat.mul_lt_mul_of_lt_of_lt hQlt (by decide +kernel : edMu508 < 2 ^ 256)
  have hc7Zero : c7.toInt = 0 := by
    have h1 : ((Q * edMu508 : Nat) : Int) < (2 ^ 256 : Int) * (2 ^ 256 : Int) := by
      simpa only [Int.natCast_mul, hcPow] using Int.ofNat_lt.mpr hQmuLt
    have h3 : (qOut : Int) < 2 ^ 256 := by simpa only [hcPow] using Int.ofNat_lt.mpr hqOutLt
    have h4 : ((Mlo + 2 ^ 128 * rem : Nat) : Int) < 2 ^ 256 := by
      simpa only [hcPow] using Int.ofNat_lt.mpr hrem256
    have hB : (0 : Int) ≤ 2 ^ 256 := by decide
    have hmul : (2 ^ 256 : Int) * (qOut : Int) + 2 ^ 256 ≤ (2 ^ 256 : Int) * 2 ^ 256 := by
      have := Int.mul_le_mul_of_nonneg_left (show (qOut : Int) + 1 ≤ 2 ^ 256 by omega) hB
      rw [Int.mul_add, Int.mul_one] at this
      exact this
    have hnn : (0 : Int) ≤ (2 ^ 256 : Int) * (qOut : Int) :=
      Int.mul_nonneg hB (Int.natCast_nonneg _)
    have hpos : (0 : Int) ≤ (2 ^ 256 : Int) * 2 ^ 256 := Int.mul_nonneg hB hB
    rw [Int.mul_add, ← Int.mul_assoc] at hProdEq
    rcases hc7 with rfl | rfl | rfl | rfl
    · rfl
    · rw [show (1#32 : BitVec 32).toInt = 1 from rfl] at hProdEq
      omega
    · rw [show (BitVec.ofInt 32 (-1)).toInt = -1 from rfl] at hProdEq
      omega
    · rw [show (BitVec.ofInt 32 (-2)).toInt = -2 from rfl] at hProdEq
      omega
  rw [hc7Zero, Int.mul_zero, Int.add_zero] at hProdEq
  have hProdNat : Q * edMu508 = 2 ^ 256 * qOut + (Mlo + 2 ^ 128 * rem) :=
    Int.ofNat.inj
      (by simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, hcPow] using hProdEq)
  rw [hProdNat, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem256, Nat.add_zero]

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
  let C4 (x : BitVec 32) : Prop :=
    x = 0#32 ∨ x = 1#32 ∨ x = BitVec.ofInt 32 (-1) ∨ x = BitVec.ofInt 32 (-2)
  have hStep : ∀ (idx : Nat) (s : FastState),
    idx < 4 → s.getR .x2 = 0x00000ef0#32 → C4 (s.getR .x5) →
      let s' := execOpsPure (qHiStepOps idx) s
      let sub := (s.mem (a10 (1000 + idx)) <<< 1) ||| (s.getR .x14 >>> 31)
      opsReady ed25519_4core_scalar_s.imageBytes (qHiStepOps idx) s ∧ C4 (s'.getR .x5) ∧
      ((s'.mem (a10 (1004 + idx))).toNat : Int) + 2 ^ 32 * (s'.getR .x5).toInt =
        ((s.mem (a10 (996 + idx))).toNat : Int) + ((s.mem (a10 (980 + idx))).toNat : Int) -
        (sub.toNat : Int) + (s.getR .x5).toInt ∧
      s'.getR .x14 = s.mem (a10 (1000 + idx)) ∧ s'.getR .x2 = 0x00000ef0#32 ∧
      (∀ a, a ≠ a10 (1004 + idx) → s'.mem a = s.mem a) ∧ FifosEq s' s := by
    intro idx s hidx hspS hc
    have ha (b : Nat) (hb : b + idx < 68) :
        (0x00000ef0#32 + BitVec.ofNat 32 (4 * b + 4 * idx)).extractLsb' 2 10 =
          a10 (956 + b + idx) := by
      simpa only [show 4 * b + 4 * idx = 4 * (b + idx) by omega, Nat.add_assoc] using stack_addr_eq
        (b + idx) hb
    have hok (b : Nat) (hb : b + idx < 68) := stack_addr_ok (b + idx) hb
    have hokA := hok 40 (by omega)
    have hokB := hok 24 (by omega)
    have hokS := hok 44 (by omega)
    have hokD := hok 48 (by omega)
    rw [show 4 * (40 + idx) = 160 + 4 * idx by omega] at hokA
    rw [show 4 * (24 + idx) = 96 + 4 * idx by omega] at hokB
    rw [show 4 * (44 + idx) = 176 + 4 * idx by omega] at hokS
    rw [show 4 * (48 + idx) = 192 + 4 * idx by omega] at hokD
    have hsc := bv32_signed_carry_step (s.mem (a10 (996 + idx))) (s.mem (a10 (980 + idx)))
      ((s.mem (a10 (1000 + idx)) <<< 1) ||| (s.getR .x14 >>> 31)) (s.getR .x5) hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [qHiStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_writeMem, getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, BitVec.zero_add,
        hspS, ha 40 (by omega), ha 24 (by omega), ha 44 (by omega), ha 48 (by omega),
        mem_writeMem_ite, mem_setR]
    · exact ⟨⟨hokA.2.1, hokA.2.2⟩, ⟨hokB.2.1, hokB.2.2⟩, ⟨hokS.2.1, hokS.2.2⟩, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hokD, trivial⟩
    · exact hsc.1
    · exact hsc.2
    · intro a ha
      simp [ha]
  have hStep4 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 → C4 (s.getR .x5) →
      let s' := execOpsPure qHi4Ops s
      opsReady ed25519_4core_scalar_s.imageBytes qHi4Ops s ∧ C4 (s'.getR .x5) ∧
      ((s'.mem (a10 1008)).toNat : Int) + 2 ^ 32 * (s'.getR .x5).toInt =
        ((s.mem (a10 1000)).toNat : Int) + 0 - ((s.getR .x14 >>> 31).toNat : Int) +
          (s.getR .x5).toInt ∧
      s'.getR .x2 = 0x00000ef0#32 ∧ (∀ a, a ≠ a10 1008 → s'.mem a = s.mem a) ∧ FifosEq s' s := by
    intro s hspS hc
    have hsc := bv32_signed_carry_step_0sub (s.mem (a10 1000)) (s.getR .x14 >>> 31) (s.getR .x5) hc
    refine ⟨?_, ?_, ?_, ?_, ?_, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [qHi4Ops, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_writeMem, getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS,
        show (0x00000ef0#32 + 176#32).extractLsb' 2 10 = a10 1000 from rfl,
        show (0x00000ef0#32 + 208#32).extractLsb' 2 10 = a10 1008 from rfl,
        mem_writeMem_ite, mem_setR]
    · decide
    · exact hsc.1
    · exact hsc.2
    · intro a ha
      simp [ha]
  have hTail : ∀ (idx : Nat) (s : FastState),
    idx ∈ [5, 6, 7] → s.getR .x2 = 0x00000ef0#32 → C4 (s.getR .x5) →
      let s' := execOpsPure (qHiTailOps idx) s
      opsReady ed25519_4core_scalar_s.imageBytes (qHiTailOps idx) s ∧ C4 (s'.getR .x5) ∧
      ((s'.mem (a10 (1004 + idx))).toNat : Int) + 2 ^ 32 * (s'.getR .x5).toInt =
        ((s.mem (a10 (996 + idx))).toNat : Int) + 0 - 0 + (s.getR .x5).toInt ∧
      s'.getR .x2 = 0x00000ef0#32 ∧ (∀ a, a ≠ a10 (1004 + idx) → s'.mem a = s.mem a) ∧
        FifosEq s' s := by
    intro idx s hidx hspS hc
    have hi8 : idx < 8 := by
      simp at hidx
      omega
    have ha (b : Nat) (hb : b + idx < 68) :
        (0x00000ef0#32 + BitVec.ofNat 32 (4 * b + 4 * idx)).extractLsb' 2 10 =
          a10 (956 + b + idx) := by
      simpa only [show 4 * b + 4 * idx = 4 * (b + idx) by omega, Nat.add_assoc] using stack_addr_eq
        (b + idx) hb
    have hokA := stack_addr_ok (40 + idx) (by omega)
    have hokD := stack_addr_ok (48 + idx) (by omega)
    rw [show 4 * (40 + idx) = 160 + 4 * idx by omega] at hokA
    rw [show 4 * (48 + idx) = 192 + 4 * idx by omega] at hokD
    have hsc := bv32_signed_carry_step_00 (s.mem (a10 (996 + idx))) (s.getR .x5) hc
    refine ⟨?_, ?_, ?_, ?_, ?_, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [qHiTailOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_writeMem, getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS,
        ha 40 (by omega), ha 48 (by omega), mem_writeMem_ite, mem_setR]
    · exact ⟨⟨hokA.2.1, hokA.2.2⟩, trivial, trivial, trivial, trivial, hokD, trivial⟩
    · exact hsc.1
    · exact hsc.2
    · intro a ha
      simp [ha]
  dsimp only [qHiOps]
  repeat rw [opsReady_append]
  repeat rw [execOpsPure_append]
  obtain ⟨n0, hn0⟩ : ∃ s, s = execOpsPure [.sub .x5 .x0 .x5] fs := ⟨_, rfl⟩
  have hn0c : C4 (n0.getR .x5) ∧ (n0.getR .x5).toInt = -((fs.getR .x5).toNat : Int) := by
    have h5 : n0.getR .x5 = 0#32 - fs.getR .x5 := by
      rw [hn0]
      change (fs.setR .x5 (fs.getR .x0 - fs.getR .x5)).getR .x5 = _
      rw [getR_setR_same _ .x5 _ (by decide), getR_x0]
    rw [h5]
    rcases hbLo with h | h <;> rw [h]
    · exact ⟨.inl rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl rfl)), rfl⟩
  have hn0sp : n0.getR .x2 = 0x00000ef0#32 := hn0 ▸ (getR_setR_ne _ .x5 .x2 _ (by decide)).trans hsp
  have hn014 : n0.getR .x14 = fs.mem (a10 999) :=
    hn0 ▸ (getR_setR_ne _ .x5 .x14 _ (by decide)).trans ha4
  have hn0m : n0.mem = fs.mem := hn0 ▸ mem_setR _ _ _
  have hn0F : FifosEq n0 fs := hn0 ▸ FifosEq.of_setR _ _ _
  rw [← hn0]
  have ⟨hr0, hc0, heq0, h014, h0sp, h0m, h0F⟩ := hStep 0 n0 (by decide) hn0sp hn0c.1
  obtain ⟨s0, hs0⟩ : ∃ s, s = execOpsPure (qHiStepOps 0) n0 := ⟨_, rfl⟩
  rw [← hs0] at hc0 heq0 h014 h0sp h0m h0F ⊢
  have ⟨hr1, hc1, heq1, h114, h1sp, h1m, h1F⟩ := hStep 1 s0 (by decide) h0sp hc0
  obtain ⟨s1, hs1⟩ : ∃ s, s = execOpsPure (qHiStepOps 1) s0 := ⟨_, rfl⟩
  rw [← hs1] at hc1 heq1 h114 h1sp h1m h1F ⊢
  have ⟨hr2, hc2, heq2, h214, h2sp, h2m, h2F⟩ := hStep 2 s1 (by decide) h1sp hc1
  obtain ⟨s2, hs2⟩ : ∃ s, s = execOpsPure (qHiStepOps 2) s1 := ⟨_, rfl⟩
  rw [← hs2] at hc2 heq2 h214 h2sp h2m h2F ⊢
  have ⟨hr3, hc3, heq3, h314, h3sp, h3m, h3F⟩ := hStep 3 s2 (by decide) h2sp hc2
  obtain ⟨s3, hs3⟩ : ∃ s, s = execOpsPure (qHiStepOps 3) s2 := ⟨_, rfl⟩
  rw [← hs3] at hc3 heq3 h314 h3sp h3m h3F ⊢
  have ⟨hr4, hc4, heq4, h4sp, h4m, h4F⟩ := hStep4 s3 h3sp hc3
  obtain ⟨s4, hs4⟩ : ∃ s, s = execOpsPure qHi4Ops s3 := ⟨_, rfl⟩
  rw [← hs4] at hc4 heq4 h4sp h4m h4F ⊢
  have ⟨hr5, hc5, heq5, h5sp, h5m, h5F⟩ := hTail 5 s4 (by simp) h4sp hc4
  obtain ⟨s5, hs5⟩ : ∃ s, s = execOpsPure (qHiTailOps 5) s4 := ⟨_, rfl⟩
  rw [← hs5] at hc5 heq5 h5sp h5m h5F ⊢
  have ⟨hr6, hc6, heq6, h6sp, h6m, h6F⟩ := hTail 6 s5 (by simp) h5sp hc5
  obtain ⟨s6, hs6⟩ : ∃ s, s = execOpsPure (qHiTailOps 6) s5 := ⟨_, rfl⟩
  rw [← hs6] at hc6 heq6 h6sp h6m h6F ⊢
  have ⟨hr7, hc7, heq7, h7sp, h7m, h7F⟩ := hTail 7 s6 (by simp) h6sp hc6
  obtain ⟨s7, hs7⟩ : ∃ s, s = execOpsPure (qHiTailOps 7) s6 := ⟨_, rfl⟩
  rw [← hs7] at hc7 heq7 h7sp h7m h7F ⊢
  have hAllF :=
    h7F.trans
      (h6F.trans (h5F.trans (h4F.trans (h3F.trans (h2F.trans (h1F.trans (h0F.trans hn0F)))))))
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, ?_, h7sp,
    hAllF.1, hAllF.2.1, hAllF.2.2.1, hAllF.2.2.2, fun a ha => ?_⟩
  · have hlt1004 (k : Nat) (hk : k < 1004) :
        s0.mem (a10 k) = fs.mem (a10 k) ∧ s1.mem (a10 k) = fs.mem (a10 k) ∧
        s2.mem (a10 k) = fs.mem (a10 k) ∧ s3.mem (a10 k) = fs.mem (a10 k) ∧
        s4.mem (a10 k) = fs.mem (a10 k) ∧ s5.mem (a10 k) = fs.mem (a10 k) ∧
        s6.mem (a10 k) = fs.mem (a10 k) := by
      have e0 : s0.mem (a10 k) = fs.mem (a10 k) := by
        rw [h0m _ (bv10_ne (by omega) (by decide) (by omega)), hn0m]
      have e1 : s1.mem (a10 k) = fs.mem (a10 k) := by
        rw [h1m _ (bv10_ne (by omega) (by decide) (by omega)), e0]
      have e2 : s2.mem (a10 k) = fs.mem (a10 k) := by
        rw [h2m _ (bv10_ne (by omega) (by decide) (by omega)), e1]
      have e3 : s3.mem (a10 k) = fs.mem (a10 k) := by
        rw [h3m _ (bv10_ne (by omega) (by decide) (by omega)), e2]
      have e4 : s4.mem (a10 k) = fs.mem (a10 k) := by
        rw [h4m _ (bv10_ne (by omega) (by decide) (by omega)), e3]
      have e5 : s5.mem (a10 k) = fs.mem (a10 k) := by
        rw [h5m _ (bv10_ne (by omega) (by decide) (by omega)), e4]
      have e6 : s6.mem (a10 k) = fs.mem (a10 k) := by
        rw [h6m _ (bv10_ne (by omega) (by decide) (by omega)), e5]
      exact ⟨e0, e1, e2, e3, e4, e5, e6⟩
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
    have ho0 : s7.mem (a10 1004) = s0.mem (a10 1004) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide),
        h3m _ (by decide), h2m _ (by decide), h1m _ (by decide)]
    have ho1 : s7.mem (a10 1005) = s1.mem (a10 1005) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide),
        h3m _ (by decide), h2m _ (by decide)]
    have ho2 : s7.mem (a10 1006) = s2.mem (a10 1006) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide),
        h3m _ (by decide)]
    have ho3 : s7.mem (a10 1007) = s3.mem (a10 1007) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide), h4m _ (by decide)]
    have ho4 : s7.mem (a10 1008) = s4.mem (a10 1008) := by
      rw [h7m _ (by decide), h6m _ (by decide), h5m _ (by decide)]
    have ho5 : s7.mem (a10 1009) = s5.mem (a10 1009) := by rw [h7m _ (by decide), h6m _ (by decide)]
    have ho6 : s7.mem (a10 1010) = s6.mem (a10 1010) := by rw [h7m _ (by decide)]
    have hch := limbs8_signed_chain (B := (2 ^ 32 : Int)) heq0 heq1 heq2 heq3 heq4 heq5 heq6 heq7
    let q (i : Nat) := fs.mem (a10 (996 + i))
    let Q := limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7]
    let Qlo := limbs32Val [q 0, q 1, q 2, q 3]
    let Qhi := limbs32Val [q 4, q 5, q 6, q 7]
    have hQsplit : Q = Qlo + 2 ^ 128 * Qhi := by
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using
        limbs32Val_append [q 0, q 1, q 2, q 3] [q 4, q 5, q 6, q 7]
    have hsubHi :
        limbs32Val [(q 4 <<< 1) ||| (q 3 >>> 31), (q 5 <<< 1) ||| (q 4 >>> 31),
          (q 6 <<< 1) ||| (q 5 >>> 31), (q 7 <<< 1) ||| (q 6 >>> 31), q 7 >>> 31] =
        (Q * 2) / 2 ^ 128 := by
      have h5 : (q 7 >>> 31).toNat = (q 7).toNat / 2 ^ 31 := by
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hQlo_div : (Qlo * 2) / 2 ^ 128 = (q 3).toNat / 2 ^ 31 := by
        have hlo3 : limbs32Val [q 0, q 1, q 2] < 2 ^ 96 := by
          simpa using limbs32Val_lt [q 0, q 1, q 2]
        have hsp3 : Qlo = limbs32Val [q 0, q 1, q 2] + 2 ^ 96 * (q 3).toNat := by
          simpa [Qlo, limbs32Val] using limbs32Val_append [q 0, q 1, q 2] [q 3]
        have hdm3 := Nat.div_add_mod (q 3).toNat (2 ^ 31)
        have hlt3 := Nat.mod_lt (q 3).toNat (by decide : 0 < 2 ^ 31)
        have hEq : Qlo * 2 = 2 ^ 128 * ((q 3).toNat / 2 ^ 31) +
            (limbs32Val [q 0, q 1, q 2] * 2 + 2 ^ 97 * ((q 3).toNat % 2 ^ 31)) := by grind
        have hrem3 : limbs32Val [q 0, q 1, q 2] * 2 + 2 ^ 97 *
          ((q 3).toNat % 2 ^ 31) < 2 ^ 128 := by omega
        rw [hEq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem3, Nat.add_zero]
      have hQhi_eq : limbs32Val [(q 4 <<< 1) ||| (q 3 >>> 31), (q 5 <<< 1) ||| (q 4 >>> 31),
          (q 6 <<< 1) ||| (q 5 >>> 31), (q 7 <<< 1) ||| (q 6 >>> 31), q 7 >>> 31] =
          (q 3).toNat / 2 ^ 31 + Qhi * 2 := by
        have d4 := Nat.div_add_mod (q 4).toNat (2 ^ 31)
        have d5 := Nat.div_add_mod (q 5).toNat (2 ^ 31)
        have d6 := Nat.div_add_mod (q 6).toNat (2 ^ 31)
        have d7 := Nat.div_add_mod (q 7).toNat (2 ^ 31)
        dsimp only [Qhi, limbs32Val]
        rw [bv32_shl1_or_shr31 (q 3) (q 4), bv32_shl1_or_shr31 (q 4) (q 5),
          bv32_shl1_or_shr31 (q 5) (q 6), bv32_shl1_or_shr31 (q 6) (q 7), h5]
        omega
      rw [hQhi_eq, ← hQlo_div, hQsplit, Nat.add_mul,
        show 2 ^ 128 * Qhi * 2 = 2 ^ 128 * (Qhi * 2) by ac_rfl,
        Nat.add_comm _ (2 ^ 128 * (Qhi * 2)), Nat.mul_add_div (by decide), Nat.add_comm]
    let Mlo := limbs32Val [fs.mem (a10 972), fs.mem (a10 973), fs.mem (a10 974), fs.mem (a10 975)]
    let Mmid := limbs32Val [fs.mem (a10 976), fs.mem (a10 977), fs.mem (a10 978), fs.mem (a10 979)]
    let Mhi := limbs32Val [fs.mem (a10 980), fs.mem (a10 981), fs.mem (a10 982), fs.mem (a10 983)]
    have hMloLt : Mlo < 2 ^ 128 := by
      simpa using limbs32Val_lt
        [fs.mem (a10 972), fs.mem (a10 973), fs.mem (a10 974), fs.mem (a10 975)]
    have hMsplit : edMu508Lo * Q = Mlo + 2 ^ 128 * Mmid + 2 ^ 256 * Mhi := by
      have h1 :=
        limbs32Val_append [fs.mem (a10 972), fs.mem (a10 973), fs.mem (a10 974), fs.mem (a10 975)]
        [fs.mem (a10 976), fs.mem (a10 977), fs.mem (a10 978), fs.mem (a10 979),
         fs.mem (a10 980), fs.mem (a10 981), fs.mem (a10 982), fs.mem (a10 983)]
      have h2 :=
        limbs32Val_append [fs.mem (a10 976), fs.mem (a10 977), fs.mem (a10 978), fs.mem (a10 979)]
        [fs.mem (a10 980), fs.mem (a10 981), fs.mem (a10 982), fs.mem (a10 983)]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h1 h2
      have hM' : limbs32Val [fs.mem (a10 972), fs.mem (a10 973), fs.mem (a10 974), fs.mem (a10 975),
          fs.mem (a10 976), fs.mem (a10 977), fs.mem (a10 978), fs.mem (a10 979),
          fs.mem (a10 980), fs.mem (a10 981), fs.mem (a10 982),
            fs.mem (a10 983)] = edMu508Lo * Q := hM
      rw [← hM', h1, h2, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add]
    let qOut :=
      limbs32Val [s7.mem (a10 1004), s7.mem (a10 1005), s7.mem (a10 1006), s7.mem (a10 1007),
      s7.mem (a10 1008), s7.mem (a10 1009), s7.mem (a10 1010), s7.mem (a10 1011)]
    have hqOutLt : qOut < 2 ^ 256 := by
      simpa using limbs32Val_lt
        [s7.mem (a10 1004), s7.mem (a10 1005), s7.mem (a10 1006), s7.mem (a10 1007),
        s7.mem (a10 1008), s7.mem (a10 1009), s7.mem (a10 1010), s7.mem (a10 1011)]
    have hchInt : (qOut : Int) + 2 ^ 256 * (s7.getR .x5).toInt =
        (Q : Int) + (Mhi : Int) - (((Q * 2) / 2 ^ 128 : Nat) : Int) -
          ((fs.getR .x5).toNat : Int) := by
      have hcast (ws : List (BitVec 32)) : (limbs32Val ws : Int) =
          ws.foldr (fun w acc => (w.toNat : Int) + (2 ^ 32 : Int) * acc) 0 := by
        induction ws with | nil => rfl | cons w ws ih => simp [limbs32Val, ih]
      have hqOutEq : qOut = limbs32Val [s0.mem (a10 1004), s1.mem (a10 1005), s2.mem (a10 1006),
          s3.mem (a10 1007), s4.mem (a10 1008), s5.mem (a10 1009), s6.mem (a10 1010),
            s7.mem (a10 1011)] := by
        simp only [qOut, ho0, ho1, ho2, ho3, ho4, ho5, ho6]
      rw [hqOutEq, ← hsubHi, hcast, hcast, hcast, hcast]
      dsimp only [List.foldr]
      rw [show ((2 ^ 32 : Int) ^ 8) = (2 ^ 256 : Int) by rw [← Int.pow_mul]] at hch
      simpa only [Int.mul_zero, Int.add_zero, Int.add_neg_eq_sub] using hch
    exact qHi_barrett_finish Q Qlo Qhi Mlo Mmid Mhi rem qOut (fs.getR .x5).toNat (s7.getR .x5)
      (by simpa using limbs32Val_lt [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7])
      hQsplit hMloLt hremLt hqOutLt hc7 hMsplit hremEq hchInt
  · have hne (k : Nat) (hk : k < 8) : a ≠ a10 (1004 + k) := fun he => by
      subst he
      simp only [a10, BitVec.toNat_ofNat] at ha
      omega
    rw [h7m a (hne 7 (by decide)), h6m a (hne 6 (by decide)), h5m a (hne 5 (by decide)),
      h4m a (hne 4 (by decide)), h3m a (hne 3 (by decide)), h2m a (hne 2 (by decide)),
      h1m a (hne 1 (by decide)), h0m a (hne 0 (by decide)), hn0m]

private theorem p4QL_top3 (ai : SReg) (s : FastState) :
    let s' := execOpsPure [.mul .x13 ai .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] s
    opsReady ed25519_4core_scalar_s.imageBytes [.mul .x13 ai .x27, .add .x26 .x26 .x13,
      .add .x26 .x26 .x1] s ∧
    (s'.getR .x26).toNat =
      ((s.getR .x26).toNat + (s.getR ai).toNat * (s.getR .x27).toNat + (s.getR .x1).toNat) % 2 ^ 32
        ∧
    RegsFrame [.x13, .x26] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s := by
  refine ⟨opsReady_of_alu _ _ _ rfl, ?_, execOpsPure_getR_frame _ s _ rfl,
    execOpsPure_mem_of_noMem _ s rfl, execOpsPure_fifos_of_noFifo _ s rfl⟩
  dsimp only [execOpsPure, execOpPure]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.add_mod, Nat.mod_mod]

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

private theorem p4QL_tail_head (s : FastState) (srcIdx dstIdx : Nat) (dst : SReg)
    (hsrc : srcIdx < 68) (hdst : dstIdx < 68)
    (hd0 : dst ≠ .x0) (hd1 : dst ≠ .x1) (hd13 : dst ≠ .x13)
    (hd14 : dst ≠ .x14) (hd15 : dst ≠ .x15) (hd27 : dst ≠ .x27) (hd2 : dst ≠ .x2)
    (hsp : s.getR .x2 = 0x00000ef0#32) :
    let ops := [.lw .x27 .x2 (BitVec.ofNat 32 (4 * srcIdx))] ++ wmac0ROps .x8 dst .x1 ++
      [.sw dst .x2 (BitVec.ofNat 32 (4 * dstIdx))]
    let s' := execOpsPure ops s
    opsReady ed25519_4core_scalar_s.imageBytes ops s ∧
    (s'.mem (a10 (956 + dstIdx))).toNat + 2 ^ 32 * (s'.getR .x1).toNat =
      (s.getR dst).toNat + (s.getR .x8).toNat * (s.mem (a10 (956 + srcIdx))).toNat ∧
    s'.getR .x27 = s.mem (a10 (956 + srcIdx)) ∧
    RegsFrame [dst, .x1, .x13, .x14, .x15, .x27] s' s ∧
    (∀ a, a ≠ a10 (956 + dstIdx) → s'.mem a = s.mem a) ∧ FifosEq s' s := by
  have hokS := stack_addr_ok srcIdx hsrc
  have hokD := stack_addr_ok dstIdx hdst
  have haS := stack_addr_eq srcIdx hsrc
  have haD := stack_addr_eq dstIdx hdst
  dsimp only
  rw [opsReady_append, opsReady_append, execOpsPure_append, execOpsPure_append]
  let u0 := execOpsPure [.lw .x27 .x2 (BitVec.ofNat 32 (4 * srcIdx))] s
  let u1 := execOpsPure (wmac0ROps .x8 dst .x1) u0
  let u2 := execOpsPure [.sw dst .x2 (BitVec.ofNat 32 (4 * dstIdx))] u1
  have hu0_27 : u0.getR .x27 = s.mem (a10 (956 + srcIdx)) := by
    change (s.setR .x27 _).getR .x27 = _
    rw [getR_setR_same _ .x27 _ (by decide), hsp, haS]
  have hu0_k (r : SReg) (hr : r ≠ .x27) : u0.getR r = s.getR r := getR_setR_ne _ .x27 r _ hr.symm
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ :=
    execOpsPure_wmac0R ed25519_4core_scalar_s.imageBytes .x8 dst .x1 u0
      hd0 (by decide) hd1 hd13 hd14 hd15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1_x2 : u1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 hd2.symm (by decide) (by decide) (by decide) (by decide)).trans
      ((hu0_k .x2 (by decide)).trans hsp)
  have hu2_r (r : SReg) : u2.getR r = u1.getR r := getR_writeMem _ _ _ r
  have hu2_ms : u2.mem (a10 (956 + dstIdx)) = u1.getR dst := by
    change (u1.writeMem _ _).mem _ = _
    rw [hu1_x2, haD, mem_writeMem_same]
  have hu2R : opsReady ed25519_4core_scalar_s.imageBytes
    [.sw dst .x2 (BitVec.ofNat 32 (4 * dstIdx))] u1 := by
    simp only [opsReady, fastOpReady, hu1_x2]
    exact ⟨hokD, trivial⟩
  refine ⟨⟨⟨by
      simp only [opsReady, fastOpReady, hsp]
      exact ⟨⟨hokS.2.1, hokS.2.2⟩, trivial⟩, hr1⟩, hu2R⟩, ?_,
    (hu2_r .x27).trans
      ((hk1 .x27 hd27.symm (by decide) (by decide) (by decide) (by decide)).trans hu0_27),
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hu2_r r).trans
        ((hk1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1).trans (hu0_k r hr.2.2.2.2.2)),
    fun a ha => by
      change (u1.writeMem ((u1.getR .x2 +
        BitVec.ofNat 32 (4 * dstIdx)).extractLsb' 2 10) (u1.getR dst)).mem a = _
      rw [hu1_x2, haD, mem_writeMem_ne _ _ _ _ ha, hm1]
      dsimp only [u0, execOpsPure, execOpPure]
      exact congrFun (mem_setR _ _ _) a,
    FifosEq.trans (FifosEq.of_writeMem _ _ _)
      (FifosEq.trans ⟨hf10, hf11, hf12, hf13⟩ (FifosEq.of_setR _ _ _))⟩
  change (u2.mem (a10 (956 + dstIdx))).toNat + 2 ^ 32 * (u2.getR .x1).toNat = _
  rw [hu2_ms, hu2_r .x1]
  rwa [hu0_k dst hd27, hu0_k .x8 (by decide), hu0_27] at heq1

private theorem p4QL_tail4 (s : FastState) (hspS : s.getR .x2 = 0x00000ef0#32) :
    let s' := execOpsPure p4QLTail4Ops s
    let y := s.mem (a10 1008)
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail4Ops s ∧
    ((s'.mem (a10 976)).toNat + 2 ^ 32 * limbs32Val [s'.getR .x6, s'.getR .x7, s'.getR .x26]) % 2 ^
      128 =
      (limbs32Val [s.getR .x5, s.getR .x6, s.getR .x7, s.getR .x26] +
       limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3, s.getR .x4] * y.toNat) % 2 ^ 128 ∧
    RegsFrame [.x1, .x5, .x6, .x7, .x13, .x14, .x15, .x26, .x27] s' s ∧
    (∀ a, a ≠ a10 976 → s'.mem a = s.mem a) ∧ FifosEq s' s := by
  dsimp only [p4QLTail4Ops]
  rw [opsReady_append, opsReady_append, opsReady_append, execOpsPure_append, execOpsPure_append,
    execOpsPure_append]
  let u2 := execOpsPure (([.lw .x27 .x2 208#32] ++ wmac0ROps .x8 .x5 .x1) ++ [.sw .x5 .x2 80#32]) s
  let u3 := execOpsPure (wmacROps .x9 .x6 .x1 .x1) u2
  let u4 := execOpsPure (wmacROps .x3 .x7 .x1 .x1) u3
  let u5 := execOpsPure [.mul .x13 .x4 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] u4
  have ⟨hr02, heq1, h227, hk2, hm2o, hf2⟩ :=
    p4QL_tail_head s 52 20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hspS
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x9 .x6 .x1 .x1 u2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x3 .x7 .x1 .x1 u3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr5, heq5, hk5, hm5, hf5⟩ := p4QL_top3 .x4 u4
  refine ⟨⟨⟨⟨hr02, hr3⟩, hr4⟩, hr5⟩, ?_,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hk5 r (by simp [hr.2.2.2.2.1, hr.2.2.2.2.2.2.2.1])).trans
        ((hk4 r hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1).trans
        ((hk3 r hr.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1).trans
        (hk2 r (by simp [hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.2])))),
    fun a ha => by
      change u5.mem a = s.mem a
      rw [hm5, hm4, hm3]
      exact hm2o a ha,
    hf5.trans (FifosEq.trans ⟨hf40, hf41, hf42, hf43⟩ (FifosEq.trans ⟨hf30, hf31, hf32, hf33⟩ hf2))⟩
  have h5x6 : u5.getR .x6 = u3.getR .x6 :=
    (hk5 .x6 (by decide)).trans
      (hk4 .x6 (by decide) (by decide) (by decide) (by decide) (by decide))
  have h5x7 : u5.getR .x7 = u4.getR .x7 := hk5 .x7 (by decide)
  dsimp only [u2, u3, u4, u5] at *
  rw [hk2 .x6 (by decide), hk2 .x9 (by decide), h227] at heq3
  rw [(hk3 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (hk2 .x7 (by decide)),
    (hk3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hk2 .x3 (by decide)),
    (hk3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h227] at heq4
  rw [(hk4 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hk3 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hk2 .x26 (by decide))),
    (hk4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hk3 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hk2 .x4 (by decide))),
    (hk4 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hk3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h227)] at heq5
  change ((u5.mem (a10 976)).toNat + 2 ^ 32 * limbs32Val [u5.getR .x6, u5.getR .x7, u5.getR .x26])
    % 2 ^ 128 = _
  rw [hm5, hm4, hm3, h5x6, h5x7]
  dsimp only [limbs32Val]
  have hdm5 :=
    Nat.div_add_mod
      ((s.getR .x26).toNat + (s.getR .x4).toNat * (s.mem (a10 1008)).toNat + (u4.getR .x1).toNat)
        (2 ^ 32)
  rw [← heq5] at hdm5
  have hRHS : (s.getR .x5).toNat + 2 ^ 32 *
    ((s.getR .x6).toNat + 2 ^ 32 *
      ((s.getR .x7).toNat + 2 ^ 32 * ((s.getR .x26).toNat + 2 ^ 32 * 0))) +
      ((s.getR .x8).toNat + 2 ^ 32 *
        ((s.getR .x9).toNat + 2 ^ 32 *
          ((s.getR .x3).toNat + 2 ^ 32 * ((s.getR .x4).toNat + 2 ^ 32 * 0)))) *
      (s.mem (a10 1008)).toNat =
      ((u2.mem (a10 976)).toNat + 2 ^ 32 *
        ((u3.getR .x6).toNat + 2 ^ 32 *
          ((u4.getR .x7).toNat + 2 ^ 32 * ((u5.getR .x26).toNat + 2 ^ 32 * 0)))) +
      ((s.getR .x26).toNat + (s.getR .x4).toNat * (s.mem (a10 1008)).toNat + (u4.getR .x1).toNat) /
        2 ^ 32 * 2 ^ 128 := by grind
  rw [hRHS, Nat.add_mul_mod_self_right]

private theorem p4QL_tail5 (s : FastState) (hspS : s.getR .x2 = 0x00000ef0#32) :
    let s' := execOpsPure p4QLTail5Ops s
    let y := s.mem (a10 1009)
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail5Ops s ∧
    ((s'.mem (a10 977)).toNat + 2 ^ 32 * limbs32Val [s'.getR .x7, s'.getR .x26]) % 2 ^ 96 =
      (limbs32Val [s.getR .x6, s.getR .x7, s.getR .x26] +
       limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3] * y.toNat) % 2 ^ 96 ∧
    RegsFrame [.x1, .x6, .x7, .x13, .x14, .x15, .x26, .x27] s' s ∧
    (∀ a, a ≠ a10 977 → s'.mem a = s.mem a) ∧ FifosEq s' s := by
  dsimp only [p4QLTail5Ops]
  rw [opsReady_append, opsReady_append, execOpsPure_append, execOpsPure_append]
  let u2 := execOpsPure (([.lw .x27 .x2 212#32] ++ wmac0ROps .x8 .x6 .x1) ++ [.sw .x6 .x2 84#32]) s
  let u3 := execOpsPure (wmacROps .x9 .x7 .x1 .x1) u2
  let u4 := execOpsPure [.mul .x13 .x3 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] u3
  have ⟨hr02, heq1, h227, hk2, hm2o, hf2⟩ :=
    p4QL_tail_head s 53 21 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hspS
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x9 .x7 .x1 .x1 u2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf4⟩ := p4QL_top3 .x3 u3
  refine ⟨⟨⟨hr02, hr3⟩, hr4⟩, ?_,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hk4 r (by simp [hr.2.2.2.1, hr.2.2.2.2.2.2.1])).trans
        ((hk3 r hr.2.2.1 hr.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1).trans
        (hk2 r (by simp [hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2]))),
    fun a ha => by
      change u4.mem a = s.mem a
      rw [hm4, hm3]
      exact hm2o a ha,
    hf4.trans (FifosEq.trans ⟨hf30, hf31, hf32, hf33⟩ hf2)⟩
  have h4x7 : u4.getR .x7 = u3.getR .x7 := hk4 .x7 (by decide)
  rw [hk2 .x7 (by decide), hk2 .x9 (by decide), h227] at heq3
  rw [(hk3 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (hk2 .x26 (by decide)),
    (hk3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hk2 .x3 (by decide)),
    (hk3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h227] at heq4
  change ((u4.mem (a10 977)).toNat + 2 ^ 32 * limbs32Val [u4.getR .x7, u4.getR .x26]) % 2 ^ 96 = _
  rw [hm4, hm3, h4x7]
  dsimp only [limbs32Val]
  have hdm4 :=
    Nat.div_add_mod
      ((s.getR .x26).toNat + (s.getR .x3).toNat * (s.mem (a10 1009)).toNat + (u3.getR .x1).toNat)
        (2 ^ 32)
  rw [← heq4] at hdm4
  have hRHS : (s.getR .x6).toNat + 2 ^ 32 *
    ((s.getR .x7).toNat + 2 ^ 32 * ((s.getR .x26).toNat + 2 ^ 32 * 0)) +
      ((s.getR .x8).toNat + 2 ^ 32 *
        ((s.getR .x9).toNat + 2 ^ 32 * ((s.getR .x3).toNat + 2 ^ 32 * 0))) *
      (s.mem (a10 1009)).toNat =
      ((u2.mem (a10 977)).toNat + 2 ^ 32 *
        ((u3.getR .x7).toNat + 2 ^ 32 * ((u4.getR .x26).toNat + 2 ^ 32 * 0))) +
      ((s.getR .x26).toNat + (s.getR .x3).toNat * (s.mem (a10 1009)).toNat + (u3.getR .x1).toNat) /
        2 ^ 32 * 2 ^ 96 := by grind
  rw [hRHS, Nat.add_mul_mod_self_right]

private theorem p4QL_tail6 (s : FastState) (hspS : s.getR .x2 = 0x00000ef0#32) :
    let s' := execOpsPure p4QLTail6Ops s
    let y := s.mem (a10 1010)
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail6Ops s ∧
    ((s'.mem (a10 978)).toNat + 2 ^ 32 * (s'.getR .x26).toNat) % 2 ^ 64 =
      (limbs32Val [s.getR .x7, s.getR .x26] + limbs32Val [s.getR .x8, s.getR .x9] * y.toNat) % 2 ^
        64 ∧
    RegsFrame [.x1, .x7, .x13, .x14, .x15, .x26, .x27] s' s ∧
    (∀ a, a ≠ a10 978 → s'.mem a = s.mem a) ∧ FifosEq s' s := by
  dsimp only [p4QLTail6Ops]
  rw [opsReady_append, execOpsPure_append]
  let u2 := execOpsPure (([.lw .x27 .x2 216#32] ++ wmac0ROps .x8 .x7 .x1) ++ [.sw .x7 .x2 88#32]) s
  let u3 := execOpsPure [.mul .x13 .x9 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1] u2
  have ⟨hr02, heq1, h227, hk2, hm2o, hf2⟩ :=
    p4QL_tail_head s 54 22 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hspS
  have ⟨hr3, heq3, hk3, hm3, hf3⟩ := p4QL_top3 .x9 u2
  refine ⟨⟨hr02, hr3⟩, ?_,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hk3 r (by simp [hr.2.2.1, hr.2.2.2.2.2.1])).trans
        (hk2 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2])),
    fun a ha => by
      change u3.mem a = s.mem a
      rw [hm3]
      exact hm2o a ha,
    hf3.trans hf2⟩
  rw [hk2 .x26 (by decide), hk2 .x9 (by decide), h227] at heq3
  change ((u3.mem (a10 978)).toNat + 2 ^ 32 * (u3.getR .x26).toNat) % 2 ^ 64 = _
  rw [hm3]
  dsimp only [limbs32Val]
  have hdm3 :=
    Nat.div_add_mod
      ((s.getR .x26).toNat + (s.getR .x9).toNat * (s.mem (a10 1010)).toNat + (u2.getR .x1).toNat)
        (2 ^ 32)
  rw [← heq3] at hdm3
  have hRHS : (s.getR .x7).toNat + 2 ^ 32 * ((s.getR .x26).toNat + 2 ^ 32 * 0) +
      ((s.getR .x8).toNat + 2 ^ 32 * ((s.getR .x9).toNat + 2 ^ 32 * 0)) * (s.mem (a10 1010)).toNat =
      ((u2.mem (a10 978)).toNat + 2 ^ 32 * (u3.getR .x26).toNat) +
      ((s.getR .x26).toNat + (s.getR .x9).toNat * (s.mem (a10 1010)).toNat + (u2.getR .x1).toNat) /
        2 ^ 32 * 2 ^ 64 := by grind
  rw [hRHS, Nat.add_mul_mod_self_right]

private theorem p4QL_tail7 (s : FastState) (hspS : s.getR .x2 = 0x00000ef0#32) :
    let s' := execOpsPure p4QLTail7Ops s
    opsReady ed25519_4core_scalar_s.imageBytes p4QLTail7Ops s ∧
    (s'.getR .x26).toNat =
      ((s.getR .x26).toNat + (s.getR .x8).toNat * (s.mem (a10 1011)).toNat +
        (s.mem (a10 1004)).toNat * 2 ^ 28) % 2 ^ 32 ∧
    RegsFrame [.x13, .x14, .x26, .x27] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s := by
  refine ⟨by dsimp only [p4QLTail7Ops, opsReady, execOpPure, fastOpReady]
             simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS]
             decide,
    ?_, execOpsPure_getR_frame _ s _ rfl, execOpsPure_mem_of_noMem _ s rfl,
    execOpsPure_fifos_of_noFifo _ s rfl⟩
  dsimp only [p4QLTail7Ops, execOpsPure, execOpPure]
  simp only [getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, hspS,
    show (0x00000ef0#32 + 220#32).extractLsb' 2 10 = a10 1011 from rfl,
    show (0x00000ef0#32 + 192#32).extractLsb' 2 10 = a10 1004 from rfl,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.add_mod,
      Nat.mod_mod]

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
  have hSet (s : FastState) (hspS : s.getR .x2 = 0x00000ef0#32) :
      let s' := execOpsPure p4QLSetOps s
      opsReady ed25519_4core_scalar_s.imageBytes p4QLSetOps s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧ s'.getR .x12 = 0x00000ea4#32 ∧
      s'.getR .x8 = s.mem (a10 937) ∧ s'.getR .x9 = s.mem (a10 938) ∧
      s'.getR .x3 = s.mem (a10 939) ∧ s'.getR .x4 = s.mem (a10 940) ∧
      s'.getR .x5 = 0#32 ∧ s'.getR .x6 = 0#32 ∧ s'.getR .x7 = 0#32 ∧ s'.getR .x26 = 0#32 ∧
      s'.mem = s.mem ∧ FifosEq s' s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, execOpsPure_mem_of_noMem _ s rfl,
      execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [p4QLSetOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, getR_x0, hspS]
    · decide
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hP4Split : p4QLOps =
      (((((((p4QLSetOps ++ qlStepOps 0 .x5 .x6 .x7 .x26) ++
        qlStepOps 1 .x6 .x7 .x26 .x5) ++ qlStepOps 2 .x7 .x26 .x5 .x6) ++
        qlStepOps 3 .x26 .x5 .x6 .x7) ++ p4QLTail4Ops) ++ p4QLTail5Ops) ++ p4QLTail6Ops) ++
          p4QLTail7Ops := by simp only [p4QLOps, p4QL_tail_split, List.append_assoc]
  rw [hP4Split, opsReady_append, opsReady_append, opsReady_append, opsReady_append,
    opsReady_append, opsReady_append, opsReady_append, opsReady_append]
  simp only [execOpsPure_append]
  have ⟨hrS, h0sp, h012, h0x8, h0x9, h0x3, h0x4, h0x5, h0x6, h0x7, h0x26, h0m, h0F⟩ := hSet fs hsp
  obtain ⟨a0, ha0⟩ : ∃ s, s = execOpsPure p4QLSetOps fs := ⟨_, rfl⟩
  rw [← ha0] at h0sp h012 h0x8 h0x9 h0x3 h0x4 h0x5 h0x6 h0x7 h0x26 h0m h0F ⊢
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
  have ⟨hrt4, heqt4, ht4K, ht4m, ht4F⟩ := p4QL_tail4 a4 ha4sp
  obtain ⟨t4, ht4⟩ : ∃ s, s = execOpsPure p4QLTail4Ops a4 := ⟨_, rfl⟩
  rw [← ht4] at heqt4 ht4K ht4m ht4F ⊢
  have ht4sp : t4.getR .x2 = 0x00000ef0#32 := (ht4K .x2 (by decide)).trans ha4sp
  have ⟨hrt5, heqt5, ht5K, ht5m, ht5F⟩ := p4QL_tail5 t4 ht4sp
  obtain ⟨t5, ht5⟩ : ∃ s, s = execOpsPure p4QLTail5Ops t4 := ⟨_, rfl⟩
  rw [← ht5] at heqt5 ht5K ht5m ht5F ⊢
  have ht5sp : t5.getR .x2 = 0x00000ef0#32 := (ht5K .x2 (by decide)).trans ht4sp
  have ⟨hrt6, heqt6, ht6K, ht6m, ht6F⟩ := p4QL_tail6 t5 ht5sp
  obtain ⟨t6, ht6⟩ : ∃ s, s = execOpsPure p4QLTail6Ops t5 := ⟨_, rfl⟩
  rw [← ht6] at heqt6 ht6K ht6m ht6F ⊢
  have ht6sp : t6.getR .x2 = 0x00000ef0#32 := (ht6K .x2 (by decide)).trans ht5sp
  have ⟨hrt7, heqt7, ht7K, ht7m, ht7F⟩ := p4QL_tail7 t6 ht6sp
  obtain ⟨t7, ht7⟩ : ∃ s, s = execOpsPure p4QLTail7Ops t6 := ⟨_, rfl⟩
  rw [← ht7] at heqt7 ht7K ht7m ht7F ⊢
  have hAllF : FifosEq t7 fs :=
    ht7F.trans (ht6F.trans (ht5F.trans (ht4F.trans
      (FifosEq.trans ⟨h4f0, h4f1, h4f2, h4f3⟩ (FifosEq.trans ⟨h3f0, h3f1, h3f2, h3f3⟩
        (FifosEq.trans ⟨h2f0, h2f1, h2f2, h2f3⟩ (FifosEq.trans ⟨h1f0, h1f1, h1f2, h1f3⟩ h0F)))))))
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrS, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hrt4⟩, hrt5⟩, hrt6⟩, hrt7⟩, ?_,
    (ht7K .x2 (by decide)).trans ht6sp,
    (ht7K .x12 (by decide)).trans ((ht6K .x12 (by decide)).trans ((ht5K .x12 (by decide)).trans
      ((ht4K .x12 (by decide)).trans (h412.trans (h312.trans (h212.trans (h112.trans h012))))))),
    hAllF.1, hAllF.2.1, hAllF.2.2.1, hAllF.2.2.2, fun a ha => ?_⟩
  · let L (i : Nat) := scalarSConstLWords.getD i 0#32
    let Llo := limbs32Val [L 0, L 1, L 2, L 3]
    let q (i : Nat) := fs.mem (a10 (1004 + i))
    have hqPres (k : Nat) (hk : k < 8) :
        a0.mem (a10 (1004 + k)) = q k ∧ a1.mem (a10 (1004 + k)) = q k ∧
        a2.mem (a10 (1004 + k)) = q k ∧ a3.mem (a10 (1004 + k)) = q k ∧
        a4.mem (a10 (1004 + k)) = q k ∧ t4.mem (a10 (1004 + k)) = q k ∧
        t5.mem (a10 (1004 + k)) = q k ∧ t6.mem (a10 (1004 + k)) = q k := by
      have hne (m : Nat) (h1 : 972 ≤ m) (h2 : m < 979) : a10 (1004 + k) ≠ a10 m :=
        bv10_ne (by omega) (by omega) (by omega)
      have e0 : a0.mem (a10 (1004 + k)) = q k := congrFun h0m _
      have e1 : a1.mem (a10 (1004 + k)) = q k := (h1m _ (hne 972 (by decide) (by decide))).trans e0
      have e2 : a2.mem (a10 (1004 + k)) = q k := (h2m _ (hne 973 (by decide) (by decide))).trans e1
      have e3 : a3.mem (a10 (1004 + k)) = q k := (h3m _ (hne 974 (by decide) (by decide))).trans e2
      have e4 : a4.mem (a10 (1004 + k)) = q k := (h4m _ (hne 975 (by decide) (by decide))).trans e3
      have e5 : t4.mem (a10 (1004 + k)) = q k := (ht4m _ (hne 976 (by decide) (by decide))).trans e4
      have e6 : t5.mem (a10 (1004 + k)) = q k := (ht5m _ (hne 977 (by decide) (by decide))).trans e5
      have e7 : t6.mem (a10 (1004 + k)) = q k := (ht6m _ (hne 978 (by decide) (by decide))).trans e6
      exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    have hR : a0.getR .x8 = L 0 ∧ a0.getR .x9 = L 1 ∧ a0.getR .x3 = L 2 ∧ a0.getR .x4 = L 3 :=
      ⟨h0x8.trans (hL 0 (by decide)), h0x9.trans (hL 1 (by decide)),
       h0x3.trans (hL 2 (by decide)), h0x4.trans (hL 3 (by decide))⟩
    rw [h0x5, h0x6, h0x7, h0x26, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, (hqPres 0 (by decide)).1] at heq1
    rw [h1x8, h1x9, h1x3, h1x4, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      (hqPres 1 (by decide)).2.1] at heq2
    rw [h2x8, h1x8, h2x9, h1x9, h2x3, h1x3, h2x4, h1x4, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      (hqPres 2 (by decide)).2.2.1] at heq3
    rw [h3x8, h2x8, h1x8, h3x9, h2x9, h1x9, h3x3, h2x3, h1x3, h3x4, h2x4, h1x4, hR.1, hR.2.1,
      hR.2.2.1, hR.2.2.2, (hqPres 3 (by decide)).2.2.2.1] at heq4
    have hLow4 := limbs4_p1_chain (B := 2 ^ 32) heq1 heq2 heq3 heq4
    rw [show limbs32Val [0#32, 0#32, 0#32, 0#32] = 0 by decide, Nat.zero_add] at hLow4
    rw [h4x8, h3x8, h2x8, h1x8, h4x9, h3x9, h2x9, h1x9, h4x3, h3x3, h2x3, h1x3, h4x4, h3x4, h2x4,
      h1x4,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, (hqPres 4 (by decide)).2.2.2.2.1] at heqt4
    rw [ht4K .x8 (by decide), h4x8, h3x8, h2x8, h1x8, ht4K .x9 (by decide), h4x9, h3x9, h2x9, h1x9,
      ht4K .x3 (by decide), h4x3, h3x3, h2x3, h1x3, hR.1, hR.2.1, hR.2.2.1,
        (hqPres 5 (by decide)).2.2.2.2.2.1] at heqt5
    rw [ht5K .x8 (by decide), ht4K .x8 (by decide), h4x8, h3x8, h2x8, h1x8,
      ht5K .x9 (by decide), ht4K .x9 (by decide), h4x9, h3x9, h2x9, h1x9,
      hR.1, hR.2.1, (hqPres 6 (by decide)).2.2.2.2.2.2.1] at heqt6
    rw [ht6K .x8 (by decide), ht5K .x8 (by decide), ht4K .x8 (by decide), h4x8, h3x8, h2x8, h1x8,
      hR.1,
      (hqPres 7 (by decide)).2.2.2.2.2.2.2, (hqPres 0 (by decide)).2.2.2.2.2.2.2] at heqt7
    have hp0 : t7.mem (a10 972) = a1.mem (a10 972) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide), h4m _ (by decide),
        h3m _ (by decide), h2m _ (by decide)]
    have hp1 : t7.mem (a10 973) = a2.mem (a10 973) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide), h4m _ (by decide),
        h3m _ (by decide)]
    have hp2 : t7.mem (a10 974) = a3.mem (a10 974) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide), h4m _ (by decide)]
    have hp3 : t7.mem (a10 975) = a4.mem (a10 975) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide), ht4m _ (by decide)]
    have hp4 : t7.mem (a10 976) = t4.mem (a10 976) := by
      rw [ht7m, ht6m _ (by decide), ht5m _ (by decide)]
    have hp5 : t7.mem (a10 977) = t5.mem (a10 977) := by rw [ht7m, ht6m _ (by decide)]
    have hp6 : t7.mem (a10 978) = t6.mem (a10 978) := congrFun ht7m _
    have hModMul (a b c m : Nat) (h : a % m = b) : (a * c) % m = (b * c) % m := by
      rw [Nat.mul_mod, Nat.mul_mod b c, ← h, Nat.mod_mod]
    have hModStep (k e x y accPre accCur Lsub qCur qHi : Nat)
        (hPrev : y % 2 ^ k = (accCur + Llo * qHi + (q 0).toNat * 2 ^ e) % 2 ^ k)
        (hCur : (x + 2 ^ 32 * accCur) % 2 ^ (32 + k) = (accPre + Lsub * qCur) % 2 ^ (32 + k))
        (hLm : Llo % 2 ^ (32 + k) = Lsub) :
        (x + 2 ^ 32 * y) % 2 ^ (32 + k) =
          (accPre + Llo * (qCur + 2 ^ 32 * qHi) + (q 0).toNat * 2 ^ (32 + e)) % 2 ^ (32 + k) := by
      have hlift : (x + 2 ^ 32 * y) % 2 ^ (32 + k) =
          (x + 2 ^ 32 * (accCur + Llo * qHi + (q 0).toNat * 2 ^ e)) % 2 ^ (32 + k) := by
        rw [Nat.add_mod, Nat.add_mod x, Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
          hPrev]
      have h2 : x + 2 ^ 32 * (accCur + Llo * qHi + (q 0).toNat * 2 ^ e) =
          (x + 2 ^ 32 * accCur) + (2 ^ 32 * (Llo * qHi) + (q 0).toNat * 2 ^ (32 + e)) := by
        rw [Nat.pow_add 2 32 e]
        grind
      have h3 : accPre + Llo * (qCur + 2 ^ 32 * qHi) + (q 0).toNat * 2 ^ (32 + e) =
          (accPre + Llo * qCur) + (2 ^ 32 * (Llo * qHi) + (q 0).toNat * 2 ^ (32 + e)) := by grind
      rw [hlift, h2, Nat.add_mod, hCur, ← Nat.add_mod, h3,
        Nat.add_mod (accPre + Lsub * qCur), Nat.add_mod (accPre + Llo * qCur),
        Nat.add_mod accPre (Lsub * qCur), Nat.add_mod accPre (Llo * qCur),
        hModMul Llo Lsub qCur (2 ^ (32 + k)) hLm]
    have hLmodPref (pre suf : List (BitVec 32)) (hcat : pre ++ suf = [L 0, L 1, L 2, L 3]) :
        Llo % 2 ^ (32 * pre.length) = limbs32Val pre := by
      have hsp := limbs32Val_append pre suf
      rw [hcat] at hsp
      change limbs32Val [L 0, L 1, L 2, L 3] % 2 ^ (32 * pre.length) = _
      rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (limbs32Val_lt pre)]
    have hMod7 : (t7.getR .x26).toNat % 2 ^ 32 =
        ((t6.getR .x26).toNat + Llo * (q 7).toNat + (q 0).toNat * 2 ^ 28) % 2 ^ 32 := by
      rw [Nat.mod_eq_of_lt (t7.getR .x26).isLt, heqt7]
      have hL32 : Llo % 2 ^ 32 = (L 0).toNat := by
        simpa [limbs32Val] using hLmodPref [L 0] [L 1, L 2, L 3] rfl
      rw [Nat.add_mod _ ((q 0).toNat * 2 ^ 28), Nat.add_mod (t6.getR .x26).toNat,
        Nat.add_mod _ ((q 0).toNat * 2 ^ 28), Nat.add_mod (t6.getR .x26).toNat,
        hModMul Llo (L 0).toNat (q 7).toNat (2 ^ 32) hL32]
    have hMod6 := hModStep 32 28 (t6.mem (a10 978)).toNat (t7.getR .x26).toNat
      (limbs32Val [t5.getR .x7, t5.getR .x26]) (t6.getR .x26).toNat (limbs32Val [L 0, L 1])
      (q 6).toNat (q 7).toNat hMod7 heqt6 (hLmodPref [L 0, L 1] [L 2, L 3] rfl)
    have hMod5 := hModStep 64 60 (t5.mem (a10 977)).toNat _
      (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26]) (limbs32Val [t5.getR .x7, t5.getR .x26])
      (limbs32Val [L 0, L 1, L 2]) (q 5).toNat _ hMod6 heqt5 (hLmodPref [L 0, L 1, L 2] [L 3] rfl)
    have hMod4 := hModStep 96 92 (t4.mem (a10 976)).toNat _
      (limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7, a4.getR .x26])
      (limbs32Val [t4.getR .x6, t4.getR .x7, t4.getR .x26]) Llo
      (q 4).toNat _ hMod5 heqt4 (hLmodPref [L 0, L 1, L 2, L 3] [] rfl)
    rw [show (q 4).toNat + 2 ^ 32 * ((q 5).toNat + 2 ^ 32 * ((q 6).toNat + 2 ^ 32 * (q 7).toNat)) =
      limbs32Val [q 4, q 5, q 6, q 7] by simp [limbs32Val]] at hMod4
    let pLo4 := limbs32Val [a1.mem (a10 972), a2.mem (a10 973), a3.mem (a10 974), a4.mem (a10 975)]
    let pHi4 := limbs32Val [t4.mem (a10 976), t5.mem (a10 977), t6.mem (a10 978), t7.getR .x26]
    have hOutLt : pLo4 + 2 ^ 128 * pHi4 < 2 ^ 256 := by
      have h1 : pLo4 < 2 ^ 128 := by
        simpa using limbs32Val_lt
          [a1.mem (a10 972), a2.mem (a10 973), a3.mem (a10 974), a4.mem (a10 975)]
      have h2 : pHi4 < 2 ^ 128 := by
        simpa using limbs32Val_lt
          [t4.mem (a10 976), t5.mem (a10 977), t6.mem (a10 978), t7.getR .x26]
      have : 2 ^ 128 * pHi4 + 2 ^ 128 ≤ 2 ^ 256 := by
        rw [show (2 ^ 256 : Nat) = 2 ^ 128 * 2 ^ 128 by rw [← Nat.pow_add], ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h2)
      omega
    have hOutSplit : limbs32Val
      (((List.range 7).map fun i => t7.mem (a10 (972 + i))) ++ [t7.getR .x26]) =
        pLo4 + 2 ^ 128 * pHi4 := by
      have hsp :=
        limbs32Val_append [t7.mem (a10 972), t7.mem (a10 973), t7.mem (a10 974), t7.mem (a10 975)]
        [t7.mem (a10 976), t7.mem (a10 977), t7.mem (a10 978), t7.getR .x26]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
      change limbs32Val [t7.mem (a10 972), t7.mem (a10 973), t7.mem (a10 974), t7.mem (a10 975),
        t7.mem (a10 976), t7.mem (a10 977), t7.mem (a10 978), t7.getR .x26] = _
      rw [hsp, hp0, hp1, hp2, hp3, hp4, hp5, hp6]
    rw [hOutSplit, ← Nat.mod_eq_of_lt hOutLt]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
    rw [Nat.add_mod, h256, Nat.mul_mod_mul_left,
      show pHi4 = (t4.mem (a10 976)).toNat + 2 ^ 32 * ((t5.mem (a10 977)).toNat +
        2 ^ 32 * ((t6.mem (a10 978)).toNat + 2 ^ 32 * (t7.getR .x26).toNat)) by
          simp [pHi4, limbs32Val],
      hMod4, ← Nat.mul_mod_mul_left, ← h256, ← Nat.add_mod]
    have hQfull : limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] =
        limbs32Val [q 0, q 1, q 2, q 3] + 2 ^ 128 * limbs32Val [q 4, q 5, q 6, q 7] := by
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using
        limbs32Val_append [q 0, q 1, q 2, q 3] [q 4, q 5, q 6, q 7]
    have hEq256 : pLo4 + 2 ^ 128 *
      (limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7, a4.getR .x26] +
        Llo * limbs32Val [q 4, q 5, q 6, q 7] + (q 0).toNat * 2 ^ 124) =
        limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] * Llo + (q 0).toNat * 2 ^ 252 := by
      have hLow4' : pLo4 + 2 ^ 128 *
        limbs32Val [a4.getR .x5, a4.getR .x6, a4.getR .x7, a4.getR .x26] =
          Llo * limbs32Val [q 0, q 1, q 2, q 3] := hLow4
      have : (2 ^ 252 : Nat) = 2 ^ 128 * 2 ^ 124 := by rw [← Nat.pow_add]
      grind
    rw [hEq256, ← hLlo, Nat.mul_add]
    have hq0Mod : (limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] * 2 ^ 252) % 2 ^ 256 =
        ((q 0).toNat * 2 ^ 252) % 2 ^ 256 := by
      rw [limbs32Val_cons, Nat.add_mul,
        show 2 ^ 32 * limbs32Val [q 1, q 2, q 3, q 4, q 5, q 6, q 7] * 2 ^ 252 =
          (2 ^ 28 * limbs32Val [q 1, q 2, q 3, q 4, q 5, q 6, q 7]) * 2 ^ 256 by
            rw [show (2 ^ 256 : Nat) = 2 ^ 4 * 2 ^ 252 by rw [← Nat.pow_add],
                show (2 ^ 32 : Nat) = 2 ^ 28 * 2 ^ 4 by rw [← Nat.pow_add]]
            ac_rfl,
        Nat.add_mul_mod_self_right]
    change (limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] * Llo + (q 0).toNat * 2 ^ 252) % 2
      ^ 256 =
      (limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] * Llo +
       limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] * 2 ^ 252) % 2 ^ 256
    rw [Nat.add_mod, Nat.add_mod _ (limbs32Val [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] * 2 ^ 252),
      hq0Mod]
  · have hne (k : Nat) (hk : k < 7) : a ≠ a10 (972 + k) := fun he => by
      subst he
      simp only [a10, BitVec.toNat_ofNat] at ha
      omega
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
      dst ∉ [.x0, .x2, .x12, .x13, .x14, .x15, .x27] →
      s.getR .x2 = 0x00000ef0#32 → (s.getR .x27 = 0#32 ∨ s.getR .x27 = 1#32) →
      let s' := execOpsPure (subTpOps dst (4 * idx)) s
      opsReady ed25519_4core_scalar_s.imageBytes (subTpOps dst (4 * idx)) s ∧
      (s'.getR .x27 = 0#32 ∨ s'.getR .x27 = 1#32) ∧
      (s'.getR dst).toNat + (s.mem (a10 (972 + idx))).toNat + (s.getR .x27).toNat =
        (s.mem (a10 (956 + idx))).toNat + (s'.getR .x27).toNat * 2 ^ 32 ∧
      RegsFrame [dst, .x13, .x14, .x15, .x27] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s := by
    intro dst idx s hidx hdst hspS hb
    have hi7 : idx < 7 := by
      simp at hidx
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdst
    have haT := stack_addr_eq idx (by omega)
    have haP : (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * idx)).extractLsb' 2 10 =
      a10 (972 + idx) := by
      simpa only [show 64 + 4 * idx = 4 * (16 + idx) by omega,
        show 956 + (16 + idx) = 972 + idx by omega] using
        stack_addr_eq (16 + idx) (by omega)
    have hokT := stack_addr_ok idx (by omega)
    have hokP := stack_addr_ok (16 + idx) (by omega)
    rw [show 4 * (16 + idx) = 64 + 4 * idx by omega] at hokP
    have hsub :=
      bv32_sub2_borrow (s.mem (a10 (956 + idx))) (s.mem (a10 (972 + idx))) (s.getR .x27) hb
    refine ⟨?_, ?_, ?_, execOpsPure_getR_frame _ s _ (by simp [subTpOps, FastOp.dstReg?]),
      execOpsPure_mem_of_noMem _ s rfl, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [subTpOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, hdst.1, hdst.2.2.2.2.1,
        hdst.2.2.2.2.2.1, Ne.symm hdst.2.2.2.2.2.2, hspS, haT, haP]
    · exact ⟨⟨hokT.2.1, hokT.2.2⟩, ⟨hokP.2.1, hokP.2.2⟩, trivial, trivial, trivial, trivial,
        trivial, trivial⟩
    · exact hsub.1
    · exact hsub.2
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
    execOpsPure
      [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26, .sub .x26 .x13 .x27, .addi .x11 .x2 224#32] s6
  have h0P : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x13 .x2 0#32, .lw .x14 .x2 64#32,
      .sltu .x27 .x13 .x14, .sub .x5 .x13 .x14] fs ∧ (s0.getR .x27 = 0#32 ∨ s0.getR .x27 = 1#32) ∧
      (s0.getR .x5).toNat + (fs.mem (a10 972)).toNat =
        (fs.mem (a10 956)).toNat + (s0.getR .x27).toNat * 2 ^ 32 ∧
      RegsFrame [.x5, .x13, .x14, .x27] s0 fs ∧ s0.mem = fs.mem ∧ FifosEq s0 fs := by
    refine ⟨by
        dsimp only [opsReady, execOpPure, fastOpReady]
        simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp]
        decide,
      by
        dsimp only [s0, execOpsPure, execOpPure]
        simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte]
        split <;> simp,
      ?_, execOpsPure_getR_frame _ fs _ rfl, execOpsPure_mem_of_noMem _ fs rfl,
        execOpsPure_fifos_of_noFifo _ fs rfl⟩
    dsimp only [s0, execOpsPure, execOpPure]
    simp only [getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, hsp,
      show (0x00000ef0#32 + 0#32).extractLsb' 2 10 = a10 956 from rfl,
      show (0x00000ef0#32 + 64#32).extractLsb' 2 10 = a10 972 from rfl]
    have h := bv32_sub_borrow (fs.mem (a10 956)) (fs.mem (a10 972))
    by_cases c : fs.mem (a10 956) < fs.mem (a10 972) <;>
      ( simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢
        omega )
  have h7P (s : FastState) (hspS : s.getR .x2 = 0x00000ef0#32)
    (hb : s.getR .x27 = 0#32 ∨ s.getR .x27 = 1#32) :
      let s' :=
        execOpsPure
          [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26, .sub .x26 .x13 .x27, .addi .x11 .x2 224#32] s
      opsReady ed25519_4core_scalar_s.imageBytes [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26,
        .sub .x26 .x13 .x27, .addi .x11 .x2 224#32] s ∧
      (∃ b7 : Nat,
        (s'.getR .x26).toNat + (s.getR .x26).toNat + (s.getR .x27).toNat =
          (s.mem (a10 963)).toNat + b7 * 2 ^ 32) ∧
      s'.getR .x11 = 0x00000fd0#32 ∧ RegsFrame [.x11, .x13, .x26] s' s ∧ s'.mem = s.mem ∧
        FifosEq s' s := by
    have hsub := bv32_sub2_borrow (s.mem (a10 963)) (s.getR .x26) (s.getR .x27) hb
    refine ⟨by
        dsimp only [opsReady, execOpPure, fastOpReady]
        simp only [hspS]
        decide,
      ⟨_, by dsimp only [execOpsPure, execOpPure]
             simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS,
               show (0x00000ef0#32 + 28#32).extractLsb' 2 10 = a10 963 from rfl]
             exact hsub.2⟩,
      by
        dsimp only [execOpsPure, execOpPure]
        simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS]
        rfl,
      execOpsPure_getR_frame _ s _ rfl, execOpsPure_mem_of_noMem _ s rfl,
        execOpsPure_fifos_of_noFifo _ s rfl⟩
  have ⟨hr0, hb0, heq0, hk0, hm0, hf0⟩ := h0P
  have h0sp : s0.getR .x2 = 0x00000ef0#32 := (hk0 .x2 (by decide)).trans hsp
  have ⟨hr1, hb1, heq1, hk1, hm1, hf1⟩ := hStep .x6 1 s0 (by simp) (by decide) h0sp hb0
  have h1sp : s1.getR .x2 = 0x00000ef0#32 := (hk1 .x2 (by decide)).trans h0sp
  have ⟨hr2, hb2, heq2, hk2, hm2, hf2⟩ := hStep .x7 2 s1 (by simp) (by decide) h1sp hb1
  have h2sp : s2.getR .x2 = 0x00000ef0#32 := (hk2 .x2 (by decide)).trans h1sp
  have ⟨hr3, hb3, heq3, hk3, hm3, hf3⟩ := hStep .x8 3 s2 (by simp) (by decide) h2sp hb2
  have h3sp : s3.getR .x2 = 0x00000ef0#32 := (hk3 .x2 (by decide)).trans h2sp
  have ⟨hr4, hb4, heq4, hk4, hm4, hf4⟩ := hStep .x9 4 s3 (by simp) (by decide) h3sp hb3
  have h4sp : s4.getR .x2 = 0x00000ef0#32 := (hk4 .x2 (by decide)).trans h3sp
  have ⟨hr5, hb5, heq5, hk5, hm5, hf5⟩ := hStep .x3 5 s4 (by simp) (by decide) h4sp hb4
  have h5sp : s5.getR .x2 = 0x00000ef0#32 := (hk5 .x2 (by decide)).trans h4sp
  have ⟨hr6, hb6, heq6, hk6, hm6, hf6⟩ := hStep .x4 6 s5 (by simp) (by decide) h5sp hb5
  have h6sp : s6.getR .x2 = 0x00000ef0#32 := (hk6 .x2 (by decide)).trans h5sp
  have ⟨hr7, ⟨b7, heq7⟩, h711, hk7, hm7, hf7⟩ := h7P s6 h6sp hb6
  have hAllF :=
    hf7.trans (hf6.trans (hf5.trans (hf4.trans (hf3.trans (hf2.trans (hf1.trans hf0))))))
  have hAllM : s7.mem = fs.mem :=
    hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))))
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, ⟨b7, ?_⟩,
    (hk7 .x2 (by decide)).trans h6sp, h711,
    (hk7 .x12 (by decide)).trans ((hk6 .x12 (by decide)).trans ((hk5 .x12 (by decide)).trans
      ((hk4 .x12 (by decide)).trans ((hk3 .x12 (by decide)).trans ((hk2 .x12 (by decide)).trans
      ((hk1 .x12 (by decide)).trans (hk0 .x12 (by decide)))))))),
    hAllM, hAllF.1, hAllF.2.1, hAllF.2.2.1, hAllF.2.2.2⟩
  have h6x26 : s6.getR .x26 = fs.getR .x26 := by
    rw [hk6 .x26 (by decide), hk5 .x26 (by decide), hk4 .x26 (by decide), hk3 .x26 (by decide),
      hk2 .x26 (by decide), hk1 .x26 (by decide), hk0 .x26 (by decide)]
  have h7x5 : s7.getR .x5 = s0.getR .x5 := by
    rw [hk7 .x5 (by decide), hk6 .x5 (by decide), hk5 .x5 (by decide), hk4 .x5 (by decide),
      hk3 .x5 (by decide), hk2 .x5 (by decide), hk1 .x5 (by decide)]
  have h7x6 : s7.getR .x6 = s1.getR .x6 := by
    rw [hk7 .x6 (by decide), hk6 .x6 (by decide), hk5 .x6 (by decide), hk4 .x6 (by decide),
      hk3 .x6 (by decide), hk2 .x6 (by decide)]
  have h7x7 : s7.getR .x7 = s2.getR .x7 := by
    rw [hk7 .x7 (by decide), hk6 .x7 (by decide), hk5 .x7 (by decide), hk4 .x7 (by decide),
      hk3 .x7 (by decide)]
  have h7x8 : s7.getR .x8 = s3.getR .x8 := by
    rw [hk7 .x8 (by decide), hk6 .x8 (by decide), hk5 .x8 (by decide), hk4 .x8 (by decide)]
  have h7x9 : s7.getR .x9 = s4.getR .x9 := by
    rw [hk7 .x9 (by decide), hk6 .x9 (by decide), hk5 .x9 (by decide)]
  have h7x3 : s7.getR .x3 = s5.getR .x3 := by rw [hk7 .x3 (by decide), hk6 .x3 (by decide)]
  have h7x4 : s7.getR .x4 = s6.getR .x4 := hk7 .x4 (by decide)
  change (s1.getR .x6).toNat + _ + (s0.getR .x27).toNat = _ + (s1.getR .x27).toNat * 2 ^ 32 at heq1
  change (s2.getR .x7).toNat + _ + (s1.getR .x27).toNat = _ + (s2.getR .x27).toNat * 2 ^ 32 at heq2
  change (s3.getR .x8).toNat + _ + (s2.getR .x27).toNat = _ + (s3.getR .x27).toNat * 2 ^ 32 at heq3
  change (s4.getR .x9).toNat + _ + (s3.getR .x27).toNat = _ + (s4.getR .x27).toNat * 2 ^ 32 at heq4
  change (s5.getR .x3).toNat + _ + (s4.getR .x27).toNat = _ + (s5.getR .x27).toNat * 2 ^ 32 at heq5
  change (s6.getR .x4).toNat + _ + (s5.getR .x27).toNat = _ + (s6.getR .x27).toNat * 2 ^ 32 at heq6
  change (s7.getR .x26).toNat + _ + (s6.getR .x27).toNat = _ + b7 * 2 ^ 32 at heq7
  rw [hm0] at heq1
  rw [hm1, hm0] at heq2
  rw [hm2, hm1, hm0] at heq3
  rw [hm3, hm2, hm1, hm0] at heq4
  rw [hm4, hm3, hm2, hm1, hm0] at heq5
  rw [hm5, hm4, hm3, hm2, hm1, hm0] at heq6
  rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0, h6x26] at heq7
  change limbs32Val [s7.getR .x5, s7.getR .x6, s7.getR .x7, s7.getR .x8,
    s7.getR .x9, s7.getR .x3, s7.getR .x4, s7.getR .x26] + _ = _
  rw [h7x5, h7x6, h7x7, h7x8, h7x9, h7x3, h7x4]
  change limbs32Val [s0.getR .x5, s1.getR .x6, s2.getR .x7, s3.getR .x8,
    s4.getR .x9, s5.getR .x3, s6.getR .x4, s7.getR .x26] +
    limbs32Val [fs.mem (a10 972), fs.mem (a10 973), fs.mem (a10 974), fs.mem (a10 975),
      fs.mem (a10 976), fs.mem (a10 977), fs.mem (a10 978), fs.getR .x26] =
    limbs32Val [fs.mem (a10 956), fs.mem (a10 957), fs.mem (a10 958), fs.mem (a10 959),
      fs.mem (a10 960), fs.mem (a10 961), fs.mem (a10 962), fs.mem (a10 963)] + b7 * 2 ^ 256
  dsimp only [limbs32Val]
  have step {d y x bi bo dr yr xr br : Nat}
      (ha : d + y + bi = x + bo * 2 ^ 32) (hb : dr + yr + bo = xr + br) :
      (d + 2 ^ 32 * dr) + (y + 2 ^ 32 * yr) + bi = (x + 2 ^ 32 * xr) + 2 ^ 32 * br := by grind
  have e7 : ((s7.getR .x26).toNat + 2 ^ 32 * 0) + ((fs.getR .x26).toNat + 2 ^ 32 * 0) +
      (s6.getR .x27).toNat = ((fs.mem (a10 963)).toNat + 2 ^ 32 * 0) + 2 ^ 32 * b7 := by grind
  have h0' : (s0.getR .x5).toNat + (fs.mem (a10 972)).toNat + 0 =
      (fs.mem (a10 956)).toNat + (s0.getR .x27).toNat * 2 ^ 32 := by omega
  have e0 := step h0' (step heq1 (step heq2 (step heq3 (step heq4 (step heq5 (step heq6 e7))))))
  have hp : 2 ^ 32 *
    (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * b7))))))) =
      b7 * 2 ^ 256 := by grind
  simpa only [Nat.add_zero, hp] using e0

private theorem execOpsPure_fifoPush2_list (rs : List SReg) (s : FastState)
    (hlt : s.f2.entries.length + rs.length ≤ 9) :
    let ops := rs.map (FastOp.fifoPush 2)
    let s' := execOpsPure ops s
    opsReady ed25519_4core_scalar_s.imageBytes ops s ∧
    F013Eq s' s ∧ s'.f2.entries = s.f2.entries ++ rs.map s.getR ∧
    (∀ r', s'.getR r' = s.getR r') ∧ s'.mem = s.mem := by
  induction rs generalizing s with
  | nil => exact ⟨trivial, F013Eq.refl s, (List.append_nil _).symm, fun _ => rfl, rfl⟩
  | cons r rest ih =>
    have hw : s.f2.writable = true := decide_eq_true (by
        simp [bioFifoDepth] at hlt ⊢
        omega)
    obtain ⟨s1, hs1⟩ : ∃ x, x = execOpPure (.fifoPush 2 r) s := ⟨_, rfl⟩
    have hs1f2 : s1.f2.entries = s.f2.entries ++ [s.getR r] := by
      rw [hs1]
      dsimp only [execOpPure]
      change (s.f2.push (s.getR r)).entries = _
      simp only [BioFifo.push, hw, ↓reduceIte]
    have hs1R (r' : SReg) : s1.getR r' = s.getR r' := by
      rw [hs1]
      dsimp only [execOpPure, FastState.getFifo, FastState.setFifo]
      cases r' <;> rfl
    have hrest := ih s1 (by
        rw [hs1f2, List.length_append]
        simp at hlt ⊢
        omega)
    dsimp only at hrest ⊢
    rw [List.map_cons, execOpsPure, opsReady, fastOpReady, ← hs1]
    refine ⟨⟨hw, hrest.1⟩, hrest.2.1.trans (hs1 ▸ F013Eq.refl s), ?_,
      fun r' => (hrest.2.2.2.1 r').trans (hs1R r'), hrest.2.2.2.2.trans (hs1 ▸ rfl)⟩
    rw [hrest.2.2.1, hs1f2, List.map_congr_left (fun x _ => hs1R x), List.append_assoc,
      List.singleton_append, List.map_cons]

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
  have hrd : opsReady ed25519_4core_scalar_s.imageBytes preOps fs := by
    dsimp only [preOps, opsReady, execOpPure, fastOpReady]
    simp only [hsp]
    decide
  have hd13 : d0.getR .x13 = ((fs.getR .x13 - fs.mem (a10 1020)) <<< 2) >>> 2 := by
    rw [hd0]
    dsimp only [preOps, execOpsPure, execOpPure]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp,
      show (0x00000ef0#32 + 256#32).extractLsb' 2 10 = a10 1020 from rfl]
  have hdk : RegsFrame [.x13, .x14] d0 fs := hd0 ▸ execOpsPure_getR_frame preOps fs _ rfl
  have hdm : d0.mem = fs.mem := hd0 ▸ execOpsPure_mem_of_noMem preOps fs rfl
  have hdF : FifosEq d0 fs := hd0 ▸ execOpsPure_fifos_of_noFifo preOps fs rfl
  obtain ⟨p7, hp7⟩ : ∃ x, x = execOpsPure (pushRs.map (FastOp.fifoPush 2)) d0 := ⟨_, rfl⟩
  rw [← hp7]
  have hP2 := execOpsPure_fifoPush2_list pushRs d0 (by
      rw [hdF.2.2.1, hf2]
      decide)
  dsimp only at hP2
  rw [← hp7] at hP2
  have ⟨hrP2, hp7F, hp7f2, hp7R, hp7m⟩ := hP2
  have hp7f3' : p7.f3 = fs.f3 := hp7F.2.2.trans hdF.2.2.2
  have hw3 : p7.f3.writable = true := decide_eq_true (by
      simp [bioFifoDepth, hp7f3']
      omega)
  have hP3 : opsReady ed25519_4core_scalar_s.imageBytes [.fifoPush 3 .x13] p7 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f0 = p7.f0 ∧ (execOpsPure [.fifoPush 3 .x13] p7).f1 =
        p7.f1 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f2 = p7.f2 ∧
      (execOpsPure [.fifoPush 3 .x13] p7).f3.entries = p7.f3.entries ++ [p7.getR .x13] ∧
      (execOpsPure [.fifoPush 3 .x13] p7).mem = p7.mem := by
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady, FastState.getFifo,
      FastState.setFifo, BioFifo.push]
    simp only [hw3, ↓reduceIte]
    exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  refine ⟨⟨⟨hrd, hrP2⟩, hP3.1⟩, hP3.2.1.trans (hp7F.1.trans hdF.1),
    hP3.2.2.1.trans (hp7F.2.1.trans hdF.2.1), ?_,
    by rw [hP3.2.2.2.2.1, hp7f3', hp7R .x13, hd13], hP3.2.2.2.2.2.trans (hp7m.trans hdm)⟩
  rw [hP3.2.2.2.1, hp7f2, hdF.2.2.1, hf2]
  simp only [List.nil_append, pushRs, List.map_cons, List.map_nil,
    hdk .x5 (by decide), hdk .x6 (by decide), hdk .x7 (by decide), hdk .x8 (by decide),
    hdk .x9 (by decide), hdk .x3 (by decide), hdk .x4 (by decide), hdk .x26 (by decide)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
